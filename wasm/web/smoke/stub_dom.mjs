// A minimal stub DOM shared by the Node harnesses.
//
// The harnesses drive the REAL `wasm/web/web_runtime.js` and the generated
// `wasm/web/web.js` import object over this tree, so the externs, the C
// wrappers and the JS host are checked against each other -- not against
// hand-written mocks of each side.
//
// It models exactly the DOM surface the runtime uses: childNodes (text
// nodes included), attributes, listeners, nodeType, tagName, value, and a
// tiny selector match for `document.querySelector`. Real-DOM semantics that
// the patcher depends on are preserved deliberately:
//   * `insertBefore` DETACHES a node from its previous parent (a keyed
//     `move` relies on this; without it a moved node appears twice);
//   * `insertBefore(node, null)` appends;
//   * setting the `value` attribute on an INPUT mirrors `value` (the
//     default-value behavior `Dom.value` reads);
//   * `textContent` returns `_text` for non-element nodes and the joined
//     children for elements.
//
// It also supplies the browser globals the newer web_wasm surface reads:
// localStorage, matchMedia, elementFromPoint, location, performance and
// crypto (Node's WebCrypto when the runtime has no global one).

import { webcrypto } from 'node:crypto';

export class FakeDataTransfer {
  constructor() {
    this._data = {};
    this.effectAllowed = 'uninitialized';
    this.dropEffect = 'none';
    this.files = [];
  }

  setData(mime, value) {
    this._data[mime] = String(value);
  }

  getData(mime) {
    return this._data[mime] || '';
  }

  clearData(mime) {
    if (mime) delete this._data[mime];
    else this._data = {};
  }

  get types() {
    return Object.keys(this._data);
  }
}

export class FakeEvent {
  constructor(type, init = {}) {
    this.type = type;
    this.target = init.target || null;
    this.defaultPrevented = false;
    this.stopped = false;
    this.preventCount = 0;
    this.stopCount = 0;
    this.dataTransfer = init.dataTransfer || null;
    this.clipboardData = init.clipboardData || null;
    for (const [k, v] of Object.entries(init)) {
      if (k !== 'target') this[k] = v;
    }
  }

  preventDefault() {
    this.defaultPrevented = true;
    this.preventCount += 1;
  }

  stopPropagation() {
    this.stopped = true;
    this.stopCount += 1;
  }
}

export class FakeNode {
  constructor(nodeType, tagName) {
    this.nodeType = nodeType;
    this.tagName = tagName;
    this.childNodes = [];
    this.attrs = {};
    this.listeners = {};
    this.parentNode = null;
    this._text = '';
    this.value = '';
    this.checked = false;
    this._capturedPointers = new Set();
  }

  appendChild(child) {
    if (child.parentNode) child.parentNode.removeChild(child);
    child.parentNode = this;
    this.childNodes.push(child);
    return child;
  }

  insertBefore(child, before) {
    // Real DOM insertBefore moves an already-attached node.
    if (child.parentNode) child.parentNode.removeChild(child);
    const at = before ? this.childNodes.indexOf(before) : -1;
    child.parentNode = this;
    if (at < 0) this.childNodes.push(child);
    else this.childNodes.splice(at, 0, child);
    return child;
  }

  removeChild(child) {
    const at = this.childNodes.indexOf(child);
    if (at >= 0) this.childNodes.splice(at, 1);
    child.parentNode = null;
    return child;
  }

  replaceChild(next, old) {
    if (next.parentNode) next.parentNode.removeChild(next);
    const at = this.childNodes.indexOf(old);
    if (at >= 0) this.childNodes[at] = next;
    next.parentNode = this;
    old.parentNode = null;
    return old;
  }

  setAttribute(name, value) {
    this.attrs[name] = value;
    // `input.value` reflects its value attribute until it is dirtied.
    if (name === 'value' && this.tagName === 'INPUT') this.value = value;
  }

  removeAttribute(name) {
    delete this.attrs[name];
  }

  getAttribute(name) {
    return Object.prototype.hasOwnProperty.call(this.attrs, name) ? this.attrs[name] : null;
  }

  addEventListener(event, handler, options) {
    (this.listeners[event] ||= []).push({ handler, options: options || {} });
  }

  removeEventListener(event, handler, options) {
    const capture = !!(options && options.capture);
    const entries = this.listeners[event] || [];
    this.listeners[event] = entries.filter(
      (e) => !(e.handler === handler && !!e.options.capture === capture),
    );
  }

  fire(event, init) {
    const evt = init instanceof FakeEvent ? init : new FakeEvent(event, { target: this, ...(init || {}) });
    const entries = (this.listeners[event] || []).slice();
    for (const entry of entries) {
      entry.handler(evt);
      if (entry.options && entry.options.once) {
        this.removeEventListener(event, entry.handler, entry.options);
      }
    }
    return evt;
  }

  focus() {
    const d = globalThis.document;
    if (d) d.activeElement = this;
  }

  contains(node) {
    if (!node) return false;
    if (node === this) return true;
    return this.childNodes.some((c) => c.contains && c.contains(node));
  }

  querySelectorAll(selector) {
    return findAll(this, selector);
  }

  hasPointerCapture(pointerId) {
    return this._capturedPointers.has(Number(pointerId));
  }

  setPointerCapture(pointerId) {
    this._capturedPointers.add(Number(pointerId));
  }

  releasePointerCapture(pointerId) {
    const id = Number(pointerId);
    this._capturedPointers.delete(id);
    stub.pointerReleases.push(id);
  }

  get textContent() {
    if (this.nodeType === 1) return this.childNodes.map((c) => c.textContent).join('');
    return this._text;
  }

  set textContent(value) {
    this.childNodes = [];
    this._text = '';
    if (value === '') return;
    const t = new FakeNode(3, '#text');
    t.nodeValue = value;
    t.parentNode = this;
    this.childNodes.push(t);
  }

  get nodeValue() {
    return this._text;
  }

  set nodeValue(value) {
    this._text = value;
  }
}

/// Module-level observation of `createElement`, for identity/count asserts.
export const stub = {
  /// `<canvas>` support: every `putImageData` a frame lands in, and a flag that
  /// makes `createElement('canvas')` hand back a node with a 2-D context.
  ///
  /// A browser UI draws its whole surface this way, so a stub without it cannot
  /// exercise one at all. It is OFF by default: a harness that does not ask for a
  /// canvas should not silently gain a `getContext` that changes how the runtime's
  /// other paths behave.
  canvasFrames: [],
  canvasEnabled: false,
  /// WebGL support: `canvas.getContext('webgl')` answers `glFactory()`'s object, so a
  /// GPU backend's shader/buffer/draw wiring can be exercised without a driver. Off by
  /// default, for the same reason `canvasEnabled` is.
  webglEnabled: false,
  glFactory: null,
  lastCreated: null,
  createdCount: 0,
  clipboardText: 'from-clipboard',
  clipboardWritten: null,
  // Media queries: `matchMedia(q).matches` reads this map and `fire` drives
  // registered `change` listeners.
  mediaMatches: {},
  mediaQueries: [],
  // Hit testing: `document.elementFromPoint` returns this node.
  elementAt: null,
  reloaded: 0,
  navigated: null,
  performanceNow: 1000,
  pointerReleases: [],
};

export const body = new FakeNode(1, 'BODY');

function matches(node, selector) {
  if (!node || node.nodeType !== 1) return false;
  if (selector.startsWith('#')) return node.attrs && node.attrs.id === selector.slice(1);
  if (selector.startsWith('.')) {
    return (node.attrs && node.attrs.class || '').split(/\s+/).includes(selector.slice(1));
  }
  const notAttr = selector.match(/^([a-zA-Z0-9]*):not\(\[([-\w]+)(?:="([^"]*)")?\]\)$/);
  if (notAttr) {
    const [, tag, attr, value] = notAttr;
    if (tag && (!node.tagName || node.tagName.toLowerCase() !== tag.toLowerCase())) return false;
    if (!Object.prototype.hasOwnProperty.call(node.attrs, attr)) return true;
    return value !== undefined && node.attrs[attr] !== value;
  }
  const attrOnly = selector.match(/^([a-zA-Z0-9]*)\[([-\w]+)(?:="([^"]*)")?\]$/);
  if (attrOnly) {
    const [, tag, attr, value] = attrOnly;
    if (tag && (!node.tagName || node.tagName.toLowerCase() !== tag.toLowerCase())) return false;
    if (!Object.prototype.hasOwnProperty.call(node.attrs, attr)) return false;
    return value === undefined || node.attrs[attr] === value;
  }
  return node.tagName && node.tagName.toLowerCase() === selector.toLowerCase();
}

function find(node, selector) {
  for (const child of node.childNodes) {
    if (child.nodeType !== 1) continue;
    if (matches(child, selector)) return child;
    const deeper = find(child, selector);
    if (deeper) return deeper;
  }
  return null;
}

function findAll(node, selector) {
  const selectors = selector.split(',').map((s) => s.trim()).filter(Boolean);
  const found = [];
  const visit = (n) => {
    for (const child of n.childNodes) {
      if (child.nodeType !== 1) continue;
      if (selectors.some((s) => matches(child, s))) found.push(child);
      visit(child);
    }
  };
  visit(node);
  return found;
}

/// Give a fake node a 2-D drawing context, so a `<canvas>`-backed UI can paint.
///
/// A browser canvas has three parts a rasterizer uses: the drawing BUFFER
/// (`width`/`height`), the CSS BOX (`clientWidth`/`clientHeight`) that
/// `Canvas.fit` measures, and a context whose `putImageData` takes the buffer's
/// bytes. This models exactly those and records every frame, which is all the
/// Canopy smoke gate reads.
function addCanvas(node) {
  // A CSS box, so `Canvas.fit` computes the size the fixture's style attribute
  // asks for rather than rounding a zero extent up to 1 px.
  const css = /width:\s*(\d+)px/.exec(node.attrs && node.attrs.style || '');
  const cssH = /height:\s*(\d+)px/.exec(node.attrs && node.attrs.style || '');
  node.clientWidth = css ? Number(css[1]) : 300;
  node.clientHeight = cssH ? Number(cssH[1]) : 150;
  node.width = Number(node.attrs && node.attrs.width) || 300;
  node.height = Number(node.attrs && node.attrs.height) || 150;
  node.getContext = (kind) => {
    if (kind === 'webgl' || kind === 'webgl2' || kind === 'experimental-webgl') {
      return stub.webglEnabled && stub.glFactory ? stub.glFactory() : null;
    }
    if (kind !== '2d') return null;
    return {
      createImageData(w, h) {
        return { width: w, height: h, data: new Uint8ClampedArray(w * h * 4) };
      },
      putImageData(img) {
        stub.canvasFrames.push({ w: img.width, h: img.height, data: img.data });
      },
    };
  };
}

/// Install the `document` the runtime talks to. `#app` is the mount
/// container the harnesses select, and is `body`; `body` is `body`; any
/// other selector is matched against the tree (null when absent, which the
/// runtime turns into a thrown "mount selector not found").
export function installDocument() {
  // `document` and `window` are event targets too: give them the same
  // listener bookkeeping a node has, so global subscriptions are observable.
  const documentEvents = new FakeNode(9, '#document');
  const windowEvents = new FakeNode(9, '#window');

  globalThis.document = {
    body,
    activeElement: body,
    querySelector(selector) {
      if (selector === 'body' || selector === '#app') return body;
      return find(body, selector);
    },
    querySelectorAll(selector) {
      return findAll(body, selector);
    },
    elementFromPoint(_x, _y) {
      return stub.elementAt;
    },
    createElement(tag) {
      stub.lastCreated = new FakeNode(1, tag.toUpperCase());
      stub.createdCount += 1;
      if (stub.canvasEnabled && tag.toLowerCase() === 'canvas') addCanvas(stub.lastCreated);
      return stub.lastCreated;
    },
    createElementNS(ns, tag) {
      stub.lastCreated = new FakeNode(1, tag);
      stub.lastCreated.namespaceURI = ns;
      stub.lastCreated.localName = tag;
      stub.createdCount += 1;
      return stub.lastCreated;
    },
    createTextNode(text) {
      stub.lastCreated = new FakeNode(3, '#text');
      stub.lastCreated.nodeValue = text;
      return stub.lastCreated;
    },
    createComment(text) {
      stub.lastCreated = new FakeNode(8, '#comment');
      stub.lastCreated.nodeValue = text;
      return stub.lastCreated;
    },
    listeners: documentEvents.listeners,
    addEventListener: documentEvents.addEventListener.bind(documentEvents),
    removeEventListener: documentEvents.removeEventListener.bind(documentEvents),
    fire: documentEvents.fire.bind(documentEvents),
  };

  globalThis.window = {
    listeners: windowEvents.listeners,
    addEventListener: windowEvents.addEventListener.bind(windowEvents),
    removeEventListener: windowEvents.removeEventListener.bind(windowEvents),
    fire: windowEvents.fire.bind(windowEvents),
  };

  // localStorage: a Map with the Storage API. `getItem` returns null for a
  // missing key, which is what `Storage.has` distinguishes from "". A
  // harness that seeded its own store before `installDocument` keeps it.
  if (!globalThis.localStorage) {
    const store = new Map();
    globalThis.localStorage = {
      getItem: (k) => (store.has(String(k)) ? store.get(String(k)) : null),
      setItem: (k, v) => { store.set(String(k), String(v)); },
      removeItem: (k) => { store.delete(String(k)); },
      clear: () => { store.clear(); },
      key: (i) => Array.from(store.keys())[i] ?? null,
      get length() { return store.size; },
    };
  }

  // matchMedia: one object per query, with the runtime's `change` listener
  // driven by `fire`.
  globalThis.matchMedia = (query) => {
    const mql = {
      media: String(query),
      matches: !!stub.mediaMatches[String(query)],
      listeners: [],
      addEventListener(event, handler) {
        if (event === 'change') this.listeners.push(handler);
      },
      removeEventListener(event, handler) {
        if (event !== 'change') return;
        this.listeners = this.listeners.filter((h) => h !== handler);
      },
      fire(next) {
        this.matches = !!next;
        stub.mediaMatches[this.media] = this.matches;
        for (const h of this.listeners.slice()) {
          h({ type: 'change', matches: this.matches, media: this.media });
        }
      },
    };
    stub.mediaQueries.push(mql);
    return mql;
  };

  globalThis.location = {
    reload() { stub.reloaded += 1; },
    assign(url) { stub.navigated = String(url); },
  };

  Object.defineProperty(globalThis, 'performance', {
    value: { now: () => stub.performanceNow },
    configurable: true,
    writable: true,
  });

  if (!globalThis.crypto) {
    Object.defineProperty(globalThis, 'crypto', {
      value: webcrypto,
      configurable: true,
      writable: true,
    });
  }

  // Node exposes `navigator` as a getter-only global; define our own.
  Object.defineProperty(globalThis, 'navigator', {
    value: {
      clipboard: {
        readText: () => Promise.resolve(stub.clipboardText),
        writeText: (text) => { stub.clipboardWritten = text; return Promise.resolve(); },
      },
    },
    configurable: true,
    writable: true,
  });
}

export function fail(message) {
  console.error(message);
  process.exit(1);
}
