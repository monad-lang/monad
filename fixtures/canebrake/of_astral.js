// A string iterates by CODE POINT, not by code unit: `String.prototype[Symbol.iterator]`
// yields one value per code point, so an astral scalar -- two UTF-16 units -- arrives as
// ONE string of length 1.
//
// This fixture is NOT marked `xfail`: the engine walks code points as of the same change
// that added this file. It is here because `loops.js` has no astral character in it, so
// nothing else in the differential could catch a regression to a unit walk. If the
// iteration regresses, this is the fixture that fails.
//
// `length` and `charCodeAt` are the UNIT-based surface and are deliberately not tested
// here; they are correct and must stay unit-based.

// One value, and the length count says so independently of the concatenation.
var count = 0;
for (var c of "😀") {
  count = count + 1;
}
console.log(count);

// The value itself is the whole character, not one surrogate.
var whole = "";
for (var c2 of "a😀b") {
  whole = whole + "[" + c2 + "]";
}
console.log(whole);

// A lone surrogate is its own value: a low surrogate with no high one before it.
var lone = 0;
var loneUnits = "";
for (var c3 of "\uDC00") {
  lone = lone + 1;
  loneUnits = loneUnits + c3;
}
console.log(lone, loneUnits.length);
