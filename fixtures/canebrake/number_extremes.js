// canebrake: xfail
//
// Extreme-magnitude number spelling: the SHORTEST digits that round-trip, which is what
// `1e308` prints instead of its 309-digit exact expansion.
//
// This fixture is marked XFAIL rather than deleted, so the gap is a counted
// KNOWN DIVERGENCE in the differential report (scripts/canebrake-diff.sh) instead of a
// silent omission. The script fails if this fixture ever STARTS matching node, so the
// marker cannot outlive the bug. The numbers are recorded so the fix has its targets.
//
// The measurements, against node v24.20.0:
//
//   value    node                      canebrake today
//   1e308    1e+308                    9.999999999999996e+308
//   1e-308   1e-308                    10.000000000000004e-309
//   1e-100   1e-100                    1.0000000000000002e-100
//   5e-324   5e-324                    4.940656458412469e-324
//
// Two defects found and fixed while writing this: exponents of two or more digits lexed
// as two number tokens (`1e21` -> `1e2 1`, a parse error), and the exponential branch
// built 10^-309 as `1.0 / 10^309`, whose denominator overflows, so `1e-308` printed as
// `infe-309`. What remains is the shortest-round-trip digit generation itself.
//
// Producing it needs a Ryu/Grisu-style algorithm over the double's bits: a shortest
// decimal whose value round-trips to the same double. That is a self-contained numeric
// library with its own tests, and it belongs with §9's library list rather than inside a
// coercion file -- so it is a recorded, owned gap, not an accident.
//
// Every ORDINARY magnitude already agrees with node and is covered by arith.js:
// 0.1, 1/3, 0.1+0.2, 1.005, 1e21, 1e-7.

console.log(1e308);
console.log(1e-308);
console.log(1e-100);
console.log(5e-324);
