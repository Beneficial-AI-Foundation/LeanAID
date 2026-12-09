'use strict';
// F-27: in the high-BG branch, oref0 keeps a running temp at or above the request
// ("temp … >~ req") when it has more than 5 minutes left and its remaining insulin above
// basal is below 2 x insulinReq (determine-basal.js 1169-1183). That temp is not bounded
// by maxSafeBasal. Test profile (maxSafeBasal 3.5), BG 300 rising, IOB 0.
// PRESENT: a running temp above maxSafeBasal is left running (no rate issued, no error).
var c = require('./common');
var lib = c.libDir();
var db = c.load(lib, 'determine-basal/determine-basal');
var tbf = c.load(lib, 'basal-set-temp');
var bg = {glucose: 300, delta: 10, short_avgdelta: 10, long_avgdelta: 10, date: c.NOW.getTime()};
function run(ct) {
  return c.quiet(function () {
    return db(Object.assign({}, bg), ct, {iob: 0, activity: 0, bolussnooze: 0}, c.testProfile(),
              {ratio: 1}, c.emptyMeal(), tbf, false, null, c.NOW);
  });
}
var cases = [{rate: 8, duration: 30}, {rate: 40, duration: 6}];
var present = false, parts = [];
cases.forEach(function (t) {
  var r = run({rate: t.rate, duration: t.duration, temp: 'absolute'});
  var kept = r && !r.error && r.rate === undefined;
  if (kept && t.rate > 3.5) present = true;
  parts.push(t.rate + ' U/h with ' + t.duration + ' min left: ' + c.fmt(r) +
    (r && r.reason ? ' | ' + r.reason.split(';').slice(-1)[0].trim().slice(0, 90) : ''));
});
c.verdict('F-27', present ? 'PRESENT' : 'ABSENT', parts.join(' || '));
