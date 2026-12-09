'use strict';
// F-28: oref0 does not bound min_bg. Its low-glucose suspend fires below
// threshold = min_bg - 0.5 * (min_bg - 40) (determine-basal.js 329), so with min_bg 30 the
// threshold is 35 mg/dL. Test profile with min_bg = max_bg = 30, BG 45 flat, IOB 0.
// PRESENT: oref0 sets a temp above 0 at BG 45 (no suspend).
var c = require('./common');
var lib = c.libDir();
var db = c.load(lib, 'determine-basal/determine-basal');
var tbf = c.load(lib, 'basal-set-temp');
function run(minbg) {
  var p = Object.assign(c.testProfile(), {min_bg: minbg, max_bg: minbg});
  return c.quiet(function () {
    return db({glucose: 45, delta: 0, short_avgdelta: 0, long_avgdelta: 0, date: c.NOW.getTime()},
              {rate: 0, duration: 0, temp: 'absolute'}, {iob: 0, activity: 0, bolussnooze: 0}, p,
              {ratio: 1}, c.emptyMeal(), tbf, false, null, c.NOW);
  });
}
var low = run(30), normal = run(100);
var present = low && !low.error && low.rate > 0;
c.verdict('F-28', present ? 'PRESENT' : 'ABSENT',
  'min_bg 30, BG 45: ' + c.fmt(low) + ' || min_bg 100, BG 45: ' + c.fmt(normal));
