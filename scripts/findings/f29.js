'use strict';
// F-29: with CGM noise 2, oref0 raises the targets by Math.max(1.1,
// profile.noisyCGMTargetMultiplier) (determine-basal.js 313-326). Without that profile
// setting the result is NaN, so min_bg and the low-glucose threshold are NaN and the
// suspend never fires. Test profile, BG 45 flat, noise 2, IOB 0.
// PRESENT: no zero temp at BG 45 without the multiplier (a NaN rate instead).
var c = require('./common');
var lib = c.libDir();
var db = c.load(lib, 'determine-basal/determine-basal');
var tbf = c.load(lib, 'basal-set-temp');
function run(extra) {
  var p = Object.assign(c.testProfile(), extra);
  return c.quiet(function () {
    return db({glucose: 45, delta: 0, short_avgdelta: 0, long_avgdelta: 0, noise: 2, date: c.NOW.getTime()},
              {rate: 0, duration: 0, temp: 'absolute'}, {iob: 0, activity: 0, bolussnooze: 0}, p,
              {ratio: 1}, c.emptyMeal(), tbf, false, null, c.NOW);
  });
}
var without = run({}), withM = run({noisyCGMTargetMultiplier: 1.3});
var present = without && !without.error && without.rate !== 0;
c.verdict('F-29', present ? 'PRESENT' : 'ABSENT',
  'no multiplier: ' + c.fmt(without) + ' || multiplier 1.3: ' + c.fmt(withM));
