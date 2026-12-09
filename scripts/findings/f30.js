'use strict';
// F-30: two early returns before oref0's low-glucose suspend. Test profile, BG 45 falling
// (delta -2), IOB 0.
// (a) Pump history says the last temp (0 U/h, 30 min) started 60 min ago, but the pump
//     reports a 0 U/h temp with 60 min left: oref0 cancels the temp (lines 384-391), so
//     the scheduled basal resumes until the next cycle.
// (b) iob_data has no `activity` field: oref0 returns an error (lines 361-363) and sets no
//     temp, so a running 3 U/h temp stays in place.
// PRESENT: (a) gives rate 0 with duration 0 (a cancel) and (b) gives an error.
var c = require('./common');
var lib = c.libDir();
var db = c.load(lib, 'determine-basal/determine-basal');
var tbf = c.load(lib, 'basal-set-temp');
var NOW = c.NOW.getTime();
function run(ct, iob) {
  return c.quiet(function () {
    return db({glucose: 45, delta: -2, short_avgdelta: -2, long_avgdelta: -2, date: NOW},
              ct, iob, c.testProfile(), {ratio: 1}, c.emptyMeal(), tbf, false, null, c.NOW);
  });
}
var a = run({rate: 0, duration: 60, temp: 'absolute'},
            {iob: 0, activity: 0, bolussnooze: 0,
             lastTemp: {date: NOW - 3600000, rate: 0, duration: 30}});
var b = run({rate: 3, duration: 30, temp: 'absolute'}, {iob: 0, bolussnooze: 0});
var present = a && a.rate === 0 && a.duration === 0 && b && !!b.error && b.rate === undefined;
c.verdict('F-30', present ? 'PRESENT' : 'ABSENT',
  'history disagrees: ' + c.fmt(a) + ' || no activity: ' + (b && b.error ? b.error.trim() : c.fmt(b)));
