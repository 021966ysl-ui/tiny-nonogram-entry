[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/021966ysl-ui/tiny-nonogram-entry/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/021966ysl-ui/tiny-nonogram-entry/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

Bounty: [Build the best nonogram solver, 2 December 2026](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# tiny-nonogram-entry

Deterministic Node 22 solver for the make.fun nonogram set. `main.ts` reads `/input/<id>/puzzle.txt` and writes `/output/<id>/solution.txt`.

Each puzzle is settled by an exact line solver. Boards small enough for cell probing are finished by depth-first search on the most constrained line. Larger boards continue with a conflict-driven search that learns short line reasons, stopped after a fixed conflict count. Both searches are bounded by work, not by the clock, so two runs write the same bytes.
