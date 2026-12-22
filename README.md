# Erdős problem 1045: even case

A Lean 4 proof that for every even `n ≥ 4` the regular `n`-gon of diameter 2 does
not maximise the product of distances between `n` points with pairwise distances at most 2.

**Status:** proved, with no `sorry`. The theorem uses only the standard axioms `propext`,
`Classical.choice` and `Quot.sound`. `lake check` and `lake comparator` have not been run yet.

| File | Contents |
| --- | --- |
| `Challenge.lean` | Reference statement, copied from `formal-conjectures` at `d4399c9`. Do not edit. |
| `Solution.lean` | The proof. |
| `comparator.json` | Configuration for `lake comparator`. |
| `formalization.yaml` | Project metadata. |
| `.github/workflows/verify.yml` | Runs `lake check` and `lake comparator --paranoid` on Linux. |

Build with `lake exe cache get`, then `lake build Challenge Solution`. The two checkers need Linux
because they use `bwrap`.
