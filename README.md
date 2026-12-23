# Erdős problem 1045: even case

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-23-000060.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000060)

Take `n` points in the plane with pairwise distances at most 2, and let `Δ` be the product of
their distances over ordered pairs. Erdős, Herzog and Piranian asked whether the vertices of a
regular polygon maximise `Δ`. For even `n` the regular `n`-gon of diameter 2 gives `Δ = n ^ n`.

This repository proves in Lean 4 that for every even `n ≥ 4` the supremum `M n` of `Δ` is strictly
larger than `n ^ n`, so the regular `n`-gon is not a maximiser:

```lean
theorem erdos_1045.variants.even (n : ℕ) (hn : 4 ≤ n) (heven : Even n) :
    (n : ℝ) ^ n < M n
```

It does not find the maximum, bound the size of the improvement, or say anything about odd `n`.
The claim is false for `n = 2`, where the maximum is `4 = 2 ^ 2`.

## Proof

Start from the `n`-th roots of unity and move the opposite pair `1, -1` to `1 + t, -1 + t`.

1. For some `0 < t < 1` all distances are still at most 2.
2. With `h(x) = 1 + x ^ 2 + ⋯ + x ^ (n - 2)`, the move multiplies `Δ` by
   `(h(1 + t) h(1 - t) / (n / 2) ^ 2) ^ 2`.
3. That factor is above 1. This follows from a lower bound for `(1 + t) ^ n + (1 - t) ^ n`, a strict
   upper bound for `(1 - t ^ 2) ^ n`, and `n ^ 2 (n - 2) (n - 4) / 12 ≥ 0`.

## Credit

The construction is due to Stijn Cambie, who used it to prove the result for every even `n ≥ 4` in a
[comment on the problem page](https://www.erdosproblems.com/forum/thread/1045) of 3 October 2025.
The comment compares products of four distances at a time; step 2 here replaces that with a
polynomial identity. L. Danzer and C. Pommerenke studied the same problem much earlier, in
[Über die Diskriminante von Mengen gegebenen Durchmessers](https://doi.org/10.1007/BF01298463),
Monatshefte für Mathematik 71 (1967), 100–113. That paper was not consulted, so nothing is claimed
here about who first proved the result. No new mathematical result is claimed.

The statement in `Challenge.lean` is copied from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at `d4399c9`.

The Lean proof was written by Claude Opus 5.6 in Claude Code. The maintainer chose the problem,
approved the statement and the lemma plan, and asked for changes to two lemmas. There has been no
independent human review. `formalization.yaml` lists the sources and related formalizations.

## Files

| File | Contents |
| --- | --- |
| `Challenge.lean` | The statement. Its proof is `sorry` on purpose. |
| `Solution.lean` | The proof. It uses only `propext`, `Classical.choice` and `Quot.sound`. |
| `comparator.json` | Configuration for `lake comparator`. |
| `formalization.yaml` | Project metadata. |
| `.github/workflows/verify.yml` | Runs `lake check` and `lake comparator --paranoid` on Linux. |

Build with `lake exe cache get`, then `lake build Challenge Solution`. The two checkers need Linux
because they use `bwrap`. Licensed under Apache-2.0.
