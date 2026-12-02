# Joint moments and joint cumulants

This companion to [StatProofBook PR #376](https://github.com/StatProofBook/StatProofBook.github.io/pull/376) proves both directions of the moment–cumulant formula from the characteristic function. The final theorem is `JointCumulants.moment_cumulant_relations` in `Cumulants.lean`.

## What the theorem checks

Take a probability space, a vector of `d` real random variables, and a list of `n` coordinates with `1 ≤ n ≤ d`. Each coordinate belongs to `Lᵈ`, expressing the finite absolute moment assumption. The chosen coordinates can repeat. The moment is the expectation of their product, embedded in the complex numbers. The cumulant is the corresponding mixed derivative of the logarithm of their joint characteristic function at zero, multiplied by `i⁻ⁿ`.

The first identity expands a moment as a sum over partitions of products of block cumulants. The second expands a cumulant as a sum of products of block moments. A partition with `k` blocks has coefficient `(-1)^(k-1) * (k-1)!` in the second sum. Mathlib's `OrderedFinpartition` puts blocks in a canonical order by their largest element, so there is one summand per set partition.

The argument uses only the derivatives permitted by the moment assumption. The logarithm is taken near the value 1 of the characteristic function at zero. The forward expansion uses the fact that exponentiating this logarithm recovers the characteristic function in a neighborhood of zero.

## Reproduce

From this directory, using Elan, run

```sh
lake update
lake exe cache get
lake env lean Cumulants.lean
```

The project pins Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The last command checks the source and prints

```text
'JointCumulants.moment_cumulant_relations' depends on axioms: [propext, Classical.choice, Quot.sound]
```
