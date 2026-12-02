# The arcsine density

This Lean companion verifies the density theorem in [StatProofBook PR #375](https://github.com/StatProofBook/StatProofBook.github.io/pull/375).

The final theorem, `Arcsine.arcsine_density`, starts with Mathlib's `betaMeasure (1/2) (1/2)`. For any real endpoints `a < b`, its pushforward by `u ↦ a + (b-a)*u` equals Lebesgue measure weighted by the proposed density. The density is zero at both endpoints and outside the interval. The theorem assumes only the ordering of the endpoints.

Two intermediate results isolate the endpoint issue. `Arcsine.total_mass` proves the integral from `a` to `b` equals one despite the endpoint singularities. `Arcsine.lower_mass` recovers the CDF by integrating up to any real cutoff.

## Reproduce

From this directory with Elan installed, run

```sh
lake update
lake exe cache get
lake env lean Arcsine.lean
```

The Lean version is pinned in `lean-toolchain` and the Mathlib commit in `lakefile.toml`. The last command checks every declaration and prints the axiom audit of the final theorem.

```text
'Arcsine.arcsine_density' depends on axioms: [propext, Classical.choice, Quot.sound]
```
