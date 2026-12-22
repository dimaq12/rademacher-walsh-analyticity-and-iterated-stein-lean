# Stein's inequality, R-analyticity of Walsh semigroups and K-convexity: a formally verified account

Lean 4 formalisation (Lean v4.36.0, Mathlib v4.36.0) accompanying the paper
`paper/rademacher_walsh_analyticity_and_iterated_stein.pdf` by Dmitry Serikov.

## Results

Let `X` be a complex Banach space and `1 < p < ∞`. The dyadic Stein inequality in `L^p(X)` with constant `K` bounds random sums of
conditional expectations with respect to the coordinate filtrations of the cubes `{-1,1}^N`. The Walsh number operator `Δ_N` acts on the
Walsh function `w_A` as multiplication by `|A|`.

* The dyadic Stein inequality with constant `K` is equivalent to the `R`-boundedness of `{e^{-tΔ_N} : t ≥ 0}` with constant `K`
  for all `N`, and to that of `{λ(λ - Δ_N)⁻¹ : λ < 0}` with constant `K` for all `N` (in the Rademacher-sign, `L^p`-moment normalisation
  used here, without an extra factor of `2`, as compared with the Steinhaus `L^2`-normalisation in arXiv:2611.12645v1).
* It implies that `{e^{-zΔ_N} : |Im z| ≤ δ Re z}` is `R`-bounded with constant `M`, where `δ > 0` and `M` depend on `p` and `K` only, and that
  the operators `Δ_N` are `R`-sectorial of an angle below `π/2`, uniformly in `N`.
* It implies that the Rademacher projections are bounded uniformly in `N` (`K`-convexity).
* The Stein property is self-dual (at the exponent `2`).
* The dyadic Stein inequality with constant `K` is equivalent to all iterated triangular contraction inequalities with the same constant
  `K`, for every number of iterations.
* The upper randomised inequality for dyadic martingale differences implies the dyadic Stein inequality with the same constant. At the
  exponent `2`, this upper inequality for `X` and for its dual together are equivalent to the UMD inequality for `X`.

These theorems are known; they are due to van Neerven (arXiv:2611.12645v1, arXiv:2609.04974v1), Pisier, Bourgain, Eskenazis, Garling and others, as
described in the introduction of the paper. The repository gives a self-contained proof that uses no theorem from the literature as a hypothesis. In particular
the lower bound for `I + S`, on which the analyticity depends, is derived from Stein's inequality directly.

The library also contains the remark (arXiv:2611.12645v1, Corollary 3.6) that the two statements "every space with the Stein property is UMD⁺" and "every space with the Stein property
is UMD" are equivalent; both statements are false by the counterexample of arXiv:2612.17125v2, which is not formalised here.

## What is formalised

| Module | Content |
|---|---|
| `Averages`, `Walsh`, `SteinChains` | averages over cubes, Walsh functions and multipliers, `SteinBound`, `SteinBound.chain` |
| `IteratedTriangular` | `steinBound_iff_iteratedTriangular` |
| `SignGap`, `SignDecay` | `exists_sign_gap`, `exists_radBound` |
| `LowerBound` | `norm_le_of_convexCombination` |
| `Tuples`, `RealTime` | `SteinBound.realTime`, `exists_lower_bound` |
| `InverseLaplace`, `SymbolBounds`, `Contraction` | resolvent, derivative and complex times for symbols; the contraction principle |
| `WalshSemigroup` | the operators; `walshSemigroup_R_analytic`, `numberOp_R_sectorial` |
| `Recovery` | `steinBound_iff_semigroupRBound`, `steinBound_iff_resolventRBound`, `stein_tfae` |
| `KConvexity` | `exists_kConvexity`, `hasStein_dual_iff` |
| `RandomizedUmd` | `UmdPlusBound.stein`, `hasUmd_iff_hasUmdPlus_and_dual`, `forall_stein_umdPlus_iff_forall_stein_umd` |

The module `InverseLaplace` is taken over from the author's repository
[cosine-norm-gap-and-pisier-semigroup-lean](https://github.com/dimaq12/cosine-norm-gap-and-pisier-semigroup-lean), and some elementary lemmas of `Averages` are
adapted from [martingale-extrapolation-and-twisted-stein-lean](https://github.com/dimaq12/martingale-extrapolation-and-twisted-stein-lean).

## Verification

```
lake exe cache get
lake build
lake env lean AxiomAudit.lean
lake env lean scripts/EnvironmentInventory.lean | python3 scripts/declaration_inventory.py
python3 scripts/verify_walsh_analyticity_and_iterated_stein.py
```

All declarations depend on no axioms other than `propext`, `Classical.choice` and `Quot.sound`. The fourth command compares the
declarations of the compiled library with `AxiomAudit.lean` and with the list in the paper. The Python script (mpmath) checks explicit identities on small cubes.

Licence: Apache-2.0.
