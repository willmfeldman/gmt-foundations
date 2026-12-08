/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Defs.FreeDiscontinuity

/-!
# Statements: five theorems about SBV and GSBV functions

Five classical results on `SBV` and `GSBV^p` functions from Ambrosio–Fusco–Pallara (AFP) and
Dal Maso–Francfort–Toader (DMFT) (full references below), stated in this library's vocabulary.

**All five are proved**: `sbvCompactness`, `sbvDiffuseCoarea`, `sbvGluing`, `sbvLipschitzComp` and
`gsbvSobolevShift` (in `FreeDiscontinuity/`). The toolkit theorems that take them as hypotheses
(`hR : FooStatement n`, names ending in `_of_statements`) have unconditional versions in
`FreeDiscontinuity/Unconditional.lean`.

* `SBVCompactnessStatement`: Ambrosio's SBV compactness and closure with an `L^∞` bound
  (AFP Ch. 4), localized to open subsets.
* `SBVDiffuseCoareaStatement`: the coarea formula for the diffuse part of an SBV function
  (AFP Ch. 3 with Thm 3.83 and Def 4.1).
* `SBVGluingStatement`: gluing bounded SBV functions along a finite Caccioppoli partition
  stays in SBV (AFP Ch. 3).
* `SBVLipschitzCompStatement`: Lipschitz images of SBV functions are SBV (AFP Ch. 3,
  3.99).
* `GSBVSobolevShiftStatement`: subtracting a `W^{1,p}` function preserves `GSBV^p`, the jump
  set up to `ℋ^{n-1}`-null sets, and the approximate gradient up to the weak gradient (DMFT).

## Translation notes

* AFP's statements use the jump set `J_u`; these use `S_u = jumpSet u`. For BV
  functions `ℋ^{n-1}(S_u \ J_u) = 0` (AFP Ch. 3), so every `ℋ^{n-1}` measure is unchanged.
* All five assume `2 ≤ n`: the proofs use `|Dχ_E| = ℋ^{n-1}⌊∂ᵉE`
  (`IsGaussGreenPair.eq_hausdorffN_restrict`), which this library proves for `n ≥ 2`.

## Statement pattern

As in `Statements/Perimeter.lean`: `FooStatement n` is the `∀`-closure of the theorem over all
its binders except the dimension (and the exponent `p`, where there is one).

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000.
* G. Dal Maso, G. A. Francfort, R. Toader, Quasistatic crack growth in nonlinear elasticity,
  Arch. Ration. Mech. Anal. 176 (2005), 165–225.
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  CRC Press, Boca Raton, 2015.
-/

@[expose] public noncomputable section

namespace GMTFoundations

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

set_option linter.unusedVariables false in
/-- **SBV compactness with an `L^∞` bound** (Ambrosio; AFP Ch. 4). Let `U ⊆ ℝⁿ` be
bounded and open, `1 < p`, and let `v k ∈ SBV_loc(U)` satisfy `|v k| ≤ M` a.e. on `U`,
`∫_U |∇v k|ᵖ ≤ C` and `ℋ^{n-1}(S_{v k} ∩ U) ≤ C`. Then a subsequence converges in `L¹(U)` to some
`v₀ ∈ SBV_loc(U)`, its approximate gradients converge weakly in `Lᵖ(U)` to `∇v₀`, and
`ℋ^{n-1}(S_{v₀} ∩ A) ≤ liminf ℋ^{n-1}(S_{v k} ∩ A)` along the subsequence for every open
`A ⊆ U`. AFP state the lower semicontinuity on `U`; on an open `A ⊆ U` it follows by applying the
closure theorem on `A`. **Proved: `sbvCompactness` in
`FreeDiscontinuity/Closure/Compactness.lean`.** -/
def SBVCompactnessStatement (n : ℕ) (p : ℝ) : Prop :=
  ∀ (hn : 2 ≤ n) (hp : 1 < p) {U : Set (Rn n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (v : ℕ → Rn n → ℝ) (M C : ℝ) (hv : ∀ k, IsSBVLoc U (v k))
    (hM : ∀ k, ∀ᵐ x ∂(volume.restrict U), |v k x| ≤ M)
    (hgrad : ∀ k, ∫⁻ x in U, ‖apGrad (v k) x‖ₑ ^ p ≤ ENNReal.ofReal C)
    (hjump : ∀ k, hausdorffN n (n - 1) (jumpSet (v k) ∩ U) ≤ ENNReal.ofReal C),
    ∃ (φ : ℕ → ℕ) (v₀ : Rn n → ℝ), StrictMono φ ∧ IsSBVLoc U v₀ ∧
      Tendsto (fun k => ∫⁻ x in U, ‖v (φ k) x - v₀ x‖ₑ) atTop (𝓝 0) ∧
      TendstoWeakLp p U (fun k => apGrad (v (φ k))) (apGrad v₀) ∧
      ∀ A : Set (Rn n), IsOpen A → A ⊆ U →
        hausdorffN n (n - 1) (jumpSet v₀ ∩ A) ≤
          liminf (fun k => hausdorffN n (n - 1) (jumpSet (v (φ k)) ∩ A)) atTop

set_option linter.unusedVariables false in
/-- **Diffuse coarea for SBV.** For `v ∈ SBV_loc(U)`, the part of the level-set boundaries
off the jump set carries at most the gradient energy:
`∫_ℝ ℋ^{n-1}((U ∩ ∂ᵉ{v > t}) \ S_v) dt ≤ ∫_U |∇v|`. This combines the coarea formula
(AFP Ch. 3) with the Calderón–Zygmund identification of the absolutely continuous part of `Dv`
(AFP Ch. 3) and the absence of a Cantor part (AFP Ch. 4); in fact equality holds.
**Proved: `sbvDiffuseCoarea` in
`FreeDiscontinuity/SBVStructure.lean`.** -/
def SBVDiffuseCoareaStatement (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) {U : Set (Rn n)} (hU : IsOpen U) (v : Rn n → ℝ) (hv : IsSBVLoc U v),
    ∫⁻ t, hausdorffN n (n - 1) ((U ∩ essentialBoundary {y | t < v y}) \ jumpSet v) ≤
      ∫⁻ x in U, ‖apGrad v x‖ₑ

set_option linter.unusedVariables false in
/-- **Gluing along a finite Caccioppoli partition.** Let `v 0, …, v (m-1) ∈ SBV_loc(U)` be
bounded by `M` a.e. on `U`, and let `E 0, …, E (m-1)` be measurable, pairwise disjoint, of locally
finite perimeter in `U`, and cover `U` up to a null set. Then `Σ_i v_i 1_{E_i} ∈ SBV_loc(U)`
(AFP Ch. 3). **Proved: `sbvGluing` in
`FreeDiscontinuity/SBVGluing.lean`.** -/
def SBVGluingStatement (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) {U : Set (Rn n)} (hU : IsOpen U) {m : ℕ} (v : Fin m → Rn n → ℝ)
    (E : Fin m → Set (Rn n)) (M : ℝ) (hv : ∀ i, IsSBVLoc U (v i))
    (hM : ∀ i, ∀ᵐ x ∂(volume.restrict U), |v i x| ≤ M)
    (hE : ∀ i, MeasurableSet (E i)) (hdisj : Pairwise (Function.onFun Disjoint E))
    (hcover : volume (U \ ⋃ i, E i) = 0) (hper : ∀ i, HasLocallyFinitePerimeter U (E i)),
    IsSBVLoc U (fun x => ∑ i, (E i).indicator (v i) x)

set_option linter.unusedVariables false in
/-- **Lipschitz chain rule in SBV.** If `v ∈ SBV_loc(U)` and `φ : ℝ → ℝ` is Lipschitz then
`φ ∘ v ∈ SBV_loc(U)` (AFP Ch. 3). **Proved: `sbvLipschitzComp` in
`FreeDiscontinuity/SBVCalculus.lean`.** -/
def SBVLipschitzCompStatement (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) {U : Set (Rn n)} (hU : IsOpen U) (v : Rn n → ℝ) (φ : ℝ → ℝ) (L : ℝ≥0)
    (hφ : LipschitzWith L φ) (hv : IsSBVLoc U v),
    IsSBVLoc U (φ ∘ v)

set_option linter.unusedVariables false in
/-- **Sobolev perturbations of `GSBV^p` functions.** For `1 < p`, `u ∈ GSBV^p(U)` and
`h ∈ W^{1,p}(U)` with weak gradient `G`: `u - h ∈ GSBV^p(U)`, the jump sets of `u - h` and `u`
agree in `U` up to an `ℋ^{n-1}`-null set, and `∇(u - h) = ∇u - G` a.e. on `U`
(Dal Maso–Francfort–Toader, `GSBV^p` is a vector space; Evans–Gariepy §6.1).
**Proved: `gsbvSobolevShift` in
`FreeDiscontinuity/SobolevShift.lean`.** -/
def GSBVSobolevShiftStatement (n : ℕ) (p : ℝ) : Prop :=
  ∀ (hn : 2 ≤ n) (hp : 1 < p) {U : Set (Rn n)} (hU : IsOpen U) (u h : Rn n → ℝ)
    (G : Rn n → Rn n) (hu : IsGSBVp U p u) (hh : MemW1p U p h G),
    IsGSBVp U p (u - h) ∧
      hausdorffN n (n - 1) (symmDiff (jumpSet (u - h)) (jumpSet u) ∩ U) = 0 ∧
      ∀ᵐ x ∂(volume.restrict U), apGrad (u - h) x = apGrad u x - G x

end GMTFoundations
