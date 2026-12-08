/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.FreeDiscontinuity.Closure.Compactness
public import GMTFoundations.FreeDiscontinuity.SBVStructure
public import GMTFoundations.FreeDiscontinuity.SBVGluing
public import GMTFoundations.FreeDiscontinuity.SBVCalculus
public import GMTFoundations.FreeDiscontinuity.Closure
public import GMTFoundations.FreeDiscontinuity.Coarea

/-!
# Unconditional versions of the `GSBV` toolkit theorems

Each theorem of the free-discontinuity toolkit that was proved conditionally on one of the five
statements of `Statements/FreeDiscontinuity.lean` (`hR : …Statement …`, theorem names ending in
`_of_statements`) is restated here without that hypothesis, using the proofs `sbvCompactness`,
`sbvDiffuseCoarea`, `sbvGluing` and `sbvLipschitzComp`. The unconditional name is the conditional
one with the suffix dropped, except in two cases where that name was already taken:

* `IsGSBV.truncate_of_nonneg` (real level `m ≥ 0`; `IsGSBV.truncate` is the natural-level version);
* `IsSBVLoc.memLp_apGrad_of_bounded` (the bounded-`U`, `L^∞`-bound version; `IsSBVLoc.memLp_apGrad`
  is the one in `Closure/Prelim.lean`).

The statements are identical to the `_of_statements` ones minus the statement hypotheses; see
those theorems (in `Coarea.lean`, `GSBV.lean`, `Closure.lean`) for the mathematical commentary.

## Main results
* `IsSBVLoc.isGSBV`
* `IsGSBV.isSBVLoc_clamp`
* `IsGSBV.isSBVLoc_truncate`
* `IsGSBV.truncate_of_nonneg`
* `IsSBVLoc.memLp_apGrad_of_bounded`
* `IsGSBVp.memLp_apGrad`
* `hausdorffN_jumpSet_inter_le_liminf`
* `exists_subseq_tendstoWeakLp_apGrad_truncate`
* `tendstoWeakLp_apGrad_truncate`
* `isGSBVp_of_tendstoInMeasure`
* `exists_tendstoInMeasure_of_bounded_SBV`
* `isSBVLoc_glue`
* `lintegral_hausdorffN_essentialBoundary_diff_jumpSet_le`
-/

@[expose] public noncomputable section

namespace GMTFoundations

open MeasureTheory Metric Set Filter Topology Function
open scoped NNReal ENNReal RealInnerProductSpace

/-! ### From `GSBV.lean` -/

section GSBV

variable {n : ℕ} {U V W : Set (Rn n)} {u v w : Rn n → ℝ} {p : ℝ}

/-- Unconditional form of `IsSBVLoc.isGSBV_of_statements`. -/
theorem IsSBVLoc.isGSBV (hn : 2 ≤ n)
    (hU : IsOpen U) (hv : IsSBVLoc U v) : IsGSBV U v :=
  IsSBVLoc.isGSBV_of_statements sbvLipschitzComp hn hU hv

/-- Unconditional form of `IsGSBV.isSBVLoc_clamp_of_statements`. -/
theorem IsGSBV.isSBVLoc_clamp (hn : 2 ≤ n)
    (hU : IsOpen U) (hu : IsGSBV U u) (a b : ℝ) :
    IsSBVLoc U (fun y => max a (min (u y) b)) :=
  IsGSBV.isSBVLoc_clamp_of_statements sbvLipschitzComp hn hU hu a b

/-- Unconditional form of `IsGSBV.isSBVLoc_truncate_of_statements`. -/
theorem IsGSBV.isSBVLoc_truncate (hn : 2 ≤ n)
    (hU : IsOpen U) (hu : IsGSBV U u) (k : ℝ) : IsSBVLoc U (GMTFoundations.truncate k u) :=
  IsGSBV.isSBVLoc_truncate_of_statements sbvLipschitzComp hn hU hu k

/-- Unconditional form of `IsGSBV.truncate_of_statements`. -/
theorem IsGSBV.truncate_of_nonneg (hn : 2 ≤ n)
    (hU : IsOpen U) (hu : IsGSBV U u) {m : ℝ} (hm : 0 ≤ m) :
    IsGSBV U (GMTFoundations.truncate m u) :=
  IsGSBV.truncate_of_statements sbvLipschitzComp hn hU hu hm

end GSBV

/-! ### From `Closure.lean` -/

section Closure

variable {n : ℕ} {p : ℝ} {U : Set (Rn n)} {u : ℕ → Rn n → ℝ} {u₀ : Rn n → ℝ} {C : ℝ}

/-- Unconditional form of `IsSBVLoc.memLp_apGrad_of_statements`. -/
theorem IsSBVLoc.memLp_apGrad_of_bounded (hn : 2 ≤ n)
    (hp : 1 < p) (hU : IsOpen U) (hUb : Bornology.IsBounded U) {v : Rn n → ℝ} (hv : IsSBVLoc U v)
    {M C : ℝ} (hM : ∀ᵐ x ∂(volume.restrict U), |v x| ≤ M)
    (hgrad : ∫⁻ x in U, ‖apGrad v x‖ₑ ^ p ≤ ENNReal.ofReal C)
    (hjump : hausdorffN n (n - 1) (jumpSet v ∩ U) ≤ ENNReal.ofReal C) :
    MemLp (apGrad v) (ENNReal.ofReal p) (volume.restrict U) :=
  IsSBVLoc.memLp_apGrad_of_statements sbvCompactness hn hp hU hUb hv hM hgrad hjump

/-- Unconditional form of `IsGSBVp.memLp_apGrad_of_statements`. -/
theorem IsGSBVp.memLp_apGrad (hn : 2 ≤ n)
    (hp : 1 < p) (hU : IsOpen U) (hUb : Bornology.IsBounded U) {u : Rn n → ℝ}
    (hu : IsGSBVp U p u) : MemLp (apGrad u) (ENNReal.ofReal p) (volume.restrict U) :=
  IsGSBVp.memLp_apGrad_of_statements sbvCompactness hn hp hU hUb hu

/-- Unconditional form of `hausdorffN_jumpSet_inter_le_liminf_of_statements`. -/
theorem hausdorffN_jumpSet_inter_le_liminf (hn : 2 ≤ n) (hp : 1 < p) (hUb : Bornology.IsBounded U)
    {u : ℕ → Rn n → ℝ} {u₀ : Rn n → ℝ} (hu : ∀ k, IsGSBV U (u k))
    (hconv : TendstoInMeasure (volume.restrict U) u atTop u₀) {C : ℝ}
    (hgrad : ∀ k, ∫⁻ x in U, ‖apGrad (u k) x‖ₑ ^ p ≤ ENNReal.ofReal C)
    {A : Set (Rn n)} (hA : IsOpen A) (hAU : A ⊆ U) :
    hausdorffN n (n - 1) (jumpSet u₀ ∩ A) ≤
      liminf (fun k => hausdorffN n (n - 1) (jumpSet (u k) ∩ A)) atTop :=
  hausdorffN_jumpSet_inter_le_liminf_of_statements sbvCompactness hn hp hUb hu hconv hgrad hA hAU

/-- Unconditional form of
`exists_subseq_tendstoWeakLp_apGrad_truncate_of_statements`. -/
theorem exists_subseq_tendstoWeakLp_apGrad_truncate
    (hn : 2 ≤ n) (hp : 1 < p) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) (hu : ∀ k, IsGSBV U (u k))
    (hconv : TendstoInMeasure (volume.restrict U) u atTop u₀)
    (hgrad : ∀ k, ∫⁻ x in U, ‖apGrad (u k) x‖ₑ ^ p ≤ ENNReal.ofReal C)
    (hjump : ∀ k, hausdorffN n (n - 1) (jumpSet (u k) ∩ U) ≤ ENNReal.ofReal C) (m : ℕ)
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    ∃ χ : ℕ → ℕ, Tendsto χ atTop atTop ∧ IsSBVLoc U (truncate m u₀) ∧
      TendstoWeakLp p U (fun k => apGrad (truncate m (u (ψ (χ k))))) (apGrad (truncate m u₀)) :=
  exists_subseq_tendstoWeakLp_apGrad_truncate_of_statements sbvCompactness hn hp hU hUb hu
    hconv hgrad hjump m hψ

/-- Unconditional form of `tendstoWeakLp_apGrad_truncate_of_statements`. -/
theorem tendstoWeakLp_apGrad_truncate
    (hn : 2 ≤ n) (hp : 1 < p) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hu : ∀ k, IsGSBV U (u k)) (hconv : TendstoInMeasure (volume.restrict U) u atTop u₀)
    (hgrad : ∀ k, ∫⁻ x in U, ‖apGrad (u k) x‖ₑ ^ p ≤ ENNReal.ofReal C)
    (hjump : ∀ k, hausdorffN n (n - 1) (jumpSet (u k) ∩ U) ≤ ENNReal.ofReal C) (m : ℕ) :
    IsSBVLoc U (truncate m u₀) ∧
      TendstoWeakLp p U (fun k => apGrad (truncate m (u k))) (apGrad (truncate m u₀)) :=
  tendstoWeakLp_apGrad_truncate_of_statements sbvCompactness hn hp hU hUb hu hconv hgrad hjump m

/-- Unconditional form of `isGSBVp_of_tendstoInMeasure_of_statements`. -/
theorem isGSBVp_of_tendstoInMeasure
    (hn : 2 ≤ n) (hp : 1 < p) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hu : ∀ k, IsGSBV U (u k)) (hconv : TendstoInMeasure (volume.restrict U) u atTop u₀)
    (hgrad : ∀ k, ∫⁻ x in U, ‖apGrad (u k) x‖ₑ ^ p ≤ ENNReal.ofReal C)
    (hjump : ∀ k, hausdorffN n (n - 1) (jumpSet (u k) ∩ U) ≤ ENNReal.ofReal C) :
    IsGSBVp U p u₀ ∧
      ∫⁻ x in U, ‖apGrad u₀ x‖ₑ ^ p ≤ liminf (fun k => ∫⁻ x in U, ‖apGrad (u k) x‖ₑ ^ p) atTop ∧
      hausdorffN n (n - 1) (jumpSet u₀ ∩ U) ≤
        liminf (fun k => hausdorffN n (n - 1) (jumpSet (u k) ∩ U)) atTop ∧
      TendstoWeakLp p U (fun k => apGrad (u k)) (apGrad u₀) :=
  isGSBVp_of_tendstoInMeasure_of_statements sbvCompactness hn hp hU hUb hu hconv hgrad hjump

/-- Unconditional form of
`exists_tendstoInMeasure_of_bounded_SBV_of_statements`. -/
theorem exists_tendstoInMeasure_of_bounded_SBV
    (hn : 2 ≤ n) (hp : 1 < p) (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {v : ℕ → Rn n → ℝ} {M C : ℝ} (hv : ∀ k, IsSBVLoc U (v k))
    (hM : ∀ k, ∀ᵐ x ∂(volume.restrict U), |v k x| ≤ M)
    (hgrad : ∀ k, ∫⁻ x in U, ‖apGrad (v k) x‖ₑ ^ p ≤ ENNReal.ofReal C)
    (hjump : ∀ k, hausdorffN n (n - 1) (jumpSet (v k) ∩ U) ≤ ENNReal.ofReal C) :
    ∃ (φ : ℕ → ℕ) (v₀ : Rn n → ℝ), StrictMono φ ∧ IsSBVLoc U v₀ ∧
      (∀ᵐ x ∂(volume.restrict U), |v₀ x| ≤ M) ∧
      Tendsto (fun k => ∫⁻ x in U, ‖v (φ k) x - v₀ x‖ₑ) atTop (𝓝 0) ∧
      TendstoInMeasure (volume.restrict U) (fun k => v (φ k)) atTop v₀ ∧
      TendstoWeakLp p U (fun k => apGrad (v (φ k))) (apGrad v₀) ∧
      ∫⁻ x in U, ‖apGrad v₀ x‖ₑ ^ p ≤
        liminf (fun k => ∫⁻ x in U, ‖apGrad (v (φ k)) x‖ₑ ^ p) atTop ∧
      ∀ A : Set (Rn n), IsOpen A → A ⊆ U →
        hausdorffN n (n - 1) (jumpSet v₀ ∩ A) ≤
          liminf (fun k => hausdorffN n (n - 1) (jumpSet (v (φ k)) ∩ A)) atTop :=
  exists_tendstoInMeasure_of_bounded_SBV_of_statements sbvCompactness hn hp hU hUb hv hM hgrad hjump

end Closure

/-! ### From `Coarea.lean` -/

section Coarea

variable {n : ℕ} {U : Set (Rn n)} {u : Rn n → ℝ}

/-- Unconditional form of `isSBVLoc_glue_of_statements`. -/
theorem isSBVLoc_glue (hn : 2 ≤ n) (hU : IsOpen U) (hu : IsGSBV U u)
    {m : ℕ} (E : Fin m → Set (Rn n)) (α c : Fin m → ℝ) {K : ℝ} (hK0 : 0 ≤ K)
    (hE : ∀ i, MeasurableSet (E i)) (hdisj : Pairwise (Function.onFun Disjoint E))
    (hcover : volume (U \ ⋃ i, E i) = 0) (hper : ∀ i, HasLocallyFinitePerimeter U (E i))
    (hK : ∀ i, ∀ᵐ y ∂volume, y ∈ E i → |α i * u y + c i| ≤ K) :
    IsSBVLoc U (glueAffine E α c u) ∧ (∀ᵐ y ∂volume, |glueAffine E α c u y| ≤ K) ∧
      jumpSet (glueAffine E α c u) ∩ U ⊆
        (jumpSet u ∩ U) ∪ ⋃ i, U ∩ essentialBoundary (E i) ∧
      ∀ i, ∀ᵐ x ∂volume, x ∈ E i → apGrad (glueAffine E α c u) x = α i • apGrad u x :=
  isSBVLoc_glue_of_statements sbvGluing sbvLipschitzComp hn hU hu E α c hK0 hE hdisj hcover hper hK

/-- Unconditional form of
`lintegral_hausdorffN_essentialBoundary_diff_jumpSet_le_of_statements`. -/
theorem lintegral_hausdorffN_essentialBoundary_diff_jumpSet_le
    (hn : 2 ≤ n) (hU : IsOpen U) (hu : IsGSBV U u) :
    ∫⁻ t, hausdorffN n (n - 1) ((U ∩ essentialBoundary {y | t < u y}) \ jumpSet u) ≤
      ∫⁻ x in U, ‖apGrad u x‖ₑ :=
  lintegral_hausdorffN_essentialBoundary_diff_jumpSet_le_of_statements sbvDiffuseCoarea hn hU hu

end Coarea

end GMTFoundations
