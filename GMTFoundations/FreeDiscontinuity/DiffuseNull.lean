/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.BV.CoareaMeasure
public import GMTFoundations.Defs.FreeDiscontinuity
import GMTFoundations.FreeDiscontinuity.ApproxLimit
import GMTFoundations.FreeDiscontinuity.JumpStructure
import GMTFoundations.Perimeter.ReducedBoundary

/-!
# Null sets for the diffuse part of `|Du|`

For `u` measurable, locally integrable with locally finite variation on an open `U ⊆ ℝⁿ`
(`n ≥ 2`), `μ = bvMeasure U u = |Du|⌊U`, `S_u = jumpSet u` and `ũ = apLimsup u`
(`= apLiminf u` off `S_u`). The diffuse part `μ⌊(U \ S_u)` does not charge:

* sets `A` on which `ℋ^{n-1}` is σ-finite (AFP Ch. 3, for `|Dᵈu|`):
  `bvMeasure_diff_jumpSet_eq_zero_of_sigmaFinite`,
  `bvMeasure_diff_jumpSet_eq_zero_of_hausdorffN_ne_top`;
* preimages `ũ⁻¹(N)` of Lebesgue-null `N ⊆ ℝ` (AFP Ch. 3):
  `bvMeasure_preimage_null_eq_zero`, `bvMeasure_preimage_countable_eq_zero`.

Together with `bvMeasure_null_of_hausdorffN_null` (AFP Ch. 3, `BV/CoareaMeasure.lean`)
these are the three null-set facts of AFP Ch. 3.

Both proofs use the coarea formula on Borel sets
(`bvMeasure_eq_lintegral_hausdorffN_inter_essentialBoundary`) and the pure lemma
`apLimsup_eq_of_mem_essentialBoundary_of_notMem_jumpSet` (`JumpStructure.lean`): if `x ∉ S_u` and
`x ∈ ∂ᵉ{u > t}` then `ũ(x) = t`. So the level sets `{ũ = t}` carry the integrands, and they are
disjoint in `t`.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Prop 3.92.
-/

open MeasureTheory Set Filter
open scoped ENNReal

public section

namespace GMTFoundations

variable {n : ℕ} {U : Set (Rn n)} {u : Rn n → ℝ}

/-- **The diffuse part does not charge `ℋ^{n-1}`-σ-finite sets** (AFP Ch. 3): if `A` is
Borel and `ℋ^{n-1}⌊A` is σ-finite, then `|Du|(A \ S_u) = 0`. -/
theorem bvMeasure_diff_jumpSet_eq_zero_of_sigmaFinite (hn : 2 ≤ n) (hU : IsOpen U)
    (hum : Measurable u) (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u)
    {A : Set (Rn n)} (hA : MeasurableSet A) [SigmaFinite ((hausdorffN n (n - 1)).restrict A)] :
    bvMeasure U u (A \ jumpSet u) = 0 := by
  set m := (hausdorffN n (n - 1)).restrict A
  have hcount : {s : EReal | 0 < m {x | apLimsup u x = s}}.Countable :=
    Measure.countable_meas_level_set_pos (measurable_apLimsup u)
  have hnull : volume ((fun t : ℝ ↦ (t : EReal)) ⁻¹' {s | 0 < m {x | apLimsup u x = s}}) = 0 :=
    (hcount.preimage EReal.coe_injective).measure_zero _
  rw [bvMeasure_eq_lintegral_hausdorffN_inter_essentialBoundary hn hU hum hu hv
    (hA.diff (measurableSet_jumpSet u))]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with t ht
  have h0 : m {x | apLimsup u x = t} = 0 := nonpos_iff_eq_zero.1 (not_lt.1 ht)
  rw [Measure.restrict_apply (show MeasurableSet {x | apLimsup u x = (t : EReal)} from
    measurable_apLimsup u (measurableSet_singleton _))] at h0
  refine measure_mono_null (fun x hx ↦ ?_) h0
  exact ⟨(apLimsup_eq_of_mem_essentialBoundary_of_notMem_jumpSet hx.2 hx.1.1.2).1, hx.1.1.1⟩

/-- **The diffuse part does not charge sets of finite `ℋ^{n-1}` measure**: if
`ℋ^{n-1}(A) < ∞` then `|Du|(A \ S_u) = 0` (any `A ⊆ ℝⁿ`). -/
theorem bvMeasure_diff_jumpSet_eq_zero_of_hausdorffN_ne_top (hn : 2 ≤ n) (hU : IsOpen U)
    (hum : Measurable u) (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u)
    {A : Set (Rn n)} (hA : hausdorffN n (n - 1) A ≠ ∞) :
    bvMeasure U u (A \ jumpSet u) = 0 := by
  set T := toMeasurable (hausdorffN n (n - 1)) A
  have : IsFiniteMeasure ((hausdorffN n (n - 1)).restrict T) :=
    ⟨by rw [Measure.restrict_apply_univ, measure_toMeasurable]; exact hA.lt_top⟩
  exact measure_mono_null (sdiff_subset_sdiff_left (subset_toMeasurable (hausdorffN n (n - 1)) A))
    (bvMeasure_diff_jumpSet_eq_zero_of_sigmaFinite hn hU hum hu hv
      (measurableSet_toMeasurable (hausdorffN n (n - 1)) A))

/-- **Preimages of Lebesgue-null value sets** (AFP Ch. 3): if `N ⊆ ℝ` is Lebesgue-null,
then `|Du|({x ∉ S_u | ũ(x) ∈ N}) = 0`, `ũ = apLimsup u`. -/
theorem bvMeasure_preimage_null_eq_zero (hn : 2 ≤ n) (hU : IsOpen U) (hum : Measurable u)
    (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u) {N : Set ℝ}
    (hN : volume N = 0) :
    bvMeasure U u (apLimsup u ⁻¹' ((↑) '' N) \ jumpSet u) = 0 := by
  set N' := toMeasurable volume N
  have hN'0 : volume N' = 0 := (measure_toMeasurable N).trans hN
  have hD'm : MeasurableSet (apLimsup u ⁻¹' ((↑) '' N') \ jumpSet u) :=
    (measurable_apLimsup u (EReal.measurableEmbedding_coe.measurableSet_image.2
      (measurableSet_toMeasurable _ N))).diff (measurableSet_jumpSet u)
  refine measure_mono_null
    (sdiff_subset_sdiff_left (preimage_mono (image_mono (subset_toMeasurable volume N)))) ?_
  rw [bvMeasure_eq_lintegral_hausdorffN_inter_essentialBoundary hn hU hum hu hv hD'm]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN'0] with t ht
  refine measure_mono_null (fun x hx ↦ ?_) measure_empty
  obtain ⟨⟨⟨⟨s, hs, hsx⟩, hS⟩, -⟩, hxE⟩ := hx
  have hxt := (apLimsup_eq_of_mem_essentialBoundary_of_notMem_jumpSet hxE hS).1
  rw [← hsx] at hxt
  exact ht (EReal.coe_injective hxt ▸ hs)

/-- Countable value sets (e.g. `εℤ`): `|Du|({x ∉ S_u | ũ(x) ∈ N}) = 0` for countable `N ⊆ ℝ`. -/
theorem bvMeasure_preimage_countable_eq_zero (hn : 2 ≤ n) (hU : IsOpen U) (hum : Measurable u)
    (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u) {N : Set ℝ}
    (hN : N.Countable) :
    bvMeasure U u (apLimsup u ⁻¹' ((↑) '' N) \ jumpSet u) = 0 :=
  bvMeasure_preimage_null_eq_zero hn hU hum hu hv (hN.measure_zero _)

end GMTFoundations
