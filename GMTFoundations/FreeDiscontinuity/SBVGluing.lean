/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.FreeDiscontinuity.SBVCalculus
import GMTFoundations.BV.CoareaGeneral
import GMTFoundations.BV.GoodLevels
import GMTFoundations.FreeDiscontinuity.ApproxLimit
import GMTFoundations.FreeDiscontinuity.DensityCalculus
import GMTFoundations.FreeDiscontinuity.GSBV
import GMTFoundations.FreeDiscontinuity.JumpPart
import GMTFoundations.FreeDiscontinuity.Zigzag
import GMTFoundations.Perimeter.Mollify
import GMTFoundations.Perimeter.ReducedBoundary
import GMTFoundations.Perimeter.SetOps
import GMTFoundations.Perimeter.SetOpsPerimeter
import GMTFoundations.Perimeter.SetOpsSubmodular

/-!
# Gluing bounded SBV functions along a finite Caccioppoli partition

Let `V ⊆ ℝⁿ` be open and bounded, `n ≥ 2`, `E_1, …, E_m` measurable, pairwise disjoint, covering
`V` up to a null set, with `P(E_i; V) < ∞`, and `v_i ∈ SBV(V)` with `|v_i| ≤ M` a.e. on `V`.
Put `w = Σ_i v_i 1_{E_i}`.

## Main results

* `totalVariationOn_glue_le`: the BV bound
  `TV(w; V) ≤ 2M Σ_i P(E_i; V) + Σ_i TV(v_i; V)` (coarea formula, AFP Ch. 3, and the
  perimeter of finite unions of intersections, AFP Ch. 3).
* `bvMeasure_apply_eq_of_ae_eq_of_hasDensity_one`: locality of `|D·|` on density-one points:
  if `u₁ = u₂` a.e. on `E`, then `|Du₁|(B) = |Du₂|(B)` for Borel `B` made of density-one points of
  `E` (Borel coarea formula and locality of `∂ᵉ`).
* `IsSBV.glue_of_measurable`, `IsSBV.glue`, `sbvGluing`: `w ∈ SBV(V)`; the gluing theorem
  (`SBVGluingStatement`, AFP Ch. 3), proved as stated.

## Proof of `w ∈ SBV(V)`

`w ∈ BV(V)` by the bound above. Let `Z ⊆ V \ S_w` be Lebesgue-null. By the partition lemma
(`Perimeter/Partition.lean`) every `x ∈ V` lies in some `∂ᵉE_i` or is a density-one point of some
`E_i`.

* On `V ∩ ⋃_i ∂ᵉE_i`, `ℋ^{n-1}` is finite (it is at most `Σ_i P(E_i; V)`), so `|Dw|` does not
  charge `(V ∩ ⋃_i ∂ᵉE_i) \ S_w` (`DiffuseNull.lean`, AFP Ch. 3).
* On the density-one points `D_i` of `E_i`: `w = v_i` on `E_i`, so `S_w ∩ D_i = S_{v_i} ∩ D_i`
  (locality of approximate limits), and `|Dw| = |Dv_i|` on Borel subsets of `D_i` (locality of
  the coarea formula). A Borel null hull `B ⊆ D_i \ S_{v_i}` of `Z ∩ D_i` is `|Dv_i|`-null since
  `v_i` is SBV.

The proof differs from AFP's, which uses the traces of `v_i` on `∂*E_i`.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Thm 3.40, Prop 3.38, Prop 3.92, Thm 3.84, Def 4.1.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace GMTFoundations

variable {n : ℕ} {V U : Set (Rn n)} {ι : Type*} [Fintype ι]

/-! ### The glued function -/

section Glue

variable {E : ι → Set (Rn n)} {v : ι → Rn n → ℝ}

/-- On `E i` the glued function `Σ_j v_j 1_{E_j}` equals `v i`, if the `E j` are disjoint. -/
theorem glue_apply_of_mem (hdisj : Pairwise (Function.onFun Disjoint E)) {i : ι} {y : Rn n}
    (hy : y ∈ E i) : ∑ j, (E j).indicator (v j) y = v i y := by
  rw [Finset.sum_eq_single i (fun j _ hji => indicator_of_notMem
    (fun hj => (hdisj hji).le_bot ⟨hj, hy⟩) _) (fun h => absurd (Finset.mem_univ i) h),
    indicator_of_mem hy]

/-- Off every `E i` the glued function vanishes. -/
theorem glue_apply_of_forall_notMem {y : Rn n} (hy : ∀ i, y ∉ E i) :
    ∑ j, (E j).indicator (v j) y = 0 :=
  Finset.sum_eq_zero fun j _ => indicator_of_notMem (hy j) _

/-- **The BV bound for gluings** (AFP Ch. 3, first part): for `V` open and bounded, `E_i`
measurable, pairwise disjoint and covering `V` a.e., and measurable `v_i`, locally integrable on
`V`, with `|v_i| ≤ M` a.e. on `V` (`0 ≤ M`),
`TV(Σ_i v_i 1_{E_i}; V) ≤ 2M Σ_i P(E_i; V) + Σ_i TV(v_i; V)`.

Proof: by the coarea formula `TV(w; V) = ∫ P({w > t}; V) dt`; `{w > t} = ⋃_i (E_i ∩ {v_i > t})`
a.e. in `V`, so `P({w > t}; V) ≤ Σ_i (P(E_i; V) + P({v_i > t}; V))` for `|t| ≤ M`, while
`{w > t}` is a.e. empty for `t > M` and a.e. `V` for `t < -M`. -/
theorem totalVariationOn_glue_le (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (hvm : ∀ i, Measurable (v i)) (hvi : ∀ i, LocallyIntegrableOn (v i) V) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i, ∀ᵐ x ∂volume.restrict V, |v i x| ≤ M) (hE : ∀ i, MeasurableSet (E i))
    (hdisj : Pairwise (Function.onFun Disjoint E)) (hcover : volume (V \ ⋃ i, E i) = 0) :
    totalVariationOn V (fun x => ∑ i, (E i).indicator (v i) x) ≤
      (∑ i, totalVariationOn V ((E i).indicator 1)) * ENNReal.ofReal (2 * M) +
        ∑ i, totalVariationOn V (v i) := by
  set w : Rn n → ℝ := fun x => ∑ i, (E i).indicator (v i) x with hw
  have hwm : Measurable w := Finset.measurable_sum _ fun i _ => (hvm i).indicator (hE i)
  have hwb : ∀ᵐ y ∂volume.restrict V, |w y| ≤ M := by
    filter_upwards [ae_all_iff.2 hM] with y hy
    by_cases h : ∃ i, y ∈ E i
    · obtain ⟨i, hi⟩ := h
      rw [hw]
      simp only
      rw [glue_apply_of_mem hdisj hi]
      exact hy i
    · push Not at h
      simp only [hw, glue_apply_of_forall_notMem h, abs_zero]
      exact hM0
  have hfin : IsFiniteMeasure (volume.restrict V) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hVb.measure_lt_top⟩
  have hwi : IntegrableOn w V :=
    (integrable_const M).mono' hwm.aestronglyMeasurable
      (hwb.mono fun y hy => by simpa [Real.norm_eq_abs] using hy)
  rw [totalVariationOn_eq_lintegral_totalVariationOn_superlevel hV hwi.locallyIntegrableOn]
  have hcov : ∀ᵐ y ∂volume.restrict V, ∃ i, y ∈ E i := by
    refine (ae_restrict_iff' hV.measurableSet).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hcover] with y hy hyV
    by_contra hcon
    exact hy ⟨hyV, fun h => hcon (mem_iUnion.1 h)⟩
  -- the pointwise bound
  set C : ℝ≥0∞ := ∑ i, totalVariationOn V ((E i).indicator 1) with hC
  have hpt : ∀ t : ℝ, totalVariationOn V ({y | t < w y}.indicator 1) ≤
      (Icc (-M) M).indicator (fun _ => C) t +
        ∑ i, totalVariationOn V ({y | t < v i y}.indicator 1) := by
    intro t
    by_cases ht : t ∈ Icc (-M) M
    · rw [indicator_of_mem ht]
      have hae : ({y | t < w y}.indicator (1 : Rn n → ℝ)) =ᵐ[volume.restrict V]
          ((⋃ i ∈ (Finset.univ : Finset ι), (E i ∩ {y | t < v i y})).indicator 1) := by
        filter_upwards [hcov] with y ⟨i, hi⟩
        have h1 : w y = v i y := glue_apply_of_mem hdisj hi
        have h2 : (y ∈ {y | t < w y}) ↔
            (y ∈ ⋃ i ∈ (Finset.univ : Finset ι), (E i ∩ {y | t < v i y})) := by
          simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_univ, exists_true_left]
          refine ⟨fun h => ⟨i, hi, (h1 ▸ h : t < v i y)⟩, fun ⟨j, hj, h⟩ => ?_⟩
          have hj1 : w y = v j y := glue_apply_of_mem hdisj hj
          change t < w y
          rw [hj1]; exact h
        by_cases hy : y ∈ {y | t < w y}
        · rw [indicator_of_mem hy, indicator_of_mem (h2.1 hy)]
        · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy (h2.2 h))]
      rw [totalVariationOn_congr_ae_restrict hae]
      refine (totalVariationOn_biUnion_inter_le Finset.univ hV (fun i _ => hE i)
        (fun i _ => measurableSet_lt measurable_const (hvm i))).trans ?_
      rw [Finset.sum_add_distrib]
    · rw [indicator_of_notMem ht, zero_add]
      refine le_trans (le_of_eq ?_) zero_le
      rcases not_and_or.1 ht with h | h
      · -- `t < -M`: `{w > t}` is a.e. everything
        have : ({y | t < w y}.indicator (1 : Rn n → ℝ)) =ᵐ[volume.restrict V] fun _ => (1 : ℝ) := by
          filter_upwards [hwb] with y hy
          have := (abs_le.1 hy).1
          rw [indicator_of_mem (show y ∈ {y | t < w y} by change t < w y; linarith)]
          rfl
        rw [totalVariationOn_congr_ae_restrict this, totalVariationOn_const]
      · -- `t > M`: `{w > t}` is a.e. empty
        have : ({y | t < w y}.indicator (1 : Rn n → ℝ)) =ᵐ[volume.restrict V] fun _ => (0 : ℝ) := by
          filter_upwards [hwb] with y hy
          have := (abs_le.1 hy).2
          rw [indicator_of_notMem (show y ∉ {y | t < w y} by change ¬ t < w y; linarith)]
        rw [totalVariationOn_congr_ae_restrict this, totalVariationOn_const]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Icc),
    lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
    lintegral_finsetSum' _ fun i _ => aemeasurable_totalVariationOn_superlevel hV
      (hvm i).aemeasurable]
  refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun i _ => le_of_eq ?_)
  · congr 2; ring
  · exact (totalVariationOn_eq_lintegral_totalVariationOn_superlevel hV (hvi i)).symm

/-! ### Locality of `|D·|` on density-one points -/

/-- **Locality of the derivative measure on density-one points.** Let `u₁, u₂` be measurable,
locally integrable with locally finite variation on the open `V`, and `E` measurable with
`u₁ = u₂` a.e. on `E`. Then `|Du₁|(B) = |Du₂|(B)` for every Borel set `B` all of whose points
are density-one points of `E` (both sides are `∫ ℋ^{n-1}(B ∩ ∂ᵉ{u > t}) dt` by the coarea formula,
and `∂ᵉ{u₁ > t} ∩ D = ∂ᵉ{u₂ > t} ∩ D` for the density-one points `D` of `E`). -/
theorem bvMeasure_apply_eq_of_ae_eq_of_hasDensity_one {u₁ u₂ : Rn n → ℝ} (hn : 2 ≤ n)
    (hV : IsOpen V) (hm₁ : Measurable u₁) (hi₁ : LocallyIntegrableOn u₁ V)
    (hv₁ : HasLocallyFiniteVariation V u₁) (hm₂ : Measurable u₂)
    (hi₂ : LocallyIntegrableOn u₂ V) (hv₂ : HasLocallyFiniteVariation V u₂) {E : Set (Rn n)}
    (hE : NullMeasurableSet E volume) (h : ∀ᵐ y ∂volume, y ∈ E → u₁ y = u₂ y)
    {B : Set (Rn n)} (hB : MeasurableSet B) (hBE : ∀ x ∈ B, HasDensity E x 1) :
    bvMeasure V u₁ B = bvMeasure V u₂ B := by
  rw [bvMeasure_eq_lintegral_hausdorffN_inter_essentialBoundary hn hV hm₁ hi₁ hv₁ hB,
    bvMeasure_eq_lintegral_hausdorffN_inter_essentialBoundary hn hV hm₂ hi₂ hv₂ hB]
  refine lintegral_congr fun t => ?_
  congr 1
  ext x
  refine and_congr_right fun hxBV => ?_
  have hxB : x ∈ B := hxBV.1
  set A : Set (Rn n) := {y | y ∈ E ∧ u₁ y = u₂ y} with hA
  have hN : volume {y | y ∈ E ∧ u₁ y ≠ u₂ y} = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (h.mono fun y hy hy' => hy'.2 (hy hy'.1))
  have hAc : HasDensity Aᶜ x 0 := by
    refine (((hasDensity_compl_zero_iff hE).2 (hBE x hxB)).union_zero
      (hasDensity_zero_of_measure_eq_zero hN)).mono_zero fun y hy => ?_
    by_cases hyE : y ∈ E
    · refine Or.inr ⟨hyE, fun he => hy ⟨hyE, he⟩⟩
    · exact Or.inl hyE
  refine mem_essentialBoundary_iff_of_inter_eq
    (measurableSet_lt measurable_const hm₁).nullMeasurableSet
    (measurableSet_lt measurable_const hm₂).nullMeasurableSet hAc ?_
  ext y
  simp only [mem_inter_iff, mem_ofPred_eq, hA]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h3 ▸ h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h3 ▸ h1, h2, h3⟩

/-! ### Gluing SBV functions -/

/-- **Gluing in `SBV(V)`** (AFP Ch. 3 with Def 4.1), for measurable `v_i` on a bounded open `V`:
if `v_i ∈ SBV(V)`, `|v_i| ≤ M` a.e. on `V`, and `E_i` are measurable, pairwise disjoint, cover `V`
a.e. and have finite perimeter `P(E_i; V) < ∞`, then `Σ_i v_i 1_{E_i} ∈ SBV(V)`. -/
theorem IsSBV.glue_of_measurable {E : ι → Set (Rn n)} {v : ι → Rn n → ℝ} (hn : 2 ≤ n)
    (hV : IsOpen V) (hVb : Bornology.IsBounded V) (hvm : ∀ i, Measurable (v i))
    (hv : ∀ i, IsSBV V (v i)) {M : ℝ} (hM : ∀ i, ∀ᵐ x ∂volume.restrict V, |v i x| ≤ M)
    (hE : ∀ i, MeasurableSet (E i)) (hdisj : Pairwise (Function.onFun Disjoint E))
    (hcover : volume (V \ ⋃ i, E i) = 0)
    (hT : ∀ i, totalVariationOn V ((E i).indicator 1) ≠ ⊤) :
    IsSBV V (fun x => ∑ i, (E i).indicator (v i) x) := by
  set w : Rn n → ℝ := fun x => ∑ i, (E i).indicator (v i) x with hw
  have hM' : ∀ i, ∀ᵐ x ∂volume.restrict V, |v i x| ≤ max M 0 :=
    fun i => (hM i).mono fun x hx => hx.trans (le_max_left _ _)
  have hwm : Measurable w := Finset.measurable_sum _ fun i _ => (hvm i).indicator (hE i)
  -- `w ∈ BV(V)`
  have hfin : IsFiniteMeasure (volume.restrict V) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hVb.measure_lt_top⟩
  have hwb : ∀ᵐ y ∂volume.restrict V, ‖w y‖ ≤ max M 0 := by
    filter_upwards [ae_all_iff.2 hM'] with y hy
    by_cases h : ∃ i, y ∈ E i
    · obtain ⟨i, hi⟩ := h
      have : w y = v i y := glue_apply_of_mem hdisj hi
      rw [this, Real.norm_eq_abs]
      exact hy i
    · push Not at h
      have : w y = 0 := glue_apply_of_forall_notMem h
      rw [this, norm_zero]
      exact le_max_right _ _
  have hwi : IntegrableOn w V := (integrable_const (max M 0)).mono' hwm.aestronglyMeasurable hwb
  have hTV : totalVariationOn V w < ∞ :=
    (totalVariationOn_glue_le hV hVb hvm (fun i => (hv i).1.1.locallyIntegrableOn)
      (le_max_right M 0) hM' hE hdisj hcover).trans_lt
      (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top
        (ENNReal.sum_lt_top.2 fun i _ => (hT i).lt_top) ENNReal.ofReal_lt_top,
        ENNReal.sum_lt_top.2 fun i _ => (hv i).1.2⟩)
  have hmem : MemBV V w := ⟨hwi, hTV⟩
  have hwli := hwi.locallyIntegrableOn
  have hwlv := hmem.hasLocallyFiniteVariation hV
  have hP : ∀ i, HasLocallyFinitePerimeter V (E i) := fun i =>
    hasLocallyFinitePerimeter_of_totalVariationOn_ne_top hV (hE i) (hT i)
  refine (isSBV_iff_bvMeasure_null hV).2 ⟨hmem, fun Z hZ hZ0 => ?_⟩
  -- the union of the essential boundaries has finite `ℋ^{n-1}` measure in `V`
  set A : Set (Rn n) := V ∩ ⋃ i, essentialBoundary (E i) with hA
  have hAfin : hausdorffN n (n - 1) A ≠ ∞ := by
    have hsum : ∑ i, totalVariationOn V ((E i).indicator 1) < ∞ :=
      ENNReal.sum_lt_top.2 fun i _ => (hT i).lt_top
    refine ne_of_lt (lt_of_le_of_lt ?_ hsum)
    rw [hA, inter_iUnion]
    refine (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ => le_of_eq ?_)
    exact (totalVariationOn_indicator_eq_hausdorffN hn hV (hE i) (hP i) hV subset_rfl).symm
  have hA0 : bvMeasure V w (Z ∩ A) = 0 := by
    refine measure_mono_null (fun x hx => ?_)
      (bvMeasure_diff_jumpSet_eq_zero_of_hausdorffN_ne_top_of_locallyIntegrableOn hn hV hwli hwlv
        inter_subset_left hAfin)
    exact ⟨hx.2, (hZ hx.1).2⟩
  -- the density-one points of each `E i`
  have hD : ∀ i, bvMeasure V w (Z ∩ (V ∩ {x | HasDensity (E i) x 1})) = 0 := by
    intro i
    set D : Set (Rn n) := V ∩ {x | HasDensity (E i) x 1} with hDdef
    have hDm : MeasurableSet D := hV.measurableSet.inter (measurableSet_setOf_hasDensity_one _)
    set T := toMeasurable volume (Z ∩ D) with hTdef
    have hT0 : volume T = 0 := (measure_toMeasurable _).trans (measure_mono_null
      inter_subset_left hZ0)
    set B : Set (Rn n) := (T ∩ D) \ jumpSet (v i) with hB
    have hBm : MeasurableSet B :=
      ((measurableSet_toMeasurable _ _).inter hDm).diff (measurableSet_jumpSet _)
    have hZB : Z ∩ D ⊆ B := fun x hx => by
      refine ⟨⟨subset_toMeasurable volume (Z ∩ D) hx, hx.2⟩, fun hxS => (hZ hx.1).2 ?_⟩
      exact (mem_jumpSet_congr_of_hasDensity_one (hE i).nullMeasurableSet hx.2.2
        (Eventually.of_forall fun y hy => glue_apply_of_mem hdisj hy)).2 hxS
    have hBD : ∀ x ∈ B, HasDensity (E i) x 1 := fun x hx => hx.1.2.2
    have heq := bvMeasure_apply_eq_of_ae_eq_of_hasDensity_one hn hV hwm hwli hwlv (hvm i)
      (hv i).1.1.locallyIntegrableOn ((hv i).1.hasLocallyFiniteVariation hV)
      (hE i).nullMeasurableSet (Eventually.of_forall fun y hy => glue_apply_of_mem hdisj hy)
      hBm hBD
    have hBV : B ⊆ V \ jumpSet (v i) := fun x hx => ⟨hx.1.2.1, hx.2⟩
    have hB0 : volume B = 0 := measure_mono_null (fun x hx => hx.1.1) hT0
    have := ((isSBV_iff_bvMeasure_null hV).1 (hv i)).2 B hBV hB0
    exact measure_mono_null hZB (heq.trans this)
  -- assemble
  refine measure_mono_null (fun x hx => ?_)
    (measure_union_null hA0 (measure_iUnion_null hD))
  obtain h | ⟨i, ⟨-, hi⟩, -⟩ := exists_unique_hasDensity_one_or_mem_essentialBoundary
    (Finset.univ : Finset ι) hV (fun i _ => (hE i).nullMeasurableSet)
    (fun i _ j _ hij => (hdisj hij).aedisjoint) (by simpa using hcover) (hZ hx).1
  · refine Or.inl ⟨hx, (hZ hx).1, ?_⟩
    simpa using h
  · exact Or.inr (mem_iUnion.2 ⟨i, hx, (hZ hx).1, hi⟩)

/-- **Gluing in `SBV(V)`** (AFP Ch. 3 with Def 4.1): `IsSBV.glue_of_measurable` without
measurability of the `v_i` (pass to measurable representatives). -/
theorem IsSBV.glue {E : ι → Set (Rn n)} {v : ι → Rn n → ℝ} (hn : 2 ≤ n) (hV : IsOpen V)
    (hVb : Bornology.IsBounded V) (hv : ∀ i, IsSBV V (v i)) {M : ℝ}
    (hM : ∀ i, ∀ᵐ x ∂volume.restrict V, |v i x| ≤ M) (hE : ∀ i, MeasurableSet (E i))
    (hdisj : Pairwise (Function.onFun Disjoint E)) (hcover : volume (V \ ⋃ i, E i) = 0)
    (hT : ∀ i, totalVariationOn V ((E i).indicator 1) ≠ ⊤) :
    IsSBV V (fun x => ∑ i, (E i).indicator (v i) x) := by
  have hrep : ∀ i, ∃ w : Rn n → ℝ, Measurable w ∧ ∀ᵐ y ∂volume, y ∈ V → v i y = w y :=
    fun i => by
      obtain ⟨w, hwm, hw, -⟩ := exists_measurable_ae_eq_on_of_locallyIntegrableOn hV
        (hv i).1.1.locallyIntegrableOn ((hv i).1.hasLocallyFiniteVariation hV)
      exact ⟨w, hwm, hw⟩
  choose v' hv'm hv'e using hrep
  have hS : ∀ i, IsSBV V (v' i) := fun i => (hv i).congr_ae hV (hv'e i)
  have hM' : ∀ i, ∀ᵐ x ∂volume.restrict V, |v' i x| ≤ M := fun i => by
    filter_upwards [hM i, (ae_restrict_iff' hV.measurableSet).2 (hv'e i)] with y hy hy'
    rw [← hy']; exact hy
  have core := IsSBV.glue_of_measurable hn hV hVb hv'm hS hM' hE hdisj hcover hT
  refine core.congr_ae hV ?_
  filter_upwards [ae_all_iff.2 hv'e] with y hy hyV
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hyi : y ∈ E i
  · rw [indicator_of_mem hyi, indicator_of_mem hyi, hy i hyV]
  · rw [indicator_of_notMem hyi, indicator_of_notMem hyi]

/-- **Gluing along a finite Caccioppoli partition** (`SBVGluingStatement`; AFP Ch. 3 and
Def 4.1), proved as stated. -/
theorem sbvGluing : SBVGluingStatement n := by
  intro hn U hU m v E M hv hM hE hdisj hcover hper V hV hVc
  have hVU : V ⊆ U := subset_closure.trans hVc.2
  refine IsSBV.glue hn hV (hVc.1.isBounded.subset subset_closure) (fun i => hv i V hV hVc)
    (fun i => ae_restrict_of_ae_restrict_of_subset hVU (hM i)) hE hdisj
    (measure_mono_null (sdiff_subset_sdiff_left hVU) hcover) fun i => ?_
  obtain ⟨W, -, hVW, -, hW⟩ := HasLocallyFinitePerimeter.exists_totalVariationOn_ne_top hU (hE i)
    (hper i) hVc.1 hVc.2
  exact ((totalVariationOn_mono (subset_closure.trans hVW) _).trans_lt hW.lt_top).ne

end Glue

end GMTFoundations
