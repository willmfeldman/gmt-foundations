/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.BV.CoareaMeasure
public import GMTFoundations.Defs.FreeDiscontinuity
import GMTFoundations.BV.OuterRegular
import GMTFoundations.FreeDiscontinuity.ApproxLimit
import GMTFoundations.FreeDiscontinuity.JumpStructure
import GMTFoundations.Perimeter.ReducedBoundary

/-!
# The jump part of `|Du|`

Let `U ⊆ ℝⁿ` be open, `n ≥ 2`, and `u` locally integrable with locally finite
variation on `U` (no measurability beyond that is assumed: the proofs pass to a measurable
representative, `exists_measurable_ae_eq_on_of_locallyIntegrableOn`, `jumpSize_eq_of_ae_eq_on`).
Write `μ = bvMeasure U u = |Du|⌊U`, `E_t = {u > t}`, `S_u = jumpSet u = {u^∧ < u^∨}`
(Federer's approximate discontinuity set). This file proves the measure identity of the
Federer–Vol'pert theorem (AFP Ch. 3; EG §5.9, fine properties of BV functions):

  `|Du|⌊S_u = (u^∨ - u^∧) ℋ^{n-1}⌊(S_u ∩ U)`.

## Main results

* `jumpSize u x = (u^∨(x) - u^∧(x))⁺ ∈ [0, ∞]` (`EReal` subtraction) and
  `jumpSize_eq_volume`: it is the Lebesgue measure of the interval of levels
  `{t | u^∧(x) < t < u^∨(x)}`; `measurable_jumpSize`, `jumpSize_eq_zero_of_notMem_jumpSet`.
* `sigmaFinite_hausdorffN_restrict_jumpSet`: `ℋ^{n-1}⌊(S_u ∩ U)` is σ-finite.
* `bvMeasure_eq_setLIntegral_jumpSize`: for Borel `B ⊆ S_u ∩ U`,
  `|Du|(B) = ∫_B (u^∨ - u^∧) dℋ^{n-1}`.
* `bvMeasure_restrict_jumpSet_eq`: the measure form
  `|Du|⌊S_u = (ℋ^{n-1}⌊(S_u ∩ U)).withDensity (jumpSize u)`.

## Proof (EG §5.9; AFP Ch. 3 via the coarea formula, Thm 3.40)

For Borel `B ⊆ S_u ∩ U`:
1. `μ B = ∫⁻ t, ℋ^{n-1}(B ∩ ∂ᵉE_t)` (coarea formula on Borel sets, `BV/CoareaMeasure.lean`).
2. `x ∈ ∂ᵉE_t` when `u^∧(x) < t < u^∨(x)`, and `x ∉ ∂ᵉE_t` when `t ∉ [u^∧(x), u^∨(x)]`
   (`mem_essentialBoundary_of_apLiminf_lt_lt_apLimsup`, `le_apLimsup_of_mem_essentialBoundary`,
   `apLiminf_le_of_mem_essentialBoundary`). Since `ℋ^{n-1}⌊B` is σ-finite, only
   countably many levels `t` have `ℋ^{n-1}(B ∩ {u^∨ = t}) > 0` or `ℋ^{n-1}(B ∩ {u^∧ = t}) > 0`;
   for all other `t`, `ℋ^{n-1}(B ∩ ∂ᵉE_t) = ℋ^{n-1}({x ∈ B | u^∧(x) < t < u^∨(x)})`.
3. Tonelli on the Borel set `{(x, t) | u^∧(x) < t < u^∨(x)}` turns
   `∫⁻ t, ℋ^{n-1}({x ∈ B | u^∧(x) < t < u^∨(x)})` into `∫⁻_B |{t | u^∧ < t < u^∨}| dℋ^{n-1}`.

σ-finiteness: `S_u ⊆ ⋃_{τ ∈ T} ∂ᵉE_τ` for a countable dense `T`
(`exists_mem_dense_between`), chosen (`exists_countable_dense_goodLevels`) among
the levels for which `ℋ^{n-1}(W_k ∩ ∂ᵉE_τ) < ∞` on every set `W_k` of an exhaustion of `U`;
by the coarea formula this holds for a.e. level.

## Implementation notes

Our `S_u` is Federer's approximate discontinuity set and the membership facts in step 2 hold at
**every** point (they are statements about densities of the sets `E_t`), so the approximate
jump-point structure of `ℋ^{n-1}`-a.e. point of `S_u` (`JumpStructure.lean`, AFP Ch. 3 first
part) is not needed for the measure identity. The jump size may be `⊤` (e.g. where `u^∨ = ⊤`); this
is allowed by the identity.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Thm 3.40, Thm 3.78.
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  CRC Press, 2015, §5.9.
-/

open MeasureTheory Set Filter
open scoped ENNReal

@[expose] public noncomputable section

namespace GMTFoundations

variable {n : ℕ} {U : Set (Rn n)} {u : Rn n → ℝ}

/-! ### The jump size -/

/-- The Lebesgue measure of an interval with `EReal` endpoints:
`|{t ∈ ℝ | a < t < b}| = (b - a)⁺`, with `EReal` subtraction (`⊤ - ⊤ = ⊥ - ⊥ = ⊥`). -/
theorem volume_setOf_ereal_lt_lt (a b : EReal) :
    volume {t : ℝ | a < t ∧ (t : EReal) < b} = (b - a).toENNReal := by
  induction a using EReal.rec with
  | bot =>
    induction b using EReal.rec with
    | bot => simp
    | coe y =>
      have : {t : ℝ | (⊥ : EReal) < t ∧ (t : EReal) < y} = Iio y := by
        ext t; simp [EReal.coe_lt_coe_iff]
      rw [this, Real.volume_Iio, EReal.coe_sub_bot]; rfl
    | top =>
      have : {t : ℝ | (⊥ : EReal) < t ∧ (t : EReal) < ⊤} = univ := by
        ext t; simp
      rw [this, Real.volume_univ, EReal.top_sub_bot]; rfl
  | coe x =>
    induction b using EReal.rec with
    | bot => simp
    | coe y =>
      have : {t : ℝ | (x : EReal) < t ∧ (t : EReal) < y} = Ioo x y := by
        ext t; simp [EReal.coe_lt_coe_iff]
      rw [this, Real.volume_Ioo, ← EReal.coe_sub]
      rfl
    | top =>
      have : {t : ℝ | (x : EReal) < t ∧ (t : EReal) < ⊤} = Ioi x := by
        ext t; simp [EReal.coe_lt_coe_iff]
      rw [this, Real.volume_Ioi, EReal.top_sub_coe]; rfl
  | top => simp

/-- The **jump size** `u^∨(x) - u^∧(x) ∈ [0, ∞]` (`EReal` subtraction, then the positive part).
It is the length of the interval of levels `t` with `u^∧(x) < t < u^∨(x)` (`jumpSize_eq_volume`)
and vanishes off `S_u` (`jumpSize_eq_zero_of_notMem_jumpSet`). -/
def jumpSize (u : Rn n → ℝ) (x : Rn n) : ℝ≥0∞ :=
  (apLimsup u x - apLiminf u x).toENNReal

/-- `jumpSize u x = |{t | u^∧(x) < t < u^∨(x)}|`. -/
theorem jumpSize_eq_volume (u : Rn n → ℝ) (x : Rn n) :
    jumpSize u x = volume {t : ℝ | apLiminf u x < t ∧ (t : EReal) < apLimsup u x} :=
  (volume_setOf_ereal_lt_lt _ _).symm

/-- The jump size vanishes off the jump set. -/
theorem jumpSize_eq_zero_of_notMem_jumpSet {x : Rn n} (hx : x ∉ jumpSet u) : jumpSize u x = 0 := by
  rw [jumpSize_eq_volume]
  refine measure_mono_null (fun t ht ↦ ?_) measure_empty
  exact hx (ht.1.trans ht.2)

/-- The region `{(x, t) | u^∧(x) < t < u^∨(x)}` between the approximate limits is Borel. -/
theorem measurableSet_setOf_apLiminf_lt_lt_apLimsup (u : Rn n → ℝ) :
    MeasurableSet {p : Rn n × ℝ | apLiminf u p.1 < p.2 ∧ (p.2 : EReal) < apLimsup u p.1} :=
  (measurableSet_lt ((measurable_apLiminf u).comp measurable_fst)
    (measurable_coe_real_ereal.comp measurable_snd)).inter
    (measurableSet_lt (measurable_coe_real_ereal.comp measurable_snd)
      ((measurable_apLimsup u).comp measurable_fst))

/-- `jumpSize u` is Borel measurable. -/
theorem measurable_jumpSize (u : Rn n → ℝ) : Measurable (jumpSize u) := by
  set P := {p : Rn n × ℝ | apLiminf u p.1 < p.2 ∧ (p.2 : EReal) < apLimsup u p.1}
  have hP : MeasurableSet P := measurableSet_setOf_apLiminf_lt_lt_apLimsup u
  have h := (measurable_one.indicator hP).lintegral_prod_right' (ν := (volume : Measure ℝ))
  convert h using 1
  funext x
  rw [jumpSize_eq_volume]
  exact (lintegral_indicator_one (measurable_prodMk_left hP)).symm

/-! ### σ-finiteness and the jump formula for measurable functions -/

/-- σ-finiteness of `ℋ^{n-1}⌊(S_u ∩ U)` for measurable `u`: `S_u ∩ U` is covered by countably
many sets `W_k ∩ ∂ᵉ{u > τ}` of finite `ℋ^{n-1}` measure. -/
private theorem sigmaFinite_hausdorffN_restrict_jumpSet_of_measurable (hn : 2 ≤ n) (hU : IsOpen U)
    (hum : Measurable u) (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u) :
    SigmaFinite ((hausdorffN n (n - 1)).restrict (jumpSet u ∩ U)) := by
  obtain ⟨W, hWo, hWc, hWU, -, hWun⟩ := exists_monotone_isOpen_isCompact_closure_iUnion_eq hU
  have hfin : ∀ k, ∀ᵐ t : ℝ,
      hausdorffN n (n - 1) (W k ∩ essentialBoundary {x | t < u x}) < ∞ := by
    intro k
    have hWU' : W k ⊆ U := subset_closure.trans (hWU k)
    refine ae_lt_top' (aemeasurable_hausdorffN_inter_essentialBoundary_of_isOpen hn hU hum hu hv
      (hWo k) hWU') ?_
    rw [← bvMeasure_eq_lintegral_hausdorffN_of_isOpen hn hU hum hu hv (hWo k) hWU']
    exact ((measure_mono subset_closure).trans_lt
      (bvMeasure_lt_top_of_isCompact (hWc k) (hWU k))).ne
  obtain ⟨T, hTc, hTd, hT⟩ := exists_countable_dense_goodLevels (ae_all_iff.2 hfin)
  set C : ℝ × ℕ → Set (Rn n) := fun p ↦ W p.2 ∩ essentialBoundary {x | p.1 < u x}
  set I : Set (ℝ × ℕ) := T ×ˢ univ
  have hcover : jumpSet u ∩ U ⊆ ⋃ p ∈ I, C p := by
    rintro x ⟨hxS, hxU⟩
    obtain ⟨τ, hτT, h1, h2⟩ := exists_mem_dense_between hTd hxS
    rw [← hWun] at hxU
    obtain ⟨k, hk⟩ := mem_iUnion.1 hxU
    exact mem_biUnion (x := (τ, k)) ⟨hτT, mem_univ k⟩ ⟨hk,
      mem_essentialBoundary_of_apLiminf_lt_lt_apLimsup
        (measurableSet_lt measurable_const hum).nullMeasurableSet h1 h2⟩
  refine Measure.sigmaFinite_of_countable (S := insert (⋃ p ∈ I, C p)ᶜ (C '' I))
    (((hTc.prod countable_univ).image C).insert _) ?_ ?_
  · rintro s (rfl | ⟨p, hp, rfl⟩)
    · rw [Measure.restrict_apply' ((measurableSet_jumpSet u).inter hU.measurableSet)]
      refine lt_of_eq_of_lt (measure_mono_null (fun x hx ↦ hx.1 (hcover hx.2)) measure_empty)
        ENNReal.zero_lt_top
    · exact (Measure.restrict_apply_le _ _).trans_lt (hT p.1 hp.1 p.2)
  · rw [sUnion_insert, sUnion_image]
    exact compl_union_self _

/-- The jump formula on Borel sets for measurable `u` (coarea, level counting, Tonelli). -/
private theorem bvMeasure_eq_setLIntegral_jumpSize_of_measurable (hn : 2 ≤ n) (hU : IsOpen U)
    (hum : Measurable u) (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u)
    {B : Set (Rn n)} (hB : MeasurableSet B) (hBS : B ⊆ jumpSet u ∩ U) :
    bvMeasure U u B = ∫⁻ x in B, jumpSize u x ∂hausdorffN n (n - 1) := by
  have := sigmaFinite_hausdorffN_restrict_jumpSet_of_measurable hn hU hum hu hv
  set m := (hausdorffN n (n - 1)).restrict B
  have : SigmaFinite m := Measure.sigmaFinite_of_le _ (Measure.restrict_mono hBS le_rfl)
  -- Step 2: for all levels outside a countable set, `∂ᵉE_t ∩ B` is `{u^∧ < t < u^∨} ∩ B` up to
  -- an `ℋ^{n-1}`-null set.
  have hc1 : {s : EReal | 0 < m {x | apLimsup u x = s}}.Countable :=
    Measure.countable_meas_level_set_pos (measurable_apLimsup u)
  have hc2 : {s : EReal | 0 < m {x | apLiminf u x = s}}.Countable :=
    Measure.countable_meas_level_set_pos (measurable_apLiminf u)
  have hnull : volume ((fun t : ℝ ↦ (t : EReal)) ⁻¹'
      ({s | 0 < m {x | apLimsup u x = s}} ∪ {s | 0 < m {x | apLiminf u x = s}})) = 0 :=
    ((hc1.union hc2).preimage EReal.coe_injective).measure_zero _
  have hae : ∀ᵐ t : ℝ, hausdorffN n (n - 1) (B ∩ essentialBoundary {x | t < u x}) =
      m {x | apLiminf u x < t ∧ (t : EReal) < apLimsup u x} := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with t ht
    simp only [mem_preimage, mem_union, mem_ofPred_eq, not_or, not_lt, nonpos_iff_eq_zero] at ht
    obtain ⟨h1, h2⟩ := ht
    have hE : NullMeasurableSet {x | t < u x} volume :=
      (measurableSet_lt measurable_const hum).nullMeasurableSet
    rw [inter_comm, ← Measure.restrict_apply (measurableSet_essentialBoundary _)]
    refine le_antisymm ?_ (measure_mono fun x hx ↦
      mem_essentialBoundary_of_apLiminf_lt_lt_apLimsup hE hx.1 hx.2)
    calc m (essentialBoundary {x | t < u x})
        ≤ m ({x | apLiminf u x < t ∧ (t : EReal) < apLimsup u x} ∪
            ({x | apLimsup u x = t} ∪ {x | apLiminf u x = t})) := by
          refine measure_mono fun x hx ↦ ?_
          rcases (le_apLimsup_of_mem_essentialBoundary hx).lt_or_eq with h | h
          · rcases (apLiminf_le_of_mem_essentialBoundary hx).lt_or_eq with h' | h'
            · exact Or.inl ⟨h', h⟩
            · exact Or.inr (Or.inr h')
          · exact Or.inr (Or.inl h.symm)
      _ ≤ m {x | apLiminf u x < t ∧ (t : EReal) < apLimsup u x} +
            (m {x | apLimsup u x = t} + m {x | apLiminf u x = t}) :=
          (measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _)
      _ = m {x | apLiminf u x < t ∧ (t : EReal) < apLimsup u x} := by
          rw [h1, h2, add_zero, add_zero]
  -- Step 1 (coarea) and step 3 (Tonelli).
  set P := {p : Rn n × ℝ | apLiminf u p.1 < p.2 ∧ (p.2 : EReal) < apLimsup u p.1}
  have hP : MeasurableSet P := measurableSet_setOf_apLiminf_lt_lt_apLimsup u
  rw [bvMeasure_eq_lintegral_hausdorffN_essentialBoundary hn hU hum hu hv hB
    (hBS.trans inter_subset_right), lintegral_congr_ae hae]
  calc ∫⁻ t : ℝ, m {x | apLiminf u x < t ∧ (t : EReal) < apLimsup u x}
      = ∫⁻ t, ∫⁻ x, P.indicator 1 (x, t) ∂m := lintegral_congr fun t ↦
        (lintegral_indicator_one (measurable_prodMk_right hP)).symm
    _ = ∫⁻ x, ∫⁻ t, P.indicator 1 (x, t) ∂volume ∂m :=
        (lintegral_lintegral_swap (f := fun x t ↦ P.indicator 1 (x, t))
          (measurable_one.indicator hP).aemeasurable).symm
    _ = ∫⁻ x, jumpSize u x ∂m := lintegral_congr fun x ↦ by
        rw [jumpSize_eq_volume]
        exact lintegral_indicator_one (measurable_prodMk_left hP)

/-! ### Measurable representatives -/

/-- **Locality of the jump size**: functions that agree a.e. on an open set `V` have the same
jump size at every point of `V`. -/
theorem jumpSize_eq_of_ae_eq_on {V : Set (Rn n)} {w : Rn n → ℝ} (hV : IsOpen V)
    (h : ∀ᵐ y ∂volume, y ∈ V → u y = w y) {x : Rn n} (hx : x ∈ V) :
    jumpSize u x = jumpSize w x := by
  have hd := hasDensity_setOf_ne_of_ae_eq_on (hasDensity_compl_zero_of_isOpen hV hx) h
  rw [jumpSize, jumpSize, apLimsup_congr_of_hasDensity_ne hd, apLiminf_congr_of_hasDensity_ne hd]

/-- A locally integrable `u` with locally finite variation on the open `U` agrees a.e. on `U`
with a measurable `w` that has the same derivative measure and the same jump set in `U`. -/
theorem exists_measurable_ae_eq_on_of_locallyIntegrableOn (hU : IsOpen U)
    (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u) :
    ∃ w : Rn n → ℝ, Measurable w ∧ (∀ᵐ y ∂volume, y ∈ U → u y = w y) ∧
      LocallyIntegrableOn w U ∧ HasLocallyFiniteVariation U w ∧ bvMeasure U w = bvMeasure U u ∧
      jumpSet w ∩ U = jumpSet u ∩ U := by
  have hum := hu.aestronglyMeasurable.aemeasurable
  have hr : u =ᵐ[volume.restrict U] hum.mk u := hum.ae_eq_mk
  have hw : ∀ᵐ y ∂volume, y ∈ U → u y = hum.mk u y := (ae_restrict_iff' hU.measurableSet).1 hr
  refine ⟨hum.mk u, hum.measurable_mk, hw, hu.congr hr, fun K hK hKU ↦ ?_,
    (bvMeasure_congr_ae hU hr).symm, (jumpSet_inter_eq_of_ae_eq_on hU hw).symm⟩
  obtain ⟨V, hV, hKV, hVU, hfin⟩ := hv K hK hKU
  exact ⟨V, hV, hKV, hVU,
    by rwa [← totalVariationOn_congr_ae_restrict (ae_restrict_of_ae_restrict_of_subset hVU hr)]⟩

/-! ### The jump formula -/

/-- **`ℋ^{n-1}⌊(S_u ∩ U)` is σ-finite** (AFP Ch. 3; EG §5.9). For `u` locally integrable with
locally finite variation on the open `U` (`n ≥ 2`), `S_u ∩ U` is covered by countably many sets
`W_k ∩ ∂ᵉ{u > τ}` of finite `ℋ^{n-1}` measure. -/
theorem sigmaFinite_hausdorffN_restrict_jumpSet (hn : 2 ≤ n) (hU : IsOpen U)
    (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u) :
    SigmaFinite ((hausdorffN n (n - 1)).restrict (jumpSet u ∩ U)) := by
  obtain ⟨w, hwm, -, hwi, hwv, -, hJ⟩ := exists_measurable_ae_eq_on_of_locallyIntegrableOn hU hu hv
  rw [← hJ]
  exact sigmaFinite_hausdorffN_restrict_jumpSet_of_measurable hn hU hwm hwi hwv

/-- **The jump formula on Borel sets** (AFP Ch. 3; EG §5.9): for `u` locally integrable with
locally finite variation on the open `U` (`n ≥ 2`) and Borel `B ⊆ S_u ∩ U`,
`|Du|(B) = ∫_B (u^∨ - u^∧) dℋ^{n-1}`. -/
theorem bvMeasure_eq_setLIntegral_jumpSize (hn : 2 ≤ n) (hU : IsOpen U)
    (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u) {B : Set (Rn n)}
    (hB : MeasurableSet B) (hBS : B ⊆ jumpSet u ∩ U) :
    bvMeasure U u B = ∫⁻ x in B, jumpSize u x ∂hausdorffN n (n - 1) := by
  obtain ⟨w, hwm, hw, hwi, hwv, hμ, hJ⟩ :=
    exists_measurable_ae_eq_on_of_locallyIntegrableOn hU hu hv
  rw [← hμ, bvMeasure_eq_setLIntegral_jumpSize_of_measurable hn hU hwm hwi hwv hB (hJ ▸ hBS)]
  exact setLIntegral_congr_fun hB fun x hx ↦ (jumpSize_eq_of_ae_eq_on hU hw (hBS hx).2).symm

/-- **The jump part of `|Du|`** (Federer–Vol'pert; AFP Ch. 3, EG §5.9): for `u` locally
integrable with locally finite variation on the open `U` (`n ≥ 2`),
`|Du|⌊S_u = (u^∨ - u^∧) ℋ^{n-1}⌊(S_u ∩ U)`. -/
theorem bvMeasure_restrict_jumpSet_eq (hn : 2 ≤ n) (hU : IsOpen U)
    (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u) :
    (bvMeasure U u).restrict (jumpSet u) =
      ((hausdorffN n (n - 1)).restrict (jumpSet u ∩ U)).withDensity (jumpSize u) := by
  ext s hs
  rw [Measure.restrict_apply hs, withDensity_apply _ hs, Measure.restrict_restrict hs,
    ← measure_inter_eq_of_measure_compl bvMeasure_compl, inter_assoc]
  exact bvMeasure_eq_setLIntegral_jumpSize hn hU hu hv
    (hs.inter ((measurableSet_jumpSet u).inter hU.measurableSet)) inter_subset_right

end GMTFoundations
