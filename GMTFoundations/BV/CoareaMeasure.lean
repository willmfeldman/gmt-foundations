/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.BV.PairVariation
public import GMTFoundations.Defs.GMT
import GMTFoundations.BV.CoareaGeneral
import GMTFoundations.BV.GoodLevels
import GMTFoundations.Perimeter.ReducedBoundary
import GMTFoundations.Perimeter.SetOps

/-!
# The coarea formula for `|Du|` on Borel sets

For `u` measurable, locally integrable with locally finite variation on an open `U ⊆ ℝⁿ`
(`n ≥ 2`), write `μ = bvMeasure U u = |Du|⌊U` and `E_t = {u > t}`. The coarea formula
(Fleming–Rishel; AFP Ch. 3; EG Thm 5.9) says

  `μ B = ∫_ℝ ℋ^{n-1}(B ∩ ∂ᵉE_t) dt` for every Borel `B ⊆ U`.

`BV/CoareaGeneral.lean` proves it for open `B` with the perimeter `P(E_t; B)` in place of
`ℋ^{n-1}(B ∩ ∂ᵉE_t)` (`totalVariationOn_eq_lintegral_totalVariationOn_superlevel`). For almost every
`t` the set `E_t` has locally finite perimeter in `U` (`ae_hasLocallyFinitePerimeter_superlevel`),
and then `P(E_t; V) = ℋ^{n-1}(V ∩ ∂ᵉE_t)` (`totalVariationOn_indicator_eq_hausdorffN`, the structure
theorem), so the two integrands agree a.e.; Federer's criterion for the remaining levels is not
needed. The extension to Borel sets is a Dynkin (π-λ) argument on open sets `W ⋐ U` of finite
`μ`-measure, followed by an exhaustion of `U`.

## Main results

* `bvMeasure_eq_lintegral_hausdorffN_of_isOpen`: the formula on open `V ⊆ U`.
* `aemeasurable_hausdorffN_inter_essentialBoundary`,
  `bvMeasure_eq_lintegral_hausdorffN_inter_essentialBoundary`: for every Borel `B`,
  `t ↦ ℋ^{n-1}(B ∩ U ∩ ∂ᵉE_t)` is a.e.-measurable and
  `μ B = ∫⁻ t, ℋ^{n-1}(B ∩ U ∩ ∂ᵉE_t)`.
* `bvMeasure_eq_lintegral_hausdorffN_essentialBoundary`: the same for Borel `B ⊆ U`, without
  the `∩ U`.
* `bvMeasure_null_of_hausdorffN_null`, `bvMeasure_absolutelyContinuous_hausdorffN`
  (AFP Ch. 3): `|Du|` does not charge `ℋ^{n-1}`-null sets.

The Borel measurability of `S_u`, `u^∨`, `u^∧` needed to apply these to `B ∩ S_u` is
`measurableSet_jumpSet`, `measurable_apLimsup`, `measurable_apLiminf`
(`FreeDiscontinuity/ApproxLimit.lean`; they hold for every `u`).

## Implementation notes

Measurability in `t` is only almost-everywhere measurability: `BV/CoareaGeneral.lean` proves
`AEMeasurable (fun t ↦ P(E_t; V))`, and the two integrands agree only for a.e. `t`.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Thm 3.40, Lemma 3.76.
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  CRC Press, Boca Raton, 2015, Thm 5.9.
-/

open MeasureTheory Set Filter
open scoped ENNReal

public section

namespace GMTFoundations

variable {n : ℕ} {U : Set (Rn n)} {u : Rn n → ℝ}

/-- On compactly contained open sets, `u` has finite variation. -/
private theorem totalVariationOn_ne_top_of_compactlyContained (hU : IsOpen U)
    (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u) {V : Set (Rn n)}
    (hV : IsOpen V) (hVc : CompactlyContained V U) : totalVariationOn V u ≠ ⊤ := by
  rw [← bvMeasure_apply_of_isOpen hU hu hv hV (subset_closure.trans hVc.2)]
  exact ((measure_mono subset_closure).trans_lt (bvMeasure_lt_top_of_isCompact hVc.1 hVc.2)).ne

/-- For a.e. `t`, the perimeter of `{u > t}` in an open `V ⊆ U` is `ℋ^{n-1}(V ∩ ∂ᵉ{u > t})`. -/
private theorem ae_totalVariationOn_superlevel_eq (hn : 2 ≤ n) (hU : IsOpen U)
    (hum : Measurable u) (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u)
    {V : Set (Rn n)} (hV : IsOpen V) (hVU : V ⊆ U) :
    ∀ᵐ t : ℝ, totalVariationOn V ({x | t < u x}.indicator 1) =
      hausdorffN n (n - 1) (V ∩ essentialBoundary {x | t < u x}) := by
  filter_upwards [ae_hasLocallyFinitePerimeter_superlevel hU hum hu
    fun W hW hWc ↦ totalVariationOn_ne_top_of_compactlyContained hU hu hv hW hWc] with t ht
  exact totalVariationOn_indicator_eq_hausdorffN hn hU (measurableSet_lt measurable_const hum) ht
    hV hVU

/-- **The coarea formula on open sets** (AFP Ch. 3, EG Thm 5.9): for open `V ⊆ U`,
`|Du|(V) = ∫⁻ t, ℋ^{n-1}(V ∩ ∂ᵉ{u > t})`. -/
theorem bvMeasure_eq_lintegral_hausdorffN_of_isOpen (hn : 2 ≤ n) (hU : IsOpen U)
    (hum : Measurable u) (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u)
    {V : Set (Rn n)} (hV : IsOpen V) (hVU : V ⊆ U) :
    bvMeasure U u V = ∫⁻ t, hausdorffN n (n - 1) (V ∩ essentialBoundary {x | t < u x}) := by
  rw [bvMeasure_apply_of_isOpen hU hu hv hV hVU,
    totalVariationOn_eq_lintegral_totalVariationOn_superlevel hV (hu.mono_set hVU)]
  exact lintegral_congr_ae (ae_totalVariationOn_superlevel_eq hn hU hum hu hv hV hVU)

/-- On open `V ⊆ U`, `t ↦ ℋ^{n-1}(V ∩ ∂ᵉ{u > t})` is a.e.-measurable. -/
theorem aemeasurable_hausdorffN_inter_essentialBoundary_of_isOpen (hn : 2 ≤ n) (hU : IsOpen U)
    (hum : Measurable u) (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u)
    {V : Set (Rn n)} (hV : IsOpen V) (hVU : V ⊆ U) :
    AEMeasurable fun t ↦ hausdorffN n (n - 1) (V ∩ essentialBoundary {x | t < u x}) :=
  (aemeasurable_totalVariationOn_superlevel hV hum.aemeasurable).congr
    (ae_totalVariationOn_superlevel_eq hn hU hum hu hv hV hVU)

/-- The coarea formula and a.e.-measurability on `B ∩ W`, `B` Borel, `W ⊆ U` open with
`|Du|(W) < ∞` (Dynkin's π-λ theorem from the open sets). -/
private theorem coarea_inter_of_ne_top (hn : 2 ≤ n) (hU : IsOpen U) (hum : Measurable u)
    (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u) {W : Set (Rn n)}
    (hW : IsOpen W) (hWU : W ⊆ U) (hWfin : bvMeasure U u W ≠ ∞) {B : Set (Rn n)}
    (hB : MeasurableSet B) :
    AEMeasurable (fun t ↦ hausdorffN n (n - 1) (B ∩ W ∩ essentialBoundary {x | t < u x})) ∧
      bvMeasure U u (B ∩ W) =
        ∫⁻ t, hausdorffN n (n - 1) (B ∩ W ∩ essentialBoundary {x | t < u x}) := by
  have hWm := aemeasurable_hausdorffN_inter_essentialBoundary_of_isOpen hn hU hum hu hv hW hWU
  have hWeq := bvMeasure_eq_lintegral_hausdorffN_of_isOpen hn hU hum hu hv hW hWU
  have hmeas : ∀ (C : Set (Rn n)) (t : ℝ), MeasurableSet C →
      MeasurableSet (C ∩ W ∩ essentialBoundary {x | t < u x}) := fun C t hC ↦
    (hC.inter hW.measurableSet).inter (measurableSet_essentialBoundary _)
  induction B, hB using MeasurableSet.induction_on_open with
  | isOpen B hB =>
    exact ⟨aemeasurable_hausdorffN_inter_essentialBoundary_of_isOpen hn hU hum hu hv
      (hB.inter hW) (inter_subset_right.trans hWU),
      bvMeasure_eq_lintegral_hausdorffN_of_isOpen hn hU hum hu hv (hB.inter hW)
        (inter_subset_right.trans hWU)⟩
  | compl B hBm ih =>
    obtain ⟨hgm, hgeq⟩ := ih
    have hfin : ∀ᵐ t : ℝ, hausdorffN n (n - 1) (W ∩ essentialBoundary {x | t < u x}) < ∞ :=
      ae_lt_top' hWm (hWeq ▸ hWfin)
    have hsub : ∀ t : ℝ, B ∩ W ∩ essentialBoundary {x | t < u x} ⊆
        W ∩ essentialBoundary {x | t < u x} := fun t x hx ↦ ⟨hx.1.2, hx.2⟩
    have hae : (fun t ↦ hausdorffN n (n - 1) (Bᶜ ∩ W ∩ essentialBoundary {x | t < u x})) =ᵐ[volume]
        fun t ↦ hausdorffN n (n - 1) (W ∩ essentialBoundary {x | t < u x}) -
          hausdorffN n (n - 1) (B ∩ W ∩ essentialBoundary {x | t < u x}) := by
      filter_upwards [hfin] with t ht
      rw [← measure_sdiff (hsub t) (hmeas B t hBm).nullMeasurableSet
        ((measure_mono (hsub t)).trans_lt ht).ne]
      congr 1
      ext x
      simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
      tauto
    have hBW : bvMeasure U u (B ∩ W) ≠ ∞ :=
      ((measure_mono inter_subset_right).trans_lt hWfin.lt_top).ne
    refine ⟨(hWm.sub hgm).congr hae.symm, ?_⟩
    rw [lintegral_congr_ae hae, lintegral_sub' hgm (hgeq ▸ hBW)
      (Eventually.of_forall fun t ↦ measure_mono (hsub t)), ← hWeq, ← hgeq,
      ← measure_sdiff inter_subset_right (hBm.inter hW.measurableSet).nullMeasurableSet hBW]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]
    tauto
  | iUnion f hdisj hfm ih =>
    have hsum : ∀ t : ℝ,
        hausdorffN n (n - 1) ((⋃ i, f i) ∩ W ∩ essentialBoundary {x | t < u x}) =
          ∑' i, hausdorffN n (n - 1) (f i ∩ W ∩ essentialBoundary {x | t < u x}) := fun t ↦ by
      rw [iUnion_inter, iUnion_inter]
      exact measure_iUnion (fun i j hij ↦ (hdisj hij).mono
        (inter_subset_left.trans inter_subset_left) (inter_subset_left.trans inter_subset_left))
        fun i ↦ hmeas (f i) t (hfm i)
    simp_rw [hsum]
    refine ⟨AEMeasurable.tsum fun i ↦ (ih i).1, ?_⟩
    rw [iUnion_inter, measure_iUnion (fun i j hij ↦ (hdisj hij).mono inter_subset_left
      inter_subset_left) fun i ↦ (hfm i).inter hW.measurableSet,
      lintegral_tsum fun i ↦ (ih i).1]
    exact tsum_congr fun i ↦ (ih i).2

/-- The coarea formula on Borel sets, with its measurability statement (exhaustion of `U`). -/
private theorem coarea_inter (hn : 2 ≤ n) (hU : IsOpen U) (hum : Measurable u)
    (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u) {B : Set (Rn n)}
    (hB : MeasurableSet B) :
    AEMeasurable (fun t ↦ hausdorffN n (n - 1) (B ∩ U ∩ essentialBoundary {x | t < u x})) ∧
      bvMeasure U u B =
        ∫⁻ t, hausdorffN n (n - 1) (B ∩ U ∩ essentialBoundary {x | t < u x}) := by
  obtain ⟨W, hWo, hWc, hWU, hWmono, hWun⟩ := exists_monotone_isOpen_isCompact_closure_iUnion_eq hU
  have hWfin : ∀ k, bvMeasure U u (W k) ≠ ∞ := fun k ↦
    ((measure_mono subset_closure).trans_lt (bvMeasure_lt_top_of_isCompact (hWc k) (hWU k))).ne
  have hloc := fun k ↦ coarea_inter_of_ne_top hn hU hum hu hv (hWo k)
    (subset_closure.trans (hWU k)) (hWfin k) hB
  have hsets : ∀ t : ℝ, Monotone fun k ↦ B ∩ W k ∩ essentialBoundary {x | t < u x} :=
    fun t i j hij ↦ inter_subset_inter_left _ (inter_subset_inter_right _ (hWmono hij))
  have hsup : ∀ t : ℝ, hausdorffN n (n - 1) (B ∩ U ∩ essentialBoundary {x | t < u x}) =
      ⨆ k, hausdorffN n (n - 1) (B ∩ W k ∩ essentialBoundary {x | t < u x}) := fun t ↦ by
    rw [← (hsets t).measure_iUnion, ← hWun, inter_iUnion, iUnion_inter]
  simp_rw [hsup]
  refine ⟨AEMeasurable.iSup fun k ↦ (hloc k).1, ?_⟩
  have hBW : Monotone fun k ↦ B ∩ W k := fun i j hij ↦ inter_subset_inter_right _ (hWmono hij)
  have hBU : B ∩ U = ⋃ k, B ∩ W k := by rw [← inter_iUnion, hWun]
  rw [← measure_inter_eq_of_measure_compl bvMeasure_compl B, hBU, hBW.measure_iUnion,
    lintegral_iSup' (fun k ↦ (hloc k).1) (ae_of_all _ fun t i j hij ↦ measure_mono (hsets t hij))]
  exact iSup_congr fun k ↦ (hloc k).2

/-- **Measurability in the coarea formula on Borel sets**: for Borel `B`,
`t ↦ ℋ^{n-1}(B ∩ U ∩ ∂ᵉ{u > t})` is a.e.-measurable. -/
theorem aemeasurable_hausdorffN_inter_essentialBoundary (hn : 2 ≤ n) (hU : IsOpen U)
    (hum : Measurable u) (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u)
    {B : Set (Rn n)} (hB : MeasurableSet B) :
    AEMeasurable fun t ↦ hausdorffN n (n - 1) (B ∩ U ∩ essentialBoundary {x | t < u x}) :=
  (coarea_inter hn hU hum hu hv hB).1

/-- **The coarea formula on Borel sets** (AFP Ch. 3): for every Borel `B`,
`|Du|(B) = ∫⁻ t, ℋ^{n-1}(B ∩ U ∩ ∂ᵉ{u > t})`. -/
theorem bvMeasure_eq_lintegral_hausdorffN_inter_essentialBoundary (hn : 2 ≤ n) (hU : IsOpen U)
    (hum : Measurable u) (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u)
    {B : Set (Rn n)} (hB : MeasurableSet B) :
    bvMeasure U u B = ∫⁻ t, hausdorffN n (n - 1) (B ∩ U ∩ essentialBoundary {x | t < u x}) :=
  (coarea_inter hn hU hum hu hv hB).2

/-- **The coarea formula on Borel subsets of `U`** (AFP Ch. 3, EG Thm 5.9): for Borel
`B ⊆ U`, `|Du|(B) = ∫⁻ t, ℋ^{n-1}(B ∩ ∂ᵉ{u > t})`. -/
theorem bvMeasure_eq_lintegral_hausdorffN_essentialBoundary (hn : 2 ≤ n) (hU : IsOpen U)
    (hum : Measurable u) (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u)
    {B : Set (Rn n)} (hB : MeasurableSet B) (hBU : B ⊆ U) :
    bvMeasure U u B = ∫⁻ t, hausdorffN n (n - 1) (B ∩ essentialBoundary {x | t < u x}) := by
  rw [bvMeasure_eq_lintegral_hausdorffN_inter_essentialBoundary hn hU hum hu hv hB,
    inter_eq_left.2 hBU]

/-- The measurability statement for Borel `B ⊆ U`. -/
theorem aemeasurable_hausdorffN_essentialBoundary (hn : 2 ≤ n) (hU : IsOpen U)
    (hum : Measurable u) (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u)
    {B : Set (Rn n)} (hB : MeasurableSet B) (hBU : B ⊆ U) :
    AEMeasurable fun t ↦ hausdorffN n (n - 1) (B ∩ essentialBoundary {x | t < u x}) := by
  simpa only [inter_eq_left.2 hBU] using
    aemeasurable_hausdorffN_inter_essentialBoundary hn hU hum hu hv hB

/-- **`|Du|` does not charge `ℋ^{n-1}`-null sets** (AFP Ch. 3): if
`ℋ^{n-1}(N) = 0` then `|Du|(N) = 0`, for every `N ⊆ ℝⁿ`. -/
theorem bvMeasure_null_of_hausdorffN_null (hn : 2 ≤ n) (hU : IsOpen U) (hum : Measurable u)
    (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u) {N : Set (Rn n)}
    (hN : hausdorffN n (n - 1) N = 0) : bvMeasure U u N = 0 := by
  refine measure_mono_null (subset_toMeasurable (hausdorffN n (n - 1)) N) ?_
  rw [bvMeasure_eq_lintegral_hausdorffN_inter_essentialBoundary hn hU hum hu hv
    (measurableSet_toMeasurable _ N)]
  refine (lintegral_congr fun t ↦ ?_).trans lintegral_zero
  exact measure_mono_null (inter_subset_left.trans inter_subset_left)
    ((measure_toMeasurable N).trans hN)

/-- `|Du| ≪ ℋ^{n-1}`. -/
theorem bvMeasure_absolutelyContinuous_hausdorffN (hn : 2 ≤ n) (hU : IsOpen U)
    (hum : Measurable u) (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u) :
    bvMeasure U u ≪ hausdorffN n (n - 1) := fun _ hN ↦
  bvMeasure_null_of_hausdorffN_null hn hU hum hu hv hN

end GMTFoundations
