/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Defs.Setup
public import Mathlib.MeasureTheory.Measure.Regular
import GMTFoundations.BV.CoareaGeneral

/-!
# Outer regularity of measures that are locally finite on an open set

Let `U ⊆ ℝⁿ` be open and `μ` a measure on `ℝⁿ` that is finite on compact subsets of `U`. Such a
`μ` need not be locally finite on `ℝⁿ` (it may blow up near `∂U`), so Mathlib's regularity
instances do not apply to `μ` itself. They do apply to the finite measures `μ⌊W`, `W ⋐ U`, and an
`ε 2⁻ᵏ` exhaustion of `U` gives outer regularity *relative to `U`*: every `B ⊆ U` (measurable or
not) is approximated from outside by open sets `V` with `B ⊆ V ⊆ U`.

## Main results

* `exists_isOpen_between_measure_le_add`: `B ⊆ V ⊆ U`, `V` open, `μ V ≤ μ B + ε`.
* `measure_eq_iInf_isOpen_subset`: `μ B = ⨅ {μ V | V open, B ⊆ V ⊆ U}` for every `B ⊆ U`.
* `measure_le_of_forall_isOpen_subset`, `measure_ext_of_forall_isOpen_subset`: comparison and
  equality of measures from their values on open subsets of `U`, when the smaller one is
  concentrated on `U`.

These are the measure-theoretic half of `varOuter U u B = |Du|(B)`
(`IsBVPair.varOuter_eq`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

public section

namespace GMTFoundations

variable {n : ℕ} {U : Set (Rn n)} {μ : Measure (Rn n)}

/-- **Outer regularity relative to an open set.** If `μ` is finite on compact subsets of the open
set `U`, every `B ⊆ U` has open neighbourhoods `V ⊆ U` with `μ V ≤ μ B + ε`. -/
theorem exists_isOpen_between_measure_le_add (hU : IsOpen U)
    (hμ : ∀ K, IsCompact K → K ⊆ U → μ K < ∞) {B : Set (Rn n)} (hB : B ⊆ U) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) : ∃ V, IsOpen V ∧ B ⊆ V ∧ V ⊆ U ∧ μ V ≤ μ B + ε := by
  obtain ⟨W, hWo, hWc, hWU, -, hWun⟩ := exists_monotone_isOpen_isCompact_closure_iUnion_eq hU
  have hWfin : ∀ k, μ (W k) ≠ ∞ := fun k ↦
    ((measure_mono subset_closure).trans_lt (hμ _ (hWc k) (hWU k))).ne
  -- a measurable hull of `B` inside `U`
  set B' := toMeasurable μ B ∩ U with hB'
  have hB'm : MeasurableSet B' := (measurableSet_toMeasurable μ B).inter hU.measurableSet
  have hBB' : B ⊆ B' := subset_inter (subset_toMeasurable μ B) hB
  have hμB' : μ B' = μ B :=
    le_antisymm ((measure_mono inter_subset_left).trans (measure_toMeasurable B).le)
      (measure_mono hBB')
  obtain ⟨δ, hδ0, hδε⟩ := ENNReal.exists_pos_sum_of_countable hε ℕ
  -- approximate `B' ∩ W k` in the finite measure `μ⌊W k`
  have hO : ∀ k, ∃ O, O ⊇ B' ∩ W k ∧ IsOpen O ∧ μ.restrict (W k) O < ∞ ∧
      μ.restrict (W k) (O \ (B' ∩ W k)) < δ k := by
    intro k
    have : IsFiniteMeasure (μ.restrict (W k)) := isFiniteMeasure_restrict.2 (hWfin k)
    exact (hB'm.inter (hWo k).measurableSet).exists_isOpen_sdiff_lt (measure_ne_top _ _)
      (by simpa using (hδ0 k).ne')
  choose O hBO hOo _ hOδ using hO
  refine ⟨⋃ k, O k ∩ W k, isOpen_iUnion fun k ↦ (hOo k).inter (hWo k), fun x hx ↦ ?_,
    iUnion_subset fun k ↦ inter_subset_right.trans (subset_closure.trans (hWU k)), ?_⟩
  · have hxU : x ∈ ⋃ k, W k := hWun ▸ hB hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 hxU
    exact mem_iUnion.2 ⟨k, hBO k ⟨hBB' hx, hk⟩, hk⟩
  have hdiff : ∀ k, μ ((O k ∩ W k) \ B') ≤ δ k := by
    intro k
    refine le_trans ?_ (hOδ k).le
    rw [Measure.restrict_apply ((hOo k).measurableSet.diff (hB'm.inter (hWo k).measurableSet))]
    exact measure_mono fun x ⟨⟨hxO, hxW⟩, hxB⟩ ↦ ⟨⟨hxO, fun h ↦ hxB h.1⟩, hxW⟩
  calc μ (⋃ k, O k ∩ W k) ≤ μ ((⋃ k, O k ∩ W k) ∩ B') + μ ((⋃ k, O k ∩ W k) \ B') :=
        measure_le_inter_add_sdiff _ _ _
    _ ≤ μ B' + ∑' k, μ ((O k ∩ W k) \ B') := by
        gcongr
        · exact inter_subset_right
        · rw [iUnion_sdiff]; exact measure_iUnion_le _
    _ ≤ μ B + ε := by
        rw [hμB']
        gcongr
        exact (tsum_le_tsum hdiff).trans hδε.le

/-- **Outer regularity relative to an open set**, as an infimum: for `μ` finite on compact subsets
of the open set `U` and any `B ⊆ U`, `μ B = ⨅ {μ V | V open, B ⊆ V ⊆ U}`. -/
theorem measure_eq_iInf_isOpen_subset (hU : IsOpen U) (hμ : ∀ K, IsCompact K → K ⊆ U → μ K < ∞)
    {B : Set (Rn n)} (hB : B ⊆ U) :
    μ B = ⨅ (V : Set (Rn n)) (_ : IsOpen V ∧ B ⊆ V ∧ V ⊆ U), μ V := by
  refine le_antisymm (le_iInf₂ fun V hV ↦ measure_mono hV.2.1)
    (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  obtain ⟨V, hVo, hBV, hVU, hμV⟩ := exists_isOpen_between_measure_le_add hU hμ hB
    (ε := ε) (by simpa using hε.ne')
  exact (iInf₂_le V ⟨hVo, hBV, hVU⟩).trans hμV

/-- `μ B = μ (B ∩ U)` for a measure concentrated on `U`. -/
theorem measure_inter_eq_of_measure_compl {μ : Measure (Rn n)} (h : μ Uᶜ = 0) (B : Set (Rn n)) :
    μ (B ∩ U) = μ B :=
  le_antisymm (measure_mono inter_subset_left) <|
    (measure_le_inter_add_sdiff μ B U).trans <| by
      rw [measure_mono_null (fun x (hx : x ∈ B \ U) ↦ hx.2) h, add_zero]

/-- **Comparison from open sets.** If `μ₁` is concentrated on the open set `U`, `μ₂` is finite on
compact subsets of `U`, and `μ₁ V ≤ μ₂ V` for every open `V ⊆ U`, then `μ₁ ≤ μ₂`. -/
theorem measure_le_of_forall_isOpen_subset (hU : IsOpen U) {μ₁ μ₂ : Measure (Rn n)}
    (h₁ : μ₁ Uᶜ = 0) (h₂ : ∀ K, IsCompact K → K ⊆ U → μ₂ K < ∞)
    (h : ∀ V, IsOpen V → V ⊆ U → μ₁ V ≤ μ₂ V) : μ₁ ≤ μ₂ := by
  refine Measure.le_iff'.2 fun B ↦ ?_
  calc μ₁ B = μ₁ (B ∩ U) := (measure_inter_eq_of_measure_compl h₁ B).symm
    _ ≤ ⨅ (V : Set (Rn n)) (_ : IsOpen V ∧ B ∩ U ⊆ V ∧ V ⊆ U), μ₂ V :=
        le_iInf₂ fun V hV ↦ (measure_mono hV.2.1).trans (h V hV.1 hV.2.2)
    _ = μ₂ (B ∩ U) := (measure_eq_iInf_isOpen_subset hU h₂ inter_subset_right).symm
    _ ≤ μ₂ B := measure_mono inter_subset_left

/-- **Equality from open sets.** Two measures concentrated on the open set `U`, finite on its
compact subsets and equal on its open subsets, are equal. -/
theorem measure_ext_of_forall_isOpen_subset (hU : IsOpen U) {μ₁ μ₂ : Measure (Rn n)}
    (h₁ : μ₁ Uᶜ = 0) (h₂ : μ₂ Uᶜ = 0) (hf₁ : ∀ K, IsCompact K → K ⊆ U → μ₁ K < ∞)
    (hf₂ : ∀ K, IsCompact K → K ⊆ U → μ₂ K < ∞)
    (h : ∀ V, IsOpen V → V ⊆ U → μ₁ V = μ₂ V) : μ₁ = μ₂ :=
  le_antisymm (measure_le_of_forall_isOpen_subset hU h₁ hf₂ fun V hV hVU ↦ (h V hV hVU).le)
    (measure_le_of_forall_isOpen_subset hU h₂ hf₁ fun V hV hVU ↦ (h V hV hVU).ge)

end GMTFoundations
