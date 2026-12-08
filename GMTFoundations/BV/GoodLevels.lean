/-
Copyright (c) 2026 The Tau Ceti contributors, William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, William M. Feldman
-/
module

public import GMTFoundations.BV.CoareaGeneral
public import GMTFoundations.Defs.FreeDiscontinuity
public import GMTFoundations.Perimeter.GaussGreenPair
import GMTFoundations.Perimeter.Mollify

/-!
# Good levels and truncation

Consequences of the coarea formula for locally integrable functions
(`GMTFoundations/BV/CoareaGeneral.lean`) used by the free-discontinuity toolkit.

## Main results

* `GMTFoundations.GoodLevel Ω u t`: the superlevel set `{u > t}` has locally finite perimeter in
  `Ω` and the level set `{u = t}` is null in `Ω`.
* `GMTFoundations.ae_hasLocallyFinitePerimeter_superlevel`: if `TV(u; V) < ∞` for every open
  `V ⋐ Ω`, then `{u > t}` has locally finite perimeter in `Ω` for a.e. `t`.
* `GMTFoundations.ae_volume_inter_level_eq_zero`: `|Ω ∩ {u = t}| = 0` for a.e. `t` (all but
  countably many `t`, `GMTFoundations.countable_volume_inter_level_pos`).
* `GMTFoundations.ae_goodLevel`: a.e. level is good.
* `GMTFoundations.totalVariationOn_truncate_le`: `TV(T_k u; Ω) ≤ TV(u; Ω)`, with
  `GMTFoundations.setOf_lt_truncate_eq` (`{T_k u > t} = {u > t}` for `-k ≤ t < k`).
* `GMTFoundations.exists_goodLevel_le_of_lintegral_le`: the Chebyshev selection of a good level
  `t ∈ [a, a + 1)` where a function of the level is at most twice its average.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  CRC Press, Boca Raton, 2015, §5.5.
* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Theorem 3.40 and Proposition 3.52.

## Provenance

* Upstream: TauCeti, https://github.com/TauCetiProject/TauCeti
* Paths: `TauCeti/Analysis/BoundedVariation/Truncation.lean`,
  `TauCeti/Analysis/BoundedVariation/Coarea.lean`
* Commit: f98bd9c3c208db35fc8f57a4d28b8c152fb83008
* License: Apache-2.0. Upstream `NOTICE`: none.
* Upstream notice: `Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.`;
  upstream authors: The Tau Ceti contributors.
* Extent: the idea of these upstream declarations, restated for this library's `totalVariationOn`
  and Lebesgue measure on `ℝⁿ`:
  - `totalVariationOn_max_min_const_le` (Truncation) → `totalVariationOn_truncate_le`. Changed:
    the clamp `truncate k u = max (-k) (min u k)` of `Defs/FreeDiscontinuity.lean`, and a direct
    level-by-level proof from the coarea formula (the superlevel sets of the clamp are those of
    `u` for `-k ≤ t < k` and trivial otherwise).
  - `ae_perimeter_setOf_lt_lt_top` (Coarea) → `ae_hasLocallyFinitePerimeter_superlevel`.
    Changed: the conclusion is `HasLocallyFinitePerimeter` (a Gauss-Green pair), obtained from
    the finiteness of `TV` on an exhaustion by compactly contained open sets and
    `exists_isGaussGreenPair_of_bound`.
* Everything else is original: `GoodLevel`, `ae_goodLevel`, `exists_goodLevel_le_of_lintegral_le`.
* Changes (W. M. Feldman, 2026-12): restated for `GMTFoundations.totalVariationOn`, namespace
  `TauCeti` → `GMTFoundations`, ported to Lean/Mathlib v4.36.0 for gmt-foundations.
-/

public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

namespace GMTFoundations

variable {n : ℕ}

/-! ### Locally finite perimeter from finite variation on an exhaustion -/

/-- A measurable `E` has locally finite perimeter in the open set `Ω` as soon as every compact
`K ⊆ Ω` lies in an open set `W` with `TV(E; W) < ∞`. -/
theorem hasLocallyFinitePerimeter_of_forall_isCompact_exists_totalVariationOn_ne_top
    {Ω E : Set (Rn n)} (hΩ : IsOpen Ω) (hE : MeasurableSet E)
    (h : ∀ K, IsCompact K → K ⊆ Ω →
      ∃ W, IsOpen W ∧ K ⊆ W ∧ totalVariationOn W (E.indicator 1) ≠ ⊤) :
    HasLocallyFinitePerimeter Ω E := by
  refine exists_isGaussGreenPair_of_bound hΩ fun K hK hKΩ ↦ ?_
  obtain ⟨W, -, hKW, hT⟩ := h K hK hKΩ
  exact ⟨(totalVariationOn W (E.indicator 1)).toReal, fun φ hφ hφK M hM ↦
    abs_integral_divergence_le_totalVariationOn hE hT ⟨hφ.1, hφ.2.1, hφK.trans hKW⟩ hM⟩

/-! ### Good levels -/

/-- A level `t` is **good** for `u` in `Ω` if `{u > t}` has locally finite perimeter in `Ω` and
the level set `{u = t}` is null in `Ω`. -/
def GoodLevel (Ω : Set (Rn n)) (u : Rn n → ℝ) (t : ℝ) : Prop :=
  HasLocallyFinitePerimeter Ω {x | t < u x} ∧ volume (Ω ∩ {x | u x = t}) = 0

/-- Only countably many levels charge a set of positive measure of `Ω`. -/
theorem countable_volume_inter_level_pos {Ω : Set (Rn n)} {u : Rn n → ℝ} (hum : Measurable u) :
    {t : ℝ | 0 < volume (Ω ∩ {x | u x = t})}.Countable := by
  refine (Measure.countable_meas_level_set_pos (μ := volume.restrict Ω) hum).mono fun t ht ↦ ?_
  have h1 : {a | u a = t} = u ⁻¹' {t} := rfl
  change 0 < (volume.restrict Ω) {a | u a = t}
  rw [h1, Measure.restrict_apply (hum (measurableSet_singleton t)), inter_comm]
  exact ht

/-- For measurable `u`, almost every level set `{u = t}` is null in `Ω`. -/
theorem ae_volume_inter_level_eq_zero {Ω : Set (Rn n)} {u : Rn n → ℝ} (hum : Measurable u) :
    ∀ᵐ t : ℝ, volume (Ω ∩ {x | u x = t}) = 0 := by
  have h := (countable_volume_inter_level_pos (Ω := Ω) hum).measure_zero volume
  rw [ae_iff]
  convert h using 2
  ext t
  simp [pos_iff_ne_zero]

/-- **Superlevel sets of finite-variation functions have locally finite perimeter.** If `u` is
measurable, locally integrable on the open set `Ω`, and `TV(u; V) < ∞` for every open `V ⋐ Ω`,
then `{u > t}` has locally finite perimeter in `Ω` for almost every `t` (coarea formula on an
exhaustion of `Ω`). -/
theorem ae_hasLocallyFinitePerimeter_superlevel {u : Rn n → ℝ} {Ω : Set (Rn n)}
    (hΩ : IsOpen Ω) (hum : Measurable u) (hu : LocallyIntegrableOn u Ω)
    (hBV : ∀ V : Set (Rn n), IsOpen V → CompactlyContained V Ω → totalVariationOn V u ≠ ⊤) :
    ∀ᵐ t : ℝ, HasLocallyFinitePerimeter Ω {x | t < u x} := by
  obtain ⟨W, hWo, hWc, hWΩ, hWm, hWU⟩ := exists_monotone_isOpen_isCompact_closure_iUnion_eq hΩ
  have hae : ∀ j, ∀ᵐ t : ℝ, totalVariationOn (W j) ({x | t < u x}.indicator 1) ≠ ⊤ := by
    intro j
    have hcoarea := totalVariationOn_eq_lintegral_totalVariationOn_superlevel (hWo j)
      (hu.mono_set (subset_closure.trans (hWΩ j)))
    have hfin : ∫⁻ t, totalVariationOn (W j) ({x | t < u x}.indicator 1) ≠ ⊤ := by
      rw [← hcoarea]
      exact hBV _ (hWo j) ⟨hWc j, hWΩ j⟩
    filter_upwards [ae_lt_top' (aemeasurable_totalVariationOn_superlevel (hWo j)
      hum.aemeasurable) hfin] with t ht using ht.ne
  filter_upwards [ae_all_iff.2 hae] with t ht
  refine hasLocallyFinitePerimeter_of_forall_isCompact_exists_totalVariationOn_ne_top hΩ
    (measurableSet_lt measurable_const hum) fun K hK hKΩ ↦ ?_
  obtain ⟨j, hj⟩ := hK.elim_directed_cover W hWo (by rw [hWU]; exact hKΩ) hWm.directed_le
  exact ⟨W j, hWo j, hj, ht j⟩

/-- **A.e. level is good.** For measurable `u` locally integrable on the open set `Ω` with
`TV(u; V) < ∞` for every open `V ⋐ Ω`, almost every level `t` is good: `{u > t}` has locally
finite perimeter in `Ω` and `|Ω ∩ {u = t}| = 0`. -/
theorem ae_goodLevel {u : Rn n → ℝ} {Ω : Set (Rn n)} (hΩ : IsOpen Ω) (hum : Measurable u)
    (hu : LocallyIntegrableOn u Ω)
    (hBV : ∀ V : Set (Rn n), IsOpen V → CompactlyContained V Ω → totalVariationOn V u ≠ ⊤) :
    ∀ᵐ t : ℝ, GoodLevel Ω u t := by
  filter_upwards [ae_hasLocallyFinitePerimeter_superlevel hΩ hum hu hBV,
    ae_volume_inter_level_eq_zero (Ω := Ω) hum] with t h1 h2 using ⟨h1, h2⟩

/-! ### Truncation -/

/-- The superlevel sets of the clamp `T_k u` are those of `u` for levels `-k ≤ t < k`. -/
theorem setOf_lt_truncate_eq {u : Rn n → ℝ} {k t : ℝ} (hkt : -k ≤ t) (htk : t < k) :
    {x | t < truncate k u x} = {x | t < u x} := by
  ext x
  simp only [truncate, mem_ofPred_eq, lt_max_iff, lt_min_iff]
  constructor
  · rintro (h | ⟨h, -⟩)
    · linarith
    · exact h
  · intro h
    exact Or.inr ⟨h, htk⟩

/-- The total variation of a constant function vanishes. -/
theorem totalVariationOn_const (V : Set (E n)) (c : ℝ) : totalVariationOn V (fun _ ↦ c) = 0 := by
  refine le_antisymm (iSup₂_le fun ψ hψ ↦ ?_) zero_le
  rw [setIntegral_mul_divergence_eq_integral (fun _ ↦ c) hψ.2.2.1, integral_const_mul,
    integral_divergence_eq_zero hψ.1 hψ.2.1, mul_zero]
  simp

/-- The clamp of a function locally integrable on an open set is locally integrable there. -/
theorem locallyIntegrableOn_truncate {u : Rn n → ℝ} {Ω : Set (Rn n)} (hΩ : IsOpen Ω)
    (hu : LocallyIntegrableOn u Ω) (k : ℝ) : LocallyIntegrableOn (truncate k u) Ω := by
  rw [locallyIntegrableOn_iff hΩ.isLocallyClosed]
  intro K hKΩ hK
  have huK := hu.integrableOn_compact_subset hKΩ hK
  refine Integrable.mono' (g := fun _ ↦ |k|) (integrableOn_const hK.measure_lt_top.ne) ?_ ?_
  · exact (continuous_const.max (continuous_id.min continuous_const)).comp_aestronglyMeasurable
      huK.aestronglyMeasurable
  · refine Eventually.of_forall fun x ↦ ?_
    simp only [truncate, Real.norm_eq_abs, abs_le]
    exact ⟨(neg_le_neg (le_abs_self k)).trans (le_max_left _ _),
      max_le (neg_le_abs k) ((min_le_right _ _).trans (le_abs_self k))⟩

/-- **Truncation does not increase the variation**: `TV(T_k u; Ω) ≤ TV(u; Ω)` for `u` locally
integrable on the open set `Ω` (EG Thm 5.9 applied to `T_k u`; the superlevel sets of `T_k u`
are those of `u` for `-k ≤ t < k` and trivial otherwise). -/
theorem totalVariationOn_truncate_le {u : Rn n → ℝ} {Ω : Set (Rn n)} (hΩ : IsOpen Ω)
    (hu : LocallyIntegrableOn u Ω) (k : ℝ) :
    totalVariationOn Ω (truncate k u) ≤ totalVariationOn Ω u := by
  rw [totalVariationOn_eq_lintegral_totalVariationOn_superlevel hΩ
      (locallyIntegrableOn_truncate hΩ hu k),
    totalVariationOn_eq_lintegral_totalVariationOn_superlevel hΩ hu]
  refine lintegral_mono fun t ↦ ?_
  by_cases hlow : t < -k
  · have : {x | t < truncate k u x} = univ := by
      ext x
      simp only [truncate, mem_ofPred_eq, mem_univ, iff_true]
      exact hlow.trans_le (le_max_left _ _)
    rw [this, indicator_univ]
    exact (totalVariationOn_const Ω 1).trans_le zero_le
  by_cases hup : t < k
  · rw [setOf_lt_truncate_eq (not_lt.1 hlow) hup]
  · have : {x | t < truncate k u x} = ∅ := by
      ext x
      simp only [truncate, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact max_le (by linarith [not_lt.1 hlow]) ((min_le_right _ _).trans (not_lt.1 hup))
    rw [this, indicator_empty]
    have h0 : totalVariationOn Ω (0 : Rn n → ℝ) = 0 := totalVariationOn_const Ω 0
    exact h0.trans_le zero_le

/-! ### Selecting a good level -/

/-- **Chebyshev selection of a level.** If the integral of `g` over `[a, a+1]` is at most `η` and
`G` has full measure, there is a level `t ∈ [a, a+1) ∩ G` with `g t ≤ 2 η`. -/
theorem exists_goodLevel_le_of_lintegral_le {g : ℝ → ℝ≥0∞} {G : Set ℝ} {a : ℝ} {η : ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (Ico a (a + 1))))
    (hη : ∫⁻ t in Icc a (a + 1), g t ≤ η) (hG : ∀ᵐ t, t ∈ G) :
    ∃ t ∈ Ico a (a + 1), t ∈ G ∧ g t ≤ 2 * η := by
  have hI : volume (Ico a (a + 1)) = 1 := by simp
  have hη' : ∫⁻ t in Ico a (a + 1), g t ≤ η :=
    (lintegral_mono_set Ico_subset_Icc_self).trans hη
  have hne : (volume.restrict (Ico a (a + 1))) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    simp
  have hneBot : (ae (volume.restrict (Ico a (a + 1)))).NeBot := ae_neBot.2 hne
  have hmemG : ∀ᵐ t ∂(volume.restrict (Ico a (a + 1))), t ∈ Ico a (a + 1) ∧ t ∈ G :=
    (ae_restrict_mem measurableSet_Ico).and (ae_restrict_of_ae hG)
  by_contra hcon
  have hlt : ∀ᵐ t ∂(volume.restrict (Ico a (a + 1))), 2 * η < g t := by
    filter_upwards [hmemG] with t ht
    by_contra hle
    exact hcon ⟨t, ht.1, ht.2, not_lt.1 hle⟩
  rcases eq_or_ne η ⊤ with rfl | hηt
  · obtain ⟨t, ht⟩ := (hmemG.and hlt).exists
    exact absurd ht.2 (by simp)
  have h2 : 2 * η ≤ η := by
    calc 2 * η = ∫⁻ _ in Ico a (a + 1), 2 * η := by simp [hI]
      _ ≤ ∫⁻ t in Ico a (a + 1), g t := lintegral_mono_ae (hlt.mono fun t ht ↦ ht.le)
      _ ≤ η := hη'
  have hη0 : η = 0 := by
    by_contra h0
    rw [two_mul] at h2
    exact (ENNReal.lt_add_right hηt h0).not_ge h2
  subst hη0
  have hg0 : g =ᵐ[volume.restrict (Ico a (a + 1))] 0 :=
    (lintegral_eq_zero_iff' hg).1 (le_antisymm hη' zero_le)
  obtain ⟨t, h1, h2⟩ := (hg0.and hlt).exists
  simp [h1] at h2

end GMTFoundations
