/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Perimeter.ReducedBoundary
public import GMTFoundations.Perimeter.SetOps
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Density calculus for `HasDensity`

Elementary closure properties of the Lebesgue densities `0` and `1` (`GMTFoundations.HasDensity`,
open balls, `r → 0+`), used by the approximate-limit calculus of `FreeDiscontinuity/`.

## Main results

* `HasDensity.zero_mono`, `HasDensity.zero_of_subset`, `HasDensity.zero_of_ae_subset`: density `0`
  passes to (a.e.) subsets.
* `HasDensity.zero_union`, `hasDensity_zero_iUnion`: finite unions of density-`0` sets.
* `hasDensity_congr_ae`: densities depend only on the a.e. class of the set.
* `hasDensity_inter_ball_iff`, `hasDensity_compl_ball`: densities are local.
* `HasDensity.unique`, `hasDensity_univ`, `HasDensity.not_zero_of_one`.
* `not_hasDensity_zero_diff`, `HasDensity.nonempty_inter_ball`: a set of positive upper density
  minus a set of density `0` still has positive upper density, so meets every ball around `x`.
* `not_hasDensity_zero_of_ball_subset`, `not_hasDensity_zero_cone`: a set containing balls of
  radius comparable to `r` inside `B_r(x)` (for instance the cone
  `{y | ‖w‖/2 ‖y - x‖ < ⟪w, y - x⟫}`) does not have density `0` at `x`.
* `ae_hasDensity_one`: a.e. point of a null-measurable set is a point of density `1`.
-/

@[expose] public section

namespace GMTFoundations

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

variable {n : ℕ} {E F : Set (Rn n)} {x : Rn n} {d : ℝ}

/-- The real density ratio `|E ∩ B_r(x)| / |B_r(x)|` is nonnegative. -/
theorem densityRatio_nonneg (E : Set (Rn n)) (x : Rn n) (r : ℝ) :
    0 ≤ (volume (E ∩ ball x r)).toReal / (volume (ball x r)).toReal :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- **Monotonicity of density `0`.** If `|E ∩ B_r(x)| ≤ |F ∩ B_r(x)|` for small `r` and `F` has
density `0` at `x`, so does `E`. -/
theorem HasDensity.zero_mono (hF : HasDensity F x 0)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), volume (E ∩ ball x r) ≤ volume (F ∩ ball x r)) :
    HasDensity E x 0 := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hF
    (Eventually.of_forall fun r => densityRatio_nonneg E x r) ?_
  filter_upwards [h] with r hr
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne) hr)
    ENNReal.toReal_nonneg

/-- Density `0` passes to subsets. -/
theorem HasDensity.zero_of_subset (hF : HasDensity F x 0) (h : E ⊆ F) : HasDensity E x 0 :=
  hF.zero_mono (Eventually.of_forall fun _ => measure_mono (inter_subset_inter_left _ h))

/-- Density `0` passes to a.e. subsets. -/
theorem HasDensity.zero_of_ae_subset (hF : HasDensity F x 0) (h : E ≤ᵐ[volume] F) :
    HasDensity E x 0 :=
  hF.zero_mono (Eventually.of_forall fun _ =>
    measure_mono_ae (h.inter .rfl))

/-- A Lebesgue-null set has density `0` everywhere. -/
theorem hasDensity_zero_of_measure_eq_zero (h : volume E = 0) : HasDensity E x 0 :=
  hasDensity_empty.zero_of_ae_subset (by
    rw [ae_subset, sdiff_empty]
    exact h)

/-- A set of density `1` does not have density `0`. -/
theorem HasDensity.not_zero_of_one (h : HasDensity E x 1) : ¬ HasDensity E x 0 := fun h' =>
  one_ne_zero (h.unique h')

/-- The whole space does not have density `0`. -/
theorem not_hasDensity_univ_zero : ¬ HasDensity (univ : Set (Rn n)) x 0 :=
  hasDensity_univ.not_zero_of_one

/-- **Union of density-`0` sets.** -/
theorem HasDensity.zero_union (hE : HasDensity E x 0) (hF : HasDensity F x 0) :
    HasDensity (E ∪ F) x 0 := by
  have hsum : Tendsto (fun r => (volume (E ∩ ball x r)).toReal / (volume (ball x r)).toReal +
      (volume (F ∩ ball x r)).toReal / (volume (ball x r)).toReal) (𝓝[>] 0) (𝓝 0) := by
    simpa using hE.add hF
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun r => densityRatio_nonneg _ x r) (Eventually.of_forall fun r => ?_)
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ ENNReal.toReal_nonneg
  rw [← ENNReal.toReal_add (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne)
    (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne,
      measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne⟩) ?_
  rw [union_inter_distrib_right]
  exact measure_union_le _ _

/-- `E ∪ F` has density `0` iff both `E` and `F` do. -/
theorem hasDensity_zero_union_iff :
    HasDensity (E ∪ F) x 0 ↔ HasDensity E x 0 ∧ HasDensity F x 0 :=
  ⟨fun h => ⟨h.zero_of_subset subset_union_left, h.zero_of_subset subset_union_right⟩,
    fun h => h.1.zero_union h.2⟩

/-- **Finite unions of density-`0` sets** (indexed by a finset). -/
theorem hasDensity_zero_biUnion_finset {ι : Type*} (s : Finset ι) {A : ι → Set (Rn n)}
    (h : ∀ i ∈ s, HasDensity (A i) x 0) : HasDensity (⋃ i ∈ s, A i) x 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDensity_empty
  | insert i s hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self i s)).zero_union
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **Finite unions of density-`0` sets.** -/
theorem hasDensity_zero_iUnion {ι : Type*} [Finite ι] {A : ι → Set (Rn n)}
    (h : ∀ i, HasDensity (A i) x 0) : HasDensity (⋃ i, A i) x 0 := by
  have := Fintype.ofFinite ι
  simpa using hasDensity_zero_biUnion_finset Finset.univ (A := A) fun i _ => h i

/-- **Densities are local**: `E ∩ B_r(x)` and `E` have the same density at `x`. -/
theorem hasDensity_inter_ball_iff {r : ℝ} (hr : 0 < r) :
    HasDensity (E ∩ ball x r) x d ↔ HasDensity E x d := by
  refine tendsto_congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs
  rw [inter_assoc, inter_eq_right.2 (ball_subset_ball hs.2.le)]

/-- The complement of a ball around `x` has density `0` at `x`. -/
theorem hasDensity_compl_ball {r : ℝ} (hr : 0 < r) : HasDensity (ball x r)ᶜ x 0 := by
  rw [← hasDensity_inter_ball_iff hr, compl_inter_self]
  exact hasDensity_empty

/-- If `E ∩ B_r(x) ⊆ F` for some `r > 0` and `F` has density `0` at `x`, so does `E`. -/
theorem HasDensity.zero_of_inter_ball_subset {r : ℝ} (hF : HasDensity F x 0) (hr : 0 < r)
    (h : E ∩ ball x r ⊆ F) : HasDensity E x 0 :=
  (hasDensity_inter_ball_iff hr).1 (hF.zero_of_subset h)

/-- A set of positive upper density (not of density `0`) minus a set of density `0` still does not
have density `0`. -/
theorem not_hasDensity_zero_diff (hE : ¬ HasDensity E x 0) (hF : HasDensity F x 0) :
    ¬ HasDensity (E \ F) x 0 := fun h =>
  hE ((h.zero_union hF).zero_of_subset fun y hy => by
    by_cases hyF : y ∈ F
    · exact Or.inr hyF
    · exact Or.inl ⟨hy, hyF⟩)

/-- A set that does not have density `0` at `x` meets every ball around `x`. -/
theorem nonempty_inter_ball_of_not_hasDensity_zero (hE : ¬ HasDensity E x 0) {r : ℝ}
    (hr : 0 < r) : (E ∩ ball x r).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  exact hE ((hasDensity_inter_ball_iff hr).1 (h ▸ hasDensity_empty))

/-- **Density `1` almost everywhere** (Lebesgue's density theorem): a.e. point of a
null-measurable set `E` is a point of density `1` of `E`. -/
theorem ae_hasDensity_one (hE : NullMeasurableSet E volume) :
    ∀ᵐ y ∂volume, y ∈ E → HasDensity E y 1 := by
  refine (ae_restrict_iff'₀ hE).1 ?_
  filter_upwards [ae_tendsto_measure_inter_ball_div volume E] with y hy
  rw [← ENNReal.toReal_one, hasDensity_iff_tendsto_div ENNReal.one_ne_top]
  exact hy

/-- At a.e. point of a null-measurable set `E`, the complement of `E` has density `0`. -/
theorem ae_hasDensity_compl_zero (hE : NullMeasurableSet E volume) :
    ∀ᵐ y ∂volume, y ∈ E → HasDensity Eᶜ y 0 := by
  filter_upwards [ae_hasDensity_one hE] with y hy hyE
  exact (hasDensity_compl_zero_iff hE).2 (hy hyE)

/-- At every point of an open set `U`, the complement of `U` has density `0`. -/
theorem hasDensity_compl_zero_of_isOpen {U : Set (Rn n)} (hU : IsOpen U) (hx : x ∈ U) :
    HasDensity Uᶜ x 0 := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
  exact (hasDensity_compl_ball hr).zero_of_subset (compl_subset_compl.2 hrU)

/-- The real volume of an open ball of radius `r > 0` is `rⁿ` times that of the unit ball. -/
private theorem volume_ball_toReal {z : Rn n} {r : ℝ} (hr : 0 < r) :
    (volume (ball z r)).toReal = r ^ n * (volume (ball (0 : Rn n) 1)).toReal := by
  rw [Measure.addHaar_ball_of_pos volume z hr, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le n)]

/-- **Sets containing comparable balls do not have density `0`.** If for small `r` the set
`E ∩ B_r(x)` contains a ball of radius `κ r`, `κ > 0`, then `E` does not have density `0` at
`x`. -/
theorem not_hasDensity_zero_of_ball_subset {κ : ℝ} (hκ : 0 < κ)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ z, ball z (κ * r) ⊆ E ∩ ball x r) : ¬ HasDensity E x 0 := by
  intro h0
  have hω : 0 < (volume (ball (0 : Rn n) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hlt : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (volume (E ∩ ball x r)).toReal / (volume (ball x r)).toReal < κ ^ n :=
    h0.eventually (gt_mem_nhds (pow_pos hκ n))
  obtain ⟨r, ⟨z, hz⟩, hlt, hr⟩ := (h.and (hlt.and self_mem_nhdsWithin)).exists
  have hr : (0 : ℝ) < r := hr
  refine hlt.not_ge ?_
  rw [le_div_iff₀ (by rw [volume_ball_toReal hr]; positivity), volume_ball_toReal hr]
  calc κ ^ n * (r ^ n * (volume (ball (0 : Rn n) 1)).toReal)
      = (volume (ball z (κ * r))).toReal := by
        rw [volume_ball_toReal (mul_pos hκ hr), mul_pow, mul_assoc]
    _ ≤ (volume (E ∩ ball x r)).toReal :=
        ENNReal.toReal_mono (measure_ne_top_of_subset inter_subset_right measure_ball_lt_top.ne)
          (measure_mono hz)

/-- **Cones have positive density.** For `w ≠ 0`, the open cone
`{y | ‖w‖/2 ‖y - x‖ < ⟪w, y - x⟫}` with vertex `x` and axis `w` does not have density `0` at `x`:
for `r > 0` it contains the ball of radius `r/8` around `x + (r/2) w/‖w‖`. -/
theorem not_hasDensity_zero_cone {w : Rn n} (hw : w ≠ 0) :
    ¬ HasDensity {y | ‖w‖ / 2 * ‖y - x‖ < ⟪w, y - x⟫} x 0 := by
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  refine not_hasDensity_zero_of_ball_subset (κ := 1 / 8) (by norm_num) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  refine ⟨x + (r / 2 * ‖w‖⁻¹) • w, fun y hy => ?_⟩
  set e : Rn n := (r / 2 * ‖w‖⁻¹) • w
  set z : Rn n := y - (x + e)
  have hz : ‖z‖ < r / 8 := by
    rw [mem_ball, dist_eq_norm] at hy
    linarith
  have hyx : y - x = e + z := by simp only [z]; abel
  have he : ‖e‖ = r / 2 := by
    simp only [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r / 2 * ‖w‖⁻¹)]
    field_simp
  have hwe : ⟪w, e⟫ = r / 2 * ‖w‖ := by
    simp only [e, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hwz : -(‖w‖ * ‖z‖) ≤ ⟪w, z⟫ := by
    have := abs_real_inner_le_norm w z
    rw [abs_le] at this
    linarith
  have hnorm : ‖y - x‖ ≤ r / 2 + ‖z‖ := by
    rw [hyx, ← he]
    exact norm_add_le _ _
  have hwz' : ‖w‖ * ‖z‖ < ‖w‖ * (r / 8) := mul_lt_mul_of_pos_left hz hw0
  have hinner : ⟪w, y - x⟫ = r / 2 * ‖w‖ + ⟪w, z⟫ := by rw [hyx, inner_add_right, hwe]
  have h1 : ‖w‖ / 2 * ‖y - x‖ ≤ ‖w‖ / 2 * (r / 2 + ‖z‖) :=
    mul_le_mul_of_nonneg_left hnorm (by positivity)
  refine ⟨?_, ?_⟩
  · change ‖w‖ / 2 * ‖y - x‖ < ⟪w, y - x⟫
    rw [hinner]
    have h2 : ‖w‖ / 2 * (r / 2 + ‖z‖) = r / 4 * ‖w‖ + ‖w‖ * ‖z‖ / 2 := by ring
    have h3 : ‖w‖ * (r / 8) = r / 8 * ‖w‖ := by ring
    have h4 : 0 < r * ‖w‖ := mul_pos hr hw0
    linarith
  · rw [mem_ball, dist_eq_norm]
    linarith [norm_nonneg z]

end GMTFoundations
