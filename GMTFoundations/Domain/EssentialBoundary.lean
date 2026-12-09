/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Domain.Basic
public import GMTFoundations.Perimeter.ReducedBoundary
public import GMTFoundations.FreeDiscontinuity.DensityCalculus

/-!
# The essential boundary of a domain `{ρ < 0}`

For a differentiable `ρ : ℝⁿ → ℝ` with `∇ρ ≠ 0` on `{ρ = 0}`, the essential boundary of
`Ω = {ρ < 0}` is its topological boundary. At `x ∈ ∂Ω` and `v = ∇ρ(x)/|∇ρ(x)|`, for small `r`
the balls `B(x ∓ (r/2) v, r/4)` lie in `Ω ∩ B_r(x)` and in `Ωᶜ ∩ B_r(x)`, so the density ratio of
`Ω` at `x` stays in `[4^{-n}, 1 - 4^{-n}]`.

## Main results

* `essentialBoundary_subset_frontier`: `∂ᵉE ⊆ ∂E` for every `E`.
* `not_hasDensity_zero_of_ball_quarter_subset`: if `E ∩ B_r(x)` contains a ball of radius `r/4`
  for all small `r`, then `E` does not have density `0` at `x`.
* `mem_essentialBoundary_of_hasGradientAt`: a point of `{ρ = 0}` where `ρ` has a nonzero gradient
  lies in `∂ᵉ{ρ < 0}` (`ρ` continuous).
* `essentialBoundary_eq_frontier_of_differentiable`: `∂ᵉΩ = ∂Ω` for `Ω = {ρ < 0}`, `ρ`
  differentiable with `∇ρ ≠ 0` on `{ρ = 0}` (so it also serves `C¹` defining functions).
* `IsC2DefiningFunction.essentialBoundary_eq`: `∂ᵉΩ = ∂Ω` for `C²` defining functions.
-/

open Set Filter Topology MeasureTheory Metric
open scoped Gradient RealInnerProductSpace

@[expose] public noncomputable section

namespace GMTFoundations

variable {n : ℕ}

/-- The essential boundary lies in the topological boundary. -/
theorem essentialBoundary_subset_frontier (E : Set (Rn n)) :
    essentialBoundary E ⊆ frontier E := by
  intro x hx
  rw [frontier, Set.mem_sdiff]
  constructor
  · by_contra hcl
    obtain ⟨δ, hδ, hδE⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl x hcl
    apply hx.1
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have : E ∩ ball x r = ∅ := eq_empty_of_forall_notMem fun y hy =>
      hδE (ball_subset_ball hr.2.le hy.2) (subset_closure hy.1)
    rw [this, measure_empty, ENNReal.toReal_zero, zero_div]
  · intro hint
    obtain ⟨δ, hδ, hδE⟩ := Metric.isOpen_iff.1 isOpen_interior x hint
    apply hx.2
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have : E ∩ ball x r = ball x r :=
      inter_eq_right.2 ((ball_subset_ball hr.2.le).trans (hδE.trans interior_subset))
    rw [this, div_self (ENNReal.toReal_pos (measure_ball_pos volume x hr.1).ne'
      measure_ball_lt_top.ne).ne']

/-- If `E ∩ B_r(x)` contains a ball of radius `r/4` for all small `r > 0`, then `E` does not have
density `0` at `x` (the case `κ = 1/4` of `not_hasDensity_zero_of_ball_subset` in
`FreeDiscontinuity/DensityCalculus.lean`). -/
theorem not_hasDensity_zero_of_ball_quarter_subset {E : Set (Rn n)} {x : Rn n}
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ c, ball c (r / 4) ⊆ E ∩ ball x r) : ¬ HasDensity E x 0 :=
  not_hasDensity_zero_of_ball_subset (κ := 1 / 4) (by norm_num)
    (h.mono fun r ⟨c, hc⟩ ↦ ⟨c, by rwa [one_div_mul_eq_div]⟩)

/-- The pointwise estimate behind `mem_essentialBoundary_of_hasGradientAt`: with `a = |g|`, on
`B(x + σ r/(2a) g, r/4)` (`|σ| = 1`, `r ≤ ε`) we are in `B_r(x)` and `|ρ - σ a r/2| < 3ar/8`. -/
private theorem mem_ball_and_abs_sub_lt {ρ : Rn n → ℝ} {x g : Rn n} {ε r σ : ℝ}
    (hε : ∀ y ∈ ball x ε, ‖ρ y - ρ x - ⟪g, y - x⟫‖ ≤ ‖g‖ / 8 * ‖y - x‖) (hx : ρ x = 0)
    (hg : g ≠ 0) (hr : 0 < r) (hrε : r ≤ ε) (hσ : |σ| = 1) {y : Rn n}
    (hy : y ∈ ball (x + (σ * r / (2 * ‖g‖)) • g) (r / 4)) :
    y ∈ ball x r ∧ |ρ y - σ * ‖g‖ * r / 2| < 3 * ‖g‖ * r / 8 := by
  set a := ‖g‖ with ha_def
  have ha : 0 < a := norm_pos_iff.2 hg
  set c := x + (σ * r / (2 * a)) • g
  have hyc : ‖y - c‖ < r / 4 := by rwa [mem_ball, dist_eq_norm] at hy
  have hsg : ‖(σ * r / (2 * a)) • g‖ = r / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, hσ, abs_of_pos hr,
      abs_of_pos (by positivity : 0 < 2 * a), ← ha_def]
    field_simp
  have hyx : y - x = (y - c) + (σ * r / (2 * a)) • g := by simp only [c]; abel
  have hnorm : ‖y - x‖ < 3 * r / 4 := by
    rw [hyx]; refine (norm_add_le _ _).trans_lt ?_; rw [hsg]; linarith
  have hyB : y ∈ ball x r := by rw [mem_ball, dist_eq_norm]; linarith
  have hinner : ⟪g, y - x⟫ = ⟪g, y - c⟫ + σ * a * r / 2 := by
    rw [hyx, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ← ha_def]
    field_simp
  have hcs := abs_real_inner_le_norm g (y - c)
  have hd := hε y (ball_subset_ball hrε hyB)
  rw [hx, sub_zero, Real.norm_eq_abs] at hd
  have h1 : a / 8 * ‖y - x‖ ≤ a / 8 * r :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : a * ‖y - c‖ < a * (r / 4) := mul_lt_mul_of_pos_left hyc ha
  refine ⟨hyB, ?_⟩
  obtain ⟨h3, h4⟩ := abs_le.1 hd
  obtain ⟨h5, h6⟩ := abs_le.1 hcs
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-- **Core of Step D.** If `ρ` is continuous, `ρ(x) = 0` and `ρ` has a nonzero gradient `g` at `x`,
then `x ∈ ∂ᵉ{ρ < 0}`: the balls `B(x ∓ r/(2|g|) g, r/4)` of radius `r/4` lie in `{ρ < 0} ∩ B_r(x)`
and `{ρ < 0}ᶜ ∩ B_r(x)` for small `r`. -/
theorem mem_essentialBoundary_of_hasGradientAt {ρ : Rn n → ℝ} {x g : Rn n}
    (hρc : Continuous ρ) (hρ : HasGradientAt ρ g x) (hx : ρ x = 0) (hg : g ≠ 0) :
    x ∈ essentialBoundary {y | ρ y < 0} := by
  have ha : 0 < ‖g‖ := norm_pos_iff.2 hg
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff_ball.1
    ((hasGradientAt_iff_isLittleO.1 hρ).def (c := ‖g‖ / 8) (by positivity))
  have hP : ∀ y ∈ ball x ε, ‖ρ y - ρ x - ⟪g, y - x⟫‖ ≤ ‖g‖ / 8 * ‖y - x‖ := hεP
  have hball : ∀ σ : ℝ, |σ| = 1 → ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y ∈ ball
      (x + (σ * r / (2 * ‖g‖)) • g) (r / 4), y ∈ ball x r ∧ |ρ y - σ * ‖g‖ * r / 2| <
        3 * ‖g‖ * r / 8 := fun σ hσ ↦ by
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr y hy
    exact mem_ball_and_abs_sub_lt hP hx hg hr.1 hr.2.le hσ hy
  have hmeas : NullMeasurableSet {y | ρ y < 0} volume :=
    (measurableSet_lt hρc.measurable measurable_const).nullMeasurableSet
  refine ⟨not_hasDensity_zero_of_ball_quarter_subset ?_, fun h1 ↦ ?_⟩
  · filter_upwards [hball (-1) (by norm_num), self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    refine ⟨_, fun y hy ↦ ⟨?_, (hr y hy).1⟩⟩
    have := abs_lt.1 (hr y hy).2
    have : 0 < ‖g‖ * r := mul_pos ha hr0
    change ρ y < 0
    linarith
  · refine not_hasDensity_zero_of_ball_quarter_subset ?_ ((hasDensity_compl_zero_iff hmeas).2 h1)
    filter_upwards [hball 1 (by norm_num), self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    refine ⟨_, fun y hy ↦ ⟨?_, (hr y hy).1⟩⟩
    have := abs_lt.1 (hr y hy).2
    have : 0 < ‖g‖ * r := mul_pos ha hr0
    change ¬ ρ y < 0
    linarith

/-- **Step D.** For `Ω = {ρ < 0}` with `ρ` differentiable and `∇ρ ≠ 0` on `{ρ = 0}`, the
essential boundary of `Ω` is its topological boundary. -/
theorem essentialBoundary_eq_frontier_of_differentiable {Ω : Set (Rn n)} {ρ : Rn n → ℝ}
    (hρ : Differentiable ℝ ρ) (hΩ : Ω = {x | ρ x < 0})
    (hg : ∀ x, ρ x = 0 → ∇ ρ x ≠ 0) : essentialBoundary Ω = frontier Ω := by
  refine (essentialBoundary_subset_frontier Ω).antisymm fun x hx ↦ ?_
  subst hΩ
  have hx0 : ρ x = 0 := frontier_lt_subset_eq hρ.continuous continuous_const hx
  exact mem_essentialBoundary_of_hasGradientAt hρ.continuous (hρ x).hasGradientAt hx0 (hg x hx0)

/-- `∂ᵉΩ = ∂Ω` for a domain with a `C²` defining function. -/
theorem IsC2DefiningFunction.essentialBoundary_eq {Ω : Set (Rn n)} {ρ : Rn n → ℝ}
    (h : IsC2DefiningFunction Ω ρ) : essentialBoundary Ω = frontier Ω :=
  essentialBoundary_eq_frontier_of_differentiable h.differentiable h.eq_setOf h.gradient_ne_zero

end GMTFoundations
