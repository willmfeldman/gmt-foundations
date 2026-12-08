/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.FreeDiscontinuity.ApproxLimit
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Approximate gradients: locality, uniqueness, chain rule, truncation

`HasApproxGrad u x g` is approximate differentiability in density form (Federer 3.1.2):
for some `c` and every `ε > 0` the set `{y | ε‖y - x‖ < |u y - c - ⟪g, y - x⟫|}` has density `0`
at `x`; `apGrad u x` is that `g` when it exists and `0` otherwise
(`GMTFoundations/Defs/FreeDiscontinuity.lean`). Everything here is pure density calculus.

## Main results

* `HasApproxGrad.apLimsup_eq`: the constant `c` is the approximate limit; hence
  `HasApproxGrad.notMem_jumpSet` (approximately differentiable points are not jump points).
* `HasApproxGrad.unique`, `HasApproxGrad.apGrad_eq`: the approximate gradient is unique.
* `hasApproxGrad_congr_of_hasDensity_ne`, `apGrad_congr_of_hasDensity_one` (locality, AFP
  Rem 4.32), `apGrad_eq_of_ae_eq_on` (agreement a.e. on an open set), `apGrad_congr_ae`.
* `hasApproxGrad_const`, `hasApproxGrad_affine`, `HasGradientAt.hasApproxGrad`,
  `HasApproxGrad.add_hasGradientAt`: stability under adding a function differentiable at `x`.
* `HasApproxGrad.const_mul_add`, `apGrad_const_mul_add`: `∇(αu + β) = α∇u`.
* `HasApproxGrad.comp` (chain rule): if `φ` is differentiable at the approximate limit `ũ(x)`
  then `∇(φ ∘ u)(x) = φ'(ũ(x)) ∇u(x)`; `HasApproxGrad.comp_deriv` for differentiable `φ`.
* `HasApproxGrad.eq_zero_of_hasDensity_ne`, `ae_apGrad_eq_zero_of_ae_eq_const`: the approximate
  gradient vanishes at density points of a level set `{u = c}`.
* `ae_apGrad_clamp_eq`, `ae_apGrad_clamp_eq_zero`: the same for clamps `max a (min u b)`.
* `ae_apGrad_truncate_eq`, `ae_apGrad_truncate_eq_zero`, `ae_norm_apGrad_truncate_le`,
  `ae_tendsto_apGrad_truncate`: `∇(T_k u) = ∇u` a.e. on `{|u| < k}`, `= 0` a.e. on `{|u| ≥ k}`.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Rem 4.32.
* H. Federer, *Geometric Measure Theory*, Springer, 1969, 3.1.2.
-/

@[expose] public section

namespace GMTFoundations

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

variable {n : ℕ} {u v f : Rn n → ℝ} {x : Rn n} {g g' : Rn n} {A : Set (Rn n)} {c : ℝ}

/-- Off the exceptional set, `|u y - c| ≤ (‖g‖ + ε) ‖y - x‖`. -/
private theorem abs_sub_le_of_abs_sub_inner_le {a c ε : ℝ} {g w : Rn n}
    (h : |a - c - ⟪g, w⟫| ≤ ε * ‖w‖) : |a - c| ≤ (‖g‖ + ε) * ‖w‖ :=
  calc |a - c| = |(a - c - ⟪g, w⟫) + ⟪g, w⟫| := by ring_nf
    _ ≤ |a - c - ⟪g, w⟫| + |⟪g, w⟫| := abs_add_le _ _
    _ ≤ ε * ‖w‖ + ‖g‖ * ‖w‖ := add_le_add h (abs_real_inner_le_norm g w)
    _ = (‖g‖ + ε) * ‖w‖ := by ring

/-! ### The constant is the approximate limit -/

section Constant

/-- **The constant of an approximate gradient is the approximate limit**: if
`{ε‖y - x‖ < |u y - c - ⟪g, y - x⟫|}` has density `0` for every `ε > 0`, then
`u^∨(x) = u^∧(x) = c`. -/
theorem apLimsup_eq_of_hasApproxGrad_const
    (hc : ∀ ε > 0, HasDensity {y | ε * ‖y - x‖ < |u y - c - ⟪g, y - x⟫|} x 0) :
    apLimsup u x = c ∧ apLiminf u x = c := by
  have hK : 0 < ‖g‖ + 1 := by positivity
  -- off the exceptional set and inside `B_r(x)`, `|u y - c| < (‖g‖ + 1) r`
  have hbound : ∀ {r : ℝ} {y : Rn n}, y ∈ ball x r →
      ¬ (1 * ‖y - x‖ < |u y - c - ⟪g, y - x⟫|) → |u y - c| < (‖g‖ + 1) * r := by
    intro r y hy hyE
    rw [mem_ball, dist_eq_norm] at hy
    exact (abs_sub_le_of_abs_sub_inner_le (not_lt.1 hyE)).trans_lt
      (mul_lt_mul_of_pos_left hy hK)
  have hsup : apLimsup u x ≤ c := by
    refine EReal.le_of_forall_lt_coe_imp_le fun t ht => apLimsup_le_of_hasDensity ?_
    have ht : c < t := EReal.coe_lt_coe_iff.1 ht
    refine (hc 1 one_pos).zero_of_inter_ball_subset (r := (t - c) / (‖g‖ + 1))
      (div_pos (by linarith) hK) fun y ⟨hy, hyb⟩ => ?_
    by_contra hyE
    have h := hbound hyb hyE
    rw [mul_div_cancel₀ _ hK.ne'] at h
    have hy : t < u y := hy
    linarith [le_abs_self (u y - c)]
  have hinf : (c : EReal) ≤ apLiminf u x := by
    refine EReal.le_of_forall_coe_lt_imp_le fun t ht =>
      (le_apLiminf_of_hasDensity ?_)
    have ht : t < c := EReal.coe_lt_coe_iff.1 ht
    refine (hc 1 one_pos).zero_of_inter_ball_subset (r := (c - t) / (‖g‖ + 1))
      (div_pos (by linarith) hK) fun y ⟨hy, hyb⟩ => ?_
    by_contra hyE
    have h := hbound hyb hyE
    rw [mul_div_cancel₀ _ hK.ne'] at h
    have hy : u y < t := hy
    linarith [neg_abs_le (u y - c)]
  exact ⟨le_antisymm hsup (hinf.trans apLiminf_le_apLimsup),
    le_antisymm (apLiminf_le_apLimsup.trans hsup) hinf⟩

/-- The constant `c` in `HasApproxGrad u x g` is the approximate limit of `u` at `x`. -/
theorem HasApproxGrad.apLimsup_eq (h : HasApproxGrad u x g) :
    ∃ c : ℝ, apLimsup u x = c ∧ apLiminf u x = c ∧
      ∀ ε > 0, HasDensity {y | ε * ‖y - x‖ < |u y - c - ⟪g, y - x⟫|} x 0 := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, (apLimsup_eq_of_hasApproxGrad_const hc).1,
    (apLimsup_eq_of_hasApproxGrad_const hc).2, hc⟩

/-- **Approximately differentiable points are not jump points.** -/
theorem HasApproxGrad.notMem_jumpSet (h : HasApproxGrad u x g) : x ∉ jumpSet u := by
  obtain ⟨c, h1, h2, -⟩ := h.apLimsup_eq
  rw [notMem_jumpSet_iff, h1, h2]

end Constant

/-! ### Uniqueness -/

section Unique

/-- **Uniqueness of the approximate gradient.** Two approximate gradients have the same constant
(the approximate limit), and if `w = g - g' ≠ 0` the cone `{‖w‖/2 ‖y - x‖ < ⟪w, y - x⟫}`, of
positive upper density, would lie in the union of the two exceptional sets for `ε = ‖w‖/4`. -/
theorem HasApproxGrad.unique (h : HasApproxGrad u x g) (h' : HasApproxGrad u x g') : g = g' := by
  obtain ⟨c, hc1, -, hc⟩ := h.apLimsup_eq
  obtain ⟨c', hc1', -, hc'⟩ := h'.apLimsup_eq
  have hcc : c = c' := by
    have := hc1.symm.trans hc1'
    exact_mod_cast this
  subst hcc
  by_contra hne
  have hw : g - g' ≠ 0 := sub_ne_zero.2 hne
  have hε : 0 < ‖g - g'‖ / 4 := by have := norm_pos_iff.2 hw; positivity
  refine not_hasDensity_zero_cone (x := x) hw
    (((hc _ hε).zero_union (hc' _ hε)).zero_of_subset fun y hy => ?_)
  by_contra hyE
  rw [mem_union, not_or] at hyE
  have h1 : |u y - c - ⟪g, y - x⟫| ≤ ‖g - g'‖ / 4 * ‖y - x‖ := not_lt.1 hyE.1
  have h2 : |u y - c - ⟪g', y - x⟫| ≤ ‖g - g'‖ / 4 * ‖y - x‖ := not_lt.1 hyE.2
  have hy' : ‖g - g'‖ / 2 * ‖y - x‖ < ⟪g - g', y - x⟫ := hy
  rw [inner_sub_left] at hy'
  linarith [abs_le.1 h1, abs_le.1 h2]

/-- If `g` is an approximate gradient of `u` at `x` then `apGrad u x = g`. -/
theorem HasApproxGrad.apGrad_eq (h : HasApproxGrad u x g) : apGrad u x = g := by
  have hex : ∃ g, HasApproxGrad u x g := ⟨g, h⟩
  unfold apGrad
  split_ifs
  exact (Exists.choose_spec hex).unique h

/-- `apGrad u x = 0` when `u` is not approximately differentiable at `x`. -/
theorem apGrad_of_not_exists (h : ¬ ∃ g, HasApproxGrad u x g) : apGrad u x = 0 := by
  unfold apGrad
  split_ifs
  rfl

/-- `apGrad u x` is an approximate gradient whenever one exists. -/
theorem hasApproxGrad_apGrad (h : ∃ g, HasApproxGrad u x g) : HasApproxGrad u x (apGrad u x) := by
  obtain ⟨g, hg⟩ := h
  rw [hg.apGrad_eq]
  exact hg

/-- `apGrad` depends only on the predicate `HasApproxGrad u x`. -/
theorem apGrad_congr_of_forall_iff (h : ∀ g, HasApproxGrad u x g ↔ HasApproxGrad v x g) :
    apGrad u x = apGrad v x := by
  by_cases hu : ∃ g, HasApproxGrad u x g
  · obtain ⟨g, hg⟩ := hu
    rw [hg.apGrad_eq, ((h g).1 hg).apGrad_eq]
  · rw [apGrad_of_not_exists hu, apGrad_of_not_exists fun ⟨g, hg⟩ => hu ⟨g, (h g).2 hg⟩]

end Unique

/-! ### Locality -/

section Locality

/-- **Locality of approximate gradients**: if `{u ≠ v}` has density `0` at `x`, an approximate
gradient of `u` at `x` is one of `v`. -/
theorem HasApproxGrad.congr_of_hasDensity_ne (hu : HasApproxGrad u x g)
    (h : HasDensity {y | u y ≠ v y} x 0) : HasApproxGrad v x g := by
  obtain ⟨c, hc⟩ := hu
  refine ⟨c, fun ε hε => ((hc ε hε).zero_union h).zero_of_subset fun y hy => ?_⟩
  by_cases huv : u y = v y
  · refine Or.inl ?_
    change ε * ‖y - x‖ < |u y - c - ⟪g, y - x⟫|
    rw [huv]
    exact hy
  · exact Or.inr huv

/-- **Locality of approximate gradients.** -/
theorem hasApproxGrad_congr_of_hasDensity_ne (h : HasDensity {y | u y ≠ v y} x 0) :
    HasApproxGrad u x g ↔ HasApproxGrad v x g :=
  ⟨fun hu => hu.congr_of_hasDensity_ne h,
    fun hv => hv.congr_of_hasDensity_ne (by simpa only [ne_comm] using h)⟩

/-- **Locality of `apGrad`**: if `{u ≠ v}` has density `0` at `x` then
`apGrad u x = apGrad v x`. -/
theorem apGrad_congr_of_hasDensity_ne (h : HasDensity {y | u y ≠ v y} x 0) :
    apGrad u x = apGrad v x :=
  apGrad_congr_of_forall_iff fun _ => hasApproxGrad_congr_of_hasDensity_ne h

/-- **Locality** (AFP Ch. 4): if `u = v` a.e. on a null-measurable set `A`
of density `1` at `x`, then `u` and `v` have the same approximate gradients at `x`. -/
theorem hasApproxGrad_congr_of_hasDensity_one (hA : NullMeasurableSet A volume)
    (hx : HasDensity A x 1) (h : ∀ᵐ y ∂volume, y ∈ A → u y = v y) :
    HasApproxGrad u x g ↔ HasApproxGrad v x g :=
  hasApproxGrad_congr_of_hasDensity_ne (hasDensity_setOf_ne_of_hasDensity_one hA hx h)

/-- **Locality of `apGrad`** (AFP Ch. 4). -/
theorem apGrad_congr_of_hasDensity_one (hA : NullMeasurableSet A volume)
    (hx : HasDensity A x 1) (h : ∀ᵐ y ∂volume, y ∈ A → u y = v y) :
    apGrad u x = apGrad v x :=
  apGrad_congr_of_hasDensity_ne (hasDensity_setOf_ne_of_hasDensity_one hA hx h)

/-- Functions that agree a.e. on an open set `V` have the same `apGrad` on `V`. -/
theorem apGrad_eq_of_ae_eq_on {V : Set (Rn n)} (hV : IsOpen V)
    (h : ∀ᵐ y ∂volume, y ∈ V → u y = v y) (hx : x ∈ V) : apGrad u x = apGrad v x :=
  apGrad_congr_of_hasDensity_ne
    (hasDensity_setOf_ne_of_ae_eq_on (hasDensity_compl_zero_of_isOpen hV hx) h)

/-- A.e.-equal functions have the same approximate gradients everywhere. -/
theorem hasApproxGrad_congr_ae (h : u =ᵐ[volume] v) :
    HasApproxGrad u x g ↔ HasApproxGrad v x g :=
  hasApproxGrad_congr_of_hasDensity_ne (hasDensity_setOf_ne_of_ae_eq h x)

/-- A.e.-equal functions have the same `apGrad` everywhere. -/
theorem apGrad_congr_ae (h : u =ᵐ[volume] v) : apGrad u = apGrad v :=
  funext fun x => apGrad_congr_of_hasDensity_ne (hasDensity_setOf_ne_of_ae_eq h x)

end Locality

/-! ### Affine functions, sums with differentiable functions, scaling -/

section Affine

/-- A constant has approximate gradient `0`. -/
theorem hasApproxGrad_const (β : ℝ) : HasApproxGrad (fun _ : Rn n => β) x 0 := by
  refine ⟨β, fun ε hε => hasDensity_empty.zero_of_subset fun y hy => ?_⟩
  have hy : ε * ‖y - x‖ < |β - β - ⟪(0 : Rn n), y - x⟫| := hy
  rw [sub_self, inner_zero_left, sub_zero, abs_zero] at hy
  exact absurd hy (not_lt.2 (by positivity))

/-- An affine function `y ↦ a + ⟪g, y⟫` has approximate gradient `g`. -/
theorem hasApproxGrad_affine (a : ℝ) (g : Rn n) : HasApproxGrad (fun y => a + ⟪g, y⟫) x g := by
  refine ⟨a + ⟪g, x⟫, fun ε hε => hasDensity_empty.zero_of_subset fun y hy => ?_⟩
  have hy : ε * ‖y - x‖ < |a + ⟪g, y⟫ - (a + ⟪g, x⟫) - ⟪g, y - x⟫| := hy
  rw [inner_sub_right, show a + ⟪g, y⟫ - (a + ⟪g, x⟫) - (⟪g, y⟫ - ⟪g, x⟫) = 0 by ring,
    abs_zero] at hy
  exact absurd hy (not_lt.2 (by positivity))

/-- `apGrad` of an affine function. -/
theorem apGrad_affine (a : ℝ) (g : Rn n) : apGrad (fun y => a + ⟪g, y⟫) x = g :=
  (hasApproxGrad_affine a g).apGrad_eq

/-- **Stability under adding a differentiable function**: if `g` is an approximate gradient of
`u` at `x` and `f` has gradient `g'` at `x`, then `g + g'` is an approximate gradient of `u + f`. -/
theorem HasApproxGrad.add_hasGradientAt (hu : HasApproxGrad u x g) (hf : HasGradientAt f g' x) :
    HasApproxGrad (fun y => u y + f y) x (g + g') := by
  obtain ⟨c, hc⟩ := hu
  refine ⟨c + f x, fun ε hε => ?_⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ, hδ, hδf⟩ :=
    Metric.eventually_nhds_iff_ball.1 ((hasGradientAt_iff_isLittleO.1 hf).def hε2)
  refine (hc _ hε2).zero_of_inter_ball_subset hδ fun y ⟨hy, hyb⟩ => ?_
  by_contra hyE
  have h1 : |u y - c - ⟪g, y - x⟫| ≤ ε / 2 * ‖y - x‖ := not_lt.1 hyE
  have h2 : ‖f y - f x - ⟪g', y - x⟫‖ ≤ ε / 2 * ‖y - x‖ := hδf y hyb
  rw [Real.norm_eq_abs] at h2
  have hy' : ε * ‖y - x‖ < |u y + f y - (c + f x) - ⟪g + g', y - x⟫| := hy
  rw [show u y + f y - (c + f x) - ⟪g + g', y - x⟫ =
    (u y - c - ⟪g, y - x⟫) + (f y - f x - ⟪g', y - x⟫) by rw [inner_add_left]; ring] at hy'
  linarith [abs_add_le (u y - c - ⟪g, y - x⟫) (f y - f x - ⟪g', y - x⟫)]

/-- A function with gradient `g` at `x` has approximate gradient `g` at `x`. -/
theorem HasGradientAt.hasApproxGrad (hf : HasGradientAt f g x) : HasApproxGrad f x g := by
  simpa using (hasApproxGrad_const (x := x) 0).add_hasGradientAt hf

/-- `apGrad` of a function differentiable at `x` is its gradient. -/
theorem HasGradientAt.apGrad_eq (hf : HasGradientAt f g x) : apGrad f x = g :=
  (HasGradientAt.hasApproxGrad hf).apGrad_eq

/-- `∇(αu + β) = α ∇u` for approximate gradients. -/
theorem HasApproxGrad.const_mul_add (hu : HasApproxGrad u x g) (α β : ℝ) :
    HasApproxGrad (fun y => α * u y + β) x (α • g) := by
  obtain ⟨c, hc⟩ := hu
  refine ⟨α * c + β, fun ε hε => ?_⟩
  have key : ∀ y, α * u y + β - (α * c + β) - ⟪α • g, y - x⟫ =
      α * (u y - c - ⟪g, y - x⟫) := fun y => by rw [real_inner_smul_left]; ring
  rcases eq_or_ne α 0 with rfl | hα
  · refine hasDensity_empty.zero_of_subset fun y hy => ?_
    have hy : ε * ‖y - x‖ < |0 * u y + β - (0 * c + β) - ⟪(0 : ℝ) • g, y - x⟫| := hy
    rw [key, zero_mul, abs_zero] at hy
    exact absurd hy (not_lt.2 (by positivity))
  · have hα' : 0 < |α| := abs_pos.2 hα
    refine (hc (ε / |α|) (div_pos hε hα')).zero_of_subset fun y hy => ?_
    have hy : ε * ‖y - x‖ < |α * u y + β - (α * c + β) - ⟪α • g, y - x⟫| := hy
    rw [key, abs_mul] at hy
    change ε / |α| * ‖y - x‖ < |u y - c - ⟪g, y - x⟫|
    rw [div_mul_eq_mul_div, div_lt_iff₀ hα']
    linarith

/-- `apGrad (αu + β) = α apGrad u`. -/
theorem apGrad_const_mul_add (α β : ℝ) :
    apGrad (fun y => α * u y + β) x = α • apGrad u x := by
  by_cases h : ∃ g, HasApproxGrad u x g
  · obtain ⟨g, hg⟩ := h
    rw [hg.apGrad_eq, (hg.const_mul_add α β).apGrad_eq]
  · rw [apGrad_of_not_exists h, smul_zero]
    rcases eq_or_ne α 0 with rfl | hα
    · simpa using (hasApproxGrad_const (x := x) β).apGrad_eq
    · refine apGrad_of_not_exists fun ⟨g', hg'⟩ => h ⟨α⁻¹ • g', ?_⟩
      have := hg'.const_mul_add α⁻¹ (-α⁻¹ * β)
      convert this using 1
      funext y
      field_simp
      ring

end Affine

/-! ### Chain rule -/

section Chain

/-- **Chain rule**, with the constant made explicit: if `φ` has derivative `d` at `c` then
`d • g` is an approximate gradient of `φ ∘ u` at `x`. Only differentiability of `φ` at `c` is
used: off the exceptional set `|u y - c| ≤ (‖g‖ + 1)‖y - x‖` is small. -/
theorem hasApproxGrad_comp_of_const {φ : ℝ → ℝ} {d : ℝ}
    (hc : ∀ ε > 0, HasDensity {y | ε * ‖y - x‖ < |u y - c - ⟪g, y - x⟫|} x 0)
    (hφ : HasDerivAt φ d c) : HasApproxGrad (fun y => φ (u y)) x (d • g) := by
  refine ⟨φ c, fun ε hε => ?_⟩
  have hK : 0 < ‖g‖ + 1 := by positivity
  set ε₁ := min 1 (ε / (2 * (|d| + 1))) with hε₁_def
  have hε₁ : 0 < ε₁ := lt_min one_pos (by positivity)
  have hη : 0 < ε / (2 * (‖g‖ + 1)) := by positivity
  obtain ⟨δ, hδ, hδφ⟩ := Metric.eventually_nhds_iff_ball.1 (hφ.isLittleO.def hη)
  refine (hc ε₁ hε₁).zero_of_inter_ball_subset (div_pos hδ hK) fun y ⟨hy, hyb⟩ => ?_
  by_contra hyE
  have h1 : |u y - c - ⟪g, y - x⟫| ≤ ε₁ * ‖y - x‖ := not_lt.1 hyE
  have hyx : ‖y - x‖ < δ / (‖g‖ + 1) := by rwa [mem_ball, dist_eq_norm] at hyb
  have h2 : |u y - c| ≤ (‖g‖ + 1) * ‖y - x‖ :=
    (abs_sub_le_of_abs_sub_inner_le h1).trans
      (mul_le_mul_of_nonneg_right (by linarith [min_le_left 1 (ε / (2 * (|d| + 1)))])
        (norm_nonneg _))
  have h3 : |u y - c| < δ :=
    calc |u y - c| ≤ (‖g‖ + 1) * ‖y - x‖ := h2
      _ < (‖g‖ + 1) * (δ / (‖g‖ + 1)) := mul_lt_mul_of_pos_left hyx hK
      _ = δ := by field_simp
  have h4 := hδφ (u y) (by rwa [mem_ball, Real.dist_eq])
  simp only [smul_eq_mul, Real.norm_eq_abs] at h4
  have h5 : |φ (u y) - φ c - (u y - c) * d| ≤ ε / 2 * ‖y - x‖ :=
    calc |φ (u y) - φ c - (u y - c) * d| ≤ ε / (2 * (‖g‖ + 1)) * |u y - c| := h4
      _ ≤ ε / (2 * (‖g‖ + 1)) * ((‖g‖ + 1) * ‖y - x‖) :=
          mul_le_mul_of_nonneg_left h2 hη.le
      _ = ε / 2 * ‖y - x‖ := by field_simp
  have hd : |d| * (ε / (2 * (|d| + 1))) ≤ ε / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg d]
  have h6 : |d * (u y - c - ⟪g, y - x⟫)| ≤ ε / 2 * ‖y - x‖ := by
    rw [abs_mul]
    calc |d| * |u y - c - ⟪g, y - x⟫| ≤ |d| * (ε₁ * ‖y - x‖) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg d)
      _ ≤ |d| * (ε / (2 * (|d| + 1)) * ‖y - x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _)
            (norm_nonneg _)) (abs_nonneg d)
      _ = |d| * (ε / (2 * (|d| + 1))) * ‖y - x‖ := by ring
      _ ≤ ε / 2 * ‖y - x‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)
  have hy' : ε * ‖y - x‖ < |φ (u y) - φ c - ⟪d • g, y - x⟫| := hy
  rw [show φ (u y) - φ c - ⟪d • g, y - x⟫ =
    (φ (u y) - φ c - (u y - c) * d) + d * (u y - c - ⟪g, y - x⟫) by
      rw [real_inner_smul_left]; ring] at hy'
  linarith [abs_add_le (φ (u y) - φ c - (u y - c) * d) (d * (u y - c - ⟪g, y - x⟫))]

/-- **Chain rule for approximate gradients**: if `g` is an approximate gradient of `u` at `x`,
the approximate limit of `u` at `x` is `c`, and `φ` has derivative `d` at `c`, then
`∇(φ ∘ u)(x) = d • g`. -/
theorem HasApproxGrad.comp {φ : ℝ → ℝ} {d : ℝ} (hu : HasApproxGrad u x g)
    (hcu : apLimsup u x = c) (hφ : HasDerivAt φ d c) :
    HasApproxGrad (fun y => φ (u y)) x (d • g) := by
  obtain ⟨c₀, h1, -, hc₀⟩ := hu.apLimsup_eq
  have : c₀ = c := by
    have := h1.symm.trans hcu
    exact_mod_cast this
  subst this
  exact hasApproxGrad_comp_of_const hc₀ hφ

/-- **Chain rule for differentiable `φ`** (in particular `C¹`): `∇(φ ∘ u)(x) = φ'(ũ(x)) ∇u(x)`,
where `ũ(x) = (apLimsup u x).toReal` is the (finite) approximate limit. -/
theorem HasApproxGrad.comp_deriv {φ : ℝ → ℝ} (hu : HasApproxGrad u x g)
    (hφ : Differentiable ℝ φ) :
    HasApproxGrad (fun y => φ (u y)) x (deriv φ (apLimsup u x).toReal • g) := by
  obtain ⟨c₀, h1, -, -⟩ := hu.apLimsup_eq
  rw [h1, EReal.toReal_coe]
  exact hu.comp h1 (hφ c₀).hasDerivAt

end Chain

/-! ### Level sets and truncation -/

section LevelSets

/-- **The approximate gradient vanishes at density points of a level set**: if `{u ≠ c}` has
density `0` at `x` then every approximate gradient of `u` at `x` is `0`. If `g ≠ 0`, the two
cones `{±⟪g, y - x⟫ > ‖g‖/2 ‖y - x‖}` have positive upper density, so each contains points of
`{u = c}` outside the exceptional set for `ε = ‖g‖/4`; at such points `c - c₀` would be both
positive and negative. -/
theorem HasApproxGrad.eq_zero_of_hasDensity_ne (hu : HasApproxGrad u x g)
    (hc : HasDensity {y | u y ≠ c} x 0) : g = 0 := by
  obtain ⟨c₀, hc₀⟩ := hu
  by_contra hg
  have hg0 : 0 < ‖g‖ := norm_pos_iff.2 hg
  have hε : 0 < ‖g‖ / 4 := by positivity
  have hD := (hc₀ _ hε).zero_union hc
  obtain ⟨y₁, ⟨hy₁C, hy₁D⟩, -⟩ := nonempty_inter_ball_of_not_hasDensity_zero
    (not_hasDensity_zero_diff (not_hasDensity_zero_cone (x := x) hg) hD) one_pos
  obtain ⟨y₂, ⟨hy₂C, hy₂D⟩, -⟩ := nonempty_inter_ball_of_not_hasDensity_zero
    (not_hasDensity_zero_diff (not_hasDensity_zero_cone (x := x) (neg_ne_zero.2 hg)) hD) one_pos
  rw [mem_union, not_or] at hy₁D hy₂D
  have a1 := abs_le.1 (not_lt.1
    (show ¬ (‖g‖ / 4 * ‖y₁ - x‖ < |u y₁ - c₀ - ⟪g, y₁ - x⟫|) from hy₁D.1))
  have a2 := abs_le.1 (not_lt.1
    (show ¬ (‖g‖ / 4 * ‖y₂ - x‖ < |u y₂ - c₀ - ⟪g, y₂ - x⟫|) from hy₂D.1))
  have e1 : u y₁ = c := not_not.1 (show ¬ (u y₁ ≠ c) from hy₁D.2)
  have e2 : u y₂ = c := not_not.1 (show ¬ (u y₂ ≠ c) from hy₂D.2)
  have h1 : ‖g‖ / 2 * ‖y₁ - x‖ < ⟪g, y₁ - x⟫ := hy₁C
  have h2 : ‖-g‖ / 2 * ‖y₂ - x‖ < ⟪-g, y₂ - x⟫ := hy₂C
  rw [norm_neg, inner_neg_left] at h2
  rw [e1] at a1
  rw [e2] at a2
  nlinarith [mul_nonneg hg0.le (norm_nonneg (y₁ - x)), mul_nonneg hg0.le (norm_nonneg (y₂ - x))]

/-- `apGrad u x = 0` when `{u ≠ c}` has density `0` at `x`. -/
theorem apGrad_eq_zero_of_hasDensity_ne (hc : HasDensity {y | u y ≠ c} x 0) : apGrad u x = 0 := by
  by_cases h : ∃ g, HasApproxGrad u x g
  · obtain ⟨g, hg⟩ := h
    rw [hg.apGrad_eq, hg.eq_zero_of_hasDensity_ne hc]
  · exact apGrad_of_not_exists h

/-- **`∇u = 0` a.e. on a level set**: if `u = c` a.e. on a null-measurable set `A`, then
`apGrad u = 0` a.e. on `A`. -/
theorem ae_apGrad_eq_zero_of_ae_eq_const (hA : NullMeasurableSet A volume)
    (h : ∀ᵐ y ∂volume, y ∈ A → u y = c) : ∀ᵐ x ∂volume, x ∈ A → apGrad u x = 0 := by
  filter_upwards [ae_hasDensity_one hA] with x hx hxA
  exact apGrad_eq_zero_of_hasDensity_ne (c := c)
    (hasDensity_setOf_ne_of_hasDensity_one (v := fun _ => c) hA (hx hxA) h)

/-- `T_k u = k` where `u ≥ k ≥ 0`. -/
theorem truncate_eq_of_le {k : ℝ} (hk : 0 ≤ k) (h : k ≤ u x) : truncate k u x = k := by
  rw [truncate, min_eq_right h, max_eq_right (by linarith)]

/-- `T_k u = -k` where `u ≤ -k ≤ 0`. -/
theorem truncate_eq_of_le_neg {k : ℝ} (hk : 0 ≤ k) (h : u x ≤ -k) : truncate k u x = -k := by
  rw [truncate, min_eq_left (by linarith), max_eq_left h]

/-- **`∇(max a (min u b)) = ∇u` a.e. on `{a < u < b}`** (clamp to `[a, b]`). -/
theorem ae_apGrad_clamp_eq (hu : AEMeasurable u volume) (a b : ℝ) :
    ∀ᵐ x ∂volume, a < u x → u x < b →
      apGrad (fun y => max a (min (u y) b)) x = apGrad u x := by
  have hA : NullMeasurableSet ({y | a < u y} ∩ {y | u y < b}) volume :=
    (nullMeasurableSet_lt aemeasurable_const hu).inter
      (nullMeasurableSet_lt hu aemeasurable_const)
  filter_upwards [ae_hasDensity_one hA] with x hx hxa hxb
  refine apGrad_congr_of_hasDensity_one hA (hx ⟨hxa, hxb⟩) (Eventually.of_forall fun y hy => ?_)
  have h1 : a < u y := hy.1
  have h2 : u y < b := hy.2
  rw [min_eq_left h2.le, max_eq_right h1.le]

/-- **`∇(max a (min u b)) = 0` a.e. on `{u ≤ a} ∪ {u ≥ b}`**, `a ≤ b`. -/
theorem ae_apGrad_clamp_eq_zero (hu : AEMeasurable u volume) {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ x ∂volume, (u x ≤ a ∨ b ≤ u x) → apGrad (fun y => max a (min (u y) b)) x = 0 := by
  filter_upwards [ae_apGrad_eq_zero_of_ae_eq_const (u := fun y => max a (min (u y) b)) (c := a)
      (nullMeasurableSet_le hu aemeasurable_const) (Eventually.of_forall fun y hy => by
        have hy : u y ≤ a := hy
        rw [min_eq_left (hy.trans hab), max_eq_left hy]),
    ae_apGrad_eq_zero_of_ae_eq_const (u := fun y => max a (min (u y) b)) (c := b)
      (nullMeasurableSet_le aemeasurable_const hu) (Eventually.of_forall fun y hy => by
        have hy : b ≤ u y := hy
        rw [min_eq_right hy, max_eq_right hab])] with x h1 h2 hx
  rcases hx with h | h
  · exact h1 h
  · exact h2 h

/-- **`∇(T_k u) = ∇u` a.e. on `{|u| < k}`.** -/
theorem ae_apGrad_truncate_eq (hu : AEMeasurable u volume) (k : ℝ) :
    ∀ᵐ x ∂volume, |u x| < k → apGrad (truncate k u) x = apGrad u x := by
  have hA : NullMeasurableSet {y | |u y| < k} volume :=
    nullMeasurableSet_lt (continuous_abs.measurable.comp_aemeasurable hu) aemeasurable_const
  filter_upwards [ae_hasDensity_one hA] with x hx hxk
  exact apGrad_congr_of_hasDensity_one hA (hx hxk)
    (Eventually.of_forall fun y hy => truncate_of_abs_le (le_of_lt hy))

/-- **`∇(T_k u) = 0` a.e. on `{|u| ≥ k}`**, `k ≥ 0`. -/
theorem ae_apGrad_truncate_eq_zero (hu : AEMeasurable u volume) {k : ℝ} (hk : 0 ≤ k) :
    ∀ᵐ x ∂volume, k ≤ |u x| → apGrad (truncate k u) x = 0 := by
  have h1 : NullMeasurableSet {y | k ≤ u y} volume :=
    nullMeasurableSet_le aemeasurable_const hu
  have h2 : NullMeasurableSet {y | u y ≤ -k} volume :=
    nullMeasurableSet_le hu aemeasurable_const
  filter_upwards [ae_apGrad_eq_zero_of_ae_eq_const (u := truncate k u) (c := k) h1
      (Eventually.of_forall fun y hy => truncate_eq_of_le hk hy),
    ae_apGrad_eq_zero_of_ae_eq_const (u := truncate k u) (c := -k) h2
      (Eventually.of_forall fun y hy => truncate_eq_of_le_neg hk hy)] with x hx1 hx2 hxk
  rcases le_abs'.1 hxk with h | h
  · exact hx2 h
  · exact hx1 h

/-- `‖∇(T_k u)‖ ≤ ‖∇u‖` a.e., `k ≥ 0`. -/
theorem ae_norm_apGrad_truncate_le (hu : AEMeasurable u volume) {k : ℝ} (hk : 0 ≤ k) :
    ∀ᵐ x ∂volume, ‖apGrad (truncate k u) x‖ ≤ ‖apGrad u x‖ := by
  filter_upwards [ae_apGrad_truncate_eq hu k, ae_apGrad_truncate_eq_zero hu hk] with x h1 h2
  rcases lt_or_ge |u x| k with h | h
  · rw [h1 h]
  · rw [h2 h, norm_zero]
    exact norm_nonneg _

/-- `∇(T_k u) → ∇u` a.e. as `k → ∞`; in fact `∇(T_k u)(x) = ∇u(x)` for all `k > |u x|`. -/
theorem ae_tendsto_apGrad_truncate (hu : AEMeasurable u volume) :
    ∀ᵐ x ∂volume, Tendsto (fun k : ℕ => apGrad (truncate k u) x) atTop (𝓝 (apGrad u x)) := by
  filter_upwards [ae_all_iff.2 fun k : ℕ => ae_apGrad_truncate_eq hu (k : ℝ)] with x hx
  obtain ⟨N, hN⟩ := exists_nat_gt |u x|
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  exact (hx k (hN.trans_le (by exact_mod_cast hk))).symm

end LevelSets

end GMTFoundations
