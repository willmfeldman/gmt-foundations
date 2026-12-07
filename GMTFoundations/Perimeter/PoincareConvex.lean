/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Perimeter.Poincare
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Poincaré inequalities on bounded convex sets

For a convex measurable set `C ⊆ ℝᵈ` of positive measure whose points are at mutual distance at
most `D`, and `u ∈ C¹(ℝᵈ)`, this file proves the `L¹` Poincaré inequality
`∫_C |u - u_C| ≤ 2ᵈ D ∫_C |Du|` and, for `d ≥ 2`, its localization to measurable subsets
`A ⊆ C`: if `|A| ≤ τᵈ |C|` with `0 < τ ≤ 1`, then `∫_A |u - u_C| ≤ 2ᵈ D τ ∫_C |Du|`. Taking
`τ = (|A|/|C|)^{1/d}` gives the weak-type Sobolev–Poincaré inequality
`∫_A |u - u_C| ≤ 2ᵈ D |C|^{-1/d} |A|^{1/d} ∫_C |Du|` (GT (7.45) and Lemma 7.16 integrated over
`A`), whose indicator case is the relative isoperimetric inequality with exponent `(d-1)/d`
(`GMTFoundations/Perimeter/RelativeIsoperimetric.lean`).

References: D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second
Order*, Springer, Classics in Mathematics reprint, 2001 (GT), Lemma 7.16; L. C. Evans,
R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, rev. ed., CRC Press, 2015 (EG),
Thm 4.9.

## Main results

* `GMTFoundations.lintegral_enorm_sub_setAverage_le_of_convex`: the `L¹` Poincaré inequality
  `∫_C |u - u_C| ≤ 2ᵈ D ∫_C |Du|` on a convex set of diameter at most `D`.
* `GMTFoundations.setLIntegral_enorm_sub_setAverage_le_of_convex`: for `d ≥ 2`, the localized
  inequality `∫_A |u - u_C| ≤ 2ᵈ D τ ∫_C |Du|` for `A ⊆ C` with `|A| ≤ τᵈ |C|`, `0 < τ ≤ 1`.

## Proof

Both inequalities generalize the segment-formula proof of the Poincaré inequality on balls in
`GMTFoundations/Perimeter/Poincare.lean` (`GMTFoundations.lintegral_lintegral_enorm_sub_le`),
which only uses convexity.
With `G = 1_C |Du|` and the segment formula,
`∫_C ∫_A |u(y) - u(x)| dx dy ≤ D ∫₀¹ Φ(t) dt`, `Φ(t) = ∫_C ∫_A G(x + t(y - x)) dx dy`.
There are two bounds for `Φ(t)`. Integrating first in `y` (Jacobian `tᵈ`) gives
`Φ(t) ≤ t⁻ᵈ |A| ∫ G`; integrating in whichever variable has Jacobian at least `2⁻ᵈ` gives
`Φ(t) ≤ 2ᵈ |C| ∫ G` (`GMTFoundations.lintegral_lintegral_comp_segment_le`). The second bound on
`(0, 1]` is the `L¹` inequality. For the localized inequality, split `(0, 1]` at `s = τ/2`: the
second bound on `(0, s]` and the first on `(s, 1]`, where `∫_s^1 t⁻ᵈ dt ≤ s^{1-d}/(d-1)`, give
`∫₀¹ Φ ≤ (2^{d-1} τ + 2^{d-1} τ/(d-1)) |C| ∫ G ≤ 2ᵈ τ |C| ∫ G`. Finally
`|u(x) - u_C| ≤ |C|⁻¹ ∫_C |u(x) - u(y)| dy`. This replaces the Riesz-potential estimate of GT
Lemma 7.16 and the rearrangement bound for `∫_A |x - z|^{1-d} dx` by a direct change of variables.
-/

open MeasureTheory Metric Set Filter Topology Function
open scoped NNReal ENNReal

public section

namespace GMTFoundations

variable {d : ℕ}

/-! ### Change of variables -/

/-- `∫ G(s y + c) dy = s⁻ᵈ ∫ G` for `s > 0`. -/
theorem lintegral_comp_smul_add_eq {G : E d → ℝ≥0∞} (hG : Measurable G) {s : ℝ} (hs : 0 < s)
    (c : E d) : ∫⁻ y, G (s • y + c) = ENNReal.ofReal ((s ^ d)⁻¹) * ∫⁻ z, G z := by
  have hmap := Measure.map_addHaar_smul (volume : Measure (E d)) hs.ne'
  rw [finrank_euclideanSpace_fin] at hmap
  calc ∫⁻ y, G (s • y + c) = ENNReal.ofReal |(s ^ d)⁻¹| * ∫⁻ z, G (z + c) := by
        rw [← smul_eq_mul, ← lintegral_smul_measure, ← hmap,
          lintegral_map (f := fun a ↦ G (a + c)) (hG.comp (measurable_add_const c))
            (measurable_const_smul s)]
    _ = ENNReal.ofReal ((s ^ d)⁻¹) * ∫⁻ z, G z := by
        rw [lintegral_add_right_eq_self (μ := volume) G c, abs_of_nonneg (by positivity)]

/-- Integrating first in `y` (Jacobian `tᵈ`):
`∫_C ∫_A G(x + t(y - x)) dx dy ≤ t⁻ᵈ |A| ∫ G` for `t > 0`. -/
theorem lintegral_lintegral_comp_segment_le_inv_pow {G : E d → ℝ≥0∞} (hG : Measurable G)
    (A C : Set (E d)) {t : ℝ} (ht : 0 < t) :
    ∫⁻ y in C, ∫⁻ x in A, G (x + t • (y - x)) ≤
      volume A * ENNReal.ofReal ((t ^ d)⁻¹) * ∫⁻ w, G w := by
  have hmeas : Measurable fun p : E d × E d ↦ G (p.2 + t • (p.1 - p.2)) := hG.comp (by fun_prop)
  rw [lintegral_lintegral_swap (μ := volume.restrict C) (ν := volume.restrict A)
    (f := fun y x ↦ G (x + t • (y - x))) hmeas.aemeasurable]
  calc ∫⁻ x in A, ∫⁻ y in C, G (x + t • (y - x))
      ≤ ∫⁻ _ in A, ENNReal.ofReal ((t ^ d)⁻¹) * ∫⁻ w, G w := by
        refine lintegral_mono fun x ↦ ?_
        calc ∫⁻ y in C, G (x + t • (y - x)) ≤ ∫⁻ y, G (x + t • (y - x)) :=
              setLIntegral_le_lintegral _ _
          _ = ∫⁻ y, G (t • y + (x - t • x)) := by
              congr 1
              funext y
              rw [smul_sub]
              abel_nf
          _ = _ := lintegral_comp_smul_add_eq hG ht _
    _ = volume A * ENNReal.ofReal ((t ^ d)⁻¹) * ∫⁻ w, G w := by
        rw [setLIntegral_const]
        ring

/-- `∫_s^1 t⁻ᵈ dt ≤ s^{1-d}/(d-1)` for `d = k + 2` and `0 < s ≤ 1`. -/
theorem setLIntegral_inv_pow_le (k : ℕ) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    ∫⁻ t in Ioc s 1, ENNReal.ofReal ((t ^ (k + 2))⁻¹) ≤
      ENNReal.ofReal ((s ^ (k + 1))⁻¹ / ((k : ℝ) + 1)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (t ^ (k + 2))⁻¹) (Icc s 1) :=
    (continuousOn_pow _).inv₀ fun t ht ↦ pow_ne_zero _ (hs.trans_le ht.1).ne'
  have hint : IntegrableOn (fun t : ℝ ↦ (t ^ (k + 2))⁻¹) (Ioc s 1) :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun t ht ↦
      inv_nonneg.2 (pow_nonneg (hs.trans ht.1).le _)))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← intervalIntegral.integral_of_le hs1]
  have h0 : (0 : ℝ) ∉ uIcc s 1 := by
    rw [uIcc_of_le hs1]
    exact fun h ↦ (lt_irrefl _ (hs.trans_le h.1))
  have heq : (fun t : ℝ ↦ (t ^ (k + 2))⁻¹) = fun t ↦ t ^ (-((k : ℤ) + 2)) := by
    funext t
    rw [zpow_neg, ← Int.ofNat_two, ← Nat.cast_add, zpow_natCast]
  rw [heq, integral_zpow (Or.inr ⟨by omega, h0⟩)]
  have hsk : (s ^ (-((k : ℤ) + 2) + 1)) = (s ^ (k + 1))⁻¹ := by
    rw [show -((k : ℤ) + 2) + 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  rw [hsk, one_zpow]
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hpos : 0 ≤ (s ^ (k + 1))⁻¹ := by positivity
  rw [show ((-((k : ℤ) + 2) : ℤ) : ℝ) + 1 = -((k : ℝ) + 1) by push_cast; ring, div_neg,
    ← neg_div, neg_sub]
  gcongr
  linarith

/-! ### The double-integral estimate -/

/-- **Segment estimate on a convex set.** For `u ∈ C¹`, a convex measurable `C` with
`dist ≤ D` on `C`, `A ⊆ C` and `G = 1_C |Du|`:
`∫_C ∫_A |u(y) - u(x)| dx dy ≤ D ∫₀¹ ∫_C ∫_A G(x + t(y - x)) dx dy dt`. -/
theorem lintegral_lintegral_enorm_sub_le_segment {u : E d → ℝ} (hu : ContDiff ℝ 1 u)
    {A C : Set (E d)} (hC : Convex ℝ C) (hCm : MeasurableSet C) (hAm : MeasurableSet A)
    (hAC : A ⊆ C) {D : ℝ} (hD : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ D) :
    ∫⁻ y in C, ∫⁻ x in A, ‖u y - u x‖ₑ ≤
      ENNReal.ofReal D * ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in C, ∫⁻ x in A,
        C.indicator (fun w ↦ ‖fderiv ℝ u w‖ₑ) (x + t • (y - x)) := by
  set g : E d → ℝ≥0∞ := fun w ↦ ‖fderiv ℝ u w‖ₑ with hg_def
  have hg : Measurable g := (hu.continuous_fderiv one_ne_zero).eNorm.measurable
  set G := C.indicator g with hG_def
  have hG : Measurable G := hg.indicator hCm
  set F : E d → E d → ℝ → ℝ≥0∞ := fun y x t ↦ G (x + t • (y - x)) with hF_def
  have hFm : Measurable fun p : (E d × ℝ) × E d ↦ F p.1.1 p.2 p.1.2 := hG.comp (by fun_prop)
  have hpt : ∀ y ∈ C, ∀ x ∈ A,
      ‖u y - u x‖ₑ ≤ ENNReal.ofReal D * ∫⁻ t in Ioc (0 : ℝ) 1, F y x t := by
    intro y hy x hx
    refine (enorm_sub_le_lintegral_segment hu y x).trans ?_
    gcongr ?_ * ?_
    · rw [← ofReal_norm, ← dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal (hD y hy x (hAC hx))
    · refine (setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_).le
      change _ = C.indicator g _
      rw [indicator_of_mem (hC.add_smul_sub_mem (hAC hx) hy (Ioc_subset_Icc_self ht))]
  calc ∫⁻ y in C, ∫⁻ x in A, ‖u y - u x‖ₑ
      ≤ ∫⁻ y in C, ∫⁻ x in A, ENNReal.ofReal D * ∫⁻ t in Ioc (0 : ℝ) 1, F y x t :=
        setLIntegral_mono' hCm fun y hy ↦ setLIntegral_mono' hAm fun x hx ↦ hpt y hy x hx
    _ = ENNReal.ofReal D * ∫⁻ y in C, ∫⁻ x in A, ∫⁻ t in Ioc (0 : ℝ) 1, F y x t := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        funext y
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal D * ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in C, ∫⁻ x in A, F y x t := by
        congr 1
        have h1 : ∀ y, ∫⁻ x in A, ∫⁻ t in Ioc (0 : ℝ) 1, F y x t =
            ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x in A, F y x t := fun y ↦
          lintegral_lintegral_swap (μ := volume.restrict A)
            (ν := volume.restrict (Ioc (0 : ℝ) 1)) (f := fun x t ↦ F y x t)
            ((hG.comp (by fun_prop) :
              Measurable fun p : E d × ℝ ↦ G (p.1 + p.2 • (y - p.1)))).aemeasurable
        simp_rw [h1]
        have hH : Measurable fun p : E d × ℝ ↦ ∫⁻ x in A, F p.1 x p.2 :=
          hFm.lintegral_prod_right'
        exact lintegral_lintegral_swap (μ := volume.restrict C)
          (ν := volume.restrict (Ioc (0 : ℝ) 1)) (f := fun y t ↦ ∫⁻ x in A, F y x t)
          hH.aemeasurable

/-- `|u(x) - u_C| ≤ |C|⁻¹ ∫_C |u(x) - u(y)| dy` for `u` integrable on `C`, `0 < |C| < ∞`. -/
theorem enorm_sub_setAverage_le_of_integrableOn {u : E d → ℝ} {C : Set (E d)}
    (hu : IntegrableOn u C) (hC0 : volume C ≠ 0) (hCt : volume C ≠ ⊤) (x : E d) :
    ‖u x - ⨍ y in C, u y‖ₑ ≤ (volume C)⁻¹ * ∫⁻ y in C, ‖u x - u y‖ₑ := by
  set V := (volume C).toReal with hV_def
  have hV : 0 < V := ENNReal.toReal_pos hC0 hCt
  have hint' : IntegrableOn (fun y ↦ u x - u y) C := (integrableOn_const (C := u x) hCt).sub hu
  have heq : u x - ⨍ y in C, u y = V⁻¹ * ∫ y in C, (u x - u y) := by
    rw [setAverage_eq, integral_sub (integrableOn_const (C := u x) hCt) hu, setIntegral_const,
      smul_eq_mul, smul_eq_mul]
    have hVr : volume.real C = V := rfl
    rw [hVr]
    field_simp
  rw [heq, ← ofReal_norm, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hV.le),
    ENNReal.ofReal_mul (inv_nonneg.2 hV.le), ENNReal.ofReal_inv_of_pos hV, hV_def,
    ENNReal.ofReal_toReal hCt]
  gcongr
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hint']
  exact ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)

/-- A set of positive measure on which `dist ≤ D` has finite measure. -/
theorem volume_ne_top_of_dist_le {C : Set (E d)} (hC0 : volume C ≠ 0) {D : ℝ}
    (hD : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ D) : volume C ≠ ⊤ := by
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero hC0
  exact ne_top_of_le_ne_top measure_closedBall_lt_top.ne
    (measure_mono fun y hy ↦ mem_closedBall.2 (hD y hy x₀ hx₀))

/-- A continuous function is integrable on a set on which `dist ≤ D`. -/
theorem integrableOn_of_dist_le {u : E d → ℝ} (hu : Continuous u) {C : Set (E d)} {D : ℝ}
    (hD : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ D) : IntegrableOn u C := by
  rcases C.eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · rw [h]
    exact integrableOn_empty
  exact (hu.continuousOn.integrableOn_compact (isCompact_closedBall x₀ D)).mono_set
    fun y hy ↦ mem_closedBall.2 (hD y hy x₀ hx₀)

/-- `∫_A |u - u_C| ≤ |C|⁻¹ ∫_C ∫_A |u(y) - u(x)| dx dy`. -/
private theorem setLIntegral_enorm_sub_setAverage_le_lintegral_lintegral {u : E d → ℝ}
    (hu : Continuous u) {A C : Set (E d)} (hC0 : volume C ≠ 0) {D : ℝ}
    (hD : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ D) :
    ∫⁻ x in A, ‖u x - ⨍ y in C, u y‖ₑ ≤
      (volume C)⁻¹ * ∫⁻ y in C, ∫⁻ x in A, ‖u y - u x‖ₑ := by
  have hCt := volume_ne_top_of_dist_le hC0 hD
  have hmeas : Measurable fun p : E d × E d ↦ ‖u p.2 - u p.1‖ₑ := by fun_prop
  calc ∫⁻ x in A, ‖u x - ⨍ y in C, u y‖ₑ
      ≤ ∫⁻ x in A, (volume C)⁻¹ * ∫⁻ y in C, ‖u x - u y‖ₑ :=
        lintegral_mono fun x ↦
          enorm_sub_setAverage_le_of_integrableOn (integrableOn_of_dist_le hu hD) hC0 hCt x
    _ = (volume C)⁻¹ * ∫⁻ x in A, ∫⁻ y in C, ‖u x - u y‖ₑ :=
        lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hC0)
    _ = (volume C)⁻¹ * ∫⁻ y in C, ∫⁻ x in A, ‖u y - u x‖ₑ := by
        rw [lintegral_lintegral_swap (μ := volume.restrict A) (ν := volume.restrict C)
          (f := fun x y ↦ ‖u x - u y‖ₑ) (by fun_prop)]
        congr 1
        exact lintegral_congr fun y ↦ lintegral_congr fun x ↦ eNorm_sub_rev _ _

/-! ### Poincaré inequalities -/

/-- **`L¹` Poincaré inequality on a convex set** (EG Thm 4.9 with `p = 1`, GT (7.45)). For
`u ∈ C¹(ℝᵈ)` and a convex measurable `C` of positive measure with `dist ≤ D` on `C`:
`∫_C |u - u_C| ≤ 2ᵈ D ∫_C |Du|`. -/
theorem lintegral_enorm_sub_setAverage_le_of_convex {u : E d → ℝ} (hu : ContDiff ℝ 1 u)
    {C : Set (E d)} (hC : Convex ℝ C) (hCm : MeasurableSet C) (hC0 : volume C ≠ 0) {D : ℝ}
    (hD : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ D) :
    ∫⁻ x in C, ‖u x - ⨍ y in C, u y‖ₑ ≤
      2 ^ d * ENNReal.ofReal D * ∫⁻ x in C, ‖fderiv ℝ u x‖ₑ := by
  have hCt := volume_ne_top_of_dist_le hC0 hD
  set G := C.indicator fun w ↦ ‖fderiv ℝ u w‖ₑ with hG_def
  have hG : Measurable G :=
    (hu.continuous_fderiv one_ne_zero).eNorm.measurable.indicator hCm
  calc ∫⁻ x in C, ‖u x - ⨍ y in C, u y‖ₑ
      ≤ (volume C)⁻¹ * ∫⁻ y in C, ∫⁻ x in C, ‖u y - u x‖ₑ :=
        setLIntegral_enorm_sub_setAverage_le_lintegral_lintegral hu.continuous hC0 hD
    _ ≤ (volume C)⁻¹ * (ENNReal.ofReal D *
          ∫⁻ _ in Ioc (0 : ℝ) 1, 2 ^ d * volume C * ∫⁻ w, G w) := by
        gcongr
        refine (lintegral_lintegral_enorm_sub_le_segment hu hC hCm hCm subset_rfl hD).trans ?_
        gcongr ENNReal.ofReal D * ?_
        exact setLIntegral_mono' measurableSet_Ioc fun t _ ↦
          lintegral_lintegral_comp_segment_le hG C t
    _ = ((volume C)⁻¹ * volume C) * (2 ^ d * ENNReal.ofReal D * ∫⁻ x in C, ‖fderiv ℝ u x‖ₑ) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one,
          hG_def, lintegral_indicator hCm]
        ring
    _ = 2 ^ d * ENNReal.ofReal D * ∫⁻ x in C, ‖fderiv ℝ u x‖ₑ := by
        rw [ENNReal.inv_mul_cancel hC0 hCt, one_mul]

/-- The real inequality behind the localized estimate: with `s = τ/2`,
`2ᵈ s + τᵈ s^{1-d}/(d-1) ≤ 2ᵈ τ` for `d = k + 2`. -/
private theorem split_bound (k : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    τ / 2 * 2 ^ (k + 2) + τ ^ (k + 2) * ((τ / 2) ^ (k + 1))⁻¹ / ((k : ℝ) + 1) ≤
      2 ^ (k + 2) * τ := by
  have h1 : τ ^ (k + 2) * ((τ / 2) ^ (k + 1))⁻¹ = 2 ^ (k + 1) * τ := by
    rw [div_pow, inv_div, pow_succ τ (k + 1)]
    field_simp
  rw [h1]
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [k.cast_nonneg (α := ℝ)]
  have h2 : 2 ^ (k + 1) * τ / ((k : ℝ) + 1) ≤ 2 ^ (k + 1) * τ :=
    div_le_self (by positivity) hk
  have h3 : τ / 2 * 2 ^ (k + 2) = 2 ^ (k + 1) * τ := by ring
  rw [h3]
  calc 2 ^ (k + 1) * τ + 2 ^ (k + 1) * τ / ((k : ℝ) + 1)
      ≤ 2 ^ (k + 1) * τ + 2 ^ (k + 1) * τ := by linarith
    _ = 2 ^ (k + 2) * τ := by ring

/-- **Localized Poincaré inequality on a convex set** (weak-type Sobolev–Poincaré; GT Lemma
7.16 integrated over `A`). For `d ≥ 2`, `u ∈ C¹(ℝᵈ)`, a convex measurable `C` of positive
measure with `dist ≤ D` on `C`, a measurable `A ⊆ C` and `0 < τ ≤ 1` with `|A| ≤ τᵈ |C|`:
`∫_A |u - u_C| ≤ 2ᵈ D τ ∫_C |Du|`. -/
theorem setLIntegral_enorm_sub_setAverage_le_of_convex (hd : 2 ≤ d) {u : E d → ℝ}
    (hu : ContDiff ℝ 1 u) {A C : Set (E d)} (hC : Convex ℝ C) (hCm : MeasurableSet C)
    (hC0 : volume C ≠ 0) {D : ℝ} (hD : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ D) (hAm : MeasurableSet A)
    (hAC : A ⊆ C) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hAτ : volume A ≤ ENNReal.ofReal (τ ^ d) * volume C) :
    ∫⁻ x in A, ‖u x - ⨍ y in C, u y‖ₑ ≤
      2 ^ d * ENNReal.ofReal (D * τ) * ∫⁻ x in C, ‖fderiv ℝ u x‖ₑ := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have hCt := volume_ne_top_of_dist_le hC0 hD
  set G := C.indicator fun w ↦ ‖fderiv ℝ u w‖ₑ with hG_def
  have hG : Measurable G :=
    (hu.continuous_fderiv one_ne_zero).eNorm.measurable.indicator hCm
  set I := ∫⁻ w, G w with hI_def
  have hI : I = ∫⁻ x in C, ‖fderiv ℝ u x‖ₑ := by rw [hI_def, hG_def, lintegral_indicator hCm]
  set s := τ / 2 with hs_def
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by linarith
  have hsplit : Ioc (0 : ℝ) 1 = Ioc 0 s ∪ Ioc s 1 := (Ioc_union_Ioc_eq_Ioc hs0.le hs1).symm
  set Φ : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ y in C, ∫⁻ x in A, G (x + t • (y - x)) with hΦ_def
  -- the bound on `(0, s]`
  have hΦ1 : ∀ t, Φ t ≤ 2 ^ (k + 2) * volume C * I := fun t ↦
    (lintegral_mono fun y ↦ lintegral_mono_set hAC).trans
      (lintegral_lintegral_comp_segment_le hG C t)
  -- the bound on `(s, 1]`
  have hΦ2 : ∀ t ∈ Ioc s 1,
      Φ t ≤ volume C * I * (ENNReal.ofReal (τ ^ (k + 2)) * ENNReal.ofReal ((t ^ (k + 2))⁻¹)) :=
    fun t ht ↦ by
      refine (lintegral_lintegral_comp_segment_le_inv_pow hG A C (hs0.trans ht.1)).trans ?_
      calc volume A * ENNReal.ofReal ((t ^ (k + 2))⁻¹) * I
          ≤ ENNReal.ofReal (τ ^ (k + 2)) * volume C * ENNReal.ofReal ((t ^ (k + 2))⁻¹) * I := by
            gcongr
        _ = _ := by ring
  have hint : ∫⁻ t in Ioc (0 : ℝ) 1, Φ t ≤
      volume C * I * ENNReal.ofReal (2 ^ (k + 2) * τ) := by
    rw [hsplit, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
    calc (∫⁻ t in Ioc 0 s, Φ t) + ∫⁻ t in Ioc s 1, Φ t
        ≤ (∫⁻ _ in Ioc 0 s, 2 ^ (k + 2) * volume C * I) +
            ∫⁻ t in Ioc s 1, volume C * I *
              (ENNReal.ofReal (τ ^ (k + 2)) * ENNReal.ofReal ((t ^ (k + 2))⁻¹)) :=
          add_le_add (lintegral_mono fun t ↦ hΦ1 t) (setLIntegral_mono' measurableSet_Ioc hΦ2)
      _ = volume C * I * (ENNReal.ofReal s * 2 ^ (k + 2) + ENNReal.ofReal (τ ^ (k + 2)) *
            ∫⁻ t in Ioc s 1, ENNReal.ofReal ((t ^ (k + 2))⁻¹)) := by
          have hm : Measurable fun t : ℝ ↦ ENNReal.ofReal ((t ^ (k + 2))⁻¹) := by fun_prop
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
            lintegral_const_mul (f := fun t : ℝ ↦ ENNReal.ofReal (τ ^ (k + 2)) *
              ENNReal.ofReal ((t ^ (k + 2))⁻¹)) _ (by fun_prop), lintegral_const_mul _ hm]
          ring
      _ ≤ volume C * I * ENNReal.ofReal (2 ^ (k + 2) * τ) := by
          gcongr
          calc ENNReal.ofReal s * 2 ^ (k + 2) + ENNReal.ofReal (τ ^ (k + 2)) *
                ∫⁻ t in Ioc s 1, ENNReal.ofReal ((t ^ (k + 2))⁻¹)
              ≤ ENNReal.ofReal s * 2 ^ (k + 2) + ENNReal.ofReal (τ ^ (k + 2)) *
                  ENNReal.ofReal ((s ^ (k + 1))⁻¹ / ((k : ℝ) + 1)) := by
                gcongr
                exact setLIntegral_inv_pow_le k hs0 hs1
            _ = ENNReal.ofReal (s * 2 ^ (k + 2) +
                  τ ^ (k + 2) * ((s ^ (k + 1))⁻¹ / ((k : ℝ) + 1))) := by
                rw [ENNReal.ofReal_add (by positivity) (by positivity),
                  ENNReal.ofReal_mul hs0.le, ENNReal.ofReal_mul (by positivity)]
                norm_num
            _ ≤ ENNReal.ofReal (2 ^ (k + 2) * τ) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have := split_bound k hτ0
                rw [mul_div_assoc] at this
                exact this
  have hD0 : 0 ≤ D := by
    obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero hC0
    simpa using hD x₀ hx₀ x₀ hx₀
  calc ∫⁻ x in A, ‖u x - ⨍ y in C, u y‖ₑ
      ≤ (volume C)⁻¹ * ∫⁻ y in C, ∫⁻ x in A, ‖u y - u x‖ₑ :=
        setLIntegral_enorm_sub_setAverage_le_lintegral_lintegral hu.continuous hC0 hD
    _ ≤ (volume C)⁻¹ * (ENNReal.ofReal D * ∫⁻ t in Ioc (0 : ℝ) 1, Φ t) := by
        gcongr
        exact lintegral_lintegral_enorm_sub_le_segment hu hC hCm hAm hAC hD
    _ ≤ (volume C)⁻¹ * (ENNReal.ofReal D * (volume C * I * ENNReal.ofReal (2 ^ (k + 2) * τ))) := by
        gcongr
    _ = ((volume C)⁻¹ * volume C) * (2 ^ (k + 2) * ENNReal.ofReal (D * τ) * I) := by
        rw [ENNReal.ofReal_mul hD0, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow
          zero_le_two, ENNReal.ofReal_ofNat]
        ring
    _ = 2 ^ (k + 2) * ENNReal.ofReal (D * τ) * ∫⁻ x in C, ‖fderiv ℝ u x‖ₑ := by
        rw [ENNReal.inv_mul_cancel hC0 hCt, one_mul, hI]

end GMTFoundations
