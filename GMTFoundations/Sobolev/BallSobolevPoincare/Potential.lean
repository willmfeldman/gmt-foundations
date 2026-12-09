/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Sobolev.BallSobolevPoincare.Riesz
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The potential estimate on a ball (GT Lemma 7.16)

The pointwise half of the Sobolev–Poincaré inequality on a ball
(`Sobolev/BallSobolevPoincare.lean`): D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential
Equations of Second Order* (GT), Lemma 7.16, in integrated form.

## Main results

* `enorm_sub_le_lintegral_segment_of_contDiffOn`: the segment formula for `u ∈ C¹(U)`, `U` open
  convex (`enorm_sub_le_lintegral_segment` in `Perimeter/Poincare.lean` assumes `u ∈ C¹(ℝᴺ)`).
* `lintegral_Ioc_inv_pow_indicator_le`: `∫_{(0,1]} t^{-N-1} 1[ρ < 2Rt] dt ≤ (2R/ρ)ᴺ/N`.
* `setLIntegral_enorm_sub_le_potential`: for `x ∈ B = B_R(x₀)`,
  `∫_B |u(x) - u(y)| dy ≤ ((2R)ᴺ/N) ∫_B |z - x|^{1-N} |Du(z)| dz`.

## Proof

GT integrates the segment formula in polar coordinates about `x`. Here the change of variables
`z = x + t(y - x)` (`lintegral_comp_smul_add_eq`, as in `Perimeter/PoincareConvex.lean`) and
Tonelli turn `∫_B |y - x| ∫₀¹ |Du(x + t(y-x))| dt dy` into
`∫ |Du(z)| |z - x| ∫_{|z-x|/2R}^1 t^{-N-1} dt dz`.
-/

open Set Metric Filter Topology MeasureTheory Function
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace GMTFoundations

variable {N : ℕ}

/-- **Segment formula on a convex open set.** If `u` is `C¹` on an open convex `U ∋ x, y`, then
`|u(y) - u(x)| ≤ |y - x| ∫_{(0,1]} |Du(x + t(y - x))| dt`. (gmt-foundations'
`enorm_sub_le_lintegral_segment` for `u ∈ C¹(ℝᴺ)`, localized.) -/
theorem enorm_sub_le_lintegral_segment_of_contDiffOn {u : Rn N → ℝ} {U : Set (Rn N)}
    (hU : IsOpen U) (hUc : Convex ℝ U) (hu : ContDiffOn ℝ 1 u U) {x y : Rn N} (hx : x ∈ U)
    (hy : y ∈ U) :
    ‖u y - u x‖ₑ ≤ ‖y - x‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ u (x + t • (y - x))‖ₑ := by
  set γ : ℝ → Rn N := fun t ↦ x + t • (y - x) with hγ
  have hγc : Continuous γ := by fun_prop
  have hγU : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦ hUc.add_smul_sub_mem hx hy ht
  set f' : ℝ → ℝ := fun t ↦ fderiv ℝ u (γ t) (y - x) with hf'
  have hf'c : ContinuousOn f' (Icc 0 1) :=
    (((hu.continuousOn_fderiv_of_isOpen hU le_rfl).comp hγc.continuousOn
      (fun t ht ↦ hγU t ht)).clm_apply continuousOn_const)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t ↦ u (γ t)) (f' t) t := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one] at ht
    have h1 : HasDerivAt γ (y - x) t := by
      convert ((hasDerivAt_id t).smul_const (y - x)).const_add x using 1
      all_goals simp [hγ]
    have hd : DifferentiableAt ℝ u (γ t) :=
      (hu.differentiableOn one_ne_zero (γ t) (hγU t ht)).differentiableAt
        (hU.mem_nhds (hγU t ht))
    exact hd.hasFDerivAt.comp_hasDerivAt t h1
  have hFTC : ∫ t in (0 : ℝ)..1, f' t = u y - u x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hf'c.intervalIntegrable_of_Icc zero_le_one)]
    simp [hγ]
  have hint : IntegrableOn (fun t ↦ ‖f' t‖) (Ioc (0 : ℝ) 1) :=
    (hf'c.norm.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  calc ‖u y - u x‖ₑ = ENNReal.ofReal ‖∫ t in (0 : ℝ)..1, f' t‖ := by rw [hFTC, ofReal_norm]
    _ ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..1, ‖f' t‖) :=
        ENNReal.ofReal_le_ofReal (intervalIntegral.norm_integral_le_integral_norm zero_le_one)
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ‖f' t‖ₑ := by
        rw [intervalIntegral.integral_of_le zero_le_one,
          ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ norm_nonneg _)]
        simp_rw [ofReal_norm]
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ u (γ t)‖ₑ * ‖y - x‖ₑ := by
        refine lintegral_mono fun t ↦ ?_
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal ((fderiv ℝ u (γ t)).le_opNorm (y - x))
    _ = ‖y - x‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ u (γ t)‖ₑ := by
        rw [lintegral_mul_const' _ _ eNorm_ne_top, mul_comm]

/-- `∫_{(0,1]} t^{-N-1} 1[ρ < 2Rt] dt ≤ (2R)ᴺ ρ^{-N} / N` for `ρ > 0`. -/
theorem lintegral_Ioc_inv_pow_indicator_le (hN : 1 ≤ N) {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) :
    ∫⁻ t in Ioc (0 : ℝ) 1, (if ρ < 2 * R * t then ENNReal.ofReal ((t ^ (N + 1))⁻¹) else 0) ≤
      ENNReal.ofReal ((2 * R) ^ N / ρ ^ N / N) := by
  set s := ρ / (2 * R) with hs
  have hs0 : 0 < s := by positivity
  calc ∫⁻ t in Ioc (0 : ℝ) 1, (if ρ < 2 * R * t then ENNReal.ofReal ((t ^ (N + 1))⁻¹) else 0)
      ≤ ∫⁻ t in Ioc (0 : ℝ) 1, (Ioc s 1).indicator (fun t ↦ ENNReal.ofReal ((t ^ (N + 1))⁻¹))
          t := by
        refine setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_
        split_ifs with h
        · rw [indicator_of_mem]
          refine ⟨?_, ht.2⟩
          rw [hs, div_lt_iff₀ (by positivity)]
          linarith
        · exact bot_le
    _ ≤ ∫⁻ t, (Ioc s 1).indicator (fun t ↦ ENNReal.ofReal ((t ^ (N + 1))⁻¹)) t :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ t in Ioc s 1, ENNReal.ofReal ((t ^ (N + 1))⁻¹) :=
        lintegral_indicator measurableSet_Ioc _
    _ ≤ _ := by
        rcases le_or_gt 1 s with hs1 | hs1
        · rw [Ioc_eq_empty (not_lt.2 hs1), Measure.restrict_empty, lintegral_zero_measure]
          exact bot_le
        obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
        refine (GMTFoundations.setLIntegral_inv_pow_le k hs0 hs1.le).trans
          (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
        rw [hs, div_pow]
        push_cast
        field_simp

/-- **GT Lemma 7.16, integrated form.** For `u ∈ C¹(B)`, `B = B_R(x₀)` and `x ∈ B`:
`∫_B |u(x) - u(y)| dy ≤ ((2R)ᴺ/N) ∫_B |z - x|^{1-N} |Du(z)| dz`. The proof is the segment formula
followed by the change of variables `z = x + t(y - x)` and `∫_{ρ/2R}^1 t^{-N-1} dt ≤ (2R/ρ)ᴺ/N`
(in place of GT's polar coordinates). -/
theorem setLIntegral_enorm_sub_le_potential (hN : 2 ≤ N) {x₀ : Rn N} {R : ℝ} (hR : 0 < R)
    {u : Rn N → ℝ} (hu : ContDiffOn ℝ 1 u (ball x₀ R)) {x : Rn N} (hx : x ∈ ball x₀ R) :
    ∫⁻ y in ball x₀ R, ‖u x - u y‖ₑ ≤
      ENNReal.ofReal ((2 * R) ^ N / N) *
        ∫⁻ z in ball x₀ R, ‖z - x‖ₑ ^ (1 - (N : ℝ)) * ‖fderiv ℝ u z‖ₑ := by
  set B := ball x₀ R with hB
  set g : Rn N → ℝ≥0∞ := fun z ↦ ‖fderiv ℝ u z‖ₑ with hg
  have hgm : Measurable g := (measurable_fderiv ℝ u).eNorm
  set G := B.indicator g with hG
  have hGm : Measurable G := hgm.indicator measurableSet_ball
  -- the integrand after the change of variables
  set H : ℝ → Rn N → ℝ≥0∞ := fun t z ↦
    if ‖z - x‖ < 2 * R * t then ENNReal.ofReal t⁻¹ * ‖z - x‖ₑ * G z else 0 with hH
  have hHm : Measurable (uncurry H) := by
    refine Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop)) ?_ measurable_const
    exact ((ENNReal.measurable_ofReal.comp (measurable_fst.inv)).mul
      (by fun_prop)).mul (hGm.comp measurable_snd)
  have hdist : ∀ y ∈ B, ‖y - x‖ < 2 * R := fun y hy ↦ by
    have h1 := mem_ball_iff_norm.1 hy
    have h2 := mem_ball_iff_norm.1 hx
    calc ‖y - x‖ = ‖(y - x₀) - (x - x₀)‖ := by congr 1; abel
      _ ≤ ‖y - x₀‖ + ‖x - x₀‖ := norm_sub_le _ _
      _ < 2 * R := by linarith
  -- Step 1: the segment formula
  have h1 : ∫⁻ y in B, ‖u x - u y‖ₑ ≤
      ∫⁻ y in B, ∫⁻ t in Ioc (0 : ℝ) 1, ‖y - x‖ₑ * G (x + t • (y - x)) := by
    refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_
    rw [eNorm_sub_rev, lintegral_const_mul' _ _ eNorm_ne_top]
    refine (enorm_sub_le_lintegral_segment_of_contDiffOn isOpen_ball (convex_ball x₀ R) hu hx
      hy).trans ?_
    gcongr ‖y - x‖ₑ * ?_
    refine (setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_).le
    rw [hG, indicator_of_mem ((convex_ball x₀ R).add_smul_sub_mem hx hy
      (Ioc_subset_Icc_self ht))]
  -- Step 2: change of variables for fixed `t`
  have h2 : ∀ t ∈ Ioc (0 : ℝ) 1, ∫⁻ y in B, ‖y - x‖ₑ * G (x + t • (y - x)) ≤
      ENNReal.ofReal ((t ^ N)⁻¹) * ∫⁻ z, H t z := fun t ht ↦ by
    have ht0 : 0 < t := ht.1
    calc ∫⁻ y in B, ‖y - x‖ₑ * G (x + t • (y - x))
        = ∫⁻ y in B, H t (t • y + (x - t • x)) := by
          refine setLIntegral_congr_fun measurableSet_ball fun y hy ↦ ?_
          have he : t • y + (x - t • x) - x = t • (y - x) := by rw [smul_sub]; abel
          have he' : x + t • (y - x) = t • y + (x - t • x) := by rw [smul_sub]; abel
          have hlt : ‖t • y + (x - t • x) - x‖ < 2 * R * t := by
            rw [he, norm_smul, Real.norm_of_nonneg ht0.le, mul_comm]
            exact mul_lt_mul_of_pos_right (hdist y hy) ht0
          simp only [hH, hlt, ↓reduceIte]
          rw [he, eNorm_smul, Real.eNorm_of_nonneg ht0.le, he', ← mul_assoc,
            ← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le), inv_mul_cancel₀ ht0.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ ∫⁻ y, H t (t • y + (x - t • x)) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal ((t ^ N)⁻¹) * ∫⁻ z, H t z :=
          GMTFoundations.lintegral_comp_smul_add_eq (hHm.comp measurable_prodMk_left) ht0 _
  -- Step 3: the `t`-integral for fixed `z`
  have h3 : ∀ z, ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal ((t ^ N)⁻¹) * H t z ≤
      ENNReal.ofReal ((2 * R) ^ N / N) * (‖z - x‖ₑ ^ (1 - (N : ℝ)) * G z) := fun z ↦ by
    rcases eq_or_ne z x with rfl | hzx
    · have : ∀ t, H t z = 0 := fun t ↦ by simp [hH]
      simp [this]
    have hρ : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hzx)
    calc ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal ((t ^ N)⁻¹) * H t z
        = ∫⁻ t in Ioc (0 : ℝ) 1, (if ‖z - x‖ < 2 * R * t then
            ENNReal.ofReal ((t ^ (N + 1))⁻¹) else 0) * (‖z - x‖ₑ * G z) := by
          refine setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
          have ht0 : 0 < t := ht.1
          simp only [hH]
          split_ifs
          · rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), pow_succ,
              mul_inv, mul_assoc]
          · simp
      _ = (∫⁻ t in Ioc (0 : ℝ) 1, (if ‖z - x‖ < 2 * R * t then
            ENNReal.ofReal ((t ^ (N + 1))⁻¹) else 0)) * (‖z - x‖ₑ * G z) :=
          lintegral_mul_const _ (Measurable.ite (measurableSet_lt measurable_const
            (by fun_prop)) (by fun_prop) measurable_const)
      _ ≤ ENNReal.ofReal ((2 * R) ^ N / ‖z - x‖ ^ N / N) * (‖z - x‖ₑ * G z) := by
          gcongr
          exact lintegral_Ioc_inv_pow_indicator_le (by omega) hR hρ
      _ = ENNReal.ofReal ((2 * R) ^ N / N) * (‖z - x‖ₑ ^ (1 - (N : ℝ)) * G z) := by
          rw [← mul_assoc, ← mul_assoc, ← ofReal_norm,
            ENNReal.ofReal_rpow_of_pos hρ, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), Real.rpow_sub hρ, Real.rpow_one,
            Real.rpow_natCast]
          congr 2
          field_simp
  -- Assemble
  have hmeas2 : Measurable fun p : Rn N × ℝ ↦ ‖p.1 - x‖ₑ * G (x + p.2 • (p.1 - x)) :=
    (by fun_prop : Measurable fun p : Rn N × ℝ ↦ ‖p.1 - x‖ₑ).mul (hGm.comp (by fun_prop))
  calc ∫⁻ y in B, ‖u x - u y‖ₑ
      ≤ ∫⁻ y in B, ∫⁻ t in Ioc (0 : ℝ) 1, ‖y - x‖ₑ * G (x + t • (y - x)) := h1
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in B, ‖y - x‖ₑ * G (x + t • (y - x)) :=
        lintegral_lintegral_swap hmeas2.aemeasurable
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal ((t ^ N)⁻¹) * ∫⁻ z, H t z :=
        setLIntegral_mono' measurableSet_Ioc h2
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ z, ENNReal.ofReal ((t ^ N)⁻¹) * H t z := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
        exact (lintegral_const_mul _ (hHm.comp measurable_prodMk_left)).symm
    _ = ∫⁻ z, ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal ((t ^ N)⁻¹) * H t z :=
        lintegral_lintegral_swap ((by fun_prop : Measurable fun p : ℝ × Rn N ↦
          ENNReal.ofReal ((p.1 ^ N)⁻¹)).mul hHm).aemeasurable
    _ ≤ ∫⁻ z, ENNReal.ofReal ((2 * R) ^ N / N) * (‖z - x‖ₑ ^ (1 - (N : ℝ)) * G z) :=
        lintegral_mono h3
    _ = ENNReal.ofReal ((2 * R) ^ N / N) *
          ∫⁻ z in B, ‖z - x‖ₑ ^ (1 - (N : ℝ)) * ‖fderiv ℝ u z‖ₑ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator
          measurableSet_ball]
        congr 2
        funext z
        by_cases hz : z ∈ B
        · rw [hG, indicator_of_mem hz, indicator_of_mem hz]
        · rw [hG, indicator_of_notMem hz, indicator_of_notMem hz, mul_zero]

end GMTFoundations
