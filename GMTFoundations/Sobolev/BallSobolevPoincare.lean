/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Sobolev.BallSobolevPoincare.Potential

/-!
# Sobolev–Poincaré on a ball

The Sobolev–Poincaré inequality on a ball `B = B_R(x₀) ⊆ ℝᴺ`, `N ≥ 2`, from `L²` to
`L^{2N/(N-1)}`, with the scaling `R^{1/2} = R^{1 - N/2 + N/q}` for `q = 2N/(N-1)`
(D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order* (GT),
Lemmas 7.12 and 7.16).

## Main results

* `eLpNorm_sub_setAverage_ball_le`: for `u ∈ C¹(B_R(x₀))` integrable on the ball,
  `‖u - (u)_{B_R}‖_{L^{2N/(N-1)}(B_R)} ≤ C(N) R^{1/2} ‖Du‖_{L²(B_R)}`, with
  `C(N) = ballPoincareConst N`.

## Proof

GT Lemma 7.16 (`setLIntegral_enorm_sub_le_potential` with
`enorm_sub_setAverage_le_of_integrableOn`) bounds `|u(x) - u_B|` by `C ∫_B |x - z|^{1-N}|Du|`;
GT Lemma 7.12 (`lintegral_riesz_rpow_le` with the kernel `|x - z|^{-a}`,
`a = (N-1)/(p + 1/2) < N`, `p = (N-1)/(2N)`) bounds its `L^{1/p}` norm. The exponents are
`sobolevP`, `kernelExp`.
-/

open Set Metric Filter Topology MeasureTheory Function
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace GMTFoundations

variable {N : ℕ}

/-- The exponent `p = 1/q = (N-1)/(2N)` of the Sobolev–Poincaré inequality on a ball. -/
def sobolevP (N : ℕ) : ℝ := ((N : ℝ) - 1) / (2 * N)

/-- The kernel exponent `a = (N-1)/(p + 1/2) = 2N(N-1)/(2N-1)` of GT Lemma 7.12 (`a < N`). -/
def kernelExp (N : ℕ) : ℝ := ((N : ℝ) - 1) / (sobolevP N + 1 / 2)

theorem sobolevP_pos (hN : 2 ≤ N) : 0 < sobolevP N := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  unfold sobolevP
  apply div_pos <;> linarith

theorem sobolevP_le (hN : 2 ≤ N) : sobolevP N ≤ 1 / 2 := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  unfold sobolevP
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem sobolevP_add_half (hN : 2 ≤ N) : sobolevP N + 1 / 2 = (2 * N - 1) / (2 * N) := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  unfold sobolevP
  field_simp
  ring

theorem kernelExp_lt (hN : 2 ≤ N) : kernelExp N < N := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  unfold kernelExp
  rw [sobolevP_add_half hN, div_div_eq_mul_div, div_lt_iff₀ (by linarith)]
  nlinarith

theorem kernelExp_mul (hN : 2 ≤ N) : -kernelExp N * (sobolevP N + 1 / 2) = 1 - N := by
  have : sobolevP N + 1 / 2 ≠ 0 := by linarith [sobolevP_pos hN]
  unfold kernelExp
  rw [neg_mul, div_mul_cancel₀ _ this]
  ring

/-- `(N - a)(p + 1/2) = 1/2`. -/
theorem sub_kernelExp_mul (hN : 2 ≤ N) :
    ((N : ℝ) - kernelExp N) * (sobolevP N + 1 / 2) = 1 / 2 := by
  have h := kernelExp_mul hN
  have h2 := sobolevP_add_half hN
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h3 : (N : ℝ) * (sobolevP N + 1 / 2) = N - 1 / 2 := by
    rw [h2]; field_simp
  linarith [show ((N : ℝ) - kernelExp N) * (sobolevP N + 1 / 2) =
    N * (sobolevP N + 1 / 2) + -kernelExp N * (sobolevP N + 1 / 2) by ring]

theorem toReal_ofReal_sobolevExp (hN : 2 ≤ N) :
    (ENNReal.ofReal (2 * N / (N - 1))).toReal = (sobolevP N)⁻¹ := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [ENNReal.toReal_ofReal (by apply div_nonneg <;> linarith), sobolevP, inv_div]

/-- The constant `C(N)` of the Sobolev–Poincaré inequality on balls:
`2ᴺ/(N ω_N) · I^{p+1/2} · √2` with `I = ∫_{B_1} |z|^{-a}`. -/
def ballPoincareConst (N : ℕ) : ℝ :=
  2 ^ N / (N * (volume (ball (0 : Rn N) 1)).toReal) *
    (kernelMass N (kernelExp N)).toReal ^ (sobolevP N + 1 / 2) * 2 ^ (1 / 2 : ℝ)

theorem ballPoincareConst_nonneg (N : ℕ) : 0 ≤ ballPoincareConst N := by
  unfold ballPoincareConst
  have : (0 : ℝ) ≤ N := N.cast_nonneg
  positivity

/-- The bookkeeping of constants: `|B_R|⁻¹ ((2R)ᴺ/N) · ((2R)ᴺ (2R)^{-a} I)^{p+1/2} = C R^{1/2}`. -/
theorem ballPoincareConst_eq (hN : 2 ≤ N) (x₀ : Rn N) {R : ℝ} (hR : 0 < R) :
    (volume (ball x₀ R))⁻¹ * ENNReal.ofReal ((2 * R) ^ N / N) *
        (ENNReal.ofReal ((2 * R) ^ N) * ENNReal.ofReal (2 * R) ^ (-kernelExp N) *
          kernelMass N (kernelExp N)) ^ (sobolevP N + 1 / 2) =
      ENNReal.ofReal (ballPoincareConst N * R ^ (1 / 2 : ℝ)) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp := sobolevP_pos hN
  set ω := volume (ball (0 : Rn N) 1) with hω
  have hω0 : ω ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
  have hωt : ω ≠ ⊤ := measure_ball_lt_top.ne
  have hωr : 0 < ω.toReal := ENNReal.toReal_pos hω0 hωt
  set I := kernelMass N (kernelExp N) with hI
  have hIt : I ≠ ⊤ := kernelMass_ne_top (by omega) (kernelExp_lt hN)
  have hvol : volume (ball x₀ R) = ENNReal.ofReal (R ^ N * ω.toReal) := by
    rw [Measure.addHaar_ball_of_pos volume x₀ hR, finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hωt]
  have h2R : 0 < 2 * R := by positivity
  rw [hvol, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_toReal hIt,
    ENNReal.ofReal_rpow_of_pos h2R, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hsplit : (2 * R) ^ N * (2 * R) ^ (-kernelExp N) = (2 * R) ^ ((N : ℝ) - kernelExp N) := by
    rw [sub_eq_add_neg, Real.rpow_add h2R, Real.rpow_natCast]
  rw [hsplit, Real.mul_rpow (by positivity) ENNReal.toReal_nonneg, ← Real.rpow_mul h2R.le,
    sub_kernelExp_mul hN, Real.mul_rpow (by norm_num) hR.le, ballPoincareConst, ← hω, ← hI]
  have hN0 : (0 : ℝ) < N := by linarith
  field_simp
  ring

/-- **Sobolev–Poincaré inequality on a ball** (GT Lemmas 7.12 and 7.16 with `p = 2`,
`q = 2N/(N-1)`; used in the proof of Lemma 8, tex:449–451). For `u ∈ C¹(B_R(x₀))` integrable on
the ball, `‖u - (u)_{B_R}‖_{L^q(B_R)} ≤ C(N) R^{1/2} ‖Du‖_{L²(B_R)}`. -/
theorem eLpNorm_sub_setAverage_ball_le (hN : 2 ≤ N) {x₀ : Rn N} {R : ℝ} (hR : 0 < R)
    {u : Rn N → ℝ} (hu : ContDiffOn ℝ 1 u (ball x₀ R)) (hui : IntegrableOn u (ball x₀ R)) :
    eLpNorm (fun x ↦ u x - ⨍ y in ball x₀ R, u y) (ENNReal.ofReal (2 * N / (N - 1)))
        (volume.restrict (ball x₀ R)) ≤
      ENNReal.ofReal (ballPoincareConst N * R ^ (1 / 2 : ℝ)) *
        (∫⁻ x in ball x₀ R, ‖fderiv ℝ u x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  have hp := sobolevP_pos hN
  have hp2 := sobolevP_le hN
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set B := ball x₀ R with hB
  set g : Rn N → ℝ≥0∞ := fun z ↦ ‖fderiv ℝ u z‖ₑ with hg
  have hgm : Measurable g := (measurable_fderiv ℝ u).eNorm
  set K : Rn N → Rn N → ℝ≥0∞ := fun x z ↦ ‖z - x‖ₑ ^ (-kernelExp N) with hK
  have hKm : Measurable (uncurry K) :=
    ((measurable_snd.sub measurable_fst).eNorm).pow_const _
  set M := ENNReal.ofReal ((2 * R) ^ N) * ENNReal.ofReal (2 * R) ^ (-kernelExp N) *
    kernelMass N (kernelExp N) with hM
  have hball : ∀ x ∈ B, B ⊆ ball x (2 * R) := fun x hx y hy ↦ by
    rw [mem_ball, dist_comm] at hx
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle y x₀ x]
  have hM1 : ∀ᵐ x ∂(volume.restrict B), ∫⁻ z in B, K x z ≤ M := by
    refine ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ ?_
    calc ∫⁻ z in B, K x z ≤ ∫⁻ z in ball x (2 * R), ‖z - x‖ₑ ^ (-kernelExp N) :=
          lintegral_mono_set (hball x hx)
      _ = M := setLIntegral_ball_enorm_sub_rpow_neg _ x (by positivity)
  have hM2 : ∀ᵐ z ∂(volume.restrict B), ∫⁻ x in B, K x z ≤ M := by
    refine ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_
    calc ∫⁻ x in B, K x z ≤ ∫⁻ x in ball z (2 * R), ‖x - z‖ₑ ^ (-kernelExp N) := by
          refine (lintegral_mono_set (hball z hz)).trans (le_of_eq ?_)
          simp only [hK, eNorm_sub_rev]
      _ = M := setLIntegral_ball_enorm_sub_rpow_neg _ z (by positivity)
  have hRz := lintegral_riesz_rpow_le hKm hgm hM1 hM2 hp hp2
  set c₀ := (volume B)⁻¹ * ENNReal.ofReal ((2 * R) ^ N / N) with hc₀
  have hB0 : volume B ≠ 0 := (measure_ball_pos volume x₀ hR).ne'
  have hc₀t : c₀ ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hB0) ENNReal.ofReal_ne_top
  set V : Rn N → ℝ≥0∞ := fun x ↦ ∫⁻ z in B, K x z ^ (sobolevP N + 1 / 2) * g z with hV
  have hpt : ∀ x ∈ B, ‖u x - ⨍ y in B, u y‖ₑ ≤ c₀ * V x := by
    intro x hx
    refine (GMTFoundations.enorm_sub_setAverage_le_of_integrableOn hui hB0
      measure_ball_lt_top.ne x).trans ?_
    rw [hc₀, mul_assoc]
    gcongr
    refine (setLIntegral_enorm_sub_le_potential hN hR hu hx).trans (le_of_eq ?_)
    congr 1
    refine lintegral_congr fun z ↦ ?_
    simp only [hK]
    rw [← ENNReal.rpow_mul, kernelExp_mul hN]
  have hq0 : ENNReal.ofReal (2 * N / (N - 1)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    apply div_pos <;> linarith
  have hmeas : AEStronglyMeasurable (fun x ↦ u x - ⨍ y in B, u y) (volume.restrict B) :=
    (hu.continuousOn.sub continuousOn_const).aestronglyMeasurable measurableSet_ball
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hmeas,
    toReal_ofReal_sobolevExp hN,
    one_div, inv_inv]
  calc (∫⁻ x in B, ‖u x - ⨍ y in B, u y‖ₑ ^ (sobolevP N)⁻¹) ^ sobolevP N
      ≤ (∫⁻ x in B, (c₀ * V x) ^ (sobolevP N)⁻¹) ^ sobolevP N := by
        gcongr ?_ ^ _
        exact setLIntegral_mono' measurableSet_ball fun x hx ↦
          ENNReal.rpow_le_rpow (hpt x hx) (inv_nonneg.2 hp.le)
    _ = c₀ * (∫⁻ x in B, V x ^ (sobolevP N)⁻¹) ^ sobolevP N := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp.le)]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hp.le) hc₀t),
          ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.rpow_inv_rpow hp.ne']
    _ ≤ c₀ * (M ^ (sobolevP N + 1 / 2) * (∫⁻ z in B, g z ^ 2) ^ (1 / 2 : ℝ)) := by
        gcongr
    _ = _ := by
        rw [← mul_assoc, hc₀, hM, ballPoincareConst_eq hN x₀ hR]

end GMTFoundations
