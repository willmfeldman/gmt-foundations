/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Sobolev.John.Local

/-!
# The base-cube term of the Hurri-Syrjänen inequality

The estimate of the base-cube term in the proof of the Hurri-Syrjänen inequality
(R. Hurri-Syrjänen, *An improved Poincaré inequality*, Proc. AMS 120 (1994) 213–222). Let `Ω` be
an open `L₀`-John domain with base point `x₀`, `d = infDist · Ωᶜ`, `d₀ = d(x₀)`,
`Q₀ = closedCube x₀ s` with `s √N ≤ d(Q₀, ∂Ω) ≤ 4 s √N`, and `W(x₀)` the Whitney cube of `x₀`.
Then `|u_{W(x₀)} - u_{Q₀}| |Ω|^{1/q} ≤ C(N, L₀) (∫_Ω |∇u|² d)^{1/2}`, `q = 2N/(N-1)`.

Both cubes lie in the ball `B' = B(x₀, 3 d₀/4) ⊂ Ω`, on which `d ≥ d₀/4`; Hölder
(`enorm_setAverage_mul_le`) compares the averages with `u_{B'}`, the ball Sobolev–Poincaré
inequality bounds `‖u - u_{B'}‖_{L^q(B')}`, and the John condition at the base point gives
`|Ω| ≤ |B̄(x₀, L₀ d₀)|`, comparable to `|Q₀|` (since `d₀ ≤ 9 s √N / 2`) and to `|W(x₀)|` (since
`d₀ < 18 D_{W(x₀)}`).

## Main results

* `enorm_setAvg_sub_mul_le_of_subset`: `|u_Q - u_B| V^{1/q} ≤ K^{1/q} ‖u - u_B‖_{L^q(B)}` for
  `Q ⊆ B` and `V ≤ K |Q|`.
* `enorm_setAvg_whitney_sub_mul_le`: the base-cube estimate, with constant `hsBaseConst N L₀`.
-/

open Set Metric MeasureTheory InnerProductSpace
open scoped ENNReal Gradient

@[expose] public noncomputable section

namespace GMTFoundations

variable {N : ℕ}

/-- The constant of the base-cube estimate:
`((9 L₀ √N)^N)^{1/q} + ((18 L₀ √N)^N ω_N)^{1/q}` times `C(N) √3`, `C(N) = ballPoincareConst N`. -/
def hsBaseConst (N : ℕ) (L₀ : ℝ) : ℝ :=
  (((9 * L₀ * √N) ^ N) ^ sobolevP N +
      ((18 * L₀ * √N) ^ N * (volume (ball (0 : Rn N) 1)).toReal) ^ sobolevP N) *
    (ballPoincareConst N * √3)

theorem hsBaseConst_nonneg (N : ℕ) {L₀ : ℝ} (hL₀ : 0 ≤ L₀) : 0 ≤ hsBaseConst N L₀ := by
  have := ballPoincareConst_nonneg N
  unfold hsBaseConst
  positivity

/-- For `Q ⊆ B` with `0 < |Q| < ∞` and `u` integrable on `B`:
`|u_Q - u_B| V^{1/q} ≤ K^{1/q} ‖u - u_B‖_{L^q(B)}` whenever `V ≤ K |Q|`. -/
theorem enorm_setAvg_sub_mul_le_of_subset (hN : 2 ≤ N) {Q B : Set (Rn N)} (hQB : Q ⊆ B)
    (hQ0 : volume Q ≠ 0) (hQt : volume Q ≠ ⊤) {u : Rn N → ℝ} (hu : IntegrableOn u B)
    {V K : ℝ≥0∞} (hVK : V ≤ K * volume Q) :
    ‖(⨍ y in Q, u y) - (⨍ y in B, u y)‖ₑ * V ^ sobolevP N ≤
      K ^ sobolevP N * eLpNorm (fun x ↦ u x - (⨍ y in B, u y)) (ENNReal.ofReal (2 * N / (N - 1)))
        (volume.restrict B) := by
  have hint := hu.mono_set hQB
  have hp : 1 / (ENNReal.ofReal (2 * N / (N - 1))).toReal = sobolevP N := by
    rw [toReal_ofReal_sobolevExp hN, one_div, inv_inv]
  have h := enorm_setAverage_mul_le hQ0 hQt (f := fun x ↦ u x - (⨍ y in B, u y))
    ((hint.sub (integrableOn_const (by simp [hQt]))).aestronglyMeasurable)
    (one_le_sobolevExp hN) ENNReal.ofReal_ne_top hVK
  rw [hp, setAverage_sub_const hQ0 hQt hint] at h
  refine h.trans ?_
  gcongr

/-- **The base-cube term.** For an open `L₀`-John domain with base point `x₀` and the cube
`Q₀ = closedCube x₀ s`: `|u_{W(x₀)} - u_{Q₀}| |Ω|^{1/q} ≤ C(N, L₀) (∫_Ω |∇u|² d)^{1/2}`. -/
theorem enorm_setAvg_whitney_sub_mul_le (hN : 2 ≤ N) {L₀ : ℝ} (hL₀ : 0 < L₀) {Ω : Set (Rn N)}
    {x₀ : Rn N} {s : ℝ} (hΩ : IsOpen Ω) (hJ : IsJohnDomain Ω L₀ x₀) (hs : 0 < s)
    (hQ1 : s * √N ≤ sInf ((fun y ↦ infDist y Ωᶜ) '' closedCube x₀ s))
    (hQ2 : sInf ((fun y ↦ infDist y Ωᶜ) '' closedCube x₀ s) ≤ 4 * (s * √N)) {u : Rn N → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω) :
    ‖(⨍ y in wCube (whitneyIdx Ω x₀), u y) - (⨍ y in closedCube x₀ s, u y)‖ₑ *
        volume Ω ^ sobolevP N ≤
      ENNReal.ofReal (hsBaseConst N L₀) *
        (∫⁻ x in Ω, ‖∇ u x‖ₑ ^ 2 * ENNReal.ofReal (infDist x Ωᶜ)) ^ (2⁻¹ : ℝ) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hsqrt : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hp := sobolevP_pos hN
  have hc : Ωᶜ.Nonempty := hJ.compl_nonempty (by omega) hΩ hL₀
  set d₀ := infDist x₀ Ωᶜ with hd₀
  have hd₀pos : 0 < d₀ := hJ.infDist_pos (by omega) hΩ hL₀
  set Q := closedCube x₀ s with hQ
  have hx₀Q : x₀ ∈ Q := mem_closedCube_self x₀ hs.le
  have hQball : ∀ y ∈ Q, dist y x₀ ≤ s * √N / 2 := fun y hy ↦ by
    simpa [mem_closedBall] using closedCube_subset_closedBall x₀ hs.le hy
  have hsd : s * √N ≤ d₀ := hQ1.trans (csInf_le ⟨0, by rintro _ ⟨y, -, rfl⟩; exact infDist_nonneg⟩
    (mem_image_of_mem _ hx₀Q))
  have hds : d₀ ≤ 9 / 2 * (s * √N) := by
    by_contra! h
    have : 4 * (s * √N) < sInf ((fun y ↦ infDist y Ωᶜ) '' Q) := by
      refine lt_of_lt_of_le (show 4 * (s * √N) < d₀ - s * √N / 2 by linarith)
        (le_csInf ⟨_, mem_image_of_mem _ hx₀Q⟩ ?_)
      rintro _ ⟨y, hy, rfl⟩
      have h1 := infDist_sub_dist_le Ωᶜ x₀ y
      have h2 := hQball y hy
      linarith
    linarith
  -- the ball `B' = B(x₀, 3 d₀ / 4)`
  set R := 3 * d₀ / 4 with hR
  have hRpos : 0 < R := by positivity
  have hBΩ : closedBall x₀ R ⊆ Ω := closedBall_subset_of_lt_infDist_compl (by linarith)
  have hBΩ' : ball x₀ R ⊆ Ω := ball_subset_closedBall.trans hBΩ
  have huB : IntegrableOn u (ball x₀ R) :=
    ((hu.continuousOn.mono hBΩ).integrableOn_compact (isCompact_closedBall x₀ R)).mono_set
      ball_subset_closedBall
  have hQB : Q ⊆ ball x₀ R := fun y hy ↦ by rw [mem_ball]; linarith [hQball y hy]
  set i₀ := whitneyIdx Ω x₀ with hi₀
  have hwb : 8 * wDiam i₀ ≤ d₀ ∧ d₀ < 18 * wDiam i₀ := whitney_bounds hΩ hc hJ.1
  have hWB : wCube i₀ ⊆ ball x₀ R := fun y hy ↦ by
    have := dist_le_wDiam hy (mem_wCube_whitneyIdx Ω x₀)
    rw [mem_ball]; linarith [wDiam_nonneg i₀]
  -- volumes
  set ω := volume (ball (0 : Rn N) 1) with hω
  have hωt : ω ≠ ⊤ := measure_ball_lt_top.ne
  have hΩvol : volume Ω ≤ ENNReal.ofReal ((L₀ * d₀) ^ N) * ω := by
    have h1 : Ω ⊆ closedBall x₀ (L₀ * d₀) := fun x hx ↦ by
      rw [mem_closedBall, dist_eq_norm]; exact hJ.norm_sub_le hL₀ hx
    refine (measure_mono h1).trans (le_of_eq ?_)
    rw [Measure.addHaar_closedBall volume x₀ (by positivity), finrank_euclideanSpace_fin]
  have hVQ : volume Ω ≤ ENNReal.ofReal ((9 * L₀ * √N) ^ N) * volume Q := by
    have hQb : volume (ball x₀ (s / 2)) ≤ volume Q := measure_mono (ball_subset_closedCube x₀ s)
    refine hΩvol.trans (le_trans ?_ (mul_le_mul_right hQb _))
    rw [Measure.addHaar_ball_of_pos volume x₀ (by positivity), finrank_euclideanSpace_fin,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ N)) _
    calc L₀ * d₀ ≤ L₀ * (9 / 2 * (s * √N)) := by gcongr
      _ = 9 * L₀ * √N * (s / 2) := by ring
  have hWpos : 0 < wDiam i₀ := by linarith [hwb.2]
  have hVW : volume Ω ≤ ENNReal.ofReal ((18 * L₀ * √N) ^ N * ω.toReal) * volume (wCube i₀) := by
    refine hΩvol.trans (le_of_le_of_eq (b := ENNReal.ofReal ((18 * L₀ * wDiam i₀) ^ N * ω.toReal))
      ?_ ?_)
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hωt]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (by positivity) ?_ N)) _
      nlinarith [hwb.2]
    · rw [volume_wCube_eq_wDiam, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_right_comm _ ω.toReal, ← mul_pow]
      congr 2
      field_simp
  -- the ball inequality on `B'`
  set H := ∫⁻ x in Ω, ‖∇ u x‖ₑ ^ 2 * ENNReal.ofReal (infDist x Ωᶜ) with hH
  set Y := eLpNorm (fun x ↦ u x - (⨍ y in ball x₀ R, u y)) (ENNReal.ofReal (2 * N / (N - 1)))
    (volume.restrict (ball x₀ R)) with hY
  have hball : Y ≤ ENNReal.ofReal (ballPoincareConst N * R ^ (1 / 2 : ℝ)) *
      (∫⁻ x in ball x₀ R, ‖fderiv ℝ u x‖ₑ ^ 2) ^ (1 / 2 : ℝ) :=
    eLpNorm_sub_setAverage_ball_le hN hRpos (hu.mono hBΩ') huB
  set D := d₀ / 4 with hD
  have hDpos : 0 < D := by positivity
  have hgrad : ∫⁻ x in ball x₀ R, ‖fderiv ℝ u x‖ₑ ^ 2 ≤ ENNReal.ofReal D⁻¹ * H := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_).trans
      (lintegral_mono_set hBΩ')
    have hdx : D ≤ infDist x Ωᶜ := by
      have := infDist_sub_dist_le Ωᶜ x₀ x
      rw [mem_ball] at hx
      linarith
    rw [enorm_gradient]
    calc ‖fderiv ℝ u x‖ₑ ^ 2
        = ENNReal.ofReal D⁻¹ * (‖fderiv ℝ u x‖ₑ ^ 2 * ENNReal.ofReal D) := by
          rw [mul_comm, mul_assoc, ← ENNReal.ofReal_mul hDpos.le, mul_inv_cancel₀ hDpos.ne',
            ENNReal.ofReal_one, mul_one]
      _ ≤ _ := by gcongr
  have hYH : Y ≤ ENNReal.ofReal (ballPoincareConst N * √3) * H ^ (2⁻¹ : ℝ) := by
    refine hball.trans ?_
    calc ENNReal.ofReal (ballPoincareConst N * R ^ (1 / 2 : ℝ)) *
          (∫⁻ x in ball x₀ R, ‖fderiv ℝ u x‖ₑ ^ 2) ^ (1 / 2 : ℝ)
        ≤ ENNReal.ofReal (ballPoincareConst N * R ^ (1 / 2 : ℝ)) *
          (ENNReal.ofReal D⁻¹ * H) ^ (1 / 2 : ℝ) := by gcongr
      _ = ENNReal.ofReal (ballPoincareConst N * √3) * H ^ (2⁻¹ : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc, one_div,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          ← ENNReal.ofReal_mul (by have := ballPoincareConst_nonneg N; positivity)]
        congr 2
        rw [mul_assoc, ← Real.mul_rpow hRpos.le (by positivity), Real.sqrt_eq_rpow, one_div]
        congr 2
        rw [hR, hD]
        field_simp
  -- assemble
  have hQ0 : volume Q ≠ 0 :=
    (lt_of_lt_of_le (measure_ball_pos volume x₀ (by positivity : 0 < s / 2))
      (measure_mono (ball_subset_closedCube x₀ s))).ne'
  have hQt : volume Q ≠ ⊤ := ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hQB)
  have hW := enorm_setAvg_sub_mul_le_of_subset hN hWB (volume_wCube_ne_zero i₀)
    (volume_wCube_ne_top i₀) huB hVW
  have hQ' := enorm_setAvg_sub_mul_le_of_subset hN hQB hQ0 hQt huB hVQ
  set c := (⨍ y in ball x₀ R, u y)
  calc ‖(⨍ y in wCube i₀, u y) - (⨍ y in Q, u y)‖ₑ * volume Ω ^ sobolevP N
      ≤ (‖(⨍ y in wCube i₀, u y) - c‖ₑ + ‖(⨍ y in Q, u y) - c‖ₑ) * volume Ω ^ sobolevP N := by
        gcongr
        calc ‖(⨍ y in wCube i₀, u y) - (⨍ y in Q, u y)‖ₑ
            = ‖((⨍ y in wCube i₀, u y) - c) - ((⨍ y in Q, u y) - c)‖ₑ := by congr 1; ring
          _ ≤ _ := eNorm_sub_le
    _ ≤ ENNReal.ofReal ((18 * L₀ * √N) ^ N * ω.toReal) ^ sobolevP N * Y +
          ENNReal.ofReal ((9 * L₀ * √N) ^ N) ^ sobolevP N * Y := by
        rw [add_mul]; exact add_le_add hW hQ'
    _ ≤ (ENNReal.ofReal ((9 * L₀ * √N) ^ N) ^ sobolevP N +
          ENNReal.ofReal ((18 * L₀ * √N) ^ N * ω.toReal) ^ sobolevP N) *
          (ENNReal.ofReal (ballPoincareConst N * √3) * H ^ (2⁻¹ : ℝ)) := by
        rw [add_comm, ← add_mul]; gcongr
    _ = _ := by
        rw [← mul_assoc, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity), hsBaseConst]

end GMTFoundations
