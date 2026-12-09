/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Sobolev.John.Chain

/-!
# Local estimates on Whitney cubes

The local step of the proof of the Hurri-Syrjänen inequality (R. Hurri-Syrjänen, *An improved
Poincaré inequality*, Proc. AMS 120 (1994) 213–222), with Whitney cubes as in Stein,
*Singular integrals and differentiability properties of functions*, VI.1. Throughout,
`q = 2N/(N-1)` (as `ENNReal.ofReal (2 * N / (N - 1))`; its real value is `(sobolevP N)⁻¹`),
`B*_P = B(c_P, 4 D_P)` (`wBallStar`), `d = infDist · Ωᶜ`, `h = |∇u|² d`, and
`a_P = |P|^{-1/q} ‖u - u_{B*_P}‖_{L^q(B*_P)}` (`localOsc`).

## Main results

* `enorm_setAvg_sub_le_localOsc`: for near cubes `P, P'`, `|u_P - u_{P'}| ≤ C₁ a_P`
  (`C₁ = localAvgConst N`), and the symmetric form `enorm_setAvg_sub_le_localOsc_add` used for the
  chain telescoping (Boman's chain argument), with its chain version
  `enorm_setAvg_sub_le_two_mul_sum_of_isChain`.
* `eLpNorm_sub_setAvg_wCube_le`: `‖u - u_P‖_{L^q(P)} ≤ 2 ‖u - u_{B*_P}‖_{L^q(B*_P)}`.
* `eLpNorm_sub_setAvg_wBallStar_le`: the ball inequality with `R = 4 D_P` and `d ≥ 4 D_P` on
  `B*_P`, `‖u - u_{B*_P}‖_{L^q(B*_P)} ≤ C(N) (∫_{B*_P} h)^{1/2}`.
* `localOsc_rpow_mul_le`: `a_P^q |P| ≤ C₂ (∫_{B*_P} h)^{q/2}` (`C₂ = localOscConst N`).
* `tsum_rpow_le_rpow_tsum`, `tsum_lintegral_wBallStar_rpow_le`:
  `Σ_P (∫_{B*_P} h)^{q/2} ≤ (M_N ∫_Ω h)^{q/2}` by superadditivity of `t^{q/2}` and the bounded
  overlap of the balls `B*_P`.

These are the inputs, together with Bojarski's lemma (`Harmonic/Bojarski.lean`; B. Bojarski,
*Remarks on Sobolev imbedding inequalities*, 1988), of the global estimate.
-/

open Set Metric MeasureTheory InnerProductSpace
open scoped ENNReal Gradient

@[expose] public noncomputable section

namespace GMTFoundations

variable {N : ℕ}

/-- The enlarged Whitney ball `B*_P = B(c_P, 4 D_P)`. -/
def wBallStar (i : WIdx N) : Set (Rn N) := ball (wCenter i) (4 * wDiam i)

/-- The local oscillation `a_P = |P|^{-1/q} ‖u - u_{B*_P}‖_{L^q(B*_P)}`, `q = 2N/(N-1)`. -/
def localOsc (u : Rn N → ℝ) (i : WIdx N) : ℝ≥0∞ :=
  volume (wCube i) ^ (-sobolevP N) *
    eLpNorm (fun x ↦ u x - (⨍ y in wBallStar i, u y)) (ENNReal.ofReal (2 * N / (N - 1)))
      (volume.restrict (wBallStar i))

/-- The constant `C₁ = 1 + (4^N)^{1/q}` comparing averages over near Whitney cubes. -/
def localAvgConst (N : ℕ) : ℝ≥0∞ := 1 + (4 ^ N : ℝ≥0∞) ^ sobolevP N

/-- The constant `C₂ = C(N)^q` of `localOsc_rpow_mul_le`, `C(N) = ballPoincareConst N`. -/
def localOscConst (N : ℕ) : ℝ≥0∞ := ENNReal.ofReal (ballPoincareConst N) ^ (sobolevP N)⁻¹

theorem measurableSet_wBallStar (i : WIdx N) : MeasurableSet (wBallStar i) := measurableSet_ball

/-! ### Auxiliary facts -/

/-- If `a V^p ≤ b` with `0 < V < ∞`, then `a ≤ V^{-p} b`. -/
theorem le_rpow_neg_mul_of_mul_rpow_le {a b V : ℝ≥0∞} {p : ℝ} (hV0 : V ≠ 0) (hVt : V ≠ ⊤)
    (h : a * V ^ p ≤ b) : a ≤ V ^ (-p) * b := by
  calc a = a * V ^ p * V ^ (-p) := by
        rw [mul_assoc, ← ENNReal.rpow_add _ _ hV0 hVt, add_neg_cancel, ENNReal.rpow_zero,
          mul_one]
    _ ≤ b * V ^ (-p) := by gcongr
    _ = _ := mul_comm _ _

/-- `(f - c)_Q = f_Q - c` for `f` integrable on `Q`, `0 < |Q| < ∞`. -/
theorem setAverage_sub_const {Q : Set (Rn N)} (hQ0 : volume Q ≠ 0) (hQt : volume Q ≠ ⊤)
    {f : Rn N → ℝ} (hf : IntegrableOn f Q) (c : ℝ) :
    ⨍ x in Q, (f x - c) = (⨍ x in Q, f x) - c := by
  have hr : volume.real Q ≠ 0 := by
    rw [measureReal_def]; exact (ENNReal.toReal_pos hQ0 hQt).ne'
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQt
  rw [setAverage_eq, setAverage_eq, integral_sub hf (integrable_const c), setIntegral_const,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hr, one_mul]

variable {Ω : Set (Rn N)} {u : Rn N → ℝ} {i j : WIdx N}

/-- If `P_i, P_j` are near, then `|P_i| ≤ 4^N |P_j|`. -/
theorem volume_wCube_le_of_wNear (h : WNear i j) :
    volume (wCube i) ≤ 4 ^ N * volume (wCube j) := by
  have hs : 0 < √(N : ℝ) ∨ N = 0 := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exact Or.inr h0
    · exact Or.inl (Real.sqrt_pos.2 (by exact_mod_cast h0))
  rcases hs with hs | rfl
  · rw [volume_wCube_eq_wDiam, volume_wCube_eq_wDiam, ← mul_pow]
    gcongr
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hs]
    exact h.2
  · simp [volume_wCube]

/-- `1 ≤ q = 2N/(N-1)` for `N ≥ 2`. -/
theorem one_le_sobolevExp (hN : 2 ≤ N) : 1 ≤ ENNReal.ofReal (2 * N / (N - 1)) := by
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ (by linarith)]; linarith)

section Whitney

variable (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty)
include hΩ hc

theorem wBallStar_subset (hi : i ∈ whitneyIdxSet Ω) : wBallStar i ⊆ Ω :=
  ball_wCenter_subset hΩ hc hi

theorem wCube_subset_wBallStar (hi : i ∈ whitneyIdxSet Ω) : wCube i ⊆ wBallStar i :=
  (wCube_subset_ball hΩ hc hi).trans
    (ball_subset_ball (by linarith [wDiam_pos hΩ hc hi]))

theorem integrableOn_wBallStar (hi : i ∈ whitneyIdxSet Ω) (hu : ContinuousOn u Ω) :
    IntegrableOn u (wBallStar i) :=
  ((hu.mono (closedBall_wCenter_subset hΩ hc hi)).integrableOn_compact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

/-- For a Whitney cube `P ⊆ S ⊆ B*_i`: `|u_P - u_{B*_i}| |V|^{1/q} ≤ K^{1/q} ‖u - u_{B*_i}‖_{L^q}`
whenever `V ≤ K |P|`. -/
theorem enorm_setAvg_sub_mul_le (hN : 2 ≤ N) (hi : i ∈ whitneyIdxSet Ω) (hu : ContinuousOn u Ω)
    {k : WIdx N} (hk : wCube k ⊆ wBallStar i) {V K : ℝ≥0∞} (hVK : V ≤ K * volume (wCube k)) :
    ‖(⨍ y in wCube k, u y) - (⨍ y in wBallStar i, u y)‖ₑ * V ^ sobolevP N ≤
      K ^ sobolevP N * eLpNorm (fun x ↦ u x - (⨍ y in wBallStar i, u y))
        (ENNReal.ofReal (2 * N / (N - 1))) (volume.restrict (wBallStar i)) := by
  have hint := (integrableOn_wBallStar hΩ hc hi hu).mono_set hk
  have hq1 := one_le_sobolevExp hN
  have hp : 1 / (ENNReal.ofReal (2 * N / (N - 1))).toReal = sobolevP N := by
    rw [toReal_ofReal_sobolevExp hN, one_div, inv_inv]
  have h := enorm_setAverage_mul_le (volume_wCube_ne_zero k) (volume_wCube_ne_top k)
    (f := fun x ↦ u x - (⨍ y in wBallStar i, u y))
    ((hint.sub (integrableOn_const (by simp [volume_wCube_ne_top k]))).aestronglyMeasurable)
    hq1 ENNReal.ofReal_ne_top hVK
  rw [hp] at h
  rw [setAverage_sub_const (volume_wCube_ne_zero k) (volume_wCube_ne_top k) hint] at h
  refine h.trans ?_
  gcongr

/-- `|u_P - u_{B*_P}| ≤ a_P`. -/
theorem enorm_setAvg_wCube_sub_le (hN : 2 ≤ N) (hi : i ∈ whitneyIdxSet Ω) (hu : ContinuousOn u Ω) :
    ‖(⨍ y in wCube i, u y) - (⨍ y in wBallStar i, u y)‖ₑ ≤ localOsc u i := by
  have h := enorm_setAvg_sub_mul_le hΩ hc hN hi hu (wCube_subset_wBallStar hΩ hc hi)
    (V := volume (wCube i)) (K := 1) (by rw [one_mul])
  rw [ENNReal.one_rpow, one_mul] at h
  exact le_rpow_neg_mul_of_mul_rpow_le (volume_wCube_ne_zero i) (volume_wCube_ne_top i) h

/-- **Near cubes.** If `P_i, P_j` are near (`P_j ⊆ B(c_i, 3 D_i)`, `D_i ≤ 4 D_j`), then
`|u_{P_i} - u_{P_j}| ≤ C₁ a_{P_i}`. -/
theorem enorm_setAvg_sub_le_localOsc (hN : 2 ≤ N) (hi : i ∈ whitneyIdxSet Ω) (hu : ContinuousOn u Ω)
    (h : WNear i j) :
    ‖(⨍ y in wCube i, u y) - (⨍ y in wCube j, u y)‖ₑ ≤ localAvgConst N * localOsc u i := by
  have hj : wCube j ⊆ wBallStar i :=
    h.1.trans (ball_subset_ball (by linarith [wDiam_pos hΩ hc hi]))
  have h2 := enorm_setAvg_sub_mul_le hΩ hc hN hi hu hj (volume_wCube_le_of_wNear h)
  have h2' := le_rpow_neg_mul_of_mul_rpow_le (volume_wCube_ne_zero i) (volume_wCube_ne_top i) h2
  have h1 := enorm_setAvg_wCube_sub_le hΩ hc hN hi hu
  set c := (⨍ y in wBallStar i, u y)
  calc ‖(⨍ y in wCube i, u y) - (⨍ y in wCube j, u y)‖ₑ
      = ‖((⨍ y in wCube i, u y) - c) - ((⨍ y in wCube j, u y) - c)‖ₑ := by congr 1; ring
    _ ≤ ‖(⨍ y in wCube i, u y) - c‖ₑ + ‖(⨍ y in wCube j, u y) - c‖ₑ := eNorm_sub_le
    _ ≤ localOsc u i + (4 ^ N : ℝ≥0∞) ^ sobolevP N * localOsc u i := by
        gcongr
        refine h2'.trans (le_of_eq ?_)
        rw [localOsc]; ring
    _ = _ := by rw [localAvgConst, add_mul, one_mul]

/-- The symmetric form of `enorm_setAvg_sub_le_localOsc` used for chain telescoping. -/
theorem enorm_setAvg_sub_le_localOsc_add (hN : 2 ≤ N)
    (hi : i ∈ whitneyIdxSet Ω) (hj : j ∈ whitneyIdxSet Ω)
    (hu : ContinuousOn u Ω) (h : WNear i j ∨ WNear j i) :
    ‖(⨍ y in wCube i, u y) - (⨍ y in wCube j, u y)‖ₑ ≤
      localAvgConst N * localOsc u i + localAvgConst N * localOsc u j := by
  rcases h with h | h
  · exact (enorm_setAvg_sub_le_localOsc hΩ hc hN hi hu h).trans le_self_add
  · rw [eNorm_sub_rev]
    exact (enorm_setAvg_sub_le_localOsc hΩ hc hN hj hu h).trans le_add_self

/-- **Chain telescoping.** Along a chain of Whitney cubes, consecutive ones near (in one order or
the other), `|u_{P_first} - u_{P_last}| ≤ 2 Σ_P C₁ a_P`. -/
theorem enorm_setAvg_sub_le_two_mul_sum_of_isChain (hN : 2 ≤ N) (hu : ContinuousOn u Ω)
    {l : List (WIdx N)} (hl : l.IsChain fun i j ↦ WNear i j ∨ WNear j i)
    (hmem : ∀ k ∈ l, k ∈ whitneyIdxSet Ω)
    (hi : l.head? = some i) (hj : l.getLast? = some j) :
    ‖(⨍ y in wCube i, u y) - (⨍ y in wCube j, u y)‖ₑ ≤
      2 * (l.map fun k ↦ localAvgConst N * localOsc u k).sum := by
  have hl' : l.IsChain fun i j ↦ (i ∈ whitneyIdxSet Ω ∧ j ∈ whitneyIdxSet Ω) ∧
      (WNear i j ∨ WNear j i) :=
    hl.imp_of_mem_imp fun a b ha hb hab ↦ ⟨⟨hmem a ha, hmem b hb⟩, hab⟩
  exact enorm_sub_le_two_mul_sum_of_isChain (v := fun k ↦ (⨍ y in wCube k, u y))
    (fun a b hab ↦ enorm_setAvg_sub_le_localOsc_add hΩ hc hN hab.1.1 hab.1.2 hu hab.2) hl' hi hj

/-- `‖u - u_P‖_{L^q(P)} ≤ 2 ‖u - u_{B*_P}‖_{L^q(B*_P)}`. -/
theorem eLpNorm_sub_setAvg_wCube_le (hN : 2 ≤ N) (hi : i ∈ whitneyIdxSet Ω)
    (hu : ContinuousOn u Ω) :
    eLpNorm (fun x ↦ u x - (⨍ y in wCube i, u y)) (ENNReal.ofReal (2 * N / (N - 1)))
        (volume.restrict (wCube i)) ≤
      2 * eLpNorm (fun x ↦ u x - (⨍ y in wBallStar i, u y)) (ENNReal.ofReal (2 * N / (N - 1)))
        (volume.restrict (wBallStar i)) := by
  set q := ENNReal.ofReal (2 * N / (N - 1))
  set c := (⨍ y in wBallStar i, u y)
  have hsub := wCube_subset_wBallStar hΩ hc hi
  have hq1 : 1 ≤ q := one_le_sobolevExp hN
  have hp : 1 / q.toReal = sobolevP N := by
    rw [toReal_ofReal_sobolevExp hN, one_div, inv_inv]
  have hBi : eLpNorm (fun x ↦ u x - c) q (volume.restrict (wCube i)) ≤
      eLpNorm (fun x ↦ u x - c) q (volume.restrict (wBallStar i)) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)
  have hconst : eLpNorm (fun _ : Rn N ↦ c - (⨍ y in wCube i, u y)) q (volume.restrict (wCube i)) ≤
      eLpNorm (fun x ↦ u x - c) q (volume.restrict (wBallStar i)) := by
    have h0 : volume.restrict (wCube i) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero]; exact volume_wCube_ne_zero i
    rw [eLpNorm_const _ (by positivity) h0, Measure.restrict_apply_univ, hp, eNorm_sub_rev]
    have h := enorm_setAvg_sub_mul_le hΩ hc hN hi hu hsub (V := volume (wCube i)) (K := 1)
      (by rw [one_mul])
    rwa [ENNReal.one_rpow, one_mul] at h
  calc eLpNorm (fun x ↦ u x - (⨍ y in wCube i, u y)) q (volume.restrict (wCube i))
      = eLpNorm ((fun x ↦ u x - c) + fun _ ↦ c - (⨍ y in wCube i, u y)) q
          (volume.restrict (wCube i)) := by
        congr 1; ext x; simp
    _ ≤ _ := eLpNorm_add_le hq1
    _ ≤ eLpNorm (fun x ↦ u x - c) q (volume.restrict (wBallStar i)) +
          eLpNorm (fun x ↦ u x - c) q (volume.restrict (wBallStar i)) := add_le_add hBi hconst
    _ = _ := by rw [two_mul]

/-- **The ball inequality on `B*_P`** (`eLpNorm_sub_setAverage_ball_le` with `R = 4 D_P`, and
`d ≥ 4 D_P` on `B*_P`): `‖u - u_{B*_P}‖_{L^q(B*_P)} ≤ C(N) (∫_{B*_P} |∇u|² d)^{1/2}`. -/
theorem eLpNorm_sub_setAvg_wBallStar_le (hN : 2 ≤ N) (hi : i ∈ whitneyIdxSet Ω)
    (hu : ContDiffOn ℝ 1 u Ω) :
    eLpNorm (fun x ↦ u x - (⨍ y in wBallStar i, u y)) (ENNReal.ofReal (2 * N / (N - 1)))
        (volume.restrict (wBallStar i)) ≤
      ENNReal.ofReal (ballPoincareConst N) *
        (∫⁻ x in wBallStar i, ‖∇ u x‖ₑ ^ 2 * ENNReal.ofReal (infDist x Ωᶜ)) ^ (1 / 2 : ℝ) := by
  have hD := wDiam_pos hΩ hc hi
  have hR : 0 < 4 * wDiam i := by positivity
  have h := eLpNorm_sub_setAverage_ball_le hN hR (hu.mono (wBallStar_subset hΩ hc hi))
    (integrableOn_wBallStar hΩ hc hi hu.continuousOn)
  calc _ ≤ _ := h
    _ = ENNReal.ofReal (ballPoincareConst N) * (ENNReal.ofReal (4 * wDiam i) *
          ∫⁻ x in wBallStar i, ‖fderiv ℝ u x‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_mul (ballPoincareConst_nonneg N),
          ← ENNReal.ofReal_rpow_of_nonneg hR.le (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_assoc]
        rfl
    _ ≤ _ := by
        gcongr
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_
        rw [enorm_gradient, mul_comm]
        gcongr
        exact le_infDist_of_mem_ball hΩ hc hi hx

/-- **Local oscillation bound.** `a_P^q |P| ≤ C₂ (∫_{B*_P} |∇u|² d)^{q/2}`, `q = (sobolevP N)⁻¹`. -/
theorem localOsc_rpow_mul_le (hN : 2 ≤ N) (hi : i ∈ whitneyIdxSet Ω)
    (hu : ContDiffOn ℝ 1 u Ω) :
    localOsc u i ^ (sobolevP N)⁻¹ * volume (wCube i) ≤
      localOscConst N *
        (∫⁻ x in wBallStar i, ‖∇ u x‖ₑ ^ 2 * ENNReal.ofReal (infDist x Ωᶜ)) ^
          ((sobolevP N)⁻¹ / 2) := by
  have hp := sobolevP_pos hN
  have hq : 0 ≤ (sobolevP N)⁻¹ := inv_nonneg.2 hp.le
  have hV0 := volume_wCube_ne_zero i
  have hVt := volume_wCube_ne_top i
  set X := eLpNorm (fun x ↦ u x - (⨍ y in wBallStar i, u y)) (ENNReal.ofReal (2 * N / (N - 1)))
    (volume.restrict (wBallStar i))
  set Y := ∫⁻ x in wBallStar i, ‖∇ u x‖ₑ ^ 2 * ENNReal.ofReal (infDist x Ωᶜ)
  have hlhs : localOsc u i ^ (sobolevP N)⁻¹ * volume (wCube i) = X ^ (sobolevP N)⁻¹ := by
    rw [localOsc, ENNReal.mul_rpow_of_nonneg _ _ hq, ← ENNReal.rpow_mul,
      neg_mul, mul_inv_cancel₀ hp.ne', mul_right_comm, ENNReal.rpow_neg_one,
      ENNReal.inv_mul_cancel hV0 hVt, one_mul]
  rw [hlhs, localOscConst]
  calc X ^ (sobolevP N)⁻¹ ≤ (ENNReal.ofReal (ballPoincareConst N) * Y ^ (1 / 2 : ℝ)) ^
        (sobolevP N)⁻¹ :=
      ENNReal.rpow_le_rpow (eLpNorm_sub_setAvg_wBallStar_le hΩ hc hN hi hu) hq
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ← ENNReal.rpow_mul]
      congr 2
      ring

end Whitney

/-! ### Summing over the Whitney cubes -/

/-- **Superadditivity of `t ↦ t^r`, `r ≥ 1`**, for sums in `ℝ≥0∞`: `Σ b_i^r ≤ (Σ b_i)^r`. -/
theorem tsum_rpow_le_rpow_tsum {ι : Type*} {r : ℝ} (hr : 1 ≤ r) (b : ι → ℝ≥0∞) :
    ∑' i, b i ^ r ≤ (∑' i, b i) ^ r := by
  classical
  have hfin : ∀ s : Finset ι, ∑ i ∈ s, b i ^ r ≤ (∑ i ∈ s, b i) ^ r := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < r)]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (add_le_add le_rfl ih).trans (ENNReal.add_rpow_le_rpow_add _ _ hr)
  rw [tsum_eq_iSup_sum]
  exact iSup_le fun s ↦ (hfin s).trans
    (ENNReal.rpow_le_rpow (sum_le_tsum s) (by linarith))

/-- **Bounded overlap of the integrals.** `Σ_P ∫_{B*_P} h ≤ M_N ∫_Ω h`. -/
theorem tsum_lintegral_wBallStar_le (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) {h : Rn N → ℝ≥0∞}
    (hh : AEMeasurable h) :
    ∑' i : whitneyIdxSet Ω, ∫⁻ x in wBallStar (i : WIdx N), h x ≤
      ENNReal.ofReal (whitneyOverlap N) * ∫⁻ x in Ω, h x := by
  simp_rw [← lintegral_indicator (measurableSet_wBallStar _)]
  rw [← lintegral_tsum fun i ↦ hh.indicator (measurableSet_wBallStar _),
    ← lintegral_indicator hΩ.measurableSet, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ Ω
  · rw [indicator_of_mem hx]
    have : ∀ i : whitneyIdxSet Ω, (wBallStar (i : WIdx N)).indicator h x =
        h x * (ball (wCenter (i : WIdx N)) (4 * wDiam (i : WIdx N))).indicator 1 x := by
      intro i
      by_cases hxi : x ∈ wBallStar (i : WIdx N)
      · rw [indicator_of_mem hxi, indicator_of_mem (s := ball _ _) hxi, Pi.one_apply, mul_one]
      · rw [indicator_of_notMem hxi, indicator_of_notMem (s := ball _ _) hxi, mul_zero]
    simp_rw [this]
    rw [ENNReal.tsum_mul_left, mul_comm]
    gcongr
    exact tsum_indicator_wBall_le hΩ hc x
  · rw [indicator_of_notMem hx, mul_zero]
    refine le_of_eq (tsum_eq_zero_iff.2 fun i ↦ indicator_of_notMem ?_ _)
    exact fun hxi ↦ hx (wBallStar_subset hΩ hc i.2 hxi)

/-- **Summing the local bounds.** For `r ≥ 1`:
`Σ_P (∫_{B*_P} h)^r ≤ (M_N ∫_Ω h)^r`; used with `r = q/2`. -/
theorem tsum_lintegral_wBallStar_rpow_le (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty)
    {h : Rn N → ℝ≥0∞} (hh : AEMeasurable h) {r : ℝ} (hr : 1 ≤ r) :
    ∑' i : whitneyIdxSet Ω, (∫⁻ x in wBallStar (i : WIdx N), h x) ^ r ≤
      (ENNReal.ofReal (whitneyOverlap N) * ∫⁻ x in Ω, h x) ^ r :=
  (tsum_rpow_le_rpow_tsum hr _).trans
    (ENNReal.rpow_le_rpow (tsum_lintegral_wBallStar_le hΩ hc hh) (by linarith))

/-- `q/2 ≥ 1` for `q = 2N/(N-1)`. -/
theorem one_le_inv_sobolevP_div_two (hN : 2 ≤ N) : 1 ≤ (sobolevP N)⁻¹ / 2 := by
  have h1 := sobolevP_pos hN
  have h2 := sobolevP_le hN
  rw [le_div_iff₀ (by norm_num), one_mul, le_inv_comm₀ (by norm_num) h1]
  linarith

end GMTFoundations
