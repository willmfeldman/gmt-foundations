/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Defs.John
public import GMTFoundations.Sobolev.BallSobolevPoincare
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Geometry of John domains and cubes

Elementary facts used in the proof of the Hurri-Syrjänen inequality (R. Hurri-Syrjänen,
*An improved Poincaré inequality*, Proc. AMS 120 (1994) 213–222). Throughout `d = infDist · Ωᶜ`.

## John domains

* `IsJohnDomain.norm_sub_le`: an `L₀`-John domain lies in `B̄(x₀, L₀ d(x₀))` (the John condition at
  `t = 1`); `IsJohnDomain.subset_closedBall` is the set form.
* `IsJohnDomain.infDist_pos`: for `N ≥ 1` and `Ω` open, `d(x₀) > 0`.
* `infDist_sub_dist_le`, `closedBall_subset_of_lt_infDist_compl`: `d` is `1`-Lipschitz, and a ball
  of radius `< d(x₀)` around `x₀` lies in `Ω`.

## Cubes

* `isClosed_closedCube`, `mem_closedCube_self`, `ball_subset_closedCube`,
  `closedCube_subset_closedBall`: `B(x, s/2) ⊆ Q(x, s) ⊆ B̄(x, s√N/2)`.
* `volume_closedCube_ne_zero`, `volume_closedCube_ne_top`.
* For the base cube `Q₀ = Q(x₀, s)` and `δ = inf_{Q₀} d`: `le_sInf_image_infDist_closedCube`,
  `sInf_image_infDist_closedCube_le`, `infDist_le_sInf_image_closedCube_add`
  (`δ ≤ d(x₀) ≤ δ + s√N/2`), `sInf_image_infDist_closedCube_le_infDist` (`δ ≤ d` on `Q₀`),
  `closedCube_subset_of_pos_le_sInf` (`Q₀ ⊆ Ω` if `δ > 0`), and
  `IsJohnDomain.volume_le_mul_volume_closedCube`: if `δ ≤ 4 s√N`, then
  `|Ω| ≤ (9 √N L₀)ᴺ |Q₀|`.

## Averages

* `enorm_gradient`: `‖∇f x‖ₑ = ‖Df x‖ₑ`.
* `enorm_setAverage_mul_le`: Hölder's inequality for averages,
  `|f_Q| V^{1/q} ≤ K^{1/q} ‖f‖_{L^q(Q)}` whenever `V ≤ K |Q|`.
-/

open Set Metric MeasureTheory InnerProductSpace
open scoped ENNReal NNReal Gradient

@[expose] public noncomputable section

namespace GMTFoundations

variable {N : ℕ}

/-! ### John domains -/

section John

variable {Ω : Set (Rn N)} {L₀ : ℝ} {x₀ : Rn N}

/-- A John domain lies in `B̄(x₀, L₀ d(x₀))` (the John condition at `t = 1`). -/
theorem IsJohnDomain.norm_sub_le (hJ : IsJohnDomain Ω L₀ x₀) (hL₀ : 0 < L₀) {x : Rn N}
    (hx : x ∈ Ω) : ‖x - x₀‖ ≤ L₀ * infDist x₀ Ωᶜ := by
  obtain ⟨γ, -, -, h1, hγ⟩ := hJ.2 x hx
  have h := (hγ 1 ⟨zero_le_one, le_rfl⟩).2
  rw [h1, _root_.norm_sub_rev] at h
  rwa [inv_mul_le_iff₀ hL₀] at h

/-- Set form of `IsJohnDomain.norm_sub_le`: `Ω ⊆ B̄(x₀, L₀ d(x₀))`. -/
theorem IsJohnDomain.subset_closedBall (hJ : IsJohnDomain Ω L₀ x₀) (hL₀ : 0 < L₀) :
    Ω ⊆ closedBall x₀ (L₀ * infDist x₀ Ωᶜ) := fun x hx ↦ by
  rw [mem_closedBall, dist_eq_norm]; exact hJ.norm_sub_le hL₀ hx

/-- For `N ≥ 1` an open `L₀`-John domain is not all of `ℝᴺ`, so `d(x₀) > 0`. -/
theorem IsJohnDomain.infDist_pos (hN : 1 ≤ N) (hΩ : IsOpen Ω) (hJ : IsJohnDomain Ω L₀ x₀)
    (hL₀ : 0 < L₀) : 0 < infDist x₀ Ωᶜ := by
  have hne : (Ωᶜ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    set e : Rn N := EuclideanSpace.single ⟨0, hN⟩ 1
    have hmem : x₀ + e ∈ Ω := by
      rw [← compl_compl Ω, h, compl_empty]; trivial
    have h1 := hJ.norm_sub_le hL₀ hmem
    rw [h, infDist_empty, mul_zero, add_sub_cancel_left] at h1
    simp [e] at h1
    linarith
  exact (hΩ.isClosed_compl.notMem_iff_infDist_pos hne).1 (not_not.2 hJ.1)

end John

/-- `d` is `1`-Lipschitz from below: `d(x₀) - |y - x₀| ≤ d(y)`. -/
theorem infDist_sub_dist_le (s : Set (Rn N)) (x₀ y : Rn N) :
    infDist x₀ s - dist y x₀ ≤ infDist y s := by
  have := infDist_le_infDist_add_dist (x := x₀) (y := y) (s := s)
  rw [dist_comm] at this
  linarith

/-- A closed ball around `x₀` of radius less than `d(x₀)` lies in `Ω`. -/
theorem closedBall_subset_of_lt_infDist_compl {Ω : Set (Rn N)} {x₀ : Rn N} {r : ℝ}
    (hr : r < infDist x₀ Ωᶜ) : closedBall x₀ r ⊆ Ω := fun y hy ↦ by
  by_contra h
  have := infDist_le_dist_of_mem (x := x₀) (show y ∈ Ωᶜ from h)
  rw [mem_closedBall, dist_comm] at hy
  linarith

/-! ### Cubes -/

theorem isClosed_closedCube (x : Rn N) (s : ℝ) : IsClosed (closedCube x s) := by
  have : closedCube x s = ⋂ i, {y : Rn N | |y i - x i| ≤ s / 2} := by
    ext y; simp [closedCube]
  rw [this]
  exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const

theorem measurableSet_closedCube (x : Rn N) (s : ℝ) : MeasurableSet (closedCube x s) :=
  (isClosed_closedCube x s).measurableSet

theorem mem_closedCube_self (x : Rn N) {s : ℝ} (hs : 0 ≤ s) : x ∈ closedCube x s := fun i ↦ by
  simp only [sub_self, abs_zero]; linarith

theorem ball_subset_closedCube (x : Rn N) (s : ℝ) : ball x (s / 2) ⊆ closedCube x s :=
  fun y hy i ↦ by
    rw [mem_ball, dist_eq_norm] at hy
    have := PiLp.norm_apply_le (y - x) i
    simp only [PiLp.sub_apply, Real.norm_eq_abs] at this
    linarith

theorem closedCube_subset_closedBall (x : Rn N) {s : ℝ} (hs : 0 ≤ s) :
    closedCube x s ⊆ closedBall x (s * Real.sqrt N / 2) := fun y hy ↦ by
  rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
  have hsum : ∑ i, ‖(y - x) i‖ ^ 2 ≤ N * (s / 2) ^ 2 := by
    calc ∑ i, ‖(y - x) i‖ ^ 2 ≤ ∑ _i : Fin N, (s / 2) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h := hy i
          simp only [PiLp.sub_apply, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = N * (s / 2) ^ 2 := by simp
  calc Real.sqrt (∑ i, ‖(y - x) i‖ ^ 2) ≤ Real.sqrt (N * (s / 2) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = s * Real.sqrt N / 2 := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by linarith)]
        ring

theorem volume_closedCube_ne_zero (x : Rn N) {s : ℝ} (hs : 0 < s) :
    volume (closedCube x s) ≠ 0 :=
  (lt_of_lt_of_le (measure_ball_pos volume x (by positivity))
    (measure_mono (ball_subset_closedCube x s))).ne'

theorem volume_closedCube_ne_top (x : Rn N) {s : ℝ} (hs : 0 ≤ s) :
    volume (closedCube x s) ≠ ⊤ :=
  ne_top_of_le_ne_top measure_closedBall_lt_top.ne
    (measure_mono (closedCube_subset_closedBall x hs))

/-! ### The base cube -/

section BaseCube

variable {Ω : Set (Rn N)} {x₀ : Rn N} {s : ℝ}

theorem bddBelow_image_infDist (Ω A : Set (Rn N)) :
    BddBelow ((fun y ↦ infDist y Ωᶜ) '' A) :=
  ⟨0, by rintro _ ⟨y, -, rfl⟩; exact infDist_nonneg⟩

/-- `inf_{Q₀} d ≤ d(y)` for `y ∈ Q₀`. -/
theorem sInf_image_infDist_closedCube_le_infDist {y : Rn N} (hy : y ∈ closedCube x₀ s) :
    sInf ((fun y ↦ infDist y Ωᶜ) '' closedCube x₀ s) ≤ infDist y Ωᶜ :=
  csInf_le (bddBelow_image_infDist Ω _) (mem_image_of_mem _ hy)

/-- `inf_{Q₀} d ≤ d(x₀)`. -/
theorem sInf_image_infDist_closedCube_le (hs : 0 ≤ s) :
    sInf ((fun y ↦ infDist y Ωᶜ) '' closedCube x₀ s) ≤ infDist x₀ Ωᶜ :=
  sInf_image_infDist_closedCube_le_infDist (mem_closedCube_self x₀ hs)

/-- If `r + s√N/2 ≤ d(x₀)`, then `r ≤ inf_{Q₀} d`. -/
theorem le_sInf_image_infDist_closedCube (hs : 0 ≤ s) {r : ℝ}
    (h : r + s * Real.sqrt N / 2 ≤ infDist x₀ Ωᶜ) :
    r ≤ sInf ((fun y ↦ infDist y Ωᶜ) '' closedCube x₀ s) := by
  refine le_csInf ⟨_, mem_image_of_mem _ (mem_closedCube_self x₀ hs)⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  have h1 := infDist_sub_dist_le Ωᶜ x₀ y
  have h2 := closedCube_subset_closedBall x₀ hs hy
  rw [mem_closedBall] at h2
  linarith

/-- `d(x₀) ≤ inf_{Q₀} d + s√N/2`. -/
theorem infDist_le_sInf_image_closedCube_add (hs : 0 ≤ s) :
    infDist x₀ Ωᶜ ≤ sInf ((fun y ↦ infDist y Ωᶜ) '' closedCube x₀ s) + s * Real.sqrt N / 2 := by
  have := le_sInf_image_infDist_closedCube (Ω := Ω) hs
    (r := infDist x₀ Ωᶜ - s * Real.sqrt N / 2) (le_of_eq (sub_add_cancel _ _))
  linarith

/-- If `inf_{Q₀} d > 0`, then `Q₀ ⊆ Ω`. -/
theorem closedCube_subset_of_pos_le_sInf {r : ℝ} (hr : 0 < r)
    (h : r ≤ sInf ((fun y ↦ infDist y Ωᶜ) '' closedCube x₀ s)) : closedCube x₀ s ⊆ Ω :=
  fun y hy ↦ by
    by_contra hyΩ
    have h1 := sInf_image_infDist_closedCube_le_infDist (Ω := Ω) hy
    rw [infDist_zero_of_mem hyΩ] at h1
    linarith

/-- **Volume of a John domain and its base cube.** If `inf_{Q₀} d ≤ 4 s√N`, then
`|Ω| ≤ (9 √N L₀)ᴺ |Q₀|`: indeed `d(x₀) ≤ 9 s√N / 2`, `Ω ⊆ B̄(x₀, L₀ d(x₀))` and
`B(x₀, s/2) ⊆ Q₀`. -/
theorem IsJohnDomain.volume_le_mul_volume_closedCube {L₀ : ℝ} (hJ : IsJohnDomain Ω L₀ x₀)
    (hL₀ : 0 < L₀) (hs : 0 < s)
    (h : sInf ((fun y ↦ infDist y Ωᶜ) '' closedCube x₀ s) ≤ 4 * (s * Real.sqrt N)) :
    volume Ω ≤ ENNReal.ofReal ((9 * Real.sqrt N * L₀) ^ N) * volume (closedCube x₀ s) := by
  have hd := infDist_le_sInf_image_closedCube_add (Ω := Ω) (x₀ := x₀) hs.le
  have hd0 : 0 ≤ infDist x₀ Ωᶜ := infDist_nonneg
  have hsq : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hR : L₀ * infDist x₀ Ωᶜ ≤ 9 * Real.sqrt N * L₀ * (s / 2) := by
    calc L₀ * infDist x₀ Ωᶜ ≤ L₀ * (4 * (s * Real.sqrt N) + s * Real.sqrt N / 2) := by
          gcongr; linarith
      _ = 9 * Real.sqrt N * L₀ * (s / 2) := by ring
  refine (measure_mono (hJ.subset_closedBall hL₀)).trans ?_
  refine le_trans ?_ (mul_le_mul_right (measure_mono (ball_subset_closedCube x₀ s)) _)
  rw [Measure.addHaar_closedBall volume x₀ (by positivity),
    Measure.addHaar_ball_of_pos volume x₀ (by positivity), finrank_euclideanSpace_fin,
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  gcongr

end BaseCube

/-! ### Averages -/

theorem enorm_gradient (f : Rn N → ℝ) (x : Rn N) : ‖∇ f x‖ₑ = ‖fderiv ℝ f x‖ₑ :=
  LinearIsometryEquiv.eNorm_map _ _

/-- **Hölder for averages.** `|f_Q| ≤ |Q|^{-1/q} ‖f‖_{L^q(Q)}`, in the form
`|f_Q| V^{1/q} ≤ K^{1/q} ‖f‖_{L^q(Q)}` whenever `V ≤ K |Q|`. -/
theorem enorm_setAverage_mul_le {Q : Set (Rn N)} (hQ0 : volume Q ≠ 0)
    (hQt : volume Q ≠ ⊤) {f : Rn N → ℝ} (hf : AEStronglyMeasurable f (volume.restrict Q))
    {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hqt : q ≠ ⊤) {V K : ℝ≥0∞} (hVK : V ≤ K * volume Q) :
    ‖⨍ x in Q, f x‖ₑ * V ^ (1 / q.toReal) ≤
      K ^ (1 / q.toReal) * eLpNorm f q (volume.restrict Q) := by
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (by positivity) hqt
  have hq1' : 1 ≤ q.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hqt hq1
  set a := 1 / q.toReal with ha
  have ha0 : 0 ≤ a := by positivity
  have havg : ‖⨍ x in Q, f x‖ₑ ≤ (volume Q)⁻¹ * ∫⁻ x in Q, ‖f x‖ₑ := by
    rw [setAverage_eq, eNorm_smul]
    gcongr
    · rw [measureReal_def, ← ofReal_norm, Real.norm_of_nonneg (by positivity),
        ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hQ0 hQt), ENNReal.ofReal_toReal hQt]
    · exact eNorm_integral_le_lintegral_eNorm _
  have hhold : ∫⁻ x in Q, ‖f x‖ₑ ≤ eLpNorm f q (volume.restrict Q) * volume Q ^ (1 - a) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq1 hf
    rw [eLpNorm_one_eq_lintegral_eNorm hf, ENNReal.toReal_one, Measure.restrict_apply_univ] at h
    simpa [ha] using h
  calc ‖⨍ x in Q, f x‖ₑ * V ^ a
      ≤ (volume Q)⁻¹ * (eLpNorm f q (volume.restrict Q) * volume Q ^ (1 - a)) *
          (K * volume Q) ^ a := by
        gcongr
        exact havg.trans (by gcongr)
    _ = K ^ a * eLpNorm f q (volume.restrict Q) *
          ((volume Q)⁻¹ * (volume Q ^ (1 - a) * volume Q ^ a)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ ha0]
        ring
    _ = K ^ a * eLpNorm f q (volume.restrict Q) := by
        rw [← ENNReal.rpow_add _ _ hQ0 hQt, sub_add_cancel, ENNReal.rpow_one,
          ENNReal.inv_mul_cancel hQ0 hQt, mul_one]

end GMTFoundations
