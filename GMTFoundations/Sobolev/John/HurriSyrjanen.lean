/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Harmonic.Bojarski
public import GMTFoundations.Statements.John
public import GMTFoundations.Sobolev.John.BaseCube

/-!
# The Hurri-Syrjänen inequality on John domains

Hurri-Syrjänen's improved Poincaré inequality (R. Hurri-Syrjänen, *An improved Poincaré
inequality*, Proc. AMS 120 (1994) 213–222, case `p = 2`, weight `d^{1/2}`): on an open
`L₀`-John domain `Ω ⊆ ℝᴺ`, `N ≥ 2`, for the cube `Q₀` centred at the base point,
`‖f - f_{Q₀}‖_{L^{2N/(N-1)}(Ω)} ≤ C(N, L₀) (∫_Ω |∇f|² d)^{1/2}`, `d = infDist · Ωᶜ`.

## Main results

* `hurriSyrjanen : HurriSyrjanenStatement n`, with the constant `hsConst N L₀` (depending only on
  `N` and `L₀`).
* `enorm_sub_le_whitney`: the pointwise chain bound
  `|u(x) - c| ≤ |u(x) - u_{W(x)}| + Σ_P 2 C₁ a_P 1_{B̃_P}(x) + |u_{W(x₀)} - c|`.
* `lintegral_whitneyResid_rpow_le`, `lintegral_tsum_indicator_wShadow_rpow_le`,
  `tsum_localOsc_rpow_mul_le`: the `L^q` bounds of the first two terms by
  `Σ_P a_P^q |P| ≤ C₂ (M_N ∫_Ω |∇u|² d)^{q/2}`.

## Proof (Boman chains and Bojarski's lemma)

Notation: `q = 2N/(N-1)` (real value `(sobolevP N)⁻¹`), `d = infDist · Ωᶜ`, `W(x)` the Whitney
cube of `x`, `a_P = localOsc u P`, `B̃_P = B(c_P, (18 L₀ + 1) D_P)` (`wShadow`). For `x ∈ Ω`, the
duplicate-free Whitney chain from `W(x)` to `W(x₀)` (`exists_whitney_chain`) and the local
estimates (`Sobolev/John/Local.lean`) give the pointwise bound above. Each term is written as a
`tsum` of indicators (no measurable selection `x ↦ W(x)` is needed). Then, by Minkowski:
* the first term has `∫ = Σ_P ∫_P |u - u_P|^q ≤ 2^q Σ_P a_P^q |P|` (the cubes are disjoint);
* the second has, by Bojarski's lemma (`lintegral_tsum_indicator_rpow_le`; B. Bojarski,
  *Remarks on Sobolev imbedding inequalities*, 1988), with `P` the Whitney cube and
  `B̃_P ⊆ B(y, (18 L₀ + 2) D_P)` for `y ∈ P`, `∫ ≤ C (2 C₁)^q Σ_P a_P^q |P|`;
* `Σ_P a_P^q |P| ≤ C₂ Σ_P (∫_{B*_P} h)^{q/2} ≤ C₂ (M_N ∫_Ω h)^{q/2}`;
* the third is a constant, bounded in `Sobolev/John/BaseCube.lean`
  (`enorm_setAvg_whitney_sub_mul_le`).

This is the standard Boman–Bojarski chain argument, with the John condition in the
distance-carrot form of `Defs/John.lean`; the constant depends only on `N` and `L₀`.
-/

open Set Metric MeasureTheory InnerProductSpace
open scoped ENNReal Gradient

@[expose] public noncomputable section

namespace GMTFoundations

variable {N : ℕ}

/-! ### Generic facts -/

/-- For pairwise disjoint `S i`, `(Σ_i 1_{S_i} g_i)^r = Σ_i 1_{S_i} g_i^r` pointwise (`r > 0`). -/
theorem tsum_indicator_rpow_of_pairwise_disjoint {ι X : Type*} {S : ι → Set X}
    (hS : Pairwise (Function.onFun Disjoint S)) (g : ι → X → ℝ≥0∞) {r : ℝ} (hr : 0 < r) (x : X) :
    (∑' i, (S i).indicator (g i) x) ^ r = ∑' i, (S i).indicator (fun y ↦ g i y ^ r) x := by
  by_cases h : ∃ j, x ∈ S j
  · obtain ⟨j, hj⟩ := h
    have hne : ∀ i, i ≠ j → x ∉ S i := fun i hij hx ↦ Set.disjoint_left.1 (hS hij) hx hj
    rw [tsum_eq_single j fun i hi ↦ indicator_of_notMem (hne i hi) _,
      tsum_eq_single j fun i hi ↦ indicator_of_notMem (hne i hi) _, indicator_of_mem hj,
      indicator_of_mem hj]
  · push Not at h
    simp [indicator_of_notMem (h _), ENNReal.zero_rpow_of_pos hr]

/-- `(x^{1/p} y)^p = x y^p` in `ℝ≥0∞` for `p > 0`. -/
theorem rpow_inv_mul_rpow {p : ℝ} (hp : 0 < p) (x y : ℝ≥0∞) :
    (x ^ p⁻¹ * y) ^ p = x * y ^ p := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne',
    ENNReal.rpow_one]

/-! ### The three terms -/

/-- The shadow ball `B̃_P = B(c_P, (18 L₀ + 1) D_P)` of a Whitney cube. -/
def wShadow (L₀ : ℝ) (i : WIdx N) : Set (Rn N) := ball (wCenter i) ((18 * L₀ + 1) * wDiam i)

/-- The first term `Σ_P 1_P |u - u_P|`, equal to `|u(x) - u_{W(x)}|` on `Ω`. -/
def whitneyResid (Ω : Set (Rn N)) (u : Rn N → ℝ) (x : Rn N) : ℝ≥0∞ :=
  ∑' i : whitneyIdxSet Ω, (wCube (i : WIdx N)).indicator
    (fun y ↦ ‖u y - (⨍ y in wCube (i : WIdx N), u y)‖ₑ) x

/-- The second term `Σ_P 2 C₁ a_P 1_{B̃_P}`, bounding the chain sums. -/
def whitneyChainSum (L₀ : ℝ) (Ω : Set (Rn N)) (u : Rn N → ℝ) (x : Rn N) : ℝ≥0∞ :=
  ∑' i : whitneyIdxSet Ω, (wShadow L₀ (i : WIdx N)).indicator
    (fun _ ↦ 2 * localAvgConst N * localOsc u i) x

/-- **The pointwise chain bound.** For `x ∈ Ω`:
`|u(x) - c| ≤ |u(x) - u_{W(x)}| + Σ_P 2 C₁ a_P 1_{B̃_P}(x) + |u_{W(x₀)} - c|`. -/
theorem enorm_sub_le_whitney (hN : 2 ≤ N) {L₀ : ℝ} (hL₀ : 0 < L₀) {Ω : Set (Rn N)} {x₀ : Rn N}
    (hΩ : IsOpen Ω) (hJ : IsJohnDomain Ω L₀ x₀) {u : Rn N → ℝ} (hu : ContinuousOn u Ω) (c : ℝ)
    {x : Rn N} (hx : x ∈ Ω) :
    ‖u x - c‖ₑ ≤ whitneyResid Ω u x + whitneyChainSum L₀ Ω u x +
      ‖(⨍ y in wCube (whitneyIdx Ω x₀), u y) - c‖ₑ := by
  have hc := hJ.compl_nonempty (by omega) hΩ hL₀
  set i := whitneyIdx Ω x
  set i₀ := whitneyIdx Ω x₀
  have hi : i ∈ whitneyIdxSet Ω := whitneyIdx_mem_whitneyIdxSet hx
  have h1 : ‖u x - (⨍ y in wCube i, u y)‖ₑ ≤ whitneyResid Ω u x := by
    refine le_trans (le_of_eq ?_) (le_tsum _ (⟨i, hi⟩ : whitneyIdxSet Ω))
    rw [indicator_of_mem (mem_wCube_whitneyIdx Ω x)]
  have h2 : ‖(⨍ y in wCube i, u y) - (⨍ y in wCube i₀, u y)‖ₑ ≤ whitneyChainSum L₀ Ω u x := by
    obtain ⟨l, hnd, hhd, hlast, hch, hmem⟩ := exists_whitney_chain hΩ hc hJ hL₀ hx
    refine (enorm_setAvg_sub_le_two_mul_sum_of_isChain hΩ hc hN hu hch
      (fun k hk ↦ (hmem k hk).1) hhd hlast).trans ?_
    rw [← List.sum_map_mul_left]
    simp_rw [← mul_assoc]
    exact sum_map_le_tsum_indicator_of_nodup hnd (fun k hk ↦ (hmem k hk).1)
      (B := wShadow L₀) (fun k hk ↦ (hmem k hk).2) _
  calc ‖u x - c‖ₑ = ‖(u x - (⨍ y in wCube i, u y)) +
        ((⨍ y in wCube i, u y) - (⨍ y in wCube i₀, u y)) + ((⨍ y in wCube i₀, u y) - c)‖ₑ := by
        congr 1; ring
    _ ≤ ‖u x - (⨍ y in wCube i, u y)‖ₑ + ‖(⨍ y in wCube i, u y) - (⨍ y in wCube i₀, u y)‖ₑ +
        ‖(⨍ y in wCube i₀, u y) - c‖ₑ :=
      (eNorm_add_le _ _).trans (add_le_add_left (eNorm_add_le _ _) _)
    _ ≤ _ := by gcongr

section Terms

variable {Ω : Set (Rn N)} {u : Rn N → ℝ}

/-- `a_P^q |P| = ‖u - u_{B*_P}‖_{L^q(B*_P)}^q`. -/
theorem localOsc_rpow_mul_eq (hN : 2 ≤ N) (i : WIdx N) :
    localOsc u i ^ (sobolevP N)⁻¹ * volume (wCube i) =
      eLpNorm (fun x ↦ u x - (⨍ y in wBallStar i, u y)) (ENNReal.ofReal (2 * N / (N - 1)))
        (volume.restrict (wBallStar i)) ^ (sobolevP N)⁻¹ := by
  have hp := sobolevP_pos hN
  rw [localOsc, ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp.le), ← ENNReal.rpow_mul,
    neg_mul, mul_inv_cancel₀ hp.ne', mul_right_comm, ENNReal.rpow_neg_one,
    ENNReal.inv_mul_cancel (volume_wCube_ne_zero i) (volume_wCube_ne_top i), one_mul]

theorem aemeasurable_enorm_sub_setAvg_wCube (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty)
    (hu : ContinuousOn u Ω) (i : whitneyIdxSet Ω) :
    AEMeasurable (fun y ↦ ‖u y - (⨍ y in wCube (i : WIdx N), u y)‖ₑ)
      (volume.restrict (wCube (i : WIdx N))) :=
  (((hu.mono (wCube_subset hΩ hc i.2)).aemeasurable (measurableSet_wCube _)).sub_const _).eNorm

theorem aemeasurable_indicator_wCube (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) (hu : ContinuousOn u Ω)
    (i : whitneyIdxSet Ω) {r : ℝ} :
    AEMeasurable ((wCube (i : WIdx N)).indicator
      fun y ↦ ‖u y - (⨍ y in wCube (i : WIdx N), u y)‖ₑ ^ r) :=
  (aemeasurable_indicator_iff (measurableSet_wCube _)).2
    ((aemeasurable_enorm_sub_setAvg_wCube hΩ hc hu i).pow_const r)

theorem aemeasurable_whitneyResid (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty) (hu : ContinuousOn u Ω) :
    AEMeasurable (whitneyResid Ω u) := by
  have : Countable (whitneyIdxSet Ω) := (whitneyIdxSet_countable Ω).to_subtype
  exact AEMeasurable.tsum fun i ↦ (aemeasurable_indicator_iff (measurableSet_wCube _)).2
    (aemeasurable_enorm_sub_setAvg_wCube hΩ hc hu i)

/-- **First term.** `∫ (Σ_P 1_P |u - u_P|)^q = Σ_P ∫_P |u - u_P|^q ≤ 2^q Σ_P a_P^q |P|`. -/
theorem lintegral_whitneyResid_rpow_le (hN : 2 ≤ N) (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty)
    (hu : ContinuousOn u Ω) :
    ∫⁻ x, whitneyResid Ω u x ^ (sobolevP N)⁻¹ ≤
      2 ^ (sobolevP N)⁻¹ * ∑' i : whitneyIdxSet Ω,
        localOsc u i ^ (sobolevP N)⁻¹ * volume (wCube (i : WIdx N)) := by
  have hp := sobolevP_pos hN
  have hr : 0 < (sobolevP N)⁻¹ := inv_pos.2 hp
  set q := ENNReal.ofReal (2 * N / (N - 1))
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (one_le_sobolevExp hN)).ne'
  have hqr : q.toReal = (sobolevP N)⁻¹ := toReal_ofReal_sobolevExp hN
  simp_rw [whitneyResid, tsum_indicator_rpow_of_pairwise_disjoint (pairwise_disjoint_wCube hΩ hc)
    _ hr]
  rw [lintegral_tsum fun i ↦ aemeasurable_indicator_wCube hΩ hc hu i,
    ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i ↦ ?_
  rw [lintegral_indicator (measurableSet_wCube _), localOsc_rpow_mul_eq hN,
    ← ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  have hm : AEStronglyMeasurable (fun y ↦ u y - (⨍ y in wCube (i : WIdx N), u y))
      (volume.restrict (wCube (i : WIdx N))) :=
    ((hu.mono (wCube_subset hΩ hc i.2)).aestronglyMeasurable (measurableSet_wCube _)).sub
      aestronglyMeasurable_const
  rw [lintegral_rpow_eNorm_eq_rpow_eLpNorm' hr, ← hqr,
    ← eLpNorm_eq_eLpNorm' hq0 ENNReal.ofReal_ne_top hm]
  gcongr
  exact eLpNorm_sub_setAvg_wCube_le hΩ hc hN i.2 hu

/-- **Second term** (Bojarski's lemma): for any coefficients `b_P`,
`∫ (Σ_P b_P 1_{B̃_P})^q ≤ C Σ_P b_P^q |P|`. -/
theorem lintegral_tsum_indicator_wShadow_rpow_le (hN : 2 ≤ N) (hΩ : IsOpen Ω)
    (hc : Ωᶜ.Nonempty) {L₀ : ℝ} (hL₀ : 0 < L₀) (b : whitneyIdxSet Ω → ℝ≥0∞) :
    ∫⁻ x, (∑' i : whitneyIdxSet Ω, (wShadow L₀ (i : WIdx N)).indicator (fun _ ↦ b i) x) ^
        (sobolevP N)⁻¹ ≤
      ENNReal.ofReal (bojarskiConst N (sobolevP N)⁻¹ (wBallConst N (18 * L₀ + 2))) *
        ∑' i : whitneyIdxSet Ω, b i ^ (sobolevP N)⁻¹ * volume (wCube (i : WIdx N)) := by
  have : Countable (whitneyIdxSet Ω) := (whitneyIdxSet_countable Ω).to_subtype
  have hp := sobolevP_pos hN
  have hr : 0 < (sobolevP N)⁻¹ := inv_pos.2 hp
  have hr1 : 1 < (sobolevP N)⁻¹ := by
    rw [lt_inv_comm₀ one_pos hp, inv_one]; linarith [sobolevP_le hN]
  have hK : 0 ≤ wBallConst N (18 * L₀ + 2) :=
    mul_nonneg (pow_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) _)
      ENNReal.toReal_nonneg
  refine (lintegral_tsum_indicator_rpow_le (P := fun i : whitneyIdxSet Ω ↦ wCube (i : WIdx N))
    (B := fun i ↦ wShadow L₀ (i : WIdx N)) (fun _ ↦ measurableSet_wCube _)
    (fun _ ↦ measurableSet_ball) (fun _ ↦ volume_wCube_ne_zero _) (fun _ ↦ volume_wCube_ne_top _)
    hK ?_ b hr1).trans (le_of_eq ?_)
  · intro i y hy
    refine ⟨(18 * L₀ + 2) * wDiam (i : WIdx N), fun z hz ↦ ?_, volume_ball_mul_wDiam_le _ _ _⟩
    have h1 : dist y (wCenter (i : WIdx N)) ≤ wDiam (i : WIdx N) / 2 :=
      mem_closedBall.1 (wCube_subset_closedBall _ hy)
    have h2 := mem_ball.1 hz
    have h3 := wDiam_nonneg (i : WIdx N)
    rw [mem_ball]
    calc dist z y ≤ dist z (wCenter (i : WIdx N)) + dist y (wCenter (i : WIdx N)) :=
          dist_triangle_right _ _ _
      _ < (18 * L₀ + 2) * wDiam (i : WIdx N) := by nlinarith
  · congr 1
    simp_rw [tsum_indicator_rpow_of_pairwise_disjoint (pairwise_disjoint_wCube hΩ hc) _ hr]
    rw [lintegral_tsum fun i ↦ (measurable_const.indicator (measurableSet_wCube _)).aemeasurable]
    simp_rw [lintegral_indicator_const (measurableSet_wCube _)]

/-- **Summing the local bounds.** `Σ_P a_P^q |P| ≤ C₂ (M_N ∫_Ω |∇u|² d)^{q/2}`. -/
theorem tsum_localOsc_rpow_mul_le (hN : 2 ≤ N) (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty)
    (hu : ContDiffOn ℝ 1 u Ω) :
    ∑' i : whitneyIdxSet Ω, localOsc u i ^ (sobolevP N)⁻¹ * volume (wCube (i : WIdx N)) ≤
      localOscConst N * (ENNReal.ofReal (whitneyOverlap N) *
        ∫⁻ x in Ω, ‖∇ u x‖ₑ ^ 2 * ENNReal.ofReal (infDist x Ωᶜ)) ^ ((sobolevP N)⁻¹ / 2) := by
  have hh : AEMeasurable (fun x ↦ ‖∇ u x‖ₑ ^ 2 * ENNReal.ofReal (infDist x Ωᶜ)) := by
    simp_rw [enorm_gradient]
    exact (((measurable_fderiv ℝ u).eNorm.pow_const 2).mul
      (ENNReal.measurable_ofReal.comp (continuous_infDist_pt Ωᶜ).measurable)).aemeasurable
  refine (tsum_le_tsum fun i ↦ localOsc_rpow_mul_le hΩ hc hN i.2 hu).trans ?_
  rw [ENNReal.tsum_mul_left]
  gcongr
  exact tsum_lintegral_wBallStar_rpow_le hΩ hc hh (one_le_inv_sobolevP_div_two hN)

end Terms

/-! ### Assembly -/

/-- The constant of the Hurri-Syrjänen inequality:
`(2 + C_B^{1/q} 2 C₁) C₂^{1/q} M_N^{1/2} + hsBaseConst N L₀`, with `C_B` the Bojarski constant for
`K = wBallConst N (18 L₀ + 2)`. -/
def hsConst (N : ℕ) (L₀ : ℝ) : ℝ :=
  ((2 + ENNReal.ofReal (bojarskiConst N (sobolevP N)⁻¹ (wBallConst N (18 * L₀ + 2))) ^
      sobolevP N * (2 * localAvgConst N)) * localOscConst N ^ sobolevP N *
    ENNReal.ofReal (whitneyOverlap N) ^ (2⁻¹ : ℝ)).toReal + hsBaseConst N L₀

/-- **Hurri-Syrjänen's improved Poincaré inequality** (`p = 2`, weight `d^{1/2}`). For `N ≥ 2`
and `L₀ > 0`, with `C = hsConst N L₀`: for an open `L₀`-John domain `Ω` with base point `x₀`, a
cube `Q₀ = closedCube x₀ s` with `diam Q₀ ≤ d(Q₀, ∂Ω) ≤ 4 diam Q₀` and `f ∈ C¹(Ω)`,
`‖f - f_{Q₀}‖_{L^q(Ω)} ≤ C (∫_Ω |∇f|² d)^{1/2}`, `q = 2N/(N-1)`. The proof is the Boman–Bojarski
chain argument (Whitney cubes, John chains, the ball Sobolev–Poincaré inequality on each Whitney
ball, Bojarski's lemma). -/
theorem hurriSyrjanen {n : ℕ} : HurriSyrjanenStatement n := by
  intro hN L₀ hL₀
  refine ⟨hsConst n L₀, ?_⟩
  intro Ω x₀ s hΩ hJ hs hQ1 hQ2 f hf
  have : Countable (whitneyIdxSet Ω) := (whitneyIdxSet_countable Ω).to_subtype
  have hp := sobolevP_pos hN
  have hr : 0 < (sobolevP n)⁻¹ := inv_pos.2 hp
  have hc : Ωᶜ.Nonempty := hJ.compl_nonempty (by omega) hΩ hL₀
  set q := ENNReal.ofReal (2 * n / (n - 1)) with hq
  have hq1 : 1 ≤ q := one_le_sobolevExp hN
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq1).ne'
  have hqr : q.toReal = (sobolevP n)⁻¹ := toReal_ofReal_sobolevExp hN
  have hqa : 1 / q.toReal = sobolevP n := by rw [hqr, one_div, inv_inv]
  set c := (⨍ y in closedCube x₀ s, f y) with hcdef
  set H := ∫⁻ x in Ω, ‖∇ f x‖ₑ ^ 2 * ENNReal.ofReal (infDist x Ωᶜ) with hH
  set S := ∑' i : whitneyIdxSet Ω, localOsc f i ^ (sobolevP n)⁻¹ * volume (wCube (i : WIdx n))
    with hS
  set κ := ‖(⨍ y in wCube (whitneyIdx Ω x₀), f y) - c‖ₑ with hκ
  set Bc := ENNReal.ofReal (bojarskiConst n (sobolevP n)⁻¹ (wBallConst n (18 * L₀ + 2)))
    with hBc
  set C₁ := localAvgConst n with hC₁
  set M := ENNReal.ofReal (whitneyOverlap n) with hM
  have hSle : S ^ sobolevP n ≤ localOscConst n ^ sobolevP n * M ^ (2⁻¹ : ℝ) * H ^ (2⁻¹ : ℝ) := by
    calc S ^ sobolevP n
        ≤ (localOscConst n * (M * H) ^ ((sobolevP n)⁻¹ / 2)) ^ sobolevP n :=
          ENNReal.rpow_le_rpow (tsum_localOsc_rpow_mul_le hN hΩ hc hf) hp.le
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_assoc]
          congr 3 <;> field_simp
  -- first term
  have hT1 : eLpNorm (whitneyResid Ω f) q (volume.restrict Ω) ≤ 2 * S ^ sobolevP n := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
      (aemeasurable_whitneyResid hΩ hc hf.continuousOn).aestronglyMeasurable, hqa, hqr]
    simp_rw [eNorm_eq_self]
    calc _ ≤ (2 ^ (sobolevP n)⁻¹ * S) ^ sobolevP n :=
          ENNReal.rpow_le_rpow (lintegral_whitneyResid_rpow_le hN hΩ hc hf.continuousOn) hp.le
      _ = _ := rpow_inv_mul_rpow hp _ _
  -- second term
  have hT2 : eLpNorm (whitneyChainSum L₀ Ω f) q (volume.restrict Ω) ≤
      Bc ^ sobolevP n * (2 * C₁) * S ^ sobolevP n := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
    have hGm : Measurable (whitneyChainSum L₀ Ω f) :=
      measurable_tsum_indicator (fun _ ↦ measurableSet_ball) _
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
      hGm.aestronglyMeasurable, hqa, hqr]
    simp_rw [eNorm_eq_self]
    have h := lintegral_tsum_indicator_wShadow_rpow_le hN hΩ hc hL₀
      (fun i ↦ 2 * C₁ * localOsc f i)
    calc _ ≤ (Bc * ∑' i : whitneyIdxSet Ω, (2 * C₁ * localOsc f i) ^ (sobolevP n)⁻¹ *
          volume (wCube (i : WIdx n))) ^ sobolevP n := ENNReal.rpow_le_rpow h hp.le
      _ = (Bc * ((2 * C₁) ^ (sobolevP n)⁻¹ * S)) ^ sobolevP n := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, mul_assoc, ENNReal.tsum_mul_left]
          rfl
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, rpow_inv_mul_rpow hp]
          ring
  -- third term
  have hT3 : eLpNorm (fun _ ↦ κ) q (volume.restrict Ω) ≤
      ENNReal.ofReal (hsBaseConst n L₀) * H ^ (2⁻¹ : ℝ) := by
    rw [eLpNorm_const' _ hq0 ENNReal.ofReal_ne_top, Measure.restrict_apply_univ, hqa,
      eNorm_eq_self]
    exact enorm_setAvg_whitney_sub_mul_le hN hL₀ hΩ hJ hs hQ1 hQ2 hf
  -- assembly
  have hpt : ∀ᵐ x ∂(volume.restrict Ω), ‖f x - c‖ₑ ≤
      ‖((whitneyResid Ω f + whitneyChainSum L₀ Ω f + fun _ ↦ κ : Rn n → ℝ≥0∞)) x‖ₑ :=
    (ae_restrict_iff' hΩ.measurableSet).2 (Filter.Eventually.of_forall fun x hx ↦ by
      rw [eNorm_eq_self]; exact enorm_sub_le_whitney hN hL₀ hΩ hJ hf.continuousOn c hx)
  have hfm : AEStronglyMeasurable (fun x ↦ f x - c) (volume.restrict Ω) :=
    (hf.continuousOn.aestronglyMeasurable hΩ.measurableSet).sub aestronglyMeasurable_const
  have hC₁t : C₁ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
    ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)⟩
  have hC₂t : localOscConst n ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr.le ENNReal.ofReal_ne_top
  have hfin : (2 + Bc ^ sobolevP n * (2 * C₁)) * localOscConst n ^ sobolevP n *
      M ^ (2⁻¹ : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofNat_ne_top,
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hC₁t)⟩)
      (ENNReal.rpow_ne_top_of_nonneg hp.le hC₂t))
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  calc eLpNorm (fun x ↦ f x - c) q (volume.restrict Ω)
      ≤ eLpNorm (whitneyResid Ω f + whitneyChainSum L₀ Ω f + fun _ ↦ κ) q
          (volume.restrict Ω) := eLpNorm_mono_eNorm_ae hfm hpt
    _ ≤ eLpNorm (whitneyResid Ω f) q (volume.restrict Ω) +
          eLpNorm (whitneyChainSum L₀ Ω f) q (volume.restrict Ω) +
          eLpNorm (fun _ ↦ κ) q (volume.restrict Ω) :=
        (eLpNorm_add_le hq1).trans (add_le_add_left (eLpNorm_add_le hq1) _)
    _ ≤ 2 * S ^ sobolevP n + Bc ^ sobolevP n * (2 * C₁) * S ^ sobolevP n +
          ENNReal.ofReal (hsBaseConst n L₀) * H ^ (2⁻¹ : ℝ) :=
        add_le_add (add_le_add hT1 hT2) hT3
    _ ≤ (2 + Bc ^ sobolevP n * (2 * C₁)) *
          (localOscConst n ^ sobolevP n * M ^ (2⁻¹ : ℝ) * H ^ (2⁻¹ : ℝ)) +
          ENNReal.ofReal (hsBaseConst n L₀) * H ^ (2⁻¹ : ℝ) := by
        rw [← add_mul]; gcongr
    _ = ENNReal.ofReal (hsConst n L₀) * H ^ (2⁻¹ : ℝ) := by
        rw [hsConst, ENNReal.ofReal_add ENNReal.toReal_nonneg (hsBaseConst_nonneg n hL₀.le),
          ENNReal.ofReal_toReal hfin, add_mul]
        ring

end GMTFoundations
