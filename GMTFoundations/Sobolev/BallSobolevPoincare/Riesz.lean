/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Perimeter.PoincareConvex
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The Riesz potential bound `L² → L^q` (GT Lemma 7.12)

The Sobolev–Poincaré inequality on a ball from `L²` to `L^{2N/(N-1)}`
(`Sobolev/BallSobolevPoincare.lean`) has two halves. This file proves the Riesz potential half:
D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order* (GT),
Lemma 7.12, in the subcritical case `p = 2`, `q = 2N/(N-1)`.

## Main results

* `lintegral_rpow_mul_le_holder`: the three-factor Hölder inequality
  `∫ K^{p+1/2} g ≤ (∫ K g²)^p (∫ K)^{1/2} (∫ g²)^{1/2-p}`.
* `lintegral_riesz_rpow_le`: for a kernel whose integrals in each variable are `≤ M`,
  `‖∫ K(·,z)^{p+1/2} g(z) dz‖_{L^{1/p}} ≤ M^{p+1/2} ‖g‖_{L²}` (GT (7.34) with Young's exponent
  `1/r = p + 1/2`), stated for any measure.
* `kernelMass`, `kernelMass_ne_top`, `setLIntegral_ball_enorm_sub_rpow_neg`:
  `∫_{B_ρ(c)} |z - c|^{-a} dz = ρ^{N-a} ∫_{B_1} |z|^{-a} < ∞` for `a < N` (scaling, and Mathlib's
  `integrableOn_ball_of_norm_le_rpow`).

TauCeti's `eLpNorm_setLIntegral_enorm_sub_rpow_mul_le` was the blueprint (not vendored).
-/

open Set Metric Filter Topology MeasureTheory Function
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace GMTFoundations

section Abstract

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Pointwise three-factor Hölder bound behind GT Lemma 7.12: for `0 < p ≤ 1/2`,
`∫ K^{p+1/2} g ≤ (∫ K g²)^p (∫ K)^{1/2} (∫ g²)^{1/2-p}`. -/
theorem lintegral_rpow_mul_le_holder {k g : X → ℝ≥0∞} (hk : AEMeasurable k μ)
    (hg : AEMeasurable g μ) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2) :
    ∫⁻ z, k z ^ (p + 1 / 2) * g z ∂μ ≤
      (∫⁻ z, k z * g z ^ 2 ∂μ) ^ p * (∫⁻ z, k z ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ z, g z ^ 2 ∂μ) ^ (1 / 2 - p) := by
  have h := ENNReal.lintegral_prod_norm_pow_le (μ := μ) (Finset.univ : Finset (Fin 3))
    (f := ![fun z ↦ k z * g z ^ 2, k, fun z ↦ g z ^ 2]) (p := ![p, 1 / 2, 1 / 2 - p])
    (by
      intro i _
      fin_cases i
      · exact hk.mul (hg.pow_const 2)
      · exact hk
      · exact hg.pow_const 2)
    (by simp [Fin.sum_univ_three]; ring)
    (by
      intro i _
      fin_cases i <;> simp <;> linarith)
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
  refine le_trans (le_of_eq (lintegral_congr fun z ↦ ?_)) h
  have hg2 : ∀ e : ℝ, (g z ^ 2) ^ e = g z ^ (2 * e) := fun e ↦ by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, hg2, hg2]
  calc k z ^ (p + 1 / 2) * g z
      = (k z ^ p * k z ^ (1 / 2 : ℝ)) * (g z ^ (2 * p) * g z ^ (2 * (1 / 2 - p))) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hp.le (by norm_num),
          ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by linarith)]
        congr 1
        rw [show 2 * p + 2 * (1 / 2 - p) = 1 by ring, ENNReal.rpow_one]
    _ = _ := by ring

/-- **Riesz potential bound** (GT Lemma 7.12, `L² → L^{1/p}` form). For a kernel `K ≥ 0` whose
integrals in either variable are at most `M` and `0 < p ≤ 1/2`,
`‖∫ K(·, z)^{p+1/2} g(z) dz‖_{L^{1/p}} ≤ M^{p+1/2} ‖g‖_{L²}`. -/
theorem lintegral_riesz_rpow_le [SFinite μ] {K : X → X → ℝ≥0∞} (hK : Measurable (uncurry K))
    {g : X → ℝ≥0∞} (hg : Measurable g) {M : ℝ≥0∞} (hM1 : ∀ᵐ x ∂μ, ∫⁻ z, K x z ∂μ ≤ M)
    (hM2 : ∀ᵐ z ∂μ, ∫⁻ x, K x z ∂μ ≤ M) {p : ℝ} (hp : 0 < p) (hp2 : p ≤ 1 / 2) :
    (∫⁻ x, (∫⁻ z, K x z ^ (p + 1 / 2) * g z ∂μ) ^ p⁻¹ ∂μ) ^ p ≤
      M ^ (p + 1 / 2) * (∫⁻ z, g z ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  set Gt := ∫⁻ z, g z ^ 2 ∂μ with hGt
  set A : X → ℝ≥0∞ := fun x ↦ ∫⁻ z, K x z * g z ^ 2 ∂μ with hA
  set c := (M ^ (1 / 2 : ℝ) * Gt ^ (1 / 2 - p)) ^ p⁻¹ with hc
  have hKg : Measurable (uncurry fun x z ↦ K x z * g z ^ 2) :=
    hK.mul ((hg.pow_const 2).comp measurable_snd)
  have hAm : Measurable A := hKg.lintegral_prod_right'
  have hpt : ∀ᵐ x ∂μ, (∫⁻ z, K x z ^ (p + 1 / 2) * g z ∂μ) ^ p⁻¹ ≤ A x * c := by
    filter_upwards [hM1] with x hx
    have h1 := lintegral_rpow_mul_le_holder (μ := μ) (k := K x) (g := g)
      (hK.comp measurable_prodMk_left).aemeasurable hg.aemeasurable hp hp2
    have h2 : ∫⁻ z, K x z ^ (p + 1 / 2) * g z ∂μ ≤
        A x ^ p * (M ^ (1 / 2 : ℝ) * Gt ^ (1 / 2 - p)) := by
      refine h1.trans ?_
      rw [mul_assoc]
      gcongr
    calc (∫⁻ z, K x z ^ (p + 1 / 2) * g z ∂μ) ^ p⁻¹
        ≤ (A x ^ p * (M ^ (1 / 2 : ℝ) * Gt ^ (1 / 2 - p))) ^ p⁻¹ :=
          ENNReal.rpow_le_rpow h2 (inv_nonneg.2 hp.le)
      _ = A x * c := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp.le),
            ENNReal.rpow_rpow_inv hp.ne']
  have hint : ∫⁻ x, A x ∂μ ≤ M * Gt := by
    calc ∫⁻ x, A x ∂μ = ∫⁻ z, ∫⁻ x, K x z * g z ^ 2 ∂μ ∂μ :=
          lintegral_lintegral_swap hKg.aemeasurable
      _ = ∫⁻ z, (∫⁻ x, K x z ∂μ) * g z ^ 2 ∂μ := by
          congr 1
          funext z
          exact lintegral_mul_const _ (hK.comp measurable_prodMk_right)
      _ ≤ ∫⁻ z, M * g z ^ 2 ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hM2] with z hz
          gcongr
      _ = M * Gt := lintegral_const_mul _ (hg.pow_const 2)
  calc (∫⁻ x, (∫⁻ z, K x z ^ (p + 1 / 2) * g z ∂μ) ^ p⁻¹ ∂μ) ^ p
      ≤ (∫⁻ x, A x * c ∂μ) ^ p := ENNReal.rpow_le_rpow (lintegral_mono_ae hpt) hp.le
    _ = ((∫⁻ x, A x ∂μ) * c) ^ p := by rw [lintegral_mul_const _ hAm]
    _ ≤ (M * Gt * c) ^ p := by gcongr
    _ = M ^ (p + 1 / 2) * Gt ^ (1 / 2 : ℝ) := by
        rw [hc, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.rpow_inv_rpow hp.ne',
          ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.rpow_add_of_nonneg _ _ hp.le
          (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        calc M ^ p * Gt ^ p * (M ^ (1 / 2 : ℝ) * Gt ^ (1 / 2 - p))
            = M ^ p * M ^ (1 / 2 : ℝ) * (Gt ^ p * Gt ^ (1 / 2 - p)) := by ring
          _ = _ := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ hp.le (by norm_num),
              ← ENNReal.rpow_add_of_nonneg (x := Gt) _ _ hp.le (by linarith)]
            congr 2
            ring

end Abstract

section Kernel

variable {N : ℕ}

/-- `∫_{B_1} |z|^{-a} dz`. -/
def kernelMass (N : ℕ) (a : ℝ) : ℝ≥0∞ := ∫⁻ z in ball (0 : Rn N) 1, ‖z‖ₑ ^ (-a)

/-- `|z|^{-a}` is integrable on the unit ball for `a < N`. -/
theorem kernelMass_ne_top (hN : 1 ≤ N) {a : ℝ} (ha : a < N) : kernelMass N a ≠ ⊤ := by
  have hfin : Module.finrank ℝ (Rn N) = N := finrank_euclideanSpace_fin
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Nontrivial (Rn N) := inferInstance
  have hint : IntegrableOn (fun z : Rn N ↦ ‖z‖ ^ (-a)) (ball 0 1) :=
    integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := a) (by rw [hfin]; exact hN)
      (by rw [hfin]; exact ha)
      (ae_of_all _ fun z ↦ by
        rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)])
      (measurable_norm.pow_const _).aestronglyMeasurable
  refine ne_of_lt (lt_of_eq_of_lt ?_ hint.2)
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae ((Set.countable_singleton (0 : Rn N)).ae_notMem volume)]
    with z hz
  rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← ofReal_norm,
    ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hz)]

/-- Scaling: `∫_{B_ρ(c)} |z - c|^{-a} dz = ρᴺ ρ^{-a} ∫_{B_1} |z|^{-a}`. -/
theorem setLIntegral_ball_enorm_sub_rpow_neg (a : ℝ) (c : Rn N) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫⁻ z in ball c ρ, ‖z - c‖ₑ ^ (-a) =
      ENNReal.ofReal (ρ ^ N) * ENNReal.ofReal ρ ^ (-a) * kernelMass N a := by
  set G : Rn N → ℝ≥0∞ := (ball c ρ).indicator fun z ↦ ‖z - c‖ₑ ^ (-a) with hG
  have hGm : Measurable G :=
    (((measurable_id.sub_const c).eNorm).pow_const _).indicator measurableSet_ball
  have h := GMTFoundations.lintegral_comp_smul_add_eq hGm hρ c
  have hcomp : (fun y ↦ G (ρ • y + c)) =
      (ball (0 : Rn N) 1).indicator fun y ↦ ENNReal.ofReal ρ ^ (-a) * ‖y‖ₑ ^ (-a) := by
    funext y
    have hmem : ρ • y + c ∈ ball c ρ ↔ y ∈ ball (0 : Rn N) 1 := by
      rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, add_sub_cancel_right, sub_zero,
        norm_smul, Real.norm_of_nonneg hρ.le]
      constructor
      · intro h1; nlinarith
      · intro h1; nlinarith
    by_cases hy : y ∈ ball (0 : Rn N) 1
    · rw [hG, indicator_of_mem (hmem.2 hy), indicator_of_mem hy, add_sub_cancel_right,
        eNorm_smul, Real.eNorm_of_nonneg hρ.le,
        ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top eNorm_ne_top]
    · rw [hG, indicator_of_notMem (fun h ↦ hy (hmem.1 h)), indicator_of_notMem hy]
  rw [hcomp, lintegral_indicator measurableSet_ball,
    lintegral_const_mul' _ _ (by
      rw [Ne, ENNReal.rpow_eq_top_iff]
      push Not
      exact ⟨fun h ↦ absurd h (by simp [hρ]), fun h ↦ absurd h ENNReal.ofReal_ne_top⟩)] at h
  rw [← lintegral_indicator measurableSet_ball, ← hG]
  have hρN : 0 < ρ ^ N := pow_pos hρ N
  calc ∫⁻ z, G z
      = ENNReal.ofReal (ρ ^ N) * (ENNReal.ofReal ((ρ ^ N)⁻¹) * ∫⁻ z, G z) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hρN.le, mul_inv_cancel₀ hρN.ne',
          ENNReal.ofReal_one, one_mul]
    _ = _ := by rw [← h, kernelMass, mul_assoc]

end Kernel

end GMTFoundations
