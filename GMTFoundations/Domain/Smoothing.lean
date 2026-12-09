/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Domain.Basic
public import GMTFoundations.Perimeter.Mollify
import GMTFoundations.BV.TotalVariation
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Smoothing a `C²` domain along the level sets of its defining function

Let `ρ` be a `C²` defining function of `Ω = {ρ < 0}`, `H = Real.smoothTransition`,
`H' = transitionKernel` and `ε_k = 1/(k+1)`.

* `layerCutoff ρ k = H(-ρ/ε_k - 1)`: `0 ≤ g_k ≤ 1`, `g_k = 1` on `{ρ ≤ -2ε_k}`, `g_k = 0` on
  `{ρ ≥ -ε_k}`, and `g_k → 1_Ω` everywhere.
* `layerDensity ρ k = ε_k⁻¹ H'(-ρ/ε_k - 1) |∇ρ|`: nonnegative, continuous and supported in the
  layer `{-2ε_k ≤ ρ ≤ -ε_k} ⊆ Ω`; `-Dg_k = w_k ν`.

## Main results

* `layerCutoff_mem_Icc`, `layerCutoff_eq_one`, `layerCutoff_eq_zero`, `tendsto_layerCutoff`.
* `layerDensity_nonneg`, `continuous_layerDensity`, `layerDensity_eq_zero_of_notMem`,
  `tsupport_layerDensity_subset`, `tsupport_layerDensity_subset_domain`,
  `hasCompactSupport_layerDensity`, `integrable_layerDensity_mul`.
* `contDiff_layerCutoff_smul`, `hasCompactSupport_layerCutoff_smul`: `g_k F ∈ C¹_c` for
  `F ∈ C¹(Ω)`.
* `setIntegral_layerCutoff_mul_divergence` (**identity (A)**):
  `∫_Ω g_k div F = ∫ w_k ⟨F, ν⟩` for `F ∈ C¹(Ω)`.
* `tendsto_integral_layerDensity_inner`: `∫ w_k ⟨F, ν⟩ → ∫_Ω div F` if `div F ∈ L¹(Ω)`.
* `eventually_layerDensity_mul_inner`: for a normal cutoff `ψ₀` (`= 1` near `∂Ω`) and `k` large,
  `w_k ⟨f ψ₀ ν, ν⟩ = w_k f`.
* `exists_integral_layerDensity_le` (**mass bound**): `∫ w_k ≤ M` for `k` large.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff Gradient RealInnerProductSpace

@[expose] public noncomputable section

namespace GMTFoundations

variable {n : ℕ}

/-! ### Divergence helpers

`BV/Coarea.lean` and `BV/Compactness.lean` contain `integral_divergence_eq_zero` and
`divergence_smul`; they are re-proved here (same proofs) so that this file does not import the
compactness and coarea modules. -/

/-- Product rule: `div(ζ ψ) = ζ div ψ + Dζ(ψ)` (copy of `BV/Compactness.lean`). -/
private theorem divergence_smul' {ζ : Rn n → ℝ} {ψ : Rn n → Rn n} {x : Rn n}
    (hζ : DifferentiableAt ℝ ζ x) (hψ : DifferentiableAt ℝ ψ x) :
    divergence (fun y ↦ ζ y • ψ y) x = ζ x * divergence ψ x + fderiv ℝ ζ x (ψ x) := by
  have : Module.Free ℝ (Rn n) := Module.Free.of_divisionRing ℝ (Rn n)
  rw [divergence, fderiv_fun_smul hζ hψ, ContinuousLinearMap.toLinearMap_add, LinearMap.map_add,
    ContinuousLinearMap.toLinearMap_smul, LinearMap.map_smul, smul_eq_mul, divergence]
  congr 1
  exact LinearMap.trace_smulRight _ _

/-- `∫ div φ = 0` for `φ ∈ C¹_c` (copy of the private lemma in `GaussGreenPair/API.lean`). -/
private theorem integral_divergence_eq_zero' {φ : Rn n → Rn n} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) : ∫ x, divergence φ x = 0 := by
  have : ContinuousSMul ℝ (Rn n) := IsBoundedSMul.continuousSMul
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  have hdiff : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hcomp : ∀ i x, fderiv ℝ (fun y ↦ ⟪b i, φ y⟫) x = (innerSL ℝ (b i)).comp (fderiv ℝ φ x) :=
    fun i x ↦ ((innerSL ℝ (b i)).hasFDerivAt.comp x (hdiff x).hasFDerivAt).fderiv
  have hdiv : ∀ x, divergence φ x = ∑ i, fderiv ℝ (fun y ↦ ⟪b i, φ y⟫) x (b i) := by
    intro x
    rw [divergence, LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hcomp]
    rfl
  simp_rw [hdiv]
  have hgi : ∀ i, ContDiff ℝ 1 (fun y ↦ ⟪b i, φ y⟫) := fun i ↦ contDiff_const.inner ℝ hφ
  have hgc : ∀ i, HasCompactSupport (fun y ↦ ⟪b i, φ y⟫) := fun i ↦
    hφc.comp_left (inner_zero_right (b i))
  have hint : ∀ i, Integrable (fun x ↦ fderiv ℝ (fun y ↦ ⟪b i, φ y⟫) x (b i)) := fun i ↦
    (((hgi i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport
      (((hgc i).fderiv ℝ).comp_left (g := fun L : Rn n →L[ℝ] ℝ ↦ L (b i)) (by simp))
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (f := fun _ : Rn n ↦ (1 : ℝ)) (f' := fun _ ↦ 0) (g := fun y ↦ ⟪b i, φ y⟫)
    (g' := fun x ↦ fderiv ℝ (fun y ↦ ⟪b i, φ y⟫) x) (v := b i)
    (B := ContinuousLinearMap.mul ℝ ℝ) (by simp) (by simpa using hint i)
    (by simpa using (hgi i).continuous.integrable_of_hasCompactSupport (hgc i))
    (fun x _ ↦ hasFDerivAt_const _ _)
    (fun x _ ↦ ((hgi i).differentiable one_ne_zero x).hasFDerivAt)
  simpa using this

/-- The layer cutoff `g_k = H(-(k+1) ρ - 1)`, `H = Real.smoothTransition`: `= 1` on
`{ρ ≤ -2/(k+1)}`, `= 0` on `{ρ ≥ -1/(k+1)}`. -/
def layerCutoff (ρ : Rn n → ℝ) (k : ℕ) (x : Rn n) : ℝ :=
  Real.smoothTransition (-((k : ℝ) + 1) * ρ x - 1)

/-- The layer density `w_k = (k+1) H'(-(k+1) ρ - 1) |∇ρ|`, `H' = transitionKernel`, supported in
`{-2/(k+1) ≤ ρ ≤ -1/(k+1)}`. -/
def layerDensity (ρ : Rn n → ℝ) (k : ℕ) (x : Rn n) : ℝ :=
  ((k : ℝ) + 1) * transitionKernel (-((k : ℝ) + 1) * ρ x - 1) * ‖∇ ρ x‖

/-! ### Pointwise facts -/

section Pointwise

variable {ρ : Rn n → ℝ} {k : ℕ} {x : Rn n}

private theorem one_le_arg (hx : ρ x ≤ -2 / ((k : ℝ) + 1)) :
    1 ≤ -((k : ℝ) + 1) * ρ x - 1 := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  rw [le_div_iff₀ hk] at hx; linarith

private theorem arg_nonpos (hx : -1 / ((k : ℝ) + 1) ≤ ρ x) : -((k : ℝ) + 1) * ρ x - 1 ≤ 0 := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  rw [div_le_iff₀ hk] at hx; linarith

/-- `2/(k+1) ≤ δ` for `k` large. -/
theorem eventually_two_div_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, 2 / ((k : ℝ) + 1) ≤ δ := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / δ)
  filter_upwards [eventually_ge_atTop N] with k hk
  have hk' : (N : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_le_iff₀ hδ] at hN
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem layerCutoff_mem_Icc (ρ : Rn n → ℝ) (k : ℕ) (x : Rn n) :
    layerCutoff ρ k x ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem layerCutoff_eq_one (hx : ρ x ≤ -2 / ((k : ℝ) + 1)) : layerCutoff ρ k x = 1 :=
  Real.smoothTransition.one_of_one_le (one_le_arg hx)

theorem layerCutoff_eq_zero (hx : -1 / ((k : ℝ) + 1) ≤ ρ x) : layerCutoff ρ k x = 0 :=
  Real.smoothTransition.zero_of_nonpos (arg_nonpos hx)

/-- `g_k = 0` on `{ρ ≥ 0}`. -/
theorem layerCutoff_eq_zero_of_nonneg (hx : 0 ≤ ρ x) : layerCutoff ρ k x = 0 :=
  layerCutoff_eq_zero ((div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)).trans hx)

/-- At a point of `{ρ < 0}`, `g_k = 1` for `k` large. -/
theorem eventually_layerCutoff_eq_one (hx : ρ x < 0) :
    ∀ᶠ k in atTop, layerCutoff ρ k x = 1 := by
  filter_upwards [eventually_two_div_le (neg_pos.2 hx)] with k hk
  exact layerCutoff_eq_one (by rw [neg_div]; linarith)

theorem layerDensity_nonneg (ρ : Rn n → ℝ) (k : ℕ) (x : Rn n) : 0 ≤ layerDensity ρ k x :=
  mul_nonneg (mul_nonneg (by positivity) (transitionKernel_nonneg _)) (norm_nonneg _)

/-- `w_k` vanishes outside the layer `{-2/(k+1) ≤ ρ ≤ -1/(k+1)}`. -/
theorem layerDensity_eq_zero_of_notMem
    (hx : x ∉ {y | -2 / ((k : ℝ) + 1) ≤ ρ y ∧ ρ y ≤ -1 / ((k : ℝ) + 1)}) :
    layerDensity ρ k x = 0 := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  rw [layerDensity, transitionKernel_eq_zero_of_notMem, mul_zero, zero_mul]
  rintro ⟨h0, h1⟩
  refine hx ⟨?_, ?_⟩
  · rw [div_le_iff₀ hk]; linarith
  · rw [le_div_iff₀ hk]; linarith

theorem support_layerDensity_subset (ρ : Rn n → ℝ) (k : ℕ) :
    Function.support (layerDensity ρ k) ⊆
      {y | -2 / ((k : ℝ) + 1) ≤ ρ y ∧ ρ y ≤ -1 / ((k : ℝ) + 1)} :=
  fun _ hx ↦ by_contra fun h ↦ hx (layerDensity_eq_zero_of_notMem h)

/-- For `δ > 0` and `k` large, `w_k` is supported in `{-δ ≤ ρ < 0}`. -/
theorem eventually_support_layerDensity_subset {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, Function.support (layerDensity ρ k) ⊆ {y | -δ ≤ ρ y ∧ ρ y < 0} := by
  filter_upwards [eventually_two_div_le hδ] with k hk y hy
  obtain ⟨h1, h2⟩ := support_layerDensity_subset ρ k hy
  have : 0 < 1 / ((k : ℝ) + 1) := by positivity
  rw [neg_div] at h1 h2
  exact ⟨by linarith, by linarith⟩

end Pointwise

namespace IsC2DefiningFunction

variable {Ω : Set (Rn n)} {ρ : Rn n → ℝ} {k : ℕ}

/-! ### Regularity and supports -/

/-- `g_k` is `C²`. -/
theorem contDiff_layerCutoff (h : IsC2DefiningFunction Ω ρ) (k : ℕ) :
    ContDiff ℝ 2 (layerCutoff ρ k) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul h.contDiff).sub contDiff_const)

theorem continuous_layerCutoff (h : IsC2DefiningFunction Ω ρ) (k : ℕ) :
    Continuous (layerCutoff ρ k) :=
  (h.contDiff_layerCutoff k).continuous

/-- `Dg_k(x) v = -(k+1) H'(-(k+1) ρ(x) - 1) ⟨∇ρ(x), v⟩`. -/
theorem fderiv_layerCutoff_apply (h : IsC2DefiningFunction Ω ρ) (k : ℕ) (x v : Rn n) :
    fderiv ℝ (layerCutoff ρ k) x v =
      -((k : ℝ) + 1) * transitionKernel (-((k : ℝ) + 1) * ρ x - 1) * ⟪∇ ρ x, v⟫ := by
  have hin : HasFDerivAt (fun y ↦ -((k : ℝ) + 1) * ρ y - 1) ((-((k : ℝ) + 1)) • fderiv ℝ ρ x) x :=
    ((h.differentiable x).hasFDerivAt.const_mul _).sub_const 1
  have hd := (hasDerivAt_smoothTransition _).comp_hasFDerivAt x hin
  rw [show layerCutoff ρ k = Real.smoothTransition ∘ fun y ↦ -((k : ℝ) + 1) * ρ y - 1 from rfl,
    hd.fderiv]
  simp only [smul_apply, smul_eq_mul]
  rw [← InnerProductSpace.toDual_symm_apply]
  change _ = _ * ⟪(InnerProductSpace.toDual ℝ (Rn n)).symm (fderiv ℝ ρ x), v⟫
  rw [InnerProductSpace.toDual_symm_apply]
  ring

/-- `g_k` vanishes near every point outside `Ω`. -/
theorem layerCutoff_eventuallyEq_zero (h : IsC2DefiningFunction Ω ρ) (k : ℕ) {x : Rn n}
    (hx : x ∉ Ω) : layerCutoff ρ k =ᶠ[𝓝 x] 0 := by
  rw [h.eq_setOf, mem_ofPred_eq, not_lt] at hx
  have hlt : -1 / ((k : ℝ) + 1) < ρ x :=
    (div_neg_of_neg_of_pos (by norm_num) (by positivity)).trans_le hx
  filter_upwards [h.continuous.continuousAt.eventually (lt_mem_nhds hlt)] with y hy
  exact layerCutoff_eq_zero hy.le

/-- `g_k → 1_Ω` everywhere. -/
theorem tendsto_layerCutoff (h : IsC2DefiningFunction Ω ρ) (x : Rn n) :
    Tendsto (layerCutoff ρ · x) atTop (𝓝 (Ω.indicator 1 x)) := by
  by_cases hx : x ∈ Ω
  · rw [indicator_of_mem hx, Pi.one_apply]
    rw [h.eq_setOf] at hx
    exact tendsto_const_nhds.congr'
      ((eventually_layerCutoff_eq_one hx).mono fun _ hk ↦ hk.symm)
  · rw [indicator_of_notMem hx]
    rw [h.eq_setOf, mem_ofPred_eq, not_lt] at hx
    simp only [layerCutoff_eq_zero_of_nonneg hx, tendsto_const_nhds]

theorem continuous_layerDensity (h : IsC2DefiningFunction Ω ρ) (k : ℕ) :
    Continuous (layerDensity ρ k) :=
  (continuous_const.mul (continuous_transitionKernel.comp
    ((continuous_const.mul h.continuous).sub continuous_const))).mul h.continuous_gradient.norm

/-- `w_k` is supported in the closed layer `{-2/(k+1) ≤ ρ ≤ -1/(k+1)}`. -/
theorem tsupport_layerDensity_subset (h : IsC2DefiningFunction Ω ρ) (k : ℕ) :
    tsupport (layerDensity ρ k) ⊆ {y | -2 / ((k : ℝ) + 1) ≤ ρ y ∧ ρ y ≤ -1 / ((k : ℝ) + 1)} :=
  closure_minimal (support_layerDensity_subset ρ k)
    ((isClosed_le continuous_const h.continuous).inter (isClosed_le h.continuous continuous_const))

/-- `w_k` is supported in `Ω`. -/
theorem tsupport_layerDensity_subset_domain (h : IsC2DefiningFunction Ω ρ) (k : ℕ) :
    tsupport (layerDensity ρ k) ⊆ Ω := fun y hy ↦ by
  have := (h.tsupport_layerDensity_subset k hy).2
  have : 0 < 1 / ((k : ℝ) + 1) := by positivity
  rw [h.eq_setOf, mem_ofPred_eq]
  rw [neg_div] at *
  linarith

/-- Sublevel sets `{ρ ≤ c}`, `c ≤ 0`, of a bounded domain are compact. -/
theorem isCompact_setOf_le (h : IsC2DefiningFunction Ω ρ) (hb : Bornology.IsBounded Ω) {c : ℝ}
    (hc : c ≤ 0) : IsCompact {x | ρ x ≤ c} :=
  (h.isCompact_closure hb).of_isClosed_subset (isClosed_le h.continuous continuous_const)
    fun x hx ↦ by rw [h.closure_eq]; exact (show ρ x ≤ c from hx).trans hc

private theorem neg_one_div_nonpos (k : ℕ) : -1 / ((k : ℝ) + 1) ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)

theorem hasCompactSupport_layerDensity (h : IsC2DefiningFunction Ω ρ)
    (hb : Bornology.IsBounded Ω) (k : ℕ) : HasCompactSupport (layerDensity ρ k) :=
  HasCompactSupport.of_support_subset_isCompact (h.isCompact_setOf_le hb (neg_one_div_nonpos k))
    fun _ hy ↦ (support_layerDensity_subset ρ k hy).2

/-- `w_k f` is integrable for continuous `f`. -/
theorem integrable_layerDensity_mul (h : IsC2DefiningFunction Ω ρ) (hb : Bornology.IsBounded Ω)
    (k : ℕ) {f : Rn n → ℝ} (hf : Continuous f) : Integrable fun x ↦ layerDensity ρ k x * f x :=
  ((h.continuous_layerDensity k).mul hf).integrable_of_hasCompactSupport
    ((h.hasCompactSupport_layerDensity hb k).mul_right)

theorem integrable_layerDensity (h : IsC2DefiningFunction Ω ρ) (hb : Bornology.IsBounded Ω)
    (k : ℕ) : Integrable (layerDensity ρ k) := by
  simpa using h.integrable_layerDensity_mul hb k continuous_const (f := fun _ ↦ (1 : ℝ))

/-! ### The truncated fields `g_k F` -/

variable {F : Rn n → Rn n}

/-- `g_k F` is `C¹` on `ℝⁿ` for `F ∈ C¹(Ω)`. -/
theorem contDiff_layerCutoff_smul (h : IsC2DefiningFunction Ω ρ) (hF : ContDiffOn ℝ 1 F Ω)
    (k : ℕ) : ContDiff ℝ 1 (fun x ↦ layerCutoff ρ k x • F x) := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  by_cases hx : x ∈ Ω
  · exact ((h.contDiff_layerCutoff k).of_le (by norm_num)).contDiffAt.smul
      (hF.contDiffAt (h.isOpen.mem_nhds hx))
  · refine contDiffAt_const (c := (0 : Rn n)).congr_of_eventuallyEq ?_
    filter_upwards [h.layerCutoff_eventuallyEq_zero k hx] with y hy
    simp [hy]

/-- `g_k F` has compact support for bounded `Ω`. -/
theorem hasCompactSupport_layerCutoff_smul (h : IsC2DefiningFunction Ω ρ)
    (hb : Bornology.IsBounded Ω) (F : Rn n → Rn n) (k : ℕ) :
    HasCompactSupport (fun x ↦ layerCutoff ρ k x • F x) :=
  HasCompactSupport.of_support_subset_isCompact (h.isCompact_setOf_le hb (neg_one_div_nonpos k))
    fun y hy ↦ by
      by_contra hc
      exact hy (by simp [layerCutoff_eq_zero (not_le.1 hc).le])

/-- `div F` is continuous on `Ω` for `F ∈ C¹(Ω)`. -/
theorem continuousOn_divergence (h : IsC2DefiningFunction Ω ρ) (hF : ContDiffOn ℝ 1 F Ω) :
    ContinuousOn (divergence F) Ω :=
  continuous_trace_clm.comp_continuousOn (hF.continuousOn_fderiv_of_isOpen h.isOpen le_rfl)

/-- The product rule `div(g_k F) = g_k div F - w_k ⟨F, ν⟩`, everywhere. -/
theorem divergence_layerCutoff_smul (h : IsC2DefiningFunction Ω ρ) (hF : ContDiffOn ℝ 1 F Ω)
    (k : ℕ) (x : Rn n) :
    divergence (fun y ↦ layerCutoff ρ k y • F y) x =
      layerCutoff ρ k x * divergence F x - layerDensity ρ k x * ⟪F x, unitNormal ρ x⟫ := by
  by_cases hx : x ∈ Ω
  · rw [divergence_smul' ((h.contDiff_layerCutoff k).differentiable (by norm_num) x)
      ((hF.differentiableOn one_ne_zero).differentiableAt (h.isOpen.mem_nhds hx)),
      h.fderiv_layerCutoff_apply, inner_gradient_eq, layerDensity, real_inner_comm]
    ring
  · have h0 := h.layerCutoff_eventuallyEq_zero k hx
    have hG : (fun y ↦ layerCutoff ρ k y • F y) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [h0] with y hy
      simp [hy]
    have hw : layerDensity ρ k x = 0 := by
      refine layerDensity_eq_zero_of_notMem fun hm ↦ hx ?_
      rw [h.eq_setOf, mem_ofPred_eq]
      have := hm.2
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      rw [neg_div] at *
      linarith
    rw [divergence, hG.fderiv_eq, h0.eq_of_nhds, hw]
    simp

/-- `g_k div F` is continuous with compact support (`F ∈ C¹(Ω)`). -/
theorem integrable_layerCutoff_mul_divergence (h : IsC2DefiningFunction Ω ρ)
    (hb : Bornology.IsBounded Ω) (hF : ContDiffOn ℝ 1 F Ω) (k : ℕ) :
    Integrable fun x ↦ layerCutoff ρ k x * divergence F x := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · refine continuous_iff_continuousAt.2 fun x ↦ ?_
    by_cases hx : x ∈ Ω
    · exact (h.continuous_layerCutoff k).continuousAt.mul
        ((h.continuousOn_divergence hF).continuousAt (h.isOpen.mem_nhds hx))
    · refine continuousAt_const (y := (0 : ℝ)).congr ?_
      filter_upwards [h.layerCutoff_eventuallyEq_zero k hx] with y hy
      simp [hy]
  · exact (HasCompactSupport.of_support_subset_isCompact
      (h.isCompact_setOf_le hb (neg_one_div_nonpos k)) fun y hy ↦ by
        by_contra hc
        exact hy (by simp [layerCutoff_eq_zero (not_le.1 hc).le])).mul_right

/-- `w_k ⟨F, ν⟩` is integrable for `F ∈ C¹(Ω)`. -/
theorem integrable_layerDensity_mul_inner (h : IsC2DefiningFunction Ω ρ)
    (hb : Bornology.IsBounded Ω) (hF : ContDiffOn ℝ 1 F Ω) (k : ℕ) :
    Integrable fun x ↦ layerDensity ρ k x * ⟪F x, unitNormal ρ x⟫ := by
  have hd : Integrable (divergence fun y ↦ layerCutoff ρ k y • F y) :=
    (continuous_divergence (h.contDiff_layerCutoff_smul hF k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (h.hasCompactSupport_layerCutoff_smul hb F k)
        (subset_tsupport _ |>.trans (tsupport_divergence_subset _)))
  refine ((h.integrable_layerCutoff_mul_divergence hb hF k).sub hd).congr
    (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.sub_apply, h.divergence_layerCutoff_smul hF k x]
  ring

/-- **Identity (A).** For `F ∈ C¹(Ω)`, `∫_Ω g_k div F = ∫ w_k ⟨F, ν⟩`. -/
theorem setIntegral_layerCutoff_mul_divergence (h : IsC2DefiningFunction Ω ρ)
    (hb : Bornology.IsBounded Ω) (hF : ContDiffOn ℝ 1 F Ω) (k : ℕ) :
    ∫ x in Ω, layerCutoff ρ k x * divergence F x =
      ∫ x, layerDensity ρ k x * ⟪F x, unitNormal ρ x⟫ := by
  have h0 : ∫ x, divergence (fun y ↦ layerCutoff ρ k y • F y) x = 0 :=
    integral_divergence_eq_zero' (h.contDiff_layerCutoff_smul hF k)
      (h.hasCompactSupport_layerCutoff_smul hb F k)
  have hP := h.integrable_layerCutoff_mul_divergence hb hF k
  have hQ := h.integrable_layerDensity_mul_inner hb hF k
  simp only [h.divergence_layerCutoff_smul hF k] at h0
  rw [integral_sub hP hQ, sub_eq_zero] at h0
  rw [← h0, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
  simp [(h.layerCutoff_eventuallyEq_zero k hx).eq_of_nhds]

/-- `∫ w_k ⟨F, ν⟩ → ∫_Ω div F` for `F ∈ C¹(Ω)` with `div F ∈ L¹(Ω)`. -/
theorem tendsto_integral_layerDensity_inner (h : IsC2DefiningFunction Ω ρ)
    (hb : Bornology.IsBounded Ω) (hF : ContDiffOn ℝ 1 F Ω) (hdiv : IntegrableOn (divergence F) Ω) :
    Tendsto (fun k ↦ ∫ x, layerDensity ρ k x * ⟪F x, unitNormal ρ x⟫) atTop
      (𝓝 (∫ x in Ω, divergence F x)) := by
  simp only [← h.setIntegral_layerCutoff_mul_divergence hb hF]
  refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖divergence F x‖)
    (fun k ↦ (h.continuous_layerCutoff k).aestronglyMeasurable.mul hdiv.aestronglyMeasurable)
    hdiv.norm (fun k ↦ Eventually.of_forall fun x ↦ ?_) ?_
  · rw [norm_mul]
    obtain ⟨h0, h1⟩ := layerCutoff_mem_Icc ρ k x
    exact mul_le_of_le_one_left (norm_nonneg _) (by rwa [Real.norm_of_nonneg h0])
  · refine (ae_restrict_iff' h.measurableSet).2 (Eventually.of_forall fun x hx ↦ ?_)
    have hx' : ρ x < 0 := by rw [h.eq_setOf] at hx; exact hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_layerCutoff_eq_one hx'] with k hk
    rw [hk, one_mul]

end IsC2DefiningFunction

/-! ### The normal cutoff and the mass bound -/

/-- For a cutoff `ψ₀ = 1` on an open `W` where `∇ρ ≠ 0`, with a layer `{-δ ≤ ρ ≤ 0} ⊆ W`, and `k`
large: `w_k ⟨f ψ₀ ν, ν⟩ = w_k f` everywhere. -/
theorem eventually_layerDensity_mul_inner {ρ : Rn n → ℝ} {ψ₀ : Rn n → ℝ} {W : Set (Rn n)}
    {δ : ℝ} (hδ : 0 < δ) (hW : ∀ x ∈ W, ψ₀ x = 1 ∧ ∇ ρ x ≠ 0)
    (hδW : ∀ x, -δ ≤ ρ x → ρ x ≤ 0 → x ∈ W) :
    ∀ᶠ k in atTop, ∀ (f : Rn n → ℝ) (x : Rn n),
      layerDensity ρ k x * ⟪f x • ψ₀ x • unitNormal ρ x, unitNormal ρ x⟫ =
        layerDensity ρ k x * f x := by
  filter_upwards [eventually_support_layerDensity_subset (ρ := ρ) hδ] with k hk f x
  by_cases hx : layerDensity ρ k x = 0
  · simp [hx]
  obtain ⟨h1, h2⟩ := hk hx
  obtain ⟨hψ, hg⟩ := hW x (hδW x h1 h2.le)
  rw [hψ, one_smul, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitNormal ρ hg]
  ring

namespace IsC2DefiningFunction

variable {Ω : Set (Rn n)} {ρ : Rn n → ℝ}

/-- **Mass bound (Step B).** `∫ w_k ≤ M` for `k` large (bounded `Ω`). -/
theorem exists_integral_layerDensity_le (h : IsC2DefiningFunction Ω ρ)
    (hb : Bornology.IsBounded Ω) : ∃ M k₀, ∀ k ≥ k₀, ∫ x, layerDensity ρ k x ≤ M := by
  obtain ⟨ψ₀, W, δ, -, hψc, -, -, -, hW, hδ, hδW, hF, -⟩ := h.exists_normal_cutoff hb
  set F := fun x ↦ ψ₀ x • unitNormal ρ x
  have hdc : HasCompactSupport (divergence F) :=
    HasCompactSupport.of_support_subset_isCompact (hψc.smul_right (f' := unitNormal ρ))
      (subset_tsupport _ |>.trans (tsupport_divergence_subset _))
  have hdi : Integrable (divergence F) :=
    (continuous_divergence hF).integrable_of_hasCompactSupport hdc
  obtain ⟨k₀, hk₀⟩ := (eventually_layerDensity_mul_inner hδ hW hδW).exists_forall_of_atTop
  refine ⟨∫ x, ‖divergence F x‖, k₀, fun k hk ↦ ?_⟩
  have hA := h.setIntegral_layerCutoff_mul_divergence hb hF.contDiffOn k
  have hw : (fun x ↦ layerDensity ρ k x * ⟪F x, unitNormal ρ x⟫) = layerDensity ρ k := by
    funext x
    simpa [F] using hk₀ k hk (fun _ ↦ 1) x
  rw [hw] at hA
  rw [← hA]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hdi.norm.integrableOn
    (Eventually.of_forall fun x ↦ ?_)).trans
    (setIntegral_le_integral hdi.norm (Eventually.of_forall fun _ ↦ norm_nonneg _))
  rw [norm_mul]
  obtain ⟨h0, h1⟩ := layerCutoff_mem_Icc ρ k x
  exact mul_le_of_le_one_left (norm_nonneg _) (by rwa [Real.norm_of_nonneg h0])

end IsC2DefiningFunction

end GMTFoundations
