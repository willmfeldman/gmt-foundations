/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Domain.Smoothing
public import GMTFoundations.Domain.EssentialBoundary
public import GMTFoundations.Perimeter.Structure
public import GMTFoundations.Perimeter.GaussGreenPair.WeightedTV
public import GMTFoundations.Statements.Domain
import GMTFoundations.BV.TotalVariation
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The Gauss–Green pair of a bounded `C²` domain

Let `ρ` be a `C²` defining function of a bounded `Ω = {ρ < 0}`, `ν = ∇ρ/|∇ρ|` (`unitNormal`),
`σ = ℋ^{n-1}⌊∂Ω` and `w_k = layerDensity ρ k`. Identity (A) (`Domain/Smoothing.lean`) gives
`∫_Ω div φ = lim ∫ w_k ⟨φ, ν⟩` for `φ ∈ C¹_c`, and the mass bound `∫ w_k ≤ M`.

* **Step C.** `|∫_Ω div φ| ≤ M sup|φ|`, so `Ω` has a Gauss–Green pair `(μ, ν')` on `ℝⁿ` with
  `μ(ℝⁿ) ≤ M`; by the structure theorem and `∂ᵉΩ = ∂Ω` (`Domain/EssentialBoundary.lean`),
  `μ = σ`.
* **Step E.** Test the pair against `ψ₀ ν` (normal cutoff `ψ₀`, `= 1` near `∂Ω`): `∫ w_k → L =
  ∫ ⟨ν, ν'⟩ dσ`, and `∫_Ω div φ ≤ L` for `|φ| ≤ 1`. Hence `σ(ℝⁿ) ≤ L`, so `⟨ν, ν'⟩ = 1` and
  `ν' = ν` `σ`-a.e.

## Main results

* `IsC2DefiningFunction.abs_setIntegral_divergence_le`: `|∫_Ω div φ| ≤ M sup|φ|` on `C¹_c`.
* `IsC2DefiningFunction.exists_isGaussGreenPair`: a Gauss–Green pair on `ℝⁿ` of finite mass.
* `IsC2DefiningFunction.eq_hausdorffN_restrict_frontier`: every pair has measure `σ`.
* `IsC2DefiningFunction.hausdorffN_frontier_lt_top`: `ℋ^{n-1}(∂Ω) < ∞`.
* `IsC2DefiningFunction.ae_eq_unitNormal`: every pair has normal `ν`, `σ`-a.e.
* `IsC2DefiningFunction.isGaussGreenPair_hausdorffN_frontier`: `(σ, ν)` is a Gauss–Green pair.
* `c2DomainGaussGreen : C2DomainGaussGreenStatement n`.
* `IsC2DefiningFunction.integral_divergence_eq_of_contDiff`: `∫_Ω div φ = ∫_{∂Ω} ⟨φ, ν⟩ dℋ^{n-1}`
  for every `C¹` field `φ` on `ℝⁿ`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff Gradient RealInnerProductSpace ENNReal

@[expose] public noncomputable section

namespace GMTFoundations

variable {n : ℕ}

/-- `div φ` is integrable for `φ ∈ C¹_c`. -/
theorem integrable_divergence_of_contDiff {φ : Rn n → Rn n} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) : Integrable (divergence φ) :=
  (continuous_divergence hφ).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hφc
      (subset_tsupport _ |>.trans (tsupport_divergence_subset _)))

/-- `|⟨v, ν⟩| ≤ |v|`. -/
theorem abs_inner_unitNormal_le (ρ : Rn n → ℝ) (v x : Rn n) : |⟪v, unitNormal ρ x⟫| ≤ ‖v‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
    (norm_unitNormal_le ρ x))

namespace IsC2DefiningFunction

variable {Ω : Set (Rn n)} {ρ : Rn n → ℝ}

/-- `∫ w_k ⟨φ, ν⟩ → ∫_Ω div φ` for `φ ∈ C¹_c`. -/
theorem tendsto_integral_layerDensity_inner_of_contDiff (h : IsC2DefiningFunction Ω ρ)
    (hb : Bornology.IsBounded Ω) {φ : Rn n → Rn n} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) :
    Tendsto (fun k ↦ ∫ x, layerDensity ρ k x * ⟪φ x, unitNormal ρ x⟫) atTop
      (𝓝 (∫ x in Ω, divergence φ x)) :=
  h.tendsto_integral_layerDensity_inner hb hφ.contDiffOn
    (integrable_divergence_of_contDiff hφ hφc).integrableOn

/-! ### Step C: finite perimeter -/

/-- `|∫_Ω div φ| ≤ M sup|φ|` for `φ ∈ C¹_c`, with `M` from the mass bound. -/
theorem abs_setIntegral_divergence_le (h : IsC2DefiningFunction Ω ρ)
    (hb : Bornology.IsBounded Ω) :
    ∃ M, ∀ φ : Rn n → Rn n, ContDiff ℝ 1 φ → HasCompactSupport φ →
      |∫ x in Ω, divergence φ x| ≤ M * ⨆ x, ‖φ x‖ := by
  obtain ⟨M, k₀, hM⟩ := h.exists_integral_layerDensity_le hb
  refine ⟨M, fun φ hφ hφc ↦ ?_⟩
  set S := ⨆ x, ‖φ x‖
  have hS : ∀ x, ‖φ x‖ ≤ S := fun x ↦
    le_ciSup (hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hφc.norm) x
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0)
  refine le_of_tendsto (h.tendsto_integral_layerDensity_inner_of_contDiff hb hφ hφc).abs
    (eventually_atTop.2 ⟨k₀, fun k hk ↦ ?_⟩)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((h.integrable_layerDensity hb k).mul_const S)
    (Eventually.of_forall fun x ↦ ?_)).trans ?_
  · rw [norm_mul, Real.norm_of_nonneg (layerDensity_nonneg ρ k x), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((abs_inner_unitNormal_le ρ _ x).trans (hS x))
      (layerDensity_nonneg ρ k x)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hM k hk) hS0

/-- **Step C.** A bounded `C²` domain has a Gauss–Green pair on `ℝⁿ` of finite mass. -/
theorem exists_isGaussGreenPair (hn : 2 ≤ n) (h : IsC2DefiningFunction Ω ρ)
    (hb : Bornology.IsBounded Ω) :
    ∃ μ ν', IsGaussGreenPair univ Ω μ ν' ∧ μ univ < ⊤ := by
  obtain ⟨M, hM⟩ := h.abs_setIntegral_divergence_le hb
  obtain ⟨μ, ν', hp, hμ⟩ := exists_isGaussGreenPair_of_integral_divergence_le hn isOpen_univ
    h.measurableSet M fun φ hφ ↦ hM φ (hφ.1.of_le (by simp)) hφ.2.1
  exact ⟨μ, ν', hp, hμ.trans_lt ENNReal.ofReal_lt_top⟩

/-- The measure of every Gauss–Green pair of `Ω` on `ℝⁿ` is `ℋ^{n-1}⌊∂Ω` (structure theorem and
`∂ᵉΩ = ∂Ω`). -/
theorem eq_hausdorffN_restrict_frontier (hn : 2 ≤ n) (h : IsC2DefiningFunction Ω ρ)
    {μ : Measure (Rn n)} {ν' : Rn n → Rn n} (hp : IsGaussGreenPair univ Ω μ ν') :
    μ = (hausdorffN n (n - 1)).restrict (frontier Ω) := by
  rw [IsGaussGreenPair.eq_hausdorffN_restrict hn isOpen_univ h.measurableSet hp, univ_inter,
    h.essentialBoundary_eq]

/-- **Part (i).** `ℋ^{n-1}(∂Ω) < ∞` for a bounded `C²` domain. -/
theorem hausdorffN_frontier_lt_top (hn : 2 ≤ n) (h : IsC2DefiningFunction Ω ρ)
    (hb : Bornology.IsBounded Ω) : hausdorffN n (n - 1) (frontier Ω) < ⊤ := by
  obtain ⟨μ, ν', hp, hμ⟩ := h.exists_isGaussGreenPair hn hb
  rwa [h.eq_hausdorffN_restrict_frontier hn hp, Measure.restrict_apply_univ] at hμ

/-! ### Step E: the normal -/

/-- **Step E.** The normal of every Gauss–Green pair of `Ω` on `ℝⁿ` is `ν = ∇ρ/|∇ρ|` a.e. -/
theorem ae_eq_unitNormal (hn : 2 ≤ n) (h : IsC2DefiningFunction Ω ρ)
    (hb : Bornology.IsBounded Ω) {μ : Measure (Rn n)} {ν' : Rn n → Rn n}
    (hp : IsGaussGreenPair univ Ω μ ν') : ν' =ᵐ[μ] unitNormal ρ := by
  have hμ := h.eq_hausdorffN_restrict_frontier hn hp
  subst hμ
  set σ := (hausdorffN n (n - 1)).restrict (frontier Ω)
  have : IsFiniteMeasure σ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact h.hausdorffN_frontier_lt_top hn hb⟩
  obtain ⟨ψ₀, W, δ, -, hψc, -, -, hfW, hW, hδ, hδW, hF, -⟩ := h.exists_normal_cutoff hb
  set F := fun x ↦ ψ₀ x • unitNormal ρ x
  have hFc : HasCompactSupport F := hψc.smul_right
  have hL := hp.integral_divergence_of_contDiff isOpen_univ hF hFc (subset_univ _)
  have hlimF := h.tendsto_integral_layerDensity_inner_of_contDiff hb hF hFc
  obtain ⟨k₀, hk₀⟩ := (eventually_layerDensity_mul_inner hδ hW hδW).exists_forall_of_atTop
  have hwF : ∀ k ≥ k₀, ∫ x, layerDensity ρ k x * ⟪F x, unitNormal ρ x⟫ =
      ∫ x, layerDensity ρ k x := fun k hk ↦
    integral_congr_ae (Eventually.of_forall fun x ↦ by simpa [F] using hk₀ k hk (fun _ ↦ 1) x)
  -- `L = ∫_Ω div F ≥ 0` and `∫_Ω div φ ≤ L` for smooth `|φ| ≤ 1`
  have hL0 : 0 ≤ ∫ x in Ω, divergence F x :=
    ge_of_tendsto hlimF (eventually_atTop.2 ⟨k₀, fun k hk ↦ by
      rw [hwF k hk]; exact integral_nonneg (layerDensity_nonneg ρ k)⟩)
  have h2 : ∀ φ, IsSmoothTestField univ φ → (∀ x, ‖φ x‖ ≤ 1) →
      ∫ x in Ω, divergence φ x ≤ ∫ x in Ω, divergence F x := by
    intro φ hφ hφ1
    have hφ' : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
    refine le_of_tendsto_of_tendsto
      (h.tendsto_integral_layerDensity_inner_of_contDiff hb hφ' hφ.2.1) hlimF
      (eventually_atTop.2 ⟨k₀, fun k hk ↦ ?_⟩)
    dsimp only
    rw [hwF k hk]
    refine integral_mono (h.integrable_layerDensity_mul_inner hb hφ'.contDiffOn k)
      (h.integrable_layerDensity hb k) fun x ↦ ?_
    exact mul_le_of_le_one_right (layerDensity_nonneg ρ k x)
      ((le_abs_self _).trans ((abs_inner_unitNormal_le ρ _ x).trans (hφ1 x)))
  have hσle : σ univ ≤ ENNReal.ofReal (∫ x in Ω, divergence F x) :=
    (hp.measure_le_iSup isOpen_univ subset_rfl).trans
      (iSup₂_le fun φ hφ ↦ iSup_le fun hφ1 ↦ ENNReal.ofReal_le_ofReal (h2 φ hφ hφ1))
  have hσreal : σ.real univ ≤ ∫ x in Ω, divergence F x :=
    ENNReal.toReal_le_of_le_ofReal hL0 hσle
  -- `σ`-a.e. on `∂Ω`, `⟨F, ν'⟩ = ⟨ν, ν'⟩ ≤ 1`
  have hfr : ∀ᵐ x ∂σ, x ∈ frontier Ω := ae_restrict_mem isClosed_frontier.measurableSet
  set g := fun x ↦ ⟪unitNormal ρ x, ν' x⟫
  have hFg : (fun x ↦ ⟪F x, ν' x⟫) =ᵐ[σ] g := by
    filter_upwards [hfr] with x hx
    simp [F, g, (hW x (hfW hx)).1]
  have hg1 : ∀ᵐ x ∂σ, g x ≤ 1 := by
    filter_upwards [hp.norm_normal] with x hx
    refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    rw [hx, mul_one]
    exact norm_unitNormal_le ρ x
  have hgi : Integrable g σ := by
    refine Integrable.of_bound
      ((measurable_unitNormal ρ).inner hp.measurable_normal).aestronglyMeasurable 1 ?_
    filter_upwards [hp.norm_normal] with x hx
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hx, mul_one]
    exact norm_unitNormal_le ρ x
  have hnn : 0 ≤ᵐ[σ] fun x ↦ 1 - g x := by
    filter_upwards [hg1] with x hx
    simp only [Pi.zero_apply]
    linarith
  have hint : ∫ x, (1 - g x) ∂σ = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hnn)
    rw [integral_sub (integrable_const 1) hgi, integral_const, smul_eq_mul, mul_one,
      ← integral_congr_ae hFg, ← hL]
    linarith
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hnn ((integrable_const 1).sub hgi)).1 hint
  filter_upwards [hzero, hfr, hp.norm_normal] with x hx hxf hx1
  have : g x = 1 := by simp only [Pi.zero_apply] at hx; linarith
  exact ((inner_eq_one_iff_of_norm_eq_one (h.norm_unitNormal_of_mem_frontier hxf) hx1).1
    this).symm

/-- **`(ℋ^{n-1}⌊∂Ω, ν)` is a Gauss–Green pair** of a bounded `C²` domain on `ℝⁿ`. -/
theorem isGaussGreenPair_hausdorffN_frontier (hn : 2 ≤ n) (h : IsC2DefiningFunction Ω ρ)
    (hb : Bornology.IsBounded Ω) :
    IsGaussGreenPair univ Ω ((hausdorffN n (n - 1)).restrict (frontier Ω)) (unitNormal ρ) := by
  obtain ⟨μ, ν', hp, -⟩ := h.exists_isGaussGreenPair hn hb
  have hae := h.ae_eq_unitNormal hn hb hp
  have hμ := h.eq_hausdorffN_restrict_frontier hn hp
  subst hμ
  exact
    { measure_compl := by rw [compl_univ, measure_empty]
      lt_top_of_isCompact := hp.lt_top_of_isCompact
      measurable_normal := measurable_unitNormal ρ
      norm_normal := by
        filter_upwards [hp.norm_normal, hae] with x h1 h2
        rwa [← h2]
      integral_divergence := fun φ hφ ↦ by
        rw [hp.integral_divergence φ hφ]
        exact integral_congr_ae (by filter_upwards [hae] with x hx; rw [hx]) }

/-- **Divergence theorem for globally `C¹` fields.** `∫_Ω div φ = ∫_{∂Ω} ⟨φ, ν⟩ dℋ^{n-1}` for
every `C¹` field `φ` on `ℝⁿ` (no support condition: cut `φ` off outside a neighbourhood of
`Ω̄`). -/
theorem integral_divergence_eq_of_contDiff (hn : 2 ≤ n) (h : IsC2DefiningFunction Ω ρ)
    (hb : Bornology.IsBounded Ω) {φ : Rn n → Rn n} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in Ω, divergence φ x =
      ∫ x in frontier Ω, ⟪φ x, unitNormal ρ x⟫ ∂hausdorffN n (n - 1) := by
  obtain ⟨χ, hχ, hχc, -, -, hχ1⟩ :=
    exists_smooth_cutoff (h.isCompact_closure hb) isOpen_univ (subset_univ _)
  set ψ := fun x ↦ χ x • φ x
  have hψ : ContDiff ℝ 1 ψ := (hχ.of_le (by simp)).smul hφ
  have key := (h.isGaussGreenPair_hausdorffN_frontier hn hb).integral_divergence_of_contDiff
    isOpen_univ hψ hχc.smul_right (subset_univ _)
  have hL : ∫ x in Ω, divergence ψ x = ∫ x in Ω, divergence φ x := by
    refine setIntegral_congr_fun h.measurableSet fun x hx ↦ ?_
    have hev : ψ =ᶠ[𝓝 x] φ := by
      filter_upwards [h.isOpen.mem_nhds hx] with y hy
      simp [ψ, hχ1 y (subset_closure hy)]
    simp only [divergence, hev.fderiv_eq]
  have hR : ∫ x in frontier Ω, ⟪ψ x, unitNormal ρ x⟫ ∂hausdorffN n (n - 1) =
      ∫ x in frontier Ω, ⟪φ x, unitNormal ρ x⟫ ∂hausdorffN n (n - 1) :=
    setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ by
      simp [ψ, hχ1 x (frontier_subset_closure hx)]
  rw [← hL, key, hR]

end IsC2DefiningFunction

/-- **The Gauss–Green pair of a bounded `C²` domain** (`C2DomainGaussGreenStatement`). -/
theorem c2DomainGaussGreen : C2DomainGaussGreenStatement n := fun hn _ _ h hb ↦
  ⟨h.hausdorffN_frontier_lt_top hn hb, h.isGaussGreenPair_hausdorffN_frontier hn hb⟩

end GMTFoundations
