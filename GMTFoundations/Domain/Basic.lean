/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Defs.Domain
public import GMTFoundations.Sobolev.Cutoff
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Basic API for `C²` defining functions

Let `ρ` be a `C²` defining function of `Ω = {ρ < 0}` (`IsC2DefiningFunction`) and
`ν = ∇ρ/|∇ρ|` (`unitNormal`).

## Main results

* `IsC2DefiningFunction.isOpen`, `measurableSet`, `frontier_eq` (`∂Ω = {ρ = 0}`), `closure_eq`
  (`Ω̄ = {ρ ≤ 0}`); for bounded `Ω`: `isCompact_closure`, `isCompact_frontier`.
* `IsC2DefiningFunction.contDiff_gradient`: `∇ρ` is `C¹`; `continuous_gradient`,
  `isOpen_gradient_ne_zero`.
* `IsC2DefiningFunction.contDiffOn_unitNormal`: `ν` is `C¹` on `{∇ρ ≠ 0}`;
  `contDiff_smul_unitNormal`: `ψ ν` is `C¹` for `C¹` scalars `ψ` supported in `{∇ρ ≠ 0}`.
* `norm_unitNormal`, `norm_unitNormal_le`, `measurable_unitNormal`, `norm_smul_unitNormal`,
  `inner_gradient_eq` (`⟨∇ρ, v⟩ = |∇ρ| ⟨ν, v⟩` everywhere).
* `IsC2DefiningFunction.exists_layer_subset`: a layer `{-δ ≤ ρ ≤ 0}` lies in any open `W ⊇ ∂Ω`.
* `IsC2DefiningFunction.exists_normal_cutoff`: a smooth cutoff `ψ₀`, `= 1` on an open `W ⊇ ∂Ω`
  where `∇ρ ≠ 0`, with a layer `{-δ ≤ ρ ≤ 0} ⊆ W` and `ψ₀ ν ∈ C¹`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff Gradient RealInnerProductSpace

@[expose] public noncomputable section

namespace GMTFoundations

variable {n : ℕ}

/-! ### The unit normal: pointwise facts -/

/-- `ν = ∇ρ/|∇ρ|` is a unit vector wherever `∇ρ ≠ 0`. -/
theorem norm_unitNormal (ρ : Rn n → ℝ) {x : Rn n} (hx : ∇ ρ x ≠ 0) : ‖unitNormal ρ x‖ = 1 := by
  rw [unitNormal, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

/-- `‖ν‖ ≤ 1` everywhere. -/
theorem norm_unitNormal_le (ρ : Rn n → ℝ) (x : Rn n) : ‖unitNormal ρ x‖ ≤ 1 := by
  rcases eq_or_ne (∇ ρ x) 0 with h | h
  · simp [unitNormal, h]
  · exact (norm_unitNormal ρ h).le

/-- `|∇ρ| ν = ∇ρ` everywhere (both sides vanish where `∇ρ = 0`). -/
theorem norm_smul_unitNormal (ρ : Rn n → ℝ) (x : Rn n) : ‖∇ ρ x‖ • unitNormal ρ x = ∇ ρ x := by
  rcases eq_or_ne (∇ ρ x) 0 with h | h
  · simp [h]
  · rw [unitNormal, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]

/-- `⟨∇ρ, v⟩ = |∇ρ| ⟨ν, v⟩` everywhere. -/
theorem inner_gradient_eq (ρ : Rn n → ℝ) (x v : Rn n) :
    ⟪∇ ρ x, v⟫ = ‖∇ ρ x‖ * ⟪unitNormal ρ x, v⟫ := by
  conv_lhs => rw [← norm_smul_unitNormal ρ x]
  rw [real_inner_smul_left]

/-- `ν` is measurable (for any `ρ`). (The measurability of `∇ρ` is inlined: the lemma
`measurable_gradient` lives in `Sobolev/Lipschitz.lean`, which this file does not import.) -/
theorem measurable_unitNormal (ρ : Rn n → ℝ) : Measurable (unitNormal ρ) := by
  have h : Measurable (∇ ρ) :=
    (InnerProductSpace.toDual ℝ (Rn n)).symm.continuous.measurable.comp (measurable_fderiv ℝ ρ)
  exact h.norm.inv.smul h

namespace IsC2DefiningFunction

variable {Ω : Set (Rn n)} {ρ : Rn n → ℝ}

/-! ### Topology of `Ω` -/

/-- `ρ` is continuous. -/
theorem continuous (h : IsC2DefiningFunction Ω ρ) : Continuous ρ := h.contDiff.continuous

/-- `ρ` is differentiable. -/
theorem differentiable (h : IsC2DefiningFunction Ω ρ) : Differentiable ℝ ρ :=
  h.contDiff.differentiable (by norm_num)

/-- `Ω` is open. -/
theorem isOpen (h : IsC2DefiningFunction Ω ρ) : IsOpen Ω := by
  rw [h.eq_setOf]; exact isOpen_lt h.continuous continuous_const

/-- `Ω` is measurable. -/
theorem measurableSet (h : IsC2DefiningFunction Ω ρ) : MeasurableSet Ω :=
  h.isOpen.measurableSet

/-- Moving from a point of `{ρ = 0}` against `∇ρ` enters `Ω`. -/
theorem eventually_add_smul_mem (h : IsC2DefiningFunction Ω ρ) {x : Rn n} (hx : ρ x = 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t • (-∇ ρ x) ∈ Ω := by
  have h1 : HasDerivAt (fun t : ℝ ↦ x + t • (-∇ ρ x)) (-∇ ρ x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-∇ ρ x)).const_add x
  have hd := (h.differentiable x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  have hneg : fderiv ℝ ρ x (-∇ ρ x) < 0 := by
    rw [← InnerProductSpace.toDual_symm_apply, inner_neg_right]
    change -⟪∇ ρ x, ∇ ρ x⟫ < 0
    rw [real_inner_self_eq_norm_sq]
    have := norm_pos_iff.2 (h.gradient_ne_zero x hx)
    nlinarith
  have hs := hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hneg)
  filter_upwards [hs, self_mem_nhdsWithin] with t ht htpos
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero, hx, sub_zero,
    smul_eq_mul] at ht
  rw [h.eq_setOf]
  have htpos' : (0 : ℝ) < t := htpos
  by_contra hc
  have : 0 ≤ t⁻¹ * ρ (x + t • -∇ ρ x) := mul_nonneg (inv_nonneg.2 htpos'.le) (not_lt.1 hc)
  linarith

/-- The points of `{ρ = 0}` are limits of points of `Ω`. -/
theorem mem_closure (h : IsC2DefiningFunction Ω ρ) {x : Rn n} (hx : ρ x = 0) :
    x ∈ closure Ω := by
  refine mem_closure_of_tendsto ?_ (h.eventually_add_smul_mem hx)
  have : Tendsto (fun t : ℝ ↦ x + t • (-∇ ρ x)) (𝓝 0) (𝓝 x) := by
    simpa using ((continuous_id.smul continuous_const).const_add x).tendsto (0 : ℝ)
      (f := fun t : ℝ ↦ x + t • (-∇ ρ x))
  exact this.mono_left nhdsWithin_le_nhds

/-- `∂Ω = {ρ = 0}`. -/
theorem frontier_eq (h : IsC2DefiningFunction Ω ρ) : frontier Ω = {x | ρ x = 0} := by
  ext x
  rw [h.isOpen.frontier_eq]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h.eq_setOf] at h1 h2
    exact le_antisymm (closure_lt_subset_le h.continuous continuous_const h1) (not_lt.1 h2)
  · intro hx
    refine ⟨h.mem_closure hx, ?_⟩
    rw [h.eq_setOf]
    simp [show ρ x = 0 from hx]

/-- `Ω̄ = {ρ ≤ 0}`. -/
theorem closure_eq (h : IsC2DefiningFunction Ω ρ) : closure Ω = {x | ρ x ≤ 0} := by
  apply Subset.antisymm
  · rw [h.eq_setOf]; exact closure_lt_subset_le h.continuous continuous_const
  · intro x hx
    rcases (show ρ x ≤ 0 from hx).lt_or_eq with hlt | heq
    · exact subset_closure (by rw [h.eq_setOf]; exact hlt)
    · exact h.mem_closure heq

/-- `Ω̄` is compact for bounded `Ω`. -/
theorem isCompact_closure (_h : IsC2DefiningFunction Ω ρ) (hb : Bornology.IsBounded Ω) :
    IsCompact (closure Ω) :=
  hb.isCompact_closure

/-- `∂Ω` is compact for bounded `Ω`. -/
theorem isCompact_frontier (h : IsC2DefiningFunction Ω ρ) (hb : Bornology.IsBounded Ω) :
    IsCompact (frontier Ω) :=
  (h.isCompact_closure hb).of_isClosed_subset isClosed_frontier frontier_subset_closure

/-! ### Regularity of `∇ρ` and `ν` -/

/-- `∇ρ` is `C¹`. -/
theorem contDiff_gradient (h : IsC2DefiningFunction Ω ρ) : ContDiff ℝ 1 (∇ ρ) :=
  (InnerProductSpace.toDual ℝ (Rn n)).symm.toContinuousLinearEquiv.contDiff.comp
    (h.contDiff.fderiv_right (m := 1) (by norm_num))

/-- `∇ρ` is continuous. -/
theorem continuous_gradient (h : IsC2DefiningFunction Ω ρ) : Continuous (∇ ρ) :=
  h.contDiff_gradient.continuous

/-- `{∇ρ ≠ 0}` is open. -/
theorem isOpen_gradient_ne_zero (h : IsC2DefiningFunction Ω ρ) : IsOpen {x | ∇ ρ x ≠ 0} :=
  isOpen_ne_fun h.continuous_gradient continuous_const

/-- `∂Ω ⊆ {∇ρ ≠ 0}`. -/
theorem frontier_subset_gradient_ne_zero (h : IsC2DefiningFunction Ω ρ) :
    frontier Ω ⊆ {x | ∇ ρ x ≠ 0} := by
  rw [h.frontier_eq]; exact fun x hx ↦ h.gradient_ne_zero x hx

/-- `ν` is a unit vector on `∂Ω`. -/
theorem norm_unitNormal_of_mem_frontier (h : IsC2DefiningFunction Ω ρ) {x : Rn n}
    (hx : x ∈ frontier Ω) : ‖unitNormal ρ x‖ = 1 :=
  norm_unitNormal ρ (h.frontier_subset_gradient_ne_zero hx)

/-- `ν` is `C¹` near every point where `∇ρ ≠ 0`. -/
theorem contDiffAt_unitNormal (h : IsC2DefiningFunction Ω ρ) {x : Rn n} (hx : ∇ ρ x ≠ 0) :
    ContDiffAt ℝ 1 (unitNormal ρ) x := by
  have hg := h.contDiff_gradient.contDiffAt (x := x)
  exact ((hg.norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul hg

/-- `ν` is `C¹` on `{∇ρ ≠ 0}`. -/
theorem contDiffOn_unitNormal (h : IsC2DefiningFunction Ω ρ) :
    ContDiffOn ℝ 1 (unitNormal ρ) {x | ∇ ρ x ≠ 0} :=
  fun _ hx ↦ (h.contDiffAt_unitNormal hx).contDiffWithinAt

/-- `ν` is continuous on `{∇ρ ≠ 0}`. -/
theorem continuousOn_unitNormal (h : IsC2DefiningFunction Ω ρ) :
    ContinuousOn (unitNormal ρ) {x | ∇ ρ x ≠ 0} :=
  h.contDiffOn_unitNormal.continuousOn

/-- `ψ ν` is `C¹` for a `C¹` scalar `ψ` whose support closure lies in `{∇ρ ≠ 0}`. -/
theorem contDiff_smul_unitNormal (h : IsC2DefiningFunction Ω ρ) {ψ : Rn n → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hts : tsupport ψ ⊆ {x | ∇ ρ x ≠ 0}) :
    ContDiff ℝ 1 (fun x ↦ ψ x • unitNormal ρ x) := by
  refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
  by_cases hx : ∇ ρ x ≠ 0
  · exact hψ.contDiffAt.smul (h.contDiffAt_unitNormal hx)
  · have h0 : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun hm ↦ hx (hts hm)
    refine contDiffAt_const (c := (0 : Rn n)).congr_of_eventuallyEq ?_
    filter_upwards [h0] with y hy
    simp [hy]

/-! ### Layers and the normal cutoff -/

/-- A layer `{-δ ≤ ρ ≤ 0}` lies in any open `W ⊇ ∂Ω` (`Ω` bounded). -/
theorem exists_layer_subset (h : IsC2DefiningFunction Ω ρ) (hb : Bornology.IsBounded Ω)
    {W : Set (Rn n)} (hW : IsOpen W) (hfW : frontier Ω ⊆ W) :
    ∃ δ > 0, ∀ x, -δ ≤ ρ x → ρ x ≤ 0 → x ∈ W := by
  set K := closure Ω \ W
  have hK : IsCompact K := (h.isCompact_closure hb).diff hW
  have hneg : ∀ x ∈ K, ρ x < 0 := by
    rintro x ⟨hxc, hxW⟩
    rw [h.closure_eq] at hxc
    refine (show ρ x ≤ 0 from hxc).lt_of_ne fun h0 ↦ hxW (hfW ?_)
    rw [h.frontier_eq]; exact h0
  have hmemK : ∀ x, ρ x ≤ 0 → x ∉ W → x ∈ K := fun x hx hxW ↦
    ⟨by rw [h.closure_eq]; exact hx, hxW⟩
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · refine ⟨1, one_pos, fun x _ hx ↦ by_contra fun hxW ↦ ?_⟩
    simpa [hKe] using hmemK x hx hxW
  · obtain ⟨x₀, hx₀K, hx₀⟩ := hK.exists_isMaxOn hKn h.continuous.continuousOn
    have h0 := hneg x₀ hx₀K
    refine ⟨-ρ x₀ / 2, by linarith, fun x h1 h2 ↦ by_contra fun hxW ↦ ?_⟩
    have : ρ x ≤ ρ x₀ := hx₀ (hmemK x h2 hxW)
    linarith

/-- **The normal cutoff.** A smooth compactly supported `0 ≤ ψ₀ ≤ 1` with `ψ₀ = 1` on an open
`W ⊇ ∂Ω` on which `∇ρ ≠ 0`, a layer `{-δ ≤ ρ ≤ 0} ⊆ W`, and `ψ₀ ν ∈ C¹`. Also
`tsupport ψ₀ ⊆ {∇ρ ≠ 0}`, so `f ψ₀ ν ∈ C¹` for every `C¹` scalar `f`
(`contDiff_smul_unitNormal`). -/
theorem exists_normal_cutoff (h : IsC2DefiningFunction Ω ρ) (hb : Bornology.IsBounded Ω) :
    ∃ (ψ₀ : Rn n → ℝ) (W : Set (Rn n)) (δ : ℝ), ContDiff ℝ ∞ ψ₀ ∧ HasCompactSupport ψ₀ ∧
      (∀ x, 0 ≤ ψ₀ x ∧ ψ₀ x ≤ 1) ∧ IsOpen W ∧ frontier Ω ⊆ W ∧
      (∀ x ∈ W, ψ₀ x = 1 ∧ ∇ ρ x ≠ 0) ∧ 0 < δ ∧ (∀ x, -δ ≤ ρ x → ρ x ≤ 0 → x ∈ W) ∧
      ContDiff ℝ 1 (fun x ↦ ψ₀ x • unitNormal ρ x) ∧ tsupport ψ₀ ⊆ {x | ∇ ρ x ≠ 0} := by
  obtain ⟨K', hK', hfK', hK'U⟩ := exists_compact_between (h.isCompact_frontier hb)
    h.isOpen_gradient_ne_zero h.frontier_subset_gradient_ne_zero
  obtain ⟨ψ₀, hψ, hψc, hψts, hψ01, hψ1⟩ :=
    exists_smooth_cutoff hK' h.isOpen_gradient_ne_zero hK'U
  obtain ⟨δ, hδ, hδW⟩ := h.exists_layer_subset hb isOpen_interior hfK'
  refine ⟨ψ₀, interior K', δ, hψ, hψc, hψ01, isOpen_interior, hfK', fun x hx ↦ ?_, hδ, hδW,
    h.contDiff_smul_unitNormal (hψ.of_le (by simp)) hψts, hψts⟩
  exact ⟨hψ1 x (interior_subset hx), hK'U (interior_subset hx)⟩

end IsC2DefiningFunction

end GMTFoundations
