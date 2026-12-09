/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Domain.GaussGreen
public import GMTFoundations.Domain.WeakLimit
public import Mathlib.Topology.TietzeExtension

/-!
# The divergence theorem on a bounded `C²` domain

Let `ρ` be a `C²` defining function of a bounded `Ω = {ρ < 0}`, `ν = ∇ρ/|∇ρ|` (`unitNormal`),
`σ = ℋ^{n-1}⌊∂Ω` and `w_k = layerDensity ρ k`.

* **Step F.** `w_k dx ⇀ σ` against continuous functions. For smooth `g`, identity (A) applied to
  `g ψ₀ ν` (normal cutoff `ψ₀`, `= 1` near `∂Ω`) and the divergence theorem for `C¹` fields give
  `∫ w_k g → ∫ g dσ`; continuous `f` follow by uniform approximation
  (`tendsto_integral_mul_of_forall_contDiff`).
* **Step G.** For `F` continuous on `Ω̄`, `C¹` in `Ω`, with `div F ∈ L¹(Ω)`: extend `⟨F, ν⟩` from a
  compact layer `{-δ ≤ ρ ≤ 0}` to a continuous `f` on `ℝⁿ` (Tietze). For large `k`,
  `∫ w_k ⟨F, ν⟩ = ∫ w_k f`; the left side tends to `∫_Ω div F` (identity (A)) and the right side
  to `∫_{∂Ω} ⟨F, ν⟩ dℋ^{n-1}` (Step F).

## Main results

* `IsC2DefiningFunction.tendsto_integral_layerDensity_mul`: `∫ w_k f → ∫_{∂Ω} f dℋ^{n-1}` for
  continuous `f`.
* `IsC2DefiningFunction.integral_divergence_eq_of_continuousOn_closure`:
  `∫_Ω div F = ∫_{∂Ω} ⟨F, ν⟩ dℋ^{n-1}`.
* `c2DomainDivergence : C2DomainDivergenceStatement n`.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff Gradient RealInnerProductSpace

@[expose] public noncomputable section

namespace GMTFoundations

variable {n : ℕ}

namespace IsC2DefiningFunction

variable {Ω : Set (Rn n)} {ρ : Rn n → ℝ}

/-- **Step F.** `w_k dx ⇀ ℋ^{n-1}⌊∂Ω`: `∫ w_k f → ∫_{∂Ω} f dℋ^{n-1}` for continuous `f`. -/
theorem tendsto_integral_layerDensity_mul (hn : 2 ≤ n) (h : IsC2DefiningFunction Ω ρ)
    (hb : Bornology.IsBounded Ω) {f : Rn n → ℝ} (hf : Continuous f) :
    Tendsto (fun k ↦ ∫ x, layerDensity ρ k x * f x) atTop
      (𝓝 (∫ x in frontier Ω, f x ∂hausdorffN n (n - 1))) := by
  have : IsFiniteMeasure ((hausdorffN n (n - 1)).restrict (frontier Ω)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact h.hausdorffN_frontier_lt_top hn hb⟩
  obtain ⟨ψ₀, W, δ, -, hψc, -, -, hfW, hW, hδ, hδW, hψν, -⟩ := h.exists_normal_cutoff hb
  have hfrK : frontier Ω ⊆ {x | ρ x ≤ 0} := fun x hx ↦ by
    rw [h.frontier_eq] at hx; exact le_of_eq hx
  refine tendsto_integral_mul_of_forall_contDiff (K := {x | ρ x ≤ 0})
    (h.isCompact_setOf_le hb le_rfl) ?_ (layerDensity_nonneg ρ) h.continuous_layerDensity
    (fun k x hx ↦ layerDensity_eq_zero_of_notMem fun hx' ↦ hx (hx'.2.trans ?_)) ?_
    (fun g hg ↦ ?_) hf
  · rw [Measure.restrict_apply' isClosed_frontier.measurableSet]
    rw [show {x | ρ x ≤ 0}ᶜ ∩ frontier Ω = ∅ from
      eq_empty_iff_forall_notMem.2 fun x hx ↦ hx.1 (hfrK hx.2), measure_empty]
  · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  · obtain ⟨M, k₀, hM⟩ := h.exists_integral_layerDensity_le hb
    exact ⟨M, eventually_atTop.2 ⟨k₀, hM⟩⟩
  · set F := fun x ↦ g x • (ψ₀ x • unitNormal ρ x)
    have hF : ContDiff ℝ 1 F := (hg.of_le (by simp)).smul hψν
    have hFc : HasCompactSupport F := (hψc.smul_right (f' := unitNormal ρ)).smul_left (f := g)
    have hlim := h.tendsto_integral_layerDensity_inner_of_contDiff hb hF hFc
    rw [h.integral_divergence_eq_of_contDiff hn hb hF] at hlim
    have hR : ∫ x in frontier Ω, ⟪F x, unitNormal ρ x⟫ ∂hausdorffN n (n - 1) =
        ∫ x in frontier Ω, g x ∂hausdorffN n (n - 1) :=
      setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ by
        simp [F, (hW x (hfW hx)).1, real_inner_smul_left,
          h.norm_unitNormal_of_mem_frontier hx]
    rw [hR] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_layerDensity_mul_inner hδ hW hδW] with k hk
    exact integral_congr_ae (Eventually.of_forall fun x ↦ hk g x)

/-- **Step G: the divergence theorem** for a field `F` continuous on `Ω̄`, `C¹` in `Ω`, with
`div F ∈ L¹(Ω)`: `∫_Ω div F = ∫_{∂Ω} ⟨F, ν⟩ dℋ^{n-1}`. -/
theorem integral_divergence_eq_of_continuousOn_closure (hn : 2 ≤ n)
    (h : IsC2DefiningFunction Ω ρ) (hb : Bornology.IsBounded Ω) {F : Rn n → Rn n}
    (hFc : ContinuousOn F (closure Ω)) (hF : ContDiffOn ℝ 1 F Ω)
    (hdiv : IntegrableOn (divergence F) Ω) :
    ∫ x in Ω, divergence F x =
      ∫ x in frontier Ω, ⟪F x, unitNormal ρ x⟫ ∂hausdorffN n (n - 1) := by
  obtain ⟨ψ₀, W, δ, -, -, -, -, -, hW, hδ, hδW, -, -⟩ := h.exists_normal_cutoff hb
  set K₁ := {x | -δ ≤ ρ x ∧ ρ x ≤ 0}
  have hK₁ : IsClosed K₁ :=
    (isClosed_le continuous_const h.continuous).inter (isClosed_le h.continuous continuous_const)
  set G := fun x ↦ ⟪F x, unitNormal ρ x⟫
  have hGc : ContinuousOn G K₁ := by
    refine (hFc.mono fun x hx ↦ ?_).inner (h.continuousOn_unitNormal.mono fun x hx ↦ ?_)
    · rw [h.closure_eq]; exact hx.2
    · exact (hW x (hδW x hx.1 hx.2)).2
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK₁ ⟨K₁.domRestrict G, hGc.domRestrict⟩
  have hgG : ∀ x ∈ K₁, g x = G x := fun x hx ↦ congr($hg ⟨x, hx⟩)
  have hA := h.tendsto_integral_layerDensity_inner hb hF hdiv
  have hB := h.tendsto_integral_layerDensity_mul hn hb g.continuous
  have hR : ∫ x in frontier Ω, g x ∂hausdorffN n (n - 1) =
      ∫ x in frontier Ω, G x ∂hausdorffN n (n - 1) :=
    setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ by
      rw [h.frontier_eq] at hx
      exact hgG x ⟨by rw [show ρ x = 0 from hx]; linarith, le_of_eq hx⟩
  rw [hR] at hB
  refine tendsto_nhds_unique (hA.congr' ?_) hB
  filter_upwards [eventually_support_layerDensity_subset (ρ := ρ) hδ] with k hk
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  by_cases hx : layerDensity ρ k x = 0
  · simp [hx]
  · have hx' := hk hx
    change _ * G x = _ * g x
    rw [hgG x ⟨hx'.1, hx'.2.le⟩]

end IsC2DefiningFunction

/-- **The divergence theorem on a bounded `C²` domain** (`C2DomainDivergenceStatement`). -/
theorem c2DomainDivergence : C2DomainDivergenceStatement n := fun hn _ _ h hb _ hFc hF hdiv ↦
  h.integral_divergence_eq_of_continuousOn_closure hn hb hFc hF hdiv

end GMTFoundations
