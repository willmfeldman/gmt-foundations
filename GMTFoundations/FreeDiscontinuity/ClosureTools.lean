/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.FreeDiscontinuity.GSBV
public import GMTFoundations.Sobolev.WeakLp
public import GMTFoundations.Measure.InMeasure

/-!
# Tools for the `GSBV` closure theorem

Generic lemmas used by `FreeDiscontinuity/Closure.lean`: stability of weak `Lᵖ` convergence
(`TendstoWeakLp`) under subsequences, a.e. modification and sums; the subsequence
principle for weak convergence; weak convergence of `1_{S_k} G` to `G` for sets `S_k` exhausting
`U`; convergence in measure under truncation and restriction; uniform smallness of
`{|f_k| ≥ k}` along a sequence converging in measure.

## Main results

* `TendstoWeakLp.comp_tendsto`, `TendstoWeakLp.congr_ae`, `TendstoWeakLp.add`,
  `TendstoWeakLp.of_subseq`, `tendstoWeakLp_const`.
* `eLpNorm_le_rpow_of_lintegral_le`, `memLp_of_lintegral_rpow_lt_top`.
* `tendstoInMeasure_truncate`, `tendstoInMeasure_restrict_of_subset`,
  `tendstoInMeasure_of_tendsto_lintegral`, `tendsto_measure_le_abs_of_tendstoInMeasure`.
-/

@[expose] public noncomputable section

namespace GMTFoundations

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F]

/-! ### `Lᵖ` norms from integrals -/

/-- If `∫ ‖f‖ᵖ ≤ B` then `‖f‖ₚ ≤ B^{1/p}` (`p > 0`). -/
theorem eLpNorm_le_rpow_of_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}
    (hp : 0 < p) {f : α → F} (hf : AEStronglyMeasurable f μ) {B : ℝ≥0∞}
    (h : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≤ B) : eLpNorm f (ENNReal.ofReal p) μ ≤ B ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le]
  exact ENNReal.rpow_le_rpow h (by positivity)

/-- An a.e.-strongly measurable `f` with `∫ ‖f‖ᵖ < ∞` is in `Lᵖ` (`p > 0`). -/
theorem memLp_of_lintegral_rpow_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ}
    (hp : 0 < p) {f : α → F} (hf : AEStronglyMeasurable f μ) (h : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ < ∞) :
    MemLp f (ENNReal.ofReal p) μ :=
  (eLpNorm_le_rpow_of_lintegral_le hp hf le_rfl).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) h.ne)

variable [InnerProductSpace ℝ F]

/-! ### Stability of weak `Lᵖ` convergence -/

namespace TendstoWeakLp

variable {p : ℝ} {U : Set (Rn n)} {g h : ℕ → Rn n → F} {g₀ h₀ : Rn n → F}

/-- Weak convergence passes to subsequences (any `φ → ∞`). -/
theorem comp_tendsto (hg : TendstoWeakLp p U g g₀) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoWeakLp p U (fun k => g (φ k)) g₀ := by
  obtain ⟨h1, h2, ⟨C, hC, hb⟩, h4⟩ := hg
  exact ⟨fun k => h1 _, h2, ⟨C, hC, fun k => hb _⟩, fun ψ hψ => (h4 ψ hψ).comp hφ⟩

/-- Weak convergence only depends on the functions a.e. on `U`. -/
theorem congr_ae (hg : TendstoWeakLp p U g g₀) {g' : ℕ → Rn n → F} {g₀' : Rn n → F}
    (hgg : ∀ k, g k =ᵐ[volume.restrict U] g' k) (hg₀ : g₀ =ᵐ[volume.restrict U] g₀') :
    TendstoWeakLp p U g' g₀' := by
  obtain ⟨h1, h2, ⟨C, hC, hb⟩, h4⟩ := hg
  refine ⟨fun k => (h1 k).ae_eq (hgg k), h2.ae_eq hg₀,
    ⟨C, hC, fun k => (eLpNorm_congr_ae (hgg k)).symm.le.trans (hb k)⟩, fun ψ hψ => ?_⟩
  have e : ∀ (a b : Rn n → F), a =ᵐ[volume.restrict U] b →
      ∫ x in U, ⟪a x, ψ x⟫ = ∫ x in U, ⟪b x, ψ x⟫ := fun a b hab =>
    integral_congr_ae (hab.mono fun x hx => by simp only [hx])
  rw [← e _ _ hg₀]
  exact (h4 ψ hψ).congr fun k => e _ _ (hgg k)

/-- **Sums of weakly convergent sequences** converge weakly to the sum. -/
theorem add (hp : 1 < p) (hg : TendstoWeakLp p U g g₀) (hh : TendstoWeakLp p U h h₀) :
    TendstoWeakLp p U (fun k => g k + h k) (g₀ + h₀) := by
  obtain ⟨g1, g2, ⟨C, hC, gb⟩, g4⟩ := hg
  obtain ⟨h1, h2, ⟨D, hD, hb⟩, h4⟩ := hh
  have hpq := holderConjugate_div_sub_one hp
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le
  refine ⟨fun k => (g1 k).add (h1 k), g2.add h2, ⟨C + D, ENNReal.add_lt_top.2 ⟨hC, hD⟩, fun k =>
    (eLpNorm_add_le hp1).trans (add_le_add (gb k) (hb k))⟩, fun ψ hψ => ?_⟩
  have e : ∀ (a b : Rn n → F), MemLp a (ENNReal.ofReal p) (volume.restrict U) →
      MemLp b (ENNReal.ofReal p) (volume.restrict U) →
      ∫ x in U, ⟪(a + b) x, ψ x⟫ = (∫ x in U, ⟪a x, ψ x⟫) + ∫ x in U, ⟪b x, ψ x⟫ :=
    fun a b ha hb => by
      rw [← integral_add (integrable_inner_of_memLp_holder hpq ha hψ)
        (integrable_inner_of_memLp_holder hpq hb hψ)]
      simp only [Pi.add_apply, inner_add_left]
  rw [e _ _ g2 h2]
  exact ((g4 ψ hψ).add (h4 ψ hψ)).congr fun k => (e _ _ (g1 k) (h1 k)).symm

/-- A constant sequence converges weakly. -/
theorem _root_.GMTFoundations.tendstoWeakLp_const (hG : MemLp g₀ (ENNReal.ofReal p)
    (volume.restrict U)) : TendstoWeakLp p U (fun _ => g₀) g₀ :=
  ⟨fun _ => hG, hG, ⟨_, hG.eLpNorm_lt_top, fun _ => le_rfl⟩, fun _ _ => tendsto_const_nhds⟩

/-- **Subsequence principle for weak convergence.** If a sequence bounded in `Lᵖ(U)` has the
property that every subsequence has a further subsequence converging weakly to `g₀`, the whole
sequence converges weakly to `g₀`. -/
theorem of_subseq (hg : ∀ k, MemLp (g k) (ENNReal.ofReal p) (volume.restrict U))
    (hg₀ : MemLp g₀ (ENNReal.ofReal p) (volume.restrict U)) {C : ℝ≥0∞} (hC : C < ∞)
    (hbd : ∀ k, eLpNorm (g k) (ENNReal.ofReal p) (volume.restrict U) ≤ C)
    (hsub : ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop →
      ∃ χ : ℕ → ℕ, TendstoWeakLp p U (fun k => g (ψ (χ k))) g₀) :
    TendstoWeakLp p U g g₀ :=
  ⟨hg, hg₀, ⟨C, hC, hbd⟩, fun φ hφ => tendsto_of_subseq_tendsto fun ψ hψ => by
    obtain ⟨χ, hχ⟩ := hsub ψ hψ
    exact ⟨χ, hχ.2.2.2 φ hφ⟩⟩

end TendstoWeakLp

/-- **Weak convergence of `1_{S_k} G` to `G`** for measurable sets `S_k` eventually containing
a.e. point of `U`. -/
theorem tendstoWeakLp_indicator_self {p : ℝ} (hp : 1 < p) {U : Set (Rn n)} {G : Rn n → F}
    (hG : MemLp G (ENNReal.ofReal p) (volume.restrict U)) {S : ℕ → Set (Rn n)}
    (hS : ∀ k, MeasurableSet (S k)) (hlim : ∀ᵐ x ∂(volume.restrict U), ∀ᶠ k in atTop, x ∈ S k) :
    TendstoWeakLp p U (fun k => (S k).indicator G) G := by
  have h := (tendstoWeakLp_const hG).smul_of_tendsto_ae hp (b := fun k => (S k).indicator 1)
    (b₀ := fun _ => 1) zero_le_one
    (fun k => (measurable_one.indicator (hS k)).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun x => by
      by_cases hx : x ∈ S k <;> simp [hx])
    (hlim.mono fun x hx => tendsto_const_nhds.congr' (hx.mono fun k hk => by simp [hk]))
  refine h.congr_ae (fun k => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => by simp)
  by_cases hx : x ∈ S k <;> simp [hx]

/-! ### Convergence in measure -/

/-- Truncation preserves convergence in measure (`T_k` is `1`-Lipschitz). -/
theorem tendstoInMeasure_truncate {μ : Measure (Rn n)} {f : ℕ → Rn n → ℝ} {g : Rn n → ℝ}
    (h : TendstoInMeasure μ f atTop g) (k : ℝ) :
    TendstoInMeasure μ (fun i => GMTFoundations.truncate k (f i)) atTop
      (GMTFoundations.truncate k g) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ => zero_le)
    (fun i => measure_mono fun x hx => ?_)
  refine le_trans (show ε ≤ _ from hx) ?_
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (abs_truncate_sub_truncate_le k (f i) g x)

/-- Convergence in measure on `U` implies convergence in measure on `A ⊆ U`. -/
theorem tendstoInMeasure_restrict_of_subset {U A : Set (Rn n)} (hAU : A ⊆ U)
    {f : ℕ → Rn n → ℝ} {g : Rn n → ℝ} (h : TendstoInMeasure (volume.restrict U) f atTop g) :
    TendstoInMeasure (volume.restrict A) f atTop g := by
  intro ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ => zero_le)
    (fun i => Measure.le_iff'.1 (Measure.restrict_mono_set _ hAU) _)

/-- `L¹` convergence of a.e.-measurable functions implies convergence in measure. -/
theorem tendstoInMeasure_of_tendsto_lintegral {μ : Measure (Rn n)} {f : ℕ → Rn n → ℝ}
    {g : Rn n → ℝ} (hf : ∀ k, AEMeasurable (f k) μ) (hg : AEMeasurable g μ)
    (h : Tendsto (fun k => ∫⁻ x, ‖f k x - g x‖ₑ ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ f atTop g :=
  tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (h.congr fun k =>
    (eLpNorm_one_eq_lintegral_eNorm ((hf k).sub hg).aestronglyMeasurable).symm)

/-- **Uniform smallness of the sets `{|f_j| ≥ k}`.** If `f_j → g` in measure on a finite measure
space and `g` is a.e.-measurable (so a.e. finite), then `μ{|f_{j k}| ≥ k} → 0` for every
`j k → ∞`. -/
theorem tendsto_measure_le_abs_of_tendstoInMeasure {μ : Measure (Rn n)} [IsFiniteMeasure μ]
    {f : ℕ → Rn n → ℝ} {g : Rn n → ℝ} (hg : AEMeasurable g μ)
    (hfg : TendstoInMeasure μ f atTop g) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) :
    Tendsto (fun k : ℕ => μ {y | (k : ℝ) ≤ |f (j k) y|}) atTop (𝓝 0) := by
  have ha : Tendsto (fun k => μ {y | (1 : ℝ≥0∞) ≤ edist (f (j k) y) (g y)}) atTop (𝓝 0) :=
    (hfg 1 one_pos).comp hj
  set gm := hg.mk g
  have hb : Tendsto (fun k : ℕ => μ {y | (k : ℝ) - 1 ≤ |g y|}) atTop (𝓝 0) := by
    have e : ∀ k : ℕ, μ {y | (k : ℝ) - 1 ≤ |g y|} = μ {y | (k : ℝ) - 1 ≤ |gm y|} := fun k =>
      measure_congr (hg.ae_eq_mk.mono fun y hy => by
        change ((k : ℝ) - 1 ≤ |g y|) ↔ ((k : ℝ) - 1 ≤ |gm y|)
        rw [hy])
    simp_rw [e]
    have hanti : Antitone fun k : ℕ => {y | (k : ℝ) - 1 ≤ |gm y|} := fun k k' hkk' y hy => by
      have : (k : ℝ) ≤ k' := by exact_mod_cast hkk'
      exact le_trans (by linarith) (show (k' : ℝ) - 1 ≤ |gm y| from hy)
    have h : Tendsto (fun k : ℕ => μ {y | (k : ℝ) - 1 ≤ |gm y|}) atTop
        (𝓝 (μ (⋂ k : ℕ, {y | (k : ℝ) - 1 ≤ |gm y|}))) := tendsto_measure_iInter_atTop (μ := μ)
      (fun k => (measurableSet_le measurable_const
        (continuous_abs.measurable.comp hg.measurable_mk)).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    have h0 : (⋂ k : ℕ, {y | (k : ℝ) - 1 ≤ |gm y|}) = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      obtain ⟨k, hk⟩ := exists_nat_gt (|gm y| + 1)
      have := mem_iInter.1 hy k
      simp only [mem_ofPred_eq] at this
      linarith
    rwa [h0, measure_empty] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ha.add hb) (fun _ => zero_le) (fun k => ?_)
  refine (measure_mono fun y hy => ?_).trans (measure_union_le _ _)
  simp only [mem_ofPred_eq] at hy ⊢
  by_contra hc
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hc
  rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_one] at hc
  have h1 : |f (j k) y - g y| < 1 := (ENNReal.ofReal_lt_ofReal_iff one_pos).1 hc.1
  have h2 := abs_sub_abs_le_abs_sub (f (j k) y) (g y)
  linarith [hc.2]

end GMTFoundations
