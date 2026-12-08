/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Sobolev.WeakLpBasic
public import GMTFoundations.Sobolev.WeakCompactness
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weak sequential compactness in `Lᵖ`, `1 < p < ∞`

A sequence bounded in `Lᵖ(μ; E)`, `E` finite-dimensional, `μ` σ-finite, `1 < p < ∞`, has a weakly
convergent subsequence.

## Proof (no reflexivity or duality theorem for `Lᵖ`)

* **Core** (`exists_subseq_weak_integrable`). On a *finite* measure `ν`, truncate at level
  `L = m + 1`: the truncations `T_L g_k` are bounded in `L²(ν)`, so by weak `L²` compactness
  (`exists_weakly_convergent_subseq`) and a diagonal argument (`exists_strictMono_forall_of_subseq`)
  there is one subsequence along which every `T_{m+1} g_k ⇀ G_m` in `L²(ν)`. Since
  `∫ ‖g_k - T_L g_k‖ dν ≤ L^{1-p} C^p`, the `G_m` form a Cauchy sequence in `L¹(ν)`; its limit `G`
  satisfies `∫ ⟪g_k, ψ⟫ dν → ∫ ⟪G, ψ⟫ dν` for every bounded `ψ`.
* **Transfer** (`exists_weak_subseq`). For `μ` σ-finite take `ν = W μ` with a positive weight
  `0 < W ≤ 1` of finite integral, apply the core, and test against `ψ = φ / W` to get convergence
  against `φ` with `‖φ‖ ≤ B W`. Testing with the norming function of the truncations of `G`
  (`dualPow`) shows `G ∈ Lᵖ(μ)` with `‖G‖ₚ ≤ C`; density of the tests gives convergence against all
  of `L^q`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace NNReal

@[expose] public noncomputable section

namespace GMTFoundations

section Truncation

variable {E : Type*} [NormedAddCommGroup E]

/-- Truncation at level `L`: keep `v` if `‖v‖ ≤ L`, else `0`. -/
def trunc (L : ℝ) (v : E) : E := if ‖v‖ ≤ L then v else 0

theorem norm_trunc_le {L : ℝ} (hL : 0 ≤ L) (v : E) : ‖trunc L v‖ ≤ L := by
  unfold trunc; split_ifs with h
  · exact h
  · simpa using hL

theorem norm_sub_trunc (L : ℝ) (v : E) :
    ‖v - trunc L v‖ = if L < ‖v‖ then ‖v‖ else 0 := by
  unfold trunc; split_ifs with h1 h2 h2
  · exact absurd h1 (not_le.2 h2)
  · simp
  · simp
  · exact absurd (not_lt.1 h2) h1

theorem norm_trunc_sub_trunc_le {L L' : ℝ} (hL : L ≤ L') (v : E) :
    ‖trunc L' v - trunc L v‖ ≤ if L < ‖v‖ then ‖v‖ else 0 := by
  unfold trunc
  by_cases h1 : ‖v‖ ≤ L
  · have h2 : ‖v‖ ≤ L' := h1.trans hL
    simp [h1, h2, not_lt.2 h1]
  · by_cases h2 : ‖v‖ ≤ L'
    · simp [h1, h2, not_le.1 h1]
    · simp [h1, h2, not_le.1 h1]

theorem le_rpow_mul_rpow_of_lt {p L t : ℝ} (hp : 1 < p) (hL : 0 < L) (ht : L < t) :
    t ≤ L ^ (1 - p) * t ^ p := by
  have ht0 : 0 < t := hL.trans ht
  have h1 : t ^ (1 - p) ≤ L ^ (1 - p) :=
    Real.rpow_le_rpow_of_nonpos hL ht.le (by linarith)
  calc t = t ^ (1 - p) * t ^ p := by
        rw [← Real.rpow_add ht0]; simp
    _ ≤ L ^ (1 - p) * t ^ p := by gcongr

theorem norm_sub_trunc_le {p L : ℝ} (hp : 1 < p) (hL : 0 < L) (v : E) :
    ‖v - trunc L v‖ ≤ L ^ (1 - p) * ‖v‖ ^ p := by
  rw [norm_sub_trunc]
  split_ifs with h
  · exact le_rpow_mul_rpow_of_lt hp hL h
  · positivity

theorem norm_trunc_sub_trunc_le_pow {p L L' : ℝ} (hp : 1 < p) (hL : 0 < L) (hLL' : L ≤ L')
    (v : E) : ‖trunc L' v - trunc L v‖ ≤ L ^ (1 - p) * ‖v‖ ^ p := by
  refine (norm_trunc_sub_trunc_le hLL' v).trans ?_
  split_ifs with h
  · exact le_rpow_mul_rpow_of_lt hp hL h
  · positivity

end Truncation

section Core

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : ℝ}

theorem integrable_inner_of_bdd {f ψ : α → E} (hf : Integrable f ν) (hψ : AEStronglyMeasurable ψ ν)
    {B : ℝ} (hB : ∀ x, ‖ψ x‖ ≤ B) : Integrable (fun x => ⟪f x, ψ x⟫) ν := by
  refine Integrable.mono' (hf.norm.mul_const B) (hf.aestronglyMeasurable.inner hψ)
    (Filter.Eventually.of_forall fun x => ?_)
  calc ‖⟪f x, ψ x⟫‖ ≤ ‖f x‖ * ‖ψ x‖ := norm_inner_le_norm _ _
    _ ≤ ‖f x‖ * B := by gcongr; exact hB x

omit [InnerProductSpace ℝ E] in
/-- `∫ ‖f‖ᵖ ≤ Cᵖ` from `‖f‖ₚ ≤ C`. -/
theorem integral_norm_rpow_le (hp : 1 < p) {f : α → E} (hf : MemLp f (ENNReal.ofReal p) ν) {C : ℝ}
    (hC : (eLpNorm f (ENNReal.ofReal p) ν).toReal ≤ C) : ∫ x, ‖f x‖ ^ p ∂ν ≤ C ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  rw [hf.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg
      (norm_nonneg _) _) _), ENNReal.toReal_ofReal hp0.le] at hC
  have h0 : 0 ≤ ∫ x, ‖f x‖ ^ p ∂ν := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  calc ∫ x, ‖f x‖ ^ p ∂ν = ((∫ x, ‖f x‖ ^ p ∂ν) ^ p⁻¹) ^ p := by
        rw [← Real.rpow_mul h0, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
    _ ≤ C ^ p := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hC hp0.le

/-- Chebyshev-type estimate: if `|h| ≤ L^{1-p} |f|ᵖ` then `|∫ ⟪h, ψ⟫| ≤ B L^{1-p} Cᵖ`. -/
theorem norm_integral_inner_le_of_pow (hp : 1 < p) {f h ψ : α → E}
    (hf : MemLp f (ENNReal.ofReal p) ν)
    {C L B : ℝ} (hC : (eLpNorm f (ENNReal.ofReal p) ν).toReal ≤ C) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hh : ∀ x, ‖h x‖ ≤ L ^ (1 - p) * ‖f x‖ ^ p) (hψ : ∀ x, ‖ψ x‖ ≤ B) :
    ‖∫ x, ⟪h x, ψ x⟫ ∂ν‖ ≤ B * (L ^ (1 - p) * C ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hi := (hf.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top)
  rw [ENNReal.toReal_ofReal hp0.le] at hi
  refine (norm_integral_le_of_norm_le ((hi.const_mul (L ^ (1 - p))).const_mul B)
    (Filter.Eventually.of_forall fun x => ?_)).trans ?_
  · calc ‖⟪h x, ψ x⟫‖ ≤ ‖h x‖ * ‖ψ x‖ := norm_inner_le_norm _ _
      _ ≤ (L ^ (1 - p) * ‖f x‖ ^ p) * B := by
          exact mul_le_mul (hh x) (hψ x) (norm_nonneg _) ((norm_nonneg _).trans (hh x))
      _ = B * (L ^ (1 - p) * ‖f x‖ ^ p) := by ring
  · rw [integral_const_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (integral_norm_rpow_le hp hf hC)
      (Real.rpow_nonneg hL _)) hB

omit [InnerProductSpace ℝ E] in
/-- `L¹` limit of a sequence which is Cauchy in the sense
`∫ ‖G m' - G m‖ ≤ a m` for `m ≤ m'`, `a m → 0`. -/
theorem exists_integrable_limit [CompleteSpace E] {G : ℕ → α → E}
    (hG : ∀ m, Integrable (G m) ν) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (h : ∀ m m', m ≤ m' → ∫ x, ‖G m' x - G m x‖ ∂ν ≤ a m) :
    ∃ G₀ : α → E, Integrable G₀ ν ∧ Tendsto (fun m => ∫ x, ‖G m x - G₀ x‖ ∂ν) atTop (𝓝 0) := by
  let F : ℕ → α →₁[ν] E := fun m => (hG m).toL1 (G m)
  have hF : ∀ m, ∀ᵐ x ∂ν, (F m : α → E) x = G m x := fun m => (hG m).coeFn_toL1
  have hnorm : ∀ (f : α →₁[ν] E) m, ‖F m - f‖ = ∫ x, ‖G m x - f x‖ ∂ν := by
    intro f m
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (F m) f, hF m] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  have hcauchy : CauchySeq F := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := (ha.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, ← norm_neg, neg_sub, hnorm]
    calc ∫ x, ‖G N x - F n x‖ ∂ν = ∫ x, ‖G N x - G n x‖ ∂ν := by
          refine integral_congr_ae ?_
          filter_upwards [hF n] with x h2
          rw [h2]
      _ = ∫ x, ‖G n x - G N x‖ ∂ν := by simp_rw [norm_sub_rev]
      _ ≤ a N := h N n hn
      _ < ε := hN N le_rfl
  obtain ⟨Fl, hFl⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨Fl, L1.integrable_coeFn Fl, ?_⟩
  have := (tendsto_iff_norm_sub_tendsto_zero.1 hFl)
  simpa only [hnorm] using this

theorem tendsto_rpow_one_sub_add_one {p : ℝ} (hp : 1 < p) :
    Tendsto (fun m : ℕ => ((m : ℝ) + 1) ^ (1 - p)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.2 hp)).comp
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
  refine h.congr fun m => ?_
  simp only [Function.comp, neg_sub]

/-- **Core of weak `Lᵖ` compactness**: on a finite measure space, a sequence bounded in `Lᵖ`
(`p > 1`) has a subsequence and an `L¹` function `G` with `∫ ⟪g k, ψ⟫ → ∫ ⟪G, ψ⟫` for every
bounded `ψ`. -/
theorem exists_subseq_weak_integrable [IsFiniteMeasure ν] [FiniteDimensional ℝ E] (hp : 1 < p)
    {g : ℕ → α → E} (hgm : ∀ k, StronglyMeasurable (g k))
    (hg : ∀ k, MemLp (g k) (ENNReal.ofReal p) ν) {C : ℝ}
    (hC : ∀ k, (eLpNorm (g k) (ENNReal.ofReal p) ν).toReal ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : α → E, Integrable G ν ∧
      ∀ (ψ : α → E), AEStronglyMeasurable ψ ν → ∀ B : ℝ, 0 ≤ B → (∀ x, ‖ψ x‖ ≤ B) →
        Tendsto (fun k => ∫ x, ⟪g (φ k) x, ψ x⟫ ∂ν) atTop (𝓝 (∫ x, ⟪G x, ψ x⟫ ∂ν)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg.trans (hC 0)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hgi : ∀ k, Integrable (g k) ν := fun k =>
    (hg k).integrable (by simpa using hp.le)
  -- truncations
  set T : ℕ → ℕ → α → E := fun m k x => trunc ((m : ℝ) + 1) (g k x) with hT
  have hTm : ∀ m k, StronglyMeasurable (T m k) := by
    intro m k
    have : T m k = Set.indicator {x | ‖g k x‖ ≤ (m : ℝ) + 1} (g k) := by
      funext x; simp [hT, trunc, Set.indicator]
    rw [this]
    exact (hgm k).indicator (measurableSet_le (hgm k).norm.measurable measurable_const)
  have hTbd : ∀ m k x, ‖T m k x‖ ≤ (m : ℝ) + 1 := fun m k x =>
    norm_trunc_le (by positivity) _
  have hTL2 : ∀ m k, MemLp (T m k) 2 ν := fun m k =>
    MemLp.of_bound (hTm m k).aestronglyMeasurable _ (Filter.Eventually.of_forall (hTbd m k))
  have hTint : ∀ m k, Integrable (T m k) ν := fun m k => (hTL2 m k).integrable (by norm_num)
  have hTL2int : ∀ m k, ∫ x, ‖T m k x‖ ^ 2 ∂ν ≤ ((m : ℝ) + 1) ^ 2 * ν.real univ := by
    intro m k
    have := integral_mono_of_nonneg (μ := ν) (f := fun x => ‖T m k x‖ ^ 2)
      (g := fun _ => ((m : ℝ) + 1) ^ 2) (Filter.Eventually.of_forall fun x => by positivity)
      (integrable_const _) (Filter.Eventually.of_forall fun x => by
        have := hTbd m k x
        have h0 := norm_nonneg (T m k x)
        nlinarith)
    simpa [mul_comm] using this
  -- diagonal subsequence
  obtain ⟨φ, hφ, hP⟩ := exists_strictMono_forall_of_subseq
    (fun m s => ∃ G : α → E, MemLp G 2 ν ∧ ∀ h : α → E, MemLp h 2 ν →
      Tendsto (fun k => ∫ x, ⟪T m (s k) x, h x⟫ ∂ν) atTop (𝓝 (∫ x, ⟪G x, h x⟫ ∂ν)))
    (fun m s t ht ⟨G, hG, hlim⟩ => ⟨G, hG, fun h hh =>
      (hlim h hh).comp ht.tendsto_atTop⟩)
    (fun m s ⟨G, hG, hlim⟩ => ⟨G, hG, fun h hh =>
      (tendsto_add_atTop_iff_nat (f := fun k => ∫ x, ⟪T m (s k) x, h x⟫ ∂ν) m).1 (hlim h hh)⟩)
    (fun m s _ => by
      obtain ⟨t, ht, G, hG, hlim⟩ := exists_weakly_convergent_subseq (μ := ν)
        (fun k => T m (s k)) (((m : ℝ) + 1) ^ 2 * ν.real univ) (fun k => hTL2 m (s k))
        (fun k => hTL2int m (s k))
      exact ⟨t, ht, G, hG, hlim⟩)
  choose Gm hGm hGlim using hP
  have hGmi : ∀ m, Integrable (Gm m) ν := fun m => (hGm m).integrable (by norm_num)
  have hbdL2 : ∀ (ψ : α → E), AEStronglyMeasurable ψ ν → ∀ B : ℝ, (∀ x, ‖ψ x‖ ≤ B) →
      MemLp ψ 2 ν := fun ψ hψ B hB =>
    MemLp.of_bound hψ B (Filter.Eventually.of_forall hB)
  -- Cauchy estimate
  set a : ℕ → ℝ := fun m => ((m : ℝ) + 1) ^ (1 - p) * C ^ p with ha_def
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa [ha_def] using (tendsto_rpow_one_sub_add_one hp).mul_const (C ^ p)
  have hcauchy : ∀ m m', m ≤ m' → ∫ x, ‖Gm m' x - Gm m x‖ ∂ν ≤ a m := by
    intro m m' hmm'
    set d : α → E := fun x => Gm m' x - Gm m x with hd
    have hdm : AEStronglyMeasurable d ν :=
      (hGm m').aestronglyMeasurable.sub (hGm m).aestronglyMeasurable
    set ψ : α → E := fun x => ‖d x‖⁻¹ • d x with hψ
    have hψm : AEStronglyMeasurable ψ ν := hdm.norm.aemeasurable.inv.aestronglyMeasurable.smul hdm
    have hψ1 : ∀ x, ‖ψ x‖ ≤ 1 := by
      intro x
      by_cases hx : d x = 0
      · simp [hψ, hx]
      · simp [hψ, norm_smul, hx]
    have hψL2 := hbdL2 ψ hψm 1 hψ1
    have hinner : ∀ x, ⟪d x, ψ x⟫ = ‖d x‖ := by
      intro x
      by_cases hx : d x = 0
      · simp [hx]
      · have : 0 < ‖d x‖ := norm_pos_iff.2 hx
        simp only [hψ, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp
    have htend := (hGlim m' ψ hψL2).sub (hGlim m ψ hψL2)
    have hbound : ∀ k, ‖∫ x, ⟪T m' (φ k) x, ψ x⟫ ∂ν - ∫ x, ⟪T m (φ k) x, ψ x⟫ ∂ν‖ ≤
        1 * a m := by
      intro k
      rw [← integral_sub (integrable_inner_of_bdd (hTint m' _) hψm hψ1)
        (integrable_inner_of_bdd (hTint m _) hψm hψ1)]
      simp_rw [← inner_sub_left]
      exact norm_integral_inner_le_of_pow hp (hg (φ k)) (hC _) (by positivity) zero_le_one
        (fun x => norm_trunc_sub_trunc_le_pow hp (by positivity)
          (by simpa using hmm') (g (φ k) x)) hψ1
    have hlim_le : ‖∫ x, ⟪Gm m' x, ψ x⟫ ∂ν - ∫ x, ⟪Gm m x, ψ x⟫ ∂ν‖ ≤ 1 * a m :=
      le_of_tendsto htend.norm (Filter.Eventually.of_forall hbound)
    rw [← integral_sub (integrable_inner_of_bdd (hGmi m') hψm hψ1)
      (integrable_inner_of_bdd (hGmi m) hψm hψ1)] at hlim_le
    simp_rw [← inner_sub_left] at hlim_le
    have h2 : ∫ x, ⟪Gm m' x - Gm m x, ψ x⟫ ∂ν = ∫ x, ‖d x‖ ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall hinner)
    rw [h2, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hlim_le
    simpa using hlim_le
  obtain ⟨G₀, hG₀, hG₀lim⟩ := exists_integrable_limit hGmi ha hcauchy
  refine ⟨φ, hφ, G₀, hG₀, fun ψ hψm B hB0 hB => ?_⟩
  have hψL2 := hbdL2 ψ hψm B hB
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm1, hm2⟩ : ∃ m, B * a m < ε / 3 ∧ B * ∫ x, ‖Gm m x - G₀ x‖ ∂ν < ε / 3 := by
    have hε3 : B * 0 < ε / 3 := by simpa using (by positivity : 0 < ε / 3)
    have h1 := (ha.const_mul B).eventually (gt_mem_nhds hε3)
    have h2 := (hG₀lim.const_mul B).eventually (gt_mem_nhds hε3)
    obtain ⟨m, hm⟩ := (h1.and h2).exists
    exact ⟨m, hm⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hGlim m ψ hψL2) (ε / 3) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  have e1 : ‖∫ x, ⟪g (φ k) x - T m (φ k) x, ψ x⟫ ∂ν‖ ≤ B * a m :=
    norm_integral_inner_le_of_pow hp (hg (φ k)) (hC _) (by positivity) hB0
      (fun x => norm_sub_trunc_le hp (by positivity) (g (φ k) x)) hB
  have e3 : ‖∫ x, ⟪Gm m x - G₀ x, ψ x⟫ ∂ν‖ ≤ B * ∫ x, ‖Gm m x - G₀ x‖ ∂ν := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (((hGmi m).sub hG₀).norm.const_mul B)
      (Filter.Eventually.of_forall fun x => ?_)
    calc ‖⟪Gm m x - G₀ x, ψ x⟫‖ ≤ ‖Gm m x - G₀ x‖ * ‖ψ x‖ := norm_inner_le_norm _ _
      _ ≤ ‖Gm m x - G₀ x‖ * B := by gcongr; exact hB x
      _ = B * ‖Gm m x - G₀ x‖ := by ring
  have e2 := hN k hk
  rw [Real.dist_eq, ← Real.norm_eq_abs] at e2 ⊢
  have hsplit : ∫ x, ⟪g (φ k) x, ψ x⟫ ∂ν - ∫ x, ⟪G₀ x, ψ x⟫ ∂ν =
      ∫ x, ⟪g (φ k) x - T m (φ k) x, ψ x⟫ ∂ν +
        (∫ x, ⟪T m (φ k) x, ψ x⟫ ∂ν - ∫ x, ⟪Gm m x, ψ x⟫ ∂ν) +
        ∫ x, ⟪Gm m x - G₀ x, ψ x⟫ ∂ν := by
    have i1 := integrable_inner_of_bdd (hgi (φ k)) hψm hB
    have i2 := integrable_inner_of_bdd (hTint m (φ k)) hψm hB
    have i3 := integrable_inner_of_bdd (hGmi m) hψm hB
    have i4 := integrable_inner_of_bdd hG₀ hψm hB
    simp_rw [inner_sub_left]
    rw [integral_sub i1 i2, integral_sub i3 i4]
    ring
  rw [hsplit]
  calc _ ≤ ‖∫ x, ⟪g (φ k) x - T m (φ k) x, ψ x⟫ ∂ν +
        (∫ x, ⟪T m (φ k) x, ψ x⟫ ∂ν - ∫ x, ⟪Gm m x, ψ x⟫ ∂ν)‖ +
        ‖∫ x, ⟪Gm m x - G₀ x, ψ x⟫ ∂ν‖ := norm_add_le _ _
    _ ≤ ‖∫ x, ⟪g (φ k) x - T m (φ k) x, ψ x⟫ ∂ν‖ +
        ‖∫ x, ⟪T m (φ k) x, ψ x⟫ ∂ν - ∫ x, ⟪Gm m x, ψ x⟫ ∂ν‖ +
        ‖∫ x, ⟪Gm m x - G₀ x, ψ x⟫ ∂ν‖ := by gcongr; exact norm_add_le _ _
    _ < ε := by linarith

end Core

section Weight

variable {α : Type*} {E : Type*} [NormedAddCommGroup E]

/-- A positive weight `W ≤ 1` with `∫ W dμ < ∞` on a σ-finite measure space. -/
theorem exists_weight [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] :
    ∃ W : α → ℝ≥0, Measurable W ∧ (∀ x, 0 < W x) ∧ (∀ x, W x ≤ 1) ∧
      ∫⁻ x, (W x : ℝ≥0∞) ∂μ < ∞ := by
  obtain ⟨w, hwpos, hwm, hwint⟩ := exists_pos_lintegral_lt_of_sigmaFinite μ
    (ε := 1) one_ne_zero
  refine ⟨fun x => min (w x) 1, hwm.min measurable_const, fun x => lt_min (hwpos x) one_pos,
    fun x => min_le_right _ _, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) (hwint.trans ENNReal.one_lt_top)
  exact ENNReal.coe_le_coe.2 (min_le_left (w x) 1)

variable {W : α → ℝ≥0}

/-- `W ∈ Lʳ` for `1 ≤ r < ∞`. -/
theorem memLp_weight [MeasurableSpace α] {μ : Measure α} (hWm : Measurable W)
    (hW1 : ∀ x, W x ≤ 1) (hWint : ∫⁻ x, (W x : ℝ≥0∞) ∂μ < ∞)
    {r : ℝ≥0∞} (hr : 1 ≤ r) (hr' : r ≠ ∞) : MemLp (fun x => (W x : ℝ)) r μ := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hr0 hr'
    hWm.coe_nnreal_real.aestronglyMeasurable]
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hWint
  have h1 : (1 : ℝ) ≤ r.toReal := by
    have := ENNReal.toReal_mono hr' hr
    simpa using this
  simp only [eNorm_eq_nnNorm, NNReal.nnNorm_eq]
  have : (W x : ℝ≥0∞) ≤ 1 := by exact_mod_cast hW1 x
  exact ENNReal.rpow_le_self_of_le_one this h1

theorem memLp_of_le_weight [MeasurableSpace α] {μ : Measure α} (hWm : Measurable W)
    (hW1 : ∀ x, W x ≤ 1)
    (hWint : ∫⁻ x, (W x : ℝ≥0∞) ∂μ < ∞) {r : ℝ≥0∞} (hr : 1 ≤ r) (hr' : r ≠ ∞) {φ : α → E}
    (hφ : AEStronglyMeasurable φ μ) {B : ℝ} (hB : ∀ x, ‖φ x‖ ≤ B * W x) : MemLp φ r μ := by
  refine ((memLp_weight hWm hW1 hWint hr hr').const_mul B).of_le hφ
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [norm_mul, NNReal.norm_eq]
  calc ‖φ x‖ ≤ B * W x := hB x
    _ ≤ ‖B‖ * W x := by gcongr; exact le_abs_self B

/-- Cut-off of `φ` to the set where `‖φ‖ ≤ N` and `W ≥ 1/(N+1)`. -/
def cutW (W : α → ℝ≥0) (φ : α → E) (N : ℕ) : α → E :=
  Set.indicator {x | ‖φ x‖ ≤ N ∧ ((N : ℝ) + 1)⁻¹ ≤ W x} φ

theorem stronglyMeasurable_cutW [MeasurableSpace α] (hWm : Measurable W) {φ : α → E}
    (hφ : StronglyMeasurable φ)
    (N : ℕ) : StronglyMeasurable (cutW W φ N) :=
  hφ.indicator ((measurableSet_le hφ.norm.measurable measurable_const).inter
    (measurableSet_le measurable_const hWm.coe_nnreal_real))

theorem norm_cutW_le_weight (hWpos : ∀ x, 0 < W x) (φ : α → E) (N : ℕ) (x : α) :
    ‖cutW W φ N x‖ ≤ N * ((N : ℝ) + 1) * W x := by
  unfold cutW
  by_cases hx : x ∈ {x | ‖φ x‖ ≤ N ∧ ((N : ℝ) + 1)⁻¹ ≤ W x}
  · rw [Set.indicator_of_mem hx]
    obtain ⟨h1, h2⟩ := hx
    have h3 : 1 ≤ ((N : ℝ) + 1) * W x := by
      rwa [inv_le_iff_one_le_mul₀' (by positivity)] at h2
    calc ‖φ x‖ ≤ N := h1
      _ = N * 1 := (mul_one _).symm
      _ ≤ N * (((N : ℝ) + 1) * W x) := by gcongr
      _ = _ := by ring
  · rw [Set.indicator_of_notMem hx, norm_zero]
    have := hWpos x
    positivity

theorem eventually_cutW_eq (hWpos : ∀ x, 0 < W x) (φ : α → E) (x : α) :
    ∀ᶠ N : ℕ in atTop, cutW W φ N x = φ x := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge ‖φ x‖
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (hWpos x)
  filter_upwards [eventually_ge_atTop (max N₁ N₂)] with N hN
  have hN₁' : ‖φ x‖ ≤ N := hN₁.trans (by exact_mod_cast (le_max_left _ _).trans hN)
  have hN₂' : ((N : ℝ) + 1)⁻¹ ≤ W x := by
    have : (N₂ : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
    have h4 : ((N : ℝ) + 1)⁻¹ ≤ ((N₂ : ℝ) + 1)⁻¹ := by
      apply inv_anti₀ (by positivity); linarith
    rw [one_div] at hN₂
    exact (h4.trans hN₂.le)
  simp [cutW, Set.indicator_of_mem (show x ∈ {x | ‖φ x‖ ≤ N ∧ ((N : ℝ) + 1)⁻¹ ≤ W x} from
    ⟨hN₁', hN₂'⟩)]

theorem norm_sub_cutW_le (φ : α → E) (N : ℕ) (x : α) : ‖φ x - cutW W φ N x‖ ≤ ‖φ x‖ := by
  unfold cutW
  by_cases hx : x ∈ {x | ‖φ x‖ ≤ N ∧ ((N : ℝ) + 1)⁻¹ ≤ W x}
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

/-- Functions bounded by a multiple of the weight `W` are dense in `L^q`, `1 ≤ q < ∞`. -/
theorem exists_approx_weight [MeasurableSpace α] {μ : Measure α} (hWm : Measurable W)
    (hWpos : ∀ x, 0 < W x) (hW1 : ∀ x, W x ≤ 1) (hWint : ∫⁻ x, (W x : ℝ≥0∞) ∂μ < ∞)
    {q : ℝ} (hq : 1 ≤ q) {φ : α → E} (hφ : MemLp φ (ENNReal.ofReal q) μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : α → E, AEStronglyMeasurable ψ μ ∧ (∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖ψ x‖ ≤ B * W x) ∧
      (eLpNorm (φ - ψ) (ENNReal.ofReal q) μ).toReal ≤ ε := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hQ1 : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hQ0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  set φ' := hφ.aestronglyMeasurable.mk φ with hφ'
  have hφ's : StronglyMeasurable φ' := hφ.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : φ =ᵐ[μ] φ' := hφ.aestronglyMeasurable.ae_eq_mk
  have hφ'L : MemLp φ' (ENNReal.ofReal q) μ := hφ.ae_eq hae
  set ψ : ℕ → α → E := fun N => cutW W φ' N with hψ
  have hψL : ∀ N, MemLp (ψ N) (ENNReal.ofReal q) μ := fun N =>
    memLp_of_le_weight hWm hW1 hWint hQ1 ENNReal.ofReal_ne_top
      (stronglyMeasurable_cutW hWm hφ's N).aestronglyMeasurable (norm_cutW_le_weight hWpos φ' N)
  have hint : ∀ N, (eLpNorm (φ - ψ N) (ENNReal.ofReal q) μ).toReal =
      (∫ x, ‖φ' x - ψ N x‖ ^ q ∂μ) ^ q⁻¹ := by
    intro N
    have h1 : eLpNorm (φ - ψ N) (ENNReal.ofReal q) μ = eLpNorm (φ' - ψ N) (ENNReal.ofReal q) μ :=
      eLpNorm_congr_ae (hae.sub (Filter.EventuallyEq.refl _ _))
    rw [h1, (hφ'L.sub (hψL N)).eLpNorm_eq_integral_rpow_norm hQ0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg
        (norm_nonneg _) _) _), ENNReal.toReal_ofReal hq0.le]
    rfl
  have hlim : Tendsto (fun N => ∫ x, ‖φ' x - ψ N x‖ ^ q ∂μ) atTop (𝓝 0) := by
    have hbound := hφ'L.integrable_norm_rpow hQ0 ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hq0.le] at hbound
    have := MeasureTheory.tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun N x => ‖φ' x - ψ N x‖ ^ q) (f := fun _ => 0) (fun x => ‖φ' x‖ ^ q)
      (fun N => (((hφ's.sub (stronglyMeasurable_cutW hWm hφ's N)).norm.measurable.pow_const
        q).aestronglyMeasurable)) hbound
      (fun N => Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (norm_sub_cutW_le φ' N x) hq0.le)
      (Filter.Eventually.of_forall fun x => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_cutW_eq hWpos φ' x] with N hN
        simp [ψ, hN, Real.zero_rpow hq0.ne'])
    simpa using this
  have hlim2 : Tendsto (fun N => (eLpNorm (φ - ψ N) (ENNReal.ofReal q) μ).toReal) atTop (𝓝 0) := by
    simp_rw [hint]
    have := (Real.continuousAt_rpow_const 0 q⁻¹ (Or.inr (inv_pos.2 hq0).le)).tendsto.comp hlim
    rw [Real.zero_rpow (inv_pos.2 hq0).ne'] at this
    exact this
  obtain ⟨N, hN⟩ := (hlim2.eventually (ge_mem_nhds hε)).exists
  exact ⟨ψ N, (stronglyMeasurable_cutW hWm hφ's N).aestronglyMeasurable,
    ⟨N * ((N : ℝ) + 1), by positivity, norm_cutW_le_weight hWpos φ' N⟩, hN⟩

end Weight

section Transfer

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q : ℝ}

theorem le_pow_of_le_mul_rpow (hpq : p.HolderConjugate q) {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (h : a ≤ C * a ^ q⁻¹) : a ≤ C ^ p := by
  rcases ha.eq_or_lt with rfl | hapos
  · exact Real.rpow_nonneg hC _
  have hq : 0 < a ^ q⁻¹ := Real.rpow_pos_of_pos hapos _
  have h1 : a = a ^ p⁻¹ * a ^ q⁻¹ := by
    rw [← Real.rpow_add hapos, hpq.inv_add_inv_eq_one, Real.rpow_one]
  have h2 : a ^ p⁻¹ ≤ C := by
    refine le_of_mul_le_mul_right ?_ hq
    calc a ^ p⁻¹ * a ^ q⁻¹ = a := h1.symm
      _ ≤ C * a ^ q⁻¹ := h
  calc a = (a ^ p⁻¹) ^ p := by rw [← Real.rpow_mul ha, inv_mul_cancel₀ hpq.pos.ne', Real.rpow_one]
    _ ≤ C ^ p := Real.rpow_le_rpow (Real.rpow_nonneg ha _) h2 hpq.pos.le

omit [MeasurableSpace α] in
theorem norm_dualPow_cutW_le {W : α → ℝ≥0} (hp : 1 < p) (φ : α → E) (N : ℕ) (x : α) :
    ‖dualPow p (cutW W φ N x)‖ ≤ (N : ℝ) ^ (p - 1) * ((N : ℝ) + 1) * W x := by
  unfold cutW
  by_cases hx : x ∈ {x | ‖φ x‖ ≤ N ∧ ((N : ℝ) + 1)⁻¹ ≤ W x}
  · rw [Set.indicator_of_mem hx, norm_dualPow hp]
    obtain ⟨h1, h2⟩ := hx
    have h3 : 1 ≤ ((N : ℝ) + 1) * W x := by
      rwa [inv_le_iff_one_le_mul₀' (by positivity)] at h2
    calc ‖φ x‖ ^ (p - 1) ≤ (N : ℝ) ^ (p - 1) :=
          Real.rpow_le_rpow (norm_nonneg _) h1 (sub_pos.2 hp).le
      _ = (N : ℝ) ^ (p - 1) * 1 := (mul_one _).symm
      _ ≤ (N : ℝ) ^ (p - 1) * (((N : ℝ) + 1) * W x) := by gcongr
      _ = _ := by ring
  · rw [Set.indicator_of_notMem hx]
    have : dualPow p (0 : E) = 0 := by simp [dualPow]
    rw [this, norm_zero]
    positivity

omit [MeasurableSpace α] [InnerProductSpace ℝ E] in
theorem cutW_eq_zero_of_not_mem {W : α → ℝ≥0} {φ : α → E} {N : ℕ} {x : α}
    (hx : x ∉ {x | ‖φ x‖ ≤ N ∧ ((N : ℝ) + 1)⁻¹ ≤ W x}) : cutW W φ N x = 0 := by
  simp [cutW, Set.indicator_of_notMem hx]

omit [MeasurableSpace α] [InnerProductSpace ℝ E] in
theorem cutW_eq_of_mem {W : α → ℝ≥0} {φ : α → E} {N : ℕ} {x : α}
    (hx : x ∈ {x | ‖φ x‖ ≤ N ∧ ((N : ℝ) + 1)⁻¹ ≤ W x}) : cutW W φ N x = φ x := by
  simp [cutW, Set.indicator_of_mem hx]

/-- **Weak compactness in `Lᵖ`, `1 < p < ∞`** (generic σ-finite measure, strongly measurable
representatives). -/
theorem exists_weak_subseq_of_stronglyMeasurable [SigmaFinite μ] [FiniteDimensional ℝ E]
    (hpq : p.HolderConjugate q) {g : ℕ → α → E} (hgm : ∀ k, StronglyMeasurable (g k))
    (hg : ∀ k, MemLp (g k) (ENNReal.ofReal p) μ) {C : ℝ}
    (hC : ∀ k, (eLpNorm (g k) (ENNReal.ofReal p) μ).toReal ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : α → E, MemLp G (ENNReal.ofReal p) μ ∧
      (eLpNorm G (ENNReal.ofReal p) μ).toReal ≤ C ∧
      ∀ ψ : α → E, MemLp ψ (ENNReal.ofReal q) μ →
        Tendsto (fun k => ∫ x, ⟪g (φ k) x, ψ x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪G x, ψ x⟫ ∂μ)) := by
  have hp : 1 < p := hpq.lt
  have hq : 1 < q := hpq.symm.lt
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg.trans (hC 0)
  obtain ⟨W, hWm, hWpos, hW1, hWint⟩ := exists_weight μ
  set ν : Measure α := μ.withDensity (fun x => (W x : ℝ≥0∞)) with hν
  have hνμ : ν ≤ μ := by
    calc ν ≤ μ.withDensity 1 := withDensity_mono (Filter.Eventually.of_forall fun x => by
          simpa using (show (W x : ℝ≥0∞) ≤ 1 by exact_mod_cast hW1 x))
      _ = μ := withDensity_one
  have hνac : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have : IsFiniteMeasure ν := ⟨by
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hWint⟩
  have hgν : ∀ k, MemLp (g k) (ENNReal.ofReal p) ν := fun k => (hg k).mono_measure hνμ
  have hCν : ∀ k, (eLpNorm (g k) (ENNReal.ofReal p) ν).toReal ≤ C := fun k =>
    (ENNReal.toReal_mono (hg k).eLpNorm_lt_top.ne (eLpNorm_mono_measure _ hνμ)).trans (hC k)
  obtain ⟨φ, hφ, G₁, hG₁, hlimν⟩ := exists_subseq_weak_integrable hp hgm hgν hCν
  set G : α → E := hG₁.aestronglyMeasurable.mk G₁ with hGdef
  have hGsm : StronglyMeasurable G := hG₁.aestronglyMeasurable.stronglyMeasurable_mk
  have hGae : G₁ =ᵐ[ν] G := hG₁.aestronglyMeasurable.ae_eq_mk
  -- tests in the weight class
  have htest : ∀ φt : α → E, AEStronglyMeasurable φt μ → ∀ B : ℝ, 0 ≤ B →
      (∀ x, ‖φt x‖ ≤ B * W x) →
      Tendsto (fun k => ∫ x, ⟪g (φ k) x, φt x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪G x, φt x⟫ ∂μ)) := by
    intro φt hφt B hB0 hB
    set ψ : α → E := fun x => ((W x : ℝ))⁻¹ • φt x with hψ
    have hψm : AEStronglyMeasurable ψ ν :=
      ((hWm.coe_nnreal_real.inv.aestronglyMeasurable).smul hφt).mono_ac hνac
    have hψB : ∀ x, ‖ψ x‖ ≤ B := by
      intro x
      have hw : (0 : ℝ) < W x := by exact_mod_cast hWpos x
      rw [hψ]; simp only
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hw.le]
      calc (W x : ℝ)⁻¹ * ‖φt x‖ ≤ (W x : ℝ)⁻¹ * (B * W x) := by gcongr; exact hB x
        _ = B := by field_simp
    have hconv : ∀ f : α → E, ∫ x, ⟪f x, ψ x⟫ ∂ν = ∫ x, ⟪f x, φt x⟫ ∂μ := by
      intro f
      rw [hν, integral_withDensity_eq_integral_smul hWm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have hw : (W x : ℝ) ≠ 0 := by exact_mod_cast (hWpos x).ne'
      simp only [hψ, NNReal.smul_def, smul_eq_mul, real_inner_smul_right]
      field_simp
    have hG' : ∫ x, ⟪G₁ x, ψ x⟫ ∂ν = ∫ x, ⟪G x, ψ x⟫ ∂ν :=
      integral_congr_ae (hGae.mono fun x hx => by simp [hx])
    have := hlimν ψ hψm B hB0 hψB
    rw [hG'] at this
    simp_rw [hconv] at this
    exact this
  -- `Lᵖ` bound for `G`
  have hQ1 : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq.le
  have hP1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp.le
  have hP0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  set GN : ℕ → α → E := fun N => cutW W G N with hGN
  have hGNsm : ∀ N, StronglyMeasurable (GN N) := fun N => stronglyMeasurable_cutW hWm hGsm N
  have hGNL : ∀ r : ℝ≥0∞, 1 ≤ r → r ≠ ∞ → ∀ N, MemLp (GN N) r μ := fun r h1 h2 N =>
    memLp_of_le_weight hWm hW1 hWint h1 h2 (hGNsm N).aestronglyMeasurable
      (norm_cutW_le_weight hWpos G N)
  have ha : ∀ N, ∫ x, ‖GN N x‖ ^ p ∂μ ≤ C ^ p := by
    intro N
    set a := ∫ x, ‖GN N x‖ ^ p ∂μ with ha_def
    have ha0 : 0 ≤ a := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
    have hψNL : MemLp (fun x => dualPow p (GN N x)) (ENNReal.ofReal q) μ :=
      memLp_dualPow hpq (hGNL _ hP1 ENNReal.ofReal_ne_top N)
    have hid : ∫ x, ⟪G x, dualPow p (GN N x)⟫ ∂μ = a := by
      rw [ha_def, ← integral_inner_dualPow hp (GN N)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ {x | ‖G x‖ ≤ N ∧ ((N : ℝ) + 1)⁻¹ ≤ W x}
      · simp only [hGN, cutW_eq_of_mem hx]
      · simp only [hGN, cutW_eq_zero_of_not_mem hx]
        simp [dualPow]
    have hbd : ∀ k, ‖∫ x, ⟪g (φ k) x, dualPow p (GN N x)⟫ ∂μ‖ ≤ C * a ^ q⁻¹ := by
      intro k
      refine (norm_integral_inner_le hpq (hg _) hψNL).trans ?_
      rw [toReal_eLpNorm_dualPow hpq (hGNL _ hP1 ENNReal.ofReal_ne_top N)]
      exact mul_le_mul_of_nonneg_right (hC _) (Real.rpow_nonneg ha0 _)
    have hlim := htest (fun x => dualPow p (GN N x)) hψNL.aestronglyMeasurable
      ((N : ℝ) ^ (p - 1) * ((N : ℝ) + 1)) (by positivity) (norm_dualPow_cutW_le hp G N)
    rw [hid] at hlim
    have h1 : a ≤ C * a ^ q⁻¹ := by
      have := le_of_tendsto hlim.norm (Filter.Eventually.of_forall hbd)
      rwa [Real.norm_of_nonneg ha0] at this
    exact le_pow_of_le_mul_rpow hpq ha0 hC0 h1
  have hlint : ∫⁻ x, ‖G x‖ₑ ^ p ∂μ ≤ ENNReal.ofReal (C ^ p) := by
    calc ∫⁻ x, ‖G x‖ₑ ^ p ∂μ = ∫⁻ x, liminf (fun N => ‖GN N x‖ₑ ^ p) atTop ∂μ := by
          refine lintegral_congr fun x => (Tendsto.liminf_eq ?_).symm
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_cutW_eq hWpos G x] with N hN
          simp only [hGN, hN]
      _ ≤ liminf (fun N => ∫⁻ x, ‖GN N x‖ₑ ^ p ∂μ) atTop :=
          lintegral_liminf_le fun N => (hGNsm N).eNorm.pow_const _
      _ ≤ ENNReal.ofReal (C ^ p) := by
          refine liminf_le_of_frequently_le' (Filter.Eventually.of_forall fun N => ?_).frequently
          have hi := (hGNL _ hP1 ENNReal.ofReal_ne_top N).integrable_norm_rpow hP0
            ENNReal.ofReal_ne_top
          rw [ENNReal.toReal_ofReal hp0.le] at hi
          have : ∫⁻ x, ‖GN N x‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ x, ‖GN N x‖ ^ p ∂μ) := by
            rw [ofReal_integral_eq_lintegral_ofReal hi
              (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)]
            refine lintegral_congr fun x => ?_
            rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
          rw [this]
          exact ENNReal.ofReal_le_ofReal (ha N)
  have hGnorm : eLpNorm G (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 ENNReal.ofReal_ne_top
      hGsm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    calc (∫⁻ x, ‖G x‖ₑ ^ p ∂μ) ^ (1 / p) ≤ (ENNReal.ofReal (C ^ p)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hlint (by positivity)
      _ = ENNReal.ofReal C := by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC0 _) (by positivity),
            ← Real.rpow_mul hC0, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hGL : MemLp G (ENNReal.ofReal p) μ := lt_of_le_of_lt hGnorm ENNReal.ofReal_lt_top
  refine ⟨φ, hφ, G, hGL, ENNReal.toReal_le_of_le_ofReal hC0 hGnorm, fun ψ hψ => ?_⟩
  refine tendsto_integral_inner_of_dense hpq (g := fun k => g (φ k)) (fun k => hg _) hGL
    (fun k => hC _)
    {ψ | AEStronglyMeasurable ψ μ ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖ψ x‖ ≤ B * W x} ?_ ?_ hψ
  · rintro ψ ⟨hm, B, hB0, hB⟩
    exact ⟨memLp_of_le_weight hWm hW1 hWint hQ1 ENNReal.ofReal_ne_top hm hB,
      htest ψ hm B hB0 hB⟩
  · intro φ' hφ' ε hε
    obtain ⟨ψ, hm, hB, h⟩ := exists_approx_weight hWm hWpos hW1 hWint hq.le hφ' hε
    exact ⟨ψ, ⟨hm, hB⟩, h⟩

/-- **Weak sequential compactness in `Lᵖ`, `1 < p < ∞`.** A sequence bounded in `Lᵖ(μ; E)`, `μ`
σ-finite and `E` finite-dimensional, has a subsequence converging weakly in `Lᵖ` to some `G` with
`‖G‖ₚ ≤ C`. -/
theorem exists_weak_subseq [SigmaFinite μ] [FiniteDimensional ℝ E]
    (hpq : p.HolderConjugate q) {g : ℕ → α → E}
    (hg : ∀ k, MemLp (g k) (ENNReal.ofReal p) μ) {C : ℝ}
    (hC : ∀ k, (eLpNorm (g k) (ENNReal.ofReal p) μ).toReal ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : α → E, MemLp G (ENNReal.ofReal p) μ ∧
      (eLpNorm G (ENNReal.ofReal p) μ).toReal ≤ C ∧
      ∀ ψ : α → E, MemLp ψ (ENNReal.ofReal q) μ →
        Tendsto (fun k => ∫ x, ⟪g (φ k) x, ψ x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪G x, ψ x⟫ ∂μ)) := by
  set g' : ℕ → α → E := fun k => (hg k).aestronglyMeasurable.mk (g k) with hg'
  have hae : ∀ k, g k =ᵐ[μ] g' k := fun k => (hg k).aestronglyMeasurable.ae_eq_mk
  have hg'L : ∀ k, MemLp (g' k) (ENNReal.ofReal p) μ := fun k => (hg k).ae_eq (hae k)
  have hC' : ∀ k, (eLpNorm (g' k) (ENNReal.ofReal p) μ).toReal ≤ C := fun k => by
    rw [← eLpNorm_congr_ae (hae k)]; exact hC k
  obtain ⟨φ, hφ, G, hGL, hGn, hlim⟩ := exists_weak_subseq_of_stronglyMeasurable hpq
    (fun k => (hg k).aestronglyMeasurable.stronglyMeasurable_mk) hg'L hC'
  refine ⟨φ, hφ, G, hGL, hGn, fun ψ hψ => ?_⟩
  refine (hlim ψ hψ).congr fun k => ?_
  exact integral_congr_ae ((hae (φ k)).mono fun x hx => congrArg (fun v => ⟪v, ψ x⟫) hx.symm)

end Transfer

end GMTFoundations
