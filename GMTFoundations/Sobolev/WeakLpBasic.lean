/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Defs.FreeDiscontinuity
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weak `Lᵖ` convergence: Hölder pairing and duality tools

Generic measure-space tools for the study of `TendstoWeakLp` (see `Sobolev/WeakLp.lean`).
Throughout, `p q : ℝ` are Hölder conjugate, `1 < p`, and `Lᵖ` is `MemLp · (ENNReal.ofReal p) μ`.

* `norm_integral_inner_le`: Hölder's inequality `|∫ ⟪f, φ⟫| ≤ ‖f‖ₚ ‖φ‖_q`.
* `dualPow`: the norming map `v ↦ ‖v‖^{p-2} v`; for `d ∈ Lᵖ` it gives `dualPow ∘ d ∈ L^q` with
  `∫ ⟪d, dualPow d⟫ = ∫ ‖d‖ᵖ` and `‖dualPow ∘ d‖_q = (∫ ‖d‖ᵖ)^{1/q}`; `mul_inner_dualPow_le` is
  the convexity inequality `p ⟪dualPow v, w⟫ ≤ ‖w‖ᵖ + (p-1)‖v‖ᵖ`.
* `ae_eq_zero_of_forall_integral_inner`: a function in `Lᵖ` that integrates to `0` against all of
  `L^q` vanishes.
* `tendsto_integral_inner_of_dense`: for a norm-bounded sequence, convergence of the pairings on a
  dense set of tests gives convergence on all of `L^q`.
* `tendsto_toReal_eLpNorm_zero_of_dominated`: dominated convergence in `L^q`.
* `exists_strictMono_forall_of_subseq`: the diagonal subsequence argument.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace NNReal

@[expose] public noncomputable section

namespace GMTFoundations

section Holder

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q : ℝ}

/-- Hölder's inequality for the inner-product pairing of `Lᵖ` and `L^q`, in `eLpNorm` form. -/
theorem eLpNorm_inner_le (hpq : p.HolderConjugate q) {f φ : α → E}
    (hf : AEStronglyMeasurable f μ) (hφ : AEStronglyMeasurable φ μ) :
    eLpNorm (fun x => ⟪f x, φ x⟫) 1 μ ≤
      eLpNorm f (ENNReal.ofReal p) μ * eLpNorm φ (ENNReal.ofReal q) μ := by
  have := hpq.ennrealOfReal
  have := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := ENNReal.ofReal p) (q := ENNReal.ofReal q)
    (r := 1) (fun a b : E => ⟪a, b⟫) 1 continuous_inner hf hφ
    (Filter.Eventually.of_forall fun x => by simpa using norm_inner_le_norm (𝕜 := ℝ) (f x) (φ x))
  simpa using this

theorem integrable_inner_of_memLp_holder (hpq : p.HolderConjugate q) {f φ : α → E}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hφ : MemLp φ (ENNReal.ofReal q) μ) :
    Integrable (fun x => ⟪f x, φ x⟫) μ := by
  have hm : AEStronglyMeasurable (fun x => ⟪f x, φ x⟫) μ :=
    hf.aestronglyMeasurable.inner hφ.aestronglyMeasurable
  have := eLpNorm_inner_le hpq hf.aestronglyMeasurable hφ.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hm] at this
  refine ⟨hm, ?_⟩
  exact (hasFiniteIntegral_iff_eNorm.2 (this.trans_lt
    (ENNReal.mul_lt_top hf.eLpNorm_lt_top hφ.eLpNorm_lt_top)))

/-- **Hölder's inequality** for `∫ ⟪f, φ⟫`. -/
theorem norm_integral_inner_le (hpq : p.HolderConjugate q) {f φ : α → E}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hφ : MemLp φ (ENNReal.ofReal q) μ) :
    ‖∫ x, ⟪f x, φ x⟫ ∂μ‖ ≤
      (eLpNorm f (ENNReal.ofReal p) μ).toReal * (eLpNorm φ (ENNReal.ofReal q) μ).toReal := by
  have hint := integrable_inner_of_memLp_holder hpq hf hφ
  have h1 : ‖∫ x, ⟪f x, φ x⟫ ∂μ‖ ≤ (eLpNorm (fun x => ⟪f x, φ x⟫) 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable]
    exact norm_integral_le_integral_norm _
  refine h1.trans ?_
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_lt_top.ne hφ.eLpNorm_lt_top.ne)
    (eLpNorm_inner_le hpq hf.aestronglyMeasurable hφ.aestronglyMeasurable)

end Holder

section DualPower

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q : ℝ}

/-- The norming map `v ↦ ‖v‖^{p-2} v`: it sends `Lᵖ` to `L^q` and `⟪v, dualPow p v⟫ = ‖v‖ᵖ`. -/
def dualPow (p : ℝ) (v : E) : E := ‖v‖ ^ (p - 2) • v

theorem norm_dualPow (hp : 1 < p) (v : E) : ‖dualPow p v‖ = ‖v‖ ^ (p - 1) := by
  by_cases hv : v = 0
  · simp [dualPow, hv, Real.zero_rpow (sub_pos.2 hp).ne']
  · have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
    rw [dualPow, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
      ← Real.rpow_add_one hpos.ne']
    ring_nf

theorem inner_dualPow (hp : 1 < p) (v : E) : ⟪v, dualPow p v⟫ = ‖v‖ ^ p := by
  by_cases hv : v = 0
  · simp [dualPow, hv, Real.zero_rpow (zero_lt_one.trans hp).ne']
  · have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
    rw [dualPow, real_inner_smul_right, real_inner_self_eq_norm_sq, ← Real.rpow_natCast,
      ← Real.rpow_add hpos]
    norm_num

theorem continuous_dualPow (hp : 1 < p) : Continuous (dualPow (E := E) p) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : v = 0
  · subst hv
    rw [ContinuousAt, show dualPow p (0 : E) = 0 by simp [dualPow],
      tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Tendsto (fun w : E => ‖w‖ ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      have := (Real.continuous_rpow_const (sub_pos.2 hp).le).tendsto 0
      rw [Real.zero_rpow (sub_pos.2 hp).ne'] at this
      exact this.comp (by simpa using continuous_norm.tendsto (0 : E))
    refine h0.congr fun w => ?_
    exact (norm_dualPow hp w).symm
  · have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
    unfold dualPow
    exact ((continuous_norm.continuousAt.rpow_const (Or.inl hpos.ne')).smul continuousAt_id)

theorem memLp_dualPow (hpq : p.HolderConjugate q) {d : α → E}
    (hd : MemLp d (ENNReal.ofReal p) μ) :
    MemLp (fun x => dualPow p (d x)) (ENNReal.ofReal q) μ := by
  have hp : 1 < p := hpq.lt
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have h1 := hd.norm_rpow_div (ENNReal.ofReal (p - 1))
  rw [ENNReal.toReal_ofReal hp1.le, ← ENNReal.ofReal_div_of_pos hp1, ← hpq.conjugate_eq] at h1
  refine h1.of_le ((continuous_dualPow hp).comp_aestronglyMeasurable hd.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_dualPow hp, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

theorem integral_inner_dualPow (hp : 1 < p) (d : α → E) :
    ∫ x, ⟪d x, dualPow p (d x)⟫ ∂μ = ∫ x, ‖d x‖ ^ p ∂μ :=
  integral_congr_ae (Filter.Eventually.of_forall fun x => inner_dualPow hp (d x))

theorem toReal_eLpNorm_dualPow (hpq : p.HolderConjugate q) {d : α → E}
    (hd : MemLp d (ENNReal.ofReal p) μ) :
    (eLpNorm (fun x => dualPow p (d x)) (ENNReal.ofReal q) μ).toReal =
      (∫ x, ‖d x‖ ^ p ∂μ) ^ q⁻¹ := by
  have hp : 1 < p := hpq.lt
  have hq0 : 0 < q := hpq.symm.pos
  rw [(memLp_dualPow hpq hd).eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hq0).ne'
      ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg
      (norm_nonneg _) _) _), ENNReal.toReal_ofReal hq0.le]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [norm_dualPow hp, ← Real.rpow_mul (norm_nonneg _), hpq.sub_one_mul_conj]

/-- A function in `Lᵖ` which pairs to zero with every function in `L^q` vanishes a.e. -/
theorem ae_eq_zero_of_forall_integral_inner (hpq : p.HolderConjugate q) {d : α → E}
    (hd : MemLp d (ENNReal.ofReal p) μ)
    (h : ∀ φ : α → E, MemLp φ (ENNReal.ofReal q) μ → ∫ x, ⟪d x, φ x⟫ ∂μ = 0) :
    d =ᵐ[μ] 0 := by
  have h0 : ∫ x, ‖d x‖ ^ p ∂μ = 0 := by
    rw [← integral_inner_dualPow hpq.lt]
    exact h _ (memLp_dualPow hpq hd)
  have hi := hd.integrable_norm_rpow (ENNReal.ofReal_pos.2 hpq.pos).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hpq.pos.le] at hi
  have := (integral_eq_zero_iff_of_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _) hi).1 h0
  filter_upwards [this] with x hx
  have : ‖d x‖ ^ p = 0 := hx
  have h2 := (Real.rpow_eq_zero (norm_nonneg _) hpq.pos.ne').1 this
  simpa using h2

/-- Convexity of `v ↦ ‖v‖ᵖ` in the form `p ⟪‖v‖^{p-2} v, w⟫ ≤ ‖w‖ᵖ + (p - 1) ‖v‖ᵖ`
(Young's inequality). -/
theorem mul_inner_dualPow_le (hpq : p.HolderConjugate q) (v w : E) :
    p * ⟪dualPow p v, w⟫ ≤ ‖w‖ ^ p + (p - 1) * ‖v‖ ^ p := by
  have hp : 1 < p := hpq.lt
  have h1 : ⟪dualPow p v, w⟫ ≤ ‖w‖ * ‖v‖ ^ (p - 1) := by
    calc ⟪dualPow p v, w⟫ ≤ ‖dualPow p v‖ * ‖w‖ := real_inner_le_norm _ _
      _ = ‖w‖ * ‖v‖ ^ (p - 1) := by rw [norm_dualPow hp, mul_comm]
  have h2 := Real.young_inequality_of_nonneg (norm_nonneg w)
    (Real.rpow_nonneg (norm_nonneg v) (p - 1)) hpq
  rw [← Real.rpow_mul (norm_nonneg v), hpq.sub_one_mul_conj] at h2
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have h3 : p * (‖w‖ ^ p / p + ‖v‖ ^ p / q) = ‖w‖ ^ p + (p - 1) * ‖v‖ ^ p := by
    rw [← hpq.div_conj_eq_sub_one]
    field_simp
  calc p * ⟪dualPow p v, w⟫ ≤ p * (‖w‖ * ‖v‖ ^ (p - 1)) := by gcongr
    _ ≤ p * (‖w‖ ^ p / p + ‖v‖ ^ p / q) := by gcongr
    _ = _ := h3

omit [InnerProductSpace ℝ E] in
/-- `∫⁻ ‖f‖ₑᵖ = ofReal (∫ ‖f‖ᵖ)` for `f ∈ Lᵖ`. -/
theorem lintegral_enorm_rpow_eq_ofReal_integral (hp : 0 < p) {f : α → E}
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ x, ‖f x‖ ^ p ∂μ) := by
  have hi := hf.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hi
  rw [ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)]
  refine lintegral_congr fun x => ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

end DualPower

section Approx

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p q : ℝ}

/-- Testing against a dense set of functions suffices for a norm-bounded sequence: if
`‖g k‖ₚ ≤ C`, `g₀ ∈ Lᵖ`, and `∫ ⟪g k, ψ⟫ → ∫ ⟪g₀, ψ⟫` for all `ψ` in a set `D` that is dense in
`L^q`, then the same holds for every `φ ∈ L^q`. -/
theorem tendsto_integral_inner_of_dense (hpq : p.HolderConjugate q) {g : ℕ → α → E} {g₀ : α → E}
    (hg : ∀ k, MemLp (g k) (ENNReal.ofReal p) μ) (hg₀ : MemLp g₀ (ENNReal.ofReal p) μ) {C : ℝ}
    (hC : ∀ k, (eLpNorm (g k) (ENNReal.ofReal p) μ).toReal ≤ C) (D : Set (α → E))
    (hD : ∀ ψ ∈ D, MemLp ψ (ENNReal.ofReal q) μ ∧
      Tendsto (fun k => ∫ x, ⟪g k x, ψ x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪g₀ x, ψ x⟫ ∂μ)))
    (hdense : ∀ φ : α → E, MemLp φ (ENNReal.ofReal q) μ → ∀ ε > 0, ∃ ψ ∈ D,
      (eLpNorm (φ - ψ) (ENNReal.ofReal q) μ).toReal ≤ ε)
    {φ : α → E} (hφ : MemLp φ (ENNReal.ofReal q) μ) :
    Tendsto (fun k => ∫ x, ⟪g k x, φ x⟫ ∂μ) atTop (𝓝 (∫ x, ⟪g₀ x, φ x⟫ ∂μ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K : ℝ := max C 0 + (eLpNorm g₀ (ENNReal.ofReal p) μ).toReal + 1 with hK
  have hKpos : 0 < K := by
    have := ENNReal.toReal_nonneg (a := eLpNorm g₀ (ENNReal.ofReal p) μ)
    have := le_max_right C 0
    linarith
  obtain ⟨ψ, hψD, hψ⟩ := hdense φ hφ (ε / 3 / K) (by positivity)
  obtain ⟨hψq, hψt⟩ := hD ψ hψD
  have hdiff : MemLp (φ - ψ) (ENNReal.ofReal q) μ := hφ.sub hψq
  -- the error terms
  have key : ∀ f : α → E, MemLp f (ENNReal.ofReal p) μ →
      (eLpNorm f (ENNReal.ofReal p) μ).toReal ≤ K →
      ‖∫ x, ⟪f x, φ x⟫ ∂μ - ∫ x, ⟪f x, ψ x⟫ ∂μ‖ ≤ ε / 3 := by
    intro f hf hfK
    have : ∫ x, ⟪f x, φ x⟫ ∂μ - ∫ x, ⟪f x, ψ x⟫ ∂μ = ∫ x, ⟪f x, (φ - ψ) x⟫ ∂μ := by
      rw [← integral_sub (integrable_inner_of_memLp_holder hpq hf hφ)
        (integrable_inner_of_memLp_holder hpq hf hψq)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [inner_sub_right]
    rw [this]
    refine (norm_integral_inner_le hpq hf hdiff).trans ?_
    calc _ ≤ K * (ε / 3 / K) := by
          gcongr
      _ = ε / 3 := by field_simp
  have hgK : ∀ k, (eLpNorm (g k) (ENNReal.ofReal p) μ).toReal ≤ K := fun k => by
    have := ENNReal.toReal_nonneg (a := eLpNorm g₀ (ENNReal.ofReal p) μ)
    have := le_max_left C 0
    linarith [hC k]
  have hg₀K : (eLpNorm g₀ (ENNReal.ofReal p) μ).toReal ≤ K := by
    have := le_max_right C 0
    linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hψt (ε / 3) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  have h1 := key _ (hg k) (hgK k)
  have h2 := key _ hg₀ hg₀K
  have h3 := hN k hk
  rw [Real.dist_eq] at h3 ⊢
  rw [← Real.norm_eq_abs] at h3 ⊢
  calc ‖∫ x, ⟪g k x, φ x⟫ ∂μ - ∫ x, ⟪g₀ x, φ x⟫ ∂μ‖
      = ‖(∫ x, ⟪g k x, φ x⟫ ∂μ - ∫ x, ⟪g k x, ψ x⟫ ∂μ) +
          ((∫ x, ⟪g k x, ψ x⟫ ∂μ - ∫ x, ⟪g₀ x, ψ x⟫ ∂μ) -
            (∫ x, ⟪g₀ x, φ x⟫ ∂μ - ∫ x, ⟪g₀ x, ψ x⟫ ∂μ))‖ := by congr 1; ring
    _ ≤ ‖∫ x, ⟪g k x, φ x⟫ ∂μ - ∫ x, ⟪g k x, ψ x⟫ ∂μ‖ +
          (‖∫ x, ⟪g k x, ψ x⟫ ∂μ - ∫ x, ⟪g₀ x, ψ x⟫ ∂μ‖ +
            ‖∫ x, ⟪g₀ x, φ x⟫ ∂μ - ∫ x, ⟪g₀ x, ψ x⟫ ∂μ‖) :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ < ε := by linarith

omit [InnerProductSpace ℝ E] in
/-- Dominated convergence in `L^q`: if `‖f k‖ ≤ ‖bd‖` with `bd ∈ L^q` and `f k → 0` a.e., then
`‖f k‖_q → 0`. -/
theorem tendsto_toReal_eLpNorm_zero_of_dominated {q : ℝ} (hq : 0 < q) {f : ℕ → α → E} {bd : α → E}
    (hf : ∀ k, AEStronglyMeasurable (f k) μ) (hbd : MemLp bd (ENNReal.ofReal q) μ)
    (hle : ∀ k, ∀ᵐ x ∂μ, ‖f k x‖ ≤ ‖bd x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (𝓝 0)) :
    Tendsto (fun k => (eLpNorm (f k) (ENNReal.ofReal q) μ).toReal) atTop (𝓝 0) := by
  have hQ0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  have hfL : ∀ k, MemLp (f k) (ENNReal.ofReal q) μ := fun k => hbd.of_le (hf k) (hle k)
  have hint := hbd.integrable_norm_rpow hQ0 ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hq.le] at hint
  have hlim' : Tendsto (fun k => ∫ x, ‖f k x‖ ^ q ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun k x => ‖f k x‖ ^ q) (f := fun _ => 0) (fun x => ‖bd x‖ ^ q)
      (fun k => ((hf k).norm.aemeasurable.pow_const q).aestronglyMeasurable) hint
      (fun k => (hle k).mono fun x hx => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _) hx hq.le)
      (hlim.mono fun x hx => by
        have := ((Real.continuous_rpow_const hq.le).tendsto 0).comp (by simpa using hx.norm)
        rw [Real.zero_rpow hq.ne'] at this
        exact this)
    simpa using this
  have h2 := (Real.continuousAt_rpow_const 0 q⁻¹ (Or.inr (inv_pos.2 hq).le)).tendsto.comp hlim'
  rw [Real.zero_rpow (inv_pos.2 hq).ne'] at h2
  refine h2.congr fun k => ?_
  simp only [Function.comp]
  rw [(hfL k).eLpNorm_eq_integral_rpow_norm hQ0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg
      (norm_nonneg _) _) _), ENNReal.toReal_ofReal hq.le]

end Approx

section Diagonal

/-- **Diagonal subsequence.** Suppose `P m s` says that the subsequence indexed by `s : ℕ → ℕ`
has the `m`-th property, `P m` is stable under passing to subsequences, under dropping finitely
many initial terms, and every strictly increasing `s` has a subsequence with `P m`. Then one
strictly increasing `φ` satisfies all `P m`. -/
theorem exists_strictMono_forall_of_subseq (P : ℕ → (ℕ → ℕ) → Prop)
    (hsub : ∀ (m : ℕ) (s t : ℕ → ℕ), StrictMono t → P m s → P m (s ∘ t))
    (hshift : ∀ (m : ℕ) (s : ℕ → ℕ), P m (fun k => s (k + m)) → P m s)
    (hex : ∀ (m : ℕ) (s : ℕ → ℕ), StrictMono s → ∃ t, StrictMono t ∧ P m (s ∘ t)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, P m φ := by
  classical
  -- stage sequences `σ m`, with `σ (m+1) = σ m ∘ t`
  have hstep : ∀ (m : ℕ) (s : {s : ℕ → ℕ // StrictMono s}),
      ∃ s' : {s : ℕ → ℕ // StrictMono s}, (∃ t, StrictMono t ∧ s'.1 = s.1 ∘ t) ∧ P m s'.1 := by
    intro m s
    obtain ⟨t, ht, hP⟩ := hex m s.1 s.2
    exact ⟨⟨s.1 ∘ t, s.2.comp ht⟩, ⟨t, ht, rfl⟩, hP⟩
  choose step hstep1 hstep2 using hstep
  let σ : ℕ → {s : ℕ → ℕ // StrictMono s} := fun m =>
    Nat.rec (motive := fun _ => {s : ℕ → ℕ // StrictMono s}) (step 0 ⟨id, strictMono_id⟩)
      (fun m s => step (m + 1) s) m
  have hσ0 : σ 0 = step 0 ⟨id, strictMono_id⟩ := rfl
  have hσs : ∀ m, σ (m + 1) = step (m + 1) (σ m) := fun m => rfl
  have hPσ : ∀ m, P m (σ m).1 := by
    intro m
    cases m with
    | zero => rw [hσ0]; exact hstep2 _ _
    | succ m => rw [hσs]; exact hstep2 _ _
  have hrange : ∀ m, Set.range (σ (m + 1)).1 ⊆ Set.range (σ m).1 := by
    intro m
    obtain ⟨t, -, ht⟩ := hstep1 (m + 1) (σ m)
    rw [hσs, ht]
    exact Set.range_comp_subset_range _ _
  have hrange' : ∀ m k, m ≤ k → Set.range (σ k).1 ⊆ Set.range (σ m).1 := by
    intro m k hmk
    induction k, hmk using Nat.le_induction with
    | base => exact subset_rfl
    | succ k _ ih => exact (hrange k).trans ih
  set φ : ℕ → ℕ := fun k => (σ k).1 k with hφ
  have hmono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    obtain ⟨t, ht, he⟩ := hstep1 (k + 1) (σ k)
    change (σ k).1 k < (σ (k + 1)).1 (k + 1)
    rw [hσs, he]
    exact (σ k).2 (lt_of_lt_of_le (Nat.lt_succ_self k) (ht.id_le (k + 1)))
  refine ⟨φ, hmono, fun m => hshift m φ ?_⟩
  have hmem : ∀ k, φ (k + m) ∈ Set.range (σ m).1 :=
    fun k => hrange' m (k + m) (Nat.le_add_left m k) ⟨k + m, rfl⟩
  choose τ hτ using hmem
  have hτmono : StrictMono τ := by
    intro a b hab
    have : (σ m).1 (τ a) < (σ m).1 (τ b) := by
      rw [hτ a, hτ b]
      exact hmono (by omega)
    exact (σ m).2.lt_iff_lt.1 this
  have : (fun k => φ (k + m)) = (σ m).1 ∘ τ := funext fun k => (hτ k).symm
  rw [this]
  exact hsub m _ _ hτmono (hPσ m)

end Diagonal

end GMTFoundations
