/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Defs.FreeDiscontinuity
public import GMTFoundations.Measure.InMeasure
public import GMTFoundations.Sobolev.WeakLpCompact
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.Egorov

/-!
# Weak `Lᵖ` convergence, `1 < p < ∞`: compactness, uniqueness, lower semicontinuity

API for `TendstoWeakLp p U g g₀` (`Defs/FreeDiscontinuity.lean`), with
`μ = volume.restrict U`, `1 < p < ∞`, and values in a real inner product space `F`.

## Main results

* `exists_tendstoWeakLp_subseq`: a sequence bounded in `Lᵖ(U; F)`, `F` finite-dimensional (e.g.
  `Rn n`), has a weakly convergent subsequence (the generic statement for σ-finite measures is
  `exists_weak_subseq` in `Sobolev/WeakLpCompact.lean`).
* `TendstoWeakLp.unique`: uniqueness of weak limits (a.e.).
* `TendstoWeakLp.of_dense`, `exists_dense_seq_memLp`: definition bridge: for a
  norm-bounded sequence it suffices to test against a countable dense family of `L^{p'}(U)`.
* `TendstoWeakLp.smul_of_tendsto_ae`: if `g k ⇀ g` and `b k → b` a.e. with `|b k| ≤ B`, then
  `b k • g k ⇀ b • g`.
* `TendstoWeakLp.lintegral_rpow_le_liminf`, `TendstoWeakLp.eLpNorm_le_liminf`: weak lower
  semicontinuity of the `Lᵖ` norm.
* `TendstoWeakLp.eq_of_tendsto_ae`: a weak limit and an a.e. limit agree (Egorov, no Mazur).
* `tendstoWeakLp_indicator_of_volume_tendsto_zero`: `1_{V k} g k ⇀ 0` if `|V k ∩ U| → 0`.
* `exists_diagonal_tendstoWeakLp`: diagonal selection for weak `Lᵖ` convergence (via a countable
  dense family of tests); the in-measure analogue is in `Measure/InMeasure.lean`.

No code is adapted from TauCeti: compactness is proved from the existing weak `L²` compactness
(`Sobolev/WeakCompactness.lean`) by truncation, without the `Lᵖ` duality theorem.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace NNReal

@[expose] public noncomputable section

namespace GMTFoundations

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The Hölder conjugate `p / (p - 1)` of `p > 1`. -/
theorem holderConjugate_div_sub_one {p : ℝ} (hp : 1 < p) : p.HolderConjugate (p / (p - 1)) := by
  have := Real.HolderConjugate.conjExponent hp
  rwa [Real.conjExponent] at this

/-- **Weak sequential compactness in `Lᵖ(U; F)`, `1 < p < ∞`.** A sequence bounded in `Lᵖ(U; F)`,
with `F` finite-dimensional, has a weakly convergent subsequence. -/
theorem exists_tendstoWeakLp_subseq [FiniteDimensional ℝ F] {p : ℝ} (hp : 1 < p) {U : Set (Rn n)}
    {g : ℕ → Rn n → F} (hg : ∀ k, MemLp (g k) (ENNReal.ofReal p) (volume.restrict U))
    {C : ℝ≥0∞} (hC : C < ∞)
    (hbd : ∀ k, eLpNorm (g k) (ENNReal.ofReal p) (volume.restrict U) ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g₀ : Rn n → F, TendstoWeakLp p U (fun k => g (φ k)) g₀ := by
  obtain ⟨φ, hφ, G, hGL, -, hlim⟩ := exists_weak_subseq (μ := volume.restrict U)
    (holderConjugate_div_sub_one hp) hg (C := C.toReal)
    (fun k => ENNReal.toReal_mono hC.ne (hbd k))
  exact ⟨φ, hφ, G, fun k => hg _, hGL, ⟨C, hC, fun k => hbd _⟩, fun ψ hψ => hlim ψ hψ⟩

namespace TendstoWeakLp

variable {p : ℝ} {U : Set (Rn n)} {g : ℕ → Rn n → F} {g₀ h₀ : Rn n → F}

/-- **Uniqueness of weak limits.** -/
theorem unique (hp : 1 < p) (h₁ : TendstoWeakLp p U g g₀) (h₂ : TendstoWeakLp p U g h₀) :
    g₀ =ᵐ[volume.restrict U] h₀ := by
  obtain ⟨-, hg₀, -, ht₁⟩ := h₁
  obtain ⟨-, hh₀, -, ht₂⟩ := h₂
  have hpq := holderConjugate_div_sub_one hp
  have key := ae_eq_zero_of_forall_integral_inner hpq (hg₀.sub hh₀) (d := g₀ - h₀) (fun φ hφ => by
    have e : ∫ x in U, ⟪(g₀ - h₀) x, φ x⟫ = (∫ x in U, ⟪g₀ x, φ x⟫) - ∫ x in U, ⟪h₀ x, φ x⟫ := by
      rw [← integral_sub (integrable_inner_of_memLp_holder hpq hg₀ hφ)
        (integrable_inner_of_memLp_holder hpq hh₀ hφ)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [inner_sub_left]
    rw [e, tendsto_nhds_unique (ht₁ φ hφ) (ht₂ φ hφ), sub_self])
  filter_upwards [key] with x hx
  exact sub_eq_zero.1 hx

/-- **Weak lower semicontinuity of the `Lᵖ` norm:** `∫_U ‖g₀‖ᵖ ≤ liminf ∫_U ‖g k‖ᵖ`. -/
theorem lintegral_rpow_le_liminf (hp : 1 < p) (h : TendstoWeakLp p U g g₀) :
    ∫⁻ x in U, ‖g₀ x‖ₑ ^ p ≤ liminf (fun k => ∫⁻ x in U, ‖g k x‖ₑ ^ p) atTop := by
  obtain ⟨hg, hg₀, -, ht⟩ := h
  have hpq := holderConjugate_div_sub_one hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  set μ := volume.restrict U
  set ψ : Rn n → F := fun x => dualPow p (g₀ x) with hψ
  have hψL := memLp_dualPow hpq hg₀
  set N : ℝ := ∫ x, ‖g₀ x‖ ^ p ∂μ with hN
  have hlim := ht ψ hψL
  rw [hψ, integral_inner_dualPow hp] at hlim
  -- lower bound `b k ≤ ∫ ‖g k‖ᵖ`
  set b : ℕ → ℝ := fun k => p * (∫ x in U, ⟪g k x, ψ x⟫) - (p - 1) * N with hb
  have hbt : Tendsto b atTop (𝓝 N) := by
    have := (hlim.const_mul p).sub_const ((p - 1) * N)
    convert this using 2
    ring
  have hi : ∀ k, Integrable (fun x => ‖g k x‖ ^ p) μ := fun k => by
    have := (hg k).integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at this
  have hi₀ : Integrable (fun x => ‖g₀ x‖ ^ p) μ := by
    have := hg₀.integrable_norm_rpow (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp0.le] at this
  have hbk : ∀ k, b k ≤ ∫ x, ‖g k x‖ ^ p ∂μ := by
    intro k
    have h1 := integrable_inner_of_memLp_holder hpq (hg k) hψL
    have : b k = ∫ x, (p * ⟪g k x, ψ x⟫ - (p - 1) * ‖g₀ x‖ ^ p) ∂μ := by
      rw [integral_sub (h1.const_mul p) (hi₀.const_mul (p - 1)), integral_const_mul,
        integral_const_mul]
    rw [this]
    refine integral_mono ((h1.const_mul p).sub (hi₀.const_mul (p - 1))) (hi k) fun x => ?_
    have := mul_inner_dualPow_le hpq (g₀ x) (g k x)
    rw [real_inner_comm] at this
    simp only [hψ]
    linarith
  rw [lintegral_enorm_rpow_eq_ofReal_integral hp0 hg₀]
  simp_rw [lintegral_enorm_rpow_eq_ofReal_integral hp0 (hg _)]
  calc ENNReal.ofReal N = liminf (fun k => ENNReal.ofReal (b k)) atTop :=
        (((ENNReal.tendsto_ofReal hbt)).liminf_eq).symm
    _ ≤ _ := liminf_le_liminf (Filter.Eventually.of_forall fun k =>
        ENNReal.ofReal_le_ofReal (hbk k))

/-- **Bounded a.e.-convergent multipliers preserve weak convergence.** If `g k ⇀ g₀` weakly in
`Lᵖ(U)` and `b k → b₀` a.e. on `U` with `|b k| ≤ B`, then `b k • g k ⇀ b₀ • g₀`. -/
theorem smul_of_tendsto_ae (hp : 1 < p) (h : TendstoWeakLp p U g g₀) {b : ℕ → Rn n → ℝ}
    {b₀ : Rn n → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hbm : ∀ k, AEStronglyMeasurable (b k) (volume.restrict U))
    (hB : ∀ k, ∀ᵐ x ∂(volume.restrict U), |b k x| ≤ B)
    (hlim : ∀ᵐ x ∂(volume.restrict U), Tendsto (fun k => b k x) atTop (𝓝 (b₀ x))) :
    TendstoWeakLp p U (fun k x => b k x • g k x) (fun x => b₀ x • g₀ x) := by
  obtain ⟨hg, hg₀, ⟨C, hC, hbd⟩, ht⟩ := h
  have hpq := holderConjugate_div_sub_one hp
  set μ := volume.restrict U with hμ
  have hb₀B : ∀ᵐ x ∂μ, |b₀ x| ≤ B := by
    filter_upwards [hlim, ae_all_iff.2 hB] with x hx hxB
    exact le_of_tendsto hx.abs (Filter.Eventually.of_forall hxB)
  have hb₀m : AEStronglyMeasurable b₀ μ := aestronglyMeasurable_of_tendsto_ae atTop hbm hlim
  have hQ1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / (p - 1)) := by
    simpa using ENNReal.ofReal_le_ofReal hpq.symm.lt.le
  have hnorm : ∀ {c : ℝ} {f : Rn n → F} {b' : Rn n → ℝ}, (∀ᵐ x ∂μ, |b' x| ≤ c) →
      ∀ᵐ x ∂μ, ‖b' x • f x‖ ≤ c * ‖f x‖ := by
    intro c f b' hb'
    filter_upwards [hb'] with x hx
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hsmulL : ∀ {r : ℝ≥0∞} {f : Rn n → F} {b' : Rn n → ℝ}, MemLp f r μ →
      AEStronglyMeasurable b' μ → (∀ᵐ x ∂μ, |b' x| ≤ B) → MemLp (fun x => b' x • f x) r μ :=
    fun hf hb' hB' => hf.of_le_mul (c := B) (hb'.smul hf.aestronglyMeasurable)
      (hnorm hB')
  refine ⟨fun k => hsmulL (hg k) (hbm k) (hB k), hsmulL hg₀ hb₀m hb₀B,
    ⟨ENNReal.ofReal B * C, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC, fun k => ?_⟩, ?_⟩
  · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      ((hbm k).smul (hg k).aestronglyMeasurable) (hnorm (hB k)) _).trans ?_
    gcongr
    exact hbd k
  · intro φ hφ
    set Q := ENNReal.ofReal (p / (p - 1))
    have hφk : ∀ k, MemLp (fun x => b k x • φ x) Q μ := fun k => hsmulL hφ (hbm k) (hB k)
    have hφ₀ : MemLp (fun x => b₀ x • φ x) Q μ := hsmulL hφ hb₀m hb₀B
    have hdiffL : ∀ k, MemLp (fun x => b k x • φ x - b₀ x • φ x) Q μ := fun k =>
      (hφk k).sub hφ₀
    have e1 : ∀ k, ∫ x, ⟪b k x • g k x, φ x⟫ ∂μ =
        ∫ x, ⟪g k x, (b k x • φ x - b₀ x • φ x)⟫ ∂μ + ∫ x, ⟪g k x, b₀ x • φ x⟫ ∂μ := by
      intro k
      rw [← integral_add (integrable_inner_of_memLp_holder hpq (hg k) (hdiffL k))
        (integrable_inner_of_memLp_holder hpq (hg k) hφ₀)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    have e2 : ∫ x, ⟪b₀ x • g₀ x, φ x⟫ ∂μ = 0 + ∫ x, ⟪g₀ x, b₀ x • φ x⟫ ∂μ := by
      rw [zero_add]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [real_inner_smul_left, real_inner_smul_right]
    change Tendsto (fun k => ∫ x, ⟪b k x • g k x, φ x⟫ ∂μ) atTop
      (𝓝 (∫ x, ⟪b₀ x • g₀ x, φ x⟫ ∂μ))
    simp_rw [e1, e2]
    refine Tendsto.add ?_ (ht _ hφ₀)
    -- the error term
    have hdom := tendsto_toReal_eLpNorm_zero_of_dominated (μ := μ)
      (q := p / (p - 1)) hpq.symm.pos (f := fun k x => b k x • φ x - b₀ x • φ x)
      (bd := fun x => (2 * B) • φ x)
      (fun k => ((hbm k).smul hφ.aestronglyMeasurable).sub (hb₀m.smul hφ.aestronglyMeasurable))
      (hφ.const_smul (2 * B))
      (fun k => by
        filter_upwards [hB k, hb₀B] with x h1 h2
        rw [← sub_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * B)]
        exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (norm_nonneg _))
      (by
        filter_upwards [hlim] with x hx
        have := hx.sub_const (b₀ x)
        rw [sub_self] at this
        simpa [← sub_smul] using this.smul_const (φ x))
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
      (by simpa using hdom.const_mul C.toReal)
    exact norm_integral_inner_le hpq (hg k) (hdiffL k) |>.trans
      (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hC.ne (hbd k)) ENNReal.toReal_nonneg)

/-- Weak lower semicontinuity of the `Lᵖ` norm, in `eLpNorm` form. -/
theorem eLpNorm_le_liminf (hp : 1 < p) (h : TendstoWeakLp p U g g₀) :
    eLpNorm g₀ (ENNReal.ofReal p) (volume.restrict U) ≤
      liminf (fun k => eLpNorm (g k) (ENNReal.ofReal p) (volume.restrict U)) atTop := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hP0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have e : ∀ f : Rn n → F, AEStronglyMeasurable f (volume.restrict U) →
      eLpNorm f (ENNReal.ofReal p) (volume.restrict U) =
        (∫⁻ x in U, ‖f x‖ₑ ^ p) ^ (1 / p) := fun f hf => by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 ENNReal.ofReal_ne_top hf,
      ENNReal.toReal_ofReal hp0.le]
  rw [e g₀ h.2.1.aestronglyMeasurable]
  simp_rw [e _ (h.1 _).aestronglyMeasurable]
  have hmono : Monotone fun t : ℝ≥0∞ => t ^ (1 / p) :=
    ENNReal.monotone_rpow_of_nonneg (by positivity)
  have hcont : ∀ t : ℝ≥0∞, ContinuousAt (fun t : ℝ≥0∞ => t ^ (1 / p)) t := fun t =>
    (ENNReal.continuous_rpow_const (y := 1 / p)).continuousAt
  have := hmono.map_liminf_of_continuousAt (fun k => ∫⁻ x in U, ‖g k x‖ₑ ^ p) (F := atTop)
    (hcont _)
  refine le_of_le_of_eq ?_ this
  exact ENNReal.rpow_le_rpow (lintegral_rpow_le_liminf hp h) (by positivity)

/-- **Testing against a dense family suffices.** Let `g k` and
`g₀` be in `Lᵖ(U)` with `‖g k‖ₚ` uniformly bounded. If `∫_U ⟪g k, ψ⟫ → ∫_U ⟪g₀, ψ⟫` for all `ψ` in
a set `D` which is dense in `L^{p'}(U)`, then `g k ⇀ g₀` weakly in `Lᵖ(U)`. -/
theorem of_dense (hp : 1 < p) (hg : ∀ k, MemLp (g k) (ENNReal.ofReal p) (volume.restrict U))
    (hg₀ : MemLp g₀ (ENNReal.ofReal p) (volume.restrict U)) {C : ℝ≥0∞} (hC : C < ∞)
    (hbd : ∀ k, eLpNorm (g k) (ENNReal.ofReal p) (volume.restrict U) ≤ C)
    (D : Set (Rn n → F))
    (hD : ∀ ψ ∈ D, MemLp ψ (ENNReal.ofReal (p / (p - 1))) (volume.restrict U) ∧
      Tendsto (fun k => ∫ x in U, ⟪g k x, ψ x⟫) atTop (𝓝 (∫ x in U, ⟪g₀ x, ψ x⟫)))
    (hdense : ∀ φ : Rn n → F, MemLp φ (ENNReal.ofReal (p / (p - 1))) (volume.restrict U) →
      ∀ ε > 0, ∃ ψ ∈ D,
        (eLpNorm (φ - ψ) (ENNReal.ofReal (p / (p - 1))) (volume.restrict U)).toReal ≤ ε) :
    TendstoWeakLp p U g g₀ :=
  ⟨hg, hg₀, ⟨C, hC, hbd⟩, fun _ hφ => tendsto_integral_inner_of_dense
    (holderConjugate_div_sub_one hp)
    hg hg₀ (C := C.toReal) (fun k => ENNReal.toReal_mono hC.ne (hbd k)) D hD hdense hφ⟩

end TendstoWeakLp

omit [InnerProductSpace ℝ F] in
/-- **Absolute continuity of the `L^q` norm:** if `μ (V k) → 0` then `‖1_{V k} φ‖_q → 0`. -/
theorem tendsto_toReal_eLpNorm_indicator {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℝ}
    (hq : 0 < q) {φ : α → F} (hφ : MemLp φ (ENNReal.ofReal q) μ) {V : ℕ → Set α}
    (hV : ∀ k, MeasurableSet (V k)) (hμ : Tendsto (fun k => μ (V k)) atTop (𝓝 0)) :
    Tendsto (fun k => (eLpNorm ((V k).indicator φ) (ENNReal.ofReal q) μ).toReal) atTop (𝓝 0) := by
  have hQ0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  have hfin : ∫⁻ x, ‖φ x‖ₑ ^ q ∂μ ≠ ∞ := by
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hQ0 ENNReal.ofReal_ne_top hφ
    rw [ENNReal.toReal_ofReal hq.le] at this
    exact this.ne
  have h1 := tendsto_setLIntegral_zero hfin (l := atTop) (s := V) hμ
  have h2 : Tendsto (fun k => (∫⁻ x in V k, ‖φ x‖ₑ ^ q ∂μ) ^ (1 / q)) atTop (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := 1 / q)).tendsto 0 |>.comp h1
    rwa [ENNReal.zero_rpow_of_pos (by positivity)] at this
  have h3 : Tendsto (fun k => eLpNorm ((V k).indicator φ) (ENNReal.ofReal q) μ) atTop (𝓝 0) := by
    refine h2.congr fun k => ?_
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (hV k).nullMeasurableSet,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hQ0 ENNReal.ofReal_ne_top
        hφ.aestronglyMeasurable.restrict, ENNReal.toReal_ofReal hq.le]
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
  rwa [ENNReal.toReal_zero] at this

/-- **Weak convergence off small sets**: if `‖g k‖ₚ` is bounded and
`|V k ∩ U| → 0` then `1_{V k} g k ⇀ 0` weakly in `Lᵖ(U)`. -/
theorem tendstoWeakLp_indicator_of_volume_tendsto_zero {p : ℝ} (hp : 1 < p) {U : Set (Rn n)}
    {g : ℕ → Rn n → F} (hg : ∀ k, MemLp (g k) (ENNReal.ofReal p) (volume.restrict U))
    {C : ℝ≥0∞} (hC : C < ∞)
    (hbd : ∀ k, eLpNorm (g k) (ENNReal.ofReal p) (volume.restrict U) ≤ C)
    {V : ℕ → Set (Rn n)} (hV : ∀ k, MeasurableSet (V k))
    (hvol : Tendsto (fun k => volume (V k ∩ U)) atTop (𝓝 0)) :
    TendstoWeakLp p U (fun k => (V k).indicator (g k)) 0 := by
  have hpq := holderConjugate_div_sub_one hp
  set μ := volume.restrict U with hμ
  have hvol' : Tendsto (fun k => μ (V k)) atTop (𝓝 0) := by
    refine hvol.congr fun k => ?_
    rw [hμ, Measure.restrict_apply (hV k)]
  refine ⟨fun k => (hg k).indicator (hV k).nullMeasurableSet, by simp,
    ⟨C, hC, fun k => (eLpNorm_indicator_le _ (hV k).nullMeasurableSet).trans (hbd k)⟩,
    fun φ hφ => ?_⟩
  have hφV : ∀ k, MemLp ((V k).indicator φ) (ENNReal.ofReal (p / (p - 1))) μ := fun k =>
    hφ.indicator (hV k).nullMeasurableSet
  have e : ∀ k, ∫ x, ⟪(V k).indicator (g k) x, φ x⟫ ∂μ = ∫ x, ⟪g k x, (V k).indicator φ x⟫ ∂μ := by
    intro k
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ V k <;> simp [hx]
  change Tendsto (fun k => ∫ x, ⟪(V k).indicator (g k) x, φ x⟫ ∂μ) atTop
    (𝓝 (∫ x, ⟪(0 : Rn n → F) x, φ x⟫ ∂μ))
  simp_rw [e]
  simp only [Pi.zero_apply, inner_zero_left, integral_zero]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hdom := tendsto_toReal_eLpNorm_indicator hpq.symm.pos hφ hV hvol'
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
    (by simpa using hdom.const_mul C.toReal)
  exact (norm_integral_inner_le hpq (hg k) (hφV k)).trans
    (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hC.ne (hbd k)) ENNReal.toReal_nonneg)

omit [InnerProductSpace ℝ F] in
/-- A bounded function supported on a set of finite measure lies in every `Lʳ`. -/
theorem memLp_of_bound_of_support {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α}
    (hS : MeasurableSet S) (hSfin : μ S ≠ ∞) {ξ : α → F} (hξ : AEStronglyMeasurable ξ μ) {B : ℝ}
    (hB : ∀ x, ‖ξ x‖ ≤ B) (h0 : ∀ x, x ∉ S → ξ x = 0) (r : ℝ≥0∞) : MemLp ξ r μ := by
  have e : ξ = S.indicator ξ := by
    funext x
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx, h0 x hx]
  rw [e, memLp_indicator_iff_restrict hS.nullMeasurableSet]
  have : IsFiniteMeasure (μ.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hSfin.lt_top⟩
  exact MemLp.of_bound hξ.restrict B (Filter.Eventually.of_forall hB)

/-- A **key step for `eq_of_tendsto_ae`** (Egorov): if `g k ⇀ g₀` weakly and `g k → h₀` a.e. then
`∫ ⟪g₀ - h₀, ξ⟫ = 0` for every test `ξ` with `‖ξ‖ ≤ 1` supported in a set of finite measure. -/
theorem integral_inner_sub_eq_zero_of_tendsto_ae {p : ℝ} (hp : 1 < p) {U : Set (Rn n)}
    {g : ℕ → Rn n → F} {g₀ h₀ : Rn n → F} (h : TendstoWeakLp p U g g₀)
    (hh₀ : MemLp h₀ (ENNReal.ofReal p) (volume.restrict U))
    (hae : ∀ᵐ x ∂(volume.restrict U), Tendsto (fun k => g k x) atTop (𝓝 (h₀ x)))
    {S : Set (Rn n)} (hS : MeasurableSet S) (hSfin : volume.restrict U S ≠ ∞) {ξ : Rn n → F}
    (hξm : AEStronglyMeasurable ξ (volume.restrict U)) (hξ : ∀ x, ‖ξ x‖ ≤ 1)
    (hξS : ∀ x, x ∉ S → ξ x = 0) : ∫ x in U, ⟪g₀ x - h₀ x, ξ x⟫ = 0 := by
  obtain ⟨hg, hg₀, ⟨C, hC, hbd⟩, ht⟩ := h
  have hpq := holderConjugate_div_sub_one hp
  set μ := volume.restrict U with hμ
  have hξL : ∀ r, MemLp ξ r μ := memLp_of_bound_of_support hS hSfin hξm hξ hξS
  -- Egorov sets
  have hEg : ∀ j : ℕ, ∃ t : Set (Rn n), MeasurableSet t ∧ μ t ≤ ENNReal.ofReal (1 / ((j : ℝ) + 1)) ∧
      TendstoUniformlyOn g h₀ atTop (S \ t) := by
    intro j
    have hεpos : 0 < ENNReal.ofReal (1 / ((j : ℝ) + 1)) := ENNReal.ofReal_pos.2 (by positivity)
    obtain ⟨t, hts, -, htμ, htu⟩ := tendstoUniformlyOn_of_ae_tendsto_of_aemeasurable_edist
      (f := g) (g := h₀) (s := S) (μ := μ)
      (fun k => (hg k).aestronglyMeasurable.edist hh₀.aestronglyMeasurable)
      hS.nullMeasurableSet hSfin (hae.mono fun x hx _ => hx) hεpos
    refine ⟨toMeasurable μ t, measurableSet_toMeasurable μ t, ?_, ?_⟩
    · rw [measure_toMeasurable]; exact htμ
    · exact htu.mono (sdiff_subset_sdiff_right (subset_toMeasurable μ t))
  choose t htm htμ htu using hEg
  set d : Rn n → F := g₀ - h₀ with hd
  have hdL : MemLp d (ENNReal.ofReal p) μ := hg₀.sub hh₀
  set ξj : ℕ → Rn n → F := fun j => (t j)ᶜ.indicator ξ with hξj
  have hξjL : ∀ j, MemLp (ξj j) (ENNReal.ofReal (p / (p - 1))) μ := fun j =>
    (hξL _).indicator (htm j).compl.nullMeasurableSet
  -- (A) `∫ ⟪d, ξj⟫ = 0`
  have hA : ∀ j, ∫ x, ⟪d x, ξj j x⟫ ∂μ = 0 := by
    intro j
    have hlim1 := ht (ξj j) (hξjL j)
    have hunif : Tendsto (fun k => ∫ x, ⟪g k x - h₀ x, ξj j x⟫ ∂μ) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      set M : ℝ := (μ S).toReal
      have hM : 0 ≤ M := ENNReal.toReal_nonneg
      set δ : ℝ := ε / (M + 1) with hδ
      have hδpos : 0 < δ := by positivity
      have := Metric.tendstoUniformlyOn_iff.1 (htu j) δ hδpos
      filter_upwards [this] with k hk
      rw [Real.dist_eq, sub_zero]
      have hb : ∀ x, ‖⟪g k x - h₀ x, ξj j x⟫‖ ≤ S.indicator (fun _ => δ) x := by
        intro x
        by_cases hx : x ∈ S \ t j
        · have h1 := hk x hx
          have h2 : ‖g k x - h₀ x‖ < δ := by
            rw [← dist_eq_norm, dist_comm]; exact h1
          rw [Set.indicator_of_mem hx.1]
          calc ‖⟪g k x - h₀ x, ξj j x⟫‖ ≤ ‖g k x - h₀ x‖ * ‖ξj j x‖ := norm_inner_le_norm _ _
            _ ≤ δ * 1 := mul_le_mul h2.le ((norm_indicator_le_norm_self _ _).trans (hξ x))
                (norm_nonneg _) hδpos.le
            _ = δ := mul_one _
        · have : ξj j x = 0 := by
            simp only [hξj]
            by_cases hxS : x ∈ S
            · have : x ∈ t j := by by_contra hxt; exact hx ⟨hxS, hxt⟩
              simp [this]
            · simp [hξS x hxS]
          rw [this]
          simp only [inner_zero_right, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => hδpos.le) x
      have hint : Integrable (S.indicator (fun _ => δ)) μ :=
        (integrable_indicator_iff hS).2 (integrableOn_const hSfin)
      refine lt_of_le_of_lt ((norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall hb))) ?_
      rw [integral_indicator_const δ hS]
      simp only [smul_eq_mul]
      rw [measureReal_def]
      calc M * δ = M * ε / (M + 1) := by rw [hδ]; ring
        _ < ε := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith
    have hgk : ∀ k, ∫ x, ⟪g k x - h₀ x, ξj j x⟫ ∂μ =
        ∫ x, ⟪g k x, ξj j x⟫ ∂μ - ∫ x, ⟪h₀ x, ξj j x⟫ ∂μ := by
      intro k
      rw [← integral_sub (integrable_inner_of_memLp_holder hpq (hg k) (hξjL j))
        (integrable_inner_of_memLp_holder hpq hh₀ (hξjL j))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [inner_sub_left]
    have hlim2 : Tendsto (fun k => ∫ x, ⟪g k x - h₀ x, ξj j x⟫ ∂μ) atTop
        (𝓝 (∫ x, ⟪g₀ x, ξj j x⟫ ∂μ - ∫ x, ⟪h₀ x, ξj j x⟫ ∂μ)) := by
      simp_rw [hgk]; exact hlim1.sub_const _
    have := tendsto_nhds_unique hlim2 hunif
    have e : ∫ x, ⟪d x, ξj j x⟫ ∂μ =
        ∫ x, ⟪g₀ x, ξj j x⟫ ∂μ - ∫ x, ⟪h₀ x, ξj j x⟫ ∂μ := by
      rw [← integral_sub (integrable_inner_of_memLp_holder hpq hg₀ (hξjL j))
        (integrable_inner_of_memLp_holder hpq hh₀ (hξjL j))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [hd, inner_sub_left]
    rw [e, this]
  -- (B) pass to the limit `j → ∞`
  have hμt : Tendsto (fun j => μ (t j)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun j => zero_le) htμ
  have hdom := tendsto_toReal_eLpNorm_indicator hpq.symm.pos (hξL _) (fun j => htm j) hμt
  have hbound : ∀ j, ‖∫ x, ⟪d x, ξ x⟫ ∂μ‖ ≤
      (eLpNorm d (ENNReal.ofReal p) μ).toReal *
        (eLpNorm ((t j).indicator ξ) (ENNReal.ofReal (p / (p - 1))) μ).toReal := by
    intro j
    have e : ∫ x, ⟪d x, ξ x⟫ ∂μ = ∫ x, ⟪d x, (t j).indicator ξ x⟫ ∂μ := by
      have : ∫ x, ⟪d x, ξ x⟫ ∂μ = ∫ x, ⟪d x, (t j).indicator ξ x⟫ ∂μ + ∫ x, ⟪d x, ξj j x⟫ ∂μ := by
        rw [← integral_add (integrable_inner_of_memLp_holder hpq hdL
            ((hξL _).indicator (htm j).nullMeasurableSet))
          (integrable_inner_of_memLp_holder hpq hdL (hξjL j))]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ t j <;> simp [hξj, hx]
      rw [this, hA j, add_zero]
    rw [e]
    exact norm_integral_inner_le hpq hdL ((hξL _).indicator (htm j).nullMeasurableSet)
  have hlim := hdom.const_mul (eLpNorm d (ENNReal.ofReal p) μ).toReal
  have := le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using hlim) hbound
  exact norm_eq_zero.1 (le_antisymm this (norm_nonneg _))

namespace TendstoWeakLp

variable {p : ℝ} {U : Set (Rn n)} {g : ℕ → Rn n → F} {g₀ : Rn n → F}

/-- **Weak and a.e. limits agree.** If `g k ⇀ g₀` weakly in `Lᵖ(U)` and `g k → h₀` a.e. on `U`,
then `g₀ = h₀` a.e. on `U`. (Egorov on pieces of finite measure.) -/
theorem eq_of_tendsto_ae (hp : 1 < p) (h : TendstoWeakLp p U g g₀) {h₀ : Rn n → F}
    (hae : ∀ᵐ x ∂(volume.restrict U), Tendsto (fun k => g k x) atTop (𝓝 (h₀ x))) :
    g₀ =ᵐ[volume.restrict U] h₀ := by
  have h' := h
  obtain ⟨hg, hg₀, ⟨C, hC, hbd⟩, -⟩ := h'
  have hpq := holderConjugate_div_sub_one hp
  set μ := volume.restrict U with hμ
  have hh₀m : AEStronglyMeasurable h₀ μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hg k).aestronglyMeasurable) hae
  have hh₀ : MemLp h₀ (ENNReal.ofReal p) μ := by
    have h1 := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal p)
      (fun k => (hg k).aestronglyMeasurable) h₀ hh₀m hae
    have h2 : liminf (fun k => eLpNorm (g k) (ENNReal.ofReal p) μ) atTop ≤ C :=
      liminf_le_of_frequently_le' (Filter.Eventually.of_forall hbd).frequently
    exact memLp_iff.2 ((h1.trans h2).trans_lt hC)
  have hdL : MemLp (g₀ - h₀) (ENNReal.ofReal p) μ := hg₀.sub hh₀
  set d : Rn n → F := g₀ - h₀ with hd
  -- on each piece of finite measure
  have hpiece : ∀ m, ∀ᵐ x ∂μ, x ∈ spanningSets μ m → d x = 0 := by
    intro m
    set S := spanningSets μ m
    have hS : MeasurableSet S := measurableSet_spanningSets μ m
    have hSfin : μ S ≠ ∞ := (measure_spanningSets_lt_top μ m).ne
    set ξ : Rn n → F := S.indicator (fun x => ‖d x‖⁻¹ • d x) with hξ
    have hξm : AEStronglyMeasurable ξ μ :=
      (hdL.aestronglyMeasurable.norm.aemeasurable.inv.aestronglyMeasurable.smul
        hdL.aestronglyMeasurable).indicator hS
    have hξ1 : ∀ x, ‖ξ x‖ ≤ 1 := by
      intro x
      by_cases hx : x ∈ S
      · simp only [hξ, Set.indicator_of_mem hx]
        by_cases hdx : d x = 0
        · simp [hdx]
        · simp [norm_smul, hdx]
      · simp [hξ, hx]
    have hξS : ∀ x, x ∉ S → ξ x = 0 := fun x hx => by simp [hξ, hx]
    have key := integral_inner_sub_eq_zero_of_tendsto_ae hp h hh₀ hae hS hSfin hξm hξ1 hξS
    have hpt : ∀ x, ⟪g₀ x - h₀ x, ξ x⟫ = S.indicator (fun x => ‖d x‖) x := by
      intro x
      by_cases hx : x ∈ S
      · simp only [hξ, Set.indicator_of_mem hx]
        by_cases hdx : d x = 0
        · simp [hdx]
        · have : 0 < ‖d x‖ := norm_pos_iff.2 hdx
          simp only [hd, Pi.sub_apply] at hdx this ⊢
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp
      · simp [hξ, hx]
    have hint : Integrable (S.indicator (fun x => ‖d x‖)) μ := by
      have := integrable_inner_of_memLp_holder hpq hdL
        (memLp_of_bound_of_support hS hSfin hξm hξ1 hξS (ENNReal.ofReal (p / (p - 1))))
      exact this.congr (Filter.Eventually.of_forall hpt)
    have hzero : ∫ x, S.indicator (fun x => ‖d x‖) x ∂μ = 0 := by
      rw [← key]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => (hpt x).symm)
    have := (integral_eq_zero_iff_of_nonneg (fun x => Set.indicator_nonneg
      (fun _ _ => norm_nonneg _) x) hint).1 hzero
    filter_upwards [this] with x hx hxS
    simpa [Set.indicator_of_mem hxS] using hx
  filter_upwards [ae_all_iff.2 hpiece] with x hx
  have hxm : x ∈ ⋃ m, spanningSets μ m := by rw [iUnion_spanningSets]; trivial
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hxm
  exact sub_eq_zero.1 (hx m hm)

end TendstoWeakLp

/-- A countable family of test functions, dense in `L^q(μ)`, `1 ≤ q < ∞`, `μ` s-finite on `Rn n`,
for finite-dimensional `F`. -/
theorem exists_dense_seq_memLp [FiniteDimensional ℝ F] {q : ℝ} (hq : 1 ≤ q) (μ : Measure (Rn n))
    [SFinite μ] :
    ∃ ψ : ℕ → Rn n → F, (∀ j, MemLp (ψ j) (ENNReal.ofReal q) μ) ∧
      ∀ φ : Rn n → F, MemLp φ (ENNReal.ofReal q) μ → ∀ ε > 0, ∃ j,
        (eLpNorm (φ - ψ j) (ENNReal.ofReal q) μ).toReal ≤ ε := by
  have h1 : Fact (1 ≤ ENNReal.ofReal q) := ⟨by simpa using ENNReal.ofReal_le_ofReal hq⟩
  have h2 : Fact (ENNReal.ofReal q ≠ ∞) := ⟨ENNReal.ofReal_ne_top⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (Lp F (ENNReal.ofReal q) μ)
  refine ⟨fun j => (u j : Rn n → F), fun j => Lp.memLp (u j), fun φ hφ ε hε => ?_⟩
  obtain ⟨j, hj⟩ := Metric.denseRange_iff.1 hu (hφ.toLp φ) ε hε
  refine ⟨j, ?_⟩
  rw [dist_eq_norm, Lp.norm_def] at hj
  have : eLpNorm (⇑(hφ.toLp φ - u j)) (ENNReal.ofReal q) μ =
      eLpNorm (φ - fun x => (u j : Rn n → F) x) (ENNReal.ofReal q) μ :=
    eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans (hφ.coeFn_toLp.sub (Filter.EventuallyEq.refl _ _)))
  rw [this] at hj
  exact hj.le

/-- **Diagonal lemma for weak `Lᵖ` convergence.** Let `x k n ⇀ y k` weakly in `Lᵖ(U)` as
`n → ∞` for each `k`, `y k ⇀ z`, and `‖x k n‖ₚ ≤ C` uniformly in `k` and `n`. Then there are
strictly increasing `n k` with `x k (n k) ⇀ z` weakly in `Lᵖ(U)`. -/
theorem exists_diagonal_tendstoWeakLp [FiniteDimensional ℝ F] {p : ℝ} (hp : 1 < p)
    {U : Set (Rn n)} {x : ℕ → ℕ → Rn n → F} {y : ℕ → Rn n → F} {z : Rn n → F} {C : ℝ≥0∞}
    (hC : C < ∞) (hbd : ∀ k m, eLpNorm (x k m) (ENNReal.ofReal p) (volume.restrict U) ≤ C)
    (hx : ∀ k, TendstoWeakLp p U (x k) (y k)) (hy : TendstoWeakLp p U y z) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ TendstoWeakLp p U (fun k => x k (n k)) z := by
  have hq : 1 ≤ p / (p - 1) := (holderConjugate_div_sub_one hp).symm.lt.le
  obtain ⟨ψ, hψL, hψd⟩ := exists_dense_seq_memLp (F := F) hq (volume.restrict U)
  let Φ : (Rn n → F) → ℕ → ℝ := fun a j => ∫ t in U, ⟪a t, ψ j t⟫
  obtain ⟨n, hn, hlim⟩ := exists_strictMono_tendsto_diag_of_pseudoMetrizable
    (x := fun k m => Φ (x k m)) (y := fun k => Φ (y k)) (z := Φ z)
    (fun k => tendsto_pi_nhds.2 fun j => (hx k).2.2.2 (ψ j) (hψL j))
    (tendsto_pi_nhds.2 fun j => hy.2.2.2 (ψ j) (hψL j))
  refine ⟨n, hn, TendstoWeakLp.of_dense hp (fun k => (hx _).1 _) hy.2.1 hC (fun k => hbd _ _)
    (Set.range ψ) ?_ ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨hψL j, tendsto_pi_nhds.1 hlim j⟩
  · intro φ hφ ε hε
    obtain ⟨j, hj⟩ := hψd φ hφ ε hε
    exact ⟨ψ j, ⟨j, rfl⟩, hj⟩

end GMTFoundations
