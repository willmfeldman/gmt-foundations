/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.FreeDiscontinuity.Closure.KeyEstimate
import GMTFoundations.BV.ApproxDiff
import GMTFoundations.BV.PairVariation
import GMTFoundations.FreeDiscontinuity.ApproxLimit
import GMTFoundations.FreeDiscontinuity.ClosureTools
import GMTFoundations.FreeDiscontinuity.GSBV
import GMTFoundations.FreeDiscontinuity.Zigzag
import GMTFoundations.Measure.CountableSup
import GMTFoundations.Measure.WeakCompactSupport
import Mathlib.Data.Rat.Denumerable

/-!
# Ambrosio's SBV closure theorem

The closure half of Ambrosio's theorem (AFP Ch. 4) for the class of `SBVCompactnessStatement`: if
`u_h ∈ SBV_loc(U)` on a bounded open `U ⊆ ℝⁿ` (`n ≥ 2`, `1 < p`) satisfy `|u_h| ≤ M`,
`∫_U |∇u_h|ᵖ ≤ C`, `ℋ^{n-1}(S_{u_h} ∩ U) ≤ C` and `u_h → u` in `L¹(U)`, then `u ∈ SBV_loc(U)`.

## Main results

* `IsAmbrosioSeq.isSBVLoc`: in the setting `IsAmbrosioSeq`, the limit has no
  Cantor part. `u₀ ∈ BV_loc(U)` (`IsAmbrosioSeq.hasLocallyFiniteVariation`), and for a
  Lebesgue-null `Z ⊆ U \ S_{u₀}`, `|Du₀|(Z) = |D(ζ_ε ∘ u₀)|(Z) ≤ ε λ(Z)` for every `ε > 0`
  (`IsAmbrosioSeq.bvMeasure_eq_zero`).
* `exists_isAmbrosioSeq`: the extractions of AFP's proof (jump measures converging weakly, a.e.
  convergence) produce the setting `IsAmbrosioSeq` from the plain hypotheses.
* `isSBVLoc_of_tendsto`: the closure theorem for the whole sequence.

## Departure from AFP

AFP remove the Cantor part with `w = ε sin(·/ε)`, `ε cos(·/ε)` and the Cantor part of the BV chain
rule, `Dᶜ(w ∘ u) = w'(ũ) Dᶜu` (AFP Ch. 3), which is not in this library. Here one test
function, the zigzag `ζ_ε` of `FreeDiscontinuity/Zigzag.lean` (slopes `±1`, values in `[0, ε]`),
does the same job: `|D(ζ_ε ∘ u)| = |Du|` on Borel sets off `S_u` (`bvMeasure_zigzag_comp_eq`), which
is exactly what AFP extract from `|w'| ∈ {|cos|, |sin|}` with `‖w‖_∞ = ε`.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Thms 3.96, 3.99, 4.7 and its proof.
-/

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace BoundedContinuousFunction

namespace GMTFoundations

@[expose] public noncomputable section

variable {n : ℕ} {p M C : ℝ} {U : Set (Rn n)}

namespace IsAmbrosioSeq

variable {u : ℕ → Rn n → ℝ} {u₀ : Rn n → ℝ} {lam : Measure (Rn n)}

/-- The limit is integrable on `U` (it is bounded and `|U| < ∞`). -/
theorem integrableOn (H : IsAmbrosioSeq n p U M C u u₀ lam) : IntegrableOn u₀ U :=
  H.integrableOn_comp (w := id) LipschitzWith.id

/-- The limit is locally integrable on `U`. -/
theorem locallyIntegrableOn (H : IsAmbrosioSeq n p U M C u u₀ lam) :
    LocallyIntegrableOn u₀ U :=
  H.integrableOn.locallyIntegrableOn

/-- **The limit is in `BV_loc(U)`** (lower semicontinuity of the variation). -/
theorem hasLocallyFiniteVariation (H : IsAmbrosioSeq n p U M C u u₀ lam) :
    HasLocallyFiniteVariation U u₀ :=
  H.hasLocallyFiniteVariation_comp (w := id) LipschitzWith.id

/-- **No Cantor part** (the closure-theorem proof in AFP Ch. 4, chain-rule characterization step
(ii), with the zigzag in place of AFP's test functions). In the setting `IsAmbrosioSeq`, `|Du₀|(Z) =
0` for every Lebesgue-null `Z ⊆ U \ S_{u₀}`: for `ε > 0`, `|Du₀|(Z) = |D(ζ_ε ∘ u₀)|(Z) ≤ ε λ(Z)`
(zigzag chain rule and the key estimate with `|ζ_ε - ε/2| ≤ ε/2`), and `λ` is finite. -/
theorem bvMeasure_eq_zero (H : IsAmbrosioSeq n p U M C u u₀ lam) {Z : Set (Rn n)}
    (hZU : Z ⊆ U \ jumpSet u₀) (hZ : volume Z = 0) : bvMeasure U u₀ Z = 0 := by
  have := H.isFiniteMeasure
  set Z' := toMeasurable volume Z ∩ (U \ jumpSet u₀) with hZ'_def
  have hZ'm : MeasurableSet Z' := (measurableSet_toMeasurable _ _).inter
    (H.isOpen.measurableSet.diff (measurableSet_jumpSet u₀))
  have hZ'0 : volume Z' = 0 :=
    measure_mono_null inter_subset_left (by rw [measure_toMeasurable]; exact hZ)
  refine measure_mono_null (t := Z') (subset_inter (subset_toMeasurable volume Z) hZU) ?_
  have hε : ∀ ε : ℝ, 0 < ε → bvMeasure U u₀ Z' ≤ ENNReal.ofReal ε * lam univ := by
    intro ε hε
    rw [← bvMeasure_zigzag_comp_eq H.two_le H.isOpen H.measurable H.locallyIntegrableOn
      H.hasLocallyFiniteVariation hε hZ'm inter_subset_right]
    refine (H.bvMeasure_comp_le (lipschitzWith_zigzag ε) (abs_zigzag_sub_half_le hε)
      hZ'0).trans ?_
    rw [show 2 * (ε / 2) = ε by ring]
    gcongr
    exact subset_univ Z'
  have ht : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal ε * lam univ) (𝓝[>] 0) (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (tendsto_id (x := 𝓝 (0 : ℝ)))))
      (Or.inr (measure_ne_top lam univ))
    simpa using this
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto ht (eventually_nhdsWithin_of_forall hε))

/-- **The limit is in `SBV_loc(U)`.** -/
theorem isSBVLoc (H : IsAmbrosioSeq n p U M C u u₀ lam) : IsSBVLoc U u₀ := by
  intro V hV hVU
  have hVU' : V ⊆ U := subset_closure.trans hVU.2
  have hli := H.locallyIntegrableOn
  have hlv := H.hasLocallyFiniteVariation
  rw [isSBV_iff_bvMeasure_null hV]
  refine ⟨⟨H.integrableOn.mono_set hVU', ?_⟩, fun Z hZ hZ0 ↦ ?_⟩
  · rw [← bvMeasure_apply_of_isOpen H.isOpen hli hlv hV hVU']
    exact (measure_mono subset_closure).trans_lt
      (bvMeasure_lt_top_of_isCompact hVU.1 hVU.2)
  · rw [bvMeasure_restrict H.isOpen hli hlv hV hVU']
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans
      (H.bvMeasure_eq_zero (fun x hx ↦ ⟨hVU' (hZ hx).1, (hZ hx).2⟩) hZ0).le) zero_le

end IsAmbrosioSeq

/-! ### Constructing the setting -/

/-- **The extractions of the closure-theorem proof in AFP Ch. 4.** Under the hypotheses of
`SBVCompactnessStatement` and `v k → u` in `L¹(U)` with `u` measurable, a subsequence has jump
measures `ℋ^{n-1}⌊(S_{v k} ∩ U)` converging weakly to a finite measure `lam` (Prokhorov on the
compact `closure U`) and converges a.e. on `U`: the setting `IsAmbrosioSeq`. -/
theorem exists_isAmbrosioSeq (hn : 2 ≤ n) (hp : 1 < p) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {v : ℕ → Rn n → ℝ} {u : Rn n → ℝ}
    (hv : ∀ k, IsSBVLoc U (v k)) (hM : ∀ k, ∀ᵐ x ∂(volume.restrict U), |v k x| ≤ M)
    (hgrad : ∀ k, ∫⁻ x in U, ‖apGrad (v k) x‖ₑ ^ p ≤ ENNReal.ofReal C)
    (hjump : ∀ k, hausdorffN n (n - 1) (jumpSet (v k) ∩ U) ≤ ENNReal.ofReal C)
    (hum : Measurable u) (hL1 : Tendsto (fun k ↦ ∫⁻ x in U, ‖v k x - u x‖ₑ) atTop (𝓝 0)) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ lam, IsAmbrosioSeq n p U M C (v ∘ χ) u lam := by
  set μ : ℕ → Measure (Rn n) := fun k ↦ (hausdorffN n (n - 1)).restrict (jumpSet (v k) ∩ U)
  have hsupp : ∀ k, μ k (closure U)ᶜ = 0 := fun k ↦ by
    rw [Measure.restrict_apply isClosed_closure.measurableSet.compl]
    refine measure_mono_null (fun x hx ↦ hx.1 (subset_closure hx.2.2)) measure_empty
  have hmass : ∀ k, μ k univ ≤ (C.toNNReal : ℝ≥0∞) := fun k ↦ by
    rw [Measure.restrict_apply_univ]
    exact hjump k
  obtain ⟨φ₁, lam, hφ₁, hfin, -, -, hconv, hliminf⟩ :=
    exists_subseq_tendsto_finiteMeasure_of_isBounded hUb μ hsupp hmass
  have hmeas : TendstoInMeasure (volume.restrict U) (fun k ↦ v (φ₁ k)) atTop u :=
    tendstoInMeasure_of_tendsto_lintegral (fun k ↦ (hv (φ₁ k)).aemeasurable hU)
      hum.aemeasurable (hL1.comp hφ₁.tendsto_atTop)
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  refine ⟨φ₁ ∘ ns, hφ₁.comp hns, lam,
    { two_le := hn
      one_lt := hp
      isOpen := hU
      isBounded := hUb
      sbv := fun h ↦ hv _
      bound := fun h ↦ hM _
      grad := fun h ↦ hgrad _
      jump := fun h ↦ hjump _
      measurable := hum
      tendsto_lintegral := hL1.comp (hφ₁.comp hns).tendsto_atTop
      tendsto_ae := hae
      isFiniteMeasure := hfin
      tendsto_integral := fun f ↦ (hconv f).comp hns.tendsto_atTop
      le_liminf := fun A hA ↦ (hliminf A hA).trans hns.tendsto_atTop.liminf_le_liminf_comp }⟩

/-! ### The closure theorem for the whole sequence -/

/-- A sequence converging in `L¹(U)` to an a.e.-measurable `u` also converges to a measurable
representative of `u`. -/
private theorem exists_measurable_tendsto_lintegral (hU : IsOpen U) {v : ℕ → Rn n → ℝ}
    {u : Rn n → ℝ} (hu : AEMeasurable u (volume.restrict U))
    (hL1 : Tendsto (fun k ↦ ∫⁻ x in U, ‖v k x - u x‖ₑ) atTop (𝓝 0)) :
    ∃ u' : Rn n → ℝ, Measurable u' ∧ (∀ᵐ y, y ∈ U → u y = u' y) ∧
      Tendsto (fun k ↦ ∫⁻ x in U, ‖v k x - u' x‖ₑ) atTop (𝓝 0) := by
  obtain ⟨u', hu'm, hu'⟩ := exists_measurable_ae_eq_on hU.measurableSet hu
  refine ⟨u', hu'm, hu', hL1.congr fun k ↦ lintegral_congr_ae ?_⟩
  filter_upwards [(ae_restrict_iff' hU.measurableSet).2 hu'] with x hx
  rw [hx]

/-- **Ambrosio's closure theorem** (AFP Ch. 4 for `φ(t) = tᵖ`, `θ ≡ 1`, with an `L^∞` bound;
whole sequence). Let `U ⊆ ℝⁿ` be bounded and open, `n ≥ 2`, `1 < p`, and let `v k ∈ SBV_loc(U)`
with `|v k| ≤ M` a.e. on `U`, `∫_U |∇v k|ᵖ ≤ C` and `ℋ^{n-1}(S_{v k} ∩ U) ≤ C`. If `v k → u` in
`L¹(U)` and `u` is a.e.-measurable on `U`, then `u ∈ SBV_loc(U)`. (The measurability hypothesis is
needed because `L¹` convergence in the `lintegral` form does not force it.) -/
theorem isSBVLoc_of_tendsto (hn : 2 ≤ n) (hp : 1 < p) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {v : ℕ → Rn n → ℝ} {u : Rn n → ℝ}
    (hv : ∀ k, IsSBVLoc U (v k)) (hM : ∀ k, ∀ᵐ x ∂(volume.restrict U), |v k x| ≤ M)
    (hgrad : ∀ k, ∫⁻ x in U, ‖apGrad (v k) x‖ₑ ^ p ≤ ENNReal.ofReal C)
    (hjump : ∀ k, hausdorffN n (n - 1) (jumpSet (v k) ∩ U) ≤ ENNReal.ofReal C)
    (hu : AEMeasurable u (volume.restrict U))
    (hL1 : Tendsto (fun k ↦ ∫⁻ x in U, ‖v k x - u x‖ₑ) atTop (𝓝 0)) :
    IsSBVLoc U u := by
  obtain ⟨u', hu'm, hu', hL1'⟩ := exists_measurable_tendsto_lintegral hU hu hL1
  obtain ⟨χ, -, lam, H⟩ := exists_isAmbrosioSeq hn hp hU hUb hv hM hgrad hjump hu'm hL1'
  exact H.isSBVLoc.congr_ae (hu'.mono fun y hy hyU ↦ (hy hyU).symm)

/-! ### Identification of the weak limit of the gradients -/

namespace IsAmbrosioSeq

variable {u : ℕ → Rn n → ℝ} {u₀ : Rn n → ℝ} {lam : Measure (Rn n)}

/-- **The absolutely continuous part of the key estimate** (the closure-theorem proof in AFP Ch. 4,
chain-rule characterization step (i)). Let `w ∈ C¹` with `|w'| ≤ 1`, `|w| ≤ K`, and let `∇u h ⇀ a`
weakly in `Lᵖ(U)`. Then `|w'(u₀)| |∇u₀ - a| ≤ 2K dλ/dℒⁿ` a.e. on `U`. Indeed `∇(w ∘ u h) = w'(u h)
∇u h ⇀ w'(u₀) a` (a.e. chain rule, bounded a.e.-convergent factor), so the key estimate holds with
`b = w'(u₀) a`; `ae_enorm_bvGrad_sub_le_rnDeriv_of_functional_le` bounds the density `|∇(w ∘ u₀) -
b|` of its absolutely continuous part, and `∇(w ∘ u₀) = w'(u₀) ∇u₀` (the a.e. chain rule for
approximate gradients, in place of AFP's chain rule for `Dᵃ`). -/
theorem ae_eNorm_smul_apGrad_sub_le (H : IsAmbrosioSeq n p U M C u u₀ lam) {a : Rn n → Rn n}
    (ha : TendstoWeakLp p U (fun h ↦ apGrad (u h)) a) {w w' : ℝ → ℝ}
    (hw : ∀ t, HasDerivAt w (w' t) t) (hw'c : Continuous w') (hw'1 : ∀ t, |w' t| ≤ 1)
    {K : ℝ} (hK : ∀ t, |w t| ≤ K) :
    ∀ᵐ x ∂(volume.restrict U),
      ‖w' (u₀ x) • (apGrad u₀ x - a x)‖ₑ ≤ ENNReal.ofReal (2 * K) * lam.rnDeriv volume x := by
  have hU := H.isOpen
  have := H.isFiniteMeasure
  have hfin : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 H.isBounded.measure_lt_top.ne
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hwd : Differentiable ℝ w := fun t ↦ (hw t).differentiableAt
  have hderiv : deriv w = w' := funext fun t ↦ (hw t).deriv
  have hwL : LipschitzWith 1 w := lipschitzWith_of_nnNorm_deriv_le hwd fun t ↦ by
    rw [hderiv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
    exact hw'1 t
  have hK' : ∀ t, |w t - 0| ≤ K := fun t ↦ by rw [sub_zero]; exact hK t
  -- the weak limit of `∇(w ∘ u h)`
  set b : Rn n → Rn n := fun x ↦ w' (u₀ x) • a x with hb_def
  have hb : TendstoWeakLp p U (fun h ↦ apGrad (w ∘ u h)) b := by
    refine (ha.smul_of_tendsto_ae H.one_lt (b := fun h x ↦ w' (u h x))
      (b₀ := fun x ↦ w' (u₀ x)) zero_le_one
      (fun h ↦ hw'c.comp_aestronglyMeasurable ((H.sbv h).aemeasurable hU).aestronglyMeasurable)
      (fun h ↦ ae_of_all _ fun x ↦ hw'1 _)
      (H.tendsto_ae.mono fun x hx ↦ (hw'c.tendsto _).comp hx)).congr_ae (fun h ↦ ?_)
      (ae_eq_refl _)
    simpa only [hderiv] using (apGrad_comp_ae_eq hU ((H.sbv h).locallyIntegrableOn hU)
      ((H.sbv h).hasLocallyFiniteVariation hU) hwd).symm
  -- the functional bound with `ρ = 2K λ`, and the absolutely continuous part
  have hbloc : LocallyIntegrableOn b U :=
    IntegrableOn.locallyIntegrableOn (hb.2.1.integrable (ENNReal.one_le_ofReal.2 H.one_lt.le))
  set ρ : Measure (Rn n) := ENNReal.ofReal (2 * K) • lam with hρ_def
  have : IsFiniteMeasure ρ := ⟨by
    rw [hρ_def, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hbd : ∀ φ, IsSmoothTestField U φ →
      |(∫ x in U, (w ∘ u₀) x * divergence φ x) + ∫ x in U, ⟪φ x, b x⟫| ≤ ∫ x, ‖φ x‖ ∂ρ :=
    fun φ hφ ↦ by
      rw [hρ_def, integral_smul_measure, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
      exact H.abs_integral_comp_mul_divergence_add_le hwL hK' hb
        (hφ.1.of_le (by exact_mod_cast le_top)) hφ.2.1 hφ.2.2
  have hli₀ := H.locallyIntegrableOn_comp hwL
  have hlv₀ := H.hasLocallyFiniteVariation_comp hwL
  filter_upwards [ae_enorm_bvGrad_sub_le_rnDeriv_of_functional_le hU hli₀ hlv₀ hbloc
      (fun _ _ _ ↦ measure_lt_top _ _) hbd,
    apGrad_ae_eq_bvGrad hU hli₀ hlv₀,
    apGrad_comp_ae_eq hU H.locallyIntegrableOn H.hasLocallyFiniteVariation hwd,
    ae_restrict_of_ae (Measure.rnDeriv_smul_left_of_ne_top' lam volume
      (ENNReal.ofReal_ne_top (r := 2 * K)))] with x h1 h2 h3 h4
  have e : w' (u₀ x) • apGrad u₀ x - w' (u₀ x) • a x = bvGrad U (w ∘ u₀) x - b x := by
    rw [← h2, h3, hderiv]
  rw [smul_sub, e]
  refine h1.trans_eq ?_
  rw [h4, Pi.smul_apply, smul_eq_mul]

private theorem one_le_abs_sin_add_abs_cos (x : ℝ) : 1 ≤ |Real.sin x| + |Real.cos x| := by
  nlinarith [Real.sin_sq_add_cos_sq x, Real.abs_sin_le_one x, Real.abs_cos_le_one x,
    abs_nonneg (Real.sin x), abs_nonneg (Real.cos x), sq_abs (Real.sin x), sq_abs (Real.cos x)]

/-- **Identification of the weak limit** (the closure-theorem proof in AFP Ch. 4). In the
setting `IsAmbrosioSeq`, if `∇u h ⇀ a` weakly in `Lᵖ(U)` then `a = ∇u₀` a.e. on `U`. With
`w = ε sin(·/ε)` and `w = ε cos(·/ε)`, `|cos(u₀/ε)| |∇u₀ - a|` and `|sin(u₀/ε)| |∇u₀ - a|` are at
most `2ε dλ/dℒⁿ`; since `|sin| + |cos| ≥ 1`, `|∇u₀ - a| ≤ 4ε dλ/dℒⁿ`, and `dλ/dℒⁿ < ∞` a.e. -/
theorem apGrad_ae_eq_of_tendstoWeakLp (H : IsAmbrosioSeq n p U M C u u₀ lam)
    {a : Rn n → Rn n} (ha : TendstoWeakLp p U (fun h ↦ apGrad (u h)) a) :
    apGrad u₀ =ᵐ[volume.restrict U] a := by
  have := H.isFiniteMeasure
  have key : ∀ j : ℕ, ∀ᵐ x ∂(volume.restrict U), ‖apGrad u₀ x - a x‖ₑ ≤
      ENNReal.ofReal (4 * (1 / ((j : ℝ) + 1))) * lam.rnDeriv volume x := by
    intro j
    set ε : ℝ := 1 / ((j : ℝ) + 1) with hε_def
    have hε : 0 < ε := by positivity
    have hs : ∀ t, HasDerivAt (fun t ↦ ε * Real.sin (t / ε)) (Real.cos (t / ε)) t := fun t ↦ by
      convert ((hasDerivAt_id' t).div_const ε).sin.const_mul ε using 1
      field_simp
    have hc : ∀ t, HasDerivAt (fun t ↦ ε * Real.cos (t / ε)) (-Real.sin (t / ε)) t :=
      fun t ↦ by
        convert ((hasDerivAt_id' t).div_const ε).cos.const_mul ε using 1
        field_simp
    have hbd : ∀ f : ℝ → ℝ, (∀ t, |f t| ≤ 1) → ∀ t, |ε * f (t / ε)| ≤ ε := fun f hf t ↦ by
      rw [abs_mul, abs_of_pos hε]
      exact mul_le_of_le_one_right hε.le (hf _)
    have h1 := H.ae_eNorm_smul_apGrad_sub_le ha hs (by fun_prop)
      (fun t ↦ Real.abs_cos_le_one _) (hbd Real.sin Real.abs_sin_le_one)
    have h2 := H.ae_eNorm_smul_apGrad_sub_le ha hc (by fun_prop)
      (fun t ↦ by rw [abs_neg]; exact Real.abs_sin_le_one _) (hbd Real.cos Real.abs_cos_le_one)
    filter_upwards [h1, h2] with x h1 h2
    calc ‖apGrad u₀ x - a x‖ₑ
        ≤ ‖Real.cos (u₀ x / ε) • (apGrad u₀ x - a x)‖ₑ +
            ‖(-Real.sin (u₀ x / ε)) • (apGrad u₀ x - a x)‖ₑ := by
          rw [eNorm_smul, eNorm_smul, ← add_mul]
          refine le_mul_of_one_le_left' ?_
          rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_neg,
            ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by linarith [one_le_abs_sin_add_abs_cos (u₀ x / ε)])
      _ ≤ ENNReal.ofReal (2 * ε) * lam.rnDeriv volume x +
            ENNReal.ofReal (2 * ε) * lam.rnDeriv volume x := add_le_add h1 h2
      _ = ENNReal.ofReal (4 * ε) * lam.rnDeriv volume x := by
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2
          ring
  filter_upwards [ae_all_iff.2 key, ae_restrict_of_ae (Measure.rnDeriv_lt_top lam volume)]
    with x hx hfin
  have h0 : Tendsto (fun j : ℕ ↦ 4 * (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4 : ℝ)
  have ht : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (4 * (1 / ((j : ℝ) + 1))) *
      lam.rnDeriv volume x) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h0) (Or.inr hfin.ne)
  have hz : ‖apGrad u₀ x - a x‖ₑ = 0 :=
    nonpos_iff_eq_zero.1 (ge_of_tendsto ht (Eventually.of_forall hx))
  exact sub_eq_zero.1 (eNorm_eq_zero.1 hz)

/-! ### Lower semicontinuity of the jump term -/

/-- At a point of `U` the approximate limits of a function bounded a.e. on `U` are finite. -/
private theorem exists_apLimsup_eq_apLiminf_eq {v : Rn n → ℝ} (hU : IsOpen U)
    (hv : ∀ᵐ y, y ∈ U → |v y| ≤ M) {x : Rn n} (hx : x ∈ U) :
    ∃ a b : ℝ, apLimsup v x = a ∧ apLiminf v x = b := by
  have h1 : apLimsup v x ≤ (M : EReal) :=
    apLimsup_le_of_ae_le_on hU hx (hv.mono fun y hy hyU ↦ (abs_le.1 (hy hyU)).2)
  have h2 : ((-M : ℝ) : EReal) ≤ apLiminf v x :=
    le_apLiminf_of_ae_le_on hU hx (hv.mono fun y hy hyU ↦ (abs_le.1 (hy hyU)).1)
  exact ⟨_, _, (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top M) h1)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (h2.trans apLiminf_le_apLimsup))).symm,
    (EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top M)
      (apLiminf_le_apLimsup.trans h1)) (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h2)).symm⟩

/-- **The jump part of the limit is controlled by `λ`** (the closure-theorem proof in AFP Ch. 4,
chain-rule characterization step (iii), with a supremum over a countable family of clamps). In the
setting `IsAmbrosioSeq`, `ℋ^{n-1}(S_{u₀} ∩ U ∩ A) ≤ λ(A)` for every Borel `A`. For each clamp `w =
jumpClamp q k` (monotone, `|w| ≤ 1`), `(w(u₀^∨) - w(u₀^∧)) ℋ^{n-1}⌊S_{u₀} = |D(w ∘ u₀)|⌊S_{u₀}` (the
jump formula of `FreeDiscontinuity/JumpPart.lean`) `≤ 2λ` on the Lebesgue-null set `S_{u₀}`
(`IsAmbrosioSeq.bvMeasure_comp_le`); the supremum of `w(u₀^∨) - w(u₀^∧)` over the clamps is `2`
(`FreeDiscontinuity/Clamp.lean`), and `lintegral_iSup_le_of_forall_lintegral_le` passes the bound to
the supremum. -/
theorem hausdorffN_jumpSet_inter_le (H : IsAmbrosioSeq n p U M C u u₀ lam) {A : Set (Rn n)}
    (hA : MeasurableSet A) : hausdorffN n (n - 1) (jumpSet u₀ ∩ U ∩ A) ≤ lam A := by
  have hU := H.isOpen
  set e : ℕ ≃ ℚ × ℕ := (Denumerable.eqv (ℚ × ℕ)).symm
  set w : ℕ → ℝ → ℝ := fun j ↦ jumpClamp (e j).1 (e j).2 with hw_def
  set f : ℕ → Rn n → ℝ≥0∞ := fun j ↦ jumpSize (w j ∘ u₀) with hf_def
  set S := jumpSet u₀ ∩ U with hS_def
  have hSm : MeasurableSet S := (measurableSet_jumpSet u₀).inter hU.measurableSet
  set ρ := (hausdorffN n (n - 1)).restrict S with hρ_def
  have hS0 : volume S = 0 := volume_jumpSet_inter_eq_zero hU.measurableSet H.measurable.aemeasurable
  -- step 1: each `f j` integrates to at most `2λ`
  have hstep : ∀ j B, MeasurableSet B → ∫⁻ x in B, f j x ∂ρ ≤ ((2 : ℝ≥0∞) • lam) B := by
    intro j B hB
    have hwL := lipschitzWith_jumpClamp (e j).1 (e j).2
    have hli := H.locallyIntegrableOn_comp hwL
    have hlv := H.hasLocallyFiniteVariation_comp hwL
    set Sw := jumpSet (w j ∘ u₀)
    have hSwm : MeasurableSet Sw := measurableSet_jumpSet _
    have hind : (fun x ↦ f j x) = Sw.indicator (f j) := by
      funext x
      by_cases hx : x ∈ Sw
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        exact jumpSize_eq_zero_of_notMem_jumpSet hx
    set B' := Sw ∩ (B ∩ S)
    have hB'm : MeasurableSet B' := hSwm.inter (hB.inter hSm)
    calc ∫⁻ x in B, f j x ∂ρ = ∫⁻ x in B', f j x ∂hausdorffN n (n - 1) := by
          rw [show ∫⁻ x in B, f j x ∂ρ = ∫⁻ x in B, Sw.indicator (f j) x ∂ρ by rw [← hind],
            lintegral_indicator hSwm, hρ_def, Measure.restrict_restrict hB,
            Measure.restrict_restrict hSwm]
      _ = bvMeasure U (w j ∘ u₀) B' :=
          (bvMeasure_eq_setLIntegral_jumpSize H.two_le hU hli hlv hB'm
            fun x hx ↦ ⟨hx.1, hx.2.2.2⟩).symm
      _ ≤ ENNReal.ofReal (2 * 1) * lam B' :=
          H.bvMeasure_comp_le hwL (c := 0) (fun t ↦ by
            rw [sub_zero]; exact abs_jumpClamp_le_one _ _ _)
            (measure_mono_null (fun x hx ↦ hx.2.2) hS0)
      _ ≤ ((2 : ℝ≥0∞) • lam) B := by
          rw [smul_apply, smul_eq_mul, mul_one, ENNReal.ofReal_ofNat]
          gcongr
          exact fun x hx ↦ hx.2.1
  -- step 2: the supremum of the `f j` is `2` on `S`
  have hU₀ : ∀ᵐ y, y ∈ U → |u₀ y| ≤ M := (ae_restrict_iff' hU.measurableSet).1 H.ae_abs_le
  have hsup : ∀ x ∈ S, (2 : ℝ≥0∞) ≤ ⨆ j, f j x := by
    rintro x ⟨hxS, hxU⟩
    obtain ⟨a, b, ha, hb⟩ := exists_apLimsup_eq_apLiminf_eq hU hU₀ hxU
    have hba : b < a := by
      have := hxS
      rw [jumpSet, mem_ofPred_eq, ha, hb] at this
      exact EReal.coe_lt_coe_iff.1 this
    obtain ⟨q, k, hqk⟩ := exists_abs_jumpClamp_sub_jumpClamp_eq_two hba
    refine le_iSup_of_le (e.symm (q, k)) (le_of_eq ?_)
    have hmono := monotone_jumpClamp q k
    rw [hf_def, hw_def]
    simp only [Equiv.apply_symm_apply]
    rw [jumpSize, show jumpClamp q k ∘ u₀ = fun y ↦ jumpClamp q k (u₀ y) from rfl,
      apLimsup_comp_of_eq hmono (continuous_jumpClamp q k).continuousAt ha,
      apLiminf_comp_of_eq hmono (continuous_jumpClamp q k).continuousAt hb, ← EReal.coe_sub,
      EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
      ← abs_of_nonneg (sub_nonneg.2 (hmono hba.le)), hqk, ENNReal.ofReal_ofNat]
  -- step 3: integrate over `A`
  have hfm : ∀ j, Measurable (f j) := fun j ↦ measurable_jumpSize _
  have h3 := lintegral_iSup_le_of_forall_lintegral_le hfm hstep hA
  have h4 : (2 : ℝ≥0∞) * hausdorffN n (n - 1) (jumpSet u₀ ∩ U ∩ A) ≤
      ∫⁻ x in A, ⨆ j, f j x ∂ρ := by
    calc (2 : ℝ≥0∞) * hausdorffN n (n - 1) (jumpSet u₀ ∩ U ∩ A) = ∫⁻ _ in A, 2 ∂ρ := by
          rw [setLIntegral_const, hρ_def, Measure.restrict_apply hA, inter_comm A]
      _ ≤ ∫⁻ x in A, ⨆ j, f j x ∂ρ := by
          refine lintegral_mono_ae (ae_restrict_of_ae ?_)
          filter_upwards [ae_restrict_mem hSm] with x hx
          exact hsup x hx
  rw [smul_apply, smul_eq_mul] at h3
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 (h4.trans h3)

end IsAmbrosioSeq

/-! ### Whole-sequence forms -/

/-- **Weak convergence of the gradients** (AFP Ch. 4, whole sequence). Under
the hypotheses of `isSBVLoc_of_tendsto`, `∇v k ⇀ ∇u` weakly in `Lᵖ(U)`. Every subsequence has a
further subsequence in the setting `IsAmbrosioSeq` with `∇v k ⇀ a`, and `a = ∇u` by
`IsAmbrosioSeq.apGrad_ae_eq_of_tendstoWeakLp`; conclude by the subsequence principle. -/
theorem tendstoWeakLp_apGrad_of_tendsto (hn : 2 ≤ n) (hp : 1 < p) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {v : ℕ → Rn n → ℝ} {u : Rn n → ℝ}
    (hv : ∀ k, IsSBVLoc U (v k)) (hM : ∀ k, ∀ᵐ x ∂(volume.restrict U), |v k x| ≤ M)
    (hgrad : ∀ k, ∫⁻ x in U, ‖apGrad (v k) x‖ₑ ^ p ≤ ENNReal.ofReal C)
    (hjump : ∀ k, hausdorffN n (n - 1) (jumpSet (v k) ∩ U) ≤ ENNReal.ofReal C)
    (hu : AEMeasurable u (volume.restrict U))
    (hL1 : Tendsto (fun k ↦ ∫⁻ x in U, ‖v k x - u x‖ₑ) atTop (𝓝 0)) :
    TendstoWeakLp p U (fun k ↦ apGrad (v k)) (apGrad u) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨u', hu'm, hu', hL1'⟩ := exists_measurable_tendsto_lintegral hU hu hL1
  have hgu : apGrad u' =ᵐ[volume.restrict U] apGrad u :=
    (ae_restrict_iff' hU.measurableSet).2 (ae_of_all _ fun x hx ↦
      apGrad_eq_of_ae_eq_on hU (hu'.mono fun y hy hyU ↦ (hy hyU).symm) hx)
  have hmem : ∀ k, MemLp (apGrad (v k)) (ENNReal.ofReal p) (volume.restrict U) := fun k ↦
    (hv k).memLp_apGrad hU hp0 (hgrad k)
  have hbd : ∀ k, eLpNorm (apGrad (v k)) (ENNReal.ofReal p) (volume.restrict U) ≤
      ENNReal.ofReal C ^ (1 / p) := fun k ↦
    eLpNorm_le_rpow_of_lintegral_le hp0 ((hv k).aestronglyMeasurable_apGrad hU) (hgrad k)
  have hCfin : ENNReal.ofReal C ^ (1 / p) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  -- along any `ψ → ∞`, a further subsequence converges weakly to `∇u'`
  have hsub : ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop →
      ∃ χ : ℕ → ℕ, TendstoWeakLp p U (fun k ↦ apGrad (v (ψ (χ k)))) (apGrad u') := by
    intro ψ hψ
    obtain ⟨χ, -, lam, H⟩ := exists_isAmbrosioSeq hn hp hU hUb (fun k ↦ hv (ψ k))
      (fun k ↦ hM (ψ k)) (fun k ↦ hgrad (ψ k)) (fun k ↦ hjump (ψ k)) hu'm (hL1'.comp hψ)
    obtain ⟨φ, hφ, a, ha⟩ := exists_tendstoWeakLp_subseq hp
      (g := fun k ↦ apGrad (v (ψ (χ k)))) (fun k ↦ hmem _) hCfin (fun k ↦ hbd _)
    exact ⟨χ ∘ φ, ha.congr_ae (fun _ ↦ ae_eq_refl _)
      ((H.comp hφ).apGrad_ae_eq_of_tendstoWeakLp ha).symm⟩
  have hmem₀ : MemLp (apGrad u') (ENNReal.ofReal p) (volume.restrict U) := by
    obtain ⟨χ, hχ⟩ := hsub id tendsto_id
    exact hχ.2.1
  exact (TendstoWeakLp.of_subseq hmem hmem₀ hCfin hbd hsub).congr_ae (fun _ ↦ ae_eq_refl _) hgu

/-- **Lower semicontinuity of the jump term** (AFP Ch. 4, whole sequence).
Under the hypotheses of `isSBVLoc_of_tendsto`, for every open `A ⊆ U`,
`ℋ^{n-1}(S_u ∩ A) ≤ liminf ℋ^{n-1}(S_{v k} ∩ A)`. Along a subsequence realizing the liminf, a
further subsequence is in the setting `IsAmbrosioSeq` with jump measures converging to `λ`; then
`ℋ^{n-1}(S_u ∩ A) ≤ λ(A) ≤ liminf λ_k(A)` (`IsAmbrosioSeq.hausdorffN_jumpSet_inter_le`, weak
convergence on open sets). -/
theorem hausdorffN_jumpSet_inter_le_liminf_of_tendsto (hn : 2 ≤ n) (hp : 1 < p) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {v : ℕ → Rn n → ℝ} {u : Rn n → ℝ}
    (hv : ∀ k, IsSBVLoc U (v k)) (hM : ∀ k, ∀ᵐ x ∂(volume.restrict U), |v k x| ≤ M)
    (hgrad : ∀ k, ∫⁻ x in U, ‖apGrad (v k) x‖ₑ ^ p ≤ ENNReal.ofReal C)
    (hjump : ∀ k, hausdorffN n (n - 1) (jumpSet (v k) ∩ U) ≤ ENNReal.ofReal C)
    (hu : AEMeasurable u (volume.restrict U))
    (hL1 : Tendsto (fun k ↦ ∫⁻ x in U, ‖v k x - u x‖ₑ) atTop (𝓝 0))
    {A : Set (Rn n)} (hA : IsOpen A) (hAU : A ⊆ U) :
    hausdorffN n (n - 1) (jumpSet u ∩ A) ≤
      liminf (fun k ↦ hausdorffN n (n - 1) (jumpSet (v k) ∩ A)) atTop := by
  obtain ⟨u', hu'm, hu', hL1'⟩ := exists_measurable_tendsto_lintegral hU hu hL1
  have hJ : jumpSet u ∩ A = jumpSet u' ∩ U ∩ A := by
    rw [← jumpSet_inter_eq_of_ae_eq_on hU hu', inter_assoc, inter_eq_right.2 hAU]
  obtain ⟨ψ, hψlim, hψ⟩ := exists_seq_tendsto_liminf
    (u := fun k ↦ hausdorffN n (n - 1) (jumpSet (v k) ∩ A)) (f := atTop)
  obtain ⟨χ, hχ, lam, H⟩ := exists_isAmbrosioSeq hn hp hU hUb (fun k ↦ hv (ψ k))
    (fun k ↦ hM (ψ k)) (fun k ↦ hgrad (ψ k)) (fun k ↦ hjump (ψ k)) hu'm (hL1'.comp hψ)
  have hres : ∀ k, (hausdorffN n (n - 1)).restrict (jumpSet (v k) ∩ U) A =
      hausdorffN n (n - 1) (jumpSet (v k) ∩ A) := fun k ↦ by
    rw [Measure.restrict_apply hA.measurableSet, inter_comm, inter_assoc,
      inter_eq_right.2 hAU]
  rw [hJ]
  refine (H.hausdorffN_jumpSet_inter_le hA.measurableSet).trans ((H.le_liminf A hA).trans_eq ?_)
  simp only [Function.comp_apply, hres]
  exact (hψlim.comp hχ.tendsto_atTop).liminf_eq

end

end GMTFoundations
