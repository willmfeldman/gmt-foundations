/-
Copyright (c) 2026 The Tau Ceti contributors, William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, William M. Feldman
-/
module

public import GMTFoundations.Defs.BV
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import GMTFoundations.BV.TotalVariation
import GMTFoundations.Common.Divergence
import GMTFoundations.Perimeter.Mollify
import GMTFoundations.Sobolev.Lipschitz
import GMTFoundations.Sobolev.RellichTrace
import GMTFoundations.Sobolev.WeakL2
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-!
# The coarea formula for Lipschitz functions

For an open set `Ω ⊆ ℝᵈ` and a Lipschitz function `u : ℝᵈ → ℝ`, the **coarea formula**
`∫_Ω ‖Du‖ = ∫_ℝ P({u > t}; Ω) dt` expresses the integral of the norm of the derivative (which
exists a.e. by Rademacher's theorem) as the integral over all levels of the perimeters of the
superlevel sets. Here `P(E; Ω) = totalVariationOn Ω (E.indicator 1)` is the library's duality
perimeter (`C¹_c` test fields with `|ψ| ≤ 1`, `GMTFoundations/Defs/BV.lean`), and `TV(u; Ω)` is
`totalVariationOn Ω u`.

The proof has three inequalities.

* `TV(v; Ω) ≤ ∫_Ω ‖Dv‖` for locally Lipschitz `v`: integration by parts against `C¹_c` fields.
* `∫_ℝ P({u > t}; Ω) dt ≤ ∫_Ω ‖Du‖`: the indicator of `{u > t}` is the pointwise limit of the
  ramps `min (max (n (u - t)) 0) 1`, whose derivatives are bounded by `n ‖Du‖ 1_{t < u < t + 1/n}`
  everywhere (the ramp is locally constant or has a local extremum off the open band). Lower
  semicontinuity (`GMTFoundations.weightedTV_le_liminf`), the first inequality, Fatou's lemma and
  Tonelli's theorem give the bound; no measurability of the level perimeter is needed.
* `∫_Ω ‖Du‖ ≤ TV(u; Ω) ≤ ∫_ℝ P({u > t}; Ω) dt`. The first step tests `u` against mollifications
  of `-1_C ∇u/|∇u|` for compact `C ⊆ Ω` and passes to the limit by dominated convergence; the
  second is the layer-cake formula `∫ u div ψ = ∫_{-M}^{M} ∫ 1_{u > t} div ψ dt` on the support
  of `ψ`, from Fubini's theorem and `∫ div ψ = 0`.

The Minkowski lower bound applies the coarea inequality to the truncated distance
`min (max (dist(·, K)) 0) ρ`, which is `1`-Lipschitz and has zero derivative off the open shell
`{0 < dist(·, K) < ρ}`.

## Main results

* `GMTFoundations.lintegral_nnnorm_fderiv_eq_lintegral_totalVariationOn`: the coarea formula
  `∫_Ω ‖Du‖ = ∫_ℝ P({u > t}; Ω) dt` for Lipschitz `u`.
* `GMTFoundations.totalVariationOn_le_lintegral_nnnorm_fderiv`,
  `GMTFoundations.totalVariationOn_eq_setLIntegral_enorm_fderiv`: `TV(u; Ω) = ∫_Ω ‖Du‖` for
  Lipschitz `u` (the `≤` half for locally Lipschitz `u` is
  `GMTFoundations.totalVariationOn_le_setLIntegral_enorm_fderiv`).
* `GMTFoundations.lintegral_totalVariationOn_le_setLIntegral_enorm_fderiv`: the coarea inequality
  `∫_ℝ P({u > t}; Ω) dt ≤ ∫_Ω ‖Du‖`.
* `GMTFoundations.totalVariationOn_le_lintegral_totalVariationOn`: the layer-cake inequality
  `TV(u; Ω) ≤ ∫_ℝ P({u > t}; Ω) dt` for continuous `u`.
* `GMTFoundations.lintegral_totalVariationOn_infDist_le`: the Minkowski lower bound
  `∫_0^ρ P({dist(·, K) > s}; Ω) ds ≤ |Ω ∩ {0 < dist(·, K) < ρ}|`.
* `GMTFoundations.totalVariationOn_indicator_compl`: `P(sᶜ; V) = P(s; V)`.
* `GMTFoundations.totalVariationOn_add_totalVariationOn_le_union`,
  `GMTFoundations.sum_totalVariationOn_le_biUnion`: superadditivity of `V ↦ TV(χ; V)` over
  (finitely many pairwise) disjoint sets.
* `GMTFoundations.integral_mul_divergence_eq_neg_integral_fderiv`: `∫_U f div ψ = -∫_U Df(ψ)` for
  `f` locally Lipschitz on `U` and `ψ ∈ C¹_c(U; ℝᵈ)`.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  CRC Press, Boca Raton, 2015, §5.5, Theorem 5.9.

## Provenance

* Upstream: TauCeti, https://github.com/TauCetiProject/TauCeti
* Paths: `TauCeti/Analysis/BoundedVariation/Coarea.lean`,
  `TauCeti/Analysis/BoundedVariation/TotalVariation.lean`,
  `TauCeti/Analysis/BoundedVariation/Perimeter.lean`,
  `TauCeti/Analysis/BoundedVariation/ParallelVolume.lean`
* Commit: 09492148db177d8b528339ceea61943aec3fbb81
* License: Apache-2.0. Upstream `NOTICE`: none.
* Upstream notice: `Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.`;
  upstream authors: The Tau Ceti contributors.
* Extent: the proof architecture of the coarea formula and these upstream declarations, restated
  for this library's `totalVariationOn` on `EuclideanSpace ℝ (Fin d)` with Lebesgue measure,
  `Set` domains and `C¹_c` test fields (upstream: Haar measure `μ`, `Opens` domains, test fields
  in `𝓓(Ω, E)`):
  - `totalVariationOn_le_lintegral_perimeter` and
    `integral_divergenceCLM_mul_eq_integral_integral_indicator` (Coarea) →
    `totalVariationOn_le_lintegral_totalVariationOn`. Changed: continuous `u` only; Fubini on
    `tsupport ψ × (-M, M]` with the unsigned layer cake `u = ∫_{-M}^{M} 1_{t < u} dt - M`.
  - `LocallyLipschitzOn.lintegral_perimeter_eq_setLIntegral_enorm_fderiv`,
    `perimeter_le_liminf_totalVariationOn_smoothTransition_comp` and
    `totalVariationOn_smoothTransition_comp` (Coarea) →
    `lintegral_totalVariationOn_le_setLIntegral_enorm_fderiv`, `tendstoLpLoc_ramp`,
    `enorm_fderiv_ramp_le`. Changed: piecewise-linear ramps instead of `Real.smoothTransition`,
    with a pointwise derivative bound (`enorm_fderiv_min_max_le`) in place of the chain rule, and
    the inequality `TV ≤ ∫ ‖Dv‖` in place of upstream's equality.
  - `totalVariationOn_add_const`, `totalVariationOn_neg`, `totalVariationOn_const_sub` and
    `totalVariationOn_sup_of_disjoint` (TotalVariation), `perimeter_compl` (Perimeter) →
    `totalVariationOn_const_sub`, `totalVariationOn_indicator_compl`,
    `totalVariationOn_add_totalVariationOn_le_union`. Changed: one-step proof of the constant
    shift and negation; superadditivity (not additivity) for arbitrary disjoint sets, with a sign
    case split instead of upstream's local integrability hypothesis.
  - `enorm_fderiv_min_infDist_ae_eq` and
    `measure_thickening_sdiff_closure_eq_setLIntegral_perimeter` (ParallelVolume) →
    `lintegral_totalVariationOn_infDist_le`. Changed: inequality only, from the coarea
    inequality and the everywhere bound of `enorm_fderiv_min_max_le` (no a.e. identity
    `‖D dist‖ = 1`), for the superlevel sets themselves rather than closed parallel sets.
* Everything else is original: `integral_mul_divergence_eq_neg_integral_fderiv` (the
  `C¹` version of `GMTFoundations.integral_mul_divergence_eq_neg`), the duality proof of
  `setLIntegral_enorm_fderiv_le_totalVariationOn` by mollification (upstream obtains
  `TV(u; Ω) = ∫_Ω ‖Du‖` from its smooth-approximation theory), `enorm_fderiv_min_max_le` and
  `sum_totalVariationOn_le_biUnion`.
* Changes (W. M. Feldman, 2026-12): restated for `GMTFoundations.totalVariationOn`, namespace
  `TauCeti` → `GMTFoundations`, ported to Lean/Mathlib v4.36.0 for gmt-foundations, proofs
  rewritten as described above.
-/

public section

open Set Filter Topology MeasureTheory Metric
open ContinuousLinearMap (lsmul lsmul_apply)
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Convolution Gradient

namespace GMTFoundations

variable {d : ℕ}

/-! ### Integration by parts against `C¹_c` fields -/

private lemma integrable_of_bound_of_isCompact {g : E d → ℝ} {K : Set (E d)} (hK : IsCompact K)
    (hgm : AEStronglyMeasurable g (volume.restrict K)) (C : ℝ) (hC : ∀ x ∈ K, ‖g x‖ ≤ C)
    (h0 : ∀ x ∉ K, g x = 0) : Integrable g := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have : IntegrableOn g K :=
    (MemLp.of_bound hgm C ((ae_restrict_mem hK.measurableSet).mono hC)).integrable le_top
  exact this.integrable_of_forall_notMem_eq_zero h0

/-- `Df(y) w = ∑ᵢ Df(y) eᵢ · wᵢ`. -/
private lemma fderiv_apply_eq_sum (f : E d → ℝ) (y w : E d) :
    fderiv ℝ f y w = ∑ i, fderiv ℝ f y (EuclideanSpace.single i 1) * w i := by
  simp_rw [← inner_gradient_left_eq_fderiv, EuclideanSpace.inner_single_right, PiLp.inner_apply]
  simp [mul_comm]

/-- **Integration by parts** for `f` locally Lipschitz on the open set `U` and `ψ ∈ C¹_c(U; ℝᵈ)`:
`∫_U f div ψ = -∫_U Df(ψ)`. -/
theorem integral_mul_divergence_eq_neg_integral_fderiv {U : Set (E d)} (hU : IsOpen U)
    {f : E d → ℝ} (hf : LocallyLipschitzOn U f) {ψ : E d → E d} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
    ∫ x in U, f x * divergence ψ x = -∫ x in U, fderiv ℝ f x (ψ x) := by
  set K := tsupport ψ
  have hK : IsCompact K := hψc
  have hcomp : ∀ i : Fin d, ContDiff ℝ 1 (fun y => ψ y i) := fun i =>
    (EuclideanSpace.proj i : E d →L[ℝ] ℝ).contDiff.comp hψ
  have hsupp : ∀ i : Fin d, tsupport (fun y => ψ y i) ⊆ K := fun i =>
    tsupport_comp_subset (g := fun v : E d => v i) (by simp) ψ
  have hcc : ∀ i : Fin d, HasCompactSupport (fun y => ψ y i) := fun i =>
    hψc.comp_left (g := fun v : E d => v i) (by simp)
  have hibp : ∀ i : Fin d, ∫ y in U, fderiv ℝ f y (EuclideanSpace.single i 1) * ψ y i =
      -∫ y in U, f y * fderiv ℝ (fun y => ψ y i) y (EuclideanSpace.single i 1) := fun i =>
    integral_fderiv_mul_eq_neg hU hf (hcomp i) (hcc i) ((hsupp i).trans hψU) _
  obtain ⟨Cf, hCf⟩ := exists_bound_fderiv_of_locallyLipschitzOn hU hf hK hψU
  have hψ0 : ∀ i : Fin d, ∀ y ∉ K, ψ y i = 0 := fun i y hy =>
    image_eq_zero_of_notMem_tsupport (f := fun y => ψ y i) fun h => hy (hsupp i h)
  have hdψ0 : ∀ i : Fin d, ∀ y ∉ K,
      fderiv ℝ (fun y => ψ y i) y (EuclideanSpace.single i 1) = 0 := fun i y hy => by
    rw [fderiv_of_notMem_tsupport ℝ fun h => hy (hsupp i h)]
    rfl
  have hint1 : ∀ i : Fin d,
      Integrable (fun y => fderiv ℝ f y (EuclideanSpace.single i 1) * ψ y i) := by
    intro i
    obtain ⟨M, hM⟩ := (hcomp i).continuous.bounded_above_of_compact_support (hcc i)
    refine integrable_of_bound_of_isCompact hK
      (((measurable_fderiv_apply_const ℝ f (EuclideanSpace.single i 1)).aestronglyMeasurable).mul
        (hcomp i).continuous.aestronglyMeasurable) (Cf * ‖EuclideanSpace.single i (1 : ℝ)‖ * M)
      (fun y hy => ?_)
      (fun y hy => by simp [hψ0 i y hy])
    rw [norm_mul]
    exact mul_le_mul (((fderiv ℝ f y).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hCf y hy) (norm_nonneg _))) (hM y) (norm_nonneg _)
      (by nlinarith [norm_nonneg (fderiv ℝ f y), hCf y hy,
        norm_nonneg (EuclideanSpace.single i (1 : ℝ) : E d)])
  have hint2 : ∀ i : Fin d,
      Integrable (fun y => f y * fderiv ℝ (fun y => ψ y i) y (EuclideanSpace.single i 1)) := by
    intro i
    have hc : Continuous fun y => fderiv ℝ (fun y => ψ y i) y (EuclideanSpace.single i 1) :=
      ((hcomp i).continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact ((hf.continuousOn.mono hψU).mul hc.continuousOn).integrableOn_compact hK
      |>.integrable_of_forall_notMem_eq_zero (fun y hy => by simp [hdψ0 i y hy])
  have eL : ∫ y in U, f y * divergence ψ y =
      ∑ i, ∫ y in U, f y * fderiv ℝ (fun y => ψ y i) y (EuclideanSpace.single i 1) := by
    rw [← integral_finsetSum _ fun i _ => (hint2 i).integrableOn]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [divergence_eq_sum_fderiv_coord (hψ.differentiable one_ne_zero y), Finset.mul_sum]
  have eR : ∫ y in U, fderiv ℝ f y (ψ y) =
      ∑ i, ∫ y in U, fderiv ℝ f y (EuclideanSpace.single i 1) * ψ y i := by
    rw [← integral_finsetSum _ fun i _ => (hint1 i).integrableOn]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact fderiv_apply_eq_sum f y (ψ y)
  rw [eL, eR, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [hibp i, neg_neg]

/-- A `C¹_c` field has divergence of integral zero. -/
theorem integral_divergence_eq_zero {ψ : E d → E d} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) : ∫ x, divergence ψ x = 0 := by
  have h := integral_mul_divergence_eq_neg_integral_fderiv isOpen_univ
    (LipschitzWith.const (1 : ℝ)).locallyLipschitz.locallyLipschitzOn hψ hψc (subset_univ _)
  simpa using h

/-! ### Total variation of Lipschitz functions -/

/-- For `u` locally Lipschitz on the open set `Ω`, `TV(u; Ω) ≤ ∫_Ω ‖Du‖`. -/
theorem totalVariationOn_le_setLIntegral_enorm_fderiv {Ω : Set (E d)} (hΩ : IsOpen Ω)
    {u : E d → ℝ} (hu : LocallyLipschitzOn Ω u) :
    totalVariationOn Ω u ≤ ∫⁻ x in Ω, ‖fderiv ℝ u x‖ₑ := by
  refine iSup₂_le fun ψ hψ => ?_
  obtain ⟨hψ1, hψc, hψΩ, hψn⟩ := hψ
  rw [integral_mul_divergence_eq_neg_integral_fderiv hΩ hu hψ1 hψc hψΩ]
  calc ENNReal.ofReal (-∫ x in Ω, fderiv ℝ u x (ψ x))
      ≤ ‖∫ x in Ω, fderiv ℝ u x (ψ x)‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
    _ ≤ ∫⁻ x in Ω, ‖fderiv ℝ u x (ψ x)‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ x in Ω, ‖fderiv ℝ u x‖ₑ := lintegral_mono fun x => by
        refine ((fderiv ℝ u x).le_opENorm (ψ x)).trans ?_
        refine mul_le_of_le_one_right' ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by simpa using hψn x)

/-- **Total variation of a Lipschitz function**: `TV(u; Ω) ≤ ∫_Ω ‖Du‖`. -/
theorem totalVariationOn_le_lintegral_nnnorm_fderiv {u : E d → ℝ} {K : ℝ≥0}
    (hu : LipschitzWith K u) {Ω : Set (E d)} (hΩ : IsOpen Ω) :
    totalVariationOn Ω u ≤ ∫⁻ x in Ω, ‖fderiv ℝ u x‖ₑ :=
  totalVariationOn_le_setLIntegral_enorm_fderiv hΩ hu.locallyLipschitz.locallyLipschitzOn

/-! ### Complements and disjoint unions -/

/-- Each admissible field `φ` gives `∫ χ div φ ≤ TV(χ; V)`. -/
theorem ofReal_integral_mul_divergence_le_totalVariationOn {V : Set (E d)} {φ : E d → E d}
    (hφ : IsTVTestField V 1 φ) (χ : E d → ℝ) :
    ENNReal.ofReal (∫ x, χ x * divergence φ x) ≤ totalVariationOn V χ := by
  rw [← setIntegral_mul_divergence_eq_integral χ hφ.2.2.1]
  exact le_iSup₂ (f := fun ψ (_ : IsTVTestField V 1 ψ) ↦
    ENNReal.ofReal (∫ x in V, χ x * divergence ψ x)) φ hφ

private lemma divergence_neg (ψ : E d → E d) : divergence (-ψ) = -divergence ψ := by
  funext x
  simp [divergence, fderiv_neg]

private lemma integrable_divergence {ψ : E d → E d} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) : Integrable (divergence ψ) :=
  (continuous_divergence hψ).integrable_of_hasCompactSupport
    (hψc.mono' (subset_closure.trans (tsupport_divergence_subset ψ)))

private lemma totalVariationOn_const_sub_le (V : Set (E d)) (c : ℝ) (f : E d → ℝ) :
    totalVariationOn V (fun x ↦ c - f x) ≤ totalVariationOn V f := by
  refine iSup₂_le fun ψ hψ => ?_
  have hψ' : IsTVTestField V 1 (-ψ) :=
    ⟨hψ.1.neg, hψ.2.1.neg, by rw [tsupport_neg]; exact hψ.2.2.1, fun x => by
      simpa using hψ.2.2.2 x⟩
  rw [setIntegral_mul_divergence_eq_integral _ hψ.2.2.1]
  refine le_trans ?_ (ofReal_integral_mul_divergence_le_totalVariationOn hψ' f)
  have hdiv := integrable_divergence hψ.1 hψ.2.1
  by_cases hi : Integrable (fun x ↦ f x * divergence ψ x)
  · refine le_of_eq (congrArg ENNReal.ofReal ?_)
    rw [divergence_neg]
    simp_rw [sub_mul, Pi.neg_apply, mul_neg]
    rw [integral_sub (hdiv.const_mul c) hi, integral_const_mul,
      integral_divergence_eq_zero hψ.1 hψ.2.1, integral_neg]
    ring
  · rw [integral_undef fun h => hi ?_]
    · simp
    refine ((hdiv.const_mul c).sub h).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    ring

/-- The total variation is unchanged by `f ↦ c - f`. -/
theorem totalVariationOn_const_sub (V : Set (E d)) (c : ℝ) (f : E d → ℝ) :
    totalVariationOn V (fun x ↦ c - f x) = totalVariationOn V f :=
  le_antisymm (totalVariationOn_const_sub_le V c f)
    (by simpa using totalVariationOn_const_sub_le V c (fun x ↦ c - f x))

/-- **The perimeter of the complement**: `P(sᶜ; V) = P(s; V)`. -/
theorem totalVariationOn_indicator_compl (V s : Set (E d)) :
    totalVariationOn V (sᶜ.indicator 1) = totalVariationOn V (s.indicator 1) := by
  have : sᶜ.indicator (1 : E d → ℝ) = fun x ↦ 1 - s.indicator 1 x := by
    funext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [this, totalVariationOn_const_sub]

private lemma isTVTestField_zero (V : Set (E d)) : IsTVTestField V 1 (0 : E d → E d) :=
  ⟨contDiff_const, HasCompactSupport.zero, by simp, fun x => by simp⟩

/-- **Superadditivity over disjoint sets**: `TV(χ; U) + TV(χ; W) ≤ TV(χ; U ∪ W)` for disjoint
`U`, `W` (in particular for disjoint open sets). -/
theorem totalVariationOn_add_totalVariationOn_le_union {U W : Set (E d)} (hUW : Disjoint U W)
    (χ : E d → ℝ) :
    totalVariationOn U χ + totalVariationOn W χ ≤ totalVariationOn (U ∪ W) χ := by
  unfold totalVariationOn weightedTV
  rw [iSup_subtype', iSup_subtype']
  have : Nonempty {ψ // IsTVTestField U 1 ψ} := ⟨⟨0, isTVTestField_zero U⟩⟩
  have : Nonempty {ψ // IsTVTestField W 1 ψ} := ⟨⟨0, isTVTestField_zero W⟩⟩
  refine ENNReal.iSup_add_iSup_le fun ψ₁ ψ₂ => ?_
  obtain ⟨ψ₁, h₁⟩ := ψ₁
  obtain ⟨ψ₂, h₂⟩ := ψ₂
  have h₁' : IsTVTestField (U ∪ W) 1 ψ₁ :=
    ⟨h₁.1, h₁.2.1, h₁.2.2.1.trans subset_union_left, h₁.2.2.2⟩
  have h₂' : IsTVTestField (U ∪ W) 1 ψ₂ :=
    ⟨h₂.1, h₂.2.1, h₂.2.2.1.trans subset_union_right, h₂.2.2.2⟩
  have h₁₂ : IsTVTestField (U ∪ W) 1 (ψ₁ + ψ₂) := by
    refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1,
      (tsupport_add ψ₁ ψ₂).trans (union_subset_union h₁.2.2.1 h₂.2.2.1), fun x => ?_⟩
    by_cases hx : x ∈ tsupport ψ₁
    · have : x ∉ tsupport ψ₂ := fun h => hUW.notMem_of_mem_left (h₁.2.2.1 hx) (h₂.2.2.1 h)
      simpa [image_eq_zero_of_notMem_tsupport this] using h₁.2.2.2 x
    · simpa [image_eq_zero_of_notMem_tsupport hx] using h₂.2.2.2 x
  simp only [setIntegral_mul_divergence_eq_integral _ h₁.2.2.1,
    setIntegral_mul_divergence_eq_integral _ h₂.2.2.1]
  have T₁ := ofReal_integral_mul_divergence_le_totalVariationOn h₁' χ
  have T₂ := ofReal_integral_mul_divergence_le_totalVariationOn h₂' χ
  have T₁₂ := ofReal_integral_mul_divergence_le_totalVariationOn h₁₂ χ
  unfold totalVariationOn weightedTV at T₁ T₂ T₁₂
  set a := ∫ x, χ x * divergence ψ₁ x
  set b := ∫ x, χ x * divergence ψ₂ x
  rcases le_or_gt a 0 with ha | ha
  · rw [ENNReal.ofReal_of_nonpos ha, zero_add]
    exact T₂
  rcases le_or_gt b 0 with hb | hb
  · rw [ENNReal.ofReal_of_nonpos hb, add_zero]
    exact T₁
  have hi₁ : Integrable (fun x ↦ χ x * divergence ψ₁ x) := by
    by_contra h
    exact ha.ne' (integral_undef h)
  have hi₂ : Integrable (fun x ↦ χ x * divergence ψ₂ x) := by
    by_contra h
    exact hb.ne' (integral_undef h)
  have hdiv : divergence (ψ₁ + ψ₂) = divergence ψ₁ + divergence ψ₂ := by
    funext x
    have := fderiv_add (h₁.1.differentiable one_ne_zero x) (h₂.1.differentiable one_ne_zero x)
    rw [Pi.add_apply, divergence, divergence, divergence, this]
    simp
  rw [← ENNReal.ofReal_add ha.le hb.le]
  refine le_trans (le_of_eq ?_) T₁₂
  rw [hdiv]
  simp_rw [Pi.add_apply, mul_add]
  rw [integral_add hi₁ hi₂]

/-- **Superadditivity over finitely many pairwise disjoint sets**:
`∑ᵢ TV(χ; Uᵢ) ≤ TV(χ; ⋃ᵢ Uᵢ)`. -/
theorem sum_totalVariationOn_le_biUnion {ι : Type*} (s : Finset ι) {U : ι → Set (E d)}
    (hU : (s : Set ι).PairwiseDisjoint U) (χ : E d → ℝ) :
    ∑ i ∈ s, totalVariationOn (U i) χ ≤ totalVariationOn (⋃ i ∈ s, U i) χ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    have hs : (s : Set ι).PairwiseDisjoint U := hU.subset (by simp)
    refine (add_le_add le_rfl (ih hs)).trans (totalVariationOn_add_totalVariationOn_le_union ?_ χ)
    rw [disjoint_iUnion₂_right]
    intro i hi
    exact hU (by simp) (by simp [hi]) fun h => ha (h ▸ hi)

/-! ### Truncations -/

/-- The truncation `min (max f a) b` of a continuous `f` to `[a, b]` has derivative of norm at most
`‖Df‖` at points where `a < f < b`, and derivative `0` elsewhere (it is locally constant where
`f < a` or `f > b`, and has a local extremum where `f = a` or `f = b`). -/
theorem enorm_fderiv_min_max_le {f : E d → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (x : E d) :
    ‖fderiv ℝ (fun y ↦ min (max (f y) a) b) x‖ₑ ≤
      (Ioo a b).indicator (fun _ ↦ ‖fderiv ℝ f x‖ₑ) (f x) := by
  set g := fun y ↦ min (max (f y) a) b
  have hzero (h : fderiv ℝ g x = 0) :
      ‖fderiv ℝ g x‖ₑ ≤ (Ioo a b).indicator (fun _ ↦ ‖fderiv ℝ f x‖ₑ) (f x) := by
    rw [h]
    rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
    exact zero_le
  rcases lt_trichotomy (f x) a with h | h | h
  · refine hzero ?_
    have : g =ᶠ[𝓝 x] fun _ ↦ a := by
      filter_upwards [hf.continuousAt.eventually (gt_mem_nhds h)] with y hy
      simp [g, max_eq_right hy.le, min_eq_left hab]
    rw [this.fderiv_eq, fderiv_const_apply]
  · refine hzero (IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y ↦ ?_))
    simp only [g, h, max_self, min_eq_left hab]
    exact le_min (le_max_right _ _) hab
  rcases lt_trichotomy (f x) b with h' | h' | h'
  · have : g =ᶠ[𝓝 x] f := by
      filter_upwards [hf.continuousAt.eventually (lt_mem_nhds h),
        hf.continuousAt.eventually (gt_mem_nhds h')] with y hy hy'
      simp [g, max_eq_left hy.le, min_eq_left hy'.le]
    rw [this.fderiv_eq, indicator_of_mem (show f x ∈ Ioo a b from ⟨h, h'⟩)]
  · refine hzero (IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun y ↦ ?_))
    simp only [g, h', max_eq_left hab, min_self]
    exact min_le_right _ _
  · refine hzero ?_
    have : g =ᶠ[𝓝 x] fun _ ↦ b := by
      filter_upwards [hf.continuousAt.eventually (lt_mem_nhds h')] with y hy
      simp [g, max_eq_left (hab.trans hy.le), min_eq_right hy.le]
    rw [this.fderiv_eq, fderiv_const_apply]

/-! ### The coarea inequality `∫ P ≤ ∫ ‖Du‖` -/

section Coarea

variable {u : E d → ℝ} {Ω : Set (E d)}

/-- The piecewise linear approximation `min (max (c (u - t)) 0) 1` of `1_{u > t}`. -/
private def ramp (u : E d → ℝ) (c t : ℝ) (y : E d) : ℝ := min (max (c * (u y - t)) 0) 1

private lemma ramp_mem_Icc (c t : ℝ) (y : E d) : ramp u c t y ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

private lemma continuous_ramp (hu : Continuous u) (c t : ℝ) : Continuous (ramp u c t) := by
  unfold ramp
  fun_prop

private lemma locallyLipschitz_ramp (hu : LocallyLipschitz u) (c t : ℝ) :
    LocallyLipschitz (ramp u c t) :=
  (((contDiff_const.mul (contDiff_id.sub contDiff_const) :
    ContDiff ℝ 1 fun r : ℝ ↦ c * (r - t)).locallyLipschitz.comp hu).max_const 0).min_const 1

/-- `‖D ramp‖ ≤ c ‖Du‖ 1_{u - 1/c < t < u}`. -/
private lemma enorm_fderiv_ramp_le (hu : Continuous u) {c : ℝ} (hc : 0 < c) (t : ℝ) (x : E d) :
    ‖fderiv ℝ (ramp u c t) x‖ₑ ≤
      (Ioo (u x - c⁻¹) (u x)).indicator 1 t * (ENNReal.ofReal c * ‖fderiv ℝ u x‖ₑ) := by
  have hf : Continuous fun y ↦ c * (u y - t) := by fun_prop
  refine (enorm_fderiv_min_max_le hf zero_le_one x).trans ?_
  by_cases hx : c * (u x - t) ∈ Ioo (0 : ℝ) 1
  · have ht : t ∈ Ioo (u x - c⁻¹) (u x) := by
      obtain ⟨h0, h1⟩ := hx
      have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
      constructor <;> nlinarith [inv_pos.2 hc]
    rw [indicator_of_mem hx, indicator_of_mem ht, Pi.one_apply, one_mul,
      show (fun y ↦ c * (u y - t)) = c • fun y ↦ u y - t from rfl, fderiv_const_smul_field,
      Pi.smul_apply, fderiv_sub_const, eNorm_smul, Real.eNorm_of_nonneg hc.le]
  · simp [indicator_of_notMem hx]

/-- The ramps converge to `1_{u > t}` in `L¹_loc`. -/
private lemma tendstoLpLoc_ramp (hu : Continuous u) (t : ℝ) (Ω : Set (E d)) :
    TendstoLpLoc 1 volume Ω (fun n : ℕ ↦ ramp u ((n : ℝ) + 1) t)
      ({x | t < u x}.indicator 1) atTop := by
  intro K' _ hK'
  have hχ : Measurable ({x | t < u x}.indicator (1 : E d → ℝ)) :=
    measurable_const.indicator (measurableSet_lt measurable_const hu.measurable)
  have hlim := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict K')
    (F := fun (n : ℕ) x ↦ ‖ramp u ((n : ℝ) + 1) t x - {x | t < u x}.indicator 1 x‖ₑ)
    (f := 0) (fun _ ↦ 1)
    (fun n ↦ ((continuous_ramp hu _ t).measurable.sub hχ).eNorm)
    (fun n ↦ Eventually.of_forall fun x ↦ ?_)
    (by simpa using hK'.measure_lt_top.ne) (Eventually.of_forall fun x ↦ ?_)
  · simp only [Pi.zero_apply, lintegral_zero] at hlim
    refine hlim.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [eLpNorm_one_eq_lintegral_eNorm
      ((continuous_ramp hu _ t).measurable.sub hχ).aestronglyMeasurable]
    rfl
  · change ‖_‖ₑ ≤ 1
    obtain ⟨h0, h1⟩ := ramp_mem_Icc (u := u) ((n : ℝ) + 1) t x
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (abs_sub_le_iff.2 ⟨?_, ?_⟩) <;>
      by_cases hx : t < u x <;> simp [hx] <;> linarith
  · refine tendsto_const_nhds.congr' ?_
    by_cases hx : t < u x
    · obtain ⟨N, hN⟩ := exists_nat_gt (u x - t)⁻¹
      filter_upwards [eventually_ge_atTop N] with n hn
      have hpos : 0 < u x - t := sub_pos.2 hx
      have h1 : 1 ≤ ((n : ℝ) + 1) * (u x - t) := by
        have : (u x - t)⁻¹ ≤ (n : ℝ) + 1 := by
          have : (N : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        calc (1 : ℝ) = (u x - t)⁻¹ * (u x - t) := (inv_mul_cancel₀ hpos.ne').symm
          _ ≤ ((n : ℝ) + 1) * (u x - t) := mul_le_mul_of_nonneg_right this hpos.le
      simp [ramp, hx, min_eq_right (h1.trans (le_max_left _ _))]
    · refine Eventually.of_forall fun n ↦ ?_
      have : ((n : ℝ) + 1) * (u x - t) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [not_lt.1 hx])
      simp [ramp, hx, max_eq_right this]

/-- **The coarea inequality** for a Lipschitz `u`: `∫_ℝ P({u > t}; Ω) dt ≤ ∫_Ω ‖Du‖`. -/
theorem lintegral_totalVariationOn_le_setLIntegral_enorm_fderiv {K : ℝ≥0}
    (hu : LipschitzWith K u) (hΩ : IsOpen Ω) :
    ∫⁻ t, totalVariationOn Ω ({x | t < u x}.indicator 1) ≤ ∫⁻ x in Ω, ‖fderiv ℝ u x‖ₑ := by
  have huc := hu.continuous
  set c : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hc (n : ℕ) : 0 < c n := by positivity
  let G : ℕ → ℝ → E d → ℝ≥0∞ := fun n t x ↦
    (Ioo (u x - (c n)⁻¹) (u x)).indicator 1 t * (ENNReal.ofReal (c n) * ‖fderiv ℝ u x‖ₑ)
  have hG (n : ℕ) : Measurable (Function.uncurry (G n)) := by
    have hS : MeasurableSet {p : ℝ × E d | u p.2 - (c n)⁻¹ < p.1 ∧ p.1 < u p.2} :=
      (measurableSet_lt (by fun_prop) measurable_fst).inter
        (measurableSet_lt measurable_fst (by fun_prop))
    have : Function.uncurry (G n) = fun p ↦
        {p : ℝ × E d | u p.2 - (c n)⁻¹ < p.1 ∧ p.1 < u p.2}.indicator 1 p *
          (ENNReal.ofReal (c n) * ‖fderiv ℝ u p.2‖ₑ) := by
      funext p
      simp only [Function.uncurry, G, indicator_apply, mem_Ioo, mem_ofPred_eq, Pi.one_apply]
    rw [this]
    exact (measurable_one.indicator hS).mul
      (measurable_const.mul ((measurable_fderiv ℝ u).eNorm.comp measurable_snd))
  -- each `G n` integrates to `∫_Ω ‖Du‖`
  have hint (n : ℕ) : ∫⁻ t, ∫⁻ x in Ω, G n t x = ∫⁻ x in Ω, ‖fderiv ℝ u x‖ₑ := by
    rw [lintegral_lintegral_swap (hG n).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    simp only [G]
    rw [lintegral_mul_const _ (measurable_one.indicator measurableSet_Ioo),
      lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo, sub_sub_cancel, ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.2 (hc n).le), inv_mul_cancel₀ (hc n).ne',
      ENNReal.ofReal_one, one_mul]
  -- lower semicontinuity at each level
  have hlsc (t : ℝ) : totalVariationOn Ω ({x | t < u x}.indicator 1) ≤
      liminf (fun n ↦ ∫⁻ x in Ω, G n t x) atTop := by
    have hv (n : ℕ) := locallyLipschitz_ramp hu.locallyLipschitz (c n) t
    refine (weightedTV_le_liminf 1 (fun n ↦ ramp u (c n) t) _
      (fun n ↦ (hv n).continuous.locallyIntegrable.locallyIntegrableOn Ω)
      (((locallyIntegrable_const 1).indicator
        (measurableSet_lt measurable_const huc.measurable)).locallyIntegrableOn Ω)
      (tendstoLpLoc_ramp huc t Ω)).trans (liminf_le_liminf (Eventually.of_forall fun n ↦ ?_))
    exact (totalVariationOn_le_setLIntegral_enorm_fderiv hΩ (hv n).locallyLipschitzOn).trans
      (lintegral_mono fun x ↦ enorm_fderiv_ramp_le huc (hc n) t x)
  -- Fatou's lemma and Tonelli's theorem
  calc ∫⁻ t, totalVariationOn Ω ({x | t < u x}.indicator 1)
      ≤ ∫⁻ t, liminf (fun n ↦ ∫⁻ x in Ω, G n t x) atTop := lintegral_mono hlsc
    _ ≤ liminf (fun n ↦ ∫⁻ t, ∫⁻ x in Ω, G n t x) atTop :=
        lintegral_liminf_le' fun n ↦ (hG n).lintegral_prod_right'.aemeasurable
    _ = ∫⁻ x in Ω, ‖fderiv ℝ u x‖ₑ := by simp_rw [hint, liminf_const]

end Coarea

/-! ### The reverse inequality `∫ ‖Du‖ ≤ TV(u)` -/

section Reverse

variable {u : E d → ℝ} {Ω : Set (E d)}

private lemma norm_normed_convolution_le {g : E d → E d} (hg : ∀ x, ‖g x‖ ≤ 1)
    (ρ : ContDiffBump (0 : E d)) (x : E d) :
    ‖(ρ.normed volume ⋆[lsmul ℝ ℝ, volume] g) x‖ ≤ 1 := by
  rw [convolution_def]
  refine (norm_integral_le_of_norm_le ρ.integrable_normed
    (Eventually.of_forall fun t ↦ ?_)).trans_eq ρ.integral_normed
  rw [lsmul_apply, norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed t)]
  exact mul_le_of_le_one_right (ρ.nonneg_normed t) (hg _)

/-- For `u` Lipschitz and `C ⊆ Ω` compact, `∫_C ‖Du‖ ≤ TV(u; Ω)`: test against mollifications of
the field `-1_C ∇u/|∇u|`. -/
private lemma setLIntegral_enorm_fderiv_le_totalVariationOn_of_isCompact {K : ℝ≥0}
    (hu : LipschitzWith K u) (hΩ : IsOpen Ω) {C : Set (E d)} (hC : IsCompact C) (hCΩ : C ⊆ Ω) :
    ∫⁻ x in C, ‖fderiv ℝ u x‖ₑ ≤ totalVariationOn Ω u := by
  obtain ⟨δ, hδ, hδΩ⟩ := hC.exists_cthickening_subset_open hΩ hCΩ
  set S := cthickening δ C
  have hS : IsCompact S := hC.cthickening
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hS.measure_lt_top.ne
  have hbd (x : E d) : ‖∇ u x‖ ≤ K := by
    rw [norm_gradient_eq_norm_fderiv]
    exact norm_fderiv_le_of_lipschitz ℝ hu
  -- the field `-∇u/|∇u|` on `C`
  set f₀ : E d → E d := fun x ↦ -(‖∇ u x‖⁻¹ • ∇ u x)
  have hf₀ (x : E d) : ‖f₀ x‖ ≤ 1 := by
    rcases eq_or_ne ‖∇ u x‖ 0 with h | h
    · simp [f₀, h]
    · rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]
  have hf₀m : Measurable f₀ := ((measurable_gradient u).norm.inv.smul (measurable_gradient u)).neg
  set g := C.indicator f₀
  have hg1 (x : E d) : ‖g x‖ ≤ 1 := (norm_indicator_le_norm_self _ _).trans (hf₀ x)
  have hgi : LocallyIntegrable g := by
    refine Integrable.locallyIntegrable ((integrable_indicator_iff hC.measurableSet).2 ?_)
    exact Measure.integrableOn_of_bounded hC.measure_lt_top.ne hf₀m.aestronglyMeasurable
      (Eventually.of_forall hf₀)
  -- its mollifications
  set ψ : ℕ → E d → E d := fun k ↦
    (mollifierBump k : ContDiffBump (0 : E d)).normed volume ⋆[lsmul ℝ ℝ, volume] g
  have hψs (k : ℕ) : ContDiff ℝ 1 (ψ k) :=
    (mollifierBump k).hasCompactSupport_normed.contDiff_convolution_left _
      (mollifierBump k).contDiff_normed hgi
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_mollifierBump_rOut (n := d) |>.eventually
    (gt_mem_nhds hδ))
  have hsupp (k : ℕ) (hk : N ≤ k) : Function.support (ψ k) ⊆ S := by
    refine (support_convolution_subset _).trans ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [ContDiffBump.support_normed_eq, mem_ball, dist_zero_right] at ha
    have hbC : b ∈ C := by
      by_contra h
      exact hb (indicator_of_notMem h _)
    refine thickening_subset_cthickening _ _ (mem_thickening_iff.2 ⟨b, hbC, ?_⟩)
    rw [dist_eq_norm, add_sub_cancel_right]
    exact ha.trans (hN k hk)
  have htest (k : ℕ) (hk : N ≤ k) : IsTVTestField Ω 1 (ψ k) :=
    ⟨hψs k, HasCompactSupport.of_support_subset_isCompact hS (hsupp k hk),
      (closure_minimal (hsupp k hk) isClosed_cthickening).trans hδΩ,
      fun x ↦ by simpa using norm_normed_convolution_le hg1 _ x⟩
  have hzero (k : ℕ) (hk : N ≤ k) (x : E d) (hx : x ∉ S) : ψ k x = 0 :=
    Function.notMem_support.1 fun h ↦ hx (hsupp k hk h)
  -- each mollification is admissible
  have hpair (k : ℕ) (hk : N ≤ k) :
      ENNReal.ofReal (-∫ x in S, ⟪∇ u x, ψ k x⟫) ≤ totalVariationOn Ω u := by
    have h := le_iSup₂ (f := fun ψ (_ : IsTVTestField Ω 1 ψ) ↦
      ENNReal.ofReal (∫ x in Ω, u x * divergence ψ x)) (ψ k) (htest k hk)
    rw [integral_mul_divergence_eq_neg_integral_fderiv hΩ hu.locallyLipschitz.locallyLipschitzOn
      (htest k hk).1 (htest k hk).2.1 (htest k hk).2.2.1] at h
    refine le_of_eq_of_le ?_ h
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hzero k hk x hx],
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [hzero k hk x fun h ↦ hx (hδΩ h)]]
    simp_rw [inner_gradient_left_eq_fderiv]
  -- dominated convergence
  have hlim : Tendsto (fun k ↦ ∫ x in S, ⟪∇ u x, ψ k x⟫) atTop
      (𝓝 (∫ x in S, ⟪∇ u x, g x⟫)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (K : ℝ))
      (fun k ↦ (Measurable.inner (measurable_gradient u)
        (hψs k).continuous.measurable).aestronglyMeasurable)
      (integrable_const _) (fun k ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · refine (norm_inner_le_norm _ _).trans ?_
      simpa using mul_le_mul (hbd x) (norm_normed_convolution_le hg1 _ x) (norm_nonneg _)
        K.coe_nonneg
    · filter_upwards [ae_restrict_of_ae
        (ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable tendsto_mollifierBump_rOut
          (Eventually.of_forall fun k ↦ mollifierBump_rOut_le k) hgi)] with x hx
      exact ((continuous_const.inner continuous_id).tendsto _).comp hx
  have hval : ∫ x in S, ⟪∇ u x, g x⟫ = -∫ x in C, ‖∇ u x‖ := by
    have : (fun x ↦ ⟪∇ u x, g x⟫) = C.indicator fun x ↦ -‖∇ u x‖ := by
      funext x
      by_cases hx : x ∈ C
      · simp only [g, indicator_of_mem hx, f₀, inner_neg_right, inner_smul_right,
          real_inner_self_eq_norm_sq]
        rcases eq_or_ne ‖∇ u x‖ 0 with h | h
        · simp [h]
        · field_simp
      · simp [g, indicator_of_notMem hx]
    rw [this, integral_indicator hC.measurableSet, Measure.restrict_restrict hC.measurableSet,
      inter_eq_left.2 (self_subset_cthickening C), integral_neg]
  have hint : IntegrableOn (fun x ↦ ‖∇ u x‖) C :=
    Measure.integrableOn_of_bounded hC.measure_lt_top.ne
      (measurable_gradient u).norm.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
        simpa using hbd x)
  have hL : ∫⁻ x in C, ‖fderiv ℝ u x‖ₑ = ENNReal.ofReal (∫ x in C, ‖∇ u x‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x ↦ norm_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [norm_gradient_eq_norm_fderiv, ofReal_norm]
  have hneg := hlim.neg
  rw [hval, neg_neg] at hneg
  rw [hL]
  exact le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp hneg)
    (eventually_atTop.2 ⟨N, hpair⟩)

/-- **Total variation of a Lipschitz function, reverse inequality**: `∫_Ω ‖Du‖ ≤ TV(u; Ω)`. -/
theorem setLIntegral_enorm_fderiv_le_totalVariationOn {K : ℝ≥0} (hu : LipschitzWith K u)
    (hΩ : IsOpen Ω) : ∫⁻ x in Ω, ‖fderiv ℝ u x‖ₑ ≤ totalVariationOn Ω u := by
  rw [← withDensity_apply _ hΩ.measurableSet]
  refine measure_le_of_forall_isCompact hΩ fun C hC hCΩ ↦ ?_
  rw [withDensity_apply _ hC.measurableSet]
  exact setLIntegral_enorm_fderiv_le_totalVariationOn_of_isCompact hu hΩ hC hCΩ

/-- **Total variation of a Lipschitz function**: `TV(u; Ω) = ∫_Ω ‖Du‖`. -/
theorem totalVariationOn_eq_setLIntegral_enorm_fderiv {K : ℝ≥0} (hu : LipschitzWith K u)
    (hΩ : IsOpen Ω) : totalVariationOn Ω u = ∫⁻ x in Ω, ‖fderiv ℝ u x‖ₑ :=
  le_antisymm (totalVariationOn_le_lintegral_nnnorm_fderiv hu hΩ)
    (setLIntegral_enorm_fderiv_le_totalVariationOn hu hΩ)

end Reverse

/-! ### The layer-cake inequality `TV(u) ≤ ∫ P` -/

/-- **The layer-cake inequality** for a continuous `u`: `TV(u; Ω) ≤ ∫_ℝ P({u > t}; Ω) dt`. -/
theorem totalVariationOn_le_lintegral_totalVariationOn {u : E d → ℝ} (hu : Continuous u)
    (Ω : Set (E d)) :
    totalVariationOn Ω u ≤ ∫⁻ t, totalVariationOn Ω ({x | t < u x}.indicator 1) := by
  refine iSup₂_le fun ψ hψ ↦ ?_
  obtain ⟨hψ1, hψc, hψΩ, hψn⟩ := hψ
  rw [setIntegral_mul_divergence_eq_integral u hψΩ]
  obtain ⟨M, hM⟩ := hψc.isCompact.exists_bound_of_continuousOn hu.continuousOn
  set I := Ioc (-M) M
  have : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hdiv := integrable_divergence hψ1 hψc
  set F : E d → ℝ → ℝ := fun x t ↦ {x | t < u x}.indicator 1 x * divergence ψ x
  have hF : Integrable (Function.uncurry F) (volume.prod (volume.restrict I)) := by
    have hS : MeasurableSet {p : E d × ℝ | p.2 < u p.1} :=
      measurableSet_lt measurable_snd (hu.measurable.comp measurable_fst)
    have heq : Function.uncurry F =
        fun p ↦ {p : E d × ℝ | p.2 < u p.1}.indicator 1 p * divergence ψ p.1 := by
      funext p
      simp [F, indicator_apply, Function.uncurry]
    refine Integrable.mono' (hdiv.norm.mul_prod (integrable_const (1 : ℝ)))
      ?_ (Eventually.of_forall fun p ↦ ?_)
    · rw [heq]
      exact ((measurable_one.indicator hS).mul
        ((continuous_divergence hψ1).measurable.comp measurable_fst)).aestronglyMeasurable
    · simp only [Function.uncurry, F, norm_mul, mul_one]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      by_cases h : p.2 < u p.1 <;> simp [h]
  have hlayer (x : E d) : ∫ t in I, F x t = (u x + M) * divergence ψ x := by
    by_cases hx : x ∈ tsupport ψ
    · have hux := abs_le.1 (by simpa using hM x hx)
      simp only [F]
      rw [integral_mul_const]
      congr 1
      have : (fun t ↦ {x | t < u x}.indicator (1 : E d → ℝ) x) = (Iio (u x)).indicator 1 := by
        funext t
        by_cases h : t < u x <;> simp [h]
      rw [this, integral_indicator_one measurableSet_Iio, measureReal_restrict_apply
        measurableSet_Iio, show Iio (u x) ∩ I = Ioo (-M) (u x) by
          ext t; simp only [I, mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
          constructor <;> intro h <;> refine ⟨?_, ?_⟩ <;> try linarith [h.1, h.2]
          exact ⟨h.1, by linarith [h.2]⟩,
        Real.volume_real_Ioo_of_le (by linarith)]
      ring
    · simp [F, image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_divergence_subset ψ h)]
  have key : ∫ x, u x * divergence ψ x = ∫ t in I, ∫ x, F x t := by
    rw [← integral_integral_swap hF]
    simp_rw [hlayer, add_mul]
    have hM0 : ∫ x, M * divergence ψ x = 0 := by
      rw [integral_const_mul, integral_divergence_eq_zero hψ1 hψc, mul_zero]
    by_cases hi : Integrable fun x ↦ u x * divergence ψ x
    · rw [integral_add hi (hdiv.const_mul M), hM0, add_zero]
    · rw [integral_undef hi, integral_undef fun h ↦ hi ?_]
      exact (h.sub (hdiv.const_mul M)).congr (Eventually.of_forall fun x ↦ by simp)
  rw [key]
  calc ENNReal.ofReal (∫ t in I, ∫ x, F x t)
      ≤ ∫⁻ t in I, ENNReal.ofReal (∫ x, F x t) :=
        ofReal_integral_le_lintegral_ofReal hF.integral_prod_right
    _ ≤ ∫⁻ t in I, totalVariationOn Ω ({x | t < u x}.indicator 1) :=
        lintegral_mono fun t ↦ ofReal_integral_mul_divergence_le_totalVariationOn
          ⟨hψ1, hψc, hψΩ, hψn⟩ _
    _ ≤ ∫⁻ t, totalVariationOn Ω ({x | t < u x}.indicator 1) := setLIntegral_le_lintegral _ _

/-! ### The coarea formula and the Minkowski bound -/

/-- **The coarea formula for Lipschitz functions** (Evans–Gariepy, Thm 5.9):
`∫_Ω ‖Du‖ = ∫_ℝ P({u > t}; Ω) dt`. -/
theorem lintegral_nnnorm_fderiv_eq_lintegral_totalVariationOn {u : E d → ℝ} {K : ℝ≥0}
    (hu : LipschitzWith K u) {Ω : Set (E d)} (hΩ : IsOpen Ω) :
    ∫⁻ x in Ω, ‖fderiv ℝ u x‖ₑ = ∫⁻ t, totalVariationOn Ω ({x | t < u x}.indicator 1) :=
  le_antisymm ((setLIntegral_enorm_fderiv_le_totalVariationOn hu hΩ).trans
      (totalVariationOn_le_lintegral_totalVariationOn hu.continuous Ω))
    (lintegral_totalVariationOn_le_setLIntegral_enorm_fderiv hu hΩ)

/-- **The coarea formula for the total variation** of a Lipschitz function:
`TV(u; Ω) = ∫_ℝ P({u > t}; Ω) dt`. -/
theorem totalVariationOn_eq_lintegral_totalVariationOn {u : E d → ℝ} {K : ℝ≥0}
    (hu : LipschitzWith K u) {Ω : Set (E d)} (hΩ : IsOpen Ω) :
    totalVariationOn Ω u = ∫⁻ t, totalVariationOn Ω ({x | t < u x}.indicator 1) := by
  rw [totalVariationOn_eq_setLIntegral_enorm_fderiv hu hΩ,
    lintegral_nnnorm_fderiv_eq_lintegral_totalVariationOn hu hΩ]

/-- **Minkowski lower bound**: the perimeters of the outer parallel sets `{infDist · K > s}`,
`0 < s < ρ`, integrate to at most the volume of the shell `{0 < infDist · K < ρ}` in `Ω`. -/
theorem lintegral_totalVariationOn_infDist_le (K : Set (E d)) {Ω : Set (E d)} (hΩ : IsOpen Ω)
    (ρ : ℝ) :
    ∫⁻ s in Ioo 0 ρ, totalVariationOn Ω ({x | s < infDist x K}.indicator 1) ≤
      volume (Ω ∩ {x | 0 < infDist x K ∧ infDist x K < ρ}) := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · simp [Ioo_eq_empty (not_lt.2 hρ)]
  set w : E d → ℝ := fun x ↦ min (max (infDist x K) 0) ρ
  have hw : LipschitzWith 1 w := (LipschitzWith.max_const (lipschitz_infDist_pt K) 0).min_const ρ
  have hS : MeasurableSet {x | 0 < infDist x K ∧ infDist x K < ρ} :=
    (measurableSet_lt measurable_const (continuous_infDist_pt K).measurable).inter
      (measurableSet_lt (continuous_infDist_pt K).measurable measurable_const)
  have hlevel (s : ℝ) (hs : s ∈ Ioo 0 ρ) : {x | s < infDist x K} = {x | s < w x} := by
    ext x
    simp only [mem_ofPred_eq, w, lt_min_iff, lt_max_iff]
    constructor
    · exact fun h ↦ ⟨Or.inl h, hs.2⟩
    · rintro ⟨h | h, -⟩
      · exact h
      · linarith [hs.1]
  calc ∫⁻ s in Ioo 0 ρ, totalVariationOn Ω ({x | s < infDist x K}.indicator 1)
      = ∫⁻ s in Ioo 0 ρ, totalVariationOn Ω ({x | s < w x}.indicator 1) :=
        setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [hlevel s hs]
    _ ≤ ∫⁻ s, totalVariationOn Ω ({x | s < w x}.indicator 1) := setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻ x in Ω, ‖fderiv ℝ w x‖ₑ := lintegral_totalVariationOn_le_setLIntegral_enorm_fderiv hw hΩ
    _ ≤ ∫⁻ x in Ω, {x | 0 < infDist x K ∧ infDist x K < ρ}.indicator 1 x := by
        refine lintegral_mono fun x ↦
          (enorm_fderiv_min_max_le (continuous_infDist_pt K) hρ.le x).trans ?_
        by_cases hx : infDist x K ∈ Ioo 0 ρ
        · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ {x | 0 < infDist x K ∧
            infDist x K < ρ} from hx), Pi.one_apply, ← ofReal_norm, ← ENNReal.ofReal_one]
          have hL : LipschitzWith 1 (infDist · K) := lipschitz_infDist_pt K
          exact ENNReal.ofReal_le_ofReal (by simpa using norm_fderiv_le_of_lipschitz ℝ hL)
        · rw [indicator_of_notMem hx]
          exact zero_le
    _ = volume (Ω ∩ {x | 0 < infDist x K ∧ infDist x K < ρ}) := by
        rw [lintegral_indicator_one hS, Measure.restrict_apply hS, inter_comm]

end GMTFoundations
