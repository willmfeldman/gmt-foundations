/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.FreeDiscontinuity.Closure.Ambrosio
public import GMTFoundations.Statements.FreeDiscontinuity
import GMTFoundations.BV.CoareaGeneral
import GMTFoundations.BV.Compactness
import GMTFoundations.FreeDiscontinuity.ApproxLimit
import GMTFoundations.FreeDiscontinuity.GSBV

/-!
# Ambrosio's SBV compactness theorem

Ambrosio's compactness theorem (`SBVCompactnessStatement`, AFP Ch. 4 for `φ(t) = tᵖ`,
`θ ≡ 1`, with an `L^∞` bound), proved as stated: a sequence `v k ∈ SBV_loc(U)` on a bounded open
`U ⊆ ℝⁿ` (`n ≥ 2`, `1 < p`) with `|v k| ≤ M`, `∫_U |∇v k|ᵖ ≤ C` and `ℋ^{n-1}(S_{v k} ∩ U) ≤ C` has a
subsequence converging in `L¹(U)` to some `v₀ ∈ SBV_loc(U)`, with `∇v k ⇀ ∇v₀` weakly in `Lᵖ(U)` and
`ℋ^{n-1}(S_{v₀} ∩ A) ≤ liminf ℋ^{n-1}(S_{v k} ∩ A)` for open `A ⊆ U`.

## Main results

* `exists_tendsto_lintegral_of_isSBVLoc` (AFP Ch. 4, first half): a
  subsequence converges in `L¹(U)`. On each `V ⋐ U` the variation is bounded
  (`IsSBVLoc.totalVariationOn_le`), so BV compactness gives `L¹_loc(U)` convergence of the
  truncations `T_M v k`; the uniform bound and `|U| < ∞` upgrade it to `L¹(U)`.
* `sbvCompactness : SBVCompactnessStatement n p`: the closure theorem
  (`Closure/Ambrosio.lean`) for the convergent subsequence. As in AFP Ch. 4, only the
  BV-compactness extraction is needed; the closure statements hold for the whole subsequence.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Thms 3.23, 4.7, 4.8.
-/

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal

namespace GMTFoundations

@[expose] public noncomputable section

variable {n : ℕ} {p : ℝ} {U : Set (Rn n)}

/-- **`L¹` compactness for the class of `SBVCompactnessStatement`** (AFP Ch. 4, first half). -/
theorem exists_tendsto_lintegral_of_isSBVLoc (hn : 2 ≤ n) (hp : 1 < p) (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {v : ℕ → Rn n → ℝ} {M C : ℝ}
    (hv : ∀ k, IsSBVLoc U (v k)) (hM : ∀ k, ∀ᵐ x ∂(volume.restrict U), |v k x| ≤ M)
    (hgrad : ∀ k, ∫⁻ x in U, ‖apGrad (v k) x‖ₑ ^ p ≤ ENNReal.ofReal C)
    (hjump : ∀ k, hausdorffN n (n - 1) (jumpSet (v k) ∩ U) ≤ ENNReal.ofReal C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v₀ : Rn n → ℝ, Measurable v₀ ∧
      Tendsto (fun k ↦ ∫⁻ x in U, ‖v (φ k) x - v₀ x‖ₑ) atTop (𝓝 0) := by
  set M' := max M 0 with hM'_def
  have hM' : 0 ≤ M' := le_max_right _ _
  set χ : ℕ → Rn n → ℝ := fun k ↦ truncate M' (v k) with hχ_def
  have hχb : ∀ k x, |χ k x| ≤ M' := fun k x ↦ abs_truncate_le hM' _ x
  have hχv : ∀ k, χ k =ᵐ[volume.restrict U] v k := fun k ↦
    (hM k).mono fun x hx ↦ truncate_of_abs_le (hx.trans (le_max_left _ _))
  have hmeas : ∀ k, AEStronglyMeasurable (χ k) (volume.restrict U) := fun k ↦
    (aemeasurable_truncate ((hv k).aemeasurable hU) M').aestronglyMeasurable
  have hvolU : volume U ≠ ∞ := hUb.measure_lt_top.ne
  -- uniform variation bounds on `V ⋐ U`
  have hTV : ∀ V, IsOpen V → CompactlyContained V U →
      ∃ P : ℝ, ∀ k, totalVariationOn V (χ k) ≤ ENNReal.ofReal P := by
    intro V hV hVU
    have hVU' : V ⊆ U := subset_closure.trans hVU.2
    set Q := volume V + ENNReal.ofReal C + ENNReal.ofReal (2 * M) * ENNReal.ofReal C
    have hQ : Q ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨ne_top_of_le_ne_top hvolU (measure_mono hVU'), ENNReal.ofReal_ne_top⟩,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
    refine ⟨Q.toReal, fun k ↦ ?_⟩
    rw [ENNReal.ofReal_toReal hQ,
      totalVariationOn_congr_ae_restrict (ae_restrict_of_ae_restrict_of_subset hVU' (hχv k))]
    exact (hv k).totalVariationOn_le hn hp.le hU hV hVU (hM k) (hgrad k) (hjump k)
  obtain ⟨φ, hφ, χ₀, hχ₀m, hconv⟩ :=
    exists_tendstoLpLoc_subseq_of_TV hU χ hmeas ⟨M', fun k x _ ↦ hχb k x⟩ hTV
  -- the truncated limit
  set v₀ := truncate M' χ₀ with hv₀_def
  have hv₀b : ∀ x, |v₀ x| ≤ M' := fun x ↦ abs_truncate_le hM' _ x
  have hpt : ∀ k x, ‖χ (φ k) x - v₀ x‖ₑ ≤ ‖χ (φ k) x - χ₀ x‖ₑ := by
    intro k x
    have h := abs_truncate_sub_truncate_le M' (χ (φ k)) χ₀ x
    rw [truncate_of_abs_le (hχb _ x)] at h
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal h
  -- local `L¹` convergence
  have hloc : ∀ K ⊆ U, IsCompact K →
      Tendsto (fun k ↦ ∫⁻ x in K, ‖χ (φ k) x - v₀ x‖ₑ) atTop (𝓝 0) := by
    intro K hKU hK
    have h := hconv K hKU hK
    have hm : ∀ k, AEStronglyMeasurable (χ (φ k) - χ₀) (volume.restrict K) := fun k ↦
      ((hmeas _).mono_set hKU).sub hχ₀m.aestronglyMeasurable
    simp_rw [eLpNorm_one_eq_lintegral_eNorm (hm _)] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun k ↦ lintegral_mono fun x ↦ hpt k x
  -- the exhaustion and the uniform bound upgrade to `L¹(U)`
  obtain ⟨W, -, hWc, hWU, hWmono, hWun⟩ := exists_monotone_isOpen_isCompact_closure_iUnion_eq hU
  have hdiff : Tendsto (fun j ↦ volume (U \ closure (W j))) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := volume) (s := fun j ↦ U \ closure (W j))
      (fun j ↦ (hU.measurableSet.diff isClosed_closure.measurableSet).nullMeasurableSet)
      (fun i j hij ↦ sdiff_subset_sdiff_right (closure_mono (hWmono hij)))
      ⟨0, ne_top_of_le_ne_top hvolU (measure_mono sdiff_subset)⟩
    have hempty : (⋂ j, U \ closure (W j)) = ∅ := by
      refine eq_empty_of_subset_empty fun x hx ↦ ?_
      have hxU : x ∈ U := (mem_iInter.1 hx 0).1
      rw [← hWun, mem_iUnion] at hxU
      obtain ⟨j, hxj⟩ := hxU
      exact (mem_iInter.1 hx j).2 (subset_closure hxj)
    rw [hempty, measure_empty] at h
    exact h
  have h2 : Tendsto (fun j ↦ ENNReal.ofReal (2 * M') * volume (U \ closure (W j))) atTop
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hdiff (Or.inr ENNReal.ofReal_ne_top)
      (a := ENNReal.ofReal (2 * M'))
  refine ⟨φ, hφ, v₀, measurable_truncate hχ₀m M', ENNReal.tendsto_atTop_zero.2 fun ε hε ↦ ?_⟩
  obtain ⟨j, hj⟩ := ENNReal.tendsto_atTop_zero.1 h2 (ε / 2) (ENNReal.half_pos hε.ne')
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1 (hloc _ (hWU j) (hWc j)) (ε / 2)
    (ENNReal.half_pos hε.ne')
  refine ⟨N, fun k hk ↦ ?_⟩
  have hout : ∫⁻ x in U \ closure (W j), ‖χ (φ k) x - v₀ x‖ₑ ≤ ε / 2 := by
    calc ∫⁻ x in U \ closure (W j), ‖χ (φ k) x - v₀ x‖ₑ
        ≤ ∫⁻ _ in U \ closure (W j), ENNReal.ofReal (2 * M') := lintegral_mono fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans
            (by linarith [hχb (φ k) x, hv₀b x]))
      _ = ENNReal.ofReal (2 * M') * volume (U \ closure (W j)) := setLIntegral_const _ _
      _ ≤ ε / 2 := hj j le_rfl
  calc ∫⁻ x in U, ‖v (φ k) x - v₀ x‖ₑ = ∫⁻ x in U, ‖χ (φ k) x - v₀ x‖ₑ :=
        lintegral_congr_ae (by filter_upwards [hχv (φ k)] with x hx; rw [hx])
    _ = (∫⁻ x in U ∩ closure (W j), ‖χ (φ k) x - v₀ x‖ₑ) +
          ∫⁻ x in U \ closure (W j), ‖χ (φ k) x - v₀ x‖ₑ :=
        (lintegral_inter_add_sdiff _ _ isClosed_closure.measurableSet).symm
    _ ≤ ε / 2 + ε / 2 := by
        refine add_le_add ?_ hout
        rw [inter_eq_right.2 (hWU j)]
        exact hN k hk
    _ = ε := ENNReal.add_halves ε

/-- **Ambrosio's SBV compactness theorem with an `L^∞` bound** (AFP Ch. 4), as
stated in `Statements/FreeDiscontinuity.lean`. A subsequence converges in `L¹(U)`
(`exists_tendsto_lintegral_of_isSBVLoc`); along it the closure theorem gives `v₀ ∈ SBV_loc(U)`
(`isSBVLoc_of_tendsto`), `∇v k ⇀ ∇v₀` (`tendstoWeakLp_apGrad_of_tendsto`) and the lower
semicontinuity of the jump term on every open `A ⊆ U`
(`hausdorffN_jumpSet_inter_le_liminf_of_tendsto`). -/
theorem sbvCompactness : SBVCompactnessStatement n p := by
  intro hn hp U hU hUb v M C hv hM hgrad hjump
  obtain ⟨φ, hφ, v₀, hv₀m, hL1⟩ :=
    exists_tendsto_lintegral_of_isSBVLoc hn hp hU hUb hv hM hgrad hjump
  refine ⟨φ, v₀, hφ, isSBVLoc_of_tendsto hn hp hU hUb (v := fun k ↦ v (φ k)) (fun k ↦ hv _)
    (fun k ↦ hM _) (fun k ↦ hgrad _) (fun k ↦ hjump _) hv₀m.aemeasurable hL1, hL1,
    tendstoWeakLp_apGrad_of_tendsto hn hp hU hUb (v := fun k ↦ v (φ k)) (fun k ↦ hv _)
      (fun k ↦ hM _) (fun k ↦ hgrad _) (fun k ↦ hjump _) hv₀m.aemeasurable hL1,
    fun A hA hAU ↦ hausdorffN_jumpSet_inter_le_liminf_of_tendsto hn hp hU hUb
      (v := fun k ↦ v (φ k)) (fun k ↦ hv _) (fun k ↦ hM _) (fun k ↦ hgrad _) (fun k ↦ hjump _)
      hv₀m.aemeasurable hL1 hA hAU⟩

end

end GMTFoundations
