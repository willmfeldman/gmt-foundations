/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Defs.BV
public import GMTFoundations.Perimeter.CriterionLines
import GMTFoundations.BV.Coarea
import GMTFoundations.BV.CountableTests
import GMTFoundations.BV.TotalVariation
import GMTFoundations.Perimeter.Mollify

/-!
# Slicing the perimeter by parallel hyperplanes

For `S ⊆ ℝ^{m+1}`, a coordinate `i` and a level `c ∈ ℝ`, the hyperplane section
`S_c = {z ∈ ℝ^m | (z with c inserted at i) ∈ S}` is `hyperplaneSlice i c S`, with the coordinate
insertion `insertCoord i c : ℝ^m → ℝ^{m+1}`. With `P(S; Ω) = totalVariationOn Ω (S.indicator 1)`,
this file proves the slicing inequality

`∫_ℝ P(S_c; Ω'_c) dc ≤ P(S; Ω)`

for measurable `S`, open `Ω` and open `Ω'` with room `Ω' + B̄_ε ⊆ Ω` (the inequality half of
Ambrosio–Fusco–Pallara Thm 3.103 and Maggi Prop. 18.5, with room). The left side is a lower
Lebesgue integral: no measurability of `c ↦ P(S_c; Ω'_c)` is needed.

## Main results

* `GMTFoundations.measurePreserving_insertCoord`: `(c, z) ↦ insertCoord i c z` preserves
  Lebesgue measure.
* `GMTFoundations.lintegral_totalVariationOn_hyperplaneSlice_le`: the slicing inequality.
* `GMTFoundations.ae_totalVariationOn_hyperplaneSlice_lt_top`: almost every section of a set of
  finite perimeter has finite perimeter.
* `GMTFoundations.aemeasurable_totalVariationOn_hyperplaneSlice`: the section perimeters in a
  fixed bounded set are a.e. measurable in the level.

## Proof

Let `u_k = 1_S ⋆ ρ_k` with `ρ_k` the standard bumps, `rOut ≤ ε` for large `k`. Then
`∫_{Ω'} |Du_k| ≤ P(S; Ω)` (`lintegral_norm_fderiv_mollify_indicator_le_totalVariationOn`). On each
slice, `u_k(·_c)` is smooth and `P(u_k(·_c); Ω'_c) ≤ ∫_{Ω'_c} |Du_k(·_c)|`, since the insertion
is an affine isometric embedding. Tonelli's theorem gives
`∫_c ∫_{Ω'_c} |Du_k(·_c)| = ∫_{Ω'} |Du_k|`.
Since `u_k → 1_S` a.e., for a.e. `c` the slices converge a.e. on `ℝ^m`, hence in `L¹_loc(Ω'_c)` by
dominated convergence (`0 ≤ u_k ≤ 1`). Lower semicontinuity of the total variation on each such
slice and Fatou's lemma conclude. The a.e. measurability comes from the countable family of test
fields of `GMTFoundations/BV/CountableTests.lean`.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Theorem 3.103.
* F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge University
  Press, 2012, Proposition 18.5.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace GMTFoundations

variable {m : ℕ}

@[expose] public section

/-- Insert `c` as the `i`-th coordinate: `ℝ^m → ℝ^{m+1}`. -/
def insertCoord (i : Fin (m + 1)) (c : ℝ) (z : E m) : E (m + 1) :=
  WithLp.toLp 2 (i.insertNth c (WithLp.ofLp z))

/-- The section `{z | insertCoord i c z ∈ S}` of `S ⊆ ℝ^{m+1}` by the hyperplane `{xᵢ = c}`. -/
def hyperplaneSlice (i : Fin (m + 1)) (c : ℝ) (S : Set (E (m + 1))) : Set (E m) :=
  insertCoord i c ⁻¹' S

end

public section

/-- `insertCoord i c` is the inverse of the coordinate splitting at `i`, applied to `(c, z)`. -/
theorem insertCoord_eq_splitCoord_symm (i : Fin (m + 1)) (c : ℝ) (z : E m) :
    insertCoord i c z = (splitCoord i).symm (c, WithLp.ofLp z) :=
  rfl

/-- `(c, z) ↦ insertCoord i c z` preserves Lebesgue measure. -/
theorem measurePreserving_insertCoord (i : Fin (m + 1)) :
    MeasurePreserving (fun p : ℝ × E m => insertCoord i p.1 p.2) volume volume := by
  have h1 : MeasurePreserving (fun p : ℝ × E m => (p.1, WithLp.ofLp p.2)) volume volume :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin m))
  exact ((measurePreserving_splitCoord i).symm _).comp h1

end

/-! ### The insertion map -/

@[simp]
private theorem insertCoord_apply_same (i : Fin (m + 1)) (c : ℝ) (z : E m) :
    insertCoord i c z i = c := by
  simp [insertCoord]

@[simp]
private theorem insertCoord_apply_succAbove (i : Fin (m + 1)) (c : ℝ) (z : E m) (j : Fin m) :
    insertCoord i c z (i.succAbove j) = z j := by
  simp [insertCoord]

private theorem continuous_insertCoord (i : Fin (m + 1)) :
    Continuous (fun p : ℝ × E m => insertCoord i p.1 p.2) :=
  (PiLp.continuous_toLp 2 _).comp (Continuous.finInsertNth (A := fun _ : Fin (m + 1) => ℝ) i
    continuous_fst ((PiLp.continuous_ofLp 2 _).comp continuous_snd))

/-- The linear part `z ↦ insertCoord i 0 z` of the insertion. -/
private noncomputable def insertCoordL (i : Fin (m + 1)) : E m →L[ℝ] E (m + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := insertCoord i 0
      map_add' := fun z w => by
        refine PiLp.ext fun j => ?_
        induction j using Fin.succAboveCases i <;> simp
      map_smul' := fun a z => by
        refine PiLp.ext fun j => ?_
        induction j using Fin.succAboveCases i <;> simp }

private theorem insertCoordL_apply (i : Fin (m + 1)) (z : E m) :
    insertCoordL i z = insertCoord i 0 z :=
  rfl

private theorem insertCoord_eq_add (i : Fin (m + 1)) (c : ℝ) :
    insertCoord i c = fun z => insertCoord i c 0 + insertCoordL i z := by
  funext z
  refine PiLp.ext fun j => ?_
  induction j using Fin.succAboveCases i <;> simp [insertCoordL_apply]

private theorem norm_insertCoordL_apply (i : Fin (m + 1)) (z : E m) :
    ‖insertCoordL i z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_succAbove _ i]
  simp [insertCoordL_apply]

private theorem norm_insertCoordL_le (i : Fin (m + 1)) : ‖insertCoordL i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [norm_insertCoordL_apply, one_mul]

private theorem hasFDerivAt_insertCoord (i : Fin (m + 1)) (c : ℝ) (z : E m) :
    HasFDerivAt (insertCoord i c) (insertCoordL i) z := by
  rw [insertCoord_eq_add]
  exact (insertCoordL i).hasFDerivAt.const_add _

private theorem contDiff_insertCoord (i : Fin (m + 1)) (c : ℝ) :
    ContDiff ℝ ∞ (insertCoord i c) := by
  rw [insertCoord_eq_add]
  exact contDiff_const.add (insertCoordL i).contDiff

private theorem hyperplaneSlice_indicator_apply (i : Fin (m + 1)) (c : ℝ) (S : Set (E (m + 1)))
    (z : E m) :
    (hyperplaneSlice i c S).indicator (1 : E m → ℝ) z = S.indicator 1 (insertCoord i c z) := by
  by_cases h : insertCoord i c z ∈ S <;> simp [hyperplaneSlice, h]

/-- The derivative of a slice of a `C¹` function is bounded by the full derivative. -/
private theorem norm_fderiv_comp_insertCoord_le (i : Fin (m + 1)) (c : ℝ) {u : E (m + 1) → ℝ}
    (hu : Differentiable ℝ u) (z : E m) :
    ‖fderiv ℝ (fun z => u (insertCoord i c z)) z‖ ≤ ‖fderiv ℝ u (insertCoord i c z)‖ := by
  change ‖fderiv ℝ (u ∘ insertCoord i c) z‖ ≤ _
  rw [((hu _).hasFDerivAt.comp z (hasFDerivAt_insertCoord i c z)).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (norm_insertCoordL_le i))

/-! ### Mollified indicators -/

private theorem mollify_indicator_mem_Icc (ρ : ContDiffBump (0 : E (m + 1)))
    (S : Set (E (m + 1))) (x : E (m + 1)) :
    mollify ρ (S.indicator 1) x ∈ Icc (0 : ℝ) 1 := by
  rw [mollify_apply]
  have hk : ∀ y, 0 ≤ ρ.normed volume (x - y) := fun y => ρ.nonneg_normed _
  have hS : ∀ y, S.indicator (1 : E (m + 1) → ℝ) y ∈ Icc (0 : ℝ) 1 := fun y => by
    by_cases h : y ∈ S <;> simp [h]
  refine ⟨integral_nonneg fun y => mul_nonneg (hS y).1 (hk y), ?_⟩
  have hint : Integrable (fun y => ρ.normed volume (x - y)) :=
    ρ.integrable_normed.comp_sub_left x
  calc ∫ y, S.indicator 1 y * ρ.normed volume (x - y)
      ≤ ∫ y, ρ.normed volume (x - y) :=
        integral_mono_of_nonneg (Eventually.of_forall fun y => mul_nonneg (hS y).1 (hk y)) hint
          (Eventually.of_forall fun y => mul_le_of_le_one_left (hk y) (hS y).2)
    _ = 1 := by rw [integral_sub_left_eq_self, ρ.integral_normed]

/-- The core estimate: an a.e. measurable majorant of the section perimeters with integral at
most `P(S; Ω)`. -/
private theorem exists_measurable_ge_totalVariationOn_hyperplaneSlice (i : Fin (m + 1))
    {S Ω Ω' : Set (E (m + 1))} (hS : MeasurableSet S) (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    {ε : ℝ} (hε : 0 < ε) (hroom : ∀ x ∈ Ω', closedBall x ε ⊆ Ω) :
    ∃ F : ℝ → ℝ≥0∞, Measurable F ∧ ∫⁻ c, F c ≤ totalVariationOn Ω (S.indicator 1) ∧
      ∀ᵐ c, totalVariationOn (hyperplaneSlice i c Ω') ((hyperplaneSlice i c S).indicator 1) ≤
        F c := by
  set ρ : ℕ → ContDiffBump (0 : E (m + 1)) := fun k => mollifierBump k
  set u : ℕ → E (m + 1) → ℝ := fun k => mollify (ρ k) (S.indicator 1)
  have hloc : LocallyIntegrable (S.indicator (1 : E (m + 1) → ℝ)) :=
    (locallyIntegrable_const 1).indicator hS
  have hu (k : ℕ) : ContDiff ℝ ∞ (u k) := contDiff_mollify _ hloc
  have hud (k : ℕ) : Differentiable ℝ (u k) := (hu k).differentiable (by simp)
  set g : ℕ → E (m + 1) → ℝ≥0∞ := fun k x => ‖fderiv ℝ (u k) x‖ₑ
  have hg (k : ℕ) : Measurable (g k) :=
    ((hu k).continuous_fderiv (by simp)).eNorm.measurable
  set Φ : ℝ × E m → E (m + 1) := fun p => insertCoord i p.1 p.2
  have hΦ : MeasurePreserving Φ volume volume := measurePreserving_insertCoord i
  have hH (k : ℕ) : Measurable fun p : ℝ × E m => Ω'.indicator (g k) (Φ p) :=
    ((hg k).indicator hΩ'.measurableSet).comp (continuous_insertCoord i).measurable
  set G : ℕ → ℝ → ℝ≥0∞ := fun k c => ∫⁻ z, Ω'.indicator (g k) (insertCoord i c z)
  have hGm (k : ℕ) : Measurable (G k) := (hH k).lintegral_prod_right'
  have hGint (k : ℕ) : ∫⁻ c, G k c = ∫⁻ x in Ω', g k x := by
    calc ∫⁻ c, G k c = ∫⁻ p, Ω'.indicator (g k) (Φ p) ∂(volume.prod volume) :=
          (lintegral_prod _ (hH k).aemeasurable).symm
      _ = ∫⁻ x, Ω'.indicator (g k) x := hΦ.lintegral_comp ((hg k).indicator hΩ'.measurableSet)
      _ = ∫⁻ x in Ω', g k x := lintegral_indicator hΩ'.measurableSet _
  have hev : ∀ᶠ k in atTop, ∫⁻ c, G k c ≤ totalVariationOn Ω (S.indicator 1) := by
    filter_upwards [(tendsto_order.1 tendsto_mollifierBump_rOut).2 ε hε] with k hk
    rw [hGint]
    exact lintegral_norm_fderiv_mollify_indicator_le_totalVariationOn hΩ hS (ρ k)
      hΩ'.measurableSet fun x hx => (closedBall_subset_closedBall hk.le).trans (hroom x hx)
  refine ⟨fun c => liminf (fun k => G k c) atTop, Measurable.liminf hGm, ?_, ?_⟩
  · exact (lintegral_liminf_le' fun k => (hGm k).aemeasurable).trans
      (liminf_le_of_frequently_le' hev.frequently)
  -- the slice bound for the smooth functions
  have hslice (k : ℕ) (c : ℝ) :
      totalVariationOn (hyperplaneSlice i c Ω') (fun z => u k (insertCoord i c z)) ≤ G k c := by
    have hO : IsOpen (hyperplaneSlice i c Ω') :=
      hΩ'.preimage (contDiff_insertCoord i c).continuous
    calc _ ≤ ∫⁻ z in hyperplaneSlice i c Ω', ‖fderiv ℝ (fun z => u k (insertCoord i c z)) z‖ₑ :=
          totalVariationOn_le_setLIntegral_enorm_fderiv hO
            ((((hu k).comp (contDiff_insertCoord i c)).of_le (by simp)).locallyLipschitz
              |>.locallyLipschitzOn)
      _ ≤ ∫⁻ z in hyperplaneSlice i c Ω', g k (insertCoord i c z) := lintegral_mono fun z => by
          simp only [g, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (norm_fderiv_comp_insertCoord_le i c (hud k) z)
      _ = G k c := by
          rw [← lintegral_indicator (hO.measurableSet)]
          refine lintegral_congr fun z => ?_
          by_cases h : insertCoord i c z ∈ Ω' <;> simp [hyperplaneSlice, h]
  -- a.e. convergence on a.e. slice
  have hae : ∀ᵐ x, Tendsto (fun k => u k x) atTop (𝓝 (S.indicator 1 x)) :=
    ae_tendsto_mollify (K := 2) tendsto_mollifierBump_rOut
      (Eventually.of_forall mollifierBump_rOut_le) hloc
  have hae2 : ∀ᵐ c, ∀ᵐ z, Tendsto (fun k => u k (insertCoord i c z)) atTop
      (𝓝 (S.indicator 1 (insertCoord i c z))) :=
    Measure.ae_ae_of_ae_prod (hΦ.quasiMeasurePreserving.ae hae)
  filter_upwards [hae2] with c hc
  have hmeasS : MeasurableSet (hyperplaneSlice i c S) :=
    hS.preimage (contDiff_insertCoord i c).continuous.measurable
  have hcont (k : ℕ) : Continuous fun z => u k (insertCoord i c z) :=
    (hu k).continuous.comp (contDiff_insertCoord i c).continuous
  have hconv : TendstoLpLoc 1 volume (hyperplaneSlice i c Ω')
      (fun k z => u k (insertCoord i c z)) ((hyperplaneSlice i c S).indicator 1) atTop := by
    unfold TendstoLpLoc
    intro K _ hK
    have hlim := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict K)
      (F := fun k z => ‖(fun z => u k (insertCoord i c z)) z -
        (hyperplaneSlice i c S).indicator 1 z‖ₑ) (f := fun _ => 0) (fun _ => 2)
      (fun k => ((hcont k).measurable.sub
        (measurable_one.indicator hmeasS)).eNorm)
      (fun k => Eventually.of_forall fun z => by
        have h1 := mollify_indicator_mem_Icc (ρ k) S (insertCoord i c z)
        have h2 : (hyperplaneSlice i c S).indicator (1 : E m → ℝ) z ∈ Icc (0 : ℝ) 1 := by
          by_cases h : z ∈ hyperplaneSlice i c S <;> simp [h]
        dsimp only
        rw [← ofReal_norm, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
      (by simpa using ENNReal.mul_ne_top (by norm_num) hK.measure_lt_top.ne)
      (ae_restrict_of_ae (hc.mono fun z hz => by
        rw [hyperplaneSlice_indicator_apply]
        simpa using (tendsto_sub_nhds_zero_iff.2 hz).eNorm))
    rw [lintegral_zero] at hlim
    refine hlim.congr fun k => ?_
    rw [eLpNorm_one_eq_lintegral_eNorm (((hcont k).measurable.sub
      (measurable_one.indicator hmeasS)).aestronglyMeasurable)]
    rfl
  calc totalVariationOn (hyperplaneSlice i c Ω') ((hyperplaneSlice i c S).indicator 1)
      ≤ liminf (fun k => totalVariationOn (hyperplaneSlice i c Ω')
          (fun z => u k (insertCoord i c z))) atTop :=
        weightedTV_le_liminf 1 _ _ (fun k => (hcont k).locallyIntegrable.locallyIntegrableOn _)
          (((locallyIntegrable_const 1).indicator hmeasS).locallyIntegrableOn _) hconv
    _ ≤ liminf (fun k => G k c) atTop := liminf_le_liminf (Eventually.of_forall (hslice · c))

public section

/-- **Slicing inequality by parallel hyperplanes** (with room): for measurable `S` and open `Ω`,
if `Ω'` is open and
`B̄_ε(x) ⊆ Ω` for `x ∈ Ω'`, then `∫ P(S_c; Ω'_c) dc ≤ P(S; Ω)`. -/
theorem lintegral_totalVariationOn_hyperplaneSlice_le (i : Fin (m + 1))
    {S Ω Ω' : Set (E (m + 1))} (hS : MeasurableSet S) (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    {ε : ℝ} (hε : 0 < ε) (hroom : ∀ x ∈ Ω', Metric.closedBall x ε ⊆ Ω) :
    ∫⁻ c, totalVariationOn (hyperplaneSlice i c Ω') ((hyperplaneSlice i c S).indicator 1) ≤
      totalVariationOn Ω (S.indicator 1) := by
  obtain ⟨F, -, hF, hle⟩ :=
    exists_measurable_ge_totalVariationOn_hyperplaneSlice i hS hΩ hΩ' hε hroom
  exact (lintegral_mono_ae hle).trans hF

/-- Almost every hyperplane section of a set of finite perimeter has finite perimeter: if `S` is
measurable with `P(S; Ω) < ∞`, `Ω` and `Ω'` are open and `B̄_ε(x) ⊆ Ω` for `x ∈ Ω'`, then for
a.e. `c` the section `S_c` has finite perimeter in `Ω'_c`. -/
theorem ae_totalVariationOn_hyperplaneSlice_lt_top (i : Fin (m + 1))
    {S Ω Ω' : Set (E (m + 1))} (hS : MeasurableSet S) (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    {ε : ℝ} (hε : 0 < ε) (hroom : ∀ x ∈ Ω', Metric.closedBall x ε ⊆ Ω)
    (hfin : totalVariationOn Ω (S.indicator 1) ≠ ⊤) :
    ∀ᵐ c, totalVariationOn (hyperplaneSlice i c Ω') ((hyperplaneSlice i c S).indicator 1) < ⊤ := by
  obtain ⟨F, hFm, hF, hle⟩ :=
    exists_measurable_ge_totalVariationOn_hyperplaneSlice i hS hΩ hΩ' hε hroom
  filter_upwards [hle, ae_lt_top hFm (ne_top_of_le_ne_top hfin hF)] with c h1 h2
  exact h1.trans_lt h2

/-- The section perimeters in a fixed bounded set `U` are a.e. measurable in the level `c`. -/
theorem aemeasurable_totalVariationOn_hyperplaneSlice (i : Fin (m + 1)) {S : Set (E (m + 1))}
    (hS : MeasurableSet S) {U : Set (E m)} (hU : Bornology.IsBounded U) :
    AEMeasurable (fun c => totalVariationOn U ((hyperplaneSlice i c S).indicator 1)) := by
  obtain ⟨R, hR⟩ := hU.subset_closedBall 0
  set B : Set (E m) := closedBall 0 R
  have hB : MeasurableSet B := measurableSet_closedBall
  set f : ℝ × E m → ℝ := fun p => B.indicator ((hyperplaneSlice i p.1 S).indicator 1) p.2
  have hf : Measurable f := by
    have h1 : Measurable fun p : ℝ × E m =>
        S.indicator (1 : E (m + 1) → ℝ) (insertCoord i p.1 p.2) :=
      (measurable_one.indicator hS).comp (continuous_insertCoord i).measurable
    have h2 : Measurable fun p : ℝ × E m => B.indicator (1 : E m → ℝ) p.2 :=
      (measurable_one.indicator hB).comp measurable_snd
    have hfeq : f = fun p => S.indicator (1 : E (m + 1) → ℝ) (insertCoord i p.1 p.2) *
        B.indicator (1 : E m → ℝ) p.2 := by
      funext p
      by_cases hp : p.2 ∈ B <;> simp [f, hp, hyperplaneSlice_indicator_apply]
    rw [hfeq]
    exact h1.mul h2
  have hint : ∀ c, Integrable fun z => f (c, z) := fun c => by
    refine (integrable_indicator_iff hB).2 ?_
    refine Measure.integrableOn_of_bounded (M := 1) measure_closedBall_lt_top.ne
      ((measurable_one.indicator
        (hS.preimage (contDiff_insertCoord i c).continuous.measurable)).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    by_cases h : z ∈ hyperplaneSlice i c S <;> simp [h]
  have hcongr : ∀ c, totalVariationOn U ((hyperplaneSlice i c S).indicator 1) =
      totalVariationOn U fun z => f (c, z) := fun c => by
    unfold totalVariationOn weightedTV
    refine iSup_congr fun ψ => iSup_congr fun _ => congrArg ENNReal.ofReal (integral_congr_ae ?_)
    refine ae_restrict_of_ae_restrict_of_subset hR ((ae_restrict_iff' hB).2
      (Eventually.of_forall fun z hz => ?_))
    simp [f, indicator_of_mem hz]
  simp_rw [hcongr]
  exact aemeasurable_totalVariationOn_section U hf.aestronglyMeasurable
    (Eventually.of_forall hint)

end

end GMTFoundations
