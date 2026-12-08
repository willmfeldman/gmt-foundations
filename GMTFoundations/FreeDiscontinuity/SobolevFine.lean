/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.FreeDiscontinuity.SBVCalculus
public import GMTFoundations.BV.LebesgueDecomposition
import GMTFoundations.BV.ApproxDiff
import GMTFoundations.BV.MeasureCompare
import GMTFoundations.BV.PairVariation
import GMTFoundations.FreeDiscontinuity.ApproxGrad
import GMTFoundations.FreeDiscontinuity.ApproxLimit
import GMTFoundations.FreeDiscontinuity.DensityCalculus
import GMTFoundations.FreeDiscontinuity.GSBV
import GMTFoundations.FreeDiscontinuity.Closure.Prelim

/-!
# Fine properties of Sobolev functions, and approximate gradients of `GSBV` functions

Preliminaries for `FreeDiscontinuity/SobolevShift.lean`. Throughout, `U ⊆ ℝⁿ`
is open and `G` is a weak gradient of `h` on `U` (`HasWeakGradient U h G`, in particular
`h ∈ W^{1,p}(U)` with `MemW1p U p h G`).

## Main results

* `HasWeakGradient.hasLocallyFiniteVariation`, `HasWeakGradient.bvMeasure_absolutelyContinuous`:
  `h ∈ BV_loc(U)` with `|Dh| = |G| ℒⁿ⌊U ≪ ℒⁿ`
  (`bvMeasure_eq_withDensity_of_hasWeakGradient`);
  `HasWeakGradient.bvMeasure_comp_absolutelyContinuous`: the same for `φ ∘ h`, `φ` Lipschitz
  (`|D(φ ∘ h)| ≤ L |Dh|`), in particular for the truncations `T_m h`.
* `HasWeakGradient.ae_hasApproxGrad`, `HasWeakGradient.apGrad_ae_eq`: `h` is approximately
  differentiable a.e. on `U` with approximate gradient `G` (from the Calderón–Zygmund theorem for
  BV, `BV/ApproxDiff.lean`; this replaces the Sobolev case of Evans–Gariepy §6.1).
* `HasWeakGradient.hausdorffN_jumpSet_comp_inter_eq_zero`,
  `HasWeakGradient.hausdorffN_jumpSet_inter_eq_zero`: `ℋ^{n-1}(S_{φ∘h} ∩ U) = 0`, in particular
  `ℋ^{n-1}(S_h ∩ U) = 0` (from the jump formula).
* `IsSBVLoc.add_comp_of_hasWeakGradient`: `a ∈ SBV_loc(U)` gives `a + φ ∘ h ∈ SBV_loc(U)`
  (`IsSBV.add_of_bvMeasure_ac`).
* `HasApproxGrad.add`, `HasApproxGrad.neg`, `HasApproxGrad.sub`: linearity of approximate
  gradients.
* `IsGSBV.ae_hasApproxGrad`: a `GSBV(U)` function is approximately differentiable a.e. on `U`
  (on density points of `{|u| < k}` it agrees with `T_k u ∈ SBV_loc(U)`, which is approximately
  differentiable a.e. by `BV/ApproxDiff.lean`).

## Implementation notes

`S_h = jumpSet h` is Federer's approximate discontinuity set; it does not contain the
points where `h` tends to `±∞` in density. That `ℋ^{n-1}`-a.e. point has a *finite* approximate
limit (Federer–Ziemer; AFP Ch. 3 with AFP's `S_u`) is not proved here; the proof of
`gsbvSobolevShift` avoids it (`FreeDiscontinuity/SobolevShift.lean`).

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  CRC Press, 2015, §6.1.
* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Thm 3.83, Def 4.26.
-/

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

@[expose] public noncomputable section

namespace GMTFoundations

variable {n : ℕ} {U : Set (Rn n)} {u v h a : Rn n → ℝ} {G : Rn n → Rn n} {x g g' : Rn n}
  {φ : ℝ → ℝ} {L : ℝ≥0}

/-! ### Linearity of approximate gradients -/

section Linear

/-- **Sum of approximate gradients**: if `g`, `g'` are approximate gradients of `u`, `v` at `x`,
then `g + g'` is one of `u + v`. -/
theorem HasApproxGrad.add (hu : HasApproxGrad u x g) (hv : HasApproxGrad v x g') :
    HasApproxGrad (fun y => u y + v y) x (g + g') := by
  obtain ⟨c, hc⟩ := hu
  obtain ⟨c', hc'⟩ := hv
  refine ⟨c + c', fun ε hε => ?_⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  refine ((hc _ hε2).zero_union (hc' _ hε2)).zero_of_subset fun y hy => ?_
  by_contra hyE
  have h1 : |u y - c - ⟪g, y - x⟫| ≤ ε / 2 * ‖y - x‖ := not_lt.1 fun h => hyE (Or.inl h)
  have h2 : |v y - c' - ⟪g', y - x⟫| ≤ ε / 2 * ‖y - x‖ := not_lt.1 fun h => hyE (Or.inr h)
  have hy' : ε * ‖y - x‖ < |u y + v y - (c + c') - ⟪g + g', y - x⟫| := hy
  rw [show u y + v y - (c + c') - ⟪g + g', y - x⟫ =
    (u y - c - ⟪g, y - x⟫) + (v y - c' - ⟪g', y - x⟫) by rw [inner_add_left]; ring] at hy'
  linarith [abs_add_le (u y - c - ⟪g, y - x⟫) (v y - c' - ⟪g', y - x⟫)]

/-- `-g` is an approximate gradient of `-u` where `g` is one of `u`. -/
theorem HasApproxGrad.neg (hu : HasApproxGrad u x g) : HasApproxGrad (fun y => -u y) x (-g) := by
  have := hu.const_mul_add (-1) 0
  simp only [neg_one_mul, add_zero, neg_one_smul] at this
  exact this

/-- **Difference of approximate gradients.** -/
theorem HasApproxGrad.sub (hu : HasApproxGrad u x g) (hv : HasApproxGrad v x g') :
    HasApproxGrad (fun y => u y - v y) x (g - g') := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

end Linear

/-! ### Sobolev functions are `BV_loc` with absolutely continuous derivative -/

section Sobolev

/-- A function with a weak gradient on the open set `U` has locally finite variation there. -/
theorem HasWeakGradient.hasLocallyFiniteVariation (hU : IsOpen U) (hh : HasWeakGradient U h G) :
    HasLocallyFiniteVariation U h :=
  (exists_isBVPair_of_weakGradient hU hh.2.1 fun _ hφ ↦
    hh.integral_mul_divergence hφ).choose_spec.1.hasLocallyFiniteVariation hU hh.1

/-- **`|Dh| ≪ ℒⁿ`** for a function with a weak gradient: `|Dh| = |G| ℒⁿ⌊U`. -/
theorem HasWeakGradient.bvMeasure_absolutelyContinuous (hU : IsOpen U)
    (hh : HasWeakGradient U h G) : bvMeasure U h ≪ volume := by
  rw [bvMeasure_eq_withDensity_of_hasWeakGradient hU hh]
  exact (withDensity_absolutelyContinuous _ _).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

/-- **`|D(φ ∘ h)| ≪ ℒⁿ`** for `φ` Lipschitz: `|D(φ ∘ h)| ≤ L |Dh|`. -/
theorem HasWeakGradient.bvMeasure_comp_absolutelyContinuous (hU : IsOpen U)
    (hh : HasWeakGradient U h G) (hφ : LipschitzWith L φ) : bvMeasure U (φ ∘ h) ≪ volume :=
  (Measure.absolutelyContinuous_of_le_smul (c := (L : ℝ≥0∞)) (by
    have := bvMeasure_comp_le hU hh.1 (hh.hasLocallyFiniteVariation hU) hφ
    rwa [ENNReal.smul_def] at this)).trans (hh.bvMeasure_absolutelyContinuous hU)

/-- **Sobolev functions are approximately differentiable a.e.** with approximate gradient the weak
gradient (Evans–Gariepy §6.1; here from `ae_hasApproxGrad_bvGrad` and
`bvGrad_ae_eq_of_weakGradient`). -/
theorem HasWeakGradient.ae_hasApproxGrad (hU : IsOpen U) (hh : HasWeakGradient U h G) :
    ∀ᵐ x, x ∈ U → HasApproxGrad h x (G x) := by
  have h1 := ae_hasApproxGrad_bvGrad hU hh.1 (hh.hasLocallyFiniteVariation hU)
  have h2 := (ae_restrict_iff' hU.measurableSet).1
    (bvGrad_ae_eq_of_weakGradient hU hh.2.1 fun _ hφ ↦ hh.integral_mul_divergence hφ)
  filter_upwards [h1, h2] with x hx1 hx2 hxU
  rw [← hx2 hxU]
  exact hx1 hxU

/-- **`∇h = G` a.e. on `U`** for a weak gradient `G` of `h`. -/
theorem HasWeakGradient.apGrad_ae_eq (hU : IsOpen U) (hh : HasWeakGradient U h G) :
    apGrad h =ᵐ[volume.restrict U] G :=
  (ae_restrict_iff' hU.measurableSet).2
    ((hh.ae_hasApproxGrad hU).mono fun _ hx hxU ↦ (hx hxU).apGrad_eq)

/-- **`ℋ^{n-1}(S_{φ∘h} ∩ U) = 0`** for `φ` Lipschitz and `h` with a weak gradient (from
`|D(φ ∘ h)| ≪ ℒⁿ` and the jump formula). -/
theorem HasWeakGradient.hausdorffN_jumpSet_comp_inter_eq_zero (hn : 2 ≤ n) (hU : IsOpen U)
    (hh : HasWeakGradient U h G) (hφ : LipschitzWith L φ) :
    hausdorffN n (n - 1) (jumpSet (φ ∘ h) ∩ U) = 0 :=
  hausdorffN_jumpSet_inter_eq_zero_of_bvMeasure_ac hn hU
    (LocallyIntegrableOn.comp_lipschitz' hh.1 hφ)
    ((hh.hasLocallyFiniteVariation hU).comp_lipschitz hh.1 hφ)
    (hh.bvMeasure_comp_absolutelyContinuous hU hφ)

/-- **`ℋ^{n-1}(S_h ∩ U) = 0`** for a function with a weak gradient on `U`. -/
theorem HasWeakGradient.hausdorffN_jumpSet_inter_eq_zero (hn : 2 ≤ n) (hU : IsOpen U)
    (hh : HasWeakGradient U h G) : hausdorffN n (n - 1) (jumpSet h ∩ U) = 0 := by
  simpa only [Function.id_comp] using
    hh.hausdorffN_jumpSet_comp_inter_eq_zero hn hU LipschitzWith.id

/-- **`SBV_loc` plus a Lipschitz image of a Sobolev function** (`IsSBV.add_of_bvMeasure_ac`): if
`a ∈ SBV_loc(U)`, `h` has a weak gradient on `U` and `φ` is Lipschitz, then
`a + φ ∘ h ∈ SBV_loc(U)`. -/
theorem IsSBVLoc.add_comp_of_hasWeakGradient (hn : 2 ≤ n) (hU : IsOpen U) (ha : IsSBVLoc U a)
    (hh : HasWeakGradient U h G) (hφ : LipschitzWith L φ) : IsSBVLoc U (a + φ ∘ h) := by
  intro W hW hWU
  have hWU' : W ⊆ U := subset_closure.trans hWU.2
  have hb := LocallyIntegrableOn.comp_lipschitz' hh.1 hφ
  have hbv := (hh.hasLocallyFiniteVariation hU).comp_lipschitz hh.1 hφ
  have hmem : MemBV W (φ ∘ h) := by
    refine ⟨(hb.integrableOn_compact_subset hWU.2 hWU.1).mono_set subset_closure, ?_⟩
    rw [← bvMeasure_apply_of_isOpen hU hb hbv hW hWU']
    exact (measure_mono subset_closure).trans_lt (bvMeasure_lt_top_of_isCompact hWU.1 hWU.2)
  refine (ha W hW hWU).add_of_bvMeasure_ac hn hW hmem ?_
  rw [bvMeasure_restrict hU hb hbv hW hWU']
  exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
    (hh.bvMeasure_comp_absolutelyContinuous hU hφ)

end Sobolev

/-! ### Approximate differentiability of `GSBV` functions -/

/-- **`GSBV` functions are approximately differentiable a.e.** On the density points of
`{|u| < k}` the function `u` agrees with `T_k u ∈ SBV_loc(U)` (locality), which is
approximately differentiable a.e. (`BV/ApproxDiff.lean`); every point lies in some `{|u| < k}`. -/
theorem IsGSBV.ae_hasApproxGrad (hU : IsOpen U) (hu : IsGSBV U u) :
    ∀ᵐ x, x ∈ U → HasApproxGrad u x (apGrad u x) := by
  obtain ⟨w, hwm, hw, hwG⟩ := hu.exists_measurable hU
  have hk : ∀ k : ℕ, ∀ᵐ x, x ∈ U → |w x| < k → ∃ g, HasApproxGrad w x g := by
    intro k
    have hA : NullMeasurableSet {y | |w y| < (k : ℝ)} volume :=
      (measurableSet_lt (continuous_abs.measurable.comp hwm) measurable_const).nullMeasurableSet
    have hs := hwG.2 k
    filter_upwards [ae_hasApproxGrad_bvGrad hU (hs.locallyIntegrableOn hU)
      (hs.hasLocallyFiniteVariation hU), ae_hasDensity_one hA] with x hx hd hxU hxk
    exact ⟨_, (hasApproxGrad_congr_of_hasDensity_one hA (hd hxk)
      (Eventually.of_forall fun y hy => truncate_of_abs_le (le_of_lt hy))).1 (hx hxU)⟩
  filter_upwards [ae_all_iff.2 hk] with x hx hxU
  obtain ⟨k, hk⟩ := exists_nat_gt |w x|
  obtain ⟨g, hg⟩ := hx k hxU hk
  have hd := hasDensity_setOf_ne_of_ae_eq_on (hasDensity_compl_zero_of_isOpen hU hxU) hw
  exact hasApproxGrad_apGrad ⟨g, (hasApproxGrad_congr_of_hasDensity_ne hd).2 hg⟩

end GMTFoundations
