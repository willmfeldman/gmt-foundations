/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.BV.LebesgueDecomposition
public import GMTFoundations.FreeDiscontinuity.JumpPart
public import GMTFoundations.Statements.FreeDiscontinuity
import GMTFoundations.BV.ApproxDiff
import GMTFoundations.FreeDiscontinuity.ApproxGrad
import GMTFoundations.FreeDiscontinuity.ApproxLimit
import GMTFoundations.FreeDiscontinuity.DensityCalculus
import GMTFoundations.FreeDiscontinuity.GSBV
import GMTFoundations.Perimeter.SetOps

/-!
# The Cantor part of `Du`, SBV functions, and the diffuse coarea formula

Let `U ⊆ ℝⁿ` be open and `u` locally integrable with locally finite variation on `U`; write
`μ = bvMeasure U u = |Du|⌊U`, `μˢ = bvSingular U u` and `S_u = jumpSet u`. Following
AFP Ch. 3, `|Du|` splits into three mutually singular parts

  `|Du| = |∇u| ℒⁿ⌊U + |Du|⌊S_u + |D^c u|`,  `|D^c u| = μˢ⌊(ℝⁿ \ S_u)` (`cantorMeasure U u`),

(`bvMeasure_eq_add_restrict_jumpSet_add_cantorMeasure`): `S_u ∩ U` is Lebesgue-null, so `μ` and
`μˢ` agree on it. With the jump formula (`FreeDiscontinuity/JumpPart.lean`) the middle term is
`(u^∨ - u^∧) ℋ^{n-1}⌊(S_u ∩ U)` (`bvMeasure_eq_add_withDensity_jumpSize_add_cantorMeasure`).

## Main results

* `isSBV_iff_cantorMeasure_eq_zero`: `v ∈ SBV(U)` iff `v ∈ BV(U)` and `D^c v = 0`
  (AFP Ch. 4).
* `IsSBV.bvSingular_eq`: for SBV, `|Dˢv| = |Dv|⌊S_v`.
* `IsSBV.bvMeasure_eq`, `IsSBV.bvMeasure_apply`: for SBV (`n ≥ 2`),
  `|Dv|(B) = ∫_{B ∩ U} |∇v| + ∫_{B ∩ S_v ∩ U} (v^∨ - v^∧) dℋ^{n-1}`, `∇v = apGrad v`.
* `IsSBV.integral_mul_divergence_eq`: for SBV and `φ ∈ C¹_c(U; ℝⁿ)`,
  `∫_U v div φ = -∫_U ⟪φ, ∇v⟫ + ∫ ⟪φ, ν⟫ d(|Dv|⌊S_v)`.
* `IsSBV.lintegral_hausdorffN_essentialBoundary_diff_jumpSet`,
  `IsSBVLoc.lintegral_hausdorffN_essentialBoundary_diff_jumpSet`: the **diffuse coarea formula**
  `∫ ℋ^{n-1}((U ∩ ∂ᵉ{v > t}) \ S_v) dt = ∫_U |∇v|` for `v ∈ SBV_loc(U)`.
* `sbvDiffuseCoarea : SBVDiffuseCoareaStatement n`, proved as stated.

## Proof of the diffuse coarea formula (AFP Ch. 3)

On an open `V ⋐ U`, with `v` replaced by a measurable representative: the coarea formula on the
Borel set `V \ S_v` (`BV/CoareaMeasure.lean`) gives
`∫ ℋ^{n-1}((V \ S_v) ∩ ∂ᵉ{v > t}) dt = |Dv|(V \ S_v)`; by the three-part splitting and `D^c v = 0`
this is `∫_{V \ S_v} |∇v| = ∫_V |∇v|` (`S_v` is null); and `∇v = apGrad v` a.e. (Calderón–Zygmund,
`BV/ApproxDiff.lean`). Monotone convergence along an exhaustion `V_k ↑ U` gives the statement on
`U`, with equality.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Thm 3.40, Thm 3.78, Thm 3.83, Def 3.91, Def 4.1.
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition,
  CRC Press, 2015, §5.9.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace

@[expose] public noncomputable section

namespace GMTFoundations

variable {n : ℕ} {U V : Set (Rn n)} {u v : Rn n → ℝ}

/-! ### The Cantor part and the three-part splitting -/

/-- The **Cantor part** `|D^c u| = |Dˢu|⌊(ℝⁿ \ S_u)` of the derivative measure (AFP Ch. 3,
with Federer's `S_u` in place of `J_u`). -/
def cantorMeasure (U : Set (Rn n)) (u : Rn n → ℝ) : Measure (Rn n) :=
  (bvSingular U u).restrict (jumpSet u)ᶜ

/-- On the jump set the derivative measure is singular: `|Du|⌊S_u = |Dˢu|⌊S_u`, since `S_u ∩ U`
is Lebesgue-null. -/
theorem bvMeasure_restrict_jumpSet_eq_bvSingular (hU : IsOpen U)
    (hu : AEMeasurable u (volume.restrict U)) :
    (bvMeasure U u).restrict (jumpSet u) = (bvSingular U u).restrict (jumpSet u) := by
  conv_lhs => rw [bvMeasure_eq_withDensity_add_singularPart hU]
  rw [Measure.restrict_add, Measure.restrict_eq_zero.2 ?_, zero_add]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply (measurableSet_jumpSet u)]
  exact volume_jumpSet_inter_eq_zero hU.measurableSet hu

/-- **The three-part splitting** (AFP Ch. 3): on an open `U`,
`|Du| = |∇u| ℒⁿ⌊U + |Du|⌊S_u + |D^c u|`, `∇u = bvGrad U u`. -/
theorem bvMeasure_eq_add_restrict_jumpSet_add_cantorMeasure (hU : IsOpen U)
    (hu : AEMeasurable u (volume.restrict U)) :
    bvMeasure U u = (volume.restrict U).withDensity (fun x ↦ ‖bvGrad U u x‖ₑ) +
      (bvMeasure U u).restrict (jumpSet u) + cantorMeasure U u := by
  rw [bvMeasure_restrict_jumpSet_eq_bvSingular hU hu, cantorMeasure, add_assoc,
    Measure.restrict_add_restrict_compl (measurableSet_jumpSet u)]
  exact bvMeasure_eq_withDensity_add_singularPart hU

/-- **The three-part splitting with the jump formula** (AFP Ch. 3): for `u` locally
integrable with locally finite variation on the open `U` (`n ≥ 2`),
`|Du| = |∇u| ℒⁿ⌊U + (u^∨ - u^∧) ℋ^{n-1}⌊(S_u ∩ U) + |D^c u|`. -/
theorem bvMeasure_eq_add_withDensity_jumpSize_add_cantorMeasure (hn : 2 ≤ n) (hU : IsOpen U)
    (hu : LocallyIntegrableOn u U) (hv : HasLocallyFiniteVariation U u) :
    bvMeasure U u = (volume.restrict U).withDensity (fun x ↦ ‖bvGrad U u x‖ₑ) +
      ((hausdorffN n (n - 1)).restrict (jumpSet u ∩ U)).withDensity (jumpSize u) +
        cantorMeasure U u := by
  rw [← bvMeasure_restrict_jumpSet_eq hn hU hu hv]
  exact bvMeasure_eq_add_restrict_jumpSet_add_cantorMeasure hU hu.aestronglyMeasurable.aemeasurable

/-! ### SBV functions -/

/-- **SBV is "no Cantor part"** (AFP Ch. 4): on an open `U`,
`v ∈ SBV(U) ↔ v ∈ BV(U) ∧ |D^c v| = 0`. -/
theorem isSBV_iff_cantorMeasure_eq_zero (hU : IsOpen U) :
    IsSBV U v ↔ MemBV U v ∧ cantorMeasure U v = 0 := by
  rw [isSBV_iff_bvMeasure_null hU, cantorMeasure, Measure.restrict_eq_zero]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h Z hZ hZ0 ↦ ?_⟩
  · obtain ⟨Z, -, hZU, hZ0, hZc⟩ := exists_bvSingular_carrier (u := v) hU
    refine le_antisymm ((measure_le_inter_add_sdiff _ _ Z).trans ?_) bot_le
    rw [measure_mono_null (fun x (hx : x ∈ (jumpSet v)ᶜ \ Z) ↦ hx.2) hZc, add_zero]
    refine (bvSingular_le _).trans (le_of_eq (h _ (fun x hx ↦ ⟨hZU hx.2, hx.1⟩) ?_))
    exact measure_mono_null inter_subset_right hZ0
  · rw [bvMeasure_eq_bvSingular_of_volume_eq_zero hU hZ0]
    exact measure_mono_null (fun x hx ↦ (hZ hx).2) h

/-- For `v ∈ SBV(U)`, `|D^c v| = 0`. -/
theorem IsSBV.cantorMeasure_eq_zero (hU : IsOpen U) (hv : IsSBV U v) : cantorMeasure U v = 0 :=
  ((isSBV_iff_cantorMeasure_eq_zero hU).1 hv).2

/-- For `v ∈ SBV(U)` the singular part of `|Dv|` lives on the jump set: `|Dˢv| = |Dv|⌊S_v`. -/
theorem IsSBV.bvSingular_eq (hU : IsOpen U) (hv : IsSBV U v) :
    bvSingular U v = (bvMeasure U v).restrict (jumpSet v) := by
  rw [bvMeasure_restrict_jumpSet_eq_bvSingular hU hv.1.1.aestronglyMeasurable.aemeasurable]
  conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := bvSingular U v)
    (measurableSet_jumpSet v)]
  rw [show (bvSingular U v).restrict (jumpSet v)ᶜ = 0 from hv.cantorMeasure_eq_zero hU, add_zero]

/-- **The derivative measure of an SBV function** (AFP Ch. 3): for
`v ∈ SBV(U)`, `U` open, `n ≥ 2`,
`|Dv| = |∇v| ℒⁿ⌊U + (v^∨ - v^∧) ℋ^{n-1}⌊(S_v ∩ U)`, `∇v = apGrad v`. -/
theorem IsSBV.bvMeasure_eq (hn : 2 ≤ n) (hU : IsOpen U) (hv : IsSBV U v) :
    bvMeasure U v = (volume.restrict U).withDensity (fun x ↦ ‖apGrad v x‖ₑ) +
      ((hausdorffN n (n - 1)).restrict (jumpSet v ∩ U)).withDensity (jumpSize v) := by
  have hvi := hv.1.1.locallyIntegrableOn
  have hlv := hv.1.hasLocallyFiniteVariation hU
  conv_lhs => rw [bvMeasure_eq_add_withDensity_jumpSize_add_cantorMeasure hn hU hvi hlv]
  rw [hv.cantorMeasure_eq_zero hU, add_zero]
  congr 1
  exact withDensity_congr_ae ((apGrad_ae_eq_bvGrad hU hvi hlv).mono fun x hx ↦ by simp only [hx])

/-- **The SBV identity on Borel sets** (AFP Ch. 3): for `v ∈ SBV(U)`,
`U` open, `n ≥ 2` and Borel `B`,
`|Dv|(B) = ∫_{B ∩ U} |∇v| + ∫_{B ∩ S_v ∩ U} (v^∨ - v^∧) dℋ^{n-1}`. -/
theorem IsSBV.bvMeasure_apply (hn : 2 ≤ n) (hU : IsOpen U) (hv : IsSBV U v) {B : Set (Rn n)}
    (hB : MeasurableSet B) :
    bvMeasure U v B = (∫⁻ x in B ∩ U, ‖apGrad v x‖ₑ) +
      ∫⁻ x in B ∩ (jumpSet v ∩ U), jumpSize v x ∂hausdorffN n (n - 1) := by
  rw [hv.bvMeasure_eq hn hU, add_apply, withDensity_apply _ hB, withDensity_apply _ hB,
    Measure.restrict_restrict hB, Measure.restrict_restrict hB]

/-- **The distributional gradient of an SBV function** (AFP Ch. 3): for
`v ∈ SBV(U)`, `U` open and `φ ∈ C¹_c(U; ℝⁿ)`,
`∫_U v div φ = -∫_U ⟪φ, ∇v⟫ + ∫ ⟪φ, ν⟫ d(|Dv|⌊S_v)`, `∇v = apGrad v`, `ν = bvNormal U v`
(outer-normal convention `Dv = -ν |Dv|`). -/
theorem IsSBV.integral_mul_divergence_eq (hU : IsOpen U) (hv : IsSBV U v) {φ : Rn n → Rn n}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ U) :
    ∫ x in U, v x * divergence φ x =
      -(∫ x in U, ⟪φ x, apGrad v x⟫) +
        ∫ x, ⟪φ x, bvNormal U v x⟫ ∂(bvMeasure U v).restrict (jumpSet v) := by
  have hvi := hv.1.1.locallyIntegrableOn
  have hlv := hv.1.hasLocallyFiniteVariation hU
  rw [integral_mul_divergence_eq_bvGrad_add_singular hU hvi hlv hφ hφc hφU,
    hv.bvSingular_eq hU]
  congr 2
  exact integral_congr_ae ((apGrad_ae_eq_bvGrad hU hvi hlv).mono fun x hx ↦ by simp only [hx])

/-! ### The diffuse coarea formula -/

/-- **Locality of the essential boundary**: sets that agree a.e. on an open `V` have the same
essential boundary in `V`. -/
theorem essentialBoundary_inter_eq_of_ae_eq_on {E F : Set (Rn n)} (hV : IsOpen V)
    (h : ∀ᵐ y ∂volume, y ∈ V → (y ∈ E ↔ y ∈ F)) :
    essentialBoundary E ∩ V = essentialBoundary F ∩ V := by
  ext x
  refine and_congr_left fun hx ↦ ?_
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV x hx
  have hEF : E ∩ ball x r =ᵐ[volume] F ∩ ball x r := by
    refine Filter.eventuallyEqSet_iff.2 (h.mono fun y hy ↦ ?_)
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(hy (hrV h2)).1 h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(hy (hrV h2)).2 h1, h2⟩
  have key : ∀ d, HasDensity E x d ↔ HasDensity F x d := fun d ↦ by
    rw [← hasDensity_inter_ball_iff hr, ← hasDensity_inter_ball_iff (E := F) hr,
      hasDensity_congr_ae hEF]
  change (¬ HasDensity E x 0 ∧ ¬ HasDensity E x 1) ↔ (¬ HasDensity F x 0 ∧ ¬ HasDensity F x 1)
  rw [key, key]

/-- The diffuse coarea formula on an open `V` with its measurability statement. -/
private theorem IsSBV.coarea_diff_jumpSet (hn : 2 ≤ n) (hV : IsOpen V) (hv : IsSBV V v) :
    AEMeasurable (fun t : ℝ ↦
        hausdorffN n (n - 1) ((V ∩ essentialBoundary {y | t < v y}) \ jumpSet v)) ∧
      ∫⁻ t, hausdorffN n (n - 1) ((V ∩ essentialBoundary {y | t < v y}) \ jumpSet v) =
        ∫⁻ x in V, ‖apGrad v x‖ₑ := by
  obtain ⟨w, hwm, hw, hwi, hwv, -, hJ⟩ := exists_measurable_ae_eq_on_of_locallyIntegrableOn hV
    hv.1.1.locallyIntegrableOn (hv.1.hasLocallyFiniteVariation hV)
  have hw' : IsSBV V w := hv.congr_ae hV hw
  -- Pass to the measurable representative `w`.
  have hset : (fun t : ℝ ↦
      hausdorffN n (n - 1) ((V ∩ essentialBoundary {y | t < v y}) \ jumpSet v)) =
      fun t ↦ hausdorffN n (n - 1) ((V \ jumpSet w) ∩ essentialBoundary {y | t < w y}) := by
    funext t
    have hE := essentialBoundary_inter_eq_of_ae_eq_on (E := {y | t < v y})
      (F := {y | t < w y}) hV (hw.mono fun y hy hyV ↦ by
        change t < v y ↔ t < w y
        rw [hy hyV])
    congr 1
    ext x
    constructor
    · rintro ⟨⟨hxV, hxE⟩, hxS⟩
      have h1 : x ∈ essentialBoundary {y | t < w y} ∩ V := hE ▸ ⟨hxE, hxV⟩
      refine ⟨⟨hxV, fun h ↦ hxS ?_⟩, h1.1⟩
      have : x ∈ jumpSet v ∩ V := by rw [← hJ]; exact ⟨h, hxV⟩
      exact this.1
    · rintro ⟨⟨hxV, hxS⟩, hxE⟩
      have h1 : x ∈ essentialBoundary {y | t < v y} ∩ V := hE.symm ▸ ⟨hxE, hxV⟩
      refine ⟨⟨hxV, h1.1⟩, fun h ↦ hxS ?_⟩
      have : x ∈ jumpSet w ∩ V := by rw [hJ]; exact ⟨h, hxV⟩
      exact this.1
  have hB : MeasurableSet (V \ jumpSet w) := hV.measurableSet.diff (measurableSet_jumpSet w)
  rw [hset]
  refine ⟨aemeasurable_hausdorffN_essentialBoundary hn hV hwm hwi hwv hB sdiff_subset, ?_⟩
  -- Coarea on the Borel set `V \ S_w`, then the three-part splitting with no Cantor part.
  rw [← bvMeasure_eq_lintegral_hausdorffN_essentialBoundary hn hV hwm hwi hwv hB sdiff_subset,
    bvMeasure_eq_add_restrict_jumpSet_add_cantorMeasure hV hwm.aemeasurable,
    hw'.cantorMeasure_eq_zero hV, add_zero, add_apply,
    Measure.restrict_apply hB, sdiff_inter_self, measure_empty, add_zero,
    withDensity_apply _ hB, Measure.restrict_restrict hB, inter_eq_left.2 sdiff_subset,
    Measure.restrict_congr_set (sdiff_ae_eq_self.2 (by
      rw [inter_comm]; exact volume_jumpSet_inter_eq_zero hV.measurableSet hwm.aemeasurable))]
  calc ∫⁻ x in V, ‖bvGrad V w x‖ₑ = ∫⁻ x in V, ‖apGrad w x‖ₑ :=
        lintegral_congr_ae ((apGrad_ae_eq_bvGrad hV hwi hwv).mono fun x hx ↦ by simp only [hx])
    _ = ∫⁻ x in V, ‖apGrad v x‖ₑ :=
        setLIntegral_congr_fun hV.measurableSet fun x hx ↦ by rw [apGrad_eq_of_ae_eq_on hV hw hx]

/-- **The diffuse coarea formula for SBV** (AFP Ch. 3): for `v ∈ SBV(V)`,
`V` open, `n ≥ 2`: `∫ ℋ^{n-1}((V ∩ ∂ᵉ{v > t}) \ S_v) dt = ∫_V |∇v|`. -/
theorem IsSBV.lintegral_hausdorffN_essentialBoundary_diff_jumpSet (hn : 2 ≤ n) (hV : IsOpen V)
    (hv : IsSBV V v) :
    ∫⁻ t, hausdorffN n (n - 1) ((V ∩ essentialBoundary {y | t < v y}) \ jumpSet v) =
      ∫⁻ x in V, ‖apGrad v x‖ₑ :=
  (hv.coarea_diff_jumpSet hn hV).2

/-- **The diffuse coarea formula for `SBV_loc`** (AFP Ch. 3): for
`v ∈ SBV_loc(U)`, `U` open, `n ≥ 2`: `∫ ℋ^{n-1}((U ∩ ∂ᵉ{v > t}) \ S_v) dt = ∫_U |∇v|`
(monotone convergence along an exhaustion of `U` by open sets `W_k ⋐ U`). -/
theorem IsSBVLoc.lintegral_hausdorffN_essentialBoundary_diff_jumpSet (hn : 2 ≤ n)
    (hU : IsOpen U) (hv : IsSBVLoc U v) :
    ∫⁻ t, hausdorffN n (n - 1) ((U ∩ essentialBoundary {y | t < v y}) \ jumpSet v) =
      ∫⁻ x in U, ‖apGrad v x‖ₑ := by
  obtain ⟨W, hWo, hWc, hWU, hWm, hWun⟩ := exists_monotone_isOpen_isCompact_closure_iUnion_eq hU
  have hk := fun k ↦ (hv (W k) (hWo k) ⟨hWc k, hWU k⟩).coarea_diff_jumpSet hn (hWo k)
  have hmono : ∀ t : ℝ, Monotone fun k ↦ (W k ∩ essentialBoundary {y | t < v y}) \ jumpSet v :=
    fun t i j hij ↦ sdiff_subset_sdiff_left (inter_subset_inter_left _ (hWm hij))
  have hsup : ∀ t : ℝ,
      hausdorffN n (n - 1) ((U ∩ essentialBoundary {y | t < v y}) \ jumpSet v) =
        ⨆ k, hausdorffN n (n - 1) ((W k ∩ essentialBoundary {y | t < v y}) \ jumpSet v) := by
    intro t
    rw [← (hmono t).measure_iUnion, ← iUnion_sdiff, ← iUnion_inter, hWun]
  simp_rw [hsup]
  rw [lintegral_iSup' (fun k ↦ (hk k).1)
    (ae_of_all _ fun t i j hij ↦ measure_mono (hmono t hij)), ← hWun,
    setLIntegral_iUnion_of_directed _ hWm.directed_le]
  exact iSup_congr fun k ↦ (hk k).2

/-- **The diffuse coarea formula for SBV** (AFP Ch. 3), proved in
the form stated in `Statements/FreeDiscontinuity.lean`. Equality holds
(`IsSBVLoc.lintegral_hausdorffN_essentialBoundary_diff_jumpSet`). -/
theorem sbvDiffuseCoarea : SBVDiffuseCoareaStatement n := by
  intro hn U hU v hv
  exact (hv.lintegral_hausdorffN_essentialBoundary_diff_jumpSet hn hU).le

end GMTFoundations
