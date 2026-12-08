/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.FreeDiscontinuity.Bands
public import GMTFoundations.FreeDiscontinuity.ApproxGrad
public import GMTFoundations.Statements.FreeDiscontinuity
public import GMTFoundations.Perimeter.SetOpsPerimeter
public import GMTFoundations.Perimeter.Mollify
public import GMTFoundations.BV.TotalVariation

/-!
# The `GSBV` toolkit: invariance, truncation, good levels, jump structure

Unconditional facts about `IsGSBV U u` (every truncation `T_k u`, `k ∈ ℕ`, is in `SBV_loc(U)`)
and `IsGSBVp U p u`, plus the first consequences of the Lipschitz chain rule in SBV
(`SBVLipschitzCompStatement`) taken as an explicit hypothesis.

## Main results

Unconditional:

* `IsSBV.congr_ae`, `IsSBV.mono`, `IsSBVLoc.congr_ae`, `IsSBVLoc.mono`, `IsSBVLoc.aemeasurable`;
  `IsGSBV.congr_ae`, `IsGSBV.mono`, `IsGSBV.truncate`, `IsGSBVp.congr_ae`, `IsGSBVp.mono`,
  `IsGSBVp.truncate`: invariance under a.e. equality on `U`, restriction to open subsets, and
  stability under truncation (`truncate_truncate`: `T_m (T_k u) = T_{min m k} u`).
* `lintegral_apGrad_truncate_le`, `tendsto_lintegral_apGrad_truncate`: the energy of `T_k u`
  is at most that of `u` and converges to it; `jumpSet_truncate_subset`,
  `monotone_jumpSet_truncate`, `tendsto_measure_jumpSet_truncate_inter`: `S_{T_k u} ↑ S_u`.
* `IsGSBV.ae_hasLocallyFinitePerimeter_superlevel`: for a.e. `t`, `{u > t}` has locally finite
  perimeter in `U` (`BV/GoodLevels.lean` applied to `T_k u`, `k > |t|`).
* `IsGSBV.exists_goodLevelSet` (for measurable `u`): a good level set in the sense of
  `FreeDiscontinuity/JumpStructure.lean`,
  hence `IsGSBV.ae_isApproxJumpPoint` (`ℋ^{n-1}`-a.e. point of `U ∩ S_u` with finite approximate
  limits is an approximate jump point), `IsGSBV.isCountablyRectifiable_jumpSet`, and
  `IsGSBV.essentialBoundary_band_subset_ae` (band inclusion). This is part of AFP Ch. 4.

Conditional on the Lipschitz chain rule in SBV:

* `IsSBVLoc.isGSBV_of_statements`: `SBV_loc(U) ⊆ GSBV(U)`.
* `IsGSBV.isSBVLoc_clamp_of_statements`, `IsGSBV.isSBVLoc_truncate_of_statements`: clamps of
  `GSBV` functions to bounded intervals are in `SBV_loc(U)`;
  `IsGSBV.truncate_of_statements`: truncation at real levels.

## Implementation notes

`IsGSBV U u` only gives `u` a.e.-measurable on `U`. The good-level theorems of `BV/GoodLevels.lean`
need a measurable function, so the proofs pass to a measurable `w` with `u = w` a.e. on `U`
(`exists_measurable_ae_eq_on`): jump sets, approximate limits and approximate gradients agree on the
open set `U` (locality, `FreeDiscontinuity/ApproxLimit.lean`), and locally finite perimeter only
depends on the set a.e. in `U` (`HasLocallyFinitePerimeter.congr_ae_on`).

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000, Def 4.26, Thm 4.34.
-/

@[expose] public noncomputable section

namespace GMTFoundations

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

variable {n : ℕ} {U V W : Set (Rn n)} {u v w : Rn n → ℝ} {p : ℝ}

/-! ### Preliminaries -/

/-- A function a.e.-measurable on a measurable set `U` agrees a.e. on `U` with a measurable
function. -/
theorem exists_measurable_ae_eq_on (hU : MeasurableSet U)
    (hu : AEMeasurable u (volume.restrict U)) :
    ∃ w : Rn n → ℝ, Measurable w ∧ ∀ᵐ y ∂volume, y ∈ U → u y = w y :=
  ⟨hu.mk u, hu.measurable_mk, (ae_restrict_iff' hU).1 hu.ae_eq_mk⟩

/-- **Locality of locally finite perimeter.** If `E` has locally finite perimeter in the measurable
set `Ω` and `F` agrees with `E` a.e. in `Ω`, then so does `F` (test fields are supported in
`Ω`). -/
theorem HasLocallyFinitePerimeter.congr_ae_on {Ω E F : Set (Rn n)} (hΩ : MeasurableSet Ω)
    (hP : HasLocallyFinitePerimeter Ω E) (h : ∀ᵐ y ∂volume, y ∈ Ω → (y ∈ E ↔ y ∈ F)) :
    HasLocallyFinitePerimeter Ω F := by
  obtain ⟨μ, ν, hp⟩ := hP
  have key : ∀ φ : Rn n → Rn n, IsSmoothTestField Ω φ →
      ∫ x in F, divergence φ x = ∫ x in E, divergence φ x := by
    intro φ hφ
    have hz : ∀ x, x ∉ Ω → divergence φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h' => hx (hφ.2.2 (tsupport_divergence_subset φ h'))
    have e : ∀ S : Set (Rn n), ∫ x in S, divergence φ x = ∫ x in S ∩ Ω, divergence φ x := by
      intro S
      rw [← setIntegral_indicator hΩ]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Ω
      · simp [hx]
      · simp [hx, hz x hx]
    rw [e F, e E]
    refine setIntegral_congr_set (h.mono fun y hy => ?_)
    by_cases hyΩ : y ∈ Ω
    · simp [hyΩ, hy hyΩ]
    · simp [hyΩ]
  exact ⟨μ, ν, ⟨hp.measure_compl, hp.lt_top_of_isCompact, hp.measurable_normal, hp.norm_normal,
    fun φ hφ => (key φ hφ).trans (hp.integral_divergence φ hφ)⟩⟩

/-- The clamp `t ↦ max a (min t b)` is `1`-Lipschitz. -/
theorem lipschitzWith_max_min (a b : ℝ) : LipschitzWith 1 (fun t : ℝ => max a (min t b)) :=
  (LipschitzWith.id.min_const b).const_max a

/-- `|T_k a - T_k b| ≤ |a - b|`. -/
theorem abs_truncate_sub_truncate_le (k : ℝ) (u v : Rn n → ℝ) (x : Rn n) :
    |truncate k u x - truncate k v x| ≤ |u x - v x| := by
  have := (lipschitzWith_max_min (-k) k).dist_le_mul (u x) (v x)
  simpa [Real.dist_eq, truncate] using this

theorem measurable_truncate (hw : Measurable w) (k : ℝ) : Measurable (truncate k w) :=
  (continuous_const.max (continuous_id.min continuous_const)).measurable.comp hw

theorem aemeasurable_truncate {μ : Measure (Rn n)} (hw : AEMeasurable w μ) (k : ℝ) :
    AEMeasurable (truncate k w) μ :=
  (continuous_const.max (continuous_id.min continuous_const)).measurable.comp_aemeasurable hw

/-- **Truncations compose**: `T_m (T_k u) = T_{min m k} u` for `m, k ≥ 0`. -/
theorem truncate_truncate {m k : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) (u : Rn n → ℝ) :
    truncate m (truncate k u) = truncate (min m k) u := by
  funext x
  simp only [truncate, min_def, max_def]
  split_ifs <;> linarith

/-- A truncation of a measurable function is locally integrable on every open set. -/
theorem locallyIntegrableOn_truncate_of_measurable (hw : Measurable w) (hU : IsOpen U) {k : ℝ}
    (hk : 0 ≤ k) : LocallyIntegrableOn (truncate k w) U := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K _ hK
  refine Integrable.mono' (g := fun _ ↦ k) (integrableOn_const hK.measure_lt_top.ne)
    (measurable_truncate hw k).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_truncate_le hk w x

/-! ### Invariance of `SBV` under a.e. equality and restriction -/

/-- The outer variation only depends on the function a.e. in `V`. -/
theorem varOuter_congr_ae_on (h : ∀ᵐ y ∂volume, y ∈ V → u y = v y) (B : Set (Rn n)) :
    varOuter V u B = varOuter V v B := by
  unfold varOuter
  refine iInf_congr fun O => iInf_congr fun hO => ?_
  exact totalVariationOn_congr_ae_restrict
    ((ae_restrict_iff' hO.1.measurableSet).2 (h.mono fun y hy hyO => hy (hO.2.2 hyO)))

/-- The outer variation on `B ⊆ W ⊆ V` computed in `W` is at most the one computed in `V`. -/
theorem varOuter_le_of_subset (hW : IsOpen W) {B : Set (Rn n)} (hB : B ⊆ W) :
    varOuter W v B ≤ varOuter V v B := by
  unfold varOuter
  refine le_iInf₂ fun O hO => ?_
  exact (iInf₂_le (O ∩ W) ⟨hO.1.inter hW, subset_inter hO.2.1 hB, inter_subset_right⟩).trans
    (totalVariationOn_mono inter_subset_left v)

/-- `SBV(V)` is invariant under a.e. equality on the open set `V`. -/
theorem IsSBV.congr_ae (hV : IsOpen V) (hu : IsSBV V u)
    (h : ∀ᵐ y ∂volume, y ∈ V → u y = v y) : IsSBV V v := by
  have hr : u =ᵐ[volume.restrict V] v := (ae_restrict_iff' hV.measurableSet).2 h
  have hJ := jumpSet_inter_eq_of_ae_eq_on hV h
  refine ⟨⟨hu.1.1.congr_fun_ae hr, ?_⟩, fun B hB hB0 => ?_⟩
  · rw [← totalVariationOn_congr_ae_restrict hr]
    exact hu.1.2
  · rw [← varOuter_congr_ae_on h]
    refine hu.2 B (fun x hx => ⟨(hB hx).1, fun hxu => (hB hx).2 ?_⟩) hB0
    have : x ∈ jumpSet v ∩ V := hJ ▸ ⟨hxu, (hB hx).1⟩
    exact this.1

/-- `SBV(V) ⊆ SBV(W)` for open `W ⊆ V`. -/
theorem IsSBV.mono (hW : IsOpen W) (hWV : W ⊆ V) (hv : IsSBV V v) : IsSBV W v :=
  ⟨⟨hv.1.1.mono_set hWV, (totalVariationOn_mono hWV v).trans_lt hv.1.2⟩, fun B hB hB0 =>
    le_antisymm ((varOuter_le_of_subset hW fun _ hx => (hB hx).1).trans
      (hv.2 B (fun _ hx => ⟨hWV (hB hx).1, (hB hx).2⟩) hB0).le) bot_le⟩

/-- `SBV_loc(U) ⊆ SBV_loc(W)` for `W ⊆ U`. -/
theorem IsSBVLoc.mono (hWU : W ⊆ U) (hv : IsSBVLoc U v) : IsSBVLoc W v :=
  fun V hV hVW => hv V hV ⟨hVW.1, hVW.2.trans hWU⟩

/-- `SBV_loc(U)` is invariant under a.e. equality on `U`. -/
theorem IsSBVLoc.congr_ae (hu : IsSBVLoc U u) (h : ∀ᵐ y ∂volume, y ∈ U → u y = v y) :
    IsSBVLoc U v :=
  fun V hV hVU => (hu V hV hVU).congr_ae hV (h.mono fun _ hy hyV => hy (hVU.2 (subset_closure hyV)))

/-- An `SBV_loc(U)` function is a.e.-measurable on the open set `U`. -/
theorem IsSBVLoc.aemeasurable (hU : IsOpen U) (hv : IsSBVLoc U v) :
    AEMeasurable v (volume.restrict U) := by
  obtain ⟨W, hWo, hWc, hWU, -, hW⟩ := exists_monotone_isOpen_isCompact_closure_iUnion_eq hU
  rw [← hW, aemeasurable_iUnion_iff]
  exact fun j => (hv (W j) (hWo j) ⟨hWc j, hWU j⟩).1.1.aemeasurable

/-! ### Invariance of `GSBV` and `GSBV^p` -/

namespace IsGSBV

/-- `GSBV(U)` is invariant under a.e. equality on the open set `U`. -/
theorem congr_ae (hU : IsOpen U) (hu : IsGSBV U u) (h : ∀ᵐ y ∂volume, y ∈ U → u y = v y) :
    IsGSBV U v :=
  ⟨hu.1.congr ((ae_restrict_iff' hU.measurableSet).2 h), fun k =>
    (hu.2 k).congr_ae (h.mono fun y hy hyU => by simp only [GMTFoundations.truncate, hy hyU])⟩

/-- `GSBV(U) ⊆ GSBV(W)` for `W ⊆ U`. -/
theorem mono (hWU : W ⊆ U) (hu : IsGSBV U u) : IsGSBV W u :=
  ⟨hu.1.mono_measure (Measure.restrict_mono hWU le_rfl), fun k => (hu.2 k).mono hWU⟩

/-- `GSBV(U)` is stable under truncation at natural levels. -/
theorem truncate (hu : IsGSBV U u) (m : ℕ) : IsGSBV U (GMTFoundations.truncate m u) := by
  refine ⟨aemeasurable_truncate hu.1 m, fun k => ?_⟩
  rw [truncate_truncate (Nat.cast_nonneg k) (Nat.cast_nonneg m), ← Nat.cast_min]
  exact hu.2 _

/-- A `GSBV` function agrees a.e. on `U` with a measurable `GSBV` function. -/
theorem exists_measurable (hU : IsOpen U) (hu : IsGSBV U u) :
    ∃ w : Rn n → ℝ, Measurable w ∧ (∀ᵐ y ∂volume, y ∈ U → u y = w y) ∧ IsGSBV U w := by
  obtain ⟨w, hwm, hw⟩ := exists_measurable_ae_eq_on hU.measurableSet hu.1
  exact ⟨w, hwm, hw, hu.congr_ae hU hw⟩

end IsGSBV

/-! ### Energy and jump set of truncations -/

/-- `‖∇(T_k u)‖ ≤ ‖∇u‖` a.e. on the open set `U`, for `u` a.e.-measurable on `U`. -/
theorem ae_norm_apGrad_truncate_le_on (hU : IsOpen U) (hu : AEMeasurable u (volume.restrict U))
    {k : ℝ} (hk : 0 ≤ k) :
    ∀ᵐ x ∂volume, x ∈ U → ‖apGrad (truncate k u) x‖ ≤ ‖apGrad u x‖ := by
  obtain ⟨w, hwm, hw⟩ := exists_measurable_ae_eq_on hU.measurableSet hu
  have hwk : ∀ᵐ y ∂volume, y ∈ U → truncate k u y = truncate k w y :=
    hw.mono fun y hy hyU => by simp only [truncate, hy hyU]
  filter_upwards [ae_norm_apGrad_truncate_le hwm.aemeasurable hk] with x hx hxU
  rw [apGrad_eq_of_ae_eq_on hU hwk hxU, apGrad_eq_of_ae_eq_on hU hw hxU]
  exact hx

/-- **The energy does not increase under truncation**:
`∫_U ‖∇(T_k u)‖ᵖ ≤ ∫_U ‖∇u‖ᵖ`. -/
theorem lintegral_apGrad_truncate_le (hU : IsOpen U) (hu : AEMeasurable u (volume.restrict U))
    {k : ℝ} (hk : 0 ≤ k) (hp : 0 ≤ p) :
    ∫⁻ x in U, ‖apGrad (truncate k u) x‖ₑ ^ p ≤ ∫⁻ x in U, ‖apGrad u x‖ₑ ^ p := by
  refine lintegral_mono_ae ((ae_restrict_iff' hU.measurableSet).2
    ((ae_norm_apGrad_truncate_le_on hU hu hk).mono fun x hx hxU => ?_))
  refine ENNReal.rpow_le_rpow ?_ hp
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hx hxU)

/-- **Gradient of a truncation as an indicator**: if `u = w` a.e. on the open set `U` with `w`
measurable, then `∇(T_k u) = 1_{|w| < k} ∇u` a.e. on `U` (`k ≥ 0`). -/
theorem ae_apGrad_truncate_eq_indicator (hU : IsOpen U) (hwm : Measurable w)
    (hw : ∀ᵐ y ∂volume, y ∈ U → u y = w y) {k : ℝ} (hk : 0 ≤ k) :
    ∀ᵐ x ∂volume, x ∈ U → apGrad (truncate k u) x = {y | |w y| < k}.indicator (apGrad u) x := by
  have hwk : ∀ᵐ y ∂volume, y ∈ U → truncate k u y = truncate k w y :=
    hw.mono fun y hy hyU => by simp only [truncate, hy hyU]
  filter_upwards [ae_apGrad_truncate_eq hwm.aemeasurable k,
    ae_apGrad_truncate_eq_zero hwm.aemeasurable hk] with x h1 h2 hxU
  rw [apGrad_eq_of_ae_eq_on hU hwk hxU]
  by_cases hx : |w x| < k
  · rw [indicator_of_mem hx, h1 hx, ← apGrad_eq_of_ae_eq_on hU hw hxU]
  · rw [indicator_of_notMem hx, h2 (not_lt.1 hx)]

/-- **The energy of `T_k u` converges to that of `u`** as `k → ∞` (`p > 0`). On `U`,
`‖∇(T_k u)‖ᵖ = 1_{|u| < k} ‖∇u‖ᵖ` a.e., and the sets `{|u| < k}` exhaust `U`. -/
theorem tendsto_lintegral_apGrad_truncate (hU : IsOpen U)
    (hu : AEMeasurable u (volume.restrict U)) (hp : 0 < p) :
    Tendsto (fun k : ℕ => ∫⁻ x in U, ‖apGrad (truncate k u) x‖ₑ ^ p) atTop
      (𝓝 (∫⁻ x in U, ‖apGrad u x‖ₑ ^ p)) := by
  obtain ⟨w, hwm, hw⟩ := exists_measurable_ae_eq_on hU.measurableSet hu
  set f : Rn n → ℝ≥0∞ := fun x => ‖apGrad u x‖ₑ ^ p
  set s : ℕ → Set (Rn n) := fun k => {y | |w y| < k} ∩ U with hs
  have hsm : ∀ k, MeasurableSet {y | |w y| < (k : ℝ)} := fun k =>
    measurableSet_lt (continuous_abs.measurable.comp hwm) measurable_const
  have hmono : Monotone s := fun k k' hkk' y hy =>
    ⟨show |w y| < (k' : ℝ) from lt_of_lt_of_le hy.1 (by exact_mod_cast hkk'), hy.2⟩
  have hcover : ⋃ k, s k = U := by
    refine subset_antisymm (iUnion_subset fun k => inter_subset_right) fun y hy => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt |w y|
    exact mem_iUnion.2 ⟨k, hk, hy⟩
  have hset : ∀ k : ℕ, ∫⁻ x in U, ‖apGrad (truncate k u) x‖ₑ ^ p = ∫⁻ x in s k, f x := by
    intro k
    rw [hs, ← Measure.restrict_restrict (hsm k), ← lintegral_indicator (hsm k)]
    refine lintegral_congr_ae ((ae_restrict_iff' hU.measurableSet).2 ?_)
    filter_upwards [ae_apGrad_truncate_eq_indicator hU hwm hw (Nat.cast_nonneg k)] with x hx hxU
    rw [hx hxU]
    by_cases hxk : |w x| < k
    · rw [indicator_of_mem hxk, indicator_of_mem hxk]
    · rw [indicator_of_notMem hxk, indicator_of_notMem hxk, eNorm_zero,
        ENNReal.zero_rpow_of_pos hp]
  simp_rw [hset]
  rw [← hcover, setLIntegral_iUnion_of_directed f hmono.directed_le]
  exact tendsto_atTop_iSup fun k k' hkk' => lintegral_mono_set (hmono hkk')

/-- `S_{T_k u} ⊆ S_u`. -/
theorem jumpSet_truncate_subset (k : ℝ) (u : Rn n → ℝ) : jumpSet (truncate k u) ⊆ jumpSet u := by
  rcases lt_or_ge 0 k with hk | hk
  · rw [jumpSet_truncate hk]
    exact fun x hx => hx.1.1
  · have : truncate k u = fun _ => -k := by
      funext x
      simp only [truncate]
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [this, jumpSet_const]
    exact empty_subset _

/-- The jump sets `S_{T_k u}` increase with `k`. -/
theorem monotone_jumpSet_truncate (u : Rn n → ℝ) :
    Monotone fun k : ℕ => jumpSet (truncate k u) := by
  intro k k' hkk'
  have : truncate (k : ℝ) u = truncate k (truncate k' u) := by
    rw [truncate_truncate (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      min_eq_left (by exact_mod_cast hkk')]
  change jumpSet (truncate k u) ⊆ jumpSet (truncate k' u)
  rw [this]
  exact jumpSet_truncate_subset _ _

/-- **`μ(S_{T_k u} ∩ A) → μ(S_u ∩ A)`** for every measure `μ` (in particular `ℋ^{n-1}`). -/
theorem tendsto_measure_jumpSet_truncate_inter (μ : Measure (Rn n)) (A : Set (Rn n))
    (u : Rn n → ℝ) :
    Tendsto (fun k : ℕ => μ (jumpSet (truncate k u) ∩ A)) atTop (𝓝 (μ (jumpSet u ∩ A))) := by
  have h := tendsto_measure_iUnion_atTop (μ := μ)
    (fun k k' hkk' => inter_subset_inter_left A (monotone_jumpSet_truncate u hkk'))
  rwa [← iUnion_inter, iUnion_jumpSet_truncate] at h

namespace IsGSBVp

/-- `GSBV^p(U)` is invariant under a.e. equality on the open set `U`. -/
theorem congr_ae (hU : IsOpen U) (hu : IsGSBVp U p u) (h : ∀ᵐ y ∂volume, y ∈ U → u y = v y) :
    IsGSBVp U p v := by
  refine ⟨hu.1.congr_ae hU h, ?_, ?_⟩
  · have e : ∫⁻ x in U, ‖apGrad v x‖ₑ ^ p = ∫⁻ x in U, ‖apGrad u x‖ₑ ^ p :=
      setLIntegral_congr_fun hU.measurableSet fun x hx => by rw [apGrad_eq_of_ae_eq_on hU h hx]
    rw [e]
    exact hu.2.1
  · rw [← jumpSet_inter_eq_of_ae_eq_on hU h]
    exact hu.2.2

/-- `GSBV^p(U) ⊆ GSBV^p(W)` for `W ⊆ U`. -/
theorem mono (hWU : W ⊆ U) (hu : IsGSBVp U p u) : IsGSBVp W p u :=
  ⟨hu.1.mono hWU, (lintegral_mono_set hWU).trans_lt hu.2.1,
    (measure_mono (inter_subset_inter_right _ hWU)).trans_lt hu.2.2⟩

/-- `GSBV^p(U)` is stable under truncation at natural levels (`p ≥ 0`). -/
theorem truncate (hU : IsOpen U) (hp : 0 ≤ p) (hu : IsGSBVp U p u) (m : ℕ) :
    IsGSBVp U p (GMTFoundations.truncate m u) :=
  ⟨hu.1.truncate m, (lintegral_apGrad_truncate_le hU hu.1.1 (Nat.cast_nonneg m) hp).trans_lt hu.2.1,
    (measure_mono (inter_subset_inter_left _ (jumpSet_truncate_subset _ _))).trans_lt hu.2.2⟩

end IsGSBVp

/-! ### Good levels and jump structure -/

namespace IsGSBV

/-- **Good levels for `GSBV`**: for a.e. `t`, the superlevel set `{u > t}` has locally finite
perimeter in `U`. (`BV/GoodLevels.lean` applied to the truncation `T_k u`, which has locally bounded
variation in `U`, for `k > |t|`.) -/
theorem ae_hasLocallyFinitePerimeter_superlevel (hU : IsOpen U) (hu : IsGSBV U u) :
    ∀ᵐ t : ℝ, HasLocallyFinitePerimeter U {x | t < u x} := by
  obtain ⟨w, hwm, hw, hwG⟩ := hu.exists_measurable hU
  have hk : ∀ k : ℕ, ∀ᵐ t : ℝ,
      HasLocallyFinitePerimeter U {x | t < GMTFoundations.truncate k w x} := fun k =>
    GMTFoundations.ae_hasLocallyFinitePerimeter_superlevel hU (measurable_truncate hwm k)
      (locallyIntegrableOn_truncate_of_measurable hwm hU (Nat.cast_nonneg k))
      (fun V hV hVU => (hwG.2 k V hV hVU).1.2.ne)
  filter_upwards [ae_all_iff.2 hk] with t ht
  obtain ⟨k, hk⟩ := exists_nat_gt |t|
  have h := ht k
  rw [setOf_lt_truncate_eq (by linarith [neg_abs_le t]) (by linarith [le_abs_self t])] at h
  exact h.congr_ae_on hU.measurableSet (hw.mono fun y hy hyU => by simp [hy hyU])

/-- **A good level set for measurable `GSBV` functions** (`GoodLevelSet`). -/
theorem exists_goodLevelSet (hU : IsOpen U) (hu : IsGSBV U u) (hum : Measurable u) :
    ∃ T : Set ℝ, GoodLevelSet U u T := by
  obtain ⟨T, hTc, hTd, hT⟩ :=
    exists_countable_dense_goodLevels (hu.ae_hasLocallyFinitePerimeter_superlevel hU)
  exact ⟨T, ⟨hTc, hTd, fun τ _ => measurableSet_lt measurable_const hum, hT⟩⟩

end IsGSBV

/-- Approximate jump points only depend on the function up to a set of density `0`. -/
theorem IsApproxJumpPoint.congr_of_hasDensity_ne {x ν : Rn n} {a b : ℝ}
    (h : IsApproxJumpPoint u x a b ν) (hD : HasDensity {y | u y ≠ v y} x 0) :
    IsApproxJumpPoint v x a b ν := by
  refine ⟨h.1, h.2.1, fun δ hδ => ⟨((h.2.2 δ hδ).1.zero_union hD).zero_of_subset fun y hy => ?_,
    ((h.2.2 δ hδ).2.zero_union hD).zero_of_subset fun y hy => ?_⟩⟩
  · by_cases huv : u y = v y
    · exact Or.inl ⟨show δ < |u y - a| by rw [huv]; exact hy.1, hy.2⟩
    · exact Or.inr huv
  · by_cases huv : u y = v y
    · exact Or.inl ⟨show δ < |u y - b| by rw [huv]; exact hy.1, hy.2⟩
    · exact Or.inr huv

namespace IsGSBV

/-- **Jump points of `GSBV` functions** (AFP Ch. 4). For `ℋ^{n-1}`-a.e.
`x ∈ U ∩ S_u` at which `u^∨(x)`, `u^∧(x)` are finite, `x` is an approximate jump point with values
`u^∨(x) > u^∧(x)`. -/
theorem ae_isApproxJumpPoint (hn : 2 ≤ n) (hU : IsOpen U) (hu : IsGSBV U u) :
    ∀ᵐ x ∂hausdorffN n (n - 1), x ∈ U → x ∈ jumpSet u → apLimsup u x ≠ ⊤ → apLiminf u x ≠ ⊥ →
      ∃ ν, IsApproxJumpPoint u x (apLimsup u x).toReal (apLiminf u x).toReal ν := by
  obtain ⟨w, hwm, hw, hwG⟩ := hu.exists_measurable hU
  obtain ⟨T, hT⟩ := hwG.exists_goodLevelSet hU hwm
  filter_upwards [hT.ae_isApproxJumpPoint hn hU] with x hx hxU hxS htop hbot
  have hD : HasDensity {y | u y ≠ w y} x 0 :=
    hasDensity_setOf_ne_of_ae_eq_on (hasDensity_compl_zero_of_isOpen hU hxU) hw
  have hD' : HasDensity {y | w y ≠ u y} x 0 :=
    hD.zero_of_subset fun y hy => fun h => hy h.symm
  rw [apLimsup_congr_of_hasDensity_ne hD] at htop ⊢
  rw [apLiminf_congr_of_hasDensity_ne hD] at hbot ⊢
  obtain ⟨ν, hν⟩ := hx hxU ((mem_jumpSet_congr_of_hasDensity_ne hD).1 hxS) htop hbot
  exact ⟨ν, hν.congr_of_hasDensity_ne hD'⟩

/-- **Rectifiability of the jump set of a `GSBV` function** (AFP Ch. 4):
`U ∩ S_u` is countably `ℋ^{n-1}`-rectifiable. -/
theorem isCountablyRectifiable_jumpSet (hn : 2 ≤ n) (hU : IsOpen U) (hu : IsGSBV U u) :
    IsCountablyRectifiable n (n - 1) (U ∩ jumpSet u) := by
  obtain ⟨w, hwm, hw, hwG⟩ := hu.exists_measurable hU
  obtain ⟨T, hT⟩ := hwG.exists_goodLevelSet hU hwm
  have h := hT.isCountablyRectifiable_jumpSet hn hU
  rwa [inter_comm, ← jumpSet_inter_eq_of_ae_eq_on hU hw, inter_comm] at h

/-- **Band inclusion for measurable `GSBV` functions** (`essentialBoundary_band_subset_ae`
with the good level set of `IsGSBV.exists_goodLevelSet`). -/
theorem essentialBoundary_band_subset_ae (hn : 2 ≤ n) (hU : IsOpen U) (hu : IsGSBV U u)
    (hum : Measurable u) (s t : ℝ) :
    ∀ᵐ x ∂hausdorffN n (n - 1), x ∈ U → x ∈ essentialBoundary {y | s ≤ u y ∧ u y < t} →
      (x ∉ jumpSet u ∧ x ∈ essentialBoundary {y | s ≤ u y} ∪ essentialBoundary {y | t ≤ u y}) ∨
        (x ∈ jumpSet u ∧
          (apLimsup u x ∈ Icc (s : EReal) t ∨ apLiminf u x ∈ Icc (s : EReal) t)) := by
  obtain ⟨T, hT⟩ := hu.exists_goodLevelSet hU hum
  exact GMTFoundations.essentialBoundary_band_subset_ae hn hU hum.aemeasurable hT s t

end IsGSBV

/-! ### Consequences of the Lipschitz chain rule -/

/-- **`SBV_loc(U) ⊆ GSBV(U)`**, conditional on the Lipschitz chain rule in SBV: every
truncation `T_k v = max (-k) (min v k)` is a `1`-Lipschitz image of `v`. -/
theorem IsSBVLoc.isGSBV_of_statements (hR : SBVLipschitzCompStatement n) (hn : 2 ≤ n)
    (hU : IsOpen U) (hv : IsSBVLoc U v) : IsGSBV U v :=
  ⟨hv.aemeasurable hU, fun k => hR hn hU v _ 1 (lipschitzWith_max_min (-k) k) hv⟩

/-- Clamping to `[a, b]` after truncating at `k ≥ |a|, |b|` is clamping to `[a, b]`. -/
theorem max_min_max_min_eq {a b k : ℝ} (ha : |a| ≤ k) (hb : |b| ≤ k) (t : ℝ) :
    max a (min (max (-k) (min t k)) b) = max a (min t b) := by
  rw [abs_le] at ha hb
  simp only [min_def, max_def]
  split_ifs <;> linarith

namespace IsGSBV

/-- **Clamps of `GSBV` functions are `SBV_loc`** (conditional on the Lipschitz chain rule): for
`u ∈ GSBV(U)` and reals `a`, `b`, `max a (min u b) ∈ SBV_loc(U)`. It is a `1`-Lipschitz image of
`T_k u` for `k ≥ |a|, |b|`. -/
theorem isSBVLoc_clamp_of_statements (hR : SBVLipschitzCompStatement n) (hn : 2 ≤ n)
    (hU : IsOpen U) (hu : IsGSBV U u) (a b : ℝ) :
    IsSBVLoc U (fun y => max a (min (u y) b)) := by
  obtain ⟨k, hk⟩ := exists_nat_ge (max |a| |b|)
  have h := hR hn hU (GMTFoundations.truncate k u) _ 1 (lipschitzWith_max_min a b) (hu.2 k)
  convert h using 1
  funext y
  exact (max_min_max_min_eq ((le_max_left _ _).trans hk) ((le_max_right _ _).trans hk) _).symm

/-- **Truncations at real levels of `GSBV` functions are `SBV_loc`** (conditional on the Lipschitz
chain rule). -/
theorem isSBVLoc_truncate_of_statements (hR : SBVLipschitzCompStatement n) (hn : 2 ≤ n)
    (hU : IsOpen U) (hu : IsGSBV U u) (k : ℝ) : IsSBVLoc U (GMTFoundations.truncate k u) :=
  hu.isSBVLoc_clamp_of_statements hR hn hU (-k) k

/-- **`GSBV(U)` is stable under truncation at real levels** (conditional on the Lipschitz chain
rule). -/
theorem truncate_of_statements (hR : SBVLipschitzCompStatement n) (hn : 2 ≤ n)
    (hU : IsOpen U) (hu : IsGSBV U u) {m : ℝ} (hm : 0 ≤ m) :
    IsGSBV U (GMTFoundations.truncate m u) := by
  refine ⟨aemeasurable_truncate hu.1 m, fun k => ?_⟩
  rw [truncate_truncate (Nat.cast_nonneg k) hm]
  exact hu.isSBVLoc_truncate_of_statements hR hn hU _

end IsGSBV

end GMTFoundations
