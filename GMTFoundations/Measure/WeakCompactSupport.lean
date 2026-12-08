/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.MetricSpace.Gluing

/-!
# Weak compactness of finite measures supported in a fixed compact set

Prokhorov-type sequential compactness: a sequence of finite measures on a proper metric space
(for instance `Rn n`) that are carried by a fixed compact set `K` and have total mass at most `C`
has a subsequence converging weakly (against bounded continuous functions) to a finite measure
`ν` of mass at most `C` carried by `K`; moreover `ν A ≤ liminf μ_h A` for open `A`.

## Main results

* `GMTFoundations.exists_subseq_tendsto_finiteMeasure_of_support_subset`: the statement above
  with plain `Measure`s (used in Ambrosio's closure theorem for the jump measures
  `ℋ^{n-1} ⌊ (S_{u_h} ∩ U)`).
* `GMTFoundations.exists_subseq_tendsto_finiteMeasure_of_isBounded`: the same with
  "carried by `closure U` for bounded `U`".

## Proof

Mathlib proves that `{μ : FiniteMeasure E | μ.mass ≤ C ∧ μ Kᶜ = 0}` is compact
(`isCompact_setOfPred_finiteMeasure_le_of_isCompact`) but only metrizes the weak topology on
`ProbabilityMeasure`. We embed the compact set into `ProbabilityMeasure (E × Bool)` by adding a
point mass at the new point carrying the missing mass `C + 1 - μ.mass`; the embedding is a
continuous injection from a compact space into a Hausdorff space, so the compact set is
metrizable and hence sequentially compact. The open-set bound is
`MeasureTheory.FiniteMeasure.apply_le_of_tendsto_of_isOpen`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace GMTFoundations

public section

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [Nonempty E]

open scoped BoundedContinuousFunction

/-- The embedding `x ↦ (x, false)` of `E` into `E × Bool`. -/
def augInl (x : E) : E × Bool := (x, false)

omit [MeasurableSpace E] [BorelSpace E] [Nonempty E] in
lemma continuous_augInl : Continuous (augInl (E := E)) := by
  unfold augInl; fun_prop

omit [Nonempty E] in
lemma measurable_augInl : Measurable (augInl (E := E)) :=
  continuous_augInl.measurable

/-- The probability measure on `E × Bool` obtained from `μ` (of mass `≤ C`) by adding a point mass
at `(x₀, true)` and normalising to total mass `1`. -/
noncomputable def augmentMeasure (C : ℝ≥0) (μ : FiniteMeasure E) : Measure (E × Bool) :=
  ((C + 1 : ℝ≥0)⁻¹ : ℝ≥0) • (Measure.map augInl (μ : Measure E) +
    (C + 1 - μ.mass : ℝ≥0) • Measure.dirac (Classical.arbitrary E, true))

lemma augmentMeasure_univ {C : ℝ≥0} {μ : FiniteMeasure E} (hμ : μ.mass ≤ C) :
    augmentMeasure C μ Set.univ = 1 := by
  have hm : (μ : Measure E) Set.univ = (μ.mass : ℝ≥0∞) := (FiniteMeasure.ennreal_mass).symm
  have key : (C + 1 : ℝ≥0)⁻¹ * (μ.mass + (C + 1 - μ.mass)) = 1 := by
    rw [add_tsub_cancel_of_le (hμ.trans (by simp))]
    exact inv_mul_cancel₀ (by simp)
  have key' : (((C + 1 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) *
      ((μ.mass : ℝ≥0∞) + ((C + 1 - μ.mass : ℝ≥0) : ℝ≥0∞)) = 1 := by
    rw [← ENNReal.coe_add, ← ENNReal.coe_mul, key, ENNReal.coe_one]
  simp only [augmentMeasure, smul_apply, add_apply]
  rw [Measure.map_apply measurable_augInl MeasurableSet.univ, Set.preimage_univ, hm]
  simp only [measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
  exact key'

lemma isProbabilityMeasure_augmentMeasure {C : ℝ≥0} {μ : FiniteMeasure E} (hμ : μ.mass ≤ C) :
    IsProbabilityMeasure (augmentMeasure C μ) :=
  ⟨augmentMeasure_univ hμ⟩

/-- The embedding of the finite measures of mass `≤ C` into the probability measures of
`E × Bool`. -/
noncomputable def augment (C : ℝ≥0) (μ : {μ : FiniteMeasure E // μ.mass ≤ C}) :
    ProbabilityMeasure (E × Bool) :=
  ⟨augmentMeasure C μ.1, isProbabilityMeasure_augmentMeasure μ.2⟩

lemma integral_augment (C : ℝ≥0) (μ : {μ : FiniteMeasure E // μ.mass ≤ C})
    (f : E × Bool →ᵇ ℝ) :
    ∫ x, f x ∂(augment C μ : Measure (E × Bool)) =
      ((C + 1 : ℝ≥0)⁻¹ : ℝ≥0) * (∫ x, f (augInl x) ∂(μ.1 : Measure E) +
        ((C + 1 - μ.1.mass : ℝ≥0) : ℝ) * f (Classical.arbitrary E, true)) := by
  change ∫ x, f x ∂(augmentMeasure C μ.1) = _
  unfold augmentMeasure
  rw [integral_smul_nnreal_measure, integral_add_measure,
    integral_map measurable_augInl.aemeasurable f.continuous.aestronglyMeasurable,
    integral_smul_nnreal_measure, integral_dirac]
  · have hle : μ.1.mass ≤ C + 1 := μ.2.trans (le_add_of_nonneg_right zero_le_one)
    simp only [NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_one,
      NNReal.coe_sub hle, mul_add]
  · exact (f.integrable _)
  · exact (f.integrable _)

lemma continuous_augment (C : ℝ≥0) : Continuous (augment (E := E) C) := by
  rw [continuous_iff_continuousAt]
  intro μ₀
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simp_rw [integral_augment]
  apply Continuous.tendsto
  have h1 : Continuous fun μ : {μ : FiniteMeasure E // μ.mass ≤ C} =>
      ∫ x, f (augInl x) ∂(μ.1 : Measure E) := by
    have := FiniteMeasure.continuous_integral_boundedContinuousFunction
      (f.compContinuous (⟨augInl, continuous_augInl⟩ : C(E, E × Bool)))
    exact this.comp continuous_subtype_val
  have h2 : Continuous fun μ : {μ : FiniteMeasure E // μ.mass ≤ C} =>
      ((C + 1 - μ.1.mass : ℝ≥0) : ℝ) :=
    (NNReal.continuous_coe.comp
      ((continuous_const.sub (FiniteMeasure.continuous_mass.comp continuous_subtype_val))))
  fun_prop

lemma augment_apply_prod {C : ℝ≥0} (μ : {μ : FiniteMeasure E // μ.mass ≤ C}) {A : Set E}
    (hA : MeasurableSet A) :
    (augment C μ : Measure (E × Bool)) (A ×ˢ {false}) =
      ((C + 1 : ℝ≥0)⁻¹ : ℝ≥0) • (μ.1 : Measure E) A := by
  change augmentMeasure C μ.1 _ = _
  have hpre : augInl ⁻¹' (A ×ˢ ({false} : Set Bool)) = A := by
    ext x; simp [augInl]
  simp only [augmentMeasure, smul_apply, add_apply]
  rw [Measure.map_apply measurable_augInl (hA.prod (MeasurableSet.singleton _)), hpre]
  have hnot : (Classical.arbitrary E, true) ∉ A ×ˢ ({false} : Set Bool) := by simp
  rw [Measure.dirac_apply' _ (hA.prod (MeasurableSet.singleton _)),
    Set.indicator_of_notMem hnot]
  simp only [smul_zero, add_zero]

lemma augment_injective (C : ℝ≥0) : Function.Injective (augment (E := E) C) := by
  intro μ₁ μ₂ h
  apply Subtype.ext
  apply FiniteMeasure.toMeasure_injective
  ext A hA
  have h1 := augment_apply_prod μ₁ hA
  have h2 := augment_apply_prod μ₂ hA
  rw [h, h2] at h1
  have hne : ((C + 1 : ℝ≥0)⁻¹ : ℝ≥0) ≠ 0 := by simp
  have := h1.symm
  simp only [ENNReal.smul_def, smul_eq_mul] at this
  exact (ENNReal.mul_right_inj (by exact_mod_cast hne) ENNReal.coe_ne_top).1 this

section Seq

variable {E : Type*} [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] [Nonempty E]

/-- Sequential compactness of the finite measures of mass `≤ C` carried by a compact set,
for the weak topology. -/
lemma isSeqCompact_setOf_finiteMeasure_le_of_isCompact (C : ℝ≥0) {K : Set E} (hK : IsCompact K) :
    IsSeqCompact {μ : FiniteMeasure E | μ.mass ≤ C ∧ μ Kᶜ = 0} := by
  set S := {μ : FiniteMeasure E | μ.mass ≤ C ∧ μ Kᶜ = 0} with hS
  have hcomp : CompactSpace S := isCompact_iff_compactSpace.1
    (isCompact_setOfPred_finiteMeasure_le_of_isCompact C hK)
  let Φ : S → ProbabilityMeasure (E × Bool) := fun μ => augment C ⟨μ.1, μ.2.1⟩
  have hΦ : Continuous Φ :=
    (continuous_augment C).comp (Continuous.subtype_mk continuous_subtype_val _)
  have hinj : Function.Injective Φ := by
    intro a b h
    have := augment_injective C h
    exact Subtype.ext (Subtype.mk.inj this)
  have hemb := hΦ.isClosedEmbedding hinj
  have : TopologicalSpace.MetrizableSpace S := hemb.isEmbedding.metrizableSpace
  intro x hx
  obtain ⟨a, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => (⟨x n, hx n⟩ : S)) (fun n => Set.mem_univ _)
  refine ⟨a.1, a.2, φ, hφ, ?_⟩
  exact (continuous_subtype_val.tendsto a).comp hlim

end Seq

section Main

variable {E : Type*} [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]

/-- **Weak compactness of finite measures supported in a fixed compact set** (Prokhorov).
A sequence of measures `μ h` on a proper metric space, each carried by the
compact set `K` and of total mass at most `C`, has a subsequence converging weakly (against
bounded continuous functions) to a finite measure `ν` of mass at most `C` carried by `K`, and
`ν A ≤ liminf μ_h A` for every open `A`. -/
theorem exists_subseq_tendsto_finiteMeasure_of_support_subset {K : Set E} (hK : IsCompact K)
    {C : ℝ≥0} (μ : ℕ → Measure E) (hsupp : ∀ h, μ h Kᶜ = 0) (hmass : ∀ h, μ h Set.univ ≤ C) :
    ∃ (φ : ℕ → ℕ) (ν : Measure E), StrictMono φ ∧ IsFiniteMeasure ν ∧ ν Set.univ ≤ C ∧
      ν Kᶜ = 0 ∧
      (∀ f : E →ᵇ ℝ, Tendsto (fun h => ∫ x, f x ∂μ (φ h)) atTop (𝓝 (∫ x, f x ∂ν))) ∧
      ∀ A : Set E, IsOpen A → ν A ≤ liminf (fun h => μ (φ h) A) atTop := by
  rcases isEmpty_or_nonempty E with hE | hE
  · refine ⟨id, 0, strictMono_id, inferInstance, by simp, by simp, fun f => ?_,
      fun A _ => by simp⟩
    have : ∀ ρ : Measure E, ρ = 0 := fun ρ => Measure.eq_zero_of_isEmpty ρ
    simp [this]
  have hfin : ∀ h, IsFiniteMeasure (μ h) := fun h =>
    ⟨(hmass h).trans_lt ENNReal.coe_lt_top⟩
  have hc : ∀ (ρ : FiniteMeasure E) (s : Set E), ((ρ s : ℝ≥0) : ℝ≥0∞) = (ρ : Measure E) s :=
    fun ρ s => ρ.ennreal_coeFn_eq_coeFn_toMeasure s
  let m : ℕ → FiniteMeasure E := fun h => ⟨μ h, hfin h⟩
  have hm : ∀ h, m h ∈ {μ : FiniteMeasure E | μ.mass ≤ C ∧ μ Kᶜ = 0} := fun h =>
    ⟨by rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]; exact hmass h, by
      rw [← ENNReal.coe_eq_zero, hc]; exact hsupp h⟩
  obtain ⟨a, ha, φ, hφ, hlim⟩ :=
    isSeqCompact_setOf_finiteMeasure_le_of_isCompact C hK hm
  refine ⟨φ, (a : Measure E), hφ, inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [← FiniteMeasure.ennreal_mass]
    exact_mod_cast ha.1
  · rw [← hc]; simp [ha.2]
  · intro f
    exact (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) f
  · intro A hA
    refine ENNReal.le_of_forall_pos_le_add fun ε hε hb => ?_
    have hlt : liminf (fun h => μ (φ h) A) atTop <
        liminf (fun h => μ (φ h) A) atTop + ε :=
      ENNReal.lt_add_right hb.ne (by simpa using hε.ne')
    have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hlt
    have hne : NeBot (atTop ⊓ 𝓟 {h | μ (φ h) A <
        liminf (fun h => μ (φ h) A) atTop + ε}) := Filter.frequently_iff_neBot.1 hfreq
    have hfin' : liminf (fun h => μ (φ h) A) atTop + ε ≠ ⊤ :=
      (ENNReal.add_lt_top.2 ⟨hb, ENNReal.coe_lt_top⟩).ne
    have hbound : ∀ᶠ h in atTop ⊓ 𝓟 {h | μ (φ h) A <
        liminf (fun h => μ (φ h) A) atTop + ε}, (m ∘ φ) h A ≤
          (liminf (fun h => μ (φ h) A) atTop + ε).toNNReal := by
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with h hh
      rw [← ENNReal.coe_le_coe, hc, ENNReal.coe_toNNReal hfin']
      exact hh.le
    have := FiniteMeasure.apply_le_of_tendsto_of_isOpen
      (hlim.mono_left (inf_le_left : atTop ⊓ _ ≤ atTop)) hA hbound
    rw [← ENNReal.coe_le_coe, hc, ENNReal.coe_toNNReal hfin'] at this
    exact this

/-- The same for measures carried by the closure of a bounded set `U`. -/
theorem exists_subseq_tendsto_finiteMeasure_of_isBounded {U : Set E} (hU : Bornology.IsBounded U)
    {C : ℝ≥0} (μ : ℕ → Measure E) (hsupp : ∀ h, μ h (closure U)ᶜ = 0)
    (hmass : ∀ h, μ h Set.univ ≤ C) :
    ∃ (φ : ℕ → ℕ) (ν : Measure E), StrictMono φ ∧ IsFiniteMeasure ν ∧ ν Set.univ ≤ C ∧
      ν (closure U)ᶜ = 0 ∧
      (∀ f : E →ᵇ ℝ, Tendsto (fun h => ∫ x, f x ∂μ (φ h)) atTop (𝓝 (∫ x, f x ∂ν))) ∧
      ∀ A : Set E, IsOpen A → ν A ≤ liminf (fun h => μ (φ h) A) atTop :=
  exists_subseq_tendsto_finiteMeasure_of_support_subset hU.isCompact_closure μ hsupp hmass

end Main

end

end GMTFoundations
