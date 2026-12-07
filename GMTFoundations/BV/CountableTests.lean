/-
Copyright (c) 2026 The Tau Ceti contributors, William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, William M. Feldman
-/
module

public import GMTFoundations.Defs.BV
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.Order.Basic
import GMTFoundations.BV.TotalVariation
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A countable family of tests for total variation

`TV(u; U) = sup_ψ (∫_U u div ψ)⁺` over the admissible fields `ψ ∈ C¹_c(U; ℝᵈ)`, `|ψ| ≤ 1`. Each
functional `u ↦ (∫_U u div ψ)⁺` is continuous on `L¹(U)` (`div ψ` is bounded), and `L¹(U)` is
second countable. A pointwise supremum of continuous functions on a second-countable space, with
values in a second-countable complete linear order, is already attained by one countable
subfamily (`exists_countable_iSup_eq_of_continuous`: Lindelöf applied to the strict subgraphs).
Hence one countable family of admissible fields computes `TV(u; U)` for every integrable `u`, and
the variation of the a.e. integrable sections of a jointly measurable function is a.e. measurable
in the parameter, without any bound on the variation.

## Main results

* `GMTFoundations.exists_countable_iSup_eq_of_continuous`: countable subfamilies realize
  pointwise suprema of continuous functions between second-countable spaces.
* `GMTFoundations.exists_countable_totalVariationOn_eq_iSup`: one countable family of admissible
  fields computes `TV(u; U)` for every integrable `u`.
* `GMTFoundations.aemeasurable_totalVariationOn_section`: `y ↦ TV(f(y, ·); U)` is a.e.
  measurable for jointly a.e. strongly measurable `f` with a.e. integrable sections.

## Provenance

* Upstream: TauCeti, https://github.com/TauCetiProject/TauCeti
* Paths: `TauCeti/Topology/Order/CountableSup.lean`,
  `TauCeti/Analysis/BoundedVariation/Countable.lean`
* Commit: 09492148db177d8b528339ceea61943aec3fbb81
* License: Apache-2.0. Upstream `NOTICE`: none.
* Upstream notice: `Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.`;
  upstream authors: The Tau Ceti contributors.
* Extent: `exists_countable_iSup_eq_of_continuous` (CountableSup; verbatim up to the namespace),
  `exists_countable_totalVariationOn_eq_iSup` and `aemeasurable_totalVariationOn` (Countable) →
  `exists_countable_totalVariationOn_eq_iSup`, `aemeasurable_totalVariationOn_section`.
* Changes (W. M. Feldman, 2026-12): namespace `TauCeti` → `GMTFoundations`, ported to
  Lean/Mathlib v4.36.0 for gmt-foundations; restated for this library's `totalVariationOn` on
  `EuclideanSpace ℝ (Fin d)` with Lebesgue measure restricted to an arbitrary set `U` and
  admissible fields `IsTVTestField U 1` (upstream: a separable measure `μ`, `Opens` domains and
  test functions in `𝓓(Ω, E)` with `divergenceCLM`); the family is returned as a set of fields
  rather than of subtype elements; the boundedness of `div ψ` comes from continuity and compact
  support.
-/

public section

open MeasureTheory TopologicalSpace Set Filter
open scoped ENNReal

namespace GMTFoundations

/-- A pointwise supremum of continuous functions between second-countable spaces, with values
in a complete linear order, is realized by a single countable subfamily. -/
theorem exists_countable_iSup_eq_of_continuous {X Y ι : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [CompleteLinearOrder Y] [TopologicalSpace Y]
    [OrderClosedTopology Y] [SecondCountableTopology Y] {f : ι → X → Y}
    (hf : ∀ i, Continuous (f i)) :
    ∃ C : Set ι, C.Countable ∧ ∀ x, (⨆ i, f i x) = ⨆ i ∈ C, f i x := by
  let U (i : ι) : Set (X × Y) := {p | p.2 < f i p.1}
  obtain ⟨C, hC, hU⟩ := isOpen_iUnion_countable U
    (fun i ↦ isOpen_lt continuous_snd ((hf i).comp continuous_fst))
  refine ⟨C, hC, fun x ↦ le_antisymm ?_ (iSup₂_le fun i _ ↦ le_iSup (fun j ↦ f j x) i)⟩
  refine iSup_le fun i ↦ le_of_forall_lt fun r hr ↦ ?_
  have hp : (x, r) ∈ ⋃ i, U i := mem_iUnion.mpr ⟨i, hr⟩
  rw [← hU] at hp
  obtain ⟨j, hj, hrj⟩ := mem_iUnion₂.mp hp
  exact (hrj : r < f j x).trans_le (le_iSup₂_of_le j hj le_rfl)

variable {d : ℕ}

/-- One countable family of admissible fields computes `TV(u; U)` for every integrable `u`. -/
theorem exists_countable_totalVariationOn_eq_iSup (U : Set (E d)) :
    ∃ C : Set (E d → E d), C.Countable ∧ (∀ ψ ∈ C, IsTVTestField U 1 ψ) ∧
      ∀ u : E d → ℝ, Integrable u →
        totalVariationOn U u = ⨆ ψ ∈ C, ENNReal.ofReal (∫ x in U, u x * divergence ψ x) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  let μ : Measure (E d) := volume.restrict U
  let ι := {ψ : E d → E d // IsTVTestField U 1 ψ}
  let F (ψ : ι) (u : E d →₁[μ] ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (∫ x, divergence ψ.1 x * u x ∂μ)
  have hF (ψ : ι) : Continuous (F ψ) := by
    have hc : Continuous (divergence ψ.1) := continuous_divergence ψ.2.1
    have hcs : HasCompactSupport (divergence ψ.1) :=
      IsCompact.of_isClosed_subset ψ.2.2.1 (isClosed_tsupport _)
        (tsupport_divergence_subset ψ.1)
    obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hcs
    have hm : MemLp (divergence ψ.1) ∞ μ :=
      memLp_top_of_bound hc.aestronglyMeasurable M (.of_forall hM)
    let B := ContinuousLinearMap.mul ℝ ℝ
    have hpair (u : E d →₁[μ] ℝ) :
        B.lpPairing μ ∞ 1 (hm.toLp _) u = ∫ x, divergence ψ.1 x * u x ∂μ := by
      rw [B.lpPairing_eq_integral]
      exact integral_congr_ae (hm.coeFn_toLp.mono fun x hx ↦ by simp [B, hx])
    exact ENNReal.continuous_ofReal.comp
      ((B.lpPairing μ ∞ 1 (hm.toLp _)).continuous.congr hpair)
  obtain ⟨C, hC, hsup⟩ := exists_countable_iSup_eq_of_continuous hF
  refine ⟨Subtype.val '' C, hC.image _, ?_, fun u hu ↦ ?_⟩
  · rintro _ ⟨ψ, -, rfl⟩
    exact ψ.2
  have hu' : Integrable u μ := hu.restrict
  have hpair (ψ : ι) :
      F ψ (hu'.toL1 u) = ENNReal.ofReal (∫ x in U, u x * divergence ψ.1 x) := by
    refine congrArg ENNReal.ofReal (integral_congr_ae ?_)
    exact hu'.coeFn_toL1.mono fun x hx ↦ by simp only [hx, mul_comm]
  have h := hsup (hu'.toL1 u)
  simp_rw [hpair] at h
  rw [iSup_image]
  simpa only [totalVariationOn, weightedTV, iSup_subtype'] using h

/-- The variation `y ↦ TV(f(y, ·); U)` of the sections of an a.e. strongly measurable `f` on
`X × ℝᵈ` (with `ν` s-finite) whose sections are a.e. integrable is a.e. measurable in the
parameter. -/
theorem aemeasurable_totalVariationOn_section {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [SFinite ν] (U : Set (E d)) {f : X × E d → ℝ} (hf : AEStronglyMeasurable f (ν.prod volume))
    (hint : ∀ᵐ y ∂ν, Integrable (fun x => f (y, x))) :
    AEMeasurable (fun y => totalVariationOn U (fun x => f (y, x))) ν := by
  obtain ⟨C, hC, hCt, hsup⟩ := exists_countable_totalVariationOn_eq_iSup U
  have hf' : AEStronglyMeasurable f (ν.prod (volume.restrict U)) := by
    have := hf.restrict (s := univ ×ˢ U)
    rwa [← Measure.prod_restrict, Measure.restrict_univ] at this
  have hm : AEMeasurable (fun y ↦ ⨆ ψ ∈ C,
      ENNReal.ofReal (∫ x in U, f (y, x) * divergence ψ x)) ν := by
    refine AEMeasurable.biSup _ hC fun ψ hψ ↦ ENNReal.measurable_ofReal.comp_aemeasurable ?_
    have hw : AEStronglyMeasurable (fun p : X × E d ↦ divergence ψ p.2)
        (ν.prod (volume.restrict U)) :=
      ((continuous_divergence (hCt ψ hψ).1).measurable.comp measurable_snd).aestronglyMeasurable
    exact (hf'.mul hw).integral_prod_right'.aemeasurable
  exact hm.congr (hint.mono fun y hy ↦ (hsup _ hy).symm)

end GMTFoundations
