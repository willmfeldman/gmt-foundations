/-
Copyright (c) 2026 The Tau Ceti contributors, William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, William M. Feldman
-/
module

public import GMTFoundations.Perimeter.SetOps

/-!
# Finite Caccioppoli partitions

Reference: L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free
Discontinuity Problems*, OUP 2000, Thm 4.17 (finite case); L. C. Evans, R. F. Gariepy, *Measure
Theory and Fine Properties of Functions*, rev. ed., CRC Press, 2015, §5.8 (Lemma 5.5).

Let `n ≥ 2`, `Ω ⊆ ℝⁿ` open, and `sᵢ`, `i ∈ ι` (finite), pairwise a.e. disjoint measurable sets
covering `Ω` a.e. (a *finite Caccioppoli partition of `Ω`* when each `sᵢ` has locally finite
perimeter in `Ω`). The argument is by densities: for `ℋ^{n-1}`-a.e. `x ∈ Ω` each `sᵢ` has density
`0`, `1/2` or `1` at `x`, with density `1/2` exactly on the essential boundary (the reduced boundary
has density `1/2`, and `ℋ^{n-1}(Ω ∩ (∂ᵉsᵢ ∖ ∂*sᵢ)) = 0`), and the densities of a.e. disjoint
sets add up to the density of the union. Hence at such a point the densities sum to `1`, so either
one cell has density `1` and the others `0`, or exactly two cells have density `1/2`.

## Main results

* `Partition.ae_exists_density`: for `ℋ^{n-1}`-a.e. `x ∈ Ω`, every cell has density `0`, `1/2`
  or `1`.
* `Partition.ae_card_mem_essentialBoundary`: for `ℋ^{n-1}`-a.e. `x ∈ Ω`, `x` lies in `∂ᵉsᵢ` for
  either zero or exactly two indices `i`.
* `Partition.ae_existsUnique_mem_essentialBoundary_ne`: for a.e. `x ∈ Ω ∩ ∂ᵉsᵢ`, there is exactly
  one other `j ≠ i` with `x ∈ ∂ᵉsⱼ` (the interface of `sᵢ`).
* `Partition.sum_hausdorffN_eq_two_mul`:
  `Σᵢ ℋ^{n-1}(Ω ∩ ∂ᵉsᵢ) = 2 ℋ^{n-1}(Ω ∩ ⋃ᵢ ∂ᵉsᵢ)`.
* `Partition.essentialBoundary_biUnion_ae_eq`: for `S ⊆ ι`,
  `Ω ∩ ∂ᵉ(⋃_{i∈S} sᵢ) = Ω ∩ ⋃_{i∈S, j∉S} (∂ᵉsᵢ ∩ ∂ᵉsⱼ)` up to an `ℋ^{n-1}`-null set.

## Provenance

* Upstream: TauCeti, https://github.com/TauCetiProject/TauCeti
* Path: `TauCeti/Analysis/BoundedVariation/Interface.lean`
* Commit: f98bd9c3c208db35fc8f57a4d28b8c152fb83008
* License: Apache-2.0. Upstream `NOTICE`: none.
* Upstream notice: `Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.`;
  upstream authors: The Tau Ceti contributors.
* Taken: the proof scheme of `ae_existsUnique_mem_reducedBoundary_of_mem_reducedBoundary_biUnion`,
  `ae_notMem_reducedBoundary_of_mem_reducedBoundary_of_mem_reducedBoundary` and
  `reducedBoundary_biUnion_ae_eq` (densities in `{0, 1/2, 1}`, additivity of densities, a
  sum-of-densities count), and the helper `eq_zero_of_sum_eq_one_of_eq_half`.
* Changed: everything is restated for this library's `HasDensity` (real valued),
  `essentialBoundary`, `HasLocallyFinitePerimeter` and `hausdorffN`, and for `Rn n` with Lebesgue
  measure; the statements are about the essential boundary (not the reduced boundary) because the
  density characterization `d = 1/2 ↔ x ∈ ∂ᵉ` holds at the good points; the counting lemma is new
  (`card_filter_eq_half_eq_zero_or_two`), as are `Partition.sum_hausdorffN_eq_two_mul` and the
  interface statement for general `S` in terms of `∂ᵉ`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal

@[expose] public section

namespace GMTFoundations

variable {n : ℕ}

/-- **Density `1/2` at reduced-boundary points** (EG Lemma 5.5 (i), the blow-up step). -/
theorem hasDensity_half_of_mem_reducedBoundary (hn : 2 ≤ n) {Ω E : Set (Rn n)} (hΩ : IsOpen Ω)
    (hE : MeasurableSet E) {x : Rn n} (hx : x ∈ reducedBoundary Ω E) : HasDensity E x (1 / 2) := by
  obtain ⟨hxΩ, μ, ν, h, hpos, v, hv, hlim⟩ := hx
  have hv0 : v ≠ 0 := fun h0 => by rw [h0, norm_zero] at hv; exact zero_ne_one hv
  exact hasDensity_half_of_hasDensity_symmDiff hv0
    (hasDensity_symmDiff_halfSpace hn hΩ hE h hxΩ hpos hv hlim)

/-- **Densities of a set of locally finite perimeter.** For `ℋ^{n-1}`-a.e. `x ∈ Ω` a measurable
`E` of locally finite perimeter in `Ω` has density `0`, `1/2` or `1` at `x`, and density `1/2`
exactly when `x ∈ ∂ᵉE`. -/
theorem ae_hasDensity_zero_or_half_or_one (hn : 2 ≤ n) {Ω E : Set (Rn n)} (hΩ : IsOpen Ω)
    (hE : MeasurableSet E) (hP : HasLocallyFinitePerimeter Ω E) :
    ∀ᵐ x ∂hausdorffN n (n - 1), x ∈ Ω →
      HasDensity E x 0 ∨ HasDensity E x (1 / 2) ∨ HasDensity E x 1 := by
  obtain ⟨μ, ν, h⟩ := hP
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    (h.hausdorffN_essentialBoundary_diff_reducedBoundary hn hΩ hE)] with x hx hxΩ
  by_cases hxb : x ∈ essentialBoundary E
  · by_cases hxr : x ∈ reducedBoundary Ω E
    · exact Or.inr (Or.inl (hasDensity_half_of_mem_reducedBoundary hn hΩ hE hxr))
    · exact (hx ⟨⟨hxΩ, hxb⟩, hxr⟩).elim
  · rcases notMem_essentialBoundary_iff.1 hxb with h0 | h1
    exacts [Or.inl h0, Or.inr (Or.inr h1)]

namespace Partition

/-! ### Counting -/

/-- If values in `{0, 1/2, 1}` over a finite type add up to `1`, then either none or exactly two
of them are `1/2` (the others being `0`, or one of them being `1` and the others `0`). -/
theorem card_filter_eq_half_eq_zero_or_two {ι : Type*} [Fintype ι] {d : ι → ℝ}
    (h3 : ∀ i, d i = 0 ∨ d i = 1 / 2 ∨ d i = 1) (hsum : ∑ i, d i = 1) :
    (Finset.univ.filter fun i => d i = 1 / 2).card = 0 ∨
      (Finset.univ.filter fun i => d i = 1 / 2).card = 2 := by
  classical
  have key : ∀ i, d i =
      (if d i = 1 then (1 : ℝ) else 0) + 1 / 2 * (if d i = 1 / 2 then 1 else 0) := by
    intro i
    rcases h3 i with h | h | h <;> simp [h]
  have h1 : ∑ i, d i = ((Finset.univ.filter fun i => d i = 1).card : ℝ) +
      1 / 2 * (Finset.univ.filter fun i => d i = 1 / 2).card := by
    calc ∑ i, d i = ∑ i, ((if d i = 1 then (1 : ℝ) else 0) +
          1 / 2 * (if d i = 1 / 2 then 1 else 0)) := Finset.sum_congr rfl fun i _ => key i
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_boole]
  rw [h1] at hsum
  have h2 : 2 * (Finset.univ.filter fun i => d i = 1).card +
      (Finset.univ.filter fun i => d i = 1 / 2).card = 2 := by
    have : (2 : ℝ) * (Finset.univ.filter fun i => d i = 1).card +
        (Finset.univ.filter fun i => d i = 1 / 2).card = 2 := by linarith
    exact_mod_cast this
  omega

/-! ### Partitions up to null sets -/

/-- A finite partition of the open set `Ω` up to null sets: pairwise a.e. disjoint measurable cells
`s i` covering `Ω` a.e. -/
structure IsAEPartition {ι : Type*} (Ω : Set (Rn n)) (s : ι → Set (Rn n)) : Prop where
  /-- `Ω` is open. -/
  isOpen : IsOpen Ω
  /-- The cells are measurable. -/
  measurableSet : ∀ i, MeasurableSet (s i)
  /-- The cells are pairwise a.e. disjoint. -/
  aedisjoint : ∀ i j, i ≠ j → AEDisjoint volume (s i) (s j)
  /-- The cells cover `Ω` a.e. -/
  ae_cover : volume (Ω \ ⋃ i, s i) = 0

section Pointwise

variable {ι : Type*} {s : ι → Set (Rn n)} {Ω : Set (Rn n)}

/-- At a point of `Ω`, the densities of the cells (if they exist) add up to `1`. -/
theorem IsAEPartition.sum_eq_one [Fintype ι] (hp : IsAEPartition Ω s) {x : Rn n} (hx : x ∈ Ω)
    {d : ι → ℝ} (hd : ∀ i, HasDensity (s i) x (d i)) : ∑ i, d i = 1 := by
  have h := HasDensity.biUnion_finset (s := Finset.univ) (E := s) (fun i _ => hd i)
    (fun i _ j _ hij => hp.aedisjoint i j hij) fun i _ => (hp.measurableSet i).nullMeasurableSet
  simp only [Finset.mem_univ, iUnion_true] at h
  exact h.unique (hasDensity_one_of_volume_diff_eq_zero hp.isOpen hp.ae_cover hx)

/-- A set with a density `d ∈ {0, 1/2, 1}` at `x` has `x` in its essential boundary iff
`d = 1/2`. -/
theorem mem_essentialBoundary_iff_eq_half {E : Set (Rn n)} {x : Rn n} {d : ℝ}
    (hd : HasDensity E x d) (h3 : d = 0 ∨ d = 1 / 2 ∨ d = 1) :
    x ∈ essentialBoundary E ↔ d = 1 / 2 := by
  constructor
  · intro hx
    rcases h3 with rfl | h | rfl
    · exact (hx.1 hd).elim
    · exact h
    · exact (hx.2 hd).elim
  · rintro rfl
    exact mem_essentialBoundary_of_hasDensity_half hd

/-- If `Σ_{i∈T} dᵢ ∈ (0, 1)` with all `dᵢ ∈ {0, 1/2, 1}`, some `dᵢ` is `1/2`. -/
theorem exists_eq_half_of_sum_ne {T : Finset ι} {d : ι → ℝ}
    (h3 : ∀ i, d i = 0 ∨ d i = 1 / 2 ∨ d i = 1) (h0 : ∑ i ∈ T, d i ≠ 0)
    (h1 : ∑ i ∈ T, d i ≠ 1) (hle : ∑ i ∈ T, d i ≤ 1) : ∃ i ∈ T, d i = 1 / 2 := by
  by_contra! h
  have h01 : ∀ i ∈ T, d i = 0 ∨ d i = 1 := fun i hi =>
    (h3 i).elim Or.inl fun h' => h'.elim (fun h'' => (h i hi h'').elim) Or.inr
  by_cases hall : ∀ i ∈ T, d i = 0
  · exact h0 (Finset.sum_eq_zero hall)
  simp only [not_forall] at hall
  obtain ⟨i, hi, hdi⟩ := hall
  have hd1 : d i = 1 := (h01 i hi).resolve_left hdi
  have hnn : ∀ k ∈ T, 0 ≤ d k := fun k _ => (h3 k).elim (fun h => h.ge)
    fun h => by rcases h with h | h <;> rw [h] <;> norm_num
  have := Finset.single_le_sum hnn hi
  exact h1 (le_antisymm hle (hd1 ▸ this))

/-- **Interfaces at a point.** At a point `x ∈ Ω` where the cells have densities `dᵢ ∈ {0, 1/2, 1}`,
`x ∈ ∂ᵉ ⋃_{i∈S} sᵢ` iff some `i ∈ S` and some `j ∉ S` have density `1/2`. -/
theorem IsAEPartition.mem_essentialBoundary_biUnion_iff [Fintype ι] [DecidableEq ι]
    (hp : IsAEPartition Ω s)
    {x : Rn n} (hx : x ∈ Ω) {d : ι → ℝ} (hd : ∀ i, HasDensity (s i) x (d i))
    (h3 : ∀ i, d i = 0 ∨ d i = 1 / 2 ∨ d i = 1) (S : Finset ι) :
    x ∈ essentialBoundary (⋃ i ∈ S, s i) ↔ ∃ i ∈ S, ∃ j ∈ Sᶜ, d i = 1 / 2 ∧ d j = 1 / 2 := by
  have hnn : ∀ k, 0 ≤ d k := fun k => (h3 k).elim (fun h => h.ge)
    fun h => by rcases h with h | h <;> rw [h] <;> norm_num
  have hsum : ∑ i ∈ S, d i + ∑ i ∈ Sᶜ, d i = 1 := by
    rw [Finset.sum_add_sum_compl]; exact hp.sum_eq_one hx hd
  have hSnn : 0 ≤ ∑ i ∈ S, d i := Finset.sum_nonneg fun k _ => hnn k
  have hScnn : 0 ≤ ∑ i ∈ Sᶜ, d i := Finset.sum_nonneg fun k _ => hnn k
  have hdS : HasDensity (⋃ i ∈ S, s i) x (∑ i ∈ S, d i) :=
    HasDensity.biUnion_finset (fun i _ => hd i) (fun i _ j _ hij => hp.aedisjoint i j hij)
      fun i _ => (hp.measurableSet i).nullMeasurableSet
  have hiff : x ∈ essentialBoundary (⋃ i ∈ S, s i) ↔ ∑ i ∈ S, d i ≠ 0 ∧ ∑ i ∈ S, d i ≠ 1 := by
    constructor
    · intro hxb
      refine ⟨fun h0 => hxb.1 (h0 ▸ hdS), fun h1 => hxb.2 (h1 ▸ hdS)⟩
    · rintro ⟨h0, h1⟩
      exact ⟨fun h => h0 (hdS.unique h), fun h => h1 (hdS.unique h)⟩
  rw [hiff]
  constructor
  · rintro ⟨h0, h1⟩
    obtain ⟨i, hi, hdi⟩ := exists_eq_half_of_sum_ne h3 h0 h1 (by linarith)
    obtain ⟨j, hj, hdj⟩ := exists_eq_half_of_sum_ne (T := Sᶜ) h3 (by intro h; apply h1; linarith)
      (by intro h; apply h0; linarith) (by linarith)
    exact ⟨i, hi, j, hj, hdi, hdj⟩
  · rintro ⟨i, hi, j, hj, hdi, hdj⟩
    have h1 : d i ≤ ∑ k ∈ S, d k := Finset.single_le_sum (fun k _ => hnn k) hi
    have h2 : d j ≤ ∑ k ∈ Sᶜ, d k := Finset.single_le_sum (fun k _ => hnn k) hj
    rw [hdi] at h1
    rw [hdj] at h2
    exact ⟨by intro h; linarith, by intro h; linarith⟩

end Pointwise

section Main

variable {ι : Type*} {s : ι → Set (Rn n)} {Ω : Set (Rn n)}

/-- **Densities of the cells of a Caccioppoli partition.** For `ℋ^{n-1}`-a.e. `x ∈ Ω`, every cell
has a density at `x`, equal to `0`, `1/2` or `1`. -/
theorem ae_exists_density [Finite ι] (hn : 2 ≤ n) (hp : IsAEPartition Ω s)
    (hP : ∀ i, HasLocallyFinitePerimeter Ω (s i)) :
    ∀ᵐ x ∂hausdorffN n (n - 1), x ∈ Ω →
      ∀ i, ∃ d : ℝ, HasDensity (s i) x d ∧ (d = 0 ∨ d = 1 / 2 ∨ d = 1) := by
  have h := ae_all_iff.2 fun i => ae_hasDensity_zero_or_half_or_one hn hp.isOpen
    (hp.measurableSet i) (hP i)
  filter_upwards [h] with x hx hxΩ i
  rcases hx i hxΩ with h0 | h1 | h1
  · exact ⟨0, h0, Or.inl rfl⟩
  · exact ⟨1 / 2, h1, Or.inr (Or.inl rfl)⟩
  · exact ⟨1, h1, Or.inr (Or.inr rfl)⟩

open scoped Classical in
/-- **AFP Ch. 4, finite case.** For `ℋ^{n-1}`-a.e. `x ∈ Ω`, `x` lies in `∂ᵉsᵢ` for either
zero or exactly two indices `i`. -/
theorem ae_card_mem_essentialBoundary [Fintype ι] (hn : 2 ≤ n) (hp : IsAEPartition Ω s)
    (hP : ∀ i, HasLocallyFinitePerimeter Ω (s i)) :
    ∀ᵐ x ∂hausdorffN n (n - 1), x ∈ Ω →
      (Finset.univ.filter fun i => x ∈ essentialBoundary (s i)).card = 0 ∨
        (Finset.univ.filter fun i => x ∈ essentialBoundary (s i)).card = 2 := by
  classical
  filter_upwards [ae_exists_density hn hp hP] with x hx hxΩ
  choose d hd h3 using hx hxΩ
  have : (Finset.univ.filter fun i => x ∈ essentialBoundary (s i)) =
      Finset.univ.filter fun i => d i = 1 / 2 :=
    Finset.filter_congr fun i _ => mem_essentialBoundary_iff_eq_half (hd i) (h3 i)
  rw [this]
  exact card_filter_eq_half_eq_zero_or_two h3 (hp.sum_eq_one hxΩ hd)

/-- **Interfaces.** For `ℋ^{n-1}`-a.e. `x ∈ Ω`, if `x ∈ ∂ᵉsᵢ` then there is exactly one other cell
`sⱼ`, `j ≠ i`, with `x ∈ ∂ᵉsⱼ`. -/
theorem ae_existsUnique_mem_essentialBoundary_ne [Finite ι] (hn : 2 ≤ n) (hp : IsAEPartition Ω s)
    (hP : ∀ i, HasLocallyFinitePerimeter Ω (s i)) :
    ∀ᵐ x ∂hausdorffN n (n - 1), x ∈ Ω → ∀ i, x ∈ essentialBoundary (s i) →
      ∃! j, j ≠ i ∧ x ∈ essentialBoundary (s j) := by
  classical
  have := Fintype.ofFinite ι
  filter_upwards [ae_card_mem_essentialBoundary hn hp hP] with x hx hxΩ i hi
  rcases hx hxΩ with h0 | h2
  · rw [Finset.card_eq_zero] at h0
    exact absurd (h0 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩) (Finset.notMem_empty i)
  · obtain ⟨a, b, hab, hE⟩ := Finset.card_eq_two.1 h2
    have hmem : ∀ j, x ∈ essentialBoundary (s j) ↔ j = a ∨ j = b := fun j => by
      have := Finset.ext_iff.1 hE j
      simpa using this
    rcases (hmem i).1 hi with rfl | rfl
    · exact ⟨b, ⟨hab.symm, (hmem b).2 (Or.inr rfl)⟩, fun j ⟨hj, hjx⟩ =>
        ((hmem j).1 hjx).resolve_left hj⟩
    · exact ⟨a, ⟨hab, (hmem a).2 (Or.inl rfl)⟩, fun j ⟨hj, hjx⟩ =>
        ((hmem j).1 hjx).resolve_right hj⟩

/-- **AFP Ch. 4, finite case.** `Σᵢ ℋ^{n-1}(Ω ∩ ∂ᵉsᵢ) = 2 ℋ^{n-1}(Ω ∩ ⋃ᵢ ∂ᵉsᵢ)`: every
interface point is counted exactly twice. -/
theorem sum_hausdorffN_eq_two_mul [Fintype ι] (hn : 2 ≤ n) (hp : IsAEPartition Ω s)
    (hP : ∀ i, HasLocallyFinitePerimeter Ω (s i)) :
    ∑ i, hausdorffN n (n - 1) (Ω ∩ essentialBoundary (s i)) =
      2 * hausdorffN n (n - 1) (Ω ∩ ⋃ i, essentialBoundary (s i)) := by
  classical
  set μ := (hausdorffN n (n - 1)).restrict Ω with hμ
  have hres : ∀ B, MeasurableSet B → hausdorffN n (n - 1) (Ω ∩ B) = μ B := fun B hB => by
    rw [hμ, Measure.restrict_apply hB, inter_comm]
  have hmeas : ∀ i, MeasurableSet (essentialBoundary (s i)) := fun i =>
    measurableSet_essentialBoundary _
  have hmU : MeasurableSet (⋃ i, essentialBoundary (s i)) := MeasurableSet.iUnion hmeas
  rw [hres _ hmU]
  simp only [hres _ (hmeas _)]
  have hae : ∀ᵐ x ∂μ, ∑ i, (essentialBoundary (s i)).indicator (1 : Rn n → ℝ≥0∞) x =
      2 * (⋃ i, essentialBoundary (s i)).indicator (1 : Rn n → ℝ≥0∞) x := by
    rw [hμ, ae_restrict_iff' hp.isOpen.measurableSet]
    filter_upwards [ae_card_mem_essentialBoundary hn hp hP] with x hx hxΩ
    have hsum : ∑ i, (essentialBoundary (s i)).indicator (1 : Rn n → ℝ≥0∞) x =
        ((Finset.univ.filter fun i => x ∈ essentialBoundary (s i)).card : ℝ≥0∞) := by
      rw [← Finset.sum_boole]
      exact Finset.sum_congr rfl fun i _ => by by_cases h : x ∈ essentialBoundary (s i) <;> simp [h]
    rw [hsum]
    rcases hx hxΩ with h0 | h2
    · have hx0 : x ∉ ⋃ i, essentialBoundary (s i) := by
        intro hxU
        obtain ⟨i, hi⟩ := mem_iUnion.1 hxU
        rw [Finset.card_eq_zero] at h0
        exact Finset.notMem_empty i (h0 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
      rw [h0, indicator_of_notMem hx0]
      simp
    · have hxU : x ∈ ⋃ i, essentialBoundary (s i) := by
        obtain ⟨a, b, hab, hE⟩ := Finset.card_eq_two.1 h2
        have : a ∈ Finset.univ.filter fun i => x ∈ essentialBoundary (s i) := by
          rw [hE]; simp
        exact mem_iUnion.2 ⟨a, (Finset.mem_filter.1 this).2⟩
      rw [h2, indicator_of_mem hxU]
      simp
  calc ∑ i, μ (essentialBoundary (s i))
      = ∑ i, ∫⁻ x, (essentialBoundary (s i)).indicator (1 : Rn n → ℝ≥0∞) x ∂μ :=
        Finset.sum_congr rfl fun i _ => (lintegral_indicator_one (hmeas i)).symm
    _ = ∫⁻ x, ∑ i, (essentialBoundary (s i)).indicator (1 : Rn n → ℝ≥0∞) x ∂μ :=
        (lintegral_finsetSum _ fun i _ =>
          (measurable_one.indicator (hmeas i))).symm
    _ = ∫⁻ x, 2 * (⋃ i, essentialBoundary (s i)).indicator (1 : Rn n → ℝ≥0∞) x ∂μ :=
        lintegral_congr_ae hae
    _ = 2 * μ (⋃ i, essentialBoundary (s i)) := by
        rw [lintegral_const_mul _ (measurable_one.indicator hmU), lintegral_indicator_one hmU]

/-- **AFP Ch. 4, finite case.** For `S ⊆ ι`,
`Ω ∩ ∂ᵉ(⋃_{i∈S} sᵢ) = Ω ∩ ⋃_{i∈S, j∉S} (∂ᵉsᵢ ∩ ∂ᵉsⱼ)` up to an `ℋ^{n-1}`-null set. -/
theorem essentialBoundary_biUnion_ae_eq [Fintype ι] [DecidableEq ι] (hn : 2 ≤ n)
    (hp : IsAEPartition Ω s)
    (hP : ∀ i, HasLocallyFinitePerimeter Ω (s i)) (S : Finset ι) :
    (Ω ∩ essentialBoundary (⋃ i ∈ S, s i) : Set (Rn n)) =ᵐ[hausdorffN n (n - 1)]
      (Ω ∩ ⋃ i ∈ S, ⋃ j ∈ Sᶜ, (essentialBoundary (s i) ∩ essentialBoundary (s j)) :
        Set (Rn n)) := by
  rw [Filter.eventuallyEqSet_iff]
  filter_upwards [ae_exists_density hn hp hP] with x hx
  by_cases hxΩ : x ∈ Ω
  · choose d hd h3 using hx hxΩ
    simp only [mem_inter_iff, hxΩ, true_and, mem_iUnion, exists_prop,
      hp.mem_essentialBoundary_biUnion_iff hxΩ hd h3 S,
      mem_essentialBoundary_iff_eq_half (hd _) (h3 _)]
  · simp [hxΩ]

end Main

end Partition

end GMTFoundations
