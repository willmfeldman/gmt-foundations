/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Limits along the hyperfilter on `ℕ`

Tools for taking limits of `ℝ≥0∞`-valued sequences along the non-principal ultrafilter
`Filter.hyperfilter ℕ`, and for turning countably many such limits into ordinary limits along
one subsequence. They replace nested subsequences and diagonal arguments in the construction of
bubble decompositions (`GMTFoundations.Measure.ConcentrationCompactness`).

Every sequence in the compact space `ℝ≥0∞` has a limit along the hyperfilter, and every
predicate on `ℕ` either holds or fails eventually along it. So a recursive construction can keep
all its data indexed by the original `n`, and a single extraction at the end recovers ordinary
limits.

## Main results

* `GMTFoundations.ulim`: the limit of `x : ℕ → ℝ≥0∞` along `hyperfilter ℕ`;
  `GMTFoundations.tendsto_ulim`: `x` tends to `ulim x` along `hyperfilter ℕ`.
* `GMTFoundations.ulim_eq`, `GMTFoundations.ulim_mono`, `GMTFoundations.ulim_le`,
  `GMTFoundations.le_ulim`: basic properties.
* `GMTFoundations.hyperfilter_eventually_or_not`: the ultrafilter dichotomy.
* `GMTFoundations.exists_strictMono_tendsto_of_ultrafilter`: for countably many countably
  generated filters above an ultrafilter finer than `atTop`, one strictly monotone `φ` tends to
  all of them.
* `GMTFoundations.exists_tendsto_diag_of_tendsto`: the diagonal radius lemma. If the monotone
  sequences `y n` converge pointwise along the hyperfilter to `ν`, some `ρ n → ∞` has
  `y n (ρ n) → ⨆ R, ν R`.
-/

open Filter Topology
open scoped ENNReal

@[expose] public noncomputable section

namespace GMTFoundations

/-- Every sequence eventually exceeds `N` along the hyperfilter (U0). -/
theorem hyperfilter_eventually_ge (N : ℕ) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), N ≤ n :=
  Nat.hyperfilter_le_atTop (eventually_ge_atTop N)

/-- The limit of an `ℝ≥0∞`-valued sequence along the hyperfilter on `ℕ`. -/
def ulim (x : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  limUnder (hyperfilter ℕ : Filter ℕ) x

/-- Every `ℝ≥0∞`-valued sequence converges to its `ulim` along the hyperfilter (U1). -/
theorem tendsto_ulim (x : ℕ → ℝ≥0∞) :
    Tendsto x (hyperfilter ℕ : Filter ℕ) (𝓝 (ulim x)) :=
  tendsto_nhds_limUnder ⟨(Ultrafilter.map x (hyperfilter ℕ)).lim, by
    simpa [Ultrafilter.coe_map, Tendsto] using
      Ultrafilter.le_nhds_lim (Ultrafilter.map x (hyperfilter ℕ))⟩

/-- The hyperfilter limit is the limit (U2). -/
theorem ulim_eq {x : ℕ → ℝ≥0∞} {L : ℝ≥0∞} (h : Tendsto x (hyperfilter ℕ : Filter ℕ) (𝓝 L)) :
    ulim x = L :=
  tendsto_nhds_unique (tendsto_ulim x) h

/-- Monotonicity of the hyperfilter limit (U2). -/
theorem ulim_mono {x y : ℕ → ℝ≥0∞} (h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n ≤ y n) :
    ulim x ≤ ulim y :=
  le_of_tendsto_of_tendsto (tendsto_ulim x) (tendsto_ulim y) h

/-- An eventual upper bound bounds the hyperfilter limit (U2). -/
theorem ulim_le {x : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), x n ≤ c) :
    ulim x ≤ c :=
  le_of_tendsto (tendsto_ulim x) h

/-- An eventual lower bound bounds the hyperfilter limit (U2). -/
theorem le_ulim {x : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), c ≤ x n) :
    c ≤ ulim x :=
  ge_of_tendsto (tendsto_ulim x) h

/-- The ultrafilter dichotomy (U3): a predicate holds eventually or fails eventually. -/
theorem hyperfilter_eventually_or_not (p : ℕ → Prop) :
    (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), p n) ∨ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ¬ p n := by
  by_cases h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), p n
  · exact Or.inl h
  · exact Or.inr (Ultrafilter.eventually_not.2 h)

/-- **Extraction** (U4). If an ultrafilter `U` on `ℕ` is finer than `atTop` and than each of
countably many countably generated filters `F i`, then one strictly monotone `φ` tends to every
`F i`. -/
theorem exists_strictMono_tendsto_of_ultrafilter (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    {ι : Type*} [Countable ι] (F : ι → Filter ℕ) (hF : ∀ i, (F i).IsCountablyGenerated)
    (hUF : ∀ i, (U : Filter ℕ) ≤ F i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, Tendsto φ atTop (F i) := by
  have := hF
  let G : Filter ℕ := atTop ⊓ ⨅ i, F i
  have hUG : (U : Filter ℕ) ≤ G := le_inf hU (le_iInf hUF)
  have : G.NeBot := neBot_of_le hUG
  obtain ⟨x, hx⟩ := G.exists_seq_tendsto
  obtain ⟨φ, hφ, hxφ⟩ := strictMono_subseq_of_tendsto_atTop (hx.mono_right inf_le_left)
  exact ⟨x ∘ φ, hxφ, fun i =>
    (hx.comp hφ.tendsto_atTop).mono_right (inf_le_right.trans (iInf_le _ i))⟩

/-- **Diagonal radius** (U5). Let `y n : ℕ → ℝ≥0∞` be monotone for every `n`, with
`y n R → ν R` along the hyperfilter for every `R`, and `⨆ R, ν R ≠ ∞`. Then some `ρ` tends to
infinity along the hyperfilter with `y n (ρ n) → ⨆ R, ν R`. -/
theorem exists_tendsto_diag_of_tendsto {y : ℕ → ℕ → ℝ≥0∞} (hy : ∀ n, Monotone (y n))
    {ν : ℕ → ℝ≥0∞} (hν : ∀ R, Tendsto (fun n => y n R) (hyperfilter ℕ : Filter ℕ) (𝓝 (ν R)))
    (hlam : ⨆ R, ν R ≠ ∞) :
    ∃ ρ : ℕ → ℕ, Tendsto ρ (hyperfilter ℕ : Filter ℕ) atTop ∧
      Tendsto (fun n => y n (ρ n)) (hyperfilter ℕ : Filter ℕ) (𝓝 (⨆ R, ν R)) := by
  classical
  set U : Filter ℕ := (hyperfilter ℕ : Filter ℕ)
  set lam := ⨆ R, ν R
  let E : ℕ → Set ℕ := fun k => {n | k ≤ n ∧ ∀ R ≤ k, y n R < lam + ((k : ℝ≥0∞) + 1)⁻¹}
  have hE : ∀ k, E k ∈ U := by
    intro k
    have hpos : lam < lam + ((k : ℝ≥0∞) + 1)⁻¹ :=
      ENNReal.lt_add_right hlam (ENNReal.inv_ne_zero.2 (by simp))
    have hR : ∀ R ∈ Finset.range (k + 1), ∀ᶠ n in U, y n R < lam + ((k : ℝ≥0∞) + 1)⁻¹ :=
      fun R _ => (hν R).eventually_lt_const ((le_iSup ν R).trans_lt hpos)
    have hall := (Filter.eventually_all_finset _).2 hR
    filter_upwards [hyperfilter_eventually_ge k, hall] with n hn h
    exact ⟨hn, fun R hRk => h R (Finset.mem_range.2 (Nat.lt_succ_of_le hRk))⟩
  let P : ℕ → ℕ → Prop := fun n k => ∀ i ≤ k, n ∈ E i
  have hP : ∀ K, ∀ᶠ n in U, P n K := by
    intro K
    have : ∀ i ∈ Finset.range (K + 1), ∀ᶠ n in U, n ∈ E i := fun i _ => hE i
    filter_upwards [(Filter.eventually_all_finset _).2 this] with n hn i hi
    exact hn i (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  let ρ : ℕ → ℕ := fun n => Nat.findGreatest (P n) n
  have hρ : Tendsto ρ U atTop := by
    refine tendsto_atTop.2 fun K => ?_
    filter_upwards [hP K] with n hn
    exact Nat.le_findGreatest (hn K le_rfl).1 hn
  refine ⟨ρ, hρ, tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
  · obtain ⟨K, hK⟩ := lt_iSup_iff.1 hc
    filter_upwards [(hν K).eventually_const_lt hK, tendsto_atTop.1 hρ K] with n h1 h2
    exact h1.trans_le (hy n h2)
  · have hne : c - lam ≠ 0 := (tsub_pos_of_lt hc).ne'
    obtain ⟨k₀, hk₀⟩ := ENNReal.exists_inv_nat_lt hne
    have hk₀' : lam + ((k₀ : ℝ≥0∞) + 1)⁻¹ < c := by
      have : ((k₀ : ℝ≥0∞) + 1)⁻¹ ≤ (k₀ : ℝ≥0∞)⁻¹ :=
        ENNReal.inv_le_inv.2 le_self_add
      exact lt_tsub_iff_left.1 (this.trans_lt hk₀)
    filter_upwards [hP 0, tendsto_atTop.1 hρ k₀] with n h0 hk
    have hspec : P n (ρ n) := Nat.findGreatest_spec (Nat.zero_le n) h0
    have hmem := (hspec (ρ n) le_rfl).2 (ρ n) le_rfl
    refine hmem.trans (lt_of_le_of_lt ?_ hk₀')
    gcongr

end GMTFoundations
