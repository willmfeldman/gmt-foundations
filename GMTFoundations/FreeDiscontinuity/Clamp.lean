/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The clamp family

`jumpClamp q k t = max (-1) (min 1 (k (t - q)))` for `q : ℚ`, `k : ℕ` is a `k`-Lipschitz ramp
from `-1` to `1` centred at `q`. The countable family `{jumpClamp q k}` separates every pair of
reals at distance exactly `2`: for `b < a` the supremum of `|jumpClamp q k a - jumpClamp q k b|`
over `(q, k)` equals `2`. This is the countable family of test functions in Ambrosio's lower
semicontinuity argument for the jump measure
(`FreeDiscontinuity/Closure/Ambrosio.lean`): combined with the
countable-supremum lemma (`GMTFoundations.lintegral_iSup_le_of_forall_lintegral_le`) it gives
`2 ℋ(B) ≤ 2 λ(B)`.

## Main results

* `GMTFoundations.jumpClamp`: the family.
* `GMTFoundations.lipschitzWith_jumpClamp`, `GMTFoundations.abs_jumpClamp_le_one`: `k`-Lipschitz,
  `|·| ≤ 1`.
* `GMTFoundations.exists_abs_jumpClamp_sub_jumpClamp_eq_two`: for `b < a` some `(q, k)` has
  `|jumpClamp q k a - jumpClamp q k b| = 2`.
* `GMTFoundations.iSup_abs_jumpClamp_sub_jumpClamp`:
  `⨆ (p : ℚ × ℕ), |jumpClamp p.1 p.2 a - jumpClamp p.1 p.2 b| = 2` for `b < a`.
-/

open MeasureTheory

namespace GMTFoundations

@[expose] public section

/-- The clamp `t ↦ max (-1) (min 1 (k (t - q)))`: a `k`-Lipschitz ramp from `-1` to `1` at `q`. -/
noncomputable def jumpClamp (q : ℚ) (k : ℕ) (t : ℝ) : ℝ :=
  max (-1) (min 1 ((k : ℝ) * (t - q)))

lemma jumpClamp_def (q : ℚ) (k : ℕ) (t : ℝ) :
    jumpClamp q k t = max (-1) (min 1 ((k : ℝ) * (t - q))) := rfl

lemma continuous_jumpClamp (q : ℚ) (k : ℕ) : Continuous (jumpClamp q k) := by
  unfold jumpClamp; fun_prop

lemma measurable_jumpClamp (q : ℚ) (k : ℕ) : Measurable (jumpClamp q k) :=
  (continuous_jumpClamp q k).measurable

lemma neg_one_le_jumpClamp (q : ℚ) (k : ℕ) (t : ℝ) : -1 ≤ jumpClamp q k t := le_max_left _ _

lemma jumpClamp_le_one (q : ℚ) (k : ℕ) (t : ℝ) : jumpClamp q k t ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

lemma abs_jumpClamp_le_one (q : ℚ) (k : ℕ) (t : ℝ) : |jumpClamp q k t| ≤ 1 :=
  abs_le.2 ⟨neg_one_le_jumpClamp q k t, jumpClamp_le_one q k t⟩

/-- Each jumpClamp is `k`-Lipschitz. -/
lemma lipschitzWith_jumpClamp (q : ℚ) (k : ℕ) : LipschitzWith k (jumpClamp q k) := by
  have h1 : LipschitzWith 1 (fun x : ℝ => max (-1) (min 1 x)) :=
    (LipschitzWith.id.const_min 1).const_max (-1)
  have h2 : LipschitzWith k (fun t : ℝ => (k : ℝ) * (t - q)) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
    simp
  have h3 := h1.comp h2
  rw [one_mul] at h3
  exact h3

/-- Away from the ramp the jumpClamp is `1`. -/
lemma jumpClamp_eq_one {q : ℚ} {k : ℕ} {t : ℝ} (h : 1 ≤ (k : ℝ) * (t - q)) :
    jumpClamp q k t = 1 := by
  rw [jumpClamp_def, min_eq_left h]
  exact max_eq_right (by norm_num)

/-- Away from the ramp the jumpClamp is `-1`. -/
lemma jumpClamp_eq_neg_one {q : ℚ} {k : ℕ} {t : ℝ} (h : (k : ℝ) * (t - q) ≤ -1) :
    jumpClamp q k t = -1 := by
  rw [jumpClamp_def, min_eq_right (h.trans (by norm_num))]
  exact max_eq_left h

lemma abs_jumpClamp_sub_jumpClamp_le_two (q : ℚ) (k : ℕ) (a b : ℝ) :
    |jumpClamp q k a - jumpClamp q k b| ≤ 2 := by
  have h1 := abs_le.1 (abs_jumpClamp_le_one q k a)
  have h2 := abs_le.1 (abs_jumpClamp_le_one q k b)
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- For `b < a` some jumpClamp separates `a` and `b` by exactly `2`. -/
lemma exists_abs_jumpClamp_sub_jumpClamp_eq_two {a b : ℝ} (hab : b < a) :
    ∃ (q : ℚ) (k : ℕ), |jumpClamp q k a - jumpClamp q k b| = 2 := by
  obtain ⟨q, hbq, hqa⟩ := exists_rat_btwn hab
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / min ((a : ℝ) - q) (q - b))
  have hpos : 0 < min ((a : ℝ) - q) (q - b) := lt_min (by linarith) (by linarith)
  have hk' : 1 ≤ (k : ℝ) * min ((a : ℝ) - q) (q - b) := by
    rw [div_le_iff₀ hpos] at hk
    exact hk
  refine ⟨q, k, ?_⟩
  have ha : 1 ≤ (k : ℝ) * (a - q) :=
    hk'.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg k))
  have hb : (k : ℝ) * (b - q) ≤ -1 := by
    have : 1 ≤ (k : ℝ) * (q - b) :=
      hk'.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg k))
    linarith
  rw [jumpClamp_eq_one ha, jumpClamp_eq_neg_one hb]
  norm_num

/-- The supremum over the clamp family of the jump `|jumpClamp q k a - jumpClamp q k b|` is `2`
whenever `b < a`. -/
lemma iSup_abs_jumpClamp_sub_jumpClamp {a b : ℝ} (hab : b < a) :
    ⨆ p : ℚ × ℕ, |jumpClamp p.1 p.2 a - jumpClamp p.1 p.2 b| = 2 := by
  have hbdd : BddAbove (Set.range fun p : ℚ × ℕ =>
      |jumpClamp p.1 p.2 a - jumpClamp p.1 p.2 b|) :=
    ⟨2, by rintro _ ⟨p, rfl⟩; exact abs_jumpClamp_sub_jumpClamp_le_two _ _ _ _⟩
  refine le_antisymm (ciSup_le fun p => abs_jumpClamp_sub_jumpClamp_le_two _ _ _ _) ?_
  obtain ⟨q, k, hqk⟩ := exists_abs_jumpClamp_sub_jumpClamp_eq_two hab
  exact hqk.symm.le.trans (le_ciSup hbdd (q, k))

end

end GMTFoundations
