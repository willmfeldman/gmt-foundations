/-
Copyright (c) 2026 William M. Feldman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William M. Feldman
-/
module

public import GMTFoundations.Defs.GMT
public import GMTFoundations.Defs.BV
public import GMTFoundations.Defs.Sobolev
public import Mathlib.Data.EReal.Basic

/-!
# Free-discontinuity vocabulary: approximate limits, jump sets, SBV, GSBV

Functions `u : ℝⁿ → ℝ` with jumps, in the measure-theoretic sense of Federer and of
Ambrosio–Fusco–Pallara (AFP; full references below). Values of `u` outside the open set of
interest never matter: every notion below depends only on the Lebesgue class of `u` near the
points considered.

* `apLimsup u x`, `apLiminf u x`: the approximate upper and lower limits `u^∨(x)`, `u^∧(x)`
  (`EReal`-valued; AFP Ch. 4, Federer 2.9.12).
* `apLimsupWithin A u x`, `apLiminfWithin A u x`: the same limits computed on `A` only (at a
  reduced-boundary point of `A`, the one-sided limits from inside `A`).
* `jumpSet u = S_u = {u^∧ < u^∨}`: the approximate discontinuity set (see the conventions below).
* `IsApproxJumpPoint u x a b ν`: `u → a` on `{⟪y - x, ν⟫ > 0}` and `u → b` on the other side,
  in density (AFP Ch. 3).
* `HasApproxGrad u x g`, `apGrad u x`: approximate differentiability in density form
  (Federer 3.1.2).
* `truncate k u = max (-k) (min u k)`.
* `varOuter U v B`: the outer total variation of `v` on an arbitrary set `B ⊆ U`.
* `MemBV U v`, `IsSBV U v`, `IsSBVLoc U v`, `IsGSBV U u`, `IsGSBVp U p u`: the function classes;
  `jumpSetVec`, `IsGSBVpVec`, `energyVec` for vector-valued maps.
* `MemW1p U p u G`: `u ∈ W^{1,p}(U)` with weak gradient `G`.
* `TendstoWeakLp p U g g₀`: weak `Lᵖ(U)` convergence.

## Conventions and comparison with AFP

* **Jump set.** The jump set is Federer's approximate discontinuity set `S_u`, not AFP's set
  `J_u` of approximate jump points. For `GSBV` functions the two differ by an `ℋ^{n-1}`-null set
  (AFP Ch. 4), so every `ℋ^{n-1}` measure of a jump set is the same for both.
* **Vector-valued maps.** Vector-valued `GSBV^p` is defined componentwise with `S_u = ⋃_i S_{u_i}`
  (Dal Maso–Francfort–Toader, Prop 2.3), and the energy sums the componentwise gradient energies,
  which is equivalent to `∫ |∇u|ᵖ` up to a constant depending on `d` and `p`.
* **SBV.** `IsSBV U v` asks that the outer variation of `v` vanish on Lebesgue-null sets off
  `S_v`. Since `|Dv|` is outer regular and the Cantor part is `D^s v⌊(U \ S_v)`, this is AFP
  Def 4.1 (`D^c v = 0`); the equivalence is proved in `BV/OuterRegular.lean` and
  `FreeDiscontinuity/SBVStructure.lean`.
* **GSBV.** `IsGSBV U u` asks every truncation `T_k u`, `k ∈ ℕ`, to be in `SBV_loc(U)`. AFP
  Def 4.26 tests with `φ(u)` for `φ ∈ C¹` with `φ'` compactly supported; the two agree by the
  Lipschitz chain rule in SBV (`SBVLipschitzCompStatement`), because each such `φ(u)` equals
  `φ(T_k u)` for `k` large.
* **Approximate gradient.** `g` is an approximate gradient of `u` at `x` if for some `c` and
  every `ε > 0` the set `{y | ε‖y - x‖ < |u y - c - ⟪g, y - x⟫|}` has density `0` at `x`.
* **Weak convergence.** Weak `Lᵖ` convergence includes a uniform bound on the norms; for `1 < p < ∞`
  this follows from the other clauses by the uniform boundedness principle.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Oxford University Press, 2000.
* G. Dal Maso, G. A. Francfort, R. Toader, Quasistatic crack growth in nonlinear elasticity,
  Arch. Ration. Mech. Anal. 176 (2005), 165–225.
* H. Federer, *Geometric Measure Theory*, Grundlehren 153, Springer, 1969.
-/

@[expose] public noncomputable section

namespace GMTFoundations

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

variable {n d : ℕ}

section ApproxLimits

/-- The approximate upper limit `u^∨(x) = inf {t | {u > t} has density 0 at x}` (AFP Ch. 4;
Federer 2.9.12). It is `⊤` when no such `t` exists. -/
def apLimsup (u : Rn n → ℝ) (x : Rn n) : EReal :=
  sInf ((fun t : ℝ => (t : EReal)) '' {t | HasDensity {y | t < u y} x 0})

/-- The approximate lower limit `u^∧(x) = sup {t | {u < t} has density 0 at x}`. It is `⊥` when
no such `t` exists. -/
def apLiminf (u : Rn n → ℝ) (x : Rn n) : EReal :=
  sSup ((fun t : ℝ => (t : EReal)) '' {t | HasDensity {y | u y < t} x 0})

/-- The approximate upper limit of `u` computed on `A`: `inf {t | {u > t} ∩ A has density 0 at x}`.
At a point of the reduced boundary of `A` this is the one-sided upper limit from inside `A`. -/
def apLimsupWithin (A : Set (Rn n)) (u : Rn n → ℝ) (x : Rn n) : EReal :=
  sInf ((fun t : ℝ => (t : EReal)) '' {t | HasDensity ({y | t < u y} ∩ A) x 0})

/-- The approximate lower limit of `u` computed on `A`. -/
def apLiminfWithin (A : Set (Rn n)) (u : Rn n → ℝ) (x : Rn n) : EReal :=
  sSup ((fun t : ℝ => (t : EReal)) '' {t | HasDensity ({y | u y < t} ∩ A) x 0})

/-- The approximate discontinuity set `S_u = {x | u^∧(x) < u^∨(x)}` (Federer 2.9.12). AFP state
their results with the set `J_u ⊆ S_u` of approximate jump points; for `GSBV` functions
`ℋ^{n-1}(S_u \ J_u) = 0` (AFP Ch. 4), so `ℋ^{n-1}` measures of the two agree. -/
def jumpSet (u : Rn n → ℝ) : Set (Rn n) :=
  {x | apLiminf u x < apLimsup u x}

/-- `x` is an approximate jump point of `u` with values `a > b` and unit normal `ν` (AFP Ch. 3,
density form): `u → a` in density on `{⟪y - x, ν⟫ > 0}` and `u → b` on `{⟪y - x, ν⟫ < 0}`. -/
def IsApproxJumpPoint (u : Rn n → ℝ) (x : Rn n) (a b : ℝ) (ν : Rn n) : Prop :=
  b < a ∧ ‖ν‖ = 1 ∧ ∀ δ > 0,
    HasDensity ({y | δ < |u y - a|} ∩ {y | 0 < ⟪y - x, ν⟫}) x 0 ∧
      HasDensity ({y | δ < |u y - b|} ∩ {y | ⟪y - x, ν⟫ < 0}) x 0

/-- `g` is an approximate gradient of `u` at `x` (Federer 3.1.2): for some `c` and every
`ε > 0`, the set where `u` leaves the cone `|u y - c - ⟪g, y - x⟫| ≤ ε ‖y - x‖` has density `0`. -/
def HasApproxGrad (u : Rn n → ℝ) (x : Rn n) (g : Rn n) : Prop :=
  ∃ c : ℝ, ∀ ε > 0, HasDensity {y | ε * ‖y - x‖ < |u y - c - ⟪g, y - x⟫|} x 0

open Classical in
/-- The approximate gradient `∇u(x)` when it exists, and `0` otherwise. (It is unique when it
exists; `FreeDiscontinuity/ApproxGrad.lean`.) -/
def apGrad (u : Rn n → ℝ) (x : Rn n) : Rn n :=
  if h : ∃ g, HasApproxGrad u x g then h.choose else 0

end ApproxLimits

section Classes

/-- The truncation `T_k u = max (-k) (min u k)`. -/
def truncate (k : ℝ) (u : Rn n → ℝ) : Rn n → ℝ :=
  fun x => max (-k) (min (u x) k)

/-- The outer total variation of `v` on a set `B ⊆ U`: the infimum of `|Dv|(V)` over open
`V` with `B ⊆ V ⊆ U`. -/
def varOuter (U : Set (Rn n)) (v : Rn n → ℝ) (B : Set (Rn n)) : ℝ≥0∞ :=
  ⨅ (V : Set (Rn n)) (_ : IsOpen V ∧ B ⊆ V ∧ V ⊆ U), totalVariationOn V v

/-- `v ∈ BV(U)`: `v` is integrable on `U` and has finite total variation there. -/
def MemBV (U : Set (Rn n)) (v : Rn n → ℝ) : Prop :=
  IntegrableOn v U ∧ totalVariationOn U v < ∞

/-- `v ∈ SBV(U)` (AFP Ch. 4, in outer-variation form): `v ∈ BV(U)` and `|Dv|` vanishes on every
Lebesgue-null set disjoint from `S_v`. Since `|Dv|` is outer regular and the Cantor part of `Dv` is
`Dˢv⌊(U \ S_v)`, this says `Dᶜv = 0`. -/
def IsSBV (U : Set (Rn n)) (v : Rn n → ℝ) : Prop :=
  MemBV U v ∧ ∀ B ⊆ U \ jumpSet v, volume B = 0 → varOuter U v B = 0

/-- `v ∈ SBV_loc(U)`: `v ∈ SBV(V)` for every open `V ⊂⊂ U`. -/
def IsSBVLoc (U : Set (Rn n)) (v : Rn n → ℝ) : Prop :=
  ∀ V, IsOpen V → CompactlyContained V U → IsSBV V v

/-- `u ∈ GSBV(U)` (AFP Ch. 4, truncation form): `u` is a.e.-measurable on `U` and
every truncation `T_k u`, `k ∈ ℕ`, is in `SBV_loc(U)`. AFP test with `φ(u)` for `φ ∈ C¹` with `φ'`
compactly supported; the two forms agree by the Lipschitz chain rule in SBV. -/
def IsGSBV (U : Set (Rn n)) (u : Rn n → ℝ) : Prop :=
  AEMeasurable u (volume.restrict U) ∧ ∀ k : ℕ, IsSBVLoc U (truncate k u)

/-- `u ∈ GSBV^p(U)`: `u ∈ GSBV(U)`, `∫_U |∇u|ᵖ < ∞` and `ℋ^{n-1}(S_u ∩ U) < ∞`. -/
def IsGSBVp (U : Set (Rn n)) (p : ℝ) (u : Rn n → ℝ) : Prop :=
  IsGSBV U u ∧ ∫⁻ x in U, ‖apGrad u x‖ₑ ^ p < ∞ ∧ hausdorffN n (n - 1) (jumpSet u ∩ U) < ∞

/-- The jump set of a vector-valued map: the union of the jump sets of its components
(a vector-valued map has an approximate limit at `x` iff every component does). -/
def jumpSetVec (u : Rn n → (Fin d → ℝ)) : Set (Rn n) :=
  ⋃ i, jumpSet (fun x => u x i)

/-- `u ∈ GSBV^p(U; ℝᵈ)`, componentwise (Dal Maso–Francfort–Toader, Prop 2.3). -/
def IsGSBVpVec (U : Set (Rn n)) (p : ℝ) (u : Rn n → (Fin d → ℝ)) : Prop :=
  ∀ i, IsGSBVp U p (fun x => u x i)

/-- The energy `Σ_i ∫_U |∇u_i|ᵖ + ℋ^{n-1}(S_u ∩ U)` of a vector-valued map. -/
def energyVec (U : Set (Rn n)) (p : ℝ) (u : Rn n → (Fin d → ℝ)) : ℝ≥0∞ :=
  (∑ i, ∫⁻ x in U, ‖apGrad (fun y => u y i) x‖ₑ ^ p) + hausdorffN n (n - 1) (jumpSetVec u ∩ U)

/-- `u ∈ W^{1,p}(U)` with weak gradient `G`: `u, G ∈ Lᵖ(U)` and `G` is a weak gradient of `u`. -/
def MemW1p (U : Set (Rn n)) (p : ℝ) (u : Rn n → ℝ) (G : Rn n → Rn n) : Prop :=
  MemLp u (ENNReal.ofReal p) (volume.restrict U) ∧
    MemLp G (ENNReal.ofReal p) (volume.restrict U) ∧ HasWeakGradient U u G

end Classes

section WeakLp

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Weak `Lᵖ(U)` convergence `g k ⇀ g₀`: all maps are in `Lᵖ(U)` with uniformly
bounded norms, and `∫_U ⟪g k, φ⟫ → ∫_U ⟪g₀, φ⟫` for every `φ ∈ L^{p'}(U)`,
`p' = p / (p - 1)`. -/
def TendstoWeakLp (p : ℝ) (U : Set (Rn n)) (g : ℕ → Rn n → F) (g₀ : Rn n → F) : Prop :=
  (∀ k, MemLp (g k) (ENNReal.ofReal p) (volume.restrict U)) ∧
    MemLp g₀ (ENNReal.ofReal p) (volume.restrict U) ∧
    (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ k, eLpNorm (g k) (ENNReal.ofReal p) (volume.restrict U) ≤ C) ∧
    ∀ φ : Rn n → F, MemLp φ (ENNReal.ofReal (p / (p - 1))) (volume.restrict U) →
      Tendsto (fun k => ∫ x in U, ⟪g k x, φ x⟫) atTop (𝓝 (∫ x in U, ⟪g₀ x, φ x⟫))

end WeakLp

end GMTFoundations
