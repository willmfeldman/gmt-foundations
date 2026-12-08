module

public import Vocabulary.Main

/-!
# Trusted vocabulary: SBV and GSBV functions

Approximate limits, the approximate discontinuity set, approximate gradients, total variation,
the classes `BV`, `SBV`, `SBV_loc`, `GSBV`, `GSBV^p` and `W^{1,p}`, and weak `Lᵖ` convergence, all
defined from Mathlib and from the notions of `Vocabulary/Main.lean` (`ℝⁿ`, `ℋ^{n-1}`, the
divergence, Lebesgue densities, the essential boundary, locally finite perimeter). Then the five
claims about SBV and GSBV functions. See `Vocabulary.lean` for the complete trusted surface.

The functions are real-valued, `u : ℝⁿ → ℝ`; values outside the open set of interest never matter.

## References

* [AFP] L. Ambrosio, N. Fusco and D. Pallara, *Functions of Bounded Variation and Free
  Discontinuity Problems*, Oxford Mathematical Monographs, Oxford University Press, 2000.
* [EG] L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised
  edition, CRC Press, 2015.
* [Federer] H. Federer, *Geometric Measure Theory*, Grundlehren der mathematischen Wissenschaften
  153, Springer, 1969.
* [DMFT] G. Dal Maso, G. A. Francfort and R. Toader, Quasistatic crack growth in nonlinear
  elasticity, Arch. Ration. Mech. Anal. 176 (2005), 165–225.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

namespace GMTChallenge

/-! ### Approximate limits, jump set, approximate gradient -/

/-- The approximate upper limit `u^∨(x) = inf {t | {u > t} has density 0 at x}` ([Federer, 2.9.12];
[AFP, Ch. 4]), valued in `[-∞, ∞]`; it is `+∞` when no such `t` exists. -/
def apLimsup {n : ℕ} (u : Rn n → ℝ) (x : Rn n) : EReal :=
  sInf ((fun t : ℝ => (t : EReal)) '' {t | HasDensity {y | t < u y} x 0})

/-- The approximate lower limit `u^∧(x) = sup {t | {u < t} has density 0 at x}`; it is `-∞` when
no such `t` exists. -/
def apLiminf {n : ℕ} (u : Rn n → ℝ) (x : Rn n) : EReal :=
  sSup ((fun t : ℝ => (t : EReal)) '' {t | HasDensity {y | u y < t} x 0})

/-- The approximate discontinuity set `S_u = {x | u^∧(x) < u^∨(x)}`. -/
def jumpSet {n : ℕ} (u : Rn n → ℝ) : Set (Rn n) :=
  {x | apLiminf u x < apLimsup u x}

/-- `g` is an approximate gradient of `u` at `x` ([Federer, 3.1.2], in density form): for some `c`
and every `ε > 0`, the set `{y | |u y - c - ⟪g, y - x⟫| > ε ‖y - x‖}` has density `0` at `x`. -/
def HasApproxGrad {n : ℕ} (u : Rn n → ℝ) (x : Rn n) (g : Rn n) : Prop :=
  ∃ c : ℝ, ∀ ε > 0, HasDensity {y | ε * ‖y - x‖ < |u y - c - ⟪g, y - x⟫|} x 0

open Classical in
/-- The approximate gradient `∇u(x)` where `u` is approximately differentiable at `x`, and `0`
elsewhere. (An approximate gradient is unique when it exists.) -/
def apGrad {n : ℕ} (u : Rn n → ℝ) (x : Rn n) : Rn n :=
  if h : ∃ g, HasApproxGrad u x g then h.choose else 0

/-- The truncation `T_k u = max (-k) (min u k)`. -/
def truncate {n : ℕ} (k : ℝ) (u : Rn n → ℝ) : Rn n → ℝ :=
  fun x => max (-k) (min (u x) k)

/-! ### Total variation and the classes BV, SBV, GSBV -/

/-- The total variation `|Dv|(V) = sup {∫_V v div ψ : ψ ∈ C¹_c(V; ℝⁿ), |ψ| ≤ 1}` of `v` in the
open set `V` ([EG, §5.1]; [AFP, Ch. 3]). -/
def totalVariation {n : ℕ} (V : Set (Rn n)) (v : Rn n → ℝ) : ℝ≥0∞ :=
  ⨆ (ψ : Rn n → Rn n)
    (_ : ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ V ∧ ∀ x, ‖ψ x‖ ≤ 1),
    ENNReal.ofReal (∫ x in V, v x * divergence ψ x)

/-- The variation measure `|Dv|` of `v` in `U`, evaluated on an arbitrary set `B ⊆ U` by outer
regularity: the infimum of `|Dv|(V)` over open `V` with `B ⊆ V ⊆ U`. -/
def outerVariation {n : ℕ} (U : Set (Rn n)) (v : Rn n → ℝ) (B : Set (Rn n)) : ℝ≥0∞ :=
  ⨅ (V : Set (Rn n)) (_ : IsOpen V ∧ B ⊆ V ∧ V ⊆ U), totalVariation V v

/-- `v ∈ BV(U)`: `v ∈ L¹(U)` and `|Dv|(U) < ∞`. -/
def MemBV {n : ℕ} (U : Set (Rn n)) (v : Rn n → ℝ) : Prop :=
  IntegrableOn v U ∧ totalVariation U v < ∞

/-- `v ∈ SBV(U)`: `v ∈ BV(U)` and the restriction `|Dv|⌊(U \ S_v)` is absolutely continuous with
respect to Lebesgue measure (it vanishes on every Lebesgue-null set `B ⊆ U \ S_v`). This says that
the Cantor part of `Dv` vanishes, [AFP, Ch. 4]. -/
def IsSBV {n : ℕ} (U : Set (Rn n)) (v : Rn n → ℝ) : Prop :=
  MemBV U v ∧ ∀ B ⊆ U \ jumpSet v, volume B = 0 → outerVariation U v B = 0

/-- `v ∈ SBV_loc(U)`: `v ∈ SBV(V)` for every open `V` with compact closure `closure V ⊆ U`. -/
def IsSBVLoc {n : ℕ} (U : Set (Rn n)) (v : Rn n → ℝ) : Prop :=
  ∀ V, IsOpen V → IsCompact (closure V) ∧ closure V ⊆ U → IsSBV V v

/-- `u ∈ GSBV(U)`, truncation form: `u` is a.e.-measurable on `U` and every truncation `T_k u`,
`k ∈ ℕ`, is in `SBV_loc(U)`. -/
def IsGSBV {n : ℕ} (U : Set (Rn n)) (u : Rn n → ℝ) : Prop :=
  AEMeasurable u (volume.restrict U) ∧ ∀ k : ℕ, IsSBVLoc U (truncate k u)

/-- `u ∈ GSBV^p(U)`: `u ∈ GSBV(U)`, `∫_U |∇u|ᵖ < ∞` and `ℋ^{n-1}(S_u ∩ U) < ∞`. -/
def IsGSBVp {n : ℕ} (U : Set (Rn n)) (p : ℝ) (u : Rn n → ℝ) : Prop :=
  IsGSBV U u ∧ ∫⁻ x in U, ‖apGrad u x‖ₑ ^ p < ∞ ∧ hausdorffN n (n - 1) (jumpSet u ∩ U) < ∞

/-! ### Sobolev functions and weak convergence -/

/-- `G` is a weak gradient of `u` in `U`: `u` and `G` are locally integrable on `U` and
`∫_U u ∂_v φ = -∫_U ⟪G, v⟫ φ` for every `φ ∈ C^∞_c(U)` and every direction `v`. -/
def HasWeakGradient {n : ℕ} (U : Set (Rn n)) (u : Rn n → ℝ) (G : Rn n → Rn n) : Prop :=
  LocallyIntegrableOn u U ∧ LocallyIntegrableOn G U ∧
    ∀ φ : Rn n → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ U → ∀ v : Rn n,
        ∫ x in U, u x * fderiv ℝ φ x v = -∫ x in U, ⟪G x, v⟫ * φ x

/-- `u ∈ W^{1,p}(U)` with weak gradient `G`: `u, G ∈ Lᵖ(U)` and `G` is a weak gradient of `u`. -/
def MemW1p {n : ℕ} (U : Set (Rn n)) (p : ℝ) (u : Rn n → ℝ) (G : Rn n → Rn n) : Prop :=
  MemLp u (ENNReal.ofReal p) (volume.restrict U) ∧
    MemLp G (ENNReal.ofReal p) (volume.restrict U) ∧ HasWeakGradient U u G

/-- Weak `Lᵖ(U; ℝⁿ)` convergence `g k ⇀ g₀`: all maps are in `Lᵖ(U)`, their norms are uniformly
bounded, and `∫_U ⟪g k, φ⟫ → ∫_U ⟪g₀, φ⟫` for every `φ ∈ L^{p'}(U; ℝⁿ)`, `p' = p / (p - 1)`. -/
def TendstoWeakLp {n : ℕ} (p : ℝ) (U : Set (Rn n)) (g : ℕ → Rn n → Rn n) (g₀ : Rn n → Rn n) :
    Prop :=
  (∀ k, MemLp (g k) (ENNReal.ofReal p) (volume.restrict U)) ∧
    MemLp g₀ (ENNReal.ofReal p) (volume.restrict U) ∧
    (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ k, eLpNorm (g k) (ENNReal.ofReal p) (volume.restrict U) ≤ C) ∧
    ∀ φ : Rn n → Rn n, MemLp φ (ENNReal.ofReal (p / (p - 1))) (volume.restrict U) →
      Tendsto (fun k => ∫ x in U, ⟪g k x, φ x⟫) atTop (𝓝 (∫ x in U, ⟪g₀ x, φ x⟫))

/-! ### The claims -/

/-- **Ambrosio's SBV compactness and closure theorem** ([AFP, Ch. 4], with an
`L^∞` bound). Let `n ≥ 2`, `1 < p`, `U ⊆ ℝⁿ` bounded and open, and `v k ∈ SBV_loc(U)` with
`|v k| ≤ M` a.e. on `U`, `∫_U |∇v k|ᵖ ≤ C` and `ℋ^{n-1}(S_{v k} ∩ U) ≤ C`. Then a subsequence
converges in `L¹(U)` to some `v₀ ∈ SBV_loc(U)`, the approximate gradients converge weakly in
`Lᵖ(U; ℝⁿ)` to `∇v₀`, and `ℋ^{n-1}(S_{v₀} ∩ A) ≤ liminf_k ℋ^{n-1}(S_{v k} ∩ A)` along the
subsequence for every open `A ⊆ U`. -/
def SBVCompactnessClaim (n : ℕ) (p : ℝ) : Prop :=
  2 ≤ n → 1 < p → ∀ {U : Set (Rn n)}, IsOpen U → Bornology.IsBounded U →
    ∀ (v : ℕ → Rn n → ℝ) (M C : ℝ), (∀ k, IsSBVLoc U (v k)) →
    (∀ k, ∀ᵐ x ∂(volume.restrict U), |v k x| ≤ M) →
    (∀ k, ∫⁻ x in U, ‖apGrad (v k) x‖ₑ ^ p ≤ ENNReal.ofReal C) →
    (∀ k, hausdorffN n (n - 1) (jumpSet (v k) ∩ U) ≤ ENNReal.ofReal C) →
    ∃ (φ : ℕ → ℕ) (v₀ : Rn n → ℝ), StrictMono φ ∧ IsSBVLoc U v₀ ∧
      Tendsto (fun k => ∫⁻ x in U, ‖v (φ k) x - v₀ x‖ₑ) atTop (𝓝 0) ∧
      TendstoWeakLp p U (fun k => apGrad (v (φ k))) (apGrad v₀) ∧
      ∀ A : Set (Rn n), IsOpen A → A ⊆ U →
        hausdorffN n (n - 1) (jumpSet v₀ ∩ A) ≤
          liminf (fun k => hausdorffN n (n - 1) (jumpSet (v (φ k)) ∩ A)) atTop

/-- **Coarea inequality for the diffuse part of an SBV function** ([AFP, Ch. 3] with
[AFP, Ch. 3] and [AFP, Ch. 4]). For `n ≥ 2`, `U ⊆ ℝⁿ` open and `v ∈ SBV_loc(U)`:
`∫_ℝ ℋ^{n-1}((U ∩ ∂_*{v > t}) \ S_v) dt ≤ ∫_U |∇v|`. -/
def SBVDiffuseCoareaClaim (n : ℕ) : Prop :=
  2 ≤ n → ∀ {U : Set (Rn n)}, IsOpen U → ∀ v : Rn n → ℝ, IsSBVLoc U v →
    ∫⁻ t, hausdorffN n (n - 1) ((U ∩ essentialBoundary {y | t < v y}) \ jumpSet v) ≤
      ∫⁻ x in U, ‖apGrad v x‖ₑ

/-- **Gluing along a finite Caccioppoli partition** ([AFP, Ch. 3] and
[AFP, Ch. 4]). For `n ≥ 2` and `U ⊆ ℝⁿ` open: let `v 0, …, v (m-1) ∈ SBV_loc(U)` be
bounded by `M` a.e. on `U`, and let `E 0, …, E (m-1)` be measurable, pairwise disjoint, of locally
finite perimeter in `U`, and cover `U` up to a Lebesgue-null set. Then
`Σ_i v_i 1_{E_i} ∈ SBV_loc(U)`. -/
def SBVGluingClaim (n : ℕ) : Prop :=
  2 ≤ n → ∀ {U : Set (Rn n)}, IsOpen U → ∀ {m : ℕ} (v : Fin m → Rn n → ℝ)
    (E : Fin m → Set (Rn n)) (M : ℝ), (∀ i, IsSBVLoc U (v i)) →
    (∀ i, ∀ᵐ x ∂(volume.restrict U), |v i x| ≤ M) →
    (∀ i, MeasurableSet (E i)) → Pairwise (Function.onFun Disjoint E) →
    volume (U \ ⋃ i, E i) = 0 → (∀ i, HasLocallyFinitePerimeter U (E i)) →
    IsSBVLoc U (fun x => ∑ i, (E i).indicator (v i) x)

/-- **Lipschitz chain rule in SBV** ([AFP, Ch. 3] and [AFP, Ch. 4]).
For `n ≥ 2`, `U ⊆ ℝⁿ` open, `v ∈ SBV_loc(U)` and `φ : ℝ → ℝ` Lipschitz: `φ ∘ v ∈ SBV_loc(U)`. -/
def SBVLipschitzCompClaim (n : ℕ) : Prop :=
  2 ≤ n → ∀ {U : Set (Rn n)}, IsOpen U → ∀ (v : Rn n → ℝ) (φ : ℝ → ℝ) (L : ℝ≥0),
    LipschitzWith L φ → IsSBVLoc U v → IsSBVLoc U (φ ∘ v)

/-- **Sobolev perturbations of `GSBV^p` functions** ([DMFT]). For `n ≥ 2`,
`1 < p`, `U ⊆ ℝⁿ` open, `u ∈ GSBV^p(U)` and `h ∈ W^{1,p}(U)` with weak gradient `G`:
`u - h ∈ GSBV^p(U)`, the jump sets of `u - h` and `u` agree in `U` up to an `ℋ^{n-1}`-null set,
and `∇(u - h) = ∇u - G` a.e. in `U`. -/
def GSBVSobolevShiftClaim (n : ℕ) (p : ℝ) : Prop :=
  2 ≤ n → 1 < p → ∀ {U : Set (Rn n)}, IsOpen U → ∀ (u h : Rn n → ℝ) (G : Rn n → Rn n),
    IsGSBVp U p u → MemW1p U p h G →
    IsGSBVp U p (u - h) ∧
      hausdorffN n (n - 1) (symmDiff (jumpSet (u - h)) (jumpSet u) ∩ U) = 0 ∧
      ∀ᵐ x ∂(volume.restrict U), apGrad (u - h) x = apGrad u x - G x

end GMTChallenge

end
