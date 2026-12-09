# GMT Foundations

A Lean 4 / Mathlib formalization of results in geometric measure theory and Sobolev spaces: the
De Giorgi–Federer structure theory of sets of locally finite perimeter, following L. C. Evans and
R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, revised edition, CRC Press,
2015; the discrete and rectifiable Reifenberg theorems of A. Naber and D. Valtorta,
*Rectifiable-Reifenberg and the regularity of stationary and minimizing harmonic maps*, Ann. of
Math. (2) 185 (2017), 131–227 (arXiv:1504.02043), for hyperplanes; Rellich–Kondrachov
compactness with compact boundary trace on the unit ball; and the free-discontinuity theory of
`SBV` and `GSBV^p` functions, following L. Ambrosio, N. Fusco and D. Pallara, *Functions of
Bounded Variation and Free Discontinuity Problems*, Oxford University Press, 2000: Ambrosio's
`SBV` compactness theorem, the diffuse coarea formula, gluing along Caccioppoli partitions, the
Lipschitz chain rule, and Sobolev perturbations of `GSBV^p` functions; and the divergence theorem
on bounded `C²` domains, for vector fields that are only continuous up to the boundary; and
Hurri-Syrjänen's improved Poincaré inequality on John domains.

The library has about 60,000 lines of Lean. It is sorry-free, and each of the seventeen headline
theorems below depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`
(`#print axioms`, checked in CI).

## Headline theorems

Each theorem is stated as `theorem foo : FooStatement n`, where `FooStatement` is a named `Prop`
in `GMTFoundations/Statements/`. `EG` is Evans–Gariepy (revised edition, 2015), `NV` is
Naber–Valtorta (2017) and `AFP` is Ambrosio–Fusco–Pallara (2000); the theorem numbers are
theirs.

| # | Result | Lean name (namespace `GMTFoundations`) | Source |
|---|---|---|---|
| 1 | Rellich–Kondrachov compactness with compact trace on the unit ball | `rellich_trace_weak_compactness` | EG Thms 4.11, 4.6 |
| 2 | Discrete Reifenberg theorem for hyperplanes | `discrete_reifenberg` | NV Thm 3.4; Miśkiewicz Thm 1.1 |
| 3 | Rectifiable-Reifenberg theorem for hyperplanes (rectifiability) | `rectifiable_reifenberg` | NV Thm 3.3 (2) |
| 4 | Gauss–Green measure from a divergence bound | `exists_isGaussGreenPair_of_integral_divergence_le` | EG Thm 5.1 |
| 5 | Gauss–Green pair for sets of locally finite perimeter | `hasLocallyFinitePerimeter_of_local` | EG Thm 5.1 |
| 6 | De Giorgi's blow-up at reduced-boundary points | `hasDensity_symmDiff_halfSpace` | EG Thm 5.13 |
| 7 | Rectifiability of the essential boundary | `HasLocallyFinitePerimeter.rectifiable_essentialBoundary` | EG Thm 5.15 (i), Lemma 5.5 |
| 8 | Perimeter measure `= ℋ^{n-1}⌊∂_*E` | `IsGaussGreenPair.eq_hausdorffN_restrict` | EG Thm 5.15 (iii), Lemma 5.5 |
| 9 | Federer's criterion, null case | `ae_trivial_of_hausdorffN_essentialBoundary_inter_ball` | EG Thms 5.23, 5.11 |
| 10 | Ambrosio's `SBV` compactness theorem with an `L^∞` bound | `sbvCompactness` | AFP Ch. 4 |
| 11 | Coarea inequality for the diffuse part of an `SBV` function | `sbvDiffuseCoarea` | AFP Ch. 3 |
| 12 | Gluing `SBV` functions along a finite Caccioppoli partition | `sbvGluing` | AFP Ch. 3 |
| 13 | Lipschitz chain rule in `SBV` | `sbvLipschitzComp` | AFP Ch. 3 |
| 14 | Sobolev perturbations of `GSBV^p` functions | `gsbvSobolevShift` | DMFT; EG §6.1 |
| 15 | Gauss–Green pair of a bounded `C²` domain | `c2DomainGaussGreen` | EG Thm 5.16 |
| 16 | Divergence theorem on a bounded `C²` domain, fields continuous up to the boundary | `c2DomainDivergence` | EG Thm 5.16 |
| 17 | Improved Poincaré inequality on John domains (`p = 2`, weight `d^{1/2}`) | `hurriSyrjanen` | HS |

Miśkiewicz is M. Miśkiewicz, *Discrete Reifenberg-type theorem*, Ann. Acad. Sci. Fenn. Math. 43
(2018) (arXiv:1612.02461). DMFT is G. Dal Maso, G. A. Francfort and R. Toader, *Quasistatic
crack growth in nonlinear elasticity*, Arch. Ration. Mech. Anal. 176 (2005), 165–225. HS is
R. Hurri-Syrjänen, *An improved Poincaré inequality*, Proc. Amer. Math. Soc. 120 (1994), 213–222.
`formalization.yaml` states each theorem in words.

In words, for `n ≥ 2` and an open set `U ⊆ ℝⁿ` (with `S_u` the approximate discontinuity set and
`∇u` the approximate gradient):

- **10.** If `U` is bounded, `1 < p`, and `v_k ∈ SBV_loc(U)` satisfy `|v_k| ≤ M`,
  `∫_U |∇v_k|ᵖ ≤ C` and `ℋ^{n-1}(S_{v_k} ∩ U) ≤ C`, then a subsequence converges in `L¹(U)` to
  some `v ∈ SBV_loc(U)`, the gradients converge weakly in `Lᵖ(U)` to `∇v`, and
  `ℋ^{n-1}(S_v ∩ A) ≤ liminf ℋ^{n-1}(S_{v_k} ∩ A)` for every open `A ⊆ U`.
- **11.** For `v ∈ SBV_loc(U)`, `∫_ℝ ℋ^{n-1}((U ∩ ∂ᵉ{v > t}) \ S_v) dt ≤ ∫_U |∇v|`.
- **12.** If `v_1, …, v_m ∈ SBV_loc(U)` are bounded and `E_1, …, E_m` are measurable, pairwise
  disjoint, of locally finite perimeter in `U` and cover `U` up to a null set, then
  `Σ_i v_i 1_{E_i} ∈ SBV_loc(U)`.
- **13.** If `v ∈ SBV_loc(U)` and `φ : ℝ → ℝ` is Lipschitz, then `φ ∘ v ∈ SBV_loc(U)`.
- **14.** If `1 < p`, `u ∈ GSBV^p(U)` and `h ∈ W^{1,p}(U)` with weak gradient `G`, then
  `u - h ∈ GSBV^p(U)`, `S_{u-h}` and `S_u` agree in `U` up to an `ℋ^{n-1}`-null set, and
  `∇(u - h) = ∇u - G` a.e. in `U`.

Theorems 15 and 16 are about a bounded `Ω = {ρ < 0} ⊆ ℝⁿ`, `n ≥ 2`, where `ρ ∈ C²(ℝⁿ)` has
`∇ρ ≠ 0` on `{ρ = 0}` (`IsC2DefiningFunction`), with outer unit normal `ν = ∇ρ/|∇ρ|`
(`unitNormal`):

- **15.** `ℋ^{n-1}(∂Ω) < ∞`, and `(ℋ^{n-1}⌊∂Ω, ν)` is a Gauss–Green pair of `Ω` in `ℝⁿ`.
- **16.** If `F : ℝⁿ → ℝⁿ` is continuous on `Ω̄` and `C¹` in `Ω`, with `div F ∈ L¹(Ω)`, then
  `∫_Ω div F = ∫_{∂Ω} ⟨F, ν⟩ dℋ^{n-1}`.

Theorem 17 is about an open `L₀`-John domain `Ω ⊆ ℝⁿ`, `n ≥ 2`, with base point `x₀`
(`IsJohnDomain`: every `x ∈ Ω` is joined to `x₀` by a curve `γ` in `Ω` with
`|γ(t) − x| ≤ L₀ d(γ(t))`, where `d = dist(·, ℝⁿ \ Ω)`):

- **17.** There is `C = C(n, L₀)` such that if `Q₀` is the closed cube of side `s` centred at `x₀`
  with `s√n ≤ dist(Q₀, ℝⁿ \ Ω) ≤ 4s√n` and `f ∈ C¹(Ω)`, then
  `‖f − f_{Q₀}‖_{L^{2n/(n−1)}(Ω)} ≤ C (∫_Ω |∇f|² d)^{1/2}`.

For example, theorem 9, quoted from `GMTFoundations/Statements/Perimeter.lean` and
`GMTFoundations/Perimeter/Criterion.lean` (inside `namespace GMTFoundations`):

```lean
def TrivialOfNullEssentialBoundaryStatement (n : ℕ) : Prop :=
  ∀ (hn : 2 ≤ n) {E : Set (Rn n)}
    (hE : MeasurableSet E) {c : Rn n} {r : ℝ}
    (h : hausdorffN n (n - 1) (essentialBoundary E ∩ ball c r) = 0),
    volume (E ∩ ball c r) = 0 ∨ volume (ball c r \ E) = 0

theorem ae_trivial_of_hausdorffN_essentialBoundary_inter_ball :
    TrivialOfNullEssentialBoundaryStatement n
```

Here `Rn n` is `EuclideanSpace ℝ (Fin n)`, `hausdorffN n d` is the `d`-dimensional Hausdorff
measure normalized as in EG, and `essentialBoundary E` is the measure-theoretic boundary (points
where `E` has neither density `0` nor density `1`). These definitions are in
`GMTFoundations/Defs/`.

## Status

All seventeen headline theorems are proved, with no `sorry`, `admit`, `axiom` declarations or
`native_decide` anywhere in the library. Where the formal statements differ from the textbook
ones:

- The Reifenberg theorems are the codimension-one case (`k = n − 1`), with the mass threshold
  `ε_n` of NV Definition 3.1 set to `0` (NV Remark 3.2). The discrete theorem is stated for
  finite collections of balls. The rectifiable theorem gives the rectifiability conclusion only,
  and assumes in addition that `S` is Borel with `ℋ^{n-1}(S) < ∞` and satisfies an upper density
  bound `ℋ^{n-1}(S ∩ B_r(x)) ≤ C r^{n-1}`; its `δ` depends on `C`.
- The perimeter theorems are for `n ≥ 2`, on open sets `Ω ⊆ ℝⁿ`, with open balls. A set has
  locally finite perimeter in `Ω` when it has a Gauss–Green pair `(μ, ν)` there (a Radon measure
  and a `μ`-a.e. unit normal satisfying the Gauss–Green formula); theorems 4 and 5 derive this
  from the distributional definition. Federer's criterion is proved in its null case, localized
  to a ball.
- In theorem 1 the boundary values converge in `L²(∂B₁)` to some limit; the statement does not
  identify that limit as the trace of the `L²` limit.
- The free-discontinuity theorems are for `n ≥ 2`. Their jump set is Federer's approximate
  discontinuity set `S_u = {u^∧ < u^∨}`, where AFP use the set `J_u` of approximate jump points;
  for `GSBV` functions the two differ by an `ℋ^{n-1}`-null set (AFP Ch. 4), so every
  `ℋ^{n-1}` measure of a jump set is the same. `SBV` is defined by asking that `|Du|` vanish on
  Lebesgue-null sets off `S_u` (equivalent to AFP's `Dᶜu = 0`), and `GSBV` by asking that every
  truncation `max(-k, min(u, k))` be in `SBV_loc` (equivalent to AFP's definition by the
  Lipschitz chain rule). Theorems 10–13 are stated for `SBV_loc(U)`; theorem 10 is stated with an
  `L^∞` bound and `θ ≡ 1`, `φ(t) = tᵖ` in AFP's notation.
- Theorems 15 and 16 are for `n ≥ 2` and domains given by a global `C²` defining function. The
  boundary measure is `ℋ^{n-1}` restricted to the topological boundary `∂Ω = {ρ = 0}`, which
  for these domains is also the essential boundary.
- Theorem 17 is the case `p = 2` of Hurri-Syrjänen's inequality, with the John condition in the
  distance-carrot form and the mean taken over a central cube; the constant depends on `n` and
  `L₀` only, and its dependence on `L₀` is not tracked.

## Proof routes

- **Discrete Reifenberg** follows Miśkiewicz's proof (Theorem 1.1 with `q = 2`), a
  Reifenberg-type construction of approximating surfaces with a squash lemma, specialized to
  hyperplanes.
- **Rectifiable Reifenberg** runs the same construction on the measure `ℋ^{n-1}⌊S`, uses a
  stopping time to find big pieces of Lipschitz images, and exhausts `S` by them.
- **Gauss–Green pairs** come from a vector-valued Riesz representation of the distribution
  `Dχ_E` (EG Theorem 5.1).
- **Blow-up** follows EG Theorem 5.13: density estimates at the reduced boundary (EG Lemma 5.3),
  BV compactness, and constancy of the normal of a blow-up limit.
- **Structure theorem**: Egorov, Lusin and the cone condition (EG Theorem 5.15, steps 1–3) give
  Lipschitz graphs over the normal hyperplanes, which are extended to Lipschitz maps on `ℝ^{n-1}`
  (McShane). A density theorem for rectifiable sets and Besicovitch differentiation then identify
  the perimeter measure with `ℋ^{n-1}⌊∂_*E`, without the area formula.
- **Federer's criterion, null case**: the line-slicing argument of EG Theorem 5.23 shows that
  the total variation of `χ_E` vanishes in the ball, and an `L¹` Poincaré inequality on balls
  gives triviality.
- **Rellich with trace**: local Rellich compactness on compact subsets of the ball, plus an
  `L²` estimate along rays near the sphere, give strong `L²(B₁)` convergence; a trace inequality
  along rays in polar coordinates gives convergence in `L²(∂B₁)`.
- **SBV compactness** follows Ambrosio's proof (AFP Ch. 4): BV compactness, weak
  convergence of the jump measures, and the key estimate `|D(w ∘ u) - b ℒⁿ| ≤ 2‖w‖_∞ λ` for
  bounded Lipschitz `w`. A zigzag test function in place of AFP's `ε sin(·/ε)` removes the Cantor
  part without the general chain rule, and a countable family of clamps gives the jump bound.
- **Diffuse coarea** combines the coarea formula on Borel sets with the Calderón–Zygmund theorem
  (`∇u` is the density of the absolutely continuous part of `Du`, AFP Ch. 3).
- **Gluing and the chain rule** avoid one-sided traces: the diffuse part of `|Du|` does not charge
  sets on which `ℋ^{n-1}` is σ-finite (AFP Ch. 3), and locality of approximate limits handles
  the interior of each cell.
- **Sobolev perturbations** approximate `u - h` by truncations, apply the `SBV` closure theorem,
  and obtain the jump-set clause by lower semicontinuity and outer regularity of
  `ℋ^{n-1}⌊S_u`.
- **Divergence theorem on `C²` domains** smooths `1_Ω` along the level sets of `ρ`: with cutoffs
  `g_k = H(-ρ/ε_k - 1)` one has `∫_Ω g_k div F = ∫ w_k ⟨F, ν⟩` for layer densities `w_k ≥ 0`
  supported inside `Ω`. A uniform mass bound and theorem 4 give a Gauss–Green pair of `Ω`, the
  structure theorem (theorem 8, with `∂ᵉΩ = ∂Ω`) identifies its measure as `ℋ^{n-1}⌊∂Ω`, and
  testing against `ν` identifies its normal. Then `w_k dx ⇀ ℋ^{n-1}⌊∂Ω` against continuous
  functions, which gives theorem 16 for fields continuous up to the boundary.
- **Hurri-Syrjänen's inequality** follows the Boman–Bojarski chain method: each point of `Ω` lies
  in a Whitney cube `P`, joined to the central cube by a chain of Whitney cubes along a John curve,
  all contained in a fixed dilate of a ball around `P`. Then `|f − f_{Q₀}|` is bounded pointwise by
  the oscillation on `P`, a sum of local oscillations over the dilated balls, and a base term. The
  ball Sobolev–Poincaré inequality bounds each local oscillation by the weighted gradient
  integral, bounded overlap sums them, and Bojarski's lemma controls the dilated sum.

Supporting material includes the isodiametric inequality and `ℋⁿ = ℒⁿ`, the surface measure of
the sphere as normalized Hausdorff measure, Jones β-numbers, Fréchet–Kolmogorov compactness in
`Lᵖ`, weak `L²` compactness, BV compactness and lower semicontinuity of total variation, the
isoperimetric and relative isoperimetric inequalities, and a De Giorgi iteration toolkit
(Caccioppoli inequalities, the De Giorgi `L^∞` lemma, oscillation decay). It also contains the
coarea formula for Lipschitz functions (EG Thm 5.9), `L¹` Poincaré inequalities for `C¹`
functions on bounded convex sets, the relative isoperimetric inequality in bounded convex open
sets, boxes and cubes, a countable family of test fields that computes total variation
(measurability of variations in a parameter), and the slicing inequality for the perimeter by
parallel coordinate hyperplanes (on subdomains with room).

For the free-discontinuity theory it adds approximate limits, jump sets and approximate
gradients; the jump structure of functions with good level sets; the Lebesgue decomposition of
`Du` and the Calderón–Zygmund theorem for BV; the coarea formula on Borel sets and the jump part
of `|Du|` (Federer–Vol'pert); weak `Lᵖ` compactness; Caccioppoli partitions and the perimeter of
unions and intersections; a multi-bubble concentration–compactness lemma on `ℝ` in the spirit of
P.-L. Lions, *The concentration-compactness principle in the calculus of variations. The locally
compact case, part 1*, Ann. Inst. H. Poincaré Anal. Non Linéaire 1 (1984), 109–145; and a `GSBV`
toolkit (truncations, closure and lower semicontinuity under convergence in measure).
`GMTFoundations/FreeDiscontinuity/Unconditional.lean` restates the toolkit theorems that take the
five free-discontinuity statements as hypotheses (`…_of_statements`) without them.

Version 0.7.0 adds harmonic-analysis and Sobolev tools on John domains: dyadic cubes and the
Whitney decomposition of an open set with bounded overlap of the enlarged balls
(E. M. Stein, *Singular integrals and differentiability properties of functions*, Princeton
University Press, 1970, §VI.1); the Hardy–Littlewood maximal theorem (weak type `(1,1)` and strong
type `(p,p)`); Bojarski's lemma (B. Bojarski, *Remarks on Sobolev imbedding inequalities*, Lecture
Notes in Math. 1351, Springer, 1988); the Sobolev–Poincaré inequality on a ball from `L²` to
`L^{2n/(n-1)}` (D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second
Order*, Lemmas 7.12 and 7.16); John domains in the distance-carrot form, with Whitney chains along
John curves (Boman's chain argument) and the local estimates on Whitney cubes.

## Build

The project uses Lean `v4.36.0` and Mathlib `v4.36.0`
([leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4)), as pinned in
`lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. Mathlib is the only dependency.

```bash
lake exe cache get
lake build
```

`lake build` builds the root module `GMTFoundations`, which imports every module of the library.
`lake build GMTFoundationsComparator` builds the API smoke-test target
(`GMTFoundations/Comparator.lean`).

The workflow `.github/workflows/ci.yml` runs on every push and pull request. It fetches the Mathlib
cache and builds the library, treating warnings as errors; builds the smoke-test target; scans the
library sources (comments and strings masked) for `sorry`, `admit`, `axiom` and `native_decide`;
checks that no source file reaches 1000 lines and that every file is a Lean module; validates
`formalization.yaml`, resolves its Lean names and checks that each headline theorem depends on
exactly `propext`, `Classical.choice`, `Quot.sound`; and elaborates every challenge workspace.

## Formalization metadata and comparator challenges

`formalization.yaml` records the seventeen headline theorems (Lean names, files, sources and
plain-language statements), the pinned toolchain, the expected axioms, the AI-assistance
disclosure and the comparator challenge inventory.

`challenges/main-results` is a standalone comparator (`lake comparator`) challenge
workspace covering the seventeen theorems. Its vocabulary modules import Mathlib only and state
the theorems with every notion defined inline, `Challenge.lean` imports that vocabulary (and
otherwise only Mathlib) and states them with `sorry`, and
`Solution.lean` proves them from the library. Ordinary CI only elaborates these files. Exact
statement equality and the permitted-axiom check are established by the release workflow
`.github/workflows/release-comparator.yml`, which runs the pinned toolchain's
`lake comparator --paranoid` and uploads an attestation. See `challenges/README.md`, which also records a review of the challenges.

## Layout

- `GMTFoundations/Defs/`: the vocabulary (Euclidean space, normalized Hausdorff and sphere
  measures, divergence and test fields, Gauss–Green pairs, reduced and essential boundaries,
  rectifiability, Jones numbers, weak gradients, total variation, the derivative measure `|Du|`,
  approximate limits, jump sets, approximate gradients, `SBV`, `GSBV` and `GSBV^p`, `C²` defining
  functions and their unit normal, John domains and closed cubes).
- `GMTFoundations/Statements/`: the headline statements as named `Prop`s.
- `GMTFoundations/Sobolev/`: Sobolev and `Lᵖ` tools, weak `Lᵖ` convergence and compactness, local
  Rellich compactness, the Rellich theorem with trace, the Sobolev–Poincaré inequality on a ball
  (`BallSobolevPoincare/`), and Whitney chains, local estimates and Hurri-Syrjänen's inequality
  on John domains (`John/`).
- `GMTFoundations/Reifenberg/`: β-numbers, the Reifenberg construction, and the discrete and
  rectifiable Reifenberg theorems.
- `GMTFoundations/Perimeter/`: Gauss–Green pairs, density estimates, blow-ups, the structure
  theorem, Federer's criterion, relative isoperimetric inequalities, hyperplane slicing, unions
  and intersections of sets of finite perimeter, and Caccioppoli partitions.
- `GMTFoundations/GMT/`: Hausdorff measure, the isodiametric inequality, the sphere measure,
  densities, rectifiable sets, and localization of `ℋ^k` to disjoint open sets.
- `GMTFoundations/BV/`: BV compactness, lower semicontinuity of total variation, the coarea
  formula (Lipschitz functions, BV functions, Borel sets), the Lebesgue decomposition of `Du`,
  the Calderón–Zygmund theorem, and Poincaré inequalities on balls.
- `GMTFoundations/FreeDiscontinuity/`: approximate limits and gradients, jump sets, `SBV_loc` and
  `GSBV` calculus, Ambrosio's compactness theorem and the other free-discontinuity theorems
  and their consequences for `GSBV`.
- `GMTFoundations/Domain/`: bounded `C²` domains `{ρ < 0}`: smoothing along level sets, the
  essential boundary, the Gauss–Green pair and the divergence theorem.
- `GMTFoundations/Harmonic/`: dyadic cubes, the Whitney decomposition, the Hardy–Littlewood
  maximal theorem and Bojarski's lemma.
- `GMTFoundations/DeGiorgi/`: Caccioppoli inequalities and De Giorgi iteration.
- `GMTFoundations/Measure/`, `GMTFoundations/Common/`: Lusin's theorem, convergence in measure,
  weak compactness of measures, concentration–compactness; divergence as a sum of partial
  derivatives; loop erasure and telescoping along chains of cubes.
- `GMTFoundations/Vendor/Isoperimetric/`: vendored Brunn–Minkowski and Prékopa–Leindler
  inequalities.
- `GMTFoundations/Comparator.lean`: the API smoke-test target.
- `challenges/`: comparator challenge workspaces.
- `scripts/`: the manifest, integrity, challenge and release-comparator checks used by CI.

## Credits

The mathematics follows Evans–Gariepy (revised edition, CRC Press, 2015) for the structure theory
of sets of finite perimeter and for Sobolev compactness; Naber–Valtorta, Ann. of Math. (2) 185
(2017), 131–227, for the Reifenberg theorems; and M. Miśkiewicz, *Discrete Reifenberg-type
theorem*, Ann. Acad. Sci. Fenn. Math. 43 (2018) (arXiv:1612.02461), for the proof of the discrete
Reifenberg theorem. The measure-theoretic boundary and the criterion for finite perimeter go back
to H. Federer, *Geometric Measure Theory*, Springer, 1969. The free-discontinuity theory
follows Ambrosio–Fusco–Pallara (Oxford University Press, 2000) and L. Ambrosio, *A compactness
theorem for a new class of functions of bounded variation*, Boll. Un. Mat. Ital. (7) 3-B (1989),
857–881; the Sobolev perturbation theorem is from Dal Maso–Francfort–Toader, Arch. Ration. Mech.
Anal. 176 (2005), 165–225.

Some files contain code adapted from other Apache-2.0 Lean projects: TauCeti
(<https://github.com/TauCetiProject/TauCeti>), EllipticPDE
(<https://github.com/alejandro-soto-franco/EllipticPDE>) and hojonathanho/isoperimetric
(<https://github.com/hojonathanho/isoperimetric>). Each such file keeps the upstream copyright
line and has a `## Provenance` section; `THIRD_PARTY_NOTICES.md` lists them.

The Lean proofs were written by AI coding agents (Claude, by Anthropic) under the author's
mathematical direction and review. The theorem statements and proof routes were reviewed by the
author, except for the free-discontinuity theory added in version 0.6.0
(`GMTFoundations/FreeDiscontinuity/` and its supporting `BV/` files), which was written under the
author's direction and whose review by the author is still to come, and except for the material
added in version 0.7.0 (`GMTFoundations/Domain/`, `GMTFoundations/Harmonic/`,
`GMTFoundations/Sobolev/BallSobolevPoincare/` and `GMTFoundations/Sobolev/John/`), which was
likewise written under the author's direction and whose review by the author is still to come.
Correctness rests on Lean's kernel check, together with the comparator challenges in
`challenges/`.

## License

Apache License 2.0; see `LICENSE`.

## Citation

If you use this formalization, please cite it using the metadata in `CITATION.cff`.
