# Comparator challenges

This directory contains one standalone comparator workspace, `main-results`, for the seventeen
headline theorems of
`GMTFoundations`, checked by `lake comparator`, which ships with the Lean toolchain. Comparator
checks that a solution
proves exactly the statement of a trusted challenge, passes the kernel, and uses only permitted
axioms.

The workspace has:

- `Vocabulary/Main.lean`, `Vocabulary/Rellich.lean`, `Vocabulary/FreeDiscontinuity.lean`,
  `Vocabulary/Domain.lean` and `Vocabulary/John.lean`: the trusted mathematical claims,
  importing Mathlib only (and `Rellich`, `FreeDiscontinuity`, `Domain` and `John` importing
  `Main`). Every notion the claims use (normalized Hausdorff measure, divergence, test
  fields, Gauss–Green pairs, reduced and essential boundaries, Jones numbers, rectifiability,
  approximate limits and gradients, jump sets, total variation, SBV and GSBV functions, `C²`
  defining functions and unit normals, John domains and cubes, ...) is defined in these files from Mathlib, so a reader
  can check the meaning of each claim without reading the library. `Vocabulary.lean` re-exports
  all five;
- `Challenge.lean`: the trusted wrapper. It imports the five vocabulary modules (Mathlib-only)
  and states each claim with `sorry`;
- `Solution.lean`: the untrusted proof, importing `Vocabulary` and `GMTFoundations` and proving
  the same theorems from the library;
- `config.json`: the theorem names and the permitted axioms `propext`, `Quot.sound`,
  `Classical.choice`; and
- `lakefile.toml`: a Lake workspace whose default targets are the trusted modules `Vocabulary`
  and `Challenge` only.

The trusted files are `Vocabulary.lean`, `Vocabulary/*.lean`, `Challenge.lean`, `config.json`
and `lakefile.toml`. `Solution.lean` is not trusted. All files are Lean modules.

The vocabulary is split into modules rather than copied into `Challenge.lean`. Lean names
the auxiliary proofs inside a definition per module, so one concatenated file would give the
Rellich claim different auxiliary proofs from the other claims than it had in its own module,
and the compared values would change. With the split, every compared declaration of the first
nine claims is identical to release 0.4.0. The five SBV/GSBV claims, added in release 0.6.0,
live in their own module `Vocabulary/FreeDiscontinuity.lean`, so `Main` and `Rellich` are
unchanged. Likewise the two `C²`-domain claims, added in release 0.7.0, live in
`Vocabulary/Domain.lean`, and the Hurri-Syrjänen claim, also added in release 0.7.0, lives in
`Vocabulary/John.lean`; the other vocabulary modules are unchanged.
`python3 scripts/challenge-prep.py check` (run in CI) checks that `Challenge.lean` imports only
Mathlib and these vocabulary modules, and that the vocabulary is Mathlib-only. Comparator is still the authority on statement equality.

| Subject | Challenge theorems | Library theorems |
|---|---|---|
| Rellich–Kondrachov with compact trace | `challenge_rellich_trace` | `GMTFoundations.rellich_trace_weak_compactness` |
| Reifenberg theorems | `challenge_discrete_reifenberg`, `challenge_rectifiable_reifenberg` | `GMTFoundations.discrete_reifenberg`, `GMTFoundations.rectifiable_reifenberg` |
| Sets of locally finite perimeter | `challenge_gauss_green_pair_of_divergence_bound`, `challenge_gauss_green_pair_of_locally_finite_perimeter`, `challenge_half_space_blow_up`, `challenge_rectifiable_essential_boundary`, `challenge_perimeter_measure_eq_hausdorff`, `challenge_trivial_of_null_essential_boundary` | `GMTFoundations.exists_isGaussGreenPair_of_integral_divergence_le`, `GMTFoundations.hasLocallyFinitePerimeter_of_local`, `GMTFoundations.hasDensity_symmDiff_halfSpace`, `GMTFoundations.HasLocallyFinitePerimeter.rectifiable_essentialBoundary`, `GMTFoundations.IsGaussGreenPair.eq_hausdorffN_restrict`, `GMTFoundations.ae_trivial_of_hausdorffN_essentialBoundary_inter_ball` |
| SBV and GSBV functions | `challenge_sbv_compactness`, `challenge_sbv_diffuse_coarea`, `challenge_sbv_gluing`, `challenge_sbv_lipschitz_comp`, `challenge_gsbv_sobolev_shift` | `GMTFoundations.sbvCompactness`, `GMTFoundations.sbvDiffuseCoarea`, `GMTFoundations.sbvGluing`, `GMTFoundations.sbvLipschitzComp`, `GMTFoundations.gsbvSobolevShift` |
| Divergence theorem on bounded `C²` domains | `challenge_c2_domain_gauss_green`, `challenge_c2_domain_divergence` | `GMTFoundations.c2DomainGaussGreen`, `GMTFoundations.c2DomainDivergence` |
| Poincaré inequality on John domains | `challenge_hurri_syrjanen` | `GMTFoundations.hurriSyrjanen` |

All seventeen claims share one vocabulary, in which each notion (`ℝⁿ`, normalized Hausdorff
measure, divergence, test fields, rectifiability, ...) is defined once. Until release 0.4.0 the
theorems were split by subject across three workspaces (`rellich-trace`, `reifenberg`,
`perimeter-structure`); they were merged in 0.5.0 with every claim unchanged. The five SBV/GSBV
claims were added in 0.6.0 and the two `C²`-domain claims in 0.7.0. `formalization.yaml` lists
the seventeen targets and their challenge theorems.

## What ordinary CI establishes

`.github/workflows/ci.yml` builds `Vocabulary`, `Challenge` and `Solution` in every workspace on
every push and pull request. This catches syntax, elaboration and missing-proof regressions only.
It does not check that the challenge and the solution state the same theorems: exact statement
equality and the permitted-axiom check are established only by the release comparator workflow.

The in-library target `GMTFoundationsComparator` (`GMTFoundations/Comparator.lean`) is an API
smoke test: it checks that the root import exposes the seventeen theorems. It imports the library, so
it is not a comparator challenge.

## Development path

In a trusted checkout, after `lake exe cache get && lake build` at the repository root:

```sh
cd challenges/main-results
lake build Vocabulary Challenge Solution
```

The workspace sets `packagesDir = "../../.lake/packages"`, so it shares the root workspace's
dependency checkouts and builds; its `lake-manifest.json` locks the same revisions as the root
manifest.

## Release verification path

The release gate is `.github/workflows/release-comparator.yml` (manual `workflow_dispatch`), on a
fresh GitHub-hosted Linux runner (`ubuntu-latest`). It:

1. checks out the exact release commit;
2. fetches the Mathlib cache and builds the trusted library;
3. validates the challenge inventory against `formalization.yaml`
   (`scripts/check-formalization-manifest.rb --metadata-only`);
4. prepares the comparator sandbox (`scripts/release-comparator.sh install`: bubblewrap and
   unprivileged user namespaces);
5. builds only the trusted `Vocabulary` and `Challenge` targets of each workspace, outside the
   sandbox (the sandbox cannot write the shared dependency folder);
6. runs the toolchain's `lake comparator --paranoid` on every `challenges/*/config.json`
   (`scripts/release-comparator.sh run`), failing on any statement mismatch, unpermitted axiom,
   or rejection by Lean's kernel or by any external checker bundled with the toolchain; and
7. uploads the attestation artifact `comparator-attestation-<commit>`.

Do not run `lake build Solution`, or otherwise compile `Solution.lean`, in the release workspace
before Comparator has processed it. This ordering follows Comparator's documented threat model.

Release tools: Lean and Mathlib `v4.36.0` (Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).
The comparator is `lake comparator`, which ships with the pinned Lean toolchain, so the toolchain
pin is the only tool pin. It runs in Lake's bubblewrap sandbox; because that sandbox hides home
directories, the script judges a copy of the checkout placed outside `/home`.

The attestation artifact contains `attestation.json` (tested commit and tree SHA, Lean and
Mathlib revisions, the comparator engine with its Lake and bubblewrap versions and the
`--paranoid` setting, and each configuration with its result and axiom check) and the complete per-configuration logs. Before a version tag, dispatch the workflow on
the exact release commit, require it to pass, and attach the artifact to the GitHub release.

## Acceptance record

Each release records its comparator run in the attestation attached to the GitHub release (date,
commit, toolchain, per-workspace result).

Local checks at the time of writing: the workspace builds `Vocabulary`, `Challenge` and
`Solution`, and `#print axioms` on every solution theorem gives exactly `propext`,
`Classical.choice` and `Quot.sound`.

## Review against the challenge-design checklist

The challenge was reviewed for the usual ways in which a challenge can certify less than it
advertises.

**Trusted surface.** The vocabulary modules import Mathlib only, and `Challenge.lean` imports
only Mathlib and the vocabulary (CI checks both). The claims are stated with Mathlib's integrals, `gradient`,
`fderiv`, `MemLp`, `eLpNorm`, Hausdorff measure, `Measure.toSphere`, `EReal` and `LipschitzWith`;
the derived notions are short definitions in the vocabulary modules.

**No tautologies.** Each claim uses standard notions built from Mathlib, not a repackaging of an
interface invented by the library. The solutions are short because the library states its
theorems in the same vocabulary; the proofs are in the library.

The SBV/GSBV vocabulary is definitionally the library's, and two of its definitions are
characterizations rather than the textbook definitions of Ambrosio–Fusco–Pallara (*Functions of
Bounded Variation and Free Discontinuity Problems*, Oxford University Press, 2000; AFP):

- `IsSBV U v`: `v ∈ BV(U)` and `|Dv|` vanishes on every Lebesgue-null subset of `U \ S_v`, where
  `|Dv|` is evaluated on arbitrary sets by outer regularity. This says that `|Dv|⌊(U \ S_v)` is
  absolutely continuous, i.e. that the Cantor part of `Dv` vanishes (AFP Ch. 4). The
  equivalence with the decomposition `Dv = D^a v + D^j v + D^c v` is not part of the challenge.
- `IsGSBV U u`: `u` is a.e.-measurable and every truncation `max(−k, min(u, k))`, `k ∈ ℕ`, is in
  `SBV_loc(U)`, instead of AFP Ch. 4 (`φ(u) ∈ SBV_loc(U)` for `φ ∈ C¹` with `φ'` of
  compact support).

The jump set is Federer's approximate discontinuity set `S_u = {u^∧ < u^∨}`, defined through
approximate upper and lower limits, and `∇u` is the approximate gradient (in density form). The
challenge certifies the five SBV/GSBV theorems for these definitions.

The `C²`-domain vocabulary (`IsC2DefiningFunction`, `unitNormal`) has the same fields and values
as the library's; it is the usual description of a domain with `C²` boundary by a global defining
function `ρ` with `Ω = {ρ < 0}` and `∇ρ ≠ 0` on `{ρ = 0}`.

**No packaged hypotheses.** Every hypothesis is a condition of the source theorem, written out in
the file. In the perimeter claims, "locally finite perimeter" is the distributional bound
`|∫_E div φ| ≤ C sup|φ|` near each point, which is implied by the `BV_loc` definition of
Evans–Gariepy. It is not the existence of a Gauss–Green pair (the library's definition), so the
rectifiability claim also exercises the structure theorem. The claims about a Gauss–Green pair
`(μ, ν)` assume the defining properties of the perimeter measure and the outer normal, as the
source statements do.

**Degenerate parameters.** The dimension is constrained (`n ≥ 1` for the Rellich claim, `n ≥ 2`
otherwise), and the exponent of the SBV compactness and `GSBV^p` claims satisfies `1 < p`. The constants and objects in the conclusions (`δ > 0`, `D`, the subsequence, the
limits, the pair `(μ, ν)`) are existentially quantified with the required properties, not left
free. The Bochner integrals in the hypotheses and conclusions are of integrable functions
(Lipschitz or compactly supported smooth data, `L²` functions, finite measures on balls; in the
`C²`-domain claims `div F ∈ L¹(Ω)` is a hypothesis, and the boundary integrand `⟪F, ν⟫` is
bounded and measurable on the compact set `∂Ω`, which has finite `ℋ^{n-1}` measure; in the
SBV/GSBV claims `L¹` functions against `C¹_c` fields, locally integrable functions against
`C^∞_c` functions, and `Lᵖ` against `L^{p'}` maps), so no condition holds only because Lean assigns
the value `0` to a non-integrable integral. The SBV/GSBV claims measure gradients and jump sets
with lower Lebesgue integrals and `ℋ^{n-1}`, valued in `[0, ∞]`.

**Variants stated honestly.** Where the formal statement differs from the textbook one, the
difference is in the statement's docstring and in `formalization.yaml`:

- The Rellich claim asserts convergence of the boundary values to some `F_tr ∈ L²(∂B₁)`; it does
  not assert that `F_tr` is the trace of `F`.
- The Reifenberg claims are the codimension-one case with the mass threshold of Naber–Valtorta set to `0`,
  and the discrete theorem is for finite collections of balls. The rectifiable theorem gives
  rectifiability only, under an added upper density bound, with `δ` depending on that bound.
- The perimeter claims are stated for `n ≥ 2`, open sets `Ω ⊆ ℝⁿ` and open balls. The null case
  of Federer's criterion is localized to a ball.
- The SBV/GSBV claims are stated for `n ≥ 2`, with Federer's `S_u` in place of the set `J_u` of
  approximate jump points (for these functions the two differ by an `ℋ^{n-1}`-null set). The
  compactness claim assumes an `L^∞` bound, gives the lower semicontinuity of `ℋ^{n-1}(S_u ∩ A)`
  on every open `A ⊆ U`, and its weak `Lᵖ` convergence includes a uniform bound on the norms.
  The diffuse coarea claim is the inequality
  `∫_ℝ ℋ^{n-1}((U ∩ ∂_*{v > t}) \ S_v) dt ≤ ∫_U |∇v|` (equality holds). In the gluing claim the
  functions are bounded and the partition is finite, with locally finite perimeter in the
  distributional form of the perimeter claims.
- The `C²`-domain claims are stated for `n ≥ 2` and bounded domains with a global `C²` defining
  function. The boundary measure is `ℋ^{n-1}` restricted to the topological boundary, the
  normal is `∇ρ/|∇ρ|`, and the divergence claim allows fields that are only continuous up to
  the boundary (with `div F ∈ L¹(Ω)`), which is more general than the `C¹_c` fields of the
  Gauss–Green pair.
- `HurriSyrjanenClaim` is the case `p = 2` of Hurri-Syrjänen's improved Poincaré inequality.
  `IsJohnDomain` is the distance-carrot form (`L₀⁻¹ |γ(t) − x| ≤ dist(γ(t), ℝⁿ \ Ω)` along a
  curve continuous on `[0, 1]`), the mean is over the closed central cube `Q₀` of side `s` with
  `s√n ≤ dist(Q₀, ℝⁿ \ Ω) ≤ 4s√n` (written as an infimum over `Q₀` of `infDist`), and `∇f` is
  Mathlib's `gradient`, which for `f ∈ C¹(Ω)` is the classical gradient in `Ω`. The constant `C`
  is chosen after `n` and `L₀` and before `Ω`.

**Coverage.** All seventeen targets are covered, one challenge theorem each. The two Gauss–Green
existence claims overlap; the global one adds the mass bound `μ(U) ≤ C`.

**Not covered.** There are no model-case or non-vacuity challenges (for example a half-space or a
ball as a set of locally finite perimeter, with its Gauss–Green pair, or the indicator of a ball
as an SBV function with nonempty jump set, or the unit ball as a `C²` domain with
`ρ(x) = |x|² − 1`). Such an instance would guard against a hypothesis
that no interesting object satisfies, or against a definition (such as `IsSBV`) that is true of
too many functions.
