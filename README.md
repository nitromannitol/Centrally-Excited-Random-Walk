# Limit shapes for centrally excited walks

[![CI](https://github.com/nitromannitol/Centrally-Excited-Random-Walk/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Centrally-Excited-Random-Walk/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/Centrally-Excited-Random-Walk/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Centrally-Excited-Random-Walk/actions/workflows/comparator.yml)

A Lean 4 formalization of the paper

> Ahmed Bou-Rabee, Tuan-Minh Nguyen, Yuval Peres and Arvind Singh,
> [*Limit shapes for centrally excited walks*](https://arxiv.org/abs/2610.10162),
> arXiv:2610.10162.

The centrally excited random walk on `ℤᵈ` is simple random walk, except that its first departure
from each site is pushed toward the origin. The paper proves Kozma's conjecture that after `n` steps
the visited set is close to a Euclidean ball of radius of order `n^(1/(d+1))`, finds the limit of
the local times, and bounds the fluctuations, sharply in the plane. Every theorem, lemma and
proposition of the paper is stated as printed and proved by the printed argument, with only the
standard axioms, and no cited result is assumed. The repository also formalizes an earlier
two-author manuscript whose results the paper extends.

## The paper

Fix a dimension `d ≥ 2` and a drift `0 < ε < 1/d`. A *centrally excited random walk*
`X_0 = 0, X_1, X_2, …` on `ℤᵈ` moves like simple random walk, with one exception. On its first
departure from each site `x ≠ 0`, it moves to `x ± e_i` with probability `1/(2d) ∓ ε x_i/(2|x|)`.
This step has mean `−ε x/|x|`, a drift of size `ε` toward the origin.

The *local time* `ℓ_n(x)` is the number of departures from `x` before time `n`. The *range* `A_n`
is the set of sites departed from before time `n`. Let `ω_d` be the volume of the unit ball and

> `r_n = ((d+1) n / (2 d ε ω_d))^(1/(d+1))`,

so that the cone `2 d ε (r_n − |x|)₊` has integral `n`.

Kozma conjectured that after `n` steps the visited set approximates a ball of radius of order
`n^(1/(d+1))`. The paper proves this in every dimension and finds the limit of the local times:

- **Theorem 1.1.** Almost surely, the range is eventually between the balls of radii `(1 − η) r_n`
  and `(1 + η) r_n`, the local times are within `o(r_n)` of the cone, and the walk visits every
  site infinitely often.
- **Theorem 1.2.** With probability at least `1 − C n^(−p)`, the inner and outer radii of the
  range are within `√r_n` times a power of `log n` of `r_n` in the plane, and within a power of
  `log n` for `d ≥ 3`. The volume and the local times obey similar bounds.
- **Theorem 1.3.** In the plane, the radii and their difference do deviate by `c √(r_n log n)`
  with polynomial probability, and by `c √(r_n log log n)` infinitely often. Since `r_n` has order
  `n^(1/3)` there, the planar exponent `1/6` cannot be lowered.
- **Theorem 2.1.** If the first-departure drift at `x` is opposite to a subgradient of a norm `Ψ`,
  the range approximates the ball of `Ψ`, and the local times approximate its cone.

Precisely, let `D_n` be the union of the unit cells `x + [−½, ½)ᵈ`, `x ∈ A_n`. The *inner radius*
`R_in(n)` is the distance from the origin to the complement of `D_n`, and the *outer radius* is
`R_out(n) = max_{j ≤ n} |X_j|`.

**Theorem 1.1 (limit shape).** Almost surely: for every `0 < η < 1` and all large `n`,
`{x ∈ ℤᵈ : |x| < (1 − η) r_n} ⊂ A_n ⊂ {x ∈ ℤᵈ : |x| < (1 + η) r_n}`; as `n → ∞`,
`r_n⁻¹ max_x |ℓ_n(x) − 2 d ε (r_n − |x|)₊| → 0`; and the walk visits every site of `ℤᵈ`
infinitely often.

**Theorem 1.2 (fluctuation bounds).** For every `p > 0` there is `C(d, ε, p)` such that, for every
`n ≥ 2`, the following hold together with probability at least `1 − C n^(−p)`, and hence for all
large `n` almost surely.

1. `|R_in(n) − r_n| ≤ C √(r_n log n)` and `R_out(n) − r_n ≤ C √r_n (log n)^(5/2)` if `d = 2`;
   `|R_in(n) − r_n| ≤ C log n` and `R_out(n) − r_n ≤ C (log n)^(d+1)` if `d ≥ 3`.
2. The volume of `r_n⁻¹ D_n △ B(0, 1)` is at most `C √(log n / r_n)` if `d = 2` and
   `C log n / r_n` if `d ≥ 3`.
3. `max_x |ℓ_n(x) − 2 d ε (r_n − |x|)₊|` is at most `C √r_n (log n)^(3/2)` if `d = 2` and
   `C √(r_n log n)` if `d ≥ 3`.

**Theorem 1.3 (sharpness).**

1. Let `d = 2`. For every `p > 0` there is `c(ε, p) > 0` such that, for all large `n`,
   `P(r_n − R_in(n) ≥ c √(r_n log n)) ≥ n^(−p)` and `P(R_out(n) − r_n ≥ c √(r_n log n)) ≥ n^(−p)`.
2. Let `d = 2`. Almost surely, `limsup (r_n − R_in(n)) / √(r_n log log n)` and
   `limsup (R_out(n) − r_n) / √(r_n log log n)` are both at least `1/√(10πε)`.
3. There is `c(d, ε) > 0` such that, for all large `n`, with probability at least `1 − n^(−c)`,
   `max_{|x| ≤ √r_n} |ℓ_n(x) − 2 d ε (r_n − |x|)|` is at least `c √r_n log n` if `d = 2` and
   `c √(r_n log n)` if `d ≥ 3`.
4. Let `d = 2`. (a) For every `p > 0` there is `c(ε, p) > 0` with
   `P(R_out(n) − R_in(n) ≥ c √(r_n log n)) ≥ n^(−p)` for all large `n`. (b) Almost surely,
   `limsup (R_out(n) − R_in(n)) / √(r_n log log n) ≥ √(π/(3ε))`. (c) For every `a ≥ 0`,
   `limsup P(R_out(n) − R_in(n) ≤ a √r_n) ≤ 1 − exp(−3εa²/π)`.

**Theorem 2.1 (limit shape for a norm).** Let `Ψ` be a norm on `ℝᵈ`, choose a subgradient `ξ(x)` of
`Ψ` at every site `x ≠ 0`, and let `ε max_i Ψ(e_i) < 1/d`. Replace `x/|x|` by `ξ(x)` in the
first-departure probabilities, and `ω_d` by the volume of the unit ball of `Ψ` in `r_n`. Then the
three conclusions of Theorem 1.1 hold with `|x|` replaced by `Ψ(x)`.

## The main theorems in Lean

The main theorems are in [`CERW/MainTheorems.lean`](CERW/MainTheorems.lean). Their only hypotheses
are the setting of the paper.

| Paper | Lean declaration |
| --- | --- |
| Theorem 1.1 | `CERW.MainTheorems.limit_shape` |
| Theorem 1.2 | `CERW.MainTheorems.fluctuation_rates` |
| Theorem 1.3 (i) | `CERW.MainTheorems.sharp_radii` |
| Theorem 1.3 (ii) | `CERW.MainTheorems.sharp_radii_lil` |
| Theorem 1.3 (iii) | `CERW.MainTheorems.sharp_bulk` |
| Theorem 1.3 (iv) | `CERW.MainTheorems.sharp_width` |
| Theorem 2.1 | `CERW.MainTheorems.norm_shape` |

How to read the statements:

- Each theorem holds for every process `X : ℕ → Ω → ℤᵈ`, on every probability space, whose law is
  that of the walk. The law is the predicate `CERW.IsCERW μ ε X`, and `CERW.IsDriftCERW μ ε ξ X` for
  Theorem 2.1.
- The range is `CERW.departureRange`, the local time is `CERW.localTime`, the radii are
  `CERW.innerRadius` and `CERW.maxRadius`, and `D_n` is `CERW.cellSet`. The number `ω_d` is the
  Lebesgue measure of the open unit ball of `EuclideanSpace ℝ (Fin d)`.
- The convergence of the local times is stated as: for every `η > 0`, eventually
  `|ℓ_n(x) − 2 d ε (r_n − |x|)₊| ≤ η r_n` for every `x`.
- Constants, and the threshold beyond which "all large `n`" holds, are chosen before the
  probability space and the process. One constant therefore serves every realization of the walk.
- A lower bound on a `limsup` is stated as: for every `δ > 0`, the deviation is at least the
  constant minus `δ`, times `√(r_n log log n)`, for infinitely many `n`.
- Parts (i), (ii) and (iv) of Theorem 1.3 take `d = 2` as a hypothesis. Parts (i) and (iv)(a) also
  state that the events are measurable.
- In Theorem 2.1, `Ψ` satisfies `CERW.IsNorm Ψ`, and `ξ x` satisfies
  `CERW.IsSubgradient Ψ (CERW.toSpace x) (ξ x)` for `x ≠ 0`. The field is extended by `ξ(0) = 0`, so
  the walk has no drift at the origin.

## All numbered results

<!-- LIMIT-SHAPES-STATUS-BEGIN -->

**All 22 numbered results of the paper are proved, in 29 declarations.**

<!-- LIMIT-SHAPES-STATUS-END -->

The table lists each numbered result with the Lean declaration that proves it. Each declaration is
stated in its own file under [`CERW/LimitShapes/Frozen/`](CERW/LimitShapes/Frozen/), and the main
theorems above restate the first seven.

| Paper | Lean declaration | Content |
| --- | --- | --- |
| Theorem 1.1 | `CERW.LimitShapes.limit_shape` | Limit shape, uniform convergence of the local times to the cone, and recurrence. |
| Theorem 1.2 | `CERW.LimitShapes.fluctuation_rates` | Bounds on the radii, the rescaled volume and the local times, with probability at least `1 − C n^(−p)`. |
| Theorem 1.3 (i) | `CERW.LimitShapes.sharp_radii` | In the plane, each radius deviates from `r_n` by `c √(r_n log n)` with probability at least `n^(−p)`. |
| Theorem 1.3 (ii) | `CERW.LimitShapes.sharp_radii_lil` | In the plane, an iterated-logarithm lower bound for the deviations of both radii. |
| Theorem 1.3 (iii) | `CERW.LimitShapes.sharp_bulk` | Some site within `√r_n` of the origin has a local-time error of the sharp order. |
| Theorem 1.3 (iv) | `CERW.LimitShapes.sharp_width` | In the plane, three lower bounds for the difference of the two radii. |
| Theorem 2.1 | `CERW.LimitShapes.norm_shape` | The limit shape for a drift opposite to a subgradient of a norm. |
| Lemma 2.2 | `CERW.LimitShapes.norm_ball_potential` | The potential of the norm ball `{Ψ < ρ}` is the cone `2 d ε (ρ − Ψ(y))₊`. |
| Lemma 3.1 | `CERW.LimitShapes.norm_local_time_potential` | With probability at least `1 − C n^(−p)`, the local time is close to the potential of the occupied cells. |
| Lemma 3.2 | `CERW.LimitShapes.freedman_bound` | Freedman's inequality: `\|Z_n − Z_0\| ≤ C (√(⟨Z⟩_n log n) + log n)` with probability at least `1 − C n^(−p)`. |
| Lemma 3.3 | `CERW.LimitShapes.cell_gradient` | On a unit cell, the `L¹` distance from the gradient of the norm to `ξ(x)` is small. |
| Lemma 3.4 | `CERW.LimitShapes.layer_potential` | The potential of a set in the layer `{b ≤ Ψ ≤ b + a}` is at most `2 d ε a`. |
| Proposition 4.1 | `CERW.LimitShapes.norm_coarse_bounds` | Coarse bounds, including `c r_nᵈ ≤ \|A_n\| ≤ C r_nᵈ`, with probability at least `1 − C n^(−p)`. |
| Proposition 5.1 | `CERW.LimitShapes.norm_shape_rates` | Rates for Theorem 2.1, with a constant independent of the choice of the subgradients. |
| Lemma 5.2 | `CERW.LimitShapes.contact_potential` | The potential at a contact point is at most `√(r_n log n)` in the plane and `log n` for `d ≥ 3`, up to a constant. |
| Proposition 6.1 | `CERW.LimitShapes.inner_radius` | Bounds on the inner radius, the volume and the local times for the Euclidean norm. |
| Proposition 7.1 | `CERW.LimitShapes.outer_radius` | `R_out(n) − r_n ≤ C √r_n (log n)^(5/2)` in the plane and `C (log n)^(d+1)` for `d ≥ 3`. |
| Lemma 7.2 | `CERW.LimitShapes.near_far` | A deterministic bound on the potential of a set in a thin spherical shell. |
| Theorem 8.1 | `CERW.LimitShapes.moment_fluctuations` | A central limit theorem and a law of the iterated logarithm for `Σ_{x ∈ A_n} \|x\|`. |
| Lemma 8.2 | `CERW.LimitShapes.fixed_site_centering` | At a fixed site, the potential of the occupied cells is the cone plus an explicit correction. |
| Theorem 8.3 | `CERW.LimitShapes.site_fluctuations` | Central limit theorems and laws of the iterated logarithm for the local times at fixed sites. |
| Lemma 9.1 | `CERW.LimitShapes.exp_deviation` | Lower bounds for the deviations of martingales with bounded increments. |
| Proposition 9.2 | `CERW.LimitShapes.bulk_profile` | For `\|y\| ≤ θ r_n`, the local times are within `C √r_n log n` (plane) or `C √(r_n log n)` of the cone. |
| Lemma 9.3 | `CERW.LimitShapes.separated_brackets` | The martingales of Section 9 have comparable brackets and small cross-brackets. |
| Proposition 9.4 | `CERW.LimitShapes.log_lower_bounds` | Tail bounds and almost-sure lower bounds for the deviations of the radii. |

Four more declarations prove steps that the paper states in its text: the crossing estimate
(`CERW.LimitShapes.distance_crossing_bound`), the event of Section 5.1 with polynomially small
exceptional probability (`CERW.LimitShapes.exists_common_event`), and Lemmas 5.2 and 9.3 on that
event. [`CORRESPONDENCE.md`](CORRESPONDENCE.md) maps every statement to the lines of the paper, and
[`PROOF.md`](PROOF.md) describes each proof.

## Scope

- **The two-author manuscript.** The repository also formalizes
  [*Kozma's centrally excited walk converges to a Euclidean ball*](paper/limit-shapes.tex), by Ahmed
  Bou-Rabee and Yuval Peres. Its 27 statements are in [`CERW/Frozen/`](CERW/Frozen/), pinned in
  [`ledger/manifest.yaml`](ledger/manifest.yaml), with the certificate
  [`CERTIFICATE.md`](CERTIFICATE.md). Results with the same statement and proof in both sources
  share their formal proofs.
- **Constants.** They depend only on the parameters the paper names (`d`, `ε`, `p`, and the norm in
  Sections 2 to 5), as printed.
- **Further statements.** The consequences stated in the introduction after the theorems, and
  several displays inside the proofs, are proved as well; [`CORRESPONDENCE.md`](CORRESPONDENCE.md)
  lists them.

## Checking the proofs

For the two-author manuscript, from [`ledger/manifest.yaml`](ledger/manifest.yaml):

<!-- STATUS-BEGIN (generated by tools/sync_docs.py) -->

Status: **27 registered statements — 27 proved.**  The 27 proved statements are machine-checked: complete proofs whose axiom closure contains no `sorryAx`.

<!-- STATUS-END -->

- **No `sorry`.** The library has none, and no `admit`, `native_decide` or new `axiom`. The four
  comparator challenges under [`CERWAudit/`](CERWAudit/) contain seven intentional `sorry`s, one per
  statement, which the solutions prove.
- **Standard axioms only.** The axiom report of every pinned declaration is exactly `propext`,
  `Classical.choice` and `Quot.sound`
  ([`CERTIFICATE-LIMIT-SHAPES.md`](CERTIFICATE-LIMIT-SHAPES.md)). `tools/AllAxioms.lean` checks
  every declaration of the library.
- **Independent check of the statements.** The seven main theorems are restated in four comparator
  pairs in [`CERWAudit/`](CERWAudit/), using mathlib alone.
  [leanprover/comparator](https://github.com/leanprover/comparator) checks that the solutions prove
  them with only the three standard axioms, through the Lean kernel and the independent nanoda
  kernel. See [`CERWAudit/README.md`](CERWAudit/README.md).
- **Kernel replay.** `tools/replay_kernel.sh` replays every declaration of `CERW`, and of the modules
  of Lattice-Probability it imports, in the Lean kernel.
- **Pinned statements and sources.** [`ledger/current.yaml`](ledger/current.yaml) pins the bytes of
  each statement of the paper by SHA-256, with the lines of the paper it states.
  `tools/check_frozen_types.py` checks the elaborated types of these statements and of the main
  theorems. The paper sources in [`paper/`](paper/) are pinned by SHA-256 in
  [`formalization.yaml`](formalization.yaml).
- **Continuous integration.** The **CI** workflow ([`build.yml`](.github/workflows/build.yml))
  builds the library and the comparator pairs, rejects any warning, and runs the checks listed under
  Building. The **Comparator audit** workflow ([`comparator.yml`](.github/workflows/comparator.yml))
  runs the comparator on the four pairs. Both run on pushes to `main` that change the Lean sources or
  the build configuration, and can be started from the
  [Actions page](https://github.com/nitromannitol/Centrally-Excited-Random-Walk/actions).

`CERW/` and `CERW.lean` contain 661 Lean files with 154,869 lines, built on mathlib and
Lattice-Probability. Both formalized sources are counted. The comparator sources under `CERWAudit/`
are 13 Lean files with 1,647 lines.

## Building

Install [elan](https://github.com/leanprover/elan); the toolchain, Lean `v4.35.0-rc2`, is pinned in
[`lean-toolchain`](lean-toolchain). From a clone:

```bash
lake exe cache get
lake build             # the library
lake build CERWAudit   # the comparator challenges and solutions
```

`import CERW` loads the development. The dependencies are fetched at these exact commits from
[`lake-manifest.json`](lake-manifest.json):

- mathlib: `https://github.com/leanprover-community/mathlib4` at
  `065356127b1dc0016f66b7283ce0ce2c4055aa55`.
- Lattice-Probability: `https://github.com/nitromannitol/Lattice-Probability` at
  `4813e841be22ce80bb1ad2d24ba606a63eb98b8a`.

The checks run by the continuous integration need Python 3.10 or later:

```bash
python3 -m venv .venv
. .venv/bin/activate
python -m pip install ./tools/leanform
python -m leanform_tools.verify .     # the two-author manuscript: manifest, coverage, axioms
python tools/verify_current.py        # the paper: manifest, coverage, axioms, documentation
lake env lean tools/AllAxioms.lean    # the axioms of every declaration
bash tools/replay_kernel.sh           # the kernel replay
lake env lean tools/FrozenTypes.lean
python tools/check_frozen_types.py    # the elaborated types of the frozen statements
```

To build the paper, run `latexmk -pdf centrally-excited-walks.tex` in `paper/`.

## Running the comparators

Each comparator pair has a configuration `CERWAudit/<Pair>/comparator.json` that permits exactly
`propext`, `Classical.choice` and `Quot.sound` and enables the nanoda kernel.
`bash CERWAudit/check_standalone.sh --vocabulary` checks that each challenge elaborates on mathlib
alone and that its vocabulary matches the solution's. [`CERWAudit/README.md`](CERWAudit/README.md)
gives the commands to run the comparator locally, and
[`comparator.yml`](.github/workflows/comparator.yml) pins the revisions of the tools. See
[`CONTRIBUTING.md`](CONTRIBUTING.md) for build conventions.

## Repository layout

```text
CERW.lean             the root module
CERW/
  MainTheorems.lean   the main theorems, stated in full
  LimitShapes/        the paper: its statements (Frozen/) and their proofs
  Frozen/             the statements of the two-author manuscript
  Model/              the walk, its law, local times, ranges and radii
  Support/, Generic/  the proofs and the general results they use
  Meta/               axiom reports
CERWAudit/            the mathlib-only comparator pairs
ledger/               statement hashes, paper lines and the paper excerpt beside each statement
paper/                centrally-excited-walks.tex, limit-shapes.tex, bibliography and figures
tools/                the checkers listed under Building
CORRESPONDENCE.md     paper and Lean, statement by statement
PROOF.md              the proofs and the formalization conventions
CERTIFICATE-LIMIT-SHAPES.md, CERTIFICATE.md
                      generated records of the toolchain, the build and each statement's axioms
```

## How this was built

The Lean code was written with AI assistance, using models from Anthropic (Claude) and, for
auxiliary proof work, DeepSeek, under the direction of Ahmed Bou-Rabee. Every proof is checked by
the Lean kernel. The models and tooling are disclosed in [`formalization.yaml`](formalization.yaml),
following the [mathlib-initiative](https://github.com/mathlib-initiative/formalization.yaml)
standard.

## Authors and citation

The Lean development is by **Ahmed Bou-Rabee**. To cite it, use [`CITATION.cff`](CITATION.cff).
The paper is by Ahmed Bou-Rabee, Tuan-Minh Nguyen, Yuval Peres and Arvind Singh.

## License

The Lean development is licensed under the Apache License 2.0; see [`LICENSE`](LICENSE).
The paper sources in [`paper/`](paper/) are included for reference and are not covered by this
licence.
