[![Lean CI](https://github.com/h-lu/robust-wave-observability-geometry/actions/workflows/lean.yml/badge.svg)](https://github.com/h-lu/robust-wave-observability-geometry/actions/workflows/lean.yml)

# Robust wave observability for time-dependent potentials and the geometry of invisible solutions

**Haibo Lu · Shanghai Institute of Technology**

[Read the 56-page paper](paper.pdf) · [Standalone LaTeX](paper.tex) · [Reproducibility package](artifacts/reproduction.zip) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25826263) · [Hexagon](https://hexagonmath.org/2612.13099v1)

## Research problem

A free wave can be observable under the geometric control condition and yet become invisible after a real time-dependent potential is introduced. The counterexamples of [Liao, Lü, Zhang and Zheng](https://arxiv.org/abs/2610.25327v3) motivate finding a geometric condition that actually characterizes robustness under arbitrary bounded potentials.

## Principal results

- **Theorem 1.1.** On a smooth compact Riemannian manifold of dimension at least two, with empty or smooth weakly convex Dirichlet boundary, the strict geometric multiplier inequalities characterize robust internal observability with a fixed relatively compact observation subwindow chosen before the potential bound. If they fail, real smooth potential–wave pairs can be constructed that are exactly invisible near any prescribed compact measurement subset.
- The positive estimate has cost bounded by $C\exp(CM^{2/3})$ for a potential satisfying $\|V\|_\infty\le M$. The construction relates failure to the geometry of invisible solutions.
- **Theorem 1.2.** For observation outside an interior compact convex body with diameter $L$ and circumradius $R$, free observability holds exactly for $T>L$; robustness on every bounded potential ball holds exactly for $T>L$ and $T\ge 2R$. Robustness with a margin holds for $T>2R$.
- **Theorems 2.4, 13.1 and 14.1.** The paper treats moving observation under specified boundary conditions, provides sharp worst-case time asymptotics for connected windows in the disk, and proves a matching logarithmic cost order in suitable Euclidean observation geometries.

The main equivalence is a classification **with a measurement margin**; arbitrary fixed open windows without a margin, general nonconvex physical walls, and some individual optimal observation times remain open.

## Lean formalization

All five numbered principal theorems have complete Lean proofs, using the original audited statements:

| Paper | Formalized result | Lean target |
| --- | --- | --- |
| 1.1 | Robust stationary observation with a fixed margin, quantitative upper cost and exact smooth invisible-solution failure | `RobustWave.theorem_1_1` |
| 1.2 | Exact exterior thresholds and critical-time behavior for convex bodies | `RobustWave.theorem_1_2` |
| 2.4 | Moving observation, measured-wall energy estimates and invisible-solution realization | `RobustWave.theorem_2_4` |
| 13.1 | Worst-case time asymptotics in the disk, including the uniform lower bound | `RobustWave.theorem_13_1` |
| 14.1 | Sharp logarithmic cost lower bound for both signed potential bands and their entire periodic subclass | `RobustWave.theorem_14_1` |

The exact five-target export passed the local standard Comparator, Lean kernel, Con-Ron (83,875 declarations), and NanoDa, with only the three standard axioms. Hosted CI status is shown above; local replay is not a claim of registry acceptance. See the [Lean project](formalization/README.md), [frozen comparison input](formalization/Challenge.lean), and [proof root](formalization/Solution.lean). The article's stated limitations are unchanged.

## Reproduction

The analytical arguments are accompanied by finite local symbolic and numerical consistency tests. They are not a PDE simulation or independent formal verification. From the repository root:

    cd reproduction
    bash scripts/build.sh
    python3 -B scripts/check_wave.py
    python3 -B scripts/check_disk.py
    python3 -B scripts/check_layers.py
    python3 -B scripts/check_profiles.py
    python3 -B scripts/check_changes.py
    python3 -B scripts/check_r2.py

Dependencies are listed in reproduction/requirements.txt. The frozen internal three-stage review had no mandatory revisions. The disclosure was standardized with the scientific statements unchanged; the paper has not undergone external peer review.

See [license and scope](PAPER-LICENSE.md).
