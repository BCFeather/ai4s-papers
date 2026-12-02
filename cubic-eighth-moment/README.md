# Cubic eighth moment: partial results, an equivalence, and a catalogue of obstructions

Second version, 2 December 2026. The target inequality is **not** proved here.

## What is in this folder

| Path | What it is |
| --- | --- |
| `cubic-eighth-moment-note.pdf` | The note, 15 pages. Sections 2--7 are the machine-checked first version; Sections 8--12 are the new second-version material and are **not** formalised. |
| `cubic-eighth-moment-note.tex` | LaTeX source of the note. `pdflatex` twice rebuilds the PDF. |
| `lean/` | A self-contained Lake project: the artifact plus the five modules it imports. This is everything needed to build. |

## What the note claims

Machine-checked (Sections 2--7, first version):

- a second-moment bound for the harmonic excess;
- an unconditional top-band bound of exactly the target shape;
- an exact decomposition isolating the one residual band, and the reduction of the frozen statement to that band;
- two counterexamples to defect-count pricing.

Not machine-checked (Sections 8--12, second version):

- **Theorem 8.1.** The frozen restrictions are free: `F <= I8 <= F + C(P,delta) M^delta N^5`. The frozen problem is therefore equivalent, up to `M^delta`, to the full univariate eighth-moment estimate.
- **Theorem 9.2.** Unconditional `I8 <= C(P,delta) M^delta N^6`.
- **Proposition 8.2.** The equal-linear-and-cubic two-equation count is `<= C(P,delta) M^delta N^5`.
- **Section 10.** Numerical calibration: the exact count on dense Bose--Chowla Sidon supports grows like `N^4.127` with error `0.085`, and `I8/(X N^5)` falls from `0.992` to `0.0966` between `N=10` and `N=80`.
- **Sections 11--12.** Eight obstructions, and the observation that three independent routes fail for the same reason: the hypotheses are lower bounds on the difference set, every counting tool is an upper bound in it.

## Reproducing the Lean artifact

Requires: `elan` (or any Lean 4.36.0 toolchain), `git`, about 6 GB of disk for Mathlib.

```bash
git clone https://github.com/BCFeather/ai4s-papers.git
cd ai4s-papers/cubic-eighth-moment/lean
lake exe cache get          # downloads prebuilt Mathlib oleans
lake build Conjectures.Cuts.Task98e77cf508c112c342549166
```

Pinned versions:

| Item | Value |
| --- | --- |
| Lean | `leanprover/lean4:v4.36.0` (`lean/lean-toolchain`) |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lean/lakefile.toml`) |
| Options | `autoImplicit=false`, `relaxedAutoImplicit=false`, `maxSynthPendingDepth=3`, `pp.unicode.fun=true`, `maxHeartbeats=4000000` |

Expected: exit code zero. The frozen run reported 18,261 jobs for the full library and no diagnostics beyond lint warnings. Do **not** build with `-DwarningAsError=true`; the artifact is clean of `sorry` and `axiom` but not of lint noise.

## About the file name

A Lean module's name is its path. The note's Appendix A cites the artifact as `Conjectures.Cuts.Task98e77cf508c112c342549166`, so the file is stored at exactly

```
lean/Conjectures/Cuts/Task98e77cf508c112c342549166.lean
```

Renaming it breaks the four `import` lines of every consumer and the module name of the artifact itself, even though the namespaces inside (`GoldbachCubicDifferenceSupport`, `GoldbachCubicShortWindow`, `GoldbachCubicSelectedPairs`) would survive. This is why the file is not given a prettier name: the identifier comes from the Goldbach platform, not from the mathematics. All other module names in `lean/Conjectures/` are likewise the platform's identifiers, and they must keep their paths for the same reason.

## What to check

1. **No holes.**
   `grep -c sorry lean/Conjectures/Cuts/Task98e77cf508c112c342549166.lean` returns 0, and there is no `axiom` declaration.
2. **Axioms.** `#print axioms` on any declaration cited in Appendix A reports at most `propext`, `Classical.choice`, `Quot.sound`.
3. **The target is not proved.** `FrozenStatement` occurs only as the *conclusion* of `frozen_of_middle_cubic_large_values` (line 5032), `frozen_of_interior_cubic_peaks` (line 6952) and `frozen_of_interior_cubic_harmonic_magnitude` (line 7200), each of which takes a hypothesis. There is no declaration whose type is `FrozenStatement` outright. Check this before quoting the artifact as a proof of the eighth-moment bound.
4. **Two refuted hypotheses.** `InteriorCubicHarmonicLower` (line 7086) and `InteriorCubicHarmonicMagnitude` (line 7122) are statements that the development *disproves*; they are kept in the file as documentation of the route that failed, with their counterexamples in Section 11 of the note.

## Rebuilding the PDF

```bash
pdflatex -interaction=nonstopmode cubic-eighth-moment-note.tex
pdflatex -interaction=nonstopmode cubic-eighth-moment-note.tex
```

Packages: `amsmath`, `amssymb`, `amsthm`, `mathtools`, `geometry`, `microtype`, `booktabs`, `enumitem`, `hyperref` — all standard in TeX Live and MiKTeX. Fonts stay at the Computer Modern defaults. Produces 15 pages with no warnings.
