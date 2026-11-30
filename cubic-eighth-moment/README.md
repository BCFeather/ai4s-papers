# Cubic eighth moment: partial results and two obstructions

- `cubic-eighth-moment-note.pdf` — the note (10 pages). It states partial results and two obstructions; it does **not** prove the target inequality.
- `CubicEighthMoment.lean` — the Lean 4 artifact described in Section 7 of the note: 6,986 lines, 564 declarations, no `sorry`, no `axiom` declaration.

Both files are archival copies. Reproducing the claims takes five more modules that are **not** in this repository; the procedure below says exactly which.

## What is needed

| Item | Value |
| --- | --- |
| Lean toolchain | `leanprover/lean4:v4.36.0` |
| Mathlib | `leanprover-community/mathlib4` at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Build tool | Lake (bundled with the toolchain) |
| Support modules | `Conjectures.Cuts.Task7952ebc7a3d159eb220e9954` (21,104 B), `Conjectures.Cuts.Taskdda5bdac590d63962e81a07e` (39,798 B), `Conjectures.Cuts.Task6714f23562a7153bc9829e85` (44,444 B), `Conjectures.Cuts.Taskc54ac21ff37eacae844d0dfc` (8,150 B), `Conjectures.Goldbach.CubicFixedLinearDefect` (20,879 B) |

The support modules come from the same Goldbach workspace the artifact was developed in, at the paths `lean/Conjectures/Cuts/*.lean` and `lean/Conjectures/Goldbach/CubicFixedLinearDefect.lean`. Ask for them, or copy them from that workspace; nothing else is needed beyond Mathlib.

## Why the file name matters

A Lean module's name is its path, and the note's Appendix A cites the artifact as `Conjectures.Cuts.Task98e77cf508c112c342549166`. Inside, the file opens its own namespaces (`GoldbachCubicDifferenceSupport`, `GoldbachCubicShortWindow`, `GoldbachCubicSelectedPairs`), so the declarations themselves keep their names under any file name; what breaks on a rename is the `import` line, not the proofs. To build it, put the file back at

```
lean/Conjectures/Cuts/Task98e77cf508c112c342549166.lean
```

and `import` it under that name. `CubicEighthMoment.lean` in this folder is the same bytes, renamed for readability; a rename is harmless for reading, not for building.

## Reconstruction

```bash
mkdir ea-note && cd ea-note
# lean-toolchain
printf 'leanprover/lean4:v4.36.0\n' > lean-toolchain
# lakefile.toml
cat > lakefile.toml <<'EOF'
name = "conjectures"
defaultTargets = ["Conjectures"]

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

[[lean_lib]]
name = "Conjectures"
globs = ["Conjectures.+"]

[lean_lib.leanOptions]
autoImplicit = false
relaxedAutoImplicit = false
maxSynthPendingDepth = 3
pp.unicode.fun = true
maxHeartbeats = 4000000
EOF
lake exe cache get
```

The five options above are the ones the frozen run used. `autoImplicit = false` in particular is not cosmetic: with the default setting the file elaborates differently and some proofs change meaning.

Then place the six `.lean` files under `Conjectures/` (five support modules plus the artifact, restored to its original name), and build:

```bash
lake build Conjectures.Cuts.Task98e77cf508c112c342549166
```

Expect exit code zero and no diagnostics. The frozen run additionally treated warnings as errors (`-DwarningAsError=true`).

## What to check

1. **No holes.** `grep -c 'sorry' Conjectures/Cuts/Task98e77cf508c112c342549166.lean` returns 0, and the file contains no `axiom` declaration.
2. **Axioms.** `#print axioms` on any of the twelve declarations listed in Appendix A of the note reports at most `propext`, `Classical.choice`, `Quot.sound`; a transitive audit over all 564 declarations reports nothing else.
3. **The target is not proved.** `FrozenStatement` appears only in the conclusions of `frozen_of_middle_cubic_large_values` and `frozen_of_interior_cubic_peaks`, both of which take a hypothesis. There is no theorem whose type is `FrozenStatement` unconditionally; check this before quoting the artifact as a proof of the eighth moment bound.

## Rebuilding the PDF

`pdflatex` twice on `cubic-eighth-moment-note.tex`. Packages used: `amsmath`, `amssymb`, `amsthm`, `mathtools`, `geometry`, `microtype`, `booktabs`, `enumitem`, `hyperref`, all standard in TeX Live and MiKTeX. Fonts stay at the Computer Modern defaults. The source is not in this folder; ask if you need it.
