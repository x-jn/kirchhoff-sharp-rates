# Verification record

## Scope of the local checks

The following checks succeeded for the proof sources and locked dependencies
in this revision on 2026-12-26 UTC. The host was an Apple silicon
Mac. The project used one Lean thread. These results describe a local
incremental build.

* Lean 4.37.1 at `6be762c4573d467cf3159beda61a8e74cc269a36`
* Lake version 5.0.0-src+6be762c (Lean version 4.37.1)
* Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`

| Command | Observed result |
| --- | --- |
| `lake --no-build build +Mathlib:olean` | All pinned targets current |
| `lake build +Challenge:olean` | Successful, with 31 intentional placeholder warnings |
| `lake build +Kirchhoff.Sharp.Core:olean` | Realization from the certified connections and all its dependencies built |
| `lake build` | Successful, 8,576 Lake jobs including dependencies and reused results |
| `python3 scripts/check.py` | 1,045 reachable project proof modules. All 162 axiom checks passed |

The default build target is `Solution`. It includes the proof modules
in the [theorem map](THEOREMS.md). The entry point for arbitrary power
and logarithm is `Kirchhoff.Sharp.power_log_string`. The comparison
configuration names 31 theorems, all of which occur in the axiom report.
The two earlier Gevrey necessity results are explicitly attributed in
[Sources and changes](UPSTREAM.md).

The source check traversed every project import of `Solution` and
found no path to `Challenge`. It checked for unfinished proofs, additional
axioms and native decision calls in the proof modules. The separate
statement module imports Mathlib. It contains one placeholder for each
comparison target. The transitive `#print axioms` reports for the proved
results used only members of `{propext, Classical.choice, Quot.sound}`.

## Reading the results

The axiom check concerns the mathematical statements actually expressed
in Lean. The correspondence with the text requires a separate reading.
[Theorem map](THEOREMS.md) records that correspondence, including the
different quantifiers on the two universal lower bounds. Automated
readings checked the physical equation, the conversion from frequency
to eigenvalue, the schedules, the moment estimates and the terminal
trace. No line-by-line human review is claimed.

On this host `lake check --paranoid` exited with code 2 before checking
the project. The `bwrap` sandbox requires Linux namespaces. The local
build and axiom reports above therefore give no sandbox result. Registry
verification, independent kernel runs and external peer review are
separate from these checks. The [README](README.md) gives the commands
for repeating the build, inspecting all listed axiom dependencies and
comparing statements.

## Manuscript

Three pdfLaTeX passes with shell escape disabled produced a 67-page
PDF. A separate extraction of the manuscript-only archive and three
more passes produced a byte-identical PDF with the same TeX Live 2026
installation. The archive has 15 TeX sources. The reproduction script
is [scripts/package.py](scripts/package.py). SHA-256 digests of the
checked files follow.

| File | SHA-256 |
| --- | --- |
| `paper/rates.pdf` | `4ed21b8340821928d3f8cc24d7ad9361cee0ef7a5ba47e294590e1c3f47875e1` |
| `rates-hexagon.zip` | `7c6d51cc59f62a890dfd64e3558dc1b5049e2d5128187e6e04c4a039d535cec0` |
| `comparator.json` | `a7ae909314175c8ca61470bd4d822756b982e97be94fd59e9647281c88a7f6dc` |
| `lake-manifest.json` | `4a48d5ef0ee1e7028b23bcea3f35a64e3058756651a6d25c37ad63fbbd91b1bd` |
