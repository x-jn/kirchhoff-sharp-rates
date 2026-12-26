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
| `python3 scripts/check.py` | 1,045 reachable project proof modules. All 188 axiom checks passed |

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

An additional Lean inventory collected the axiom dependencies of all
31,500 declarations in the 1,045 project modules, including 23,652
theorems. It found no project axiom, no inaccessible declaration and no
dependency outside the same three permitted axioms.

## Comparing the exports

On the [first public revision](https://github.com/x-jn/kirchhoff-sharp-rates/tree/5d4821c39f0c2daaadfecf8fc1a7a0fe173f30a3),
Lake Comparator 0.1.0 accepted all 31 configured statements. The
statement and axiom checks succeeded, as did the default Lean kernel
replay. This comparison used separate `leanexport` outputs from the
already built modules. The Solution export included the 162 roots in
the original theorem map. The comparison still targeted the 31 statements
in `comparator.json`. The local run used no Linux sandbox.
The bundled `con-ron` checker also accepted the two exports in
verified comparison mode with one worker.

This revision changes one Lean documentation comment and leaves all
declarations and the comparison configuration unchanged. We also compared
the elaborated types, definition bodies where applicable and direct
project references of 145 selected declarations in the statement and
proof environments. All 145 fingerprints agreed. The expanded map lists
188 results for the separate axiom check. An axiom report is distinct
from a kernel replay or a comparison against an independent statement.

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
is [scripts/package.py](scripts/package.py).

All 15 files in the [Hexagon version 1 source](https://hexagonmath.org/src/2612.08138v1)
matched their counterparts in `paper/` byte for byte. Hexagon packages
the files in its own ZIP. The [online PDF](https://hexagonmath.org/pdf/2612.08138v1)
has the same 67 pages. Text extracted by `pdftotext -layout` agrees
page by page after ignoring whitespace and the added Hexagon identifier
on the first page. SHA-256 digests of the local files follow.

| File | SHA-256 |
| --- | --- |
| `paper/rates.pdf` | `4ed21b8340821928d3f8cc24d7ad9361cee0ef7a5ba47e294590e1c3f47875e1` |
| `rates-hexagon.zip` | `7c6d51cc59f62a890dfd64e3558dc1b5049e2d5128187e6e04c4a039d535cec0` |
| `comparator.json` | `a7ae909314175c8ca61470bd4d822756b982e97be94fd59e9647281c88a7f6dc` |
| `lake-manifest.json` | `4a48d5ef0ee1e7028b23bcea3f35a64e3058756651a6d25c37ad63fbbd91b1bd` |
