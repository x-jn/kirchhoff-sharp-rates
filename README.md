# Optimal blow-up rates and spectral regularity for the classical Kirchhoff string

Jianuo Xu

[Hexagon 2612.08138v1](https://hexagonmath.org/2612.08138v1) · [Paper](paper/rates.pdf) · [TeX](paper/rates.tex) · [Theorem map](THEOREMS.md) · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Verification](VERIFICATION.md)

For the real unforced string on $(0,\pi)$ with zero boundary values we study

$$
u_{tt}+\left(1+\int_0^\pi |u_x|^2\,dx\right)Au=0,
\qquad A=-\partial_{xx}.
$$

The frequencies are the positive integers. With the normalized sine coefficients
$q_n,p_n$ of displacement and velocity, put $E_n=n^2 q_n^2+p_n^2$,
$Z_\sigma=\sum_{n\ge1} n^{4\sigma}E_n$, $M^2=Z_{1/2}$ and
$I(h)=\int_0^{T-h} M(t)^2\,dt$, where $h=T-t$ is remaining physical time.

## Main results

For each real $s>1$ there are data of finite positive Gevrey-$s$ radius
whose unique smooth solution has finite maximal lifetime $T$ and
$M(T-h)\asymp h^{-s/(s-1)}$. More generally, fix $0<\gamma<1$
and any real $b$. For the spectral weight $\phi(n)=n^\gamma\log^b(e+n)$, put

$$
f(h)=h^{-1/(1-\gamma)}\log^{b/(1-\gamma)}(1/h).
$$

* A single solution has $M(T-h)\asymp f(h)$, $I(h)\asymp h f(h)^2$
  and $Z_\sigma(T-h)\asymp f(h)^{4\sigma}$ for every $\sigma>0$.
  The estimates hold throughout a final interval. Its length and
  the constants may depend on the moment order.
* For **every** smooth solution with $M$ unbounded on a finite
  interval and $\sum_n e^{2r\phi(n)}E_n(0)<\infty$ for some $r>0$,
  the lower limit of $I(h)/(h f(h)^2)$ and the upper limit of
  $M(T-h)/f(h)$ are positive. This proves optimality of both exponents.
  The two limits have different quantifiers. Sharp numerical coefficients
  for the equation remain open.
* The examples have doubled energy $2\,002\,000$. The weak terminal
  trace is smooth and loses at least $1\,001\,000$ units of doubled
  energy. No sequence approaching $T$ converges strongly in the energy
  space. The initial pair, all smooth states and the terminal pair have a
  common positive admissible radius and a common finite upper cutoff.
  All smooth states share the full set of admissible radii, including
  the critical radius when it is admissible. Equality of the initial and
  terminal radii remains open.

## A test on the integer spectrum

Let $v_n$ be the desired weight at frequency $n$, write $W_n=v_n/n$
and assume $v_1>0$. The paper characterizes representability by the
quadratic waiting-time test on a geometric grid. Its intrinsic conditions
are

1. $v_{bn}\ge 2v_n$ for some integer $b\ge2$ and every $n\ge1$.
2. $W_m\le C W_n$ for a fixed positive $C$ whenever $m\ge n\ge1$.
3. For each $\varepsilon>0$ there is $B>0$ such that for all positive
   integers $m,n$ with $\log m\ge Bv_n$ one has
   $(\log m)W_m\le\varepsilon W_n$.

These hypotheses imply convergence of the series defining
$Q_v(x)=\sum_{n>x}v_n/n^2$. The constructed solution has
$h\asymp Q_v(M(T-h))\asymp Q_v(N(h))$, where $N(h)$ is the frequency
cutoff determined by $I(h)$ in Theorem 37. For every smooth solution
on a finite interval with unbounded $M$ and positive initial radius at
$v$, the universal estimate is $h\gtrsim Q_v(N(h))$ for all sufficiently
small $h>0$. Here one fixes an admitted radius $r>0$, a cutoff parameter
$0<z<4r$ and a logarithmic floor parameter $K_0\ge 0$. The paper gives
criteria for inverting multiplicative estimates and treats examples
at every finite logarithmic depth. The criterion concerns a particular
transfer argument. A classification of all weights admitting blow-up
is open.

## Reading the formalization

Start with [the independent statements](Challenge.lean). The zero-based
mode index `i` has physical frequency `i+1`. The real supremum in `radius`
is used with lower and upper witnesses or a proved positive supremum.
Arbitrarily large admissible radii are treated separately. `Comparable`
uses eventual two-sided inequalities. A frequent assertion in the
right-hand filter at zero means it holds for arbitrarily small positive
remaining times.

* [Core](Kirchhoff/Sharp/Core.lean) joins the verified connecting orbits
  to the [schedule theorem](Kirchhoff/Gevrey/ScaleFull.lean) and the
  physical [realization argument](Kirchhoff/Sharp/Universal.lean).
* [Necessary estimates](Kirchhoff/Sharp/NecessaryAll.lean) and the
  [integer tail](Kirchhoff/Sharp/InverseIntegerString.lean) describe
  what the initial spectrum forces.
* [Weak traces](Kirchhoff/Sharp/WeakTraceVirialPower.lean) and the
  [terminal moment criterion](Kirchhoff/Sharp/AsymptoticPrefixTailCriterion.lean)
  separate loss of energy from growth of high moments.
* [Sources and changes](UPSTREAM.md) distinguishes the earlier Gevrey and
  unforced-string results from the present work.

## Reproduction

Use [Elan](https://github.com/leanprover/elan), Python 3 and the supplied
Lean 4.37.1 toolchain and Lake manifest. From the repository root run

```sh
lake exe cache get
lake build
python3 scripts/check.py
lake build Challenge
```

The first step obtains the Mathlib cache. It may be omitted when the pinned
cache is present. The default target builds `Solution` and all proof sources.
Checking the interval certificates dominates the first build. On a
memory-constrained machine set `LEAN_NUM_THREADS=1`. The Python script
uses the standard library and Lean. It checks the source layout and
invokes `#print axioms` for the results linked from the theorem map.
Each reported dependency must be among `propext`, `Classical.choice`
and `Quot.sound`.

[Challenge](Challenge.lean) imports Mathlib only. The 31 selected
statements have intentional placeholders, with a warning for each.
[Solution](Solution.lean) and its imports are independent of this
module. On a Linux host supporting the Lake sandbox, run

```sh
lake comparator --config comparator.json
```

For the paper run pdfLaTeX three times in [paper](paper/).

```sh
cd paper
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error rates.tex || exit 1
done
```

To reproduce the manuscript-only ZIP, run `python3 scripts/package.py`
from the repository root. It writes `rates-hexagon.zip` in the current
directory. The archive contains `rates.tex` and the fourteen sections
it loads. The PDF, Lean sources and verification materials stay outside
the archive. The recorded ZIP digest was obtained with Python 3.13.5
and zlib 1.2.12. Other compression libraries may produce different bytes.

## Authorship and licence

Jianuo Xu set the problem, the target estimates and the starting
constructions. OpenAI Codex was used extensively for the research,
mathematical arguments, literature checks, proof generation and repair,
writing and verification. Most of the new text and proof code was
AI-generated. The automated checks and independent agent readings
provide no evidence of a line-by-line human review.
[Project metadata](formalization.yaml) describes the scope and sources.

© 2026 Jianuo Xu. The original paper, proofs and supporting scripts are
licensed under [CC BY 4.0](LICENSE). Adaptations are credited in
[UPSTREAM.md](UPSTREAM.md). Dependencies retain their own licences.
