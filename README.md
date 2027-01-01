# A sharp decay dichotomy for the Korteweg–de Vries equation at critical lengths

[![Lean formal verification](https://github.com/h-lu/kdv-critical-length-decay-dichotomy/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/kdv-critical-length-decay-dichotomy/actions/runs/52650325744)

**Formalization scope:** 49 selected targets passed official verification, including the fixed-length and all-critical-length dichotomies. Five retain the explicit external complex Schanuel hypothesis; see [exact targets](formalization/TARGETS.tsv). [official run](https://github.com/h-lu/kdv-critical-length-decay-dichotomy/actions/runs/52650325744).

**Haibo Lu · Shanghai Institute of Technology**

[Paper (PDF, 29 pages)](manuscript/kdv-mainline.pdf) ·
[LaTeX source](manuscript/kdv-mainline.tex) · [Proof map](docs/PROOF-MAP.md) ·
[Reproduction](REPRODUCE.md) · [Zenodo preprint · DOI 10.5281/zenodo.25709057](https://doi.org/10.5281/zenodo.25709057) · [Hexagon preprint](https://hexagonmath.org/2612.10109v1)

## Lean formalization



[Lean source and verification workflow](formalization/README.md) ·
[Exact 49 formalization targets](formalization/TARGETS.tsv).

The targets cover the fixed-length and all-critical-length decay dichotomies,
unconditional families, energy and spectral analysis, finite-dimensional
reduction, boundary observations and quartic loss, optimal uniform decay,
individual low-dimensional limits, and the first mixed critical length.
Five statements retain the explicit complex Schanuel hypothesis.

## Research problem

Consider the unforced real Korteweg–de Vries equation on an interval:

$$
u_t+u_x+u_{xxx}+u u_x=0,
\qquad
u(t,0)=u(t,L)=u_x(t,L)=0.
$$

Its squared $L^2$ norm decreases at rate $|u_x(t,0)|^2$. At the critical
lengths

$$
L=2\pi\sqrt{N/3},\qquad N=k^2+kl+l^2,\quad k,l\in\mathbb{Z}_{>0},
$$

the linearized system has nonzero undamped periodic modes forming a
finite-dimensional real space $M$. A diagonal pair produces a stationary
direction; an off-diagonal pair and its reverse produce an oscillatory
plane. The question is how nonlinearity dissipates these modes, which
small solutions decay exponentially rather than polynomially, and whether
the decay exponent and leading coefficient are optimal.

Niu and Xiang identified open issues for odd-dimensional undamped spaces
and the two even-dimensional classes in
[arXiv:2501.13640v2, §2.4.5](https://arxiv.org/html/2501.13640v2#S2.SS4).
This paper investigates the full nonlinear equation at a fixed critical
length, with an actual real $L^2$ energy solution.

## Main results

### 1. Exact small-data dichotomy (Theorem 1.1)

**The theorem covering every critical length assumes the external complex
Schanuel theorem** in the cited OpenAI December 11, 2026 release:
[mathematical statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Schanuels-conjecture-December-11-2026/build/main.tex)
and [Lean declaration](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean).
This is an explicitly identified external premise, not a result proved
by this manuscript.

For each fixed critical $L$, let $P,Q$ be the orthogonal projections onto
$M$ and $M^\perp$. The sufficiently small exponentially decaying initial
states form a locally invariant real analytic graph $Pu_0=\gamma(Qu_0)$,
where $\gamma(0)=D\gamma(0)=0$. Put
$r_0=\|Pu_0-\gamma(Qu_0)\|$. The paper proves, with constants depending on
the length,

$$
\|u(t)\|\le \frac{C\|u_0\|}{\sqrt{1+t\|u_0\|^2}},\qquad
\frac{c_0r_0}{\sqrt{1+tr_0^2}}\le \|u(t)\|
\le C\left(\frac{r_0}{\sqrt{1+tr_0^2}}+e^{-\omega t}\|u_0\|\right).
$$

Every fixed sufficiently small datum off the fast graph therefore has
norm comparable to $t^{-1/2}$ and energy comparable to $t^{-1}$. A
two-period boundary-trace comparison establishes the quartic energy-loss
estimate and gives a mechanism separating fast and slow data.

### 2. Unconditional results and explicit families (Corollary 1.2)

At a given critical length the same result holds **without** the
external Schanuel premise whenever the doubled-frequency response
$\Gamma_{2p}$ is nonzero for every positive undamped frequency $p$.

* The condition is vacuous for a lone stationary mode.
* All **33** positive-frequency tests at the following **12** values of $N$
  are verified by interval arithmetic:
  $7,21,91,93,147,273,7203,11419,27979,40719,447811,714717675$.
* For every integer $m\ge 1$, three infinite sequences of distinct
  critical lengths satisfy the test without Schanuel. Two have
  dimension $2m$ (one in each even-dimensional class); the third is
  mixed with dimension $2m+1$. In each sequence the undamped frequency
  set is constant.

See the [table of tests](evidence/doubles.tsv), [source comparison](evidence/SOURCES.md)
and Appendix B of the paper.

### 3. Optimal uniform coefficient and individual decay

For a sufficiently small fixed initial ball of radius $r>0$, the paper
determines

$$
\lim_{t\to\infty}\sqrt{t}\sup_{\|u_0\|\le r}\|u(t)\|=C_L\in(0,\infty).
$$

The rescaled reachable states converge to the closure of the time-one
image of a homogeneous cubic equation on $M$. The resulting optimization
identifies the optimal uniform leading coefficient, rather than merely
an upper bound.

### 4. The first mixed critical length, $14\pi$

The first mixed length has $N=147$ and a stationary direction together
with an oscillatory plane. The complete classification of individual
limits of $\sqrt{t}\|u(t)\|$ through dimension three gives at $14\pi$
the zero limit on the fast graph and three positive attainable limits:

| Type | Positive limit |
| --- | ---: |
| Stationary | 3 |
| Mixed | 259.68466… |
| Oscillatory | 285.67899… |

All three occur for arbitrarily small initial data. The last is also
the optimum uniform coefficient $C_{14\pi}$.

## Mathematical scope

The results address the real, unforced energy solution with the specified
boundary conditions and sufficiently small $L^2$ data for a **fixed**
length. The general all-length statement is conditional on the named
external result; the twelve lengths and infinite families above are
unconditional. The individual leading-limit classification is complete
only when $\dim M\le3$. Higher-dimensional conclusions include the
sharp exponent, uniform leading optimum, stationary energy selection
where applicable and selected attainable limits, not a full
classification of all individual motions.

## Reproduction and sources

* [Proof map](docs/PROOF-MAP.md) and [primary-source record](evidence/SOURCES.md)
* [33 indexed tests](evidence/doubles.tsv) and [table comparison](evidence/table-check.txt)
* [Reproduction guide](REPRODUCE.md), [original checked data digests](evidence/REUSED.sha256)
  and [release manifest](MANIFEST.sha256)

The interval arithmetic records accompany the mathematical arguments.
The TeX manuscript and figures are provided directly; no external
computation is needed to compile the paper.

The manuscript and original figures are [CC BY 4.0](PAPER-LICENSE.md).
The paper includes its standard AI-use disclosure.
