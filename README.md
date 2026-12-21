# Additive energy of $(\log X)^2$-smooth numbers

**Rob Sneiderman** · [Preprint](paper/SmoothEnergy.pdf) · [LaTeX](paper/SmoothEnergy.tex) · [Theorem in Lean](SmoothEnergy.lean#L5115) · [Verification](verification/README.md) · [Citation](CITATION.cff)

[![Lean](https://github.com/Robby955/SmoothEnergy/actions/workflows/lean.yml/badge.svg)](https://github.com/Robby955/SmoothEnergy/actions/workflows/lean.yml)

How often can two pairs of smooth numbers have the same sum? Let $S(X,y)$ consist of the positive integers at most $X$ with all prime factors at most $y$. Write $\Psi(X,y)=|S(X,y)|$ and let $E(X,y)$ count ordered quadruples in $S(X,y)^4$ satisfying $a+b=c+d$, including repetitions.

## Theorem

For each $\varepsilon>0$ and all sufficiently large real $X$,

$$
E\bigl(X,(\log X)^2\bigr)
\le \Psi\bigl(X,(\log X)^2\bigr)^3 X^{-3/46+\varepsilon}.
$$

For example, taking $\varepsilon=1/4600$ gives a [fixed saving](StatementAudit.lean#L17) of $13/200$. The theorem gives no explicit threshold for $X$.

[Harper, Matthiesen and Shparlinski](https://arxiv.org/abs/2612.05935) prove a saving of $\exp(-\delta\log X/\log\log X)$ over the elementary bound $\Psi(X,y)^3$ in a wider range. After Theorem 1.1 they discuss a fixed power saving at logarithmic cutoffs. The result here gives an explicit exponent at $y=(\log X)^2$. In terms of $X$, the upper bound is $X^{33/23+o(1)}$. The conjectured scale at this cutoff is $X^{1+o(1)}$.

## The argument

Choose a squarefree divisor $q$ of $d$ and factor $a=uv$. A weighted incidence bound counts solutions of $uv+b\equiv c\pmod q$ one prime at a time. For the integer equation, the quotient $z=(uv+b-c)/q$ must itself be smooth. Counting pairs that satisfy this extra condition introduces the energy at a smaller height.

The powers of the two residue class sizes cancel in Lemma 6. Summing over $q$ gives the recurrence in the paper, valid for $y=(\log X)^{2+o(1)}$,

$$
E(X,y)\le X^{43/30+o(1)}+X^{11/8+o(1)}E(\sqrt X,y)^{1/12}.
$$

The cutoff $y$ stays fixed when the height changes. Iterating sends an exponent $\beta$ for the energy to $11/8+\beta/24$, whose fixed point is $33/23$.

## Reading the formal proof

The main declaration is `SmoothEnergy.Tree.Rise.square_log`. [StatementAudit.lean](StatementAudit.lean) expands the definition and expresses the concrete corollary as four nested sums.

| Step | Lean declaration in `SmoothEnergy.Tree` |
|---|---|
| Prime-field incidence estimate | [`prime_mix`](SmoothEnergy.lean#L2778) |
| Squarefree moduli and projection weights | [`Rise.tensor`](SmoothEnergy.lean#L4384) |
| Counting divisors of nonzero differences | [`Exact.total_sum`](SmoothEnergy.lean#L3415) |
| Keeping the smooth quotient | [`Rise.lift_young`](SmoothEnergy.lean#L4274) and [`Rise.block_count`](SmoothEnergy.lean#L4763) |
| Preserving the cutoff and iterating | [`Rise.recut`](SmoothEnergy.lean#L4928), [`Rise.improve`](SmoothEnergy.lean#L4989) and [`Rise.path`](SmoothEnergy.lean#L5065) |

Lean proves Theorem 1. The formal proof takes $q$ at scale $X^\rho$ with $\rho<1/2$ and uses a preliminary estimate for small $d$. The paper uses $\rho=1/2$ and absorbs that contribution directly. The displayed recurrence in this form and the comparison with Bourgain's estimate in Section 5 are arguments in the paper.

## Reproduce the checks

With [Elan](https://github.com/leanprover/elan) and Git installed, run from the repository root

```sh
bash verify.sh
```

The script fetches the required Mathlib cache, builds the proof with the [pinned Lean toolchain](lean-toolchain), checks the expanded statement and replays both modules with Lean's kernel. [Verification records](verification/README.md) include a separate proof export checked by Lean4Lean, Nanoda and Lean's default kernel.

To build the paper with TeX Live, run `latexmk -pdf -cd paper/SmoothEnergy.tex`.

## Attribution

The [paper](paper/SmoothEnergy.pdf) gives the mathematical sources, including the smooth-divisor argument of Harper, Matthiesen and Shparlinski and the collision estimate of Roche-Newton, Rudnev and Shkredov. OpenAI Codex was used to develop the argument, write the Lean proofs, search the literature and draft the manuscript.
