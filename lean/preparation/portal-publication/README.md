# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can cyclic symmetry increase the local dimension needed for maximal Bell violation?

## Original statement

    Does there exist a finite Bell scenario with $N\ge 3$ parties, $m\ge 2$ settings per party and $n\ge 2$ outcomes per setting, and a real Bell functional $I_\beta$ invariant under the one-step cyclic permutation of the parties, with the following properties?
    
    - Its global quantum maximum $q$ over all finite-dimensional strategies strictly exceeds the local bound.
    - There is a positive integer $d$ and a strategy of local dimension $d$ attaining $q$. Every strategy of smaller positive local dimension has value strictly below $q$.
    - Every cyclically invariant strategy of local dimension $d$ has value strictly below $q$. Some cyclically invariant strategy of finite local dimension greater than $d$ attains $q$.

## Source or original work

    Hsin-Yu Hsu, Gelo Noel M. Tabia, Kai-Siang Chen, Mu-En Liu, Tamás Vértesi, Nicolas Brunner and Yeong-Cherng Liang, Trading symmetry for Hilbert-space dimension in Bell-inequality violation. The question appears in the final paragraph of the conclusion on page thirteen of the fourth preprint version.

## Definitions and assumptions

    Write $[k]=\{0,\ldots,k-1\}$ and let $\tau(p)=p+1\bmod N$ for $p\in[N]$. The setting and outcome tuples are $x\in[m]^N$ and $a\in[n]^N$. The coefficients of $I_\beta(P)=\sum_{x,a}\beta(x,a)P(a\mid x)$ satisfy $\beta(x\circ\tau,a\circ\tau)=\beta(x,a)$ for all $x,a$. The local bound is the maximum over deterministic response functions $f_p:[m]\to[n]$ for all parties, evaluated at $a_p=f_p(x_p)$ for each setting tuple.
    
    A strategy of local dimension $D\ge 1$ consists of a positive semidefinite density operator $\rho$ of trace one on $(\mathbb C^D)^{\otimes N}$ and positive operator-valued measures $\{M^{(p)}_{a\mid x}\}_{a\in[n]}$ on $\mathbb C^D$ for every party $p$ and its setting $x$. For each such measure the effects are positive semidefinite and sum to the identity. Its probabilities are
    $$P(a\mid x)=\operatorname{tr}\!\left(\rho\bigotimes_{p=0}^{N-1}M^{(p)}_{a_p\mid x_p}\right).$$
    The dimension bound counts every auxiliary local register. Cyclic invariance of the strategy means that $\rho=U_\tau\rho U_\tau^\dagger$, where $U_\tau$ permutes the tensor factors by $\tau$, and that all parties use the same effects for each setting and outcome. This imposes symmetry on the strategy itself.
