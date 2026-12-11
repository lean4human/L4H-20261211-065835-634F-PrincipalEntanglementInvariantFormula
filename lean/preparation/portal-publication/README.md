# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The principal entanglement invariant of multipartite systems

## Original statement

    For each tuple of positive local dimensions $D=(d_1,\ldots,d_n)$ in the following ranges, determine whether the principal entanglement invariant $N_D$ satisfies the proposed formulas.
    
    1. If $n=3$ and $\min(d_1,d_2,d_3)=2$, then for every pair of integers $r,s\ge 2$ and every permutation $\pi$ of $\{1,2,3\}$, with $(e_1,e_2,e_3)=(2,r,s)$, the formula is
       $$
       N_{(e_{\pi(1)},e_{\pi(2)},e_{\pi(3)})}=\delta_{r,s}\max(0,r-3),
       $$
       where $\delta_{r,s}$ is the Kronecker delta.
    2. If $n=3$ and $\min(d_1,d_2,d_3)\ge 3$, or if $n\ge 4$ and each $d_i\ge 1$, the formula is
       $$
       N_D=\max\left(0,\prod_{i=1}^{n}d_i-\sum_{i=1}^{n}d_i^2+n-1\right).
       $$

## Source or original work

    Buniy, Feger and Kephart, Decoherence and the Classes of Maximally Entangled States, 2022 arXiv preprint, first version, page sixteen, Section Three, subsection C, Conjecture Three dot Three, Equations Seven and Eight.

## Definitions and assumptions

    Work over $\mathbb C$ and choose a basis in each local factor. Put $I_i=\{1,\ldots,d_i\}$ and $I_D=\prod_{i=1}^n I_i$. A tensor has coordinates $v\in\mathbb C^{I_D}$. For $x\in I_D$ and $a\in I_i$, let $x[i\leftarrow a]$ be $x$ with its $i$-th coordinate replaced by $a$. For each $v$, define $K_D(v)$ to be the complex vector space of all $w\in\mathbb C^{I_D}$ satisfying
    $$
    \sum_{\substack{x\in I_D\\x_i=b}} v_{x[i\leftarrow a]}\,w_x=0
    \qquad(1\le i\le n,\ a,b\in I_i).
    $$
    These simultaneous contractions pair all factors except the $i$-th and use complex multiplication without conjugation. The principal invariant in the conjecture is the least possible nullity $N_D=\min_{v\in\mathbb C^{I_D}}\dim_{\mathbb C}K_D(v)$. Thus the proposed value must be attained by some tensor and be a lower bound for the nullity of every tensor.
