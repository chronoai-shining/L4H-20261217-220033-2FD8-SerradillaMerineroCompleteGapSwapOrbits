# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A criterion for complete gap-swap orbits

## Original statement

    Fix $k\ge 4$ and a numerical semigroup $S\subseteq\mathbb N_0$ of genus $g$ and multiplicity $m\le L=g-k+1$, with $k\le g$. Let $A=A_k(S)$ be the $k-1$ largest gaps of $S$. Sort the gaps above $L$ outside $A$ in decreasing order $b_1>\cdots>b_r$. The positive members of $S$ at most $L$ form an increasing list $p_1<\cdots<p_r$ of the same length, and $r\ge 1$.
    
    The whole natural-domain $T_k$-orbit consists of numerical semigroups if and only if both conditions hold for each $1\le j\le r$.
    
    1. $2b_j\notin A$.
    
    2. For each $a\in A$, the positive difference $a-b_j$ is outside $(S\setminus\{p_1,\ldots,p_j\})\cup\{b_1,\ldots,b_{j-1}\}$.
    
    When both tests pass throughout, the orbit has exactly $r$ steps. Its last state is the numerical semigroup $\mathbb N_0\setminus([1,L]\cup A)$ of multiplicity $L+1$.

## Source or original work

    José Miguel Serradilla-Merinero, Beyond quasi-ordinarization: swapping the multiplicity for a large gap, arXiv:2612.26281v1, 16 December 2026. Section 8, Question 8.2, first clause, page 18.

## Definitions and assumptions

    A numerical semigroup is an additive submonoid of the nonnegative integers with finite complement. Its genus is its number of gaps. The multiplicity is its least positive member. Each swap removes the current multiplicity and inserts the gap at the fixed rank counted from the largest gap.
