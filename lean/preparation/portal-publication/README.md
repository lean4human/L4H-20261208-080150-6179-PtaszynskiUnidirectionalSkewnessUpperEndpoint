# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ptaszyński’s sharp upper endpoint for winding-current skewness in a unidirectional cycle

## Original statement

    Fix a finite integer $N\ge 2$. For the positive clockwise rates $k=(k_1,\ldots,k_N)$ of a unidirectional $N$-state Markov cycle, define
    $$R_j(k)=\sum_{i=1}^{N}k_i^{-j},\qquad
    S(k)=\frac{3R_2(k)^2}{R_1(k)^4}-\frac{2R_3(k)}{R_1(k)^3}.$$
    Prove that $S(k)<1$ for every such rate vector and that the supremum over these vectors is $1$ for every fixed $N$. Show that the one-exceptional-rate family in Eq. (76) approaches this endpoint, with the common rate scaled to $1$ and $a>0$.
    $$\lim_{a\to0^+}S(a,1,\ldots,1)=1.$$

## Source or original work

    Krzysztof Ptaszyński, Bounds on skewness and kurtosis of steady state currents, arXiv:2204.08421v4 (2022), Phys. Rev. E 106, 024119, DOI 10.1103/PhysRevE.106.024119. §III E 1, Eq. (76), second line, p. 8, and Appendix, pp. 15–16.

## Definitions and assumptions

    The finite state count satisfies $N\ge 2$. The allowed transitions are the clockwise successor steps of Eq. (75), each with a finite strictly positive rate $k_i$. For $N=2$ the two successor steps are $1\to2$ and $2\to1$. $S$ is the third scaled winding-current cumulant divided by the first, as in Eq. (3) and Appendix Eqs. (A.1), (A.3), and (A.7)–(A.9). The exceptional rate is $k_1$ (the step $1\to2$). Multiplying all rates by the same positive scalar leaves $S$ invariant.
