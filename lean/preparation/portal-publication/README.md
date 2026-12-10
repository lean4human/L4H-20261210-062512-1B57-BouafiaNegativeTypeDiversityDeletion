# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does Bouafia’s diversity deletion algorithm work on all finite negative-type metric spaces?

## Original statement

    Let $(X,d)$ be any nonempty finite metric space of negative type. Set $Z_{xy}=e^{-d(x,y)}$. Run DiversityMaximizingMeasure with initial active set $A=X$. At each iteration, solve $Z_A(w|_A)=\mathbf 1_A$, where $Z_A$ is the principal submatrix indexed by $A$, and extend $w$ by zero on $X\setminus A$. If all coordinates of $w$ are nonnegative, stop. Otherwise replace $A$ by $\{x\in A:w_x>0\}$ and repeat.
    
    Is it true that on every such input the algorithm reaches a first stop, with nonempty active sets and invertible submatrices on all solves up to that stop, and the stopped weight has positive mass $s=\sum_{x\in X}w_x$ and returns a diversity-maximizing probability $p=w/s$? That is, $p$ belongs to the probability simplex on the original space $X$ and minimizes
    $$\sum_{x,y\in X} Z_{xy}p_xp_y$$
    over that entire simplex.

## Source or original work

    Philippe Bouafia, Magnitude and diversity of trees, arXiv:2605.03681v1 (2026). DOI 10.48550/arXiv.2605.03681. §4.1, printed and PDF p. 18, the second question in the “Open problem” paragraph following Theorem 4: “Of all finite metric spaces of negative type?”

## Definitions and assumptions

    Negative type means that $(X,\sqrt d)$ embeds isometrically in a real Hilbert space. For finite $X$, the span of the image is finite-dimensional, so the Lean target uses a finite-dimensional Euclidean space for this embedding. The probability simplex consists of all vectors $q$ on $X$ with $q_x\ge 0$ and $\sum_{x\in X}q_x=1$.
    
    The stopping rule follows the proof of Theorem 4 (p. 16), which describes a nonnegative terminal weighting. Line 8 of the printed pseudocode has the test reversed. Negative type gives positive definiteness of $Z$ by Theorem 1, so the invertibility requirement for nonempty principal submatrices is automatic.
