# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Lin’s conjecture on the g-property of trace augmentation

## Original statement

    For each positive integer $n$, let $A,X,B\in\mathbb C^{n\times n}$ be such that
    $$
    W=\begin{pmatrix}A&X\\X^*&B\end{pmatrix}
    $$
    is positive semidefinite, where $X^*$ denotes the conjugate transpose. Put $\Phi(T)=T+\operatorname{tr}(T)I_n$, with $I_n$ the identity matrix.
    
    Does the augmented block matrix have the g-property? Equivalently, is it true that
    $$
    s_j\bigl(\Phi(X)\bigr)\le \lambda_j\bigl(\Phi(A)\mathbin{\#}\Phi(B)\bigr)
    \qquad (j=1,\ldots,n)
    $$
    for every such $W$? Here $s_j$ and $\lambda_j$ denote singular values and Hermitian eigenvalues, each listed in nonincreasing order with multiplicity. The symbol $\#$ is the matrix geometric mean. For positive definite $P,Q$ it is $P^{1/2}(P^{-1/2}QP^{-1/2})^{1/2}P^{1/2}$, extended to positive semidefinite inputs by the limit of $(P+\varepsilon I_n)\mathbin{\#}(Q+\varepsilon I_n)$ as $\varepsilon\downarrow 0$.

## Source or original work

    Minghua Lin, New properties for certain positive semidefinite matrices, arXiv:1609.08231v1, §3, p. 7, Example 3.5. The paper defines the g-property in Definition 1.1(iv), p. 2. The TrureTuring archive identifies the original journal statement as Conjecture 3.1, p. 124, of A singular value inequality related to a linear map.

## Definitions and assumptions

    The blocks are complex square matrices of the same size and the original block matrix $W$ is positive semidefinite. The quantifier covers singular and zero diagonal blocks.
