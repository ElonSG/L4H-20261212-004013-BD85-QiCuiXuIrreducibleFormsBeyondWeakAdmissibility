# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Irreducible biquadratic forms that violate weak conditions and improve rank bounds

## Original statement

    Do there exist integers $m\ge n\ge 2$ and a simple augmented bipartite graph $G=(S,T,E_1\cup E_2)$ of size $m\times n$ whose associated doubly simple biquadratic form $P_G$ is irreducible, for which $G$ violates $\mathrm{W2}^{\prime}$ or $\mathrm{W3}$, and whose SOS rank provides a strict improvement over the weak augmented lower bound for $\mathrm{BSR}(m,n)$ in Theorem Ten?
    
    Concretely, can one find such a graph with
    $$\operatorname{SOS}(P_G)=|E_1|+|E_2|>z_{\mathrm{wA}}(m,n)\,?$$
    Here $z_{\mathrm{wA}}(m,n)$ is the greatest total edge count of a weakly admissible simple augmented bipartite graph of the same dimensions. Thus the last inequality requires the witness to have more edges than every such weakly admissible graph.

## Source or original work

    Liqun Qi, Chunfeng Cui and Yi Xu, A Weak Condition for Limited Augmented Zarankiewicz Numbers, 2026. Preprint version four, Section Nine, Open Problem Three, pages thirty-two and thirty-three.

## Definitions and assumptions

    The rows are indexed by $S=[m]$ and the columns by $T=[n]$. A one-edge is a cell $(i,j)$, and a two-edge $e=(i,j;k,\ell)$ has two distinct cells called its halves. A two-edge is nondegenerate if $i\ne k$ and $j\ne\ell$. Simplicity means that no two-edge half belongs to $E_1$ or is a half of another two-edge. The one-edge graph is free of four-cycles, as required by $\mathrm{W1}$. A cell is occupied if it is a one-edge or a half of a two-edge.
    
    For real vectors $x\in\mathbb R^m$ and $y\in\mathbb R^n$, the associated form is
    $$P_G(x,y)=\sum_{(i,j)\in E_1}(x_i y_j)^2+\sum_{(i,j;k,\ell)\in E_2}(x_i y_j+x_k y_\ell)^2.$$
    Its SOS rank $\operatorname{SOS}(P_G)$ is the least number of squares of real bilinear forms that represent it for every $x,y$. It is irreducible when this number is $|E_1|+|E_2|$. The number $\mathrm{BSR}(m,n)$ is the maximum SOS rank among all SOS biquadratic forms of size $m\times n$.
    
    - A violation of $\mathrm{W2}^{\prime}$ occurs if some nondegenerate two-edge $(i,j;k,\ell)$ has both opposite cells $(i,\ell)$ and $(k,j)$ in $E_1$.
    - A violation of $\mathrm{W3}$ occurs if there is a vertex-disjoint pair of edges, at least one a two-edge, for which every cross cell is occupied. For an edge $e$, let $S(e)$ and $T(e)$ be its row and column sets. Edges are vertex-disjoint when their row sets are disjoint and their column sets are disjoint. Their cross cells are $(S(e)\times T(f))\cup(S(f)\times T(e))$.
    - Weak admissibility requires $\mathrm{W1}$, $\mathrm{W2}$, $\mathrm{W2}^{\prime}$ and $\mathrm{W3}$. Condition $\mathrm{W2}$ forbids directed cycles in the dependency graph except for two-cycles between complementary two-edges. Its vertices are the nondegenerate two-edges. There is an arc $e\to f$ for distinct vertices when both opposite cells of $e$ are occupied and at least one is a half of $f$. Two nondegenerate two-edges are complementary when the halves of each are the opposite cells of the other.
