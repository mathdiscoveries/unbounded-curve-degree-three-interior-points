# Extreme points on definable plane sets with three interior points

The two finiteness questions in [Dobbins and Lee, *Inscribable Order Types*](https://arxiv.org/pdf/2206.01253) are as follows.

- Question 1.6 asks “Is $d_k$ finite for every nonnegative integer $k$?” and conditionally asks for its growth.
- Question 4.3 asks “Are there finitely many minimally uninscribable order types with exactly 3 interior points?”

## Definitions

A finite set of labels is represented by distinct points in the real plane, no three collinear. The **simple realizable planar order type** consists of the signs of
$$
\det(P_j-P_i,P_k-P_i)
$$
for every ordered triple of distinct labels $i,j,k$. A realization is any such configuration with the prescribed signs. Extreme points are vertices of the convex hull. All other points are interior. Mark exactly the original extreme labels. Restricting to any subset of labels retains their signs and just the marks on that subset. Becoming extreme upon restriction does not add a mark.

The **marked disk condition** requires a realization with every point in a common closed Euclidean disk of positive radius and every mark on its boundary. For an integer $d\ge0$, the **degree-$d$ condition** requires a realization and a single nonzero polynomial in $\mathbb R[x,y]$ of total degree at most $d$ vanishing at all the marks. Unmarked points have no boundary or vanishing requirement. A **minimal failure** of either condition fails it on the full type and satisfies it on every proper marked restriction. Minimal disk failure is called **minimal uninscribability**.

For each integer $k\ge0$, let $d_k$ be the least nonnegative degree bound for which every simple realizable planar order type with at most $k$ interior points satisfies the degree condition. Both realization and polynomial may vary with the type. Set $d_k=\infty$ in the absence of a finite bound.

## Statement

Fix an integer $r\ge1$ and an o-minimal expansion of the ordered real field, meaning that every definable subset of the line is a finite union of points and intervals. Real parameters are allowed. Fix an integer $m\ge0$, a definable $T\subseteq\mathbb R^m$ and one definable $S\subseteq T\times\mathbb R^2$. Suppose every fiber $S_a=\{p:(a,p)\in S\}$ for $a\in T$ has dimension at most one, equivalently empty interior.

There are a real $\varepsilon>0$ and a positive integer $H$, depending only on the fixed family and $r$, such that for **every** integer $h\ge H$ there exists a simple realizable planar order type with exactly $h$ extreme points and exactly three interior points satisfying both properties below.

1. In every realization, for every $a\in T$, at most $(1-\varepsilon)h$ extreme points lie in $S_a$.
2. Every restriction retaining at most $r$ original extreme points satisfies the marked disk condition.

In particular, for every integer $d\ge2$ both properties hold with constants depending only on $d,r$ and with the first bound simultaneous over the zero sets of **all** nonzero real bivariate polynomials of total degree at most $d$.

We have $d_0=d_1=d_2=2$ and $d_k=\infty$ for every integer $k\ge3$. For every integer $d\ge2$ there are arbitrarily large simple realizable planar order types with exactly three interior points minimal for failure of the degree-$d$ condition. There are also arbitrarily large minimally uninscribable simple realizable planar order types with exactly three interior points.
