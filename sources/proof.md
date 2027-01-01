# Extreme points on definable plane sets with three interior points

Write $[D,P,Q]=\det(P-D,Q-D)$. We work with finite configurations of distinct labeled points with every such determinant nonzero for distinct labels. A realization of their order type preserves all the signs. With at least three labels, two labels form a hull edge precisely when the other labels all have the same sign against that directed pair. Indeed this condition gives a supporting line meeting the hull just in their segment, and every edge has such a line. Thus hull vertices are intrinsic. With fewer labels they are all extreme. A hull vertex stays extreme under any restriction retaining it, since it cannot belong to the convex hull of a subset of the other points.

Mark the hull vertices, and on deletion keep only the surviving marks. Disk success means that some realization is in a positive-radius closed disk with every mark on the boundary. Degree-$d$ success means that in some realization one nonzero real bivariate polynomial of total degree at most $d$ vanishes at every mark. In either case failure is minimal if every proper marked restriction succeeds.

**Theorem.** Fix $r\ge1$ integral and a definable family $S_a\subseteq\mathbb R^2$ with empty-interior fibers in an o-minimal expansion of the real ordered field. For some $\varepsilon>0$ and positive integer $H$, depending only on this family and $r$, every integer $h\ge H$ admits a simple realizable type with $h$ extreme and three interior points such that

* every realization has at least $\varepsilon h$ extreme points outside each $S_a$, and
* every restriction retaining at most $r$ marks has disk success.

This includes all nonzero polynomials of any fixed degree bound $d\ge2$ simultaneously by taking their zero sets as the family. The least sufficient degree $d_k$ for all simple realizable planar order types with at most $k$ interior points, with a free choice of realization and polynomial for each type, is $2$ for $0\le k\le2$ and infinite for $k\ge3$. With exactly three interior points there are arbitrarily large minimal failures for each degree bound $d\ge2$ and arbitrarily large minimal disk failures.

**Proof plan.** A point of a fiber viewed from two of the three interior points gives a pair of slopes. On an increasing sequence of pairs, boundedly many nondecreasing functions suffice to recover the second slope from the first. We arrange the views around two circuits so that returning to the start advances a prescribed distance in an ordered array. The comparison of one long sequence of returns with a single return on the other circuit must then switch truth value repeatedly. Definability bounds how many switches are possible. The same circuits have large girth, which allows direct inscription after enough deletions.

## 1. Intrinsic orders and uniform lists

Call the three designated labels $A,B,C$ centers. In any realization use
$$
 v_A=v_B=B-A,\qquad v_C=C-B,\qquad
 w_D=((v_D)_2,-(v_D)_1),\qquad D\in\{A,B,C\}.
$$
Write $P-D=\xi_D(P)w_D+\eta_D(P)v_D$ and set $u_D(P)=\eta_D(P)/\xi_D(P)$ whenever defined.

**Lemma 1.** For noncenter labels the slopes exist, and their strict order at any given center is intrinsic. For $D\ne E$, the images of the fibers under $P\mapsto(u_D(P),u_E(P))$ off the two excluded axes form a definable family with empty-interior fibers, allowing the positions of the centers to vary.

**Proof.** The basis determinant is $\|v_D\|^2>0$. Thus $\xi_D(P)$ has the sign of $\det(P-D,v_D)$, which for $A,B,C$ respectively equals $[A,P,B],-[B,P,A],-[C,P,B]$. These signs are prescribed and nonzero. Factoring the determinant gives
$$
 [D,P,Q]=\|v_D\|^2\xi_D(P)\xi_D(Q)\big(u_D(Q)-u_D(P)\big). \tag{1}
$$
This proves the order assertion, including comparisons across opposite sides of the axis.

For a fixed choice of parameters the map is continuous and rational on the open domain where both denominators are nonzero. The family of images is definable by quantifying the point $P$, with the ordered choice of distinct centers encoded by a finite tag. A prescribed finite slope $s$ at $D$ forces the point onto the line through $D$ of direction $w_D+s v_D$. For an attained pair the two lines meet. If they coincide, each must be the line $DE$, which gives at most one pair, and none if this line is excluded at either end. Away from that pair every attained pair has a unique preimage in the whole domain. If an image of $S_a$ contained a nonempty open set, shrink it to a nonempty open subset avoiding the possible exceptional pair. Its inverse image in the whole domain is nonempty and open and lies in $S_a$ by uniqueness. This contradicts empty interior. $\square$

Here and below a family is given by one definable set in parameters and points, with real constants allowed. We invoke the [o-minimal cell decomposition theorem](https://wp.math.berkeley.edu/model-theory/2024/10/30/cell-decomposition/) in its cylindrical form (also L. van den Dries, *Tame Topology and o-minimal Structures*, Chapter 3). For any prescribed coordinate order, finitely many definable sets in the same space admit a common finite partition into definable cells respecting membership in each set. Recursively, over a cell in the preceding coordinates the next coordinate is a continuous definable graph or an open interval with continuous definable bounds, including the possibility of infinite ends. With parameters first, fixing them leaves each cell empty or a cell in the remaining coordinates by this description. In particular the number of resulting pieces on a line is bounded by the total number of cells.

**Lemma 2.** For any fixed definable family $E_b\subseteq\mathbb R^2$ with empty-interior fibers there are an integer $K\ge1$ and a definable parameter space of lists $(h_1,\ldots,h_K)$ of total nondecreasing real functions with this property. Whenever
$$
 (x_i,y_i)\in E_b,\qquad x_1<\cdots<x_u,\qquad y_1<\cdots<y_u,
$$
one list suffices for the whole finite sequence, in the sense that $h_{k_i}(x_i)=y_i$ for some index $k_i$ at each $i$.

**Proof.** Decompose in the order $b,x,y$. Over a fixed parameter, a piece over just one $x$ is vertical, including the possibility of a single point. Over an interval of $x$ only graphs occur inside $E_b$, since an open band there would have interior by continuity of the bounds.

For each such graph $H(b,x)$, form the definable subsets of its domain where $x$ is a local maximum or a local minimum in its fiber interval, allowing equality. For instance the maximum condition asks for a positive radius within which every domain value at the same $b$ is at most $H(b,x)$. Decompose the domain compatibly with these two sets, parameters first. On an open interval consisting of local maxima the continuous function is constant. Otherwise traverse a closed subinterval from a lower value to a higher one, in either direction as needed. The last point at an intermediate value exists by compactness and continuity. All subsequent values up to the endpoint are larger by the intermediate value theorem, contradicting local maximality. Apply this to the negative for minima. On an interval with neither property, equal values at two points would give either a constant interval or an interior maximum or minimum between them, by attainment on the closed subinterval. Thus the function is injective there. Continuity forces strict monotonicity, since the middle value at any three ordered arguments must be strictly between the outer two or a value would repeat. The direction can be tested definably by comparing ordered arguments. Treat singleton domains of the refinement as vertical.

Take one slot for each of these finitely many pieces, padding to at least one. On a vertical piece at most one pair is sampled. The same holds on any non-increasing graph because both coordinates increase strictly. Use a constant equal to the sampled ordinate on any piece with just one pair, and zero if unused. On an increasing graph with several sampled pairs let $\alpha,\beta$ be the minimum and maximum sampled arguments on that piece. Use
$$
 h(x)=H(b,\max\{\alpha,\min\{x,\beta\}\}).
$$
The closed interval between the endpoints is in the domain. This map is total and nondecreasing. A point on more than one candidate graph could be served by any matching slot.

These choices belong to a fixed definable family. Each slot allows a constant with one real parameter or, on an increasing graph, two ordered endpoints in its interval with the displayed formula. A finite tag distinguishes the options. Use the common $b$ and the product of the slot parameters, allowing also a dummy list of zeros. No enumeration of the sampled arguments or their index assignments is part of this parameter space. $\square$

## 2. The two circuits

Use provisional centers $(0,d_D)$ with $(d_A,d_B,d_C)=(1,2,3)$. For $v=(i,j)\in\mathbb Z^2$ set $q(v)=2^i3^j$. Labels $\mathsf X_v,\mathsf Y_v$ will have base positions
$$
 X(q(v)),\quad Y(q(v)),\qquad
 X(t)=(t,t^2),\quad Y(q)=(-1/q,1/q^2)\quad(t,q>0).
$$
We can multiply every parameter by the same positive scalar. Positions remain distinct by signs and unique prime factorization. Two base positions are **tied** at $D$ if their line contains that center. The chord of abscissas $x_1,x_2$ has equation $y=(x_1+x_2)x-x_1x_2$, so a tie needs opposite signs. For $X(t),Y(q)$ the intercept is $t/q$. Hence the colored graph of ties is exactly
$$
 \mathsf Y_v\longleftrightarrow\mathsf X_{v+e_D},\qquad
 e_A=(0,0),\quad e_B=(1,0),\quad e_C=(0,1). \tag{2}
$$
At the provisional centers the frames give ordinary slopes
$$
 u_D(X(t))=t-d_D/t,\qquad u_D(Y(q))=d_Dq-1/q. \tag{3}
$$
They increase in the indicated arguments. On a tie $t=d_Dq$ they agree even after both parameters are multiplied by the same positive factor.

**Lemma 3.** For $L\ge1$ put $\ell=4L+8$. Write $Z=(0,0)$, $R=\mathsf Y_Z$ and $O=\mathsf X_Z$. Starting at $R$, follow the color strings
$$
 F=BA(BC)^L ACAB(CB)^L CA,\qquad
 G=F\ \text{with }B,C\text{ interchanged}.
$$
Each is a simple circuit of length $\ell$. On their combined vertex set $V$ the induced graph consists of two internally disjoint paths of length $\ell-1$ from $R$ to $O$ and the common return edge $OR$. In particular $|V|=2\ell-2$, the girth is $\ell$, and each center is strictly inside the convex hull of the base positions.

**Proof.** Set
$$
 P_i=(i+1,-i),\quad M_i=(i,-i-1)\quad(0\le i\le L),\qquad
 U=(L+1,-L-1).
$$
Primes denote coordinate interchange. Moving from a $\mathsf Y$ adds $e_D$ and moving from an $\mathsf X$ subtracts it. Thus the $\mathsf Y$ indices on $F$ are, in order,
$$
 Z,P_0,\ldots,P_L,U,M_L,\ldots,M_0,Z.
$$
Indeed $BA$ adds $(1,0)$, each $BC$ adds $(1,-1)$, $AC$ subtracts $(0,1)$, $AB$ subtracts $(1,0)$, each $CB$ adds $(-1,1)$, and $CA$ adds $(0,1)$. Here are the intervening $\mathsf X$ indices in order, with **all** their neighbors among the two lists of $\mathsf Y$ indices.
$$
\begin{array}{c|ccc}
 & A & B & C\\ \hline
 (1,0)&P_0&Z&-\\
 (i+1,1-i),\quad i=1,\ldots,L &-&P_{i-1}&P_i\\
 (L+1,-L)&P_L&-&U\\
 (L+1,-L-1)&U&M_L&-\\
 (i,-i),\quad i=L,\ldots,1 &-&M_{i-1}&M_i\\
 Z&Z&M'_0&M_0
\end{array} \tag{4}
$$
For verification, the candidates at $(a,b)$ are $(a,b),(a-1,b),(a,b-1)$. At coordinate sum $1$ the available indices are precisely $P_i,P'_i$, at $-1$ they are $M_i,M'_i$, and at $0$ only $Z,U,U'$. Thus the sum-$2$ row has no $A$ neighbor. The sum-$1$ rows exclude $(1,-1)$ and $(L,-L)$ respectively, since neither is among the sum-zero options. At $U$ the missing candidate $(L+1,-L-2)$ lies beyond the $M_i$ range. The fifth row has no $A$ neighbor since $1\le i\le L$. This accounts for all absences. Interchanging coordinates and columns $B,C$ supplies the other table.

Within each kind the listed nonzero indices on $F$ are distinct and have first coordinate larger than second, whereas the interchanged ones have second larger. Thus only $R,O$ are shared, and (4) proves the asserted induced graph. A simple cycle must traverse two of the three paths between the branch vertices, giving lengths $\ell,\ell,2\ell-2$.

Each color occurs on at least two distinct edges, disjoint by (2). Two such chords go through the corresponding center strictly between their endpoints by opposite signs of abscissas. Their lines differ since no three distinct parabola points are collinear. The convex hull of two crossing segments contains a neighborhood of their crossing, proving strict containment. $\square$

## 3. Word lengths and comparison bounds

Fix $L\ge1$ with $\ell=4L+8>r$, for example $L=r$. Apply Lemma 2 to the entire family of Lemma 1, fixing $K$. Each circuit has $\ell$ occurrences, one at each vertex before taking the next edge, with cyclic incoming and outgoing colors. Those colors are different since the graph has at most one incident edge of a given color at each vertex. Both visits to $R$ have incoming color $A$. Give each occurrence a list of $K$ maps as in Lemma 2. Use separate slots for the two circuits even at their shared vertices. Let $\theta$ denote all $2\ell$ list parameters together.

Use finite alphabets $\mathcal P,\mathcal Q$, each a copy of $\{1,\ldots,K\}^\ell$, for $F,G$ respectively. A letter specifies the index of a map in each successive list around its circuit, starting at $R$. It acts by applying those maps in order. A word applies its letters from left to right, and the empty word acts by the identity. At fixed $\theta$ these are total nondecreasing functions, with identical letters acting identically everywhere.

**Lemma 4 (two starts).** For any two nonempty finite alphabets as above there is a positive integer $N$ with the following property. In each row $1\le m\le N$ take arbitrary letters
$$
 p_{m,0},\ldots,p_{m,2m-2}\in\mathcal P,\qquad
 q_{m,0},\ldots,q_{m,m-1}\in\mathcal Q .
$$
For some $m<n$, $0\le s<m$, $0\le t<n$ one has $q_{m,s}=q_{n,t}$, and the word
$$
 p_{m,s}\cdots p_{m,s+m-1}
 \quad\text{is a subsequence of}\quad
 p_{n,t}\cdots p_{n,t+n-2}. \tag{5}
$$
A subsequence uses strictly increasing positions with matching letters. Intervals of positions of length zero give the empty word.

**Proof.** We give the finite-alphabet proof of Higman's lemma. If an infinite sequence of finite words with no earlier word a subsequence of a later one exists, recursively choose each word of least length consistent with an infinite such continuation of the prefix. Every finite prefix has the avoidance property, so the sequence does also. No word is empty. Infinitely many words have a common last letter, at indices $i_1<i_2<\cdots$. Keep the prefix before $i_1$, then use just those selected words with this letter removed. A matching from the prefix to a shortened word would also match the original word, and one between shortened words would extend by matching the common last letter. This is another infinite avoiding sequence with a shorter choice at $i_1$, impossible.

Suppose there were an infinite array avoiding (5) with equal $\mathcal Q$-letters. At each start $(m,s)$ split its full word at the fixed position $m$, recording the triple
$$
 \big(q_{m,s},\ p_{m,s}\cdots p_{m,m-1},\ p_{m,m}\cdots p_{m,m+s-1}\big).
$$
Say a triple dominates another when the first entries agree and its two words contain the corresponding earlier words as subsequences. In any infinite sequence of triples a later triple dominates an earlier one. Indeed encode a triple as its initial letter in a disjoint alphabet, its first word, a fresh separator and its second word. The separator must match itself, so the asserted property follows from the word result.

Finitely many occurring triples suffice so that every occurring triple dominates one of them. Otherwise choose repeatedly an occurring triple which dominates none already chosen, contradicting this sequence property. Fix a representative occurrence for each of the finitely many. Take $n$ larger than their number and every representative row. Assign to each of its $n$ starts one representative dominated there. Two starts $t_1<t_2$ get the same representative, say $(m,s)$. Use the first word's matching at $t_2$ and the second word's matching at $t_1$. The positions for the former lie in $[t_2,n-1]$, and for the latter in $[n,n+t_1-1]$, possibly empty. They concatenate in order inside $[t_2,t_2+n-2]$ because $t_2\ge1$ and $t_1\le t_2-1$. The initial letter at $t_2$ matches as well, a contradiction.

If there were no finite bound $N$, the empty array would have arbitrarily long avoiding extensions. From any such prefix some next row preserves that property, since there are only finitely many choices and otherwise all extension lengths would be bounded. Iterating gives the impossible infinite array. $\square$

Choose $N$ by Lemma 4. For **every** word $W$ over $\mathcal P$ of length at most $N$, including zero, and every $g\in\mathcal Q$, take the set
$$
 \{(\theta,x): W_\theta(x)>g_\theta(x)\}. \tag{6}
$$
There are finitely many such definable sets, since intermediate values of each finite composition can be existentially quantified. Use one compatible cell decomposition with $\theta$ first. Let $J$ be the total number of cells. For each fixed valid $\theta$ the entire truth vector of (6) is constant on each of at most $J$ intervals and points of the line. An increasing sequence encounters each of them in a consecutive run, so there are at most $J$ adjacent changes of the vector, even if different entries change at different times.

A block has $J+1$ ordered rounds. Each round has one row of each size $m=1,\ldots,N$ in increasing order. At every vertex in row $m$ use the columns
$$
 \mathcal C_m=\{j/2:0\le j\le4m-2,\ j\in\mathbb Z\}.
$$
Define the number $M$ of offsets to be selected, an upper bound $B_0$ on the number of possible tuples, and the number $S_0$ of samples per column at each vertex by
$$
 M=2\ell N+3,\qquad B_0=K^{2\ell(4N-1)},\qquad S_0=(M-1)B_0+1.
 \tag{7}
$$
The block contains
$$
 H_0=(J+1)(2\ell-2)S_0\sum_{m=1}^N(4m-1) \tag{8}
$$
samples. Thus $\ell,K$ precede $N$, which precedes $J$, all fixed before any samples or particular lists are chosen.

## 4. Realizing the slope comparisons

Take any positive finite number of successive blocks and any finite number of extra hull points. Use the same three centers throughout. A row occurrence $\rho$ of size $m$ has a copy of $V$ with its base parameters multiplied by a factor $a_\rho$ in $[1,2)$, strictly increasing in row order across all rounds and blocks. Require distinct base positions and no ties between rows. At each new row equality of same-kind parameters and the equations $t=d_Dq$ with earlier rows forbid only finitely many factors, leaving choices above the preceding factor. Take the extra points on the parabola with distinct positive abscissas avoiding all base positions and ties by the same finite exclusion. They will stay fixed.

The samples replacing one base position form a cluster. Choose
$$
 -1/10<z_1<\cdots<z_{S_0}<1/10
$$
and distinct vertex shifts $\tau_v$ for $v\in V$ strictly between zero and the smaller of $1/10$ and the least consecutive offset gap. For column $c$ at $v$ and offset $z_i$ use
$$
 w=c+z_i+\tau_v.
$$
At a cluster of base parameter $T$ put the samples initially at $X(T(1+\lambda w))$ or $Y(T(1+\lambda w))$, for a common small $\lambda>0$.

Change just the following two clusters in each row by a homothety about the provisional incoming center $(0,b)$ with the indicated advance $\Delta$ and ratio $\sigma$.
$$
\begin{array}{c|c|c|c}
\text{vertex}&\text{circuit}&b&\Delta\\ \hline
\mathsf X_{(1,0)}&F&2&1\\
\mathsf X_{(0,1)}&G&3&m-\tfrac12
\end{array}
\qquad
 \frac1\sigma=1+\lambda\Delta\,\frac{T^2+1}{b-1}. \tag{9}
$$
In each case this is the first vertex after $R$, with outgoing color $A$. Its only incident edges are the incoming and outgoing ones by (4). Give its outgoing edge advance $\Delta_e=\Delta$, and give all other directed edges advance zero. In particular the common return edge has zero advance. After the changes move $C$ to $(\delta,3)$ with $\delta>0$ sufficiently small.

**Lemma 5.** The parameters can be chosen so the type is simple, with all samples and extras extreme and the three centers strictly interior. In every realization it has the following orders.

1. At any fixed vertex of $V$, for every center, slopes strictly increase in lexicographic order of row occurrence, column, offset.
2. In one row, for an edge of color $D$ from $v$ to $v'$ with both $c,c+\Delta_e\in\mathcal C_m$, the slope at $D$ of sample $(v,c,z_i)$ is greater than that of $(v',c+\Delta_e,z_j)$ if $j<i$, and less if $j>i$.

The signs on triples of hull labels agree with parabola order by increasing base abscissa, then column and offset. All initially nonzero signs involving one center and two distinct base positions, or two centers and a base position, persist for the corresponding samples and extras.

**Proof.** Keep $\delta=0$ first. In a changed cluster put $t=T(1+\lambda w)$. The image has coordinates $(\sigma t,b+\sigma(t^2-b))$, so its incoming slope remains $t-b/t$. At level $1$ the slope is exactly
$$
 t-b/t+(b-1)/(\sigma t)
 =t-1/t+\lambda\Delta(T^2+1)/t.
$$
Expanding at $\lambda=0$ gives
$$
 T-1/T+\lambda(T+1/T)(w+\Delta)+O(\lambda^2).
$$
Thus for the two clusters the shifts in the linear coefficient are respectively $T+1/T$ and $(m-\tfrac12)(T+1/T)$ at their own base parameters. More generally, for an unmodified tie at level $d$ with positive abscissa $T=dQ$ and opposite parameter $Q$, substituting $T(1+\lambda w)$ or $Q(1+\lambda w)$ into (3) gives in either case
$$
 T-d/T+\lambda(T+d/T)w+O(\lambda^2).
$$
This follows directly from $(1+\lambda w)^{-1}=1-\lambda w+O(\lambda^2)$ and $1/Q=d/T$. The same formula works at the unchanged incoming slope of a moved cluster. Consequently on every directed tie, with $T$ always taken at its $\mathsf X$ end, source minus target slope is
$$
 \lambda(T+d/T)\big(w_{\rm source}+\Delta_e-w_{\rm target}\big)+O(\lambda^2).
 \tag{10}
$$
The parenthesis never vanishes. Different adjusted columns differ by at least $1/2$, exceeding the sum of the possible offset and shift differences, which is less than $3/10$. For equal adjusted columns distinct offsets determine the sign because the shifts differ by less than any offset gap. Equal offsets leave distinct shifts at the two vertices. This proves the second order assertion and strictness at all ties.

Within a cluster $w$ is strictly ordered by column then offset. On unchanged clusters use (3). On changed clusters the level-$d$ slope is $t-b/t+(b-d)/(\sigma t)$. At fixed cluster ratio its derivative in $t$ is $1+(b-(b-d)/\sigma)/t^2$, tending to $1+d/T^2>0$ uniformly between the finitely many sample arguments as $\lambda$ tends to zero. Thus the within-cluster order holds at every level. Across rows at a fixed vertex, (3) already gives strict increase at $\lambda=0$. This proves the first assertion. All transverse signs remain those of the base abscissas. Equation (1) proves nonvanishing for triples involving a center and a tie or two samples in one cluster. All other triples with one or two centers start with nonzero determinants and retain their signs by continuity.

For the hull candidates, abscissas increase first by base abscissa, then by $w$, since both parametrizations have increasing abscissa and each cluster uses a common positive ratio. Increasing triples from distinct base positions are positive in the limit, by the product of the three positive abscissa differences on the parabola. For three samples in one cluster this positivity holds before the homothety and the determinant is multiplied by $\sigma^2$ if it is applied.

If $P_1,P_2$ in one cluster have $x_1<x_2$ and $P_3$ has another base position, normalize the first difference vector by $x_2-x_1$. Its second coordinate is the secant slope, the sum of the two pre-homothety parabola abscissas because the common homothety preserves slope. It tends to $2x_*$ at their common limiting abscissa $x_*$. With $x'$ the limiting abscissa of $P_3$, we get
$$
 \lim_{\lambda\downarrow0}\frac{[P_1,P_2,P_3]}{x_2-x_1}
 =\det\big((1,2x_*),(x'-x_*,(x')^2-x_*^2)\big)
 =(x'-x_*)^2>0.
$$
The increasing order is a cyclic permutation of this triple. Hence every increasing hull triple is positive for small $\lambda$, and each consecutive directed pair, including last to first, has every other candidate on its left. All candidates are vertices. Choose for each center the four endpoints witnessing strict containment in Lemma 3 in one row and one sample at each endpoint. The four strict side inequalities persist by continuity, so adding the centers does not change the hull.

There are only finitely many tests. First fix $\lambda>0$ sufficiently small for them all. Then choose $0<\delta<1$ sufficiently small to preserve all strict signs, containment and comparisons. The frames vary continuously with $\delta$ and the finitely many denominators start nonzero. Now $[A,B,C]=-\delta$, giving simplicity. Lemma 1 transfers the slope orders to every realization. $\square$

## 5. Why a fiber misses a point in every block

Fix an arbitrary realization and suppose one $S_a$ contains all the samples of one block. We only use this block and the centers in the following argument.

**Lemma 6.** One choice of $\theta$ serves the entire block, with $M$ common selected offsets in each row such that the following holds. For each circuit occurrence and each column in the row, one index in that occurrence's list maps the incoming slope to the outgoing slope at every selected sample there.

**Proof.** At an occurrence take all samples at its vertex throughout this block, in order of row, column and offset. The pairs of slopes at the incoming and outgoing centers lie in the corresponding single fiber from Lemma 1. Both coordinates increase strictly by Lemma 5. Apply Lemma 2 to that entire sequence and assign a matching index to each sample. Do this for all $2\ell$ occurrences, independently even at $O,R$. This fixes $\theta$ for the block.

Now in one row of size $m$, associate to each offset the tuple of its assigned indices for every occurrence on both walks and every column. Its length is $2\ell(4m-1)$, so there are at most $B_0$ tuples. If each occurred at most $M-1$ times we would have at most $(M-1)B_0<S_0$ offsets. Retain $M$ occurrences of one tuple in increasing offset order. The result follows coordinate by coordinate. Selections may differ across rows, while the lists stay fixed. $\square$

Within one row renumber the selected offsets from $0$ to $M-1$. Write $x(c,i)$ for the incoming $A$ slope at $R$ in column $c$ at selected position $i$. These numbers strictly increase first by column and then position. All such numbers precede those of a later row.

For $0\le j\le2m-2$ let $f_j\in\mathcal P$ be the letter using the indices from Lemma 6 along $F$, in column $j$ up to and including the source of the edge with positive advance, and column $j+1$ thereafter. For $0\le s<m$ let $g_s\in\mathcal Q$ use the indices on $G$ in column $s$ through its analogous source, then column $s+m-\tfrac12$. The largest destinations are respectively $2m-1$ and $2m-\tfrac32$, both available. Suppress $\theta$ in function evaluations.

**Lemma 7.** For $\ell\le i\le M-1-\ell$,
$$
\begin{aligned}
 x(j+1,i-\ell)&<f_j(x(j,i))<x(j+1,i+\ell),\\
 x(s+m-\tfrac12,i-\ell)&<g_s(x(s,i))<x(s+m-\tfrac12,i+\ell).
\end{aligned} \tag{11}
$$
Set $I=\ell N+1$. At $x=x(s,I)$, the full word $f_s\cdots f_{s+m-1}$ gives a value strictly greater than $g_s(x)$. Every subsequence of $f_s\cdots f_{s+m-2}$, including the empty word, gives a value strictly smaller than $g_s(x)$.

**Proof.** Follow the columns of either letter. After $k$ maps and passages along their outgoing edges, bound the current value by the incoming slopes at the current vertex in the current column at positions $i-k,i+k$. At $k=0$ both are equal to the input. For $k<\ell$ the selected map takes those bounding arguments to the exact outgoing slopes there, by Lemma 6. Monotonicity puts the new value between those two images, allowing equality. The outgoing frame is precisely the incoming frame at the next vertex. By Lemma 5 the next incoming slope at $i-k-1$ is strictly below the lower image, and that at $i+k+1$ is strictly above the upper image. This only uses relative order of the selected offsets. Passage along the edge keeps the real value unchanged. Thus the new bounds are strict, even with flat maps. The index range allows every step, including the final edge to $R$, proving (11).

After $k$ letters of the full word, its value belongs to
$$
 [x(s+k,I-k\ell),\, x(s+k,I+k\ell)]. \tag{12}
$$
This holds initially. For $k<m$ apply the next nondecreasing $f_{s+k}$ and (11) to both endpoints. Their indices are admissible since $I-N\ell=1$ and $I+N\ell=M-2$. This proves (12) by induction. The final lower bound is in column $s+m$, later than the whole column $s+m-\tfrac12$ bracketing $g_s(x)$.

For a subsequence scan all $m-1$ positions of the shortened word, counting skipped positions too. Keep only the upper bound of (12) after $k$ positions. On a kept position use monotonicity and (11) on the upper endpoint, valid even when the true input is below every sampled argument in that column. On a skip the value stays fixed and the next upper bound is larger by column order. The last upper bound is in column $s+m-1$, earlier than the column bracketing $g_s(x)$. This includes $m=1$, where no positions are scanned. $\square$

**Lemma 8.** No realization has all points of any one block in a single fiber.

**Proof.** In each round apply Lemma 4 with $p_{m,j}=f_j$ and $q_{m,s}=g_s$ from its respective rows. Obtain $(m,s),(n,t)$ as in (5). Let $W$ be the length-$m$ full word at the earlier start, and $g$ the common second-circuit letter. At the earlier row's $x(s,I)$ the entry (6) for $(W,g)$ is true by Lemma 7. At the later row's $x(t,I)$ it is false, because $W$ occurs as a subsequence of the shortened word there. This comparison uses the same maps at the two arguments, as $\theta$ was fixed before selecting offsets.

Take just these two arguments per round in round order. They form a strictly increasing sequence by Lemma 5. Each of the $J+1$ disjoint adjacent pairs exhibits a change of the truth vector. The entry may depend on the round, but the bound $J$ applies to the entire vector. This contradiction proves the lemma. $\square$

## 6. Disk realizations after restriction

**Lemma 9.** Every restriction retaining at most $r$ hull labels has disk success, including restrictions meeting multiple blocks or containing extra hull points.

**Proof.** Temporarily keep all three centers. In each row consider the induced graph on vertices whose clusters contain a retained label. With at most $r<\ell$ vertices it is a forest by Lemma 3. There are no cross-row ties or ties involving extras, so the combined graph is still a forest.

Return to the collinear provisional centers and the base positions. Leave the extras fixed. For each retained sample at a base parameter $T$ use the original parabola parametrization of its kind at $T(1+u)$, with a separate variable $u$ in $(-\eta,\eta)$. Choose $0<\eta<1$ so small that for any such choices the abscissa order between different bases and the signs of the abscissas are preserved, as are all initially nonzero signs involving one center and two distinct bases or two centers and a base. Such a common neighborhood exists by continuity and finiteness. Within a cluster require the variables to increase strictly in column and offset order.

At every occupied tie of color $D$ the constructed simple realization supplies a strict merged order of the two lists by $u_D$. It respects both internal orders by Lemma 5. At the provisional centers the new slopes at the two ends are given by exactly the same strictly increasing function of the variable $u$, since $T=d_DQ$ gives
$$
 T(1+u)-\frac{d_D}{T(1+u)}
 =d_DQ(1+u)-\frac{1}{Q(1+u)}.
$$
Thus it suffices to realize the prescribed merged orders by the variables themselves.

Root every tree. Choose increasing variables arbitrarily in the open interval for the root list. Process children after their parents. The ordered parent variables split $(-\eta,\eta)$ into open gaps, including both end gaps. Place each group of child variables in the gap specified by the merged order, increasing within that gap. Each finite group fits since each gap has positive length. There is no other previously assigned neighbor of that child, by acyclicity and the parent-first order. This proves simultaneous feasibility, also for isolated vertices.

The resulting hull triples have the required signs because the sampled points are on the parabola in the order of Lemma 5. For two samples at one base, slopes at every center increase as required by (3). For two at tied bases, the chosen merge supplies their comparison at the tying center. Equation (1) now gives the desired signs in both cases, since transverse signs agree with the base abscissa signs. Every other triple involving one or two centers agrees by the choice of $\eta$ and Lemma 5. Move $C$ a sufficiently small positive distance less than $1$ to the right, retaining these strict signs and making the center triple negative. All centers lie strictly above $y=x^2$.

Finally use
$$
 \Phi(x,y)=\left(\frac{2x}{1+y},\frac{y-1}{1+y}\right).
$$
For $y\ge x^2$ the denominator is positive and
$$
 (1+y)^2-4x^2-(y-1)^2=4(y-x^2).
$$
Thus the marks land on the unit circle and centers in its open disk. In homogeneous coordinates $(x,y,1)$ the linear map before normalization has rows $(2,0,0),(0,1,-1),(0,1,1)$ and determinant $4$. It is injective projectively and multiplies each affine triple determinant by $4$ divided by the product of three positive denominators. All signs are therefore preserved. Delete any unwanted centers. This works also with no surviving marks. $\square$

## 7. Density, degrees and minimal failures

Take
$$
 H=2H_0,\qquad \varepsilon=1/(2H_0).
$$
For any $h\ge H$ use $\lfloor h/H_0\rfloor$ blocks and $h-H_0\lfloor h/H_0\rfloor$ extra points. Lemma 5 gives the exact hull and interior counts. For each realization and each $a$ the misses in Lemma 8 are distinct across the disjoint blocks. Even if every extra point is on the fiber, there are at least $\lfloor h/H_0\rfloor\ge h/(2H_0)$ misses, since $h/H_0\ge2$. Lemma 9 proves the second assertion. All choices of the integer bounds can be made once for the given family and $r$.

For the specialization take the ordered real field. The [Tarski–Seidenberg theorem](https://www.math.ens.psl.eu/~odegaay/Freiburg.pdf) gives closure of semialgebraic sets under projection. Boolean operations and projection thus show that sets definable in this field are semialgebraic. On the line, the finitely many roots of the nonzero polynomials in any such sign description partition the line into points and intervals of constant signs. This gives o-minimality. For a fixed $d$ use all coefficient vectors
$$
 (a_{ij})_{i,j\ge0,\ i+j\le d}\ne0,\qquad
 S_a=\{(x,y):\textstyle\sum_{i+j\le d} a_{ij}x^iy^j=0\}.
$$
These equations give one definable family. If a fiber contained an open rectangle, fixing $y$ in its second interval would make the polynomial in $x$ identically zero. Each coefficient polynomial in $y$ would then vanish throughout that interval and hence be zero. Both steps use the finite root bound from factoring out one linear factor per distinct root. This contradicts the parameter restriction, proving empty interior. The constants now depend only on $d,r$, and the bound holds for all these polynomials at once.

We use the prior two-interior theorem of [M. G. Dobbins and S. Lee, *Inscribable Order Types*, Theorem 1.2](https://arxiv.org/pdf/2206.01253). For a simple planar order type with at most two interior points it gives a realization with all extreme labels on a circle. The closed disk then contains every point by convexity. Trivial configurations of fewer than three points can also be placed directly on a circle. Thus the known upper bound is $2$ for $k=0,1,2$, and a triangle excludes nonzero constants and affine linear polynomials. For any $k\ge3$ and any proposed finite bound, apply the specialization with $d$ at least that bound and at least $2$. For any type supplied by this specialization, no nonzero polynomial of total degree at most $d$ vanishes at all extreme points in any realization, since each such zero set misses at least $\varepsilon h>0$ of them. Each such type has exactly three interior points and hence at most $k$ interior points. This proves the stated $d_k$ values, answering Question 1.6 of the same paper. It also excludes a single fixed proper algebraic zero locus for all such types when $k\ge3$, since such a locus lies in the zero set of some nonzero defining polynomial.

Fix $d\ge2$ and an arbitrary $r\ge1$. Choose one of the examples for $d,r$. It fails the degree-$d$ condition. Among subsets of its labels still failing with inherited marks, take an inclusion-minimal one. Every restriction with at most $r$ marks succeeds by Lemma 9 and the quadratic equation of the boundary circle. Thus more than $r$ marks remain. All are still extreme, and only the three original centers could be interior. If any center were absent or extreme, the two-interior theorem would give a circle through all extreme points, hence all marks, contradicting failure. Consequently all three centers are present and interior. Its own hull marking now coincides with the inherited one, so every proper marked restriction succeeds by the minimal choice.

For disk failure begin with the example for $d=2$ and the same arbitrary $r$. It fails the disk condition since a circle has a nonzero quadratic equation. Choose an inclusion-minimal subset failing the **disk condition itself** with inherited marks. Lemma 9 leaves more than $r$ marks. If there were at most two interior points, the two-interior theorem and convexity would give disk success. Again all three centers remain interior. Since only the centers were unmarked and every surviving mark remains extreme, the hull vertices are precisely the labels with inherited marks. Thus every proper marked restriction succeeds by minimality. The same witnesses also work if fewer surviving original extremes are required on the boundary, as allowed in the definition in Section 1 of Dobbins and Lee. This answers their Question 4.3 negatively. Letting $r$ grow in the two separate arguments gives both unbounded-size assertions. $\square$
