#set document(title: "Sharp thresholds for Braess sets on pendant twins", author: "Luke6B", date: datetime(year: 2026, month: 11, day: 28))
#set page(paper: "a4", margin: (x: 25mm, top: 21mm, bottom: 21mm), numbering: "1")
#set text(font: "Libertinus Serif", size: 12pt, lang: "en")
#set par(justify: true, leading: 0.62em, spacing: 0.68em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 15pt)
#let tr = math.op("tr")
#let diag = math.op("diag")
#let sq = sym.square.stroked.small

#align(center)[
  #text(size: 22pt, weight: "bold")[Sharp thresholds for Braess sets\
  on pendant twins]

  #text(size: 10.5pt)[Luke6B #h(0.6em) / #h(0.6em) Research note #h(0.6em) / #h(0.6em) 28 November 2026 #h(0.6em) / #h(0.6em) #link("https://doi.org/10.5281/zenodo.24625828")[doi:10.5281/zenodo.24625828]]
]

#block(inset: (x: 12pt))[
  *Abstract.* Attach $k$ leaves to a vertex of a connected graph with $m$ edges.
  We determine when _every_ nonempty set of edges inserted among the leaves
  increases Kemeny's constant of the simple random walk: exactly when
  $4m > k+1$. At the boundary the only obstruction to strict increase is
  a clique insertion on a star rooted at its center. If the insertion has
  a prescribed size $1 <= ell <= k-1$, the extremal pattern is instead a
  star with $ell$ edges. Both thresholds extend to inserted edges of common
  conductance. The proof compares two inverse grounded Laplacians against
  a positive semidefinite matrix; the underlying degree bound is exact
  precisely for complete multipartite insertion patterns.
]

= Two thresholds

Let $H$ be a finite connected simple undirected graph rooted at $v$, with
positive edge conductances of total weight $m$. Allow $H$ to be just $v$
when $m=0$. Form $G_0$ by joining $k>=2$ new leaves to $v$, with unit
conductance on each spoke. Given a simple graph $F$ on the $k$ leaves with
$ell>=1$ edges, form $G_F$ by adding those edges simultaneously, each with
conductance $w>0$. The walk chooses an edge with probability proportional
to its conductance. Write $K(G)=sum_j pi_j h_(i j)$, where $pi$ is the
stationary distribution (normalized weighted degrees in the graph being
measured) and $h_(i j)$ is the mean hitting time, with
$h_(i i)=0$. This sum is independent of $i$. We use the strict convention:
the insertion is _Braess_ if $Delta=K(G_F)-K(G_0)>0$.

*Theorem 1 (unrestricted insertions).* Fix $k,m,w$. The inequality
$Delta>0$ holds for *all* rooted hosts of weight $m$ and *all* nonempty
insertions $F$ if and only if
$ w(4m-k+2)>3. $
At equality all changes are nonnegative, and a tie occurs exactly when
$H$ is a star centered at $v$ and $F=K_k$. Below the threshold this
same pair gives a strict decrease. We count a single vertex as a degenerate
centered star.

*Theorem 2 (a sparse edge budget).* Fix in addition $1<=ell<=k-1$.
The inequality $Delta>0$ holds for *all* hosts and *all* insertions with
exactly $ell$ edges if and only if
$ 4w(m+k-ell-1)>3. $
At equality the only ties have a centered star host, one insertion component
$K_(1,ell)$, and $k-ell-1$ untouched leaves. This pattern gives a strict
decrease below the threshold. The same test applies to all nonempty
insertions of *at most* $ell$ edges.

For unit weights Theorem 1 gives $m >= floor((k+1)/4)+1$ for unweighted
hosts. For a bare star, Theorem 2 says that exactly $k-1$ is the minimum
number of edges whose joint insertion can *decrease* $K$.

#pagebreak()
= Reducing the host to one number

Kirkland and Zeng [1] studied Braess edges on trees, and Ciardo [2,
Theorem 2.2] settled the single-edge pendant-twin case for nontrivial
connected hosts. Faught, Kempton and Knudson [3, Theorem 4.7] proved a
sufficient bound depending on $k$ and $ell$ for arbitrary unit-weight sets.
Breen, deBlieck and Vander Meulen [4, Corollary 4.5] obtained
$m>(k+1)/4$ when $F$ is the whole clique. The issue here is whether a
_proper subset_ could demand a larger host: the change for one insertion
cannot in general be inferred from the change for a larger set [3, Section 4].

*Grounded identity.* In any connected weighted graph of total edge weight
$W>0$, remove the row and column of $v$ from the combinatorial Laplacian.
Write $C$ for the inverse of this principal submatrix, and $a$ for the
remaining vector of (full-graph) weighted degrees. Then
$ K=tr(C diag(a)) - (a^top C a)/(2W). $
Indeed, the vector $h^j$ of hitting times to $j$ solves
$L h^j=d-2W e_j$ and $h^j_j=0$, where $d$ is the full degree vector.
The first-step equations give the rows other than $j$; the missing row follows
by summing, since the column sums vanish. Thus $h^v$ off the root is $C a$.
For $i!=v$, the vector $h^v-h^i+h_(v i) u$, with $u$ the all-ones vector,
vanishes at $v$ and has Laplacian $2W(e_i-e_v)$. Its $i$-th coordinate is
therefore both $2W C_(i i)$ and $h_(i v)+h_(v i)$. Average over $i$ with
weights $d_i/(2W)$ and use $v$ as the starting vertex for $K$. This proof
also works for periodic walks.

In the host alone put $s=sum_(x != v) d_H (x) h^H_(x v)$, taking $s=0$ for
the one-vertex host. Since every off-root hitting time is at least one,
$ s >= 2m-d_H (v) >= m. $
Equality $s=m$ holds precisely when all edges of $H$ meet $v$: the centered
star has all its off-root hitting times equal to one. The scalar $s/(2m)$
for $m>0$ is the mean hitting time of $v$ starting in stationarity.

For the insertion write $A,L_F,d=A u$ for its adjacency matrix, Laplacian
and _unweighted_ degree vector. Set
$ M=m+k, quad T=M+w ell, quad b=u+w d, quad D=diag(b), quad B=(I+w L_F)^(-1). $
The grounded Laplacian splits at $v$. The old host block does not change;
the new leaf block is $I+w L_F=D-w A$, in place of $I$. In the grounded
identity the host quadratic form is $s$, since $C_H a_H$ is the vector
of host hitting times. The trace difference on the leaves is
$R=tr(B D)-k$. Hence
$ Delta=R+(s+k)/(2M)-(s+b^top B b)/(2T). $
Using $B u=u$ and $u^top d=2ell$ gives the useful separation
$ Delta=c_H + R - (3w ell + w^2 d^top B d)/(2T),
  quad c_H=(w ell(s-m))/(2M T). $
In particular, for *each fixed insertion*, stars minimize the change
among all rooted hosts of weight $m$; every other host adds exactly $c_H>0$.

#pagebreak()
= A sharp degree bound

*Proposition 3.* Let $S_2=sum_i d_i^2$. With the notation above,
$ Delta >= c_H +
  (w ((w(4m+k)-3)ell-w S_2))/(2T(1+w k)). $
Equality holds if and only if $F$ is complete multipartite on *all* $k$
leaves. Isolated vertices are allowed in $F$, but a nonempty insertion
with an isolate cannot be an equality case.

*Proof.* For the $i$-th adjacency column $a_i=A e_i$ one has
$w a_i=b_i e_i-B^(-1)e_i$. Squaring in the quadratic form $B$ gives
$w^2 a_i^top B a_i=b_i^2 B_(i i)-b_i$, because the $i$-th diagonal
of $B^(-1)$ is $b_i$. Summing after division by $b_i$ yields
$R=w^2 tr(B A D^(-1) A)$. Thus the two terms that contain $B$ occur
_together_ as
$ 2T(Delta-c_H)+3w ell = w^2 tr(B A Q A), quad Q=2T D^(-1)-u u^top. $
By weighted Cauchy--Schwarz, $(u^top x)^2 <= (sum_i b_i) x^top D^(-1)x$.
As $2T-sum_i b_i=2m+k>0$, $Q$ is positive definite.

Write $J=u u^top$. The missing edges have positive semidefinite Laplacian
$L_(K_k)-L_F$. Inversion reverses positive definite matrix order:
$ B succ.eq B_0=(I+w L_(K_k))^(-1)=(I+w J)/(1+w k). $
Since $A Q A$ is positive semidefinite, replacing $B$ by $B_0$ gives
a lower bound on the trace. The two terms are explicit:
$ tr(B_0 A D^(-1) A)=
  sum_i (d_i+w d_i^2)/((1+w k)(1+w d_i))=(2ell)/(1+w k),
  quad d^top B_0 d=(S_2+4w ell^2)/(1+w k). $
Substitution cancels the terms in $ell^2$ and proves the inequality.
Comparing the two $B$-terms separately in the expression for $Delta$ would
not justify this step: the second term carries a minus sign.

For equality, positive definiteness of $Q$ shows that
$tr((B-B_0)A Q A)=0$ if and only if $(B-B_0)A=0$ (take the squared
Frobenius norm of $(B-B_0)^(1/2) A Q^(1/2)$).
Write $L_c=L_(K_k)-L_F$ for the Laplacian of the complement.
The resolvent identity gives $B-B_0=w B L_c B_0$, and
$L_c B_0=L_c/(1+w k)$. Thus equality is equivalent to $L_c A=0$.
Each adjacency column must be constant on every component of the
complement, i.e., any two nonadjacent vertices of $F$ have identical
neighborhoods. Along a path in the complement the corresponding adjacency
rows are identical; as their diagonal entries are zero, no two vertices
of this component can be adjacent in $F$. Different components are
completely joined. Conversely, such a partition makes every adjacency
column constant on each part. #sq

For example, if $F=K_(a,b)$ with $a+b=k$, then $S_2=k ell$ and the
bound is exact: $Delta=c_H+(w ell(4w m-3))/(2T(1+w k))$. On a centered
star host the sign does not depend on the sizes of the two parts.

#pagebreak()
= Proofs of the thresholds

*Unrestricted insertions.* Since $d_i<=k-1$,
$S_2<=2ell(k-1)$. With $ell>0$, equality forces every vertex of positive
degree to be universal, so $F=K_k$. Proposition 3 implies
$ Delta >= c_H+(w ell(w(4m-k+2)-3))/(2T(1+w k)). $
The clique is complete multipartite and attains the degree estimate;
a centered star makes $c_H=0$. This proves Theorem 1, including sharpness
and the equality statement. For integer $m$, a unit-edge star with $m$
edges realizes the witness. For real $m>0$ a single host edge of
conductance $m$ suffices.

*Fixed sparse budget.* By host reduction it suffices to study a centered
star. Denote its change by $D_*(F;k,m)$ (with $w$ fixed). For each
nontrivial connected component $C$ of $F$, write $r=|E(C)|$, $q=|V(C)|$
and put
$ m_C=m+k-q+w(ell-r). $
Then the component considered on its own has the same total post-insertion
weight $m_C+q+w r=T$. The leaf matrices $A,B,D$ are block diagonal. In
the star formula for $Delta$, $R$, $3w ell$, and $w^2 d^top B d$ are all
additive over these blocks; an isolated leaf contributes zero to each.
Consequently
$ D_*(F;k,m)=sum_C D_*(C;q,m_C). $
This is a decomposition of the _change_, not a claim that Kemeny's
constant is additive on connected components.

In $C$, each edge $i j$ satisfies $d_i+d_j<=r+1$: the two sets of
incident edges meet only at $i j$. Hence
$S_2(C)=sum_(i j in E(C))(d_i+d_j)<=r(r+1)$, and connectedness gives
$q<=r+1$. On a centered star host, the bound in Proposition 3 applied
to $C$ has the sign of $w(4m_C+q-frac(S_2(C),r))-3$. Now
$ 4m_C+q-frac(S_2(C),r)
  =4(m+k)+4w(ell-r)-3q-frac(S_2(C),r)
  >=4(m+k-ell-1). $
This proves strict increase above the claimed threshold. At equality, a
zero change requires $s=m$, a single nontrivial component ($r=ell$),
$q=r+1$, and $S_2(C)=r(r+1)$. The component is a tree in which every
two edges meet: if two were disjoint, the incident-edge bound would be
strict for at least one edge. Such a tree is a star, including the
one-edge case.

Conversely, choose $F$ to be $K_(1,ell)$ and isolates; the unused spokes
belong to an enlarged centered star host of weight $m+k-ell-1$. The
complete bipartite formula at the end of Section 3 gives exactly the sign
of $4w(m+k-ell-1)-3$. This proves necessity, the tie, and strict reversal.
Since the threshold only becomes harder to meet when $ell$ increases,
the witness with exactly $ell$ edges also proves the budget version. #sq

#pagebreak()
= Consequences and checks

*When a bare star first benefits.* Take the
original graph to be just a star with $k$ leaves, and $w=1$. Every
insertion of between one and $k-2$ edges strictly increases $K$, whereas
a star on the leaves with $k-1$ edges strictly decreases it. Thus the
minimum number of added edges that can *improve* the walk, in the sense
of decreasing $K$, is $k-1$. If the host already contains at least one
unit edge, all insertions of up to $k-1$ edges strictly increase $K$,
irrespective of the structure of the host.

The bare-star witness also admits a direct check. The old center and the
center of the inserted star are adjacent and each sees all $k-1$ remaining
vertices. Differences within the latter group give eigenvalue zero with
multiplicity $k-2$; the difference of the centers gives $-1/k$.
The two-cell transition quotient has eigenvalues $1$ and $-(k-1)/k$.
Subtracting $K(G_0)=k-1/2$ from the resulting eigenvalue sum gives
$Delta=frac(-3(k-1),2(k+1)(2k-1))<0$.

*Seven leaves.* For the centered unit-edge star host and $F=K_7$, the
clique formula specializes to $Delta=frac(21(4m-8),16(m+28))$. All three
signs occur without changing the added set:

#align(center)[#table(
  columns: (auto, auto, auto, auto), inset: (x: 13pt, y: 4pt), stroke: none,
  table.hline(stroke: 0.7pt), [Host edges $m$], [$1$], [$2$], [$3$],
  table.hline(stroke: 0.35pt), [$K(G_F)-K(G_0)$], [$-21/116$], [$0$], [$21/124$],
  table.hline(stroke: 0.7pt),
)]

*A dense prescribed budget.* Proposition 3 remains a certificate even
when $k<=ell<binom(k,2)$. For instance de Caen's inequality [5],
$S_2<=ell(k-2+frac(2ell,k-1))$, gives the sufficient condition
$w(4m+2-frac(2ell,k-1))>3$. We do not claim that this budget-specific
bound is sharp at every density. We also do not assume that increasing
the weight of just one inserted edge preserves the sign: the parameter
$w$ is common to all the inserted edges.

*Computational check.* Independently of the grounded comparison, the
companion verifier computes the characteristic polynomial $p$ of $a P$,
where $P$ is the full transition matrix and $a$ clears its denominators.
Since $a$ is a simple root, the spectral expression for $K$ [2, Eq. (1)]
gives $K=frac(a p''(a),2p'(a))$. The integer-polynomial check covers all 1,245
nonempty insertion graphs up to isomorphism on two through seven vertices,
including disconnected graphs, at $w=1/8,1/2,1,3$. It tests both sharp
boundaries and the multipartite equality condition. These finite checks
are not used in the proofs.

#heading(numbering: none)[References]
#set text(size: 10.5pt)
#set par(spacing: 0.45em)
\[1\] S. Kirkland and Z. Zeng, Kemeny's constant and an analogue of Braess'
paradox for trees. _Electronic Journal of Linear Algebra_ *31* (2016), 444--464.
#link("https://doi.org/10.13001/1081-3810.3222")[doi:10.13001/1081-3810.3222].

\[2\] L. Ciardo, The Braess' paradox for pendent twins. _Linear Algebra and
its Applications_ *590* (2020), 304--316.
#link("https://doi.org/10.1016/j.laa.2019.12.040")[doi:10.1016/j.laa.2019.12.040].

\[3\] N. Faught, M. Kempton and A. Knudson, A 1-separation formula for the
graph Kemeny constant and Braess edges. _Journal of Mathematical Chemistry_
*60* (2022), 49--69.
#link("https://doi.org/10.1007/s10910-021-01294-8")[doi:10.1007/s10910-021-01294-8].

\[4\] J. Breen, E. deBlieck and K. N. Vander Meulen, Kemeny's constant and
Braess cliques in graphs. Preprint (2026),
#link("https://arxiv.org/abs/2608.04150v1")[arXiv:2608.04150v1].

\[5\] D. de Caen, An upper bound on the sum of squares of degrees in a graph.
_Discrete Mathematics_ *185* (1998), 245--248.
#link("https://doi.org/10.1016/S0012-365X(97)00213-6")[doi:10.1016/S0012-365X(97)00213-6].
