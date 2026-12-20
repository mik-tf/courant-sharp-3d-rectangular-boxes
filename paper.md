---
title: "Courant-Sharp Dirichlet Eigenvalues of Three-Dimensional Rectangular Boxes: A Complete Classification with Certified Regions and a Lean 4 Assembly"
description: "A complete classification of the Courant-sharp Dirichlet eigenvalues of all rectangular boxes in three dimensions, by six explicit families, with certified numerics and a Lean 4 assembly."
author: "Michaël Perreault"
date: "2026-12-20"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "Courant-sharp eigenvalues of 3D boxes"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** An eigenvalue $\lambda_k$ of the Dirichlet Laplacian is Courant-sharp when some eigenfunction of $\lambda_k$, with $k$ the smallest index of $\lambda_k$, has exactly $k$ nodal domains. We classify the Courant-sharp Dirichlet eigenvalues of every rectangular box in $\mathbb{R}^3$. Up to similarity the box is $(0,1)\times(0,b)\times(0,c)$ with $1\ge b\ge c$; with $B=b^{-2}$ and $C=c^{-2}$ the eigenvalues are $\pi^2(m^2+Bn^2+Cp^2)$. We prove that $\pi^2L$ is Courant-sharp if and only if $L=m^2+Bn^2+Cp^2$ for a state $(m,n,p)$ in one of six explicit families: $(m,1,1)$ with $m^2\le 1+3B$; $(1,2,1)$ with $B=1$; $(2,2,1)$, $(3,2,1)$ and $(4,2,1)$ in three bounded windows; and $(1,1,2)$ on the cube. Equivalently, $\pi^2L$ is Courant-sharp if and only if some state at level $L$ is a product state whose index equals $mnp$. Sufficiency is an exact counting lemma. Necessity splits the parameter plane into a needle $B>37$, a slab $C>66B$, a band $8<B\le 37$ and a compact box $1\le B\le 8$, $C\le 66B$. Each region is closed by Faber-Krahn bounds, a small set of nodal domain bounds for degenerate eigenspaces proved here, exact rational sweeps over resonance lines, and two standalone zero-`libm` C99 interval nodal certifiers using hardware SSE2 directed rounding (`FE_UPWARD`), zero fused multiply-add instructions, and byte-identical outputs at `-O0` and `-O2`. The cube gives exactly $\lambda_1$ and $\lambda_2$, which agrees with the known result, and the slab reduction recovers the square and irrational-rectangle results while settling all rational rectangles $B\ge 1$. The logical assembly for rational parameters $B,C$, from the five region hypotheses and the exact counting lemma to the classification, is checked in standalone Lean 4 with no `sorry` and only the standard axioms, while the real-parameter classification rests on the written analytic lemmas, exact rational sweeps, and directed-rounding certifiers. Version 2.0 corrects 1 statement of version 1.0.1; see the Version history.

**Keywords.** Courant nodal domain theorem; Courant-sharp eigenvalues; Dirichlet Laplacian; rectangular box; nodal domains; Faber-Krahn inequality; computer-assisted proof; interval arithmetic; Lean 4.

*Version 2.0, 2026-12-20. DOI: [doi:10.5281/zenodo.25399120](https://doi.org/10.5281/zenodo.25399120). This work is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

# Introduction {#sec.intro}

Let $\Omega\subset\mathbb{R}^3$ be a bounded domain and let $0<\lambda_1<\lambda_2\le\lambda_3\le\cdots$ be the Dirichlet eigenvalues of $-\Delta$ on $\Omega$, counted with multiplicity. Courant's theorem [Cou23; CH53] says that an eigenfunction of $\lambda_k$ has at most $k$ nodal domains. When $\lambda_k$ is repeated, the bound is sharpest for the smallest index $k$ with that value, and the eigenvalue is called Courant-sharp if some eigenfunction of it reaches that bound. Pleijel [Ple56] showed that only finitely many eigenvalues are Courant-sharp, and the problem of listing them has been settled for the square [BH15], the cube [HK15], the ball [HPS], several tori and triangles [Len; BH16], and for Neumann and Robin conditions in some planar cases [HPS14; GL]. Van den Berg and Gittins [vdBG16] bound the number of Courant-sharp eigenvalues in terms of geometry.

This paper treats every rectangular box. After scaling and permuting the axes, the box is
$$\Omega_{b,c}=(0,1)\times(0,b)\times(0,c),\qquad 1\ge b\ge c>0,\qquad B=b^{-2},\quad C=c^{-2},\quad 1\le B\le C. \tag{P}$$
Its Dirichlet eigenvalues are $\pi^2L$ with $L=Q(m,n,p)=m^2+Bn^2+Cp^2$, over states $(m,n,p)$ of positive integers, and the eigenfunction of a state is $\sin(m\pi x)\sin(n\pi y/b)\sin(p\pi z/c)$, which has $mnp$ nodal domains. The smallest index of $\pi^2L$ is $k(L)=1+\#\{(m,n,p):Q(m,n,p)<L\}$.

```{=latex}
\renewcommand{\thetheorem}{A}
\begin{theorem}[classification]\label{thm:A}
```

*Let $1\le B\le C$. The Dirichlet eigenvalue $\pi^2L$ of $\Omega_{b,c}$ is Courant-sharp if and only if $L=m^2+Bn^2+Cp^2$ for a state $(m,n,p)$ in one of the six families: $(m,1,1)$ with $m\ge 1$ and $3B\ge m^2-1$ (index $m$); $(1,2,1)$ with $B=1$ (index $2$); $(2,2,1)$ with $B\le 5/3$ and $C\ge 1+B$ (index $4$); $(3,2,1)$ with $8/5\le B\le 7/3$ and $C\ge (8+3B)/3$ (index $6$); $(4,2,1)$ with $B=3$ and $C\ge 8$ (index $8$); and $(1,1,2)$ with $B=C=1$ (index $2$). In each case the index of $\pi^2L$ is $mnp$ and the product eigenfunction of the state has $mnp$ nodal domains.*

```{=latex}
\end{theorem}
\renewcommand{\thetheorem}{\arabic{theorem}}
```

<!-- statement
id: thm-A
label: PROVED
-->

```{=latex}
\begin{proof}
```

Sufficiency is the product lemma and the family lemma of Section 2. Necessity is proved region by region: the needle $B>37$ in Section 4, the slab $C>66B$ in Section 5, the band $8<B\le 37$ in Section 6 and the box $1\le B\le 8$, $C\le 66B$ in Section 7. These four regions cover $1\le B\le C$. In each region every Courant-sharp eigenvalue is shown to have a state that lies below (Definition in Section 2), and the family lemma turns that into the six families above.

```{=latex}
\end{proof}
```

Table 1 collects the six families of Theorem A together with their parameter conditions and Courant indices.

| State | Condition | Index $k$ |
|---|---|---|
| $(m,1,1)$, $m\ge1$ | $3B\ge m^2-1$ | $m$ |
| $(1,2,1)$ | $B=1$ | $2$ |
| $(2,2,1)$ | $B\le 5/3$, $C\ge 1+B$ | $4$ |
| $(3,2,1)$ | $8/5\le B\le 7/3$, $C\ge (8+3B)/3$ | $6$ |
| $(4,2,1)$ | $B=3$, $C\ge 8$ | $8$ |
| $(1,1,2)$ | $B=C=1$ | $2$ |

: The six Courant-sharp families of rectangular boxes in $\mathbb{R}^3$.

Three consequences are worth stating. On the cube $B=C=1$ only $\lambda_1$ ($L=3$) and $\lambda_2$ ($L=6$) are Courant-sharp, as Helffer and Kiwan showed [HK15]. For thin needles $B>37$ the Courant-sharp eigenvalues are exactly $\pi^2(m^2+B+C)$ with $m^2\le 1+3B$, so their number grows like $\sqrt{3B}$. For flat slabs $C>66B$ the classification reduces to that of the rectangle $(0,1)\times(0,b)$.

The logical assembly for rational parameters $B=b/d$, $C=c/d$ is checked in Lean 4 [dMU21]. The region certificates enter as hypotheses of a single structure, so the kernel checks that they, together with the exact arithmetic of Section 2, give the classification; Theorem A for all real $1\le B\le C$ is established in Sections 2 to 7.

```{=latex}
\renewcommand{\thetheorem}{M}
\begin{theorem}[Lean assembly]\label{thm:main}
```

*Let $b,c,d$ be natural numbers with $0<d\le b\le c$, so that $B=b/d$ and $C=c/d$ are rational, and let $\mathrm{IsCS}(b,c,d,L)$ be any predicate with the five certified properties (P1) to (P5) of Section 8: a state that lies below gives a Courant-sharp level, and in each of the four parameter regions (needle, band, slab, box) a Courant-sharp level has a state that lies below. Then*
$$\mathrm{IsCS}(b,c,d,L)\iff \exists\, m,n,p\ge1:\ dm^2+bn^2+cp^2=L\ \text{ and }\ \mathrm{Family}(b,c,d,m,n,p).$$

```{=latex}
\end{theorem}
\renewcommand{\thetheorem}{\arabic{theorem}}
```

<!-- statement
id: thm-main
label: PROVED
-->

```{=latex}
\begin{proof}
```

This is the theorem `CourantBoxes.classification` in `lean/CourantBoxes/Main.lean`. The Lean kernel checks it with no `sorry`, no `native_decide` and no custom axiom (Section 8).

```{=latex}
\end{proof}
```

**Strategy.** A Courant-sharp eigenvalue needs an eigenfunction with as many nodal domains as its index. For a simple eigenvalue the eigenfunction is a product and its count is $mnp$, so the question is pure arithmetic. The hard cases are repeated eigenvalues, where a sum of products can in principle have more domains than any single product. The proof has four pillars.

1. An exact product lemma: the index is at least $mnp$ for every state at the level, with equality exactly when the state lies below, and lying below is three linear inequalities (Section 2).
2. A toolbox of nodal domain bounds for sums of product modes, each proved by reducing to one or two dimensions (Section 3).
3. Four region certificates: Faber-Krahn covers by exact rational cells, exact sweeps along resonance lines with the toolbox, and two interval nodal certifiers for the few hundred eigenvalues no tool closes (Sections 4 to 7).
4. A Lean 4 assembly of the regions and the arithmetic (Section 8), with a reproducible closure run (Sections 9 and 10).

```{=latex}
\begin{figure}[H]
\centering
\includegraphics[width=0.92\linewidth]{figures/courant_sharp_3d_box_map.pdf}
\caption{The parameter plane $1\le B\le C$ on logarithmic axes, the four certified regions and the six Courant-sharp families.}
\end{figure}
```

<!-- audio-description
Figure 1 is a map of box shapes on logarithmic axes, with the parameter B running left to right from 1 and C running upward from B, so only the region on and above the diagonal C equal to B is drawn. Four shaded regions tile it. A pale blue region covers B up to 8 and C up to 66 times B. A pale green vertical strip covers B from 8 to 37. An orange region fills everything to the right of B equal to 37. A lilac region lies above a dashed line C equal to 66 times B. Short vertical tick marks labelled with m mark where the family (m,1,1) becomes Courant sharp, at 3B equal to m squared minus 1. Near the left edge two small hatched patches show the windows of the families (2,2,1) and (3,2,1), a red ray rises along B equal to 3 for the family (4,2,1), a short segment on B equal to 1 marks the family (1,2,1), and a single marker at B equal to C equal to 1 marks the cube.
-->

Figure 1 shows the plane of shapes, with $B$ across and $C$ up. The pale blue region is the box $B\le 8$, $C\le 66B$; the pale green strip is the band $8<B\le 37$; the orange region to the right is the needle $B>37$; the lilac region above the dashed line $C=66B$ is the slab. The vertical marks labelled $m$ show where the family $(m,1,1)$ switches on, at $3B=m^2-1$. The hatched patches near the left edge are the windows of the families $(2,2,1)$ and $(3,2,1)$, the red ray at $B=3$ is the family $(4,2,1)$, the short segment on $B=1$ is the family $(1,2,1)$, and the marker at $B=C=1$ is the cube.

# Separation of variables {#sec.sep}

A state is a triple $s=(m,n,p)$ of positive integers and its level is $Q(s)=m^2+Bn^2+Cp^2$. We write $\mu(u)$ for the number of nodal domains of $u$ and $E(L)$ for the eigenspace of $\pi^2L$, spanned by the product eigenfunctions of the states at level $L$.

**Definition.** A state $(m,n,p)$ at level $L$ lies below if every state $s'$ with $Q(s')<L$ satisfies $s'\le(m,n,p)$ componentwise.

```{=latex}
\begin{lemma}[product lemma]\label{lem:product}
```

*Let $s=(m,n,p)$ be a state at level $L$. Then $k(L)\ge mnp$, with equality if and only if $s$ lies below. If some state at level $L$ lies below, $\pi^2L$ is Courant-sharp with index $mnp$. A simple eigenvalue is Courant-sharp if and only if its state lies below.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-product
label: PROVED
-->

```{=latex}
\begin{proof}
```

Every state $s'\le s$ with $s'\ne s$ has $Q(s')<Q(s)$, since $Q$ is strictly increasing in each index. There are $mnp-1$ such states, so $\#\{Q<L\}\ge mnp-1$ and $k(L)\ge mnp$. Equality holds exactly when no other state has $Q<L$, that is when $s$ lies below. In that case the product eigenfunction of $s$ has $mnp=k(L)$ nodal domains. For a simple eigenvalue the only eigenfunctions are multiples of the product, with $mnp$ domains, and $mnp=k(L)$ exactly when $s$ lies below.

```{=latex}
\end{proof}
```

The Lean development proves the strict monotonicity as `box_lt` in `ProductLemma.lean`. So necessity only concerns repeated eigenvalues with no state that lies below.

```{=latex}
\begin{lemma}[three inequalities]\label{lem:xyz}
```

*A state $(m,n,p)$ lies below if and only if*
$$\text{(X) } 2m+1\ge B(n^2-1)+C(p^2-1),\quad \text{(Y) } B(2n+1)\ge m^2-1+C(p^2-1),\quad \text{(Z) } C(2p+1)\ge m^2-1+B(n^2-1).$$

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-xyz
label: PROVED
-->

```{=latex}
\begin{proof}
```

A state outside the box $\{s'\le s\}$ exceeds $s$ in some coordinate, say $m'\ge m+1$, and then $Q(s')\ge Q(m+1,1,1)$. So $s$ lies below if and only if the three states $(m+1,1,1)$, $(1,n+1,1)$ and $(1,1,p+1)$ have level at least $L$. Expanding $(m+1)^2+B+C\ge m^2+Bn^2+Cp^2$ gives (X), and the other two give (Y) and (Z). The Lean theorem is `below_iff_xyz`.

```{=latex}
\end{proof}
```

```{=latex}
\begin{lemma}[family lemma]\label{lem:family}
```

*For $1\le B\le C$, a state lies below if and only if it belongs to one of the six families of Theorem A.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-family
label: PROVED
-->

```{=latex}
\begin{proof}
```

Suppose $p\ge2$. If $n=1$, (Y) gives $3B\ge m^2-1+3C\ge m^2-1+3B$, so $m=1$, $p=2$ and $B=C$, and then (X) reads $3\ge 3C$, so $B=C=1$: the cube state $(1,1,2)$. If $n\ge2$, (X) gives $B(n^2+2)\le 2m+1$ and (Y) gives $m^2-1\le B(2n-2)$, so $m^2-1\le (2m+1)(2n-2)/(n^2+2)\le \tfrac{4}{11}(2m+1)$, which forces $m=1$; then (X) reads $3\ge 3B+3C\ge6$, a contradiction.

Suppose $p=1$. If $n\ge3$, (X) and $B\ge1$ give $2m+1\ge n^2-1\ge 8$, and (X) with (Y) give $m^2-1\le (2m+1)(2n+1)/(n^2-1)\le \tfrac78(2m+1)$, which fails for $m\ge3$. If $n=2$, (X) and (Y) read $3B\le 2m+1$ and $5B\ge m^2-1$, so $m\le4$, and (Z) reads $3C\ge m^2-1+3B$. The four values $m=1,2,3,4$ give exactly the families $(1,2,1)$, $(2,2,1)$, $(3,2,1)$ and $(4,2,1)$. If $n=1$, (X) holds trivially, (Y) reads $3B\ge m^2-1$, and (Z) follows from (Y) since $C\ge B$. The Lean theorem is `below_iff_family`.

```{=latex}
\end{proof}
```

Lemmas 1 to 3 prove the "if" direction of Theorem A. A level can carry a state that lies below and other states at the same time: when $m^2=1+3B$, the state $(m,1,1)$ shares its level with $(1,2,1)$ and the eigenvalue is still Courant-sharp.

**Two-dimensional reduction.** When $L<1+B+4C$ no state at level $L$ has $p\ge2$, so every eigenfunction is $\sin(\pi z/c)\,v(x,y)$ with $v$ a Dirichlet eigenfunction of the rectangle $(0,1)\times(0,b)$ at $\Lambda=L-C$, and the two indices agree. So $\pi^2L$ is Courant-sharp for the box if and only if $\pi^2\Lambda$ is Courant-sharp for the rectangle. We write $\sigma=(L-C)/B$ for the rectangle level in units of $B$.

```{=latex}
\begin{lemma}[Faber-Krahn bounds]\label{lem:fk}
```

*Every eigenfunction of $\pi^2L$ on $\Omega_{b,c}$ has at most $\frac{3L^{3/2}}{4\pi\sqrt{BC}}$ nodal domains. Every Dirichlet eigenfunction of $\pi^2\Lambda$ on the rectangle $(0,1)\times(0,b)$ has at most $\frac{\pi\Lambda}{j_0^2\sqrt B}$ nodal domains, where $j_0$ is the first zero of $J_0$ and $j_0^2\ge 5.783$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-fk
label: PROVED
-->

```{=latex}
\begin{proof}
```

Each nodal domain $D$ has first eigenvalue $\pi^2L$, and the Faber-Krahn inequality gives $\pi^2L\ge \lambda_1(\text{ball of volume }|D|)=\pi^2(4\pi/(3|D|))^{2/3}$, so $|D|\ge \frac{4\pi}{3}L^{-3/2}$. The box has volume $bc=(BC)^{-1/2}$; dividing gives the first bound. The planar bound is the same argument with $|D|\ge \pi j_0^2/(\pi^2\Lambda)$ and area $b=B^{-1/2}$.

```{=latex}
\end{proof}
```

In particular $\pi^2L$ is not Courant-sharp when $16\pi^2k^2BC>9L^3$. All such tests below use the rational enclosure $333/106\le\pi\le 355/113$ and exact rational arithmetic.

# Nodal bounds for degenerate eigenspaces {#sec.tools}

The certificates need upper bounds on $\mu(u)$ for $u$ in a repeated eigenspace. Each bound below applies when the states of $E(L)$ have a special shape, and each reduces the count to fewer dimensions. Write $t$ for the scaled coordinate in $(0,\pi)$ on an axis.

```{=latex}
\begin{lemma}[fibre elimination]\label{lem:zelim}
```

*Let $A$ and $W$ be continuous on a planar domain $D$. The connected components of $\{(x,t):A(x)+\cos(t)\,W(x)>0\}$ in $D\times(0,\pi)$ correspond one to one to the components of $\{A+|W|>0\}$ in $D$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-zelim
label: PROVED
-->

```{=latex}
\begin{proof}
```

For fixed $x$, the function $t\mapsto A(x)+\cos(t)W(x)$ is monotone, so its positive set is an interval, nonempty exactly when $A(x)+|W(x)|>0$. The projection to $D$ is then a map onto $\{A+|W|>0\}$ with connected fibres, open and continuous, and it induces a bijection on components.

```{=latex}
\end{proof}
```

```{=latex}
\begin{lemma}[mid-slice lemma]\label{lem:mid}
```

*Suppose every state of $E(L)$ has $z$-index $1$ or $2$, so every $u\in E(L)$ is $u=\sin t\,A(x,y)+\sin 2t\,W(x,y)$ with $A$ in the planar eigenspace of $L-C$ and $W$ in that of $L-4C$. Then $\mu(u)\le\max\big(\sup\mu(A),\,2\sup\mu(W)\big)$, the suprema over the planar eigenspaces. By permuting the three coordinate axes (replacing $C$ by the coefficient $c_z\in\{1,B,C\}$ of the chosen axis), the same bound holds along any axis.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-mid
label: PROVED
-->

```{=latex}
\begin{proof}
```

Up to permuting coordinates, take $z$ to be the third axis with coefficient $C$ and coordinate $t\in(0,\pi)$. Rescale the box to $(0,\pi)^3$, so that the operator becomes $-(\partial_x^2+B\partial_y^2+C\partial_t^2)$ up to a constant factor, with $A$ and $W$ eigenfunctions of $\Delta'=\partial_x^2+B\partial_y^2$ on $R=(0,\pi)^2$ with eigenvalues $\lambda_A>\lambda_W$, $\lambda_A-\lambda_W$ a positive multiple of $3C$. If $A\equiv0$ then $u=\sin 2t\,W$ and $\mu(u)=2\mu(W)$; if $W\equiv0$ then $u=\sin t\,A$ and $\mu(u)=\mu(A)$. Let $A\not\equiv0$ and $W\not\equiv0$ (so $\lambda_W>0$); we show $\mu(u)\le\mu(A)$. Write $u=\sin t\,v$ with $v=A+2wW$, $w=\cos t\in(-1,1)$. By Lemma \ref{lem:zelim} (applied to $A$ and $2W$, and to $-A$ and $2W$), the positive nodal domains of $u$ correspond one to one to the components of $P^+=\{A+2|W|>0\}$, and the negative ones to the components of $P^-=\{-A+2|W|>0\}$.

Let $K$ be a component of $P^+$. If $K$ contains a point with $A>0$, it contains the whole positive nodal domain of $A$ through that point, and distinct components contain distinct domains. We show that the other case, $A\le0$ on $K$, is impossible. In that case $W\neq0$ on $K$, so $\varphi=|W|$ is smooth on $K$ with $\Delta'\varphi=-\lambda_W\varphi$, and $g=-A\ge0$ on $K$; $g\not\equiv0$ on $K$ because $A$ is a nonzero trigonometric polynomial, hence real analytic. Put $F=A+2|W|=2\varphi-g$. Since $K$ is a component of the open set $\{F>0\}$ and $F$ is continuous on $\overline R$ and vanishes on $\partial R$, $F=0$ on $\partial K$. For a regular value $\varepsilon>0$ of $F$ on $K$ (almost every $\varepsilon$, by Sard's theorem) let $K_\varepsilon=\{F>\varepsilon\}\cap K$. Its closure is a compact subset of $K$ and its boundary is the smooth compact curve $\{F=\varepsilon\}\cap K$. With $M=\mathrm{diag}(1,B)$, $\Delta'=\mathrm{div}(M\nabla\,\cdot)$ and $\partial_\nu$ the outward conormal derivative, $\partial_\nu F=-\nabla F\cdot M\nabla F/|\nabla F|\le0$ on $\partial K_\varepsilon$, that is $\partial_\nu g\ge2\partial_\nu\varphi$, while $g=2\varphi-\varepsilon$ there. Hence, as $\varphi\ge0$,
$$\varphi\,\partial_\nu g-g\,\partial_\nu\varphi\ \ge\ 2\varphi\,\partial_\nu\varphi-(2\varphi-\varepsilon)\,\partial_\nu\varphi=\varepsilon\,\partial_\nu\varphi\quad\text{on }\partial K_\varepsilon,$$
and Green's identity for $\Delta'$ gives
$$-(\lambda_A-\lambda_W)\int_{K_\varepsilon}\varphi g=\int_{K_\varepsilon}(\varphi\Delta'g-g\Delta'\varphi)=\int_{\partial K_\varepsilon}(\varphi\,\partial_\nu g-g\,\partial_\nu\varphi)\ \ge\ \varepsilon\int_{K_\varepsilon}\Delta'\varphi=-\varepsilon\lambda_W\int_{K_\varepsilon}\varphi\ \ge\ -\varepsilon\lambda_W\int_K\varphi .$$
Letting $\varepsilon\to0$ along regular values, $K_\varepsilon$ increases to $K$ and monotone convergence gives $\int_K\varphi g\le0$. As $\varphi>0$ and $g\ge0$ on $K$, $g\equiv0$ on $K$, a contradiction. Hence every component of $P^+$ contains a positive nodal domain of $A$, and in the same way, with $g=A$ and $F=-A+2|W|$, every component of $P^-$ contains a negative one. So $\mu(u)\le\mu(A)$.

The proof uses only that $A$ and $W$ are Dirichlet eigenfunctions of one operator $\mathrm{div}(M\nabla\,\cdot)$, $M$ a constant positive diagonal matrix, on a product of intervals, with $\lambda_A>\lambda_W$ and $A$ a nonzero trigonometric polynomial. It therefore holds verbatim one dimension lower, for $u=\sin t\,A(x)+\sin2t\,W(x)$ on a rectangle with $A,W$ Dirichlet eigenfunctions on an interval, where the level sets are finite sets of points. The lemma needs $u$ to be an eigenfunction and fails for general sums $f\sin t+g\sin 2t$: for instance $f=-\tfrac{3}{2}\sin x\sin y$ ($\mu(f)=1$) and $g=\sin x\sin y\,(\tfrac{1}{4}+\cos^2 2x)>0$ ($\mu(g)=1$) give $f+2|g|=\sin x\sin y\cos 4x$, which has $3$ positive components, so $\mu(f\sin t+g\sin 2t)=4>2=\max(\mu(f),2\mu(g))$.

```{=latex}
\end{proof}
```

```{=latex}
\begin{lemma}[transverse lemma]\label{lem:atl}
```

*Suppose that along one axis $x$ every state of $E(L)$ has transverse indices in $\{(1,1),(2,1),(1,2)\}$, each pattern occurring at most once, with $x$-indices $m_1,m_2,m_3$ respectively. Then $\mu(u)\le\max(m_1,2m_2,2m_3)$ for every $u\in E(L)$, and $\mu(u)\le 2\max(m_2,m_3)$ if the pattern $(1,1)$ is absent.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-atl
label: PROVED
-->

```{=latex}
\begin{proof}
```

Write $t$ for the coordinate along the $z$-axis of the transverse pair. The listed patterns have $z$-index $1$ or $2$, so every $u\in E(L)$ is $u=\sin t\,A(x,y)+\sin 2t\,W(x,y)$, where $A$ lies in the planar eigenspace of $L-C$, spanned by the states with pattern $(1,1)$ or $(2,1)$, and $W$ lies in the planar eigenspace of $L-4C$, spanned by the state with pattern $(1,2)$. Lemma \ref{lem:mid} gives $\mu(u)\le\max\big(\sup\mu(A),2\sup\mu(W)\big)$. The space of $W$ is spanned by the single product $\sin(m_3x)\sin y$ when $(1,2)$ is present, so $\sup\mu(W)=m_3$, and it is $\{0\}$ otherwise. Each $A$ has the form $A=\sin y\,a(x)+\sin 2y\,b(x)$ with $a$ a multiple of $\sin(m_1x)$ and $b$ a multiple of $\sin(m_2x)$, and $A$ is a Dirichlet eigenfunction of the rectangle. The planar form of Lemma \ref{lem:mid}, applied in the variable $y$, gives $\mu(A)\le\max(\sup\mu(a),2\sup\mu(b))\le\max(m_1,2m_2)$, where $\sup\mu(a)=0$ if $(1,1)$ is absent. Combining the two bounds gives $\mu(u)\le\max(m_1,2m_2,2m_3)$, and $\mu(u)\le2\max(m_2,m_3)$ when $(1,1)$ is absent.

```{=latex}
\end{proof}
```

```{=latex}
\begin{lemma}[divisor split]\label{lem:gcd}
```

*If an integer $g>1$ divides the $x$-index of every state of $E(L)$, then every $u\in E(L)$ vanishes on the planes $x=r/g$, and $\mu(u)\le g\,\mu_{\max}(E')$, where $E'$ is the eigenspace of the box $(0,1/g)\times(0,b)\times(0,c)$ obtained by dividing the $x$-indices by $g$. In particular $\mu(u)\le g\,k'$ with $k'$ the index of $E'$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-gcd
label: PROVED
-->

```{=latex}
\begin{proof}
```

Each $\sin(gm't)$ vanishes at $t=r\pi/g$, so the planes cut the box into $g$ slabs, and on each slab $u$ restricts to an element of $E'$ up to reflection. Nodal domains do not cross the planes, so their number is the sum over the slabs. Courant's theorem on a slab gives the second form.

```{=latex}
\end{proof}
```

The divisor split can be applied recursively and combined with the transverse lemma. When every state has the same index $c_0$ on one axis, the same argument with the planes of $\sin(c_0t)$ gives $\mu\le c_0\,k_2(L')$, where $k_2(L')$ is the planar index of the remaining two-dimensional level; we call this the common coordinate bound.

```{=latex}
\begin{lemma}[two-mode lemma]\label{lem:acl}
```

*Suppose every state of $E(L)$ has $z$-index $1$ or $2$, there is a single state $s^*=(m^*,n^*,p^*)$ with $z$-index $1$, and every state with $z$-index $2$ has $y$-index $1$. Then $\mu(u)\le\max\big(m^*n^*p^*,\ \max_t m_tn_tp_t\big)$ for all $u\in E(L)$, where $t$ runs over the states with $z$-index $2$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-acl
label: PROVED
-->

```{=latex}
\begin{proof}
```

Up to permuting the three coordinate axes, take $z$ to be the third coordinate (with coefficient $c_z\in\{1,B,C\}$) and $y$ to be the second, so $s^*=(m^*,n^*,1)$ is the unique state of $E(L)$ with $z$-index $1$ and every state with $z$-index $2$ has $y$-index $1$. Because the level $L=m_t^2c_x+c_y+4c_z$ is fixed, $m_t$ is uniquely determined, so there is at most one state $t=(m_t,1,2)$ with $z$-index $2$. If there is none, every $u\in E(L)$ is a multiple of $\phi_{s^*}$ and $\mu(u)=m^*n^*p^*$. Otherwise every $u\in E(L)$ decomposes as $u=\sin t_z\,A(t_x,t_y)+\sin 2t_z\,W(t_x,t_y)$ on $(0,\pi)^3$, where $A$ lies in the one-dimensional planar eigenspace of $L-c_z$ spanned by $\sin(m^*t_x)\sin(n^*t_y)$, so $\sup_{A\neq 0}\mu(A)=m^*n^*=m^*n^*p^*$, and $W$ lies in the one-dimensional planar eigenspace of $L-4c_z$ spanned by $\sin(m_tt_x)\sin t_y$, so $2\sup_{W\neq 0}\mu(W)=2m_t=m_tn_tp_t$. Lemma \ref{lem:mid} applied along the $z$-axis immediately yields $\mu(u)\le\max(m^*n^*p^*,m_tn_tp_t)$.

```{=latex}
\end{proof}
```

```{=latex}
\begin{lemma}[axis lemma]\label{lem:axis}
```

*Suppose every state of $E(L)$ has at most one index different from $1$. Then $F=u/(\sin t_x\sin t_y\sin t_z)=f(X)+h(Y)+g(Z)$ with $X=\cos t_x$, $Y=\cos t_y$, $Z=\cos t_z$, where $f,h,g$ are polynomials of degrees at most $d_x,d_y,d_z$, one less than the largest index occurring on each axis, and*
$$\mu(u)\le \max\big(P_xP_yP_z+Q_xQ_yQ_z\big)$$
*over the nonnegative integers with $P_a+Q_a\le d_a+1$ and $|P_a-Q_a|\le1$ for each axis $a$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-axis
label: PROVED
-->

```{=latex}
\begin{proof}
```

A state $(m,1,1)$ contributes $\sin(mt_x)\sin t_y\sin t_z=U_{m-1}(X)\sin t_x\sin t_y\sin t_z$, with $U_{m-1}$ the Chebyshev polynomial of the second kind, and similarly on the other axes; this gives the form of $F$. The map $(t_x,t_y,t_z)\mapsto(X,Y,Z)$ is a diffeomorphism of $(0,\pi)^3$ onto $K=(-1,1)^3$ and the divided factor is positive, so $\mu(u)$ is the number of nodal domains of $F$ in $K$. Let $D$ be a positive nodal domain. $F$ is continuous on the closed cube $\bar K$, so it attains its maximum over $\bar D$ at some $q\in\bar D$, and $F(q)>0$ because $F>0$ on $D$. Take a ball $N$ around $q$ with $F>0$ on $N\cap\bar K$. The set $N\cap K$ is convex, hence connected, it meets $D$, and $F>0$ on it, so $N\cap K\subset D$ and $q$ is a local maximum of $F$ on $\bar K$. Since $F$ is a separated sum, $q=(x_0,y_0,z_0)$ where $x_0$ is a local maximum of $f$ on $[-1,1]$, endpoints included, and likewise $y_0$ for $h$ and $z_0$ for $g$. The same neighbourhood argument shows that a local maximum point with $F(q)>0$ lies in the closure of only one positive domain. If $f$ is constant its whole interval counts as one maximum set, and then $F$ is constant on the connected product of maximum sets, which lies in one domain. A nonconstant polynomial of degree at most $d$ has at most $d-1$ interior critical points, so on $[-1,1]$ its local maxima and minima alternate, with $P$ maxima and $Q$ minima, $P+Q\le d+1$ and $|P-Q|\le1$. Hence there are at most $P_xP_yP_z$ positive domains, and by the same argument applied to $-F$ at most $Q_xQ_yQ_z$ negative ones. For example $E=\{(4,1,1),(1,4,1),(1,1,2)\}$ gets the bound $8$ while its index is $9$.

```{=latex}
\end{proof}
```

The mid-slice lemma is used in the proofs of the transverse lemma, the two-mode lemma and the band reduction theorem; the exact sweeps of Sections 6 and 7 use it through those two lemmas as well as directly on $5$ pieces that are also passed to the certifier.

# Needle {#sec.needle}

The needle is $B>37$. We show that every Courant-sharp eigenvalue there has a state that lies below, which by the family lemma means $L=m^2+B+C$ with $m^2\le 1+3B$.

```{=latex}
\begin{lemma}[window lemma]\label{lem:window}
```

*Let $1\le B\le C$ and $1+4B+C<L<1+\min(9B+C,\,4B+4C)$. Then every state at level $L$ has $(n,p)\in\{(1,1),(2,1),(1,2)\}$, with distinct $(n,p)$, and the transverse lemma gives $\mu<k(L)$ on $E(L)$ unless some state at level $L$ lies below.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-window
label: PROVED
-->

```{=latex}
\begin{proof}
```

A state with $n\ge3$ has $L\ge1+9B+C$, a state with $n\ge2$ and $p\ge2$ has $L\ge1+4B+4C$, and a state with $p\ge3$ has $L\ge1+B+9C\ge1+4B+4C$ because $5C\ge3B$. The upper limit excludes all three, so every state has $(n,p)\in\{(1,1),(2,1),(1,2)\}$, and two states with the same $(n,p)$ at the same level have the same $m$. Let $m_1,m_2,m_3$ be the $x$-indices of the states with patterns $(1,1),(2,1),(1,2)$ that are present. The transverse lemma gives $\mu(u)\le\max(m_1,2m_2,2m_3)$, and each term is the product $mnp$ of a present state: $m_1\cdot1\cdot1$, $m_2\cdot2\cdot1$ and $m_3\cdot1\cdot2$. By the product lemma each such product is at most $k(L)$, with equality if and only if that state lies below. Hence $\mu(u)<k(L)$ for every $u\in E(L)$ unless some state at level $L$ lies below. At the upper limit a fourth pattern can enter: at $B=3$, $C=10$, $L=38=1+9B+C$ the eigenspace is spanned by $(1,3,1)$, $(4,2,1)$ and $(5,1,1)$, which is why the upper limit is strict.

```{=latex}
\end{proof}
```

For $p=1$ above the window the two-dimensional reduction applies, and the planar question is closed by a Faber-Krahn certificate (`results/needle/r2.txt`, `results/needle/r2x.txt`): for $B>B_{R2}$, with
$$B_{R2}=\frac{106758700860250000000000000000000000}{2890833454469973434899170164037961}\approx 36.9301,$$
no planar Courant-sharp value has $\sigma\ge 9$. On $\sigma\in[9,69]$ the certificate covers intervals of width $1/64$ using exact lower bounds on $k_2(\Lambda)-1$ and the planar Faber-Krahn upper bound, attaining its tightest threshold $B_{R2}$ on $\sigma\in[577/64,289/32]$. For the analytic tail $\sigma\ge 69$, writing $\Lambda=\sigma B$, the planar lattice count (Lemma \ref{lem:count} in Section 5, whose proof depends only on $B\ge1$) gives $k_2(\Lambda)-1\ge\frac{\pi}{4}\sigma\sqrt{B}-\sqrt{\sigma B}-\sqrt{\sigma}$, while Lemma \ref{lem:fk} gives $\mu\le\frac{\pi\Lambda}{j_0^2\sqrt{B}}$. Using $B\ge1$ (so $1+1/\sqrt{B}\le2$) and the rational enclosure $333/106=\pi_{\rm lo}\le\pi\le\pi_{\rm hi}=355/113$,
$$\frac{k_2(\Lambda)-1-\mu}{\sqrt{B}}\ge\Big(\frac{\pi_{\rm lo}}{4}-\frac{\pi_{\rm hi}}{j_0^2}\Big)\sigma-2\sqrt{\sigma}=a\sigma-2\sqrt{\sigma},\qquad a>0.2421,$$
which is strictly positive whenever $\sqrt{\sigma}>2/a$, hence for every $\sigma\ge 69$ uniformly in $B\ge1$. The threshold of the needle is $B_0=\max(B_{R2},37)=37$.

States with $p\ge2$ are handled in the coordinates $(B,g=C/B,s=L/B)$ for $B>37$ and $1\le g\le 66$ (the range $C>66B$ is closed independently for all $B\ge1$ in Section 5). Write $u=s/g=L/C>4$ (since $s\ge1+4g$). Applying Lemma \ref{lem:count} to $N(L)=\sum_{p\ge1,\,p^2<u}N_2\big(B(s-gp^2)\big)$ and subtracting the three-dimensional Faber-Krahn bound $\frac{3L^{3/2}}{4\pi\sqrt{BC}}=\frac{3}{4\pi}\sqrt{B}\,g\,u^{3/2}$ yields
$$\frac{N(L)-\mathrm{FK}(L)}{\sqrt{B}\,g}\ge\frac{\pi}{4}\sum_{p\ge1}(u-p^2)_+-\frac{3}{4\pi}u^{3/2}-\eta\sum_{p\ge1}\sqrt{(u-p^2)_+},\qquad \eta=\frac{1+1/\sqrt{B}}{\sqrt{g}}.$$
Using the monotone integral bounds $\sum_{p\ge1}(u-p^2)_+\ge\int_1^{\sqrt{u}}(u-y^2)\,dy=\frac{2}{3}u^{3/2}-u+\frac{1}{3}$ and $\sum_{p\ge1}\sqrt{(u-p^2)_+}\le\int_0^{\sqrt{u}}\sqrt{u-y^2}\,dy=\frac{\pi u}{4}$, the right-hand side is at least $(\frac{\pi}{6}-\frac{3}{4\pi})u^{3/2}-\frac{\pi}{4}(1+\eta)u+\frac{\pi}{12}$, which is strictly positive once $\sqrt{u}>\frac{\pi(1+\eta)}{4(\pi/6-3/(4\pi))}$. Multiplying by $\sqrt{g}$ and using $B>37$ reduces the remaining region to the compact domain $1\le g\le 66$, $s_0(g)\le s\le s_{\max}(g;37)$, where
$$s_{\max}(g;37)=\left(\frac{\pi_{\rm hi}\big(37^{-1/2}+1+\sqrt{g}\big)}{4\mathrm{GAP}_{\rm lo}}\right)^2,\qquad \mathrm{GAP}_{\rm lo}=\frac{\pi_{\rm lo}}{6}-\frac{3}{4\pi_{\rm lo}}>0.2848,$$
and $s_0(g)$ is the onset of $p\ge2$ given in Lemma \ref{lem:bandred} below. On any cell $[s_a,s_b]\times[g_a,g_b]$, summing $\sqrt{B}\sqrt{s_a-n^2-g_bp^2}-1$ over any finite prefix $S$ of pairs $(n,p)$ with $s_a-n^2-g_bp^2>0$ gives $k(L)=1+N(L)\ge\sqrt{B}\sum_S\sqrt{s_a-n^2-g_bp^2}-(|S|-1)$, while $\mathrm{FK}(L)\le\sqrt{B}\,\frac{3s_b^{3/2}}{4\pi_{\rm lo}\sqrt{g_a}}$; hence $k(L)-1\ge\mathrm{FK}(L)$ (in fact $k(L)>\mathrm{FK}(L)$) holds uniformly for all $B>B_{\rm need}$ once $B_{\rm need}$ equals the square of $(|S|-1)/\big(\sum_S\sqrt{s_a-n^2-g_bp^2}-\frac{3s_b^{3/2}}{4\pi_{\rm lo}\sqrt{g_a}}\big)$. An exact rational adaptive cover (`results/needle/r3s37.txt`, verified in `results/needle/SHA256SUMS`) closes $24434$ cells with $B_{\rm need}\le 37$ (largest required factor $36.9990<37$) and $206$ cells by Lemma \ref{lem:bandred} below, with $0$ open cells, covering the entire unbounded region $B>37$, $B\le C\le 66B$.

```{=latex}
\begin{lemma}[band reduction]\label{lem:bandred}
```

*Let $B>B_{R2}$, $C>B$, $g=C/B$, $s=L/B$, and suppose $s\le 1+9g$, $s\le 4+4g$ and $\sigma\ge9$. Then $\pi^2L$ is not Courant-sharp.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-bandred
label: PROVED
-->

```{=latex}
\begin{proof}
```

A state with $p=2$ and $n\ge2$ has level at least $1+4B+4C>L$, and a state with $p\ge3$ has level at least $1+B+9C>4B+4C\ge L$. So every state at level $L$ has $p=1$, or has $(n,p)=(1,2)$, and there is at most one state $(m_2,1,2)$ of the second kind. Every eigenfunction is therefore $u=\sin t\,A(x,y)+\sin 2t\,W(x,y)$ with $A$ in the planar eigenspace of $\Lambda=L-C$ and $W$ a multiple of $\sin(m_2x)\sin y$, and the mid-slice lemma gives $\mu(u)\le\max(\sup\mu(A),2m_2)$. For the first term let $k_2(\Lambda)$ be the planar index. Each planar state $(m,n)$ with $m^2+Bn^2<\Lambda$ gives the box state $(m,n,1)$ with level below $L$, so $k_2(\Lambda)\le k(L)$. Since $\sigma\ge9$ and $B>B_{R2}$, the planar certificate says $\pi^2\Lambda$ is not Courant-sharp for the rectangle, so $\mu(A)\le k_2(\Lambda)-1\le k(L)-1$ for every $A$. For the second term, $2m_2$ is the product $mnp$ of the state $(m_2,1,2)$. This state does not lie below: the state $(1,2,1)$ has level $1+4B+C<m_2^2+B+4C$ because $C>B$, and it is not componentwise at most $(m_2,1,2)$. By the product lemma $2m_2<k(L)$. Hence $\mu(u)\le k(L)-1$ for every $u$, and $\pi^2L$ is not Courant-sharp. On a rational cell $[s_a,s_b]\times[g_a,g_b]$ the hypotheses are checked by $s_b\le 1+9g_a$, $s_b\le 4+4g_a$ and $\max(s_a-g_b,\ s_0(g_a)-g_a)\ge 9$, where $s_0(g)=4+4g$ for $g\le5/3$, $9+g$ for $g\le 8/3$ and $1+4g$ otherwise; note that $\sigma=s-g\ge 9$ and $s\le 4+4g$ automatically force $g\ge 5/3>1$, so $C>B$ holds on every such cell.

```{=latex}
\end{proof}
```

# Slab {#sec.slab}

The slab is $C>66B$. We show that no eigenvalue with $L\ge1+B+4C$ is Courant-sharp. Below that level every state at or below $L$ has $p=1$, so the two-dimensional reduction of Section 2 applies, and
$$\mathrm{CS}(\Omega_{b,c})=\{\,C+\Lambda:\ \pi^2\Lambda\ \text{Courant-sharp for the rectangle},\ \Lambda<1+B+3C\,\}.$$
The rectangle question is settled by Lemma \ref{lem:rect} below, so in the slab $\pi^2L$ is Courant-sharp if and only if some state at level $L$ lies below.

```{=latex}
\begin{lemma}[planar lattice count]\label{lem:count}
```

*Let $B\ge1$ and $R>0$, and let $N_2(R)=\#\{(m,n)\in\mathbb{Z}_{\ge1}^2:\ m^2+Bn^2<R\}$. Then $N_2(R)\ge\frac{\pi}{4}\frac{R}{\sqrt B}-\sqrt R-\sqrt{R/B}$.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-count
label: PROVED
-->

```{=latex}
\begin{proof}
```

Let $s=\sqrt{R/B}$ and $f(y)=\sqrt{R-By^2}$ on $[0,s]$, extended by $0$ for $y>s$; $f$ is nonincreasing and $f\le\sqrt R$. If $s\le1$ the right side is at most $\frac{\pi}{4}s\sqrt R-\sqrt R<0$. Otherwise the admissible $n$ are $1\le n\le n_0$ with $n_0=\lceil s\rceil-1\le s$, and for each such $n$ the number of $m\ge1$ with $m^2<R-Bn^2$ is $\lceil f(n)\rceil-1\ge f(n)-1$. Since $f$ is nonincreasing, $f(n)\ge\int_n^{n+1}f$, and $n_0+1\ge s$, so
$$N_2(R)\ge\sum_{n=1}^{n_0}f(n)-n_0\ge\int_1^{s}f\,dy-s=\int_0^{s}f\,dy-\int_0^1f\,dy-s\ge\frac{\pi}{4}\frac{R}{\sqrt B}-\sqrt R-\sqrt{R/B},$$
because $\int_0^sf$ is a quarter of the area of an ellipse with semi-axes $\sqrt R$ and $s$.

```{=latex}
\end{proof}
```

**Above $1+B+4C$.** Write $N(L)=k(L)-1=\sum_{p\ge1,\,Cp^2<L}N_2(L-Cp^2)$ and $t=L/C>4$. Lemma \ref{lem:count}, multiplied by $\sqrt B/C$, gives
$$\frac{\sqrt B}{C}\Big(N(L)-\frac{3L^{3/2}}{4\pi\sqrt{BC}}\Big)\ge G_{e'}(t):=\frac{\pi}{4}\sum_{p\ge1}(t-p^2)_+-\frac{3}{4\pi}t^{3/2}-e'\sum_{p\ge1}\sqrt{(t-p^2)_+},\qquad e'=\frac{1+\sqrt B}{\sqrt C}.$$
Since $B\ge1$ and $C>66B$, $e'\le 2\sqrt{B/C}<e:=2/\sqrt{66}$, and $G_{e'}\ge G_e$. If $G_e(t)>0$ then $k(L)-1$ exceeds the Faber-Krahn bound of Lemma \ref{lem:fk}, so $\mu<k$ on $E(L)$ and $\pi^2L$ is not Courant-sharp. It remains to show $G_e>0$ on $(4,\infty)$.

*Tail $t\ge12$.* Since $y\mapsto(t-y^2)_+$ is nonincreasing, $\sum_{p\ge1}(t-p^2)_+\ge\int_1^{\sqrt t}(t-y^2)\,dy=\frac23t^{3/2}-t+\frac13$, and $\sum_{p\ge1}\sqrt{(t-p^2)_+}\le\int_0^{\sqrt t}\sqrt{t-y^2}\,dy=\frac{\pi t}{4}$. Hence
$$G_e(t)\ge\Big(\frac{\pi}{6}-\frac{3}{4\pi}\Big)t^{3/2}-\frac{\pi}{4}(1+e)\,t+\frac{\pi}{12},$$
with $\frac{\pi}{6}-\frac{3}{4\pi}>0.2848$. This is positive once $\sqrt t\ge\frac{\pi(1+e)}{4\cdot0.2848}\approx3.4365$, that is for $t\ge 11.81$, so for all $t\ge12$.

*Cells on $(4,12]$.* On a cell $[t_0,t_1]$ every term of $G_e$ is monotone in $t$, so
$$G_e(t)\ge\frac{\pi_{\rm lo}}{4}\sum_{p^2<t_1}\max(0,t_0-p^2)-\frac{3}{4\pi_{\rm lo}}t_1\sqrt{t_1}-e\sum_{p^2<t_1}\sqrt{t_1-p^2}\qquad(t_0\le t\le t_1),$$
with $\pi_{\rm lo}\le\pi$ a rational lower bound and square roots rounded up. The slab check (Section 10) starts from cells of width $1/8$ on $[4,12]$, bisects until this bound is positive, and certifies $(4,12]$ with $175$ cells and smallest margin $0.000023$, using exact rational arithmetic. The limiting value at $t=4^+$ is $\frac{3\pi}{4}-\frac{6}{\pi}-e\sqrt3\approx0.0199$, so the constant $66$ leaves little room at the left end.
The true minimum of $G_e$ on $(4,12]$ is about $0.00057$, near $t\approx4.025$, where the state $(1,1,2)$ has just entered and the term $e\sqrt{t-4}$ grows fastest. With $66$ replaced by $65$ the function $G_{2/\sqrt{65}}$ evaluates to about $-0.0031$ at $t=4.025$, and the exact check (`results/slab/slab_k65_fail.txt`) leaves $93$ open cells at depth $8$, so $66$ is the smallest integer for which this method closes the slab.

```{=latex}
\begin{lemma}[rectangle]\label{lem:rect}
```

*Let $B\ge1$ and let $\pi^2\Lambda$ be a Dirichlet eigenvalue of the rectangle $(0,1)\times(0,b)$. Then $\pi^2\Lambda$ is Courant-sharp if and only if some planar state $(m,n)$ at level $\Lambda$ has planar index $mn$, that is, lies below in the planar sense.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-rect
label: PROVED
-->

```{=latex}
\begin{proof}
```

Choose $C>\max(66B,\Lambda)$ and put $L=\Lambda+C$. Then $L<1+B+4C$, so by the two-dimensional reduction the box value $\pi^2L$ has the states $(m,n,1)$ with $(m,n)$ at level $\Lambda$, the same index, and is Courant-sharp exactly when $\pi^2\Lambda$ is; the planar state $(m,n)$ lies below exactly when $(m,n,1)$ does. By the product lemma a state that lies below gives a Courant-sharp value, so only the converse needs proof. A simple value has one state $(m,n)$ and its eigenfunction has exactly $mn$ nodal domains, so it is Courant-sharp only if $mn=k$, that is, only if the state lies below. For a repeated value with $\sigma=\Lambda/B<9$ every state has $n\le2$, two states with the same $n$ coincide, and the transverse lemma along $x$ gives $\mu\le\max(m_1,2m_2)$, a product $mn$ of a present state; by the product lemma $\mu<k$ unless that state lies below. For a repeated value with $\sigma\ge9$ the planar parts of the other regions decide the question: for $B>B_{R2}$ the planar certificate of Section 4 shows that it is not Courant-sharp; for $8<B\le37$ the planar part of Section 6 closes every such value up to its planar Faber-Krahn cutoff ($\mathrm{cut}_2(37)\approx 855.67$) by Faber-Krahn or by the separation lemma; and for $1\le B\le8$ the planar part of Section 7 shows that each such value up to its planar Faber-Krahn cutoff ($\mathrm{cut}_2(8)<250$, recorded in `results/box/r2d7_summary.txt`) is closed by Faber-Krahn or by the nodal certifier, or has a state that lies below. Each of these treats every $\Lambda$, the values beyond its cutoff being closed by the planar Faber-Krahn bound of Lemma \ref{lem:fk}, and the three ranges of $B$ cover $B\ge1$.

```{=latex}
\end{proof}
```

The planar parts of Sections 4, 6 and 7 do not use the slab, so there is no circularity. In the prior literature on two-dimensional rectangles, Pleijel [Ple56] and Bérard and Helffer [BH15] proved that the Courant-sharp Dirichlet eigenvalues of the square $B=1$ are precisely $\lambda_1$, $\lambda_2$ and $\lambda_4$ ($\Lambda=2,5,8$); Helffer, Hoffmann-Ostenhof and Terracini [HHT09] analyzed irrational rectangles $B\notin\mathbb{Q}$, where every Dirichlet eigenvalue is simple so Courant-sharpness reduces directly to the exact counting condition $k(\Lambda)=mn$; and Bonnaillie-Noël, Helffer and Hoffmann-Ostenhof [BHH09] studied spectral minimal $k$-partitions of rectangles as the aspect ratio varies. Lemma \ref{lem:rect} recovers both the square classification ($\Lambda=2,5,8$, corresponding to $(1,1)$, $(2,1)/(1,2)$ and $(2,2)$) and the irrational-rectangle classification, and closes all rational rectangles $B\in\mathbb{Q}_{\ge 1}$ with degenerate Dirichlet eigenspaces uniformly across $B\ge 1$ via the planar Faber-Krahn cover for $B>B_{R2}$, the separation lemma (Lemma \ref{lem:sep}) on $8<B\le 37$, and the zero-`libm` directed-rounding nodal certifier on $1\le B\le 8$. With the family lemma, the slab therefore contributes exactly the families $(m,1,1)$, $(1,2,1)$, $(2,2,1)$, $(3,2,1)$ and $(4,2,1)$ where their conditions hold.

# Band {#sec.band}

The band is $8<B\le37$.

**States with $p=1$.** For $\sigma<9$ the product lemma and the window lemma decide every eigenvalue; $42$ repeated pairs with a state that lies below are Courant-sharp and need no further work. For simple eigenvalues with $\sigma\ge9$ the following lemma applies.

```{=latex}
\begin{lemma}[simple values]\label{lem:simple}
```

*Let $B>8$ and let $(a,n)$ be the state of a simple planar eigenvalue with $\sigma\ge9$ and $an\ge2$. Then $k\ge an+1$, so the eigenvalue is not Courant-sharp.*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-simple
label: PROVED
-->

```{=latex}
\begin{proof}
```

If $n=1$ then $a^2\ge 8B>1+3B$, so the state $(1,2)$ is below the level and outside the box of $(a,1)$. If $n\ge2$ and $2a+1<B(n^2-1)$, the state $(a+1,1)$ is below the level and outside the box. Otherwise $n\ge2$ and $2a+1\ge B(n^2-1)>8\cdot3=24$, so $a\ge12$; then $(a^2+Bn^2)-(1+B(n+1)^2)=a^2-1-B(2n+1)\ge a^2-1-\frac{(2a+1)(2n+1)}{n^2-1}\ge a^2-1-\frac{5}{3}(2a+1)=\frac{1}{3}(3a+2)(a-4)>0$ (since $\frac{2n+1}{n^2-1}\le\frac{5}{3}$ for $n\ge2$), so $(1,n+1)$ is below the level and outside the box. In each case the product lemma gives $k\ge an+1$.

```{=latex}
\end{proof}
```

Repeated planar values with $\sigma\ge9$ occur up to the planar Faber-Krahn cutoff $855.67$. There are $731$ of them: $727$ close by Faber-Krahn and $4$ by the separation lemma below.

| $B$ | $\Lambda$ | $k$ | States | Bound |
|---|---|---|---|---|
| $99/8$ | $899/8$ | $17$ | $(1,3),(10,1)$ | $15$ |
| $15$ | $136$ | $19$ | $(1,3),(11,1)$ | $17$ |
| $48/5$ | $437/5$ | $15$ | $(1,3),(7,2)$ | $14$ ($8$ mixed) |
| $24$ | $217$ | $24$ | $(1,3),(11,2)$ | $22$ ($12$ mixed) |

: The four band planar values closed by the separation lemma.

For the two entries with $n=2$, `results/band/r2d.txt` records the mixed bound $m+1$, while the pure $(m,2)$ product state gives $2m$, still strictly below $k$. The separation lemma below establishes both bounds for every planar eigenspace of the form $\{(1,3),(m,n)\}$ with $n\in\{1,2\}$.

```{=latex}
\begin{lemma}[separation lemma]\label{lem:sep}
```

*Let $E=\{(1,3),(m,n)\}$ be a planar eigenspace with $1+9B=m^2+Bn^2$, $m\ge2$ and $n\in\{1,2\}$. Then every $u\in E$ has $\mu(u)\le m+\lceil m/2\rceil$ if $n=1$, and $\mu(u)\le 2m$ if $n=2$ (specifically $\mu(u)\le m+1$ when the $(1,3)$ coefficient is nonzero, and $\mu(u)=2m$ when it is zero).*

```{=latex}
\end{lemma}
```

<!-- statement
id: lem-sep
label: PROVED
-->

```{=latex}
\begin{proof}
```

Write $u=\alpha\sin x\sin 3y+\beta\sin mx\sin ny$ on $(0,\pi)^2$. If $\beta=0$ then $\mu(u)=3\le m+\lceil m/2\rceil$ and $3<2m$ ($m\ge2$); if $\alpha=0$ then $\mu(u)=mn$, which is $m$ for $n=1$ and $2m$ for $n=2$. Assume $\alpha>0$ and $\beta\neq0$ (replacing $u$ by $-u$ if $\alpha<0$). Put $c=\cos x\in(-1,1)$, $s=\cos y\in(-1,1)$ and divide by $\sin x\sin y>0$; this diffeomorphism preserves nodal domains, so $\mu(u)$ equals the number of nodal domains in $(-1,1)^2$ of
$$F(c,s)=\alpha(4s^2-1)+h(c)\,f_n(s),$$
where $h(c)=\beta U_{m-1}(c)$, $U_{m-1}(\cos x)=\sin(mx)/\sin x$, $f_1(s)=1$ and $f_2(s)=2s$.

First we bound the connected components of superlevel and sublevel sets of $h$ on $(-1,1)$. The function $h(\cos x)=\beta\sin(mx)/\sin x$ vanishes at the $m-1$ points $x_r=r\pi/m$ ($1\le r\le m-1$) and has alternating signs on the $m$ intervals between $0,x_1,\dots,x_{m-1},\pi$. On each of the $m-2$ interior intervals $(x_r,x_{r+1})$ ($1\le r\le m-2$), $h(\cos x)$ vanishes at both endpoints and is nonzero inside, so $h$ has at least one strict interior extremum there, with signs alternating between maxima and minima. Since $h$ is a polynomial of degree $m-1$, $h'$ has at most $m-2$ roots, so $h$ has exactly $m-2$ interior critical points, alternating between $n_{\max}$ local maxima and $n_{\min}$ local minima, with $n_{\max}+n_{\min}=m-2$ and $|n_{\max}-n_{\min}|\le1$; in particular $n_{\min}\le\lceil(m-2)/2\rceil=\lceil m/2\rceil-1$. For any $\lambda\in\mathbb{R}$, let $I_1,\dots,I_P$ be the connected components of $\{c\in(-1,1):h(c)>\lambda\}$ ordered left to right. Between any adjacent pair $I_j,I_{j+1}$ pick $p_j\in I_j$, $p_{j+1}\in I_{j+1}$, and $d_j\in(p_j,p_{j+1})$ with $h(d_j)\le\lambda$. On $[p_j,p_{j+1}]$, $h$ attains its minimum at an interior point $q_j\in(p_j,p_{j+1})$, which is a local minimum of $h$ in $(-1,1)$ with $h(q_j)\le\lambda$. These $P-1$ local minima are distinct, so $P\le 1+\#\{\text{local minima of }h\text{ with }h\le\lambda\}\le 1+n_{\min}$ (trivially if $P=0$). Applying the same argument to $-h$ gives $\#\mathrm{comp}\{h<\mu\}\le 1+\#\{\text{local maxima of }h\text{ with }h\ge\mu\}\le 1+n_{\max}$ for every $\mu\in\mathbb{R}$.

*Case $n=1$.* Here $F(c,s)=\alpha(4s^2-1)+h(c)$. For fixed $c$, $4s^2-1$ takes values in $[-1,3)$ and increases with $|s|$. Thus $\{s\in(-1,1):F(c,s)<0\}$ is an open interval centred at $s=0$, nonempty exactly when $h(c)<\alpha$. By fibre connectivity, the components of $\{F<0\}$ correspond one to one to those of $\{c\in(-1,1):h(c)<\alpha\}$, giving $N\le 1+n_{\max}$ negative domains. For $\{F>0\}$, the fibre over $c$ is nonempty exactly when $h(c)>-3\alpha$. Let $I$ be any component of $\{h>-3\alpha\}$. If $h(c_0)>\alpha$ at some $c_0\in I$, then $\{c_0\}\times(-1,1)\subset\{F>0\}$; any point $(c,s)\in(I\times(-1,1))\cap\{F>0\}$ moves monotonically in $|s|$ to $(c,s')$ with $|s'|$ arbitrarily close to $1$, and then horizontally to $\{c_0\}\times(-1,1)$ because $h$ stays bounded above $-3\alpha$ on the compact subinterval between $c$ and $c_0$, so $(I\times(-1,1))\cap\{F>0\}$ is connected. If $h\le\alpha$ on all of $I$, then $F(c,0)\le0$ on $I$, so $(I\times(0,1))\cap\{F>0\}$ and $(I\times(-1,0))\cap\{F>0\}$ are each connected by the same path to $|s'|$ near $1$, giving at most two components over $I$. With $P=\#\mathrm{comp}\{h>-3\alpha\}\le 1+n_{\min}$, we get
$$\mu(u)\le 2P+N\le 2(1+n_{\min})+(1+n_{\max})=3+(m-2)+n_{\min}=m+1+n_{\min}\le m+\lceil m/2\rceil.$$

*Case $n=2$.* Here $F(c,s)=4\alpha s^2+2h(c)s-\alpha$. For every $c\in(-1,1)$ this quadratic in $s$ has positive leading coefficient $4\alpha$ and $F(c,0)=-\alpha<0$, so it has two real roots $s_-(c)<0<s_+(c)$ with $s_-(c)s_+(c)=-1/4$. Hence $\{s\in(-1,1):F(c,s)<0\}=(\max(-1,s_-(c)),\min(1,s_+(c)))$ is a nonempty interval containing $s=0$ for every $c\in(-1,1)$, so $\{F<0\}$ has exactly one component. The positive set $\{F>0\}$ splits across $s=0$ into an upper part $\{s_+(c)<s<1\}$ and a lower part $\{-1<s<s_-(c)\}$. Since $s_-(c)<0<s_+(c)$, the upper fibre is nonempty iff $F(c,1)=3\alpha+2h(c)>0$, i.e. $h(c)>-\frac{3}{2}\alpha$, and the lower fibre is nonempty iff $F(c,-1)=3\alpha-2h(c)>0$, i.e. $h(c)<\frac{3}{2}\alpha$. On each component $I$ of $\{h>-\frac{3}{2}\alpha\}$, any two points in $(I\times(0,1))\cap\{F>0\}$ move vertically to $s'$ near $1$ and connect horizontally there, so the upper components correspond one to one to those of $\{h>-\frac{3}{2}\alpha\}$ ($P_+\le 1+n_{\min}$), and likewise the lower components to those of $\{h<\frac{3}{2}\alpha\}$ ($P_-\le 1+n_{\max}$). Therefore
$$\mu(u)=1+P_++P_-\le 1+(1+n_{\min})+(1+n_{\max})=3+(m-2)=m+1\le 2m.$$

```{=latex}
\end{proof}
```

**States with $p\ge2$.** For $g=C/B\in[1,66]$ an exact rational cover of depth $9$ closes $44538$ cells by Faber-Krahn (every certified cell satisfies the exact rational bound $\mathrm{need}\le 8$, with largest required factor $7.99998\ldots<8$, printed to four decimals as $8.0000$ in `results/band/r3s6.txt`) and $1606$ cells by the band reduction theorem. The $156562$ remaining cells all lie in
$$R=\{\,8\le B\le35,\ B\le C\le \tfrac{41}{10}B,\ L\le\tfrac{81}{4}B\,\}.$$
In $R$ there are $189$ states that can occur. Along each line in the $(B,C)$ plane on which two levels coincide, the line is cut at its exact crossings with all other such lines, and every piece and every crossing point is tested with the chain: product lemma, two-mode lemma, transverse lemma, transverse lemma with divisor split, common coordinate bound, divisor split with Courant, axis lemma, fibre elimination, and the strict Faber-Krahn test with Sturm sequences for the sign of polynomial margins.

| | Total | Two-mode | Transverse | With divisor | Common coord. | Faber-Krahn | Divisor | Axis | CS | Open |
|---|---|---|---|---|---|---|---|---|---|---|
| Pieces | 81817 | 14649 | 2100 | 18479 | 15566 | 23041 | 7982 | | | 0 |
| Points | 36724 | 1261 | 579 | 1824 | 1274 | 25631 | 5794 | 38 | 6 | 317 |

: Outcomes of the exact sweep of $R$ in the band.

The six Courant-sharp points are $B=C=(M^2-1)/3$ with $M=5,\dots,10$, that is $B=8,35/3,16,21,80/3,33$, at $L=41,178/3,81,106,403/3,166$, with eigenspace $\{(1,1,2),(1,2,1),(M,1,1)\}$ and $k=M$; each has the state $(M,1,1)$ below, in the family $(m,1,1)$. The $317$ open points are closed by the nodal certifier of Section 7. Two examples: $B=8$, $C=35/3$, $L=239/3$, $k=17$, eigenspace $\{(1,2,2),(5,1,2),(6,2,1)\}$, closed with $213$ parameter boxes and bound $16$; and $B=8$, $C=13$, $L=85$, $k=18$, closed with $105$ boxes and bound $17$.

# Box {#sec.box}

The box is $1\le B\le8$, $B\le C\le 66B$.

**Planar part.** The two-dimensional reduction leaves $513$ repeated planar values for $1\le B\le 8$ up to the planar Faber-Krahn cutoff $\mathrm{cut}_2(B)<250$ (`results/box/r2d7_summary.txt`, `results/box/r2d7.txt`): $495$ close by Faber-Krahn, $8$ are Courant-sharp by the product lemma, and the remaining $10$ are closed by the nodal certifier after lifting them to the box with $p=1$, $C=4\Lambda$ and $L=5\Lambda$ (at this lift every state below $L$ has $p=1$, because $4C=16\Lambda>5\Lambda$, so the box value has the same states and the same index $k$ as the planar value). The Courant-sharp ones are $(B,\Lambda)=(1,5)$, $(8/5,77/5)$, $(5/3,32/3)$, $(7/3,55/3)$, $(8/3,35/3)$, $(3,28)$, $(5,21)$, $(8,33)$. The $10$ certified values are $B=1$ at $\Lambda=10,13,17$, $B=4$ at $\Lambda=20$, $(16/3,91/3)$, $(7,32)$, $(15/8,143/8)$ with $k=7$, $(35/8,323/8)$ with $k=10$, $(6,55)$ with $k=12$ and $(7,64)$ with $k=13$. The last four also close independently by the separation lemma (with $(1,3),(6,2)$ giving bound $2m=12<13$, or $7$ when mixed); Table 4 counts them only once, under the certifier.

**States with $p\ge2$.** A rational cover of depth $8$ leaves only cells in
$$R_{\rm low}=\{\,1\le B\le8,\ B\le C\le\tfrac{5305}{192}B,\ L\le\tfrac{2681}{24}B\,\},$$
with largest level $371$. The exact sweep of $R_{\rm low}$ in $27$ bands tests $33277$ pieces and $23360$ points with the same chain as in the band. Apart from the items eliminated by that chain, it finds $12$ Courant-sharp items by the product lemma ($10$ points and $2$ pieces, $11$ distinct values), $5$ pieces closed by the mid-slice lemma, and $435$ open items ($433$ points and $2$ pieces). The $5$ pieces closed by the mid-slice lemma are conservatively also passed to the nodal certifier alongside the $435$ open items, giving $440$ items grouped by their pair $(E,k)$ of state set and index. Within a group the scaled eigenfunctions $\sum_i a_i\sin m_ix\sin n_iy\sin p_iz$ on $(0,\pi)^3$ are the same family, and the bound $M$ below only increases with the Faber-Krahn cap $L^3/(BC)$, so the group is run at its member with the largest cap and that run covers every member. Per band this gives $439$ groups; points on the boundary of two bands occur in both, and the union over the $27$ bands has $376$ distinct pairs $(E,k)$ (the file `results/box/all.cert`).

| Stage | Count | Closed by |
|---|---|---|
| Planar values, $1\le B\le8$ | $513$ | $495$ Faber-Krahn, $8$ product lemma (Courant-sharp), $10$ certifier jobs |
| Sweep of $R_{\rm low}$, open or mid-slice | $440$ items | $376$ certifier jobs (grouped by $(E,k)$) |
| Certifier jobs (`results/box/jobs.cert`) | $386=376+10$ | $381$ at grid $256$, $12$ levels; $4$ at grid $512$, $16$ levels; $1$ (the cube at $L=14$) at grid $256$, $20$ levels in $6$ shards |

: Open cases of the compact box and the mechanism closing each.

All $386$ certifier jobs are certified with zero failed leaves and byte-identical outputs at optimization levels `-O0` and `-O2`.

**Nodal certifier.** Scale the box to $(0,\pi)^3$ and write $v=u/(\sin x\sin y\sin z)=\sum_i a_i f_{m_i}(x)f_{n_i}(y)f_{p_i}(z)$ with $f_m(t)=\sin(mt)/\sin t$, so that $|f_m'|\le\lfloor m^2/2\rfloor$. The coefficient sphere is covered by the faces $a_j=1$, $|a_i|\le1$, refined by adaptive bisection. On each coefficient box an $N^3$ grid assigns each cell the sign $+1$ or $-1$ when an interval enclosure of $v$ excludes zero, and leaves it undecided otherwise. Face-connected cells of one sign lie in one nodal domain. Every other domain lies in a $26$-connected undecided cluster $U_j$ and, by Faber-Krahn, has volume at least $V_{\rm FK}=\frac{4\pi}{3}(\pi/\sqrt L)^3$. Hence
$$\mu(u)\le M=\#\{\text{sign clusters}\}+\sum_j\big\lfloor \mathrm{vol}(U_j)/V_{\rm FK}\big\rfloor,$$
and a case is certified when $M\le k-1$ on every coefficient box. The band certifier closes all $317$ open band points. The box certifier (at most $6$ states) closes all $386$ jobs of the box, including the $10$ planar lifts: $381$ at grid $256$ with $12$ refinement levels; the $4$ jobs not certified at grid $256$ are certified at grid $512$ with $16$ levels, namely $(B,C,L)=(3,16,68)$ with $k=18$, $(3,7,35)$ with $k=9$, $(1,15,65)$ with $k=32$, and the lift of $(B,\Lambda)=(7,64)$ with $k=13$; and the cube at $L=14$ with $k=12$ is run at grid $256$ with $20$ levels (reaching finest grid $N=128$), split into $6$ shards. That is $381+4+1=386$. All $386$ jobs produce byte-identical outputs at optimization levels `-O0` and `-O2`.

**The cube.** At $B=C=1$ the result matches [HK15]:

| $L$ | $k$ | Result |
|---|---|---|
| 3 | 1 | Courant-sharp |
| 6 | 2 | Courant-sharp |
| 9 | 5 | certified bound 4 |
| 11 | 8 | certified bound 7 |
| 12 | 11 | product state $(2,2,2)$, 8 domains |
| 14 | 12 | certified bound 11 |

: The first six Dirichlet eigenvalue levels of the unit cube $B=C=1$.

The level $14$ is split into $6$ shards across all six faces of the six-dimensional eigenspace ($607916$ coefficient boxes and $303496$ certified leaves in total, finest grid $N=128$, deepest leaf $20$); every leaf across all six shards is certified with $M\le 11$ and zero failed leaves at both `-O0` and `-O2`, matching Helffer and Kiwan [HK15].

**Zero-`libm` directed-rounding arithmetic.** All three C99 tools (`courant3d_pass2_prefilter.c`, `courant3d_pass6_nodal_fk_cert.c`, and `courant3d_pass7_nodal_fk_cert.c`) are standalone zero-`libm` C99 programs compiled without `-lm` using `-std=c99 -ffp-contract=off -mno-fma -frounding-math -fno-fast-math -fno-builtin`. Rather than relying on round-to-nearest binary64 arithmetic with an a priori padding margin, both nodal certifiers set the x86-64 SSE2 MXCSR rounding mode directly to `FE_UPWARD` via `stmxcsr`/`ldmxcsr` (verified at startup by a hardware rounding self-check) and execute every `+`, `-`, `*`, `/` and `sqrt` through explicit scalar SSE2 instructions (`addsd`, `subsd`, `mulsd`, `divsd`, `sqrtsd`). Lower bounds use exact sign negation (`RD(a+b) = -RU((-a)+(-b))`, `RD(a-b) = -RU(b-a)`, `RD(a*b) = -RU((-a)*b)`, `RD(a/b) = -RU((-a)/b)`, and `RD(sqrt(a)) = RD(a/RU(sqrt(a)))`), with `FE_TONEAREST` temporarily restored around `printf` calls. Each rational input $(B,C,L)$ is enclosed outward from its exact integer numerator and denominator, and exact point checks (`mode == 0`) verify $m^2+Bn^2+Cp^2=L$ in exact 128-bit integer arithmetic. In `build_1d`, each cell $[i\pi/N,(i+1)\pi/N]$ is enclosed outward using the adjacent 53-bit IEEE-754 bounds `0x1.921fb54442d18p+1 < pi < 0x1.921fb54442d19p+1`, and every $\cos((m-1-2j)t)$ term is enclosed purely in directed-rounding interval arithmetic via quadrant reduction modulo the 53-bit enclosure of $\pi/2$ and degree-16/17 Taylor polynomials with exact binary64 factorials $0!\dots 18!$ and rigorous Lagrange remainders $|r|^{18}/18!$ and $|r|^{19}/19!$, combined with the exact Lipschitz bound $|f_m'|\le\lfloor m^2/2\rfloor$ over the maximum subgrid spacing. The Faber-Krahn volume unit $3L^{3/2}/(4\pi N^3\sqrt{BC})$ is bounded strictly above under `FE_UPWARD`, and its integer floor requires no `libm` call. Every compiled binary links only `libc.so.6` (`readelf -d` reports zero `libm.so.6` entries), contains zero fused multiply-add instructions (`objdump -d` reports `FMA=0` at both `-O0` and `-O2`), and yields byte-identical outputs at `-O0` and `-O2` (`cmp -s`). Every decision outside the C99 tools uses exact rational arithmetic with $333/106\le\pi\le 355/113$.

# Lean 4 assembly {#sec.lean}

The development in `lean/` is standalone Lean 4 (v4.36.0) with no external library. It has 569 lines in 7 files: 27 theorems, 25 of them public. It contains no `sorry`, no `native_decide` and no custom axiom; `#print axioms` lists at most `propext` and `Quot.sound`.

```text
CourantBoxes.lean               root import file
CourantBoxes/Basic.lean         definitions: Q, Below, XYZ, Family
CourantBoxes/Certificates.lean  digests and Certificates
CourantBoxes/Regions.lean       regions, certified_cover
CourantBoxes/ProductLemma.lean  below_iff_xyz and box_lt
CourantBoxes/Families.lean      below_iff_family
CourantBoxes/Main.lean          classification, corollaries
```

The parameters are natural numbers $b,c,d$ with $B=b/d$, $C=c/d$, and a level is $dL$, so all arithmetic is exact. The file `Certificates.lean` records the SHA-256 digests of the certifier sources and the closure manifest in a list of $18$ entries whose well-formedness is checked by `decide`. The main theorem reads:

```text
theorem classification
    {IsCS : Nat → Nat → Nat → Nat → Prop}
    (H : Certificates IsCS)
    {b c d L : Nat} (ho : Ordered b c d) :
    IsCS b c d L <->
      exists m n p, IsState m n p /\
        Q b c d m n p = L /\ Family b c d m n p
```

The structure `Certificates` has five fields, the properties (P1) to (P5) of Theorem M. (P1), the field `productSufficient`, states that a state that lies below gives a Courant-sharp level (the analytic half of the product lemma). (P2) to (P5), the fields `needle` ($37d<b$), `band` ($8d<b\le37d$), `slab` ($66b<c$) and `box` ($b\le8d$, $c\le66b$), state that in each region a Courant-sharp level has a state that lies below. The theorem `certified_cover` proves that the four regions cover every ordered triple. The corollaries are `needle_classification`, `slab_classification` and `cube_classification` (on the cube, exactly $L=3$ or $L=6$), together with `needle_threshold`. The theorem `consistency` exhibits a predicate, `familyCS`, that satisfies all five fields, so the hypotheses are not contradictory.

The Lean development does not formalize Faber-Krahn, the nodal bounds of Section 3, the rational sweeps, or the zero-`libm` directed-rounding certifiers, and its main theorem `classification` is stated for rational parameters $B=b/d$, $C=c/d$. That each field of `Certificates` holds for the true Courant-sharp predicate across all real $1\le B\le C$ is established by the written analytic proofs of Sections 2 to 7 together with the exact rational sweeps and directed-rounding certifier runs.

The project builds with `lake build` in under 10 s (16 jobs, no warnings), and `leanchecker --fresh` rechecks every declaration in 75 seconds (measured on the verification host on 2026-12-20); both exit with status 0.

# Closure run and manifest {#sec.closure}

The certifiers were compiled without `-lm` using

```text
cc -std=c99 -O2 -ffp-contract=off -mno-fma -frounding-math \
   -fno-fast-math -fno-builtin \
   -o certf2 code/courant3d_pass7_nodal_fk_cert.c
```

and the same flags for `courant3d_pass6_nodal_fk_cert.c` and `courant3d_pass2_prefilter.c`, then verified with `readelf -d` (zero `libm.so.6` entries), `objdump -d` (`FMA=0`), and rerun at `-O0` for byte-identical comparison (`cmp -s`). The closure run certified every group of Sections 6 and 7 with no failed leaf, and the summary file records, for each group, the verdict, the bound $M$, the index $k$ and the numbers of parameter boxes and leaves at both optimization levels. The digests of the artifacts are:

```text
code/courant3d_pass6_nodal_fk_cert.c
  8f9edfa2d1fabd422e83209dfa9f8f4a23a0f535af79475fba64837d3deaf97a
code/courant3d_pass7_nodal_fk_cert.c
  ee243c252302a6d07e399e53362adca222ef86d5c01a7eb8ca4ff99deacee394
code/courant3d_pass2_prefilter.c
  f36c2054030655e8bb6217494087ee4a30699285a0376791b8bcf788f19ba74d
results/box/SHA256SUMS
  7e9d6f5fbe0c9e99d860057bf0c13e7d75e8c5afe1787095d9d00d8d2b6da0a2
results/box/jobs.cert
  60084d59293c4e6f509c65e8be99d3bd3d78d3da809734e1d66ad7865c2e403e
results/box/cert_summary.txt
  ff92035093989e15946514d253407a6e4ea600dbfd1dab81d1ae796150fcc265
results/band/SHA256SUMS
  7ba7d7678d87e7afd06004c40d44554402792369fe4e9310c606a7c1ab3c3037
code/courant3d_pass7.py
  00a19bfe9cbad9cba6fe3fb5d87349091512dc35232b9eb5ddd51bd717b301ef
code/courant3d_pass6.py
  ded246e5302904defaac4e5ddd24bd6a2cd43a616ac38d1e9c4d59303ecdb8f6
code/courant3d_pass5.py
  539fb5dad15aa64e487542d91769ca4d90fcd9d1ebe9a43d7855c6be310edf8b
code/courant3d_pass4.py
  9f8733e6ad4ead3aaced6f02eb457c7c812340d67dadedf5374587e16260fe19
results/slab/slab_k66.txt
  828f6ab385529dac883525a9e1302fde69dbff974182e04b0fbdbf6eec00b0c6
results/slab/slab_k65_fail.txt
  8d83f6ea861555142b0f46529c8f63f3e6cc4168e8b5870f5e0885e3c12aaf79
results/needle/SHA256SUMS
  4ed75accd9ba3a1d2e78c6427ee8c8b0f08544c79d726804a87d18f6b5a5ba61
results/needle/r2.txt
  136c3092c4f442a64cae311e116367e6ca262eeace7905abcf82f781d3aef8e5
results/needle/r2x.txt
  50f941f70b1631413d0abad226d6c4039b966f70cb0a80154de36c076a10a388
results/needle/r3s37.txt
  7da4ef3ad60a7e2ab44c29583fa9d0a1c9f87ab0c7b61150fa67a70605514b17
results/box/r2d7_summary.txt
  065fda0f03c9a8375bbba6aa3d749394c6155af0f9102d54a6a8acad69c9804d
```

The file `results/slab/slab_k66.txt` is the output of the slab check of Section 5, and `results/slab/slab_k65_fail.txt` records the $K=65$ failure; `results/needle/` contains `r2.txt`, `r2x.txt`, `r3s37.txt` and `SHA256SUMS` for Section 4; and `results/box/r2d7_summary.txt` records the planar totals of Section 7. These rational checks have no floating-point step to compare across optimization levels.

# Reproducibility {#sec.repro}

The repository contains the scripts, the two certifiers, their outputs and the Lean project. The commands below reproduce the checks.

```text
cd code
python3 courant3d_pass4.py r2
python3 courant3d_pass5.py r2x
python3 courant3d_pass5.py r3s --btarget 37 --depth 9
python3 courant3d_pass5.py slabx --k 66
python3 courant3d_pass5.py slabx --k 65 --depth 8
python3 courant3d_pass6.py r2d --bmin 8 --bmax 37
python3 courant3d_pass6.py r3s6 --btarget 8 --depth 9 --out open.txt
python3 courant3d_pass6.py r3e --bmin 8 --bmax 35 \
   --gmax 41/10 --smax 81/4 --out r3e2_bad.txt
python3 courant3d_pass7.py r2d7 --bmin 1 --bmax 8 --out r2d7.txt
python3 courant3d_pass7.py r3s7 --btarget 1 --depth 8 \
   --bcap 8 --out r3s7_d8.txt
cc -std=c99 -O2 -ffp-contract=off -mno-fma -frounding-math \
   -fno-fast-math -fno-builtin \
   -o certf courant3d_pass6_nodal_fk_cert.c
cc -std=c99 -O2 -ffp-contract=off -mno-fma -frounding-math \
   -fno-fast-math -fno-builtin \
   -o certf2 courant3d_pass7_nodal_fk_cert.c
sh build.sh OUTDIR
cd ../results/needle && sha256sum -c SHA256SUMS
cd ../band && sha256sum -c SHA256SUMS
cd ../box && sha256sum -c SHA256SUMS
cd ../../lean && lake build
lake env leanchecker --fresh CourantBoxes
```

The sweeps and certifiers ran on one rack server at low priority with at most 8 processes; the Lean checks ran on a second server.

# Prior work {#sec.prior}

Courant's theorem [Cou23; CH53] and Pleijel's finiteness result [Ple56] frame the problem, and nodal domains and spectral minimal partitions are developed by Helffer, Hoffmann-Ostenhof and Terracini [HHT09], who also treated irrational rectangles (where the Dirichlet spectrum is simple and Courant-sharpness reduces to the product counting condition). Bonnaillie-Noël, Helffer and Hoffmann-Ostenhof [BHH09] investigated spectral minimal partitions of rectangles as the aspect ratio varies. The Dirichlet square ($B=1$, where only $\lambda_1$, $\lambda_2$ and $\lambda_4$ are Courant-sharp) was settled by Pleijel [Ple56] and rigorously completed by Bérard and Helffer [BH15], who also treated the equilateral torus and triangle [BH16]. Helffer and Kiwan [HK15] proved that on the Dirichlet cube only $\lambda_1$ and $\lambda_2$ are Courant-sharp, Léna [Len] treated the three-dimensional square torus, and Bérard, Helffer and Kiwan [BHK20; BHK21] treated the Möbius strip, flat Klein bottles and flat cylinders. Helffer and Persson Sundqvist treated Euclidean balls [HPS] and the Neumann square [HPS14], Band, Bersudsky and Fajman [BBF15] studied Neumann 2-rep-tiles including the $\sqrt{2}$-rectangle, Gittins and Helffer [GH19] and Gittins and Léna [GL] studied Courant-sharp Robin and Neumann eigenvalues, and van den Berg and Gittins [vdBG16] bounded the number of Courant-sharp Dirichlet eigenvalues in terms of geometry. The present paper extends the cube result of [HK15] to all three-dimensional rectangular boxes $1\le B\le C$ and, through the slab reduction, recovers the square and irrational-rectangle classifications while closing all rational rectangles $B\ge 1$ uniformly.

# Concluding remarks {#sec.concluding}

Theorem A classifies the Courant-sharp Dirichlet eigenvalues of every rectangular box in $\mathbb{R}^3$ with real side ratios $1\le B\le C$, combining analytic lemmas with open rational-cell covers, monotone bounds, exact piecewise analysis along resonance lines and standalone zero-`libm` directed-rounding certification. Theorem M formalizes the logical assembly for rational parameters $B=b/d$, $C=c/d$ in Lean 4 from the five region hypotheses (P1) to (P5); the real-parameter analytic lemmas, rational sweeps and directed-rounding certifiers themselves are verified by the written proofs and the closure run described above, not in Lean.

# Code and data {#sec.code}

The code and data are archived at https://github.com/mik-tf/courant-sharp-3d-rectangular-boxes (DOI: 10.5281/zenodo.25399120). The repository contains:

- `code/`: the scripts and the zero-`libm` directed-rounding C99 certifiers. The file names carry the order in which the scripts were written; their roles are: `courant3d_pass6_nodal_fk_cert.c` and `courant3d_pass7_nodal_fk_cert.c`, the band and box certifiers (Section 7); `courant3d_pass5.py`, the slab check (`slabx`, Section 5) and needle exact covers (`r2x`, `r3s`, Section 4); `courant3d_pass6.py`, the band planar check, cover and sweep (Section 6); `courant3d_pass7.py`, the box sweep and planar values for $1\le B\le 8$ (Section 7); `courant3d_pass2.py` to `courant3d_pass4.py` with `courant3d_pass2_prefilter.c`, the planar certificate (`r2`, Section 4) and earlier sweeps, plus `courant3d_pass4.py window`, a numerical cross-check of the window lemma not used in the proof; `courant3d_pass3_atl_check.py`, a random numerical cross-check of the transverse lemma, also not used in any proof.
- `results/needle/`: the planar certificate (`r2.txt`, `r2x.txt`), the $p\ge2$ needle cover (`r3s37.txt`) and `SHA256SUMS`.
- `results/slab/`: the slab certificate (`slab_k66.txt`) and the $K=65$ failure record (`slab_k65_fail.txt`).
- `results/band/`: the band sweep, the open points and the band certifier output, with the manifest `SHA256SUMS`.
- `results/box/`: the box sweep, the planar summary (`r2d7_summary.txt`), the certifier jobs, the summary and the manifest `SHA256SUMS`.
- `lean/`: the Lean 4 project.
- `figures/`: the region map and the script that draws it.
- `intro/`: a companion introduction for a wider audience.

All manifests and pinned digests in `lean/CourantBoxes/Certificates.lean` are verified independently by `python3 -I code/crosscheck_sha.py`.

# Acknowledgements {#sec.acknowledgements .unnumbered}

We are grateful to Pierre Bérard, Bernard Helffer and Rola Kiwan, whose analyses of the square and the cube [BH15; HK15] are used throughout. The analysis builds on Pleijel's theorem [Ple56].

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search and drafting.

# References {#sec.references .unnumbered}

\setlength{\parskip}{0.35\baselineskip}

[BBF15] R. Band, M. Bersudsky, D. Fajman, "Courant-sharp eigenvalues of Neumann 2-rep-tiles", arXiv:1507.03410.

[BH15] P. Bérard, B. Helffer, "Dirichlet eigenfunctions of the square membrane: Courant's property, and A. Stern's and Å. Pleijel's analyses", Springer Proc. Math. Stat. 127 (2015), 69-114; arXiv:1402.6054. https://doi.org/10.1007/978-3-319-17443-3_6

[BH16] P. Bérard, B. Helffer, "Courant-sharp eigenvalues for the equilateral torus, and for the equilateral triangle", Lett. Math. Phys. 106 (2016), 1729-1789; arXiv:1503.00117. https://doi.org/10.1007/s11005-016-0819-9

[BHH09] V. Bonnaillie-Noël, B. Helffer, T. Hoffmann-Ostenhof, "Spectral minimal partitions, Aharonov-Bohm Hamiltonians and application to the case of the rectangle", J. Phys. A: Math. Theor. 42 (2009), 185203. https://doi.org/10.1088/1751-8113/42/18/185203

[BHK20] P. Bérard, B. Helffer, R. Kiwan, "Courant-sharp property for Dirichlet eigenfunctions on the Möbius strip", arXiv:2005.01175.

[BHK21] P. Bérard, B. Helffer, R. Kiwan, "Courant-sharp eigenvalues of compact flat surfaces: Klein bottles and cylinders", arXiv:2007.09219.

[CH53] R. Courant, D. Hilbert, "Methods of Mathematical Physics, Volume I", Interscience, New York, 1953.

[Cou23] R. Courant, "Ein allgemeiner Satz zur Theorie der Eigenfunktionen selbstadjungierter Differentialausdrücke", Nachr. Ges. Wiss. Göttingen, Math.-Phys. Kl. (1923), 81-84.

[dMU21] L. de Moura, S. Ullrich, "The Lean 4 theorem prover and programming language", in: Automated Deduction, CADE 28, Lecture Notes in Computer Science 12699, Springer, 2021, 625-635. https://doi.org/10.1007/978-3-030-79876-5_37

[GH19] K. Gittins, B. Helffer, "Courant-sharp Robin eigenvalues for the square and other planar domains", arXiv:1812.09344.

[GL] K. Gittins, C. Léna, "Upper bounds for Courant-sharp Neumann and Robin eigenvalues", arXiv:1810.09950.

[HHT09] B. Helffer, T. Hoffmann-Ostenhof, S. Terracini, "Nodal domains and spectral minimal partitions", Ann. Inst. H. Poincaré Anal. Non Linéaire 26 (2009), 101-138. https://doi.org/10.1016/j.anihpc.2007.07.004

[HK15] B. Helffer, R. Kiwan, "Dirichlet eigenfunctions in the cube, sharpening the Courant nodal inequality", in: Functional Analysis and Operator Theory for Quantum Physics, EMS Series of Congress Reports, 2017, 353-371; arXiv:1506.05733. https://doi.org/10.4171/175-1/17

[HPS] B. Helffer, M. Persson Sundqvist, "On nodal domains in Euclidean balls", arXiv:1506.04033.

[HPS14] B. Helffer, M. Persson Sundqvist, "Nodal domains in the square: the Neumann case", arXiv:1410.6702.

[Len] C. Léna, "Courant-sharp eigenvalues of the three-dimensional square torus", arXiv:1511.04199.

[Ple56] Å. Pleijel, "Remarks on Courant's nodal line theorem", Comm. Pure Appl. Math. 9 (1956), 543-550. https://doi.org/10.1002/cpa.3160090324

[vdBG16] M. van den Berg, K. Gittins, "On the number of Courant-sharp Dirichlet eigenvalues", J. Spectral Theory 6 (2016), 735-745; arXiv:1602.08376. https://doi.org/10.4171/JST/139

# Version history {#sec.version-history .unnumbered}

**Version 2.0 (20 December 2026).** Upgraded all three C99 tools (`courant3d_pass2_prefilter.c`, `courant3d_pass6_nodal_fk_cert.c`, `courant3d_pass7_nodal_fk_cert.c`) from padded binary64 arithmetic with `libm` to standalone zero-`libm` hardware SSE2 directed-rounding (`FE_UPWARD` via MXCSR `stmxcsr`/`ldmxcsr`) interval enclosures with zero `libm.so.6` linkage (`readelf -d`), zero fused multiply-add instructions (`objdump -d`, `FMA=0`), and byte-identical `-O0` and `-O2` outputs across all regenerated closure transcripts; corrected the remark following Lemma \ref{lem:rect} for the two-dimensional square $B=1$ from $\Lambda=2,5$ to $\Lambda=2,5,8$ ($\lambda_1,\lambda_2,\lambda_4$, matching Theorem A, Pleijel [Ple56], and Bérard and Helffer [BH15]); expanded the two-dimensional rectangle prior-art discussion with verified citations ([HHT09; BHH09; BBF15; GH19; BHK20; BHK21] and published DOIs for [HK15; vdBG16]) distinguishing recovered results (square and irrational rectangles) from the uniform closure of rational rectangles; updated the Lean 4 digest pins and re-verified `lake build` and `leanchecker --fresh`; and brought table captions, display-to-prose spacing, and closing structure into compliance.

**Version 1.0.1 (18 December 2026).** Added the archived Zenodo DOI (`10.5281/zenodo.25399120`) to the metadata and manuscript header.

**Version 1.0 (18 December 2026).** Initial public release.
