---
title: "Which Tones of a Box Divide It Most: An Introduction to the Courant-Sharp Classification for Three-Dimensional Rectangular Boxes"
description: "A companion introduction to the complete classification of Courant-sharp Dirichlet eigenvalues of rectangular boxes in three dimensions."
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
header_title: "Courant-sharp boxes: an introduction"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** This companion introduction to the research paper on Courant-sharp eigenvalues of rectangular boxes explains the question, the answer and the method for a reader with a first course in analysis. A vibrating box splits into regions that move in opposite directions, and Courant's theorem caps the number of regions of the $k$-th tone at $k$. The paper finds, for every box in three dimensions, exactly which tones reach that cap: they form six explicit families, and a tone reaches the cap exactly when one of its simple product vibrations already does. We describe the four regions of shapes in which the proof works, the certified computations that close them, and the small Lean 4 development that checks how the pieces fit together.

**Keywords.** Courant nodal domain theorem; Courant-sharp eigenvalues; Dirichlet Laplacian; rectangular box; nodal domains; computer-assisted proof; Lean 4.

*Version 2.0, 2026-12-20. DOI: [doi:10.5281/zenodo.25399120](https://doi.org/10.5281/zenodo.25399120). This work is licensed under CC BY 4.0.*

# The question {#sec.question}

Strike a drum and parts of its skin move up while others move down. The curves that stay still are the nodal lines, and the pieces they cut out are the nodal domains. Mathematically the drum is a bounded domain $\Omega$ clamped at its edge, the squared frequencies are the Dirichlet eigenvalues
$$0<\lambda_1<\lambda_2\le\lambda_3\le\cdots$$
of $-\Delta$, and a vibration is an eigenfunction $u$ with $-\Delta u=\lambda u$ in $\Omega$ and $u=0$ on the boundary. The same picture makes sense for a resonating box of air, where the still surfaces cut the box into pieces.

Courant proved in 1923 that an eigenfunction of $\lambda_k$ has at most $k$ nodal domains [Cou23; CH53]. When a value is repeated we take $k$ to be its smallest index, which gives the strongest bound. An eigenvalue is called Courant-sharp when some eigenfunction of it reaches the bound exactly. Pleijel showed in 1956 that only finitely many eigenvalues of a given domain are Courant-sharp [Ple56], so for each domain there is a finite list to find. The list is known for the square [BH15] and for the cube, where only $\lambda_1$ and $\lambda_2$ qualify [HK15].

# The shapes {#sec.shapes}

The paper treats every rectangular box. After scaling and turning, the box is
$$\Omega_{b,c}=(0,1)\times(0,b)\times(0,c),\qquad 1\ge b\ge c>0,\qquad B=b^{-2},\quad C=c^{-2}. \tag{P}$$
So $1\le B\le C$: the cube is $B=C=1$, a long thin needle has $B$ and $C$ both large, and a flat slab has $C$ much larger than $B$. Each vibration of the box is a product of three sine waves, $\sin(m\pi x)\sin(n\pi y/b)\sin(p\pi z/c)$, one for each state $(m,n,p)$ of positive integers. Its squared frequency is $\pi^2L$ with $L=m^2+Bn^2+Cp^2$, and its still surfaces are flat planes that cut the box into exactly $mnp$ small boxes.

The difficulty is that two different states can share a level $L$. Then every sum of their two product vibrations is also a vibration, and its still surfaces are curved. Such a sum can in principle have more pieces than either product, and on a box with irrational side ratios the coincidences move as the shape changes, so infinitely many shapes have to be handled at once.

# The result {#sec.result}

The paper gives the complete list for every box.

```{=latex}
\renewcommand{\thetheorem}{A}
\begin{theorem}[classification]\label{thm:A}
```

*Let $1\le B\le C$. The eigenvalue $\pi^2L$ of $\Omega_{b,c}$ is Courant-sharp if and only if $L=m^2+Bn^2+Cp^2$ for a state $(m,n,p)$ in one of six families: $(m,1,1)$ with $m^2\le 1+3B$; $(1,2,1)$ with $B=1$; $(2,2,1)$ with $B\le 5/3$ and $C\ge 1+B$; $(3,2,1)$ with $8/5\le B\le 7/3$ and $C\ge(8+3B)/3$; $(4,2,1)$ with $B=3$ and $C\ge 8$; and $(1,1,2)$ on the cube. In each case the index of $\pi^2L$ is $mnp$.*

```{=latex}
\end{theorem}
\renewcommand{\thetheorem}{\arabic{theorem}}
```

<!-- statement
id: intro-thm-A
label: PROVED
-->

In words: a tone reaches Courant's cap exactly when one of its plain product vibrations already does, and curved sums never do better. On the cube only the first two tones qualify, as Helffer and Kiwan found. On a thin needle the qualifying tones are the first roughly $\sqrt{3B}$ tones along its length, and on a flat slab the answer is the answer for the rectangle that forms its face.

The way the pieces fit together is checked by a computer proof assistant. The region certificates enter as five hypotheses of one structure, and the kernel checks that they give the list.

```{=latex}
\renewcommand{\thetheorem}{M}
\begin{theorem}[Lean assembly]\label{thm:main}
```

*Let $0<d\le b\le c$ be natural numbers, so that $B=b/d$ and $C=c/d$, and let $\mathrm{IsCS}(b,c,d,L)$ be any predicate with the five certified properties of the paper's Lean section: a state that lies below gives a Courant-sharp level, and in each of the four parameter regions (needle, band, slab, box) a Courant-sharp level has a state that lies below. Then $\mathrm{IsCS}(b,c,d,L)$ holds if and only if $dm^2+bn^2+cp^2=L$ for a state $(m,n,p)$ in one of the six families.*

```{=latex}
\end{theorem}
\renewcommand{\thetheorem}{\arabic{theorem}}
```

<!-- statement
id: intro-thm-main
label: PROVED
-->

```{=latex}
\begin{proof}
```

This is the Lean 4 theorem `classification` of the research paper, checked by the Lean kernel with no `sorry` and only the standard axioms.

```{=latex}
\end{proof}
```

# How it works {#sec.pillars}

**Strategy.** For a tone with a single state the answer is pure arithmetic: count the states below it and compare with $mnp$. All the work is in the repeated tones. The proof rests on four pillars, with section numbers referring to the research paper.

1. **Counting.** An exact lemma shows that the index of a level is at least $mnp$ for each of its states, with equality exactly when three linear inequalities hold, and these inequalities give the six families (Section 2).
2. **Tools.** A set of bounds on the number of pieces of a sum of product vibrations, each proved by cutting the box and reducing to one or two dimensions (Section 3).
3. **Regions.** The plane of shapes is split into a needle $B>37$, a slab $C>66B$, a band $8<B\le37$ and a compact box. Each is closed by Faber-Krahn bounds over exact rational cells, exact sweeps with the tools, and two directed-rounding interval certifiers for the cases no tool closes (Sections 4 to 7).
4. **Assembly.** A Lean 4 development joins the regions and the counting lemma into the final statement for rational side ratios (Section 8).

The four parameter regions and the six Courant-sharp families are mapped together in Figure 1 below.

\begin{figure}[H]
\centering
\includegraphics[width=0.92\linewidth]{figures/courant_sharp_3d_box_map.pdf}
\caption{The plane of box shapes $1\le B\le C$ on logarithmic axes, the four certified regions and the six Courant-sharp families.}
\end{figure}

Figure 1 shows the plane of shapes, with $B$ across and $C$ up, so the cube sits at the bottom left corner. The pale blue region is the compact box, the pale green strip is the band, the orange region on the right is the needle, and the lilac region above the dashed line $C=66B$ is the slab. Vertical marks show where each family $(m,1,1)$ switches on, hatched patches near the left edge are the windows of $(2,2,1)$ and $(3,2,1)$, and a red ray at $B=3$ is the family $(4,2,1)$.

# Trusting the numbers {#sec.trust}

All covers, sweeps and planar checks use exact rational arithmetic, while the two nodal certifiers are standalone zero-`libm` C99 programs using hardware SSE2 directed rounding (`FE_UPWARD`), compiled without fused multiply-add (`FMA=0`), with zero `libm.so.6` linkage and byte-identical outputs at optimization levels `-O0` and `-O2`. The needle proves the window bound analytically, derives the large-parameter tails, and closes the remaining compact region with $24434$ Faber-Krahn rational cells and $206$ band-reduction cells. The slab closes with $175$ rational cells. The band checks $731$ planar values and sweeps the three-dimensional box in $81817$ pieces and $36724$ crossing points, with $317$ open points closed by the band certifier. The compact box checks $513$ planar values and certifies $386$ groups of hard cases. Every pinned output carries a SHA-256 digest recorded by the Lean development, which has $27$ theorems in $569$ lines, builds in seconds and is rechecked from scratch by an independent checker.

# Concluding remarks {#sec.concluding}

Together, the exact counting lemma, the degenerate-eigenspace nodal bounds, the rational region covers, the zero-`libm` directed-rounding certifiers and the standalone Lean 4 assembly settle the Courant-sharp Dirichlet classification across all three-dimensional rectangular boxes $1\le B\le C$ and, as a by-product, across all two-dimensional rectangles $B\ge 1$.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Pierre Bérard, Bernard Helffer and Rola Kiwan, whose analyses of the square and the cube [BH15; HK15] led us to the product counting on which the paper is built. The analysis builds on Pleijel's theorem [Ple56].

# Use of AI {#sec.ai .unnumbered}

Claude (Anthropic) and Gemini (Google) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

The full argument, with every constant, certificate and the Lean statement, is in the accompanying research paper, `courant-sharp-3d-rectangular-boxes.pdf` (source `paper.md`).

# References {#sec.refs .unnumbered}

[BH15] P. Bérard, B. Helffer, "Dirichlet eigenfunctions of the square membrane: Courant's property, and A. Stern's and Å. Pleijel's analyses", Springer Proc. Math. Stat. 127 (2015), 69-114. <https://doi.org/10.1007/978-3-319-17443-3_6>

[CH53] R. Courant, D. Hilbert, "Methods of Mathematical Physics, Volume I", Interscience, New York, 1953.

[Cou23] R. Courant, "Ein allgemeiner Satz zur Theorie der Eigenfunktionen selbstadjungierter Differentialausdrücke", Nachr. Ges. Wiss. Göttingen, Math.-Phys. Kl. (1923), 81-84.

[HK15] B. Helffer, R. Kiwan, "Dirichlet eigenfunctions on the cube, sharpening the Courant nodal inequality", arXiv:1506.05733. <https://arxiv.org/abs/1506.05733>

[Ple56] Å. Pleijel, "Remarks on Courant's nodal line theorem", Comm. Pure Appl. Math. 9 (1956), 543-550. <https://doi.org/10.1002/cpa.3160090324>
