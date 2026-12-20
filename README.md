# Courant-Sharp Dirichlet Eigenvalues of Three-Dimensional Rectangular Boxes

A complete classification of the Courant-sharp Dirichlet eigenvalues of every rectangular box in three dimensions. The proof combines analytic lemmas (Faber-Krahn bounds and nodal domain bounds for degenerate eigenspaces) with exact rational sweeps, two standalone zero-`libm` hardware directed-rounding C99 interval nodal certifiers (`FE_UPWARD`, zero FMA, `-O0 == -O2`) and a standalone Lean 4 assembly of the case split for rational parameters.

Version 2.0, 2026-12-20. Version 2.0 upgrades all three C99 tools to standalone zero-`libm` SSE2 directed-rounding interval enclosures, expands the 2D rectangle prior-art discussion, and corrects the square remark following Lemma 13 to $\Lambda = 2, 5, 8$ ($\lambda_1, \lambda_2, \lambda_4$).

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25399120.svg)](https://doi.org/10.5281/zenodo.25399120)

## Main Result

Up to similarity the box is $(0,1)\times(0,b)\times(0,c)$ with $1\ge b\ge c$. With $B=b^{-2}$ and $C=c^{-2}$ the eigenvalues are $\pi^2(m^2+Bn^2+Cp^2)$.

**Classification.** $\pi^2L$ is Courant-sharp if and only if $L=m^2+Bn^2+Cp^2$ for a state $(m,n,p)$ in one of six explicit families: $(m,1,1)$ with $m^2\le 1+3B$; $(1,2,1)$ with $B=1$; $(2,2,1)$, $(3,2,1)$ and $(4,2,1)$ in three bounded windows; and $(1,1,2)$ on the cube. Equivalently, $\pi^2L$ is Courant-sharp if and only if some state at level $L$ is a product state whose index equals $mnp$.

- **Sufficiency:** an exact counting lemma.
- **Necessity:** the plane of shapes splits into a needle $B>37$, a slab $C>66B$, a band $8<B\le 37$ and a compact box $1\le B\le 8$, $C\le 66B$, each closed by Faber-Krahn bounds, nodal domain bounds, exact rational sweeps and, in the band and the box, an interval nodal certifier.
- **Cube:** exactly $\lambda_1$ and $\lambda_2$, in agreement with the known result.
- **Lean 4:** the assembly from the region certificates and the counting lemma to the classification, with each certificate file bound by a SHA-256 digest.

## Repository Contents

- `paper.md`, `courant-sharp-3d-rectangular-boxes.pdf`: the research manuscript.
- `intro/intro.md`, `intro/intro.pdf`: a plain-language introduction.
- `figures/`, `intro/figures/`: the region map and the script that draws it.
- `code/`: the two C99 interval nodal certifiers and the Python scripts `courant3d_pass2.py` to `courant3d_pass7.py` (window check, slab cover, rational covers, exact sweeps, planar checks), with `courant3d_pass3_atl_check.py` for the transverse lemma.
- `results/needle/`: the planar certificate (`r2.txt`, `r2x.txt`), the $p\ge2$ needle cover (`r3s37.txt`) and `SHA256SUMS`.
- `results/slab/`: the slab certificate (`slab_k66.txt`) and the $K=65$ failure record (`slab_k65_fail.txt`).
- `results/band/`: the band sweep, the open points and the band certifier output, with the manifest `SHA256SUMS`.
- `results/box/`: the box sweep, the planar summary (`r2d7_summary.txt`), the certifier jobs, the summary and the manifest `SHA256SUMS`.
- `lean/`: a standalone Lean 4 (`v4.36.0`) development with no Mathlib (`CourantBoxes`); `lean/Axioms.lean` prints the axioms of every theorem (at most `propext` and `Quot.sound`, no `sorry`).
- `lean-comparator/`: the statement check of the main theorem against an independent challenge file.

## Verification

Requires a C99 compiler, Python 3 and Lean 4 `v4.36.0` (via `elan`).

```bash
cd results/needle && sha256sum -c SHA256SUMS && cd ../..
cd results/box && sha256sum -c SHA256SUMS && cd ../..
cd results/band && sha256sum -c SHA256SUMS && cd ../..
cd code
python3 courant3d_pass4.py r2
python3 courant3d_pass5.py r2x
python3 courant3d_pass5.py r3s --btarget 37 --depth 9
python3 courant3d_pass5.py slabx --k 66
cc -std=c99 -O2 -ffp-contract=off -mno-fma -frounding-math \
   -fno-fast-math -fno-builtin \
   -o certf2 courant3d_pass7_nodal_fk_cert.c
cd ../lean && lake build && lake env lean Axioms.lean
lake env leanchecker --fresh CourantBoxes
```

## License

- Research manuscripts and figures: CC BY 4.0 (`LICENSE-paper.md`).
- Code and Lean 4 sources: MIT (`LICENSE`).
