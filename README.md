# typed-bounded-arithmetic

A development of Cook's $\mathsf{PV}$ (and logical extensions) in multi-sorted logic with algebraic and positive inductive datatypes.

## Repository Layout

- `paper/main.tex` — Standalone LaTeX manuscript (*Polynomially Bounded Arithmetic over Positive Inductive Types: Substructure Induction, Conservativity, and Feasible Constructivity*) developing:
  - Multi-sorted theories $\mu\mathsf{PV}$ and intuitionistic $\mu\mathsf{IPV}$ over closed positive inductive sorts ($0, 1, +, \times, \mu$) with non-dependent conditional Cobham $\beta$-unfolding and $\Delta^{\sqsubset}_0$ substructure induction;
  - The multi-sorted Polynomial Hierarchy ($\Sigma^{\prec}_i, \Pi^{\prec}_i$) and counterparts $\mu\mathsf{S}^i_2$ and $\mu\mathsf{T}^i_2$ of Buss's bounded arithmetic theories $\mathsf{S}^i_2$ and $\mathsf{T}^i_2$;
  - Coding-free metamathematical case studies and an architectural blueprint for a proof assistant;
  - Equivalent context-indexed multi-sorted Hilbert and Natural Deduction calculi.
- `paper/references.bib` — Companion BibTeX database of cited references (`paper/main.tex` also includes a self-contained `thebibliography` block so it compiles directly with `pdflatex`).
- `Makefile` — Root build targets for compiling and cleaning the manuscript.

## Building the Manuscript

From the repository root:

```bash
make
```

This produces `paper/main.pdf` using `latexmk` (or three passes of `pdflatex` if `latexmk` is not installed). Use `make clean` to remove auxiliary files while keeping `paper/main.pdf`, or `make distclean` to remove all generated artifacts.

