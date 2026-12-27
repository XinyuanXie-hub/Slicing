# Slicing the hypercube with affine hyperplanes

This project uses Lean to verify the lower-bound conclusion of Theorem 1 from the following paper:

> Xinyuan Xie, *Slicing the hypercube with affine hyperplanes*, [manuscript, December 19, 2026](docs/slicing-proof.pdf).

The proof uses [Gabriel Dahia’s formalization of the Komlós bound](https://github.com/gdahia/Komlos/tree/d802857449234318d557361b1dbb0a27e0258528), included under the [Apache 2.0 license](Slicing/Komlos/LICENSE).

## Companion research draft

[Lower bounds for slicing the hypercube — collected proofs and estimates](docs/slicing-collected.pdf) (PDF, 234 pages) brings together the original manuscript, a mathematical exposition of the Lean proof, and a proposed stronger lower bound. The proposed strengthening still needs independent review. The Lean verification covers Theorem 1 below.

## Mathematical statements

For $x \in \lbrace -1,1\rbrace^n$, let $x^{\oplus i} = x - 2x_i e_i$ be the vertex obtained by flipping coordinate $i$. A hyperplane $\lbrace \ell = 0\rbrace$ strictly slices the edge $\lbrace x,x^{\oplus i}\rbrace$ if

```math
\ell(x)\ell(x^{\oplus i}) < 0.
```

Write $S(n)$ for the minimum number of affine hyperplanes strictly slicing every edge. Logarithms are natural.

<a name="theorem-1"></a>

**Theorem 1 (lower bound).** There is a positive absolute constant $c$ such that for all sufficiently large $n$,

```math
S(n) \ge c\,\frac{n}{\sqrt{\log n}\,\log\log n}.
```

## Verification

To verify the correctness of the theorem in Lean, one only needs to check that the statement and definitions in [Challenge.lean](Challenge.lean) match the lower bound in [Theorem 1](#theorem-1) stated above, and confirm that `lake comparator` succeeds.

The results of `lake comparator` can be checked through the GitHub workflow provided by this project as follows:

1. Sign in to GitHub, open the “Actions” tab, then open the first workflow run listed there.
2. Click “Verify the Challenge against Solution”, then expand “Run Comparator with Lean, NanoDa, and con-ron”.
3. Check that the end of the log reports acceptance by con-ron, NanoDa, and Lean, followed by `Your solution is okay!`.


Note: Here, we use the [“gold standard”](https://lean-lang.org/doc/reference/latest/ValidatingProofs/#validating-comparator) for validating proofs in Lean, and we refer readers to [“Challenges and External Checkers”](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#lake-comparator) for details on how it works.
