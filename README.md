# rspdl-lean

A Lean 4 formalization of RSPDL₀, the fragment of propositional dynamic logic with storing,
recovering and parallel composition of Benevides, de Freitas and Viana
([ENTCS 269, 2011](https://doi.org/10.1016/j.entcs.2011.03.008)) without test, iteration and
parallel composition.

It proves:

- soundness and completeness for a relational semantics, with the axioms of the paper minus
  Axiom 8, which is derivable from the others, plus a new Axiom 12;
- incompleteness of the original axioms for the functional semantics of the paper.

## Content

- [Syntax](RSPDL/Syntax.lean): formulas, programs and the derived operators.
- [Semantics](RSPDL/Semantics.lean): frames, structured states, proper frames and validity.
- [Axiomatic system](RSPDL/AxiomaticSystem.lean): the axioms, derivability and the deduction
  theorem.
- [Soundness](RSPDL/Soundness.lean): every theorem is valid.
- [Completeness](RSPDL/Completeness): every valid formula is a theorem, by Lindenbaum's lemma,
  the canonical model and a generated submodel.
- [Incompleteness](RSPDL/Functional): in the functional semantics, `[s₁ ; r₂] p → [a] p` is
  valid but not derivable from the original axioms.
- [Examples](RSPDL/Examples.lean): the example programs of the paper.

## Building

With Lean v4.21.0-rc3 and Mathlib:

```
lake exe cache get
lake build
```
