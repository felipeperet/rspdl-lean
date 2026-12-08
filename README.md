# rspdl-lean

A Lean 4 formalization of RSPDL₀, the fragment without test, iteration and parallel composition of
the propositional dynamic logic with storing, recovering and parallel composition of Benevides,
de Freitas and Viana ([ENTCS 269, 2011](https://doi.org/10.1016/j.entcs.2011.03.008)), with the
semantics of that paper.

It proves:

- incompleteness of the axioms of the paper (Table 1): `[s₁ ; r₂] p → [a] p` is valid but not
  derivable;
- soundness and completeness of a corrected system, which replaces Axiom 8, derivable from the
  others, by Axiom 12: `[s₁ ; r₂] φ → [α] φ`.

Table 1 leaves implicit the duality axiom `⟨π⟩ φ ↔ ¬ [π] ¬ φ`; both systems include it. It is valid,
so in the original system it only makes the incompleteness stronger, and the derivation of Axiom 8
uses it.

## Content

- [Syntax](RSPDL/Syntax.lean): formulas, programs and the derived operators (Definitions 2.1 and
  2.2).
- [Semantics](RSPDL/Semantics.lean): frames, models, structured states, proper frames and validity
  (Definitions 2.3–2.10).
- [Axiomatic system](RSPDL/AxiomaticSystem.lean): the axioms, derivability, the deduction theorem
  and the derivation of Axiom 8.
- [Soundness](RSPDL/Soundness.lean): every formula derivable in either system is valid.
- [Incompleteness](RSPDL/Incompleteness.lean): Axiom 12 is valid but not derivable from Table 1.
- [Models](RSPDL/Models.lean): two proper models; validity is not vacuous, and the corrected system
  does not identify programs.
- [Completeness](RSPDL/Completeness): every valid formula is derivable in the corrected system, by
  Lindenbaum's lemma, the canonical model, a generated submodel and its unraveling into a proper
  model.

## Building

With Lean v4.21.0-rc3 and Mathlib:

```
lake exe cache get
lake build
```
