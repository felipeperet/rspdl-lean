import Mathlib.Logic.Relation

import PdlParallelStoring.Syntax

open Program

namespace Functional

/-!
# Functional Semantics for RSPDL₀ (Benevides et al., 2011)

This module defines the functional semantics for RSPDL₀ as originally proposed by
Benevides, de Freitas and Viana. In this semantics, the pairing operation `⋆ᶠ : S × S → S`
is a total injective function, meaning every pair of states has exactly one combination.

This differs from the relational semantics in `Semantics.lean`, following Balbiani and
Boudou, where `⋆` is a relation restricted by separability and seriality. The axioms of
Benevides et al. are incomplete for this semantics (see `Functional/Incompleteness.lean`).
-/

----------------------------------------------------------------------------------------------------
-- PDL Semantics
----------------------------------------------------------------------------------------------------

/-- A frame `F = (W, {Rπ})` pairs a non-empty set of worlds with one accessibility
    relation per program. -/
structure Frame where
  W : Type
  [nonempty : Nonempty W]
  R : Program → W → W → Prop

/-- A model `M = (F, V)` extends a frame with a valuation `V : Φ → 2ᵂ`. -/
structure Model where
  F : Frame
  V : Literal → F.W → Prop

/-- Satisfaction relation `(M, w) ⊨ᶠ φ`. -/
def satisfies (M : Model) (w : M.F.W) : Formula → Prop
  | Formula.false => False
  | Formula.atom ψ => M.V ψ w
  | Formula.neg φ => ¬ satisfies M w φ
  | Formula.conj φ₁ φ₂ => satisfies M w φ₁ ∧ satisfies M w φ₂
  | Formula.diamond α φ => ∃ w', M.F.R α w w' ∧ satisfies M w' φ

notation:40 "(" κ ", " s ") " " ⊨ᶠ " φ => satisfies κ s φ

/-- Standard₀: composition and choice have their standard PDL semantics. -/
class Standard₀ (M : Model) where
  comp : ∀ {α β}, M.F.R (α ; β) = Relation.Comp (M.F.R α) (M.F.R β)
  choice : ∀ {α β}, M.F.R (α ∪ β) = λ w₁ w₂ => M.F.R α w₁ w₂ ∨ M.F.R β w₁ w₂

----------------------------------------------------------------------------------------------------
-- Functional PRSPDL Semantics
----------------------------------------------------------------------------------------------------

/-- A set of structured states `(S, E, ⋆ᶠ)` where `⋆ᶠ : S × S → S` is a total injective
    function. Injectivity captures that each state has at most one decomposition.
-/
class State (S : Type) where
  [nonempty : Nonempty S]
  E : S → S → Prop
  [equiv : Equivalence E]
  star : S → S → S
  [inject : ∀ {s₁ t₁ s₂ t₂}, (star s₁ t₁ = star s₂ t₂) ↔ (s₁ = s₂) ∧ t₁ = t₂]

infix:50 " ≈ᶠ " => State.E
infixr:85 " ⋆ᶠ " => State.star

/-- A structured frame restricts each `Rπ ⊆ E`. -/
class Structured (F : Frame) where
  [S : State F.W]
  respects_equiv : ∀ {π s t}, F.R π s t → s ≈ᶠ t

instance {F : Frame} [SF : Structured F] : State F.W := SF.S

/-- A proper frame gives the intended semantics to `s₁`, `s₂`, `r₁`, `r₂`. -/
class Proper (F : Frame) extends Structured F where
  s₁ : ∀ {s' t'}, F.R s₁ s' t' ↔ ∃ s t, (s' = s) ∧ t' = s ⋆ᶠ t
  s₂ : ∀ {s' t'}, F.R s₂ s' t' ↔ ∃ s t, (s' = t) ∧ t' = s ⋆ᶠ t
  r₁ : ∀ {s' t'}, F.R r₁ s' t' ↔ ∃ s t, (s' = s ⋆ᶠ t) ∧ t' = s
  r₂ : ∀ {s' t'}, F.R r₂ s' t' ↔ ∃ s t, (s' = s ⋆ᶠ t) ∧ t' = t

/-- Semantic class for RSPDL₀ in the functional semantics. -/
class ProperStandard₀ (M : Model) extends Standard₀ M, Proper M.F

/-- Global satisfaction in the functional semantics. -/
def globallySatisfies (M : Model) [ProperStandard₀ M] (φ : Formula) :=
  ∀ {w : M.F.W}, (M, w) ⊨ᶠ φ

notation:40 M " ⊨ᶠ " φ => globallySatisfies M φ

/-- Validity in a proper functional frame. -/
def validInProperFrame (F : Frame) [Proper F] (φ : Formula) : Prop :=
  ∀ {M : Model} [ProperStandard₀ M], (M.F = F) → M ⊨ᶠ φ

notation:40 F " ⊨ᶠ " φ => validInProperFrame F φ

/-- Global validity in the functional semantics. -/
def valid (φ : Formula) : Prop :=
  ∀ {F : Frame} [Proper F], F ⊨ᶠ φ

notation:40 "⊨ᶠ " φ => valid φ

/-- Storing into the first coordinate and then retrieving the second coordinate relates exactly
    the E-equivalent states. -/
@[simp]
lemma s₁_comp_r₂ (F : Frame) [P : Proper F] : ∀ {s t : F.W},
    Relation.Comp (F.R s₁) (F.R r₂) s t ↔ s ≈ᶠ t := by
  intros s t
  constructor
  . intro hcomp
    obtain ⟨_, hs₁, hr₂⟩ := hcomp
    rewrite [P.s₁, P.r₂] at *
    obtain ⟨s₁, t₁, hs_eq, hu_eq⟩ := hs₁
    obtain ⟨s₂, t₂, hu_eq₂, ht_eq⟩ := hr₂
    have h_eq : s₁ ⋆ᶠ t₁ = s₂ ⋆ᶠ t₂ := by rw [← hu_eq, hu_eq₂]
    have ⟨_, t₁_eq_t₂⟩ := State.inject.mp h_eq
    rewrite [hs_eq, ht_eq, ← t₁_eq_t₂]
    have h₁ : s₁ ≈ᶠ (s₁ ⋆ᶠ t₁) := by
      apply Structured.respects_equiv
      rewrite [P.s₁]
      use s₁, t₁
    have h₂ : t₁ ≈ᶠ (s₁ ⋆ᶠ t₁) := by
      apply Structured.respects_equiv
      rewrite [P.s₂]
      use s₁, t₁
    have h₃ : (s₁ ⋆ᶠ t₁) ≈ᶠ t₁ := State.equiv.symm h₂
    exact State.equiv.trans h₁ h₃
  . intro _
    use s ⋆ᶠ t
    rewrite [P.s₁, P.r₂] at *
    constructor
    . use s, t
    . use s, t

end Functional
