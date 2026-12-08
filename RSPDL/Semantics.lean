import Mathlib.Logic.Relation

import RSPDL.Syntax

open Program

----------------------------------------------------------------------------------------------------
-- PDL Semantics
----------------------------------------------------------------------------------------------------

/-- Definition 2.3. A frame is a pair F = (W, {Rπ : π is a program}) where:
      - W is a non-empty set,
      - Rπ ⊆ W × W, for each program π.
-/
structure Frame where
  W : Type
  [nonempty : Nonempty W]
  R : Program → W → W → Prop

/-- Definition 2.4. A model is a pair M = (F, V) where:
      - F is a frame,
      - V : Φ → 2^W is a valuation function mapping atomic formulae into subsets of W.
-/
structure Model where
  F : Frame
  V : Literal → F.W → Prop

/-- Definition 2.10. Satisfaction relation.
    (M, w) ⊨ φ holds when formula φ is true at world w in model M.

    (M, w) ⊨ φ is inductively defined as follows:
      - ⊥ is never satisfied,
      - an atom p is satisfied iff w ∈ V(p),
      - ¬ φ is satisfied iff φ is not satisfied,
      - φ ∧ ψ is satisfied iff both φ and ψ are satisfied,
      - ⟨α⟩ φ is satisfied iff there exists w' with R(α)(w, w') and (M, w') ⊨ φ.
-/
def satisfies (M : Model) (w : M.F.W) : Formula → Prop
  | Formula.false => False
  | Formula.atom p => M.V p w
  | Formula.neg φ => ¬ satisfies M w φ
  | Formula.conj φ ψ => satisfies M w φ ∧ satisfies M w ψ
  | Formula.diamond α φ => ∃ w', M.F.R α w w' ∧ satisfies M w' φ

notation:40 "(" κ ", " s ") " " ⊨ " φ => satisfies κ s φ

/-- Definition 2.5, for the programs of RSPDL₀. A model is standard₀ when:
      - R(α ; β) = R(α) ∘ R(β)  (relational composition),
      - R(α ∪ β)(w₁, w₂) iff R(α)(w₁, w₂) ∨ R(β)(w₁, w₂).
-/
class Standard₀ (M : Model) where
  comp : ∀ {α β}, M.F.R (α ; β) = Relation.Comp (M.F.R α) (M.F.R β)
  choice : ∀ {α β}, M.F.R (α ∪ β) = λ w₁ w₂ => M.F.R α w₁ w₂ ∨ M.F.R β w₁ w₂

----------------------------------------------------------------------------------------------------
-- RSPDL₀ Semantics
----------------------------------------------------------------------------------------------------

/-- Definition 2.6. A set of structured states is a triple (S, E, ⋆) where:
      - S is a non-empty set,
      - E is an equivalence relation on S,
      - ⋆ : S × S → S is injective: s₁ ⋆ s₂ = t₁ ⋆ t₂ iff s₁ = t₁ and s₂ = t₂,
        for every (s₁, s₂), (t₁, t₂) ∈ E.
-/
class State (S : Type) where
  [nonempty : Nonempty S]
  E : S → S → Prop
  [equiv : Equivalence E]
  star : S → S → S
  inject : ∀ {s₁ s₂ t₁ t₂}, E s₁ s₂ → E t₁ t₂ → ((star s₁ s₂ = star t₁ t₂) ↔ (s₁ = t₁) ∧ s₂ = t₂)

infix:50 " ≈ " => State.E
infixr:85 " ⋆ " => State.star

/-- Definition 2.7. A structured frame is a pair F = ((S, E, ⋆), {Rπ : π is a program}) where:
      - (S, E, ⋆) is a set of structured states,
      - Rπ ⊆ E for each program π,
      - (S, {Rπ}) forms a frame.
-/
class Structured (F : Frame) where
  [S : State F.W]
  respects_equiv : ∀ {π s t}, F.R π s t → s ≈ t

instance {F : Frame} [SF : Structured F] : State F.W := SF.S

/-- Definition 2.8, for the programs of RSPDL₀. A structured frame is proper when:
      - R(s₁) = {(s, s ⋆ t) : s, t ∈ S},
      - R(s₂) = {(t, s ⋆ t) : s, t ∈ S},
      - R(r₁) = {(s ⋆ t, s) : s, t ∈ S},
      - R(r₂) = {(s ⋆ t, t) : s, t ∈ S}.
-/
class Proper (F : Frame) extends Structured F where
  s₁ : ∀ {s' t'}, F.R s₁ s' t' ↔ ∃ s t, (s' = s) ∧ t' = s ⋆ t
  s₂ : ∀ {s' t'}, F.R s₂ s' t' ↔ ∃ s t, (s' = t) ∧ t' = s ⋆ t
  r₁ : ∀ {s' t'}, F.R r₁ s' t' ↔ ∃ s t, (s' = s ⋆ t) ∧ t' = s
  r₂ : ∀ {s' t'}, F.R r₂ s' t' ↔ ∃ s t, (s' = s ⋆ t) ∧ t' = t

/-- Definition 2.9, for RSPDL₀: a proper standard₀ model.
-/
class ProperStandard₀ (M : Model) extends Standard₀ M, Proper M.F

/-- Global satisfaction: φ is globally satisfied in M when (M, w) ⊨ φ for every world w.
-/
def globallySatisfies (M : Model) [ProperStandard₀ M] (φ : Formula) :=
  ∀ {w : M.F.W}, (M, w) ⊨ φ

notation:40 M " ⊨ " φ => globallySatisfies M φ

/-- Validity in a proper frame: φ is valid in F when it is globally satisfied in every
    proper standard₀ model whose underlying frame is F.
-/
def validInProperFrame (F : Frame) [Proper F] (φ : Formula) : Prop :=
  ∀ {M : Model} [ProperStandard₀ M], (M.F = F) → M ⊨ φ

notation:40 F " ⊨ " φ => validInProperFrame F φ

/-- Global validity: φ is valid when it is valid in every proper frame.
-/
def valid (φ : Formula) : Prop :=
  ∀ {F : Frame} [Proper F], F ⊨ φ

notation:40 "⊨ " φ => valid φ

----------------------------------------------------------------------------------------------------
-- Consequences of the Definitions
----------------------------------------------------------------------------------------------------

/-- In a proper frame E relates every two states: s R(s₁) s ⋆ t and t R(s₂) s ⋆ t, and
    R(s₁), R(s₂) ⊆ E.
-/
lemma E_total (F : Frame) [P : Proper F] (s t : F.W) : s ≈ t :=
  have h₁ : s ≈ (s ⋆ t) := Structured.respects_equiv (P.s₁.mpr ⟨s, t, rfl, rfl⟩)
  have h₂ : t ≈ (s ⋆ t) := Structured.respects_equiv (P.s₂.mpr ⟨s, t, rfl, rfl⟩)
  State.equiv.trans h₁ (State.equiv.symm h₂)

/-- So, in a proper frame, ⋆ is injective on every pair of states.
-/
lemma star_inject (F : Frame) [Proper F] {s₁ s₂ t₁ t₂ : F.W} :
    (s₁ ⋆ s₂ = t₁ ⋆ t₂) ↔ (s₁ = t₁) ∧ s₂ = t₂ :=
  State.inject (E_total F s₁ s₂) (E_total F t₁ t₂)

/-- Storing into the first coordinate and then recovering the second one relates every two states:
    s R(s₁) s ⋆ t R(r₂) t.
-/
lemma s₁_comp_r₂ (M : Model) [P : ProperStandard₀ M] (s t : M.F.W) : M.F.R (s₁ ; r₂) s t := by
  rw [P.comp]
  exact ⟨s ⋆ t, P.s₁.mpr ⟨s, t, rfl, rfl⟩, P.r₂.mpr ⟨s, t, rfl, rfl⟩⟩
