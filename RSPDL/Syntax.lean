import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.DeriveCountable

----------------------------------------------------------------------------------------------------
-- RSPDL₀ Syntax (Definitions 2.1 and 2.2, without test, iteration and parallel composition)
----------------------------------------------------------------------------------------------------

abbrev Literal := String

inductive Program where
  | atomic : Literal → Program
  | comp : Program → Program → Program
  | choice : Program → Program → Program
  | s₁ : Program
  | s₂ : Program
  | r₁ : Program
  | r₂ : Program
  deriving BEq

inductive Formula where
  | false : Formula
  | atom : Literal → Formula
  | neg : Formula → Formula
  | conj : Formula → Formula → Formula
  | diamond : Program → Formula → Formula
  deriving BEq

open Formula Program

notation "⊥'" => false
prefix:max "¬ " => neg
infixr:70 " ∧ " => conj
notation:50 "⟨" α "⟩ " φ => diamond α φ

infixl:80 " ; " => comp
infixr:70 " ∪ " => choice

----------------------------------------------------------------------------------------------------
-- Derived Logical Operators
----------------------------------------------------------------------------------------------------

/-- ⊤ ≡ ¬ ⊥
-/
abbrev true : Formula :=
  ¬ ⊥'
notation "⊤'" => true

/-- φ₁ ∨ φ₂ ≡ ¬ (¬ φ₁ ∧ ¬ φ₂)
-/
abbrev disj (φ₁ φ₂ : Formula) : Formula :=
  ¬ ((¬ φ₁) ∧ (¬ φ₂))
infixr:60 " ∨ " => disj

/-- φ₁ → φ₂ ≡ ¬ φ₁ ∨ φ₂
-/
abbrev impl (φ₁ φ₂ : Formula) : Formula :=
  (¬ φ₁) ∨ φ₂
infixr:55 " → " => impl

/-- φ₁ ↔ φ₂ ≡ (φ₁ → φ₂) ∧ (φ₂ → φ₁)
-/
abbrev bicond (φ₁ φ₂ : Formula) : Formula :=
  (φ₁ → φ₂) ∧ (φ₂ → φ₁)
infixr:55 " ↔ " => bicond

/-- [α] φ ≡ ¬ ⟨α⟩ ¬ φ
-/
abbrev box (α : Program) (φ : Formula) : Formula :=
  ¬ (⟨α⟩ (¬ φ))
notation:50 "[" α "] " φ => box α φ

----------------------------------------------------------------------------------------------------
-- Formulae Enumeration
----------------------------------------------------------------------------------------------------

instance : Countable Char :=
  Function.Injective.countable (f := Char.toNat) (λ _ _ h => Char.ext (UInt32.toNat_inj.mp h))

instance : Countable String :=
  Function.Injective.countable (f := String.toList) (λ _ _ h => String.ext h)

deriving instance Countable for Program, Formula

noncomputable instance : Encodable Formula :=
  Encodable.ofCountable Formula
