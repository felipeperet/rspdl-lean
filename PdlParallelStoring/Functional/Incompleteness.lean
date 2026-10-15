import Mathlib.Logic.Relation

import PdlParallelStoring.Syntax
import PdlParallelStoring.Functional.Semantics
import PdlParallelStoring.Functional.AxiomaticSystem

open Classical Program Formula Functional

/-!
# Incompleteness of the Functional Axiom System

This module proves that the axiomatic system for RSPDL₀ presented in
[Benevides, de Freitas, and Viana, "Propositional Dynamic Logic with
Storing, Recovering and Parallel Composition", ENTCS 269 (2011)] is
incomplete with respect to the functional semantics defined in that
same work.

More precisely, we show that the formula `[s₁ ; r₂] φ → [α] φ` is
valid in every proper functional model (where the pairing operation
`⋆ : S × S → S` is a total injective function), but its instance
`[s₁ ; r₂] p → [a] p` is not derivable from the axioms presented in
that paper (Axioms 1–11, in the Hilbert-style form of `Axiom'`).

This observation motivated the addition of Axiom 12 (equivSubsume) to
obtain a complete system, as well as the shift from a functional
semantics to a relational one (following Balbiani and Boudou, "Iteration-free
PDL with storing, recovering and parallel composition: a complete
axiomatization", J. Logic and Computation, 2015).
-/

lemma axiom12_valid : ∀ {α : Program} {φ : Formula},
    ⊨ᶠ (([s₁ ; r₂] φ) → ([α] φ)) := by
  intros α φ F PF M PS hEq w hSat
  subst hEq
  simp only [satisfies, Decidable.not_not] at hSat
  obtain ⟨hAll, hEx⟩ := hSat
  simp only [not_exists, not_and, Decidable.not_not] at hAll
  obtain ⟨v, hRwv, hNotSat⟩ := hEx
  have h_equiv : w ≈ᶠ v := PF.respects_equiv hRwv
  have hRs₁r₂ : M.F.R (s₁ ; r₂) w v := by
    rewrite [PS.comp]
    rw [s₁_comp_r₂]
    exact h_equiv
  exact hNotSat (hAll v hRs₁r₂)

def idR : Program → Bool → Bool → Prop
  | .s₁, w₁, w₂ => w₁ = w₂
  | .s₂, w₁, w₂ => w₁ = w₂
  | .r₁, w₁, w₂ => w₁ = w₂
  | .r₂, w₁, w₂ => w₁ = w₂
  | .atomic "a", _, _ => True
  | .atomic _, w₁, w₂ => w₁ = w₂
  | .comp α β, w₁, w₂ => ∃ w, idR α w₁ w ∧ idR β w w₂
  | .choice α β, w₁, w₂ => idR α w₁ w₂ ∨ idR β w₁ w₂
  | .iter α, w₁, w₂ => Relation.ReflTransGen (idR α) w₁ w₂
  | .parallel _ _, w₁, w₂ => w₁ = w₂
  | .test _, w₁, w₂ => w₁ = w₂

def idFrame : Frame where
  W := Bool
  R := idR
  nonempty := ⟨true⟩

/-- Counter-model: `a` links the two states, `s₁`, `s₂`, `r₁`, `r₂` stay put and `p` holds only at
    `true`. It validates every axiom of `⊢'` but not `axiom12Instance` (it need not be proper). -/
def idModel : Model where
  F := idFrame
  V := λ l w => if l = "p" then w = Bool.true else True

instance : Standard₀ idModel where
  comp := by intros α β; rfl
  choice := by intros α β; rfl

lemma idModel_validates_axioms : ∀ {φ : Formula},
    Axiom' φ →
    ∀ w : Bool, (idModel, w) ⊨ᶠ φ := by
  intro φ hax w
  cases hax with
  | axiomI φ => simp only [satisfies, Decidable.not_not, and_not_self, not_false_eq_true]
  | axiomK φ ψ => simp only [satisfies, Decidable.not_not, not_and, Classical.not_imp]; tauto
  | axiomS φ ψ χ => simp only [satisfies, Decidable.not_not, not_and, Classical.not_imp]; tauto
  | conjIntro φ ψ => simp only [satisfies, Decidable.not_not, not_and, Classical.not_imp]; tauto
  | conjElimL φ ψ =>
      simp only [satisfies, not_and, Classical.not_imp, Decidable.not_not, and_imp]
      tauto
  | conjElimR φ ψ =>
      simp only [ satisfies, not_and, Classical.not_imp, Decidable.not_not, and_imp
                , imp_self, implies_true ]
  | contradiction φ =>
      simp only [satisfies, and_not_self, not_false_eq_true, not_true_eq_false, and_true]
  | negIntro φ =>
      simp only [satisfies, Decidable.not_not, not_false_eq_true, and_true, not_and_self]
  | negElim φ => simp only [satisfies, Decidable.not_not, not_false_eq_true, and_true, not_and_self]
  | classicalReductio φ =>
      simp only [satisfies, Decidable.not_not, not_false_eq_true, and_true, and_not_self]
  | duality α φ =>
      simp only [ satisfies, not_exists, not_and, not_forall, Classical.not_imp, Decidable.not_not
                , imp_self, and_self ]
  | modalK α φ₁ φ₂ =>
      simp only [satisfies, Decidable.not_not, not_and, Classical.not_imp, not_exists, not_forall]
      tauto
  | modalComposition α β φ =>
      simp only [ satisfies, idModel, idFrame, idR, Bool.exists_bool, not_or, not_and
                , Decidable.not_not, Classical.not_imp, and_imp ]
      tauto
  | modalChoice α β φ =>
      simp only [ satisfies, idModel, idFrame, idR, Bool.exists_bool, not_or, not_and
                , Decidable.not_not, Classical.not_imp, and_imp]
      tauto
  | functionalR₁ φ =>
      simp only [ satisfies, idModel, idFrame, idR, exists_eq_left', Decidable.not_not
                , and_not_self, not_false_eq_true ]
  | functionalR₂ φ =>
      simp only [ satisfies, idModel, idFrame, idR, exists_eq_left'
                , Decidable.not_not, and_not_self, not_false_eq_true]
  | temporalForward φ =>
      simp only [ satisfies, idModel, idFrame, Decidable.not_not, idR
                , exists_eq_left', and_not_self, not_false_eq_true ]
  | temporalBackward φ =>
      simp only [ satisfies, idModel, idFrame, Decidable.not_not, idR
                , exists_eq_left', and_not_self, not_false_eq_true ]
  | temporalForward₂ φ =>
      simp only [ satisfies, idModel, idFrame, Decidable.not_not, idR, exists_eq_left'
                , and_not_self, not_false_eq_true ]
  | temporalBackward₂ φ =>
      simp only [ satisfies, idModel, idFrame, Decidable.not_not, idR
                , exists_eq_left', and_not_self, not_false_eq_true ]
  | sameDomain =>
      simp only [ satisfies, idModel, idFrame, idR, not_false_eq_true, and_true
                , exists_eq', not_true_eq_false, and_false, and_self ]
  | sameDomain₂ =>
      simp only [ satisfies, idModel, idFrame, idR, not_false_eq_true, and_true, exists_eq'
                , not_true_eq_false, and_false, and_self ]
  | unicity φ =>
      simp only [ satisfies, idModel, idFrame, idR, exists_eq_right, exists_eq_left'
                , Decidable.not_not, and_not_self, not_false_eq_true, and_self ]
  | unicity₂ φ =>
      simp only [ satisfies, idModel, idFrame, idR, exists_eq_right, exists_eq_left'
                , Decidable.not_not, and_not_self, not_false_eq_true, and_self ]
  | storeRestoreId φ =>
      simp only [ satisfies, idModel, idFrame, idR, exists_eq_right
                , exists_eq_left', Decidable.not_not, and_not_self, not_false_eq_true ]
  | storeRestoreDiamond φ =>
      simp only [ satisfies, idModel, idFrame, Decidable.not_not, idR, exists_eq_right
                , exists_eq_left', and_not_self, not_false_eq_true ]
  | storeRestoreIterate φ =>
      simp only [ satisfies, idModel, idFrame, idR, exists_eq_right, exists_eq_left'
                , Decidable.not_not, and_not_self, not_false_eq_true ]

lemma idModel_soundness : ∀ {Γ : Set Formula} {φ : Formula},
    (Γ ⊢' φ) → (∀ ψ ∈ Γ, ∀ w : Bool, (idModel, w) ⊨ᶠ ψ) →
    ∀ w : Bool, (idModel, w) ⊨ᶠ φ := by
  intro Γ φ h
  induction h with
  | premise h =>
      intro hAll; exact hAll _ h
  | axiom' hax =>
      intro _; exact idModel_validates_axioms hax
  | modusPonens _ _ ih₁ ih₂ =>
      intro hAll w
      have h₁ := ih₁ hAll w
      have h₂ := ih₂ hAll w
      simp only [satisfies, impl, disj] at h₂
      exact Classical.byContradiction (λ hne => h₂ ⟨λ h => h h₁, hne⟩)
  | necessitation hderiv ih =>
      intro _ w
      rewrite [satisfies]
      exact λ ⟨w', _, hn⟩ => hn (ih (by simp) w')

def axiom12Instance : Formula :=
  ([s₁ ; r₂] (atom "p")) → ([(atomic "a")] (atom "p"))

lemma axiom12Instance_fails_in_idModel :
    ¬ (idModel, true) ⊨ᶠ axiom12Instance := by
  simp only [axiom12Instance, satisfies, idModel, idFrame, idR]
  push_neg
  constructor
  · intro w' ⟨w, hw₁, hw₂⟩
    subst hw₁; subst hw₂
    simp only [↓reduceIte]
  · exact ⟨false, trivial, by simp⟩

lemma axiom12Instance_not_derivable :
    ¬ ⊢' axiom12Instance :=
  λ h => axiom12Instance_fails_in_idModel (idModel_soundness h (by simp) true)

theorem incompleteness :
    ∃ (φ : Formula), (⊨ᶠ φ) ∧ ¬ (⊢' φ) :=
  ⟨ axiom12Instance
  , axiom12_valid
  , axiom12Instance_not_derivable ⟩
