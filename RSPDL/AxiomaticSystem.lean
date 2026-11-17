import Mathlib.Data.Set.Finite.Basic

import RSPDL.Syntax

open Classical Program

----------------------------------------------------------------------------------------------------
-- Axiomatic System for RSPDL₀ (Hilbert-style with context)
----------------------------------------------------------------------------------------------------

/- This is a fragment called RSPDL₀, without test (?), iteration (*) and parallel composition (‖):
   no axiom mentions them, so here they behave like atomic programs.
-/
inductive Axiom : Formula → Prop where
  -- Propositional Logic Axioms
  | axiomI φ : Axiom (φ → φ)
  | axiomK φ ψ : Axiom (φ → (ψ → φ))
  | axiomS φ ψ χ : Axiom ((φ → (ψ → χ)) → ((φ → ψ) → (φ → χ)))
  | conjIntro φ ψ : Axiom (φ → (ψ → (φ ∧ ψ)))
  | conjElimL φ ψ : Axiom ((φ ∧ ψ) → φ)
  | conjElimR φ ψ : Axiom ((φ ∧ ψ) → ψ)
  | contradiction φ : Axiom ((φ ∧ (¬ φ)) → ⊥')
  | negIntro φ : Axiom ((φ → ⊥') → ¬ φ)
  | negElim φ : Axiom ((¬ φ) → (φ → ⊥'))
  -- Classical Logic Axiom
  | classicalReductio φ : Axiom (((¬ φ) → ⊥') → φ)
  -- Modal Logic Axioms
  | duality α φ : Axiom ((⟨α⟩ φ) ↔ ¬ ([α] ¬ φ))
  -- Axiom 2
  | modalK α φ₁ φ₂ : Axiom (([α] (φ₁ → φ₂)) → (([α] φ₁) → ([α] φ₂)))
  -- Axiom 3
  | modalComposition α β φ : Axiom (([α ; β] φ) ↔ ([α] [β] φ))
  -- Axiom 4
  | modalChoice α β φ : Axiom (([α ∪ β] φ) ↔ (([α] φ) ∧ ([β] φ)))
  -- RSPDL₀ Specific Axioms
  -- Axiom 5
  | functionalR₁ φ : Axiom ((⟨r₁⟩ φ) → ([r₁] φ))
  | functionalR₂ φ : Axiom ((⟨r₂⟩ φ) → ([r₂] φ))
  -- Axiom 6
  | temporalForward φ : Axiom (φ → ([s₁] ⟨r₁⟩ φ))
  | temporalBackward φ : Axiom (φ → ([r₁] ⟨s₁⟩ φ))
  | temporalForward₂ φ : Axiom (φ → ([s₂] ⟨r₂⟩ φ))
  | temporalBackward₂ φ : Axiom (φ → ([r₂] ⟨s₂⟩ φ))
  -- Axiom 7
  | sameDomain : Axiom ((⟨r₁⟩ ⊤') ↔ (⟨r₂⟩ ⊤'))
  | sameDomain₂ : Axiom ((⟨s₁⟩ ⊤') ↔ (⟨s₂⟩ ⊤'))
  -- Axiom 9
  | storeRestoreId φ : Axiom (([s₁ ; r₂] φ) → φ)
  -- Axiom 10
  | storeRestoreDiamond φ : Axiom (φ → ([s₁ ; r₂] ⟨s₁ ; r₂⟩ φ))
  -- Axiom 11
  | storeRestoreIterate φ : Axiom (([s₁ ; r₂] φ) → ([s₁ ; r₂] [s₁ ; r₂] φ))
  -- Axiom 12
  | equivSubsume α φ : Axiom (([s₁ ; r₂] φ) → ([α] φ))

/-- Deduction system with context.
-/
inductive Deduction : Set Formula → Formula → Prop where
  | premise : ∀ {Γ : Set Formula} {φ : Formula},
      (φ ∈ Γ) →
      Deduction Γ φ
  | axiom' {Γ : Set Formula} {φ : Formula} :
      Axiom φ →
      Deduction Γ φ
  | modusPonens : ∀ {Γ : Set Formula} {φ ψ : Formula},
      Deduction Γ φ →
      Deduction Γ (φ → ψ) →
      Deduction Γ ψ
  | necessitation : ∀ {Γ : Set Formula} {α : Program} {φ : Formula},
      Deduction ∅ φ →
      Deduction Γ ([α] φ)

notation:40 Γ " ⊢ " φ => Deduction Γ φ

notation:40 "⊢ " φ => ∅ ⊢ φ

----------------------------------------------------------------------------------------------------
-- Structural Properties
----------------------------------------------------------------------------------------------------

lemma weakening : ∀ {Γ Δ : Set Formula} {φ : Formula},
    (Γ ⊆ Δ) →
    (Γ ⊢ φ) →
    Δ ⊢ φ := by
  intros _ _ _ h_sub h_deriv
  induction h_deriv with
  | premise h_mem =>
      apply Deduction.premise
      exact h_sub h_mem
  | axiom' h_ax =>
      apply Deduction.axiom'
      exact h_ax
  | modusPonens _ _ ih_phi ih_imp =>
      apply Deduction.modusPonens
      · exact ih_phi h_sub
      · exact ih_imp h_sub
  | necessitation h_empty _ =>
      apply Deduction.necessitation
      exact h_empty

lemma derivation_substitution : ∀ {Γ Δ : Set Formula} {φ : Formula},
    (Δ ⊢ φ) →
    (∀ ψ ∈ Δ, Γ ⊢ ψ) →
    Γ ⊢ φ := by
  intros Γ Δ φ h_deriv h_in
  induction h_deriv with
  | @premise Ω ψ h_in₂ => exact h_in ψ h_in₂
  | @axiom' Ω ψ h_ax => exact Deduction.axiom' h_ax
  | @modusPonens Ω ψ χ h_deriv h_step ih₁ ih₂  =>
      have h_deriv' : Γ ⊢ ψ := ih₁ h_in
      have h_step' : Γ ⊢ ψ → χ := ih₂ h_in
      exact Deduction.modusPonens h_deriv' h_step'
  | @necessitation Ω α ψ h_empty_deriv ih => exact Deduction.necessitation h_empty_deriv

lemma monotonicity : ∀ {Γ Δ : Set Formula} {φ : Formula},
    (Γ ⊢ φ) →
    (Γ ∪ Δ) ⊢ φ := by
  intros _ _ _ h_deriv
  apply weakening
  · intro _ hx
    left
    exact hx
  · exact h_deriv

lemma deduction_theorem_general :
    ∀ {Δ : Set Formula} {ψ : Formula}, (Δ ⊢ ψ) →
    ∀ {Γ : Set Formula} {φ : Formula}, (Δ = Γ ∪ {φ}) →
    (Γ ⊢ (φ → ψ)) := by
  intros _ _ h Γ φ h_eq
  induction h with
  | @premise _ χ h_in =>
      rewrite [h_eq] at h_in
      cases h_in with
      | inl h_in₁ =>
          have h_deriv : Γ ⊢ χ := Deduction.premise h_in₁
          have h_weak : Γ ⊢ (χ → (φ → χ)) := by
            apply Deduction.axiom'
            apply Axiom.axiomK
          exact Deduction.modusPonens h_deriv h_weak
      | inr h_in₂ =>
          simp only [Set.mem_singleton_iff] at h_in₂
          rewrite [h_in₂]
          apply Deduction.axiom'
          apply Axiom.axiomI
  | @axiom' _ χ ax =>
      have h_deriv : Γ ⊢ χ := Deduction.axiom' ax
      have h_step : Γ ⊢ (χ → (φ → χ)) := by
        apply Deduction.axiom'
        apply Axiom.axiomK
      exact Deduction.modusPonens h_deriv h_step
  | @modusPonens _ χ₁ χ₂ _ _ ih₁ ih₂  =>
      subst h_eq
      simp only [forall_const] at ih₁ ih₂
      have h_comp : Γ ⊢ ((φ → χ₁ → χ₂) → ((φ → χ₁) → (φ → χ₂))) := by
        apply Deduction.axiom'
        apply Axiom.axiomS
      have h_step : Γ ⊢ ((φ → χ₁) → (φ → χ₂)) :=
        Deduction.modusPonens ih₂ h_comp
      exact Deduction.modusPonens ih₁ h_step
  | @necessitation _ α χ h_empty_deriv ih =>
      subst h_eq
      simp only [forall_const] at ih
      have h_nec : Γ ⊢ [α] χ := by
        apply Deduction.necessitation
        exact h_empty_deriv
      have h_weak : Γ ⊢ (([α] χ) → (φ → ([α] χ))) := by
        apply Deduction.axiom'
        apply Axiom.axiomK
      exact Deduction.modusPonens h_nec h_weak

theorem deduction_theorem : ∀ {Γ : Set Formula} {φ ψ : Formula},
    (Γ ∪ {φ} ⊢ ψ) →
    (Γ ⊢ (φ → ψ)) := by
  intros _ _ _ h_union_deriv
  exact deduction_theorem_general h_union_deriv rfl

lemma cut_admissibility_general :
    ∀ {Δ : Set Formula} {ψ : Formula}, (Δ ⊢ ψ) →
    ∀ {Γ: Set Formula} {φ: Formula}, (Δ = (Γ ∪ {φ})) →
    (Γ ⊢ φ) →
    Γ ⊢ ψ := by
  intros _ _ h
  induction h with
  | @premise _ φ h_in =>
      intros Δ _ h_eq h_deriv
      rewrite [h_eq] at h_in
      cases h_in with
      | inl h_in_D => exact Deduction.premise h_in_D
      | inr h_in_singleton =>
          rewrite [Set.mem_singleton_iff] at h_in_singleton
          rewrite [h_in_singleton]
          exact h_deriv
  | @axiom' _ φ h_ax =>
      intros Δ _ _ _
      exact Deduction.axiom' h_ax
  | @modusPonens _ φ ψ _ _ ih₁ ih₂ =>
      intros Δ _ h_eq h_deriv
      have h_ant : Δ ⊢ φ := ih₁ h_eq h_deriv
      have h_cond : Δ ⊢ (φ → ψ) := ih₂ h_eq h_deriv
      exact Deduction.modusPonens h_ant h_cond
  | @necessitation _ α φ h_empty_deriv _ =>
      intros Δ _ _ _
      exact Deduction.necessitation h_empty_deriv

theorem cut_admissibility : ∀ {Γ : Set Formula} {φ ψ : Formula},
    (Γ ⊢ φ) →
    (Γ ∪ {φ} ⊢ ψ) →
    Γ ⊢ ψ := by
  intros _ _ _ h₁ h₂
  exact cut_admissibility_general h₂ rfl h₁

----------------------------------------------------------------------------------------------------
--- Propositional Logic Lemmas
----------------------------------------------------------------------------------------------------

lemma top_derivable :
    ⊢ ⊤' := by
  show ⊢ ¬ ⊥'
  apply
    Deduction.modusPonens
      (Deduction.axiom' (Axiom.axiomI ⊥'))
      (Deduction.axiom' (Axiom.negIntro ⊥'))

lemma iff_mp {Γ : Set Formula} {φ ψ : Formula} :
    (Γ ⊢ (φ ↔ ψ)) →
    (Γ ⊢ (φ → ψ)) := by
  intro h
  exact Deduction.modusPonens h
    (Deduction.axiom' (Axiom.conjElimL (φ → ψ) (ψ → φ)))

lemma iff_mpr {Γ : Set Formula} {φ ψ : Formula} :
    (Γ ⊢ (φ ↔ ψ)) →
    (Γ ⊢ (ψ → φ)) := by
  intro h
  exact Deduction.modusPonens h
    (Deduction.axiom' (Axiom.conjElimR (φ → ψ) (ψ → φ)))

lemma double_neg_elim (φ : Formula) :
    ⊢ (((¬ (¬ φ)) → φ)) := by
  apply deduction_theorem
  apply Deduction.modusPonens
  · apply deduction_theorem
    apply Deduction.modusPonens
    · apply Deduction.modusPonens
      · apply @Deduction.premise ((∅ ∪ {¬ ¬ φ}) ∪ {¬ φ}) (¬ ¬ φ) (by simp)
      · apply Deduction.modusPonens
        · exact @Deduction.premise ((∅ ∪ {¬ ¬ φ}) ∪ {¬ φ}) (¬ φ) (by simp)
        · apply Deduction.axiom'
          exact Axiom.conjIntro (¬ φ) (¬ ¬ φ)
    · apply Deduction.axiom'
      exact Axiom.contradiction (¬ φ)
  · apply Deduction.axiom'
    exact Axiom.classicalReductio φ

lemma double_neg_intro (φ : Formula) :
    ⊢ (φ → ¬ ¬ φ) := by
  apply deduction_theorem
  apply Deduction.modusPonens
  · apply deduction_theorem
    have h_φ : (∅ ∪ {φ}) ∪ {¬ φ} ⊢ φ :=
      @Deduction.premise ((∅ ∪ {φ}) ∪ {¬ φ}) φ (by simp)
    have h_neg_φ : (∅ ∪ {φ}) ∪ {¬ φ} ⊢ ¬ φ :=
      @Deduction.premise ((∅ ∪ {φ}) ∪ {¬ φ}) (¬ φ) (by simp)
    have h_step : (∅ ∪ {φ}) ∪ {¬ φ} ⊢ (¬ φ) → (φ ∧ ¬ φ) :=
      Deduction.modusPonens h_φ
        (Deduction.axiom' (Axiom.conjIntro φ (¬ φ)))
    have h_conj : (∅ ∪ {φ}) ∪ {¬ φ} ⊢ (φ ∧ ¬ φ) :=
      Deduction.modusPonens h_neg_φ h_step
    exact Deduction.modusPonens h_conj
      (Deduction.axiom' (Axiom.contradiction φ))
  · apply Deduction.axiom'
    exact Axiom.negIntro (¬ φ)

lemma explosion : ∀ {Γ : Set Formula} {φ : Formula},
    (Γ ⊢ ⊥') →
    Γ ⊢ φ := by
  intros _ φ h
  exact Deduction.modusPonens
          (deduction_theorem (monotonicity h))
          (Deduction.axiom' (Axiom.classicalReductio φ))

lemma false_impl : ∀ {φ : Formula},
    ⊢ ⊥' → φ := by
  intros φ
  apply deduction_theorem
  apply Deduction.modusPonens _ (Deduction.axiom' (Axiom.classicalReductio φ))
  apply deduction_theorem
  exact Deduction.premise (Set.mem_union_left _ (Set.mem_union_right _ rfl))

lemma contrapositive {Γ : Set Formula} {φ ψ : Formula} :
    (Γ ⊢ (φ → ψ)) →
    (Γ ⊢ (( ¬ ψ) → (¬ φ))) := by
  intro h_deriv
  apply deduction_theorem
  show Γ ∪ {¬ ψ} ⊢ ¬ φ
  apply Deduction.modusPonens
  · apply deduction_theorem
    show (Γ ∪ {¬ ψ}) ∪ {¬ ¬ φ} ⊢ ⊥'
    have h_φ : (Γ ∪ {¬ ψ}) ∪ {¬ ¬ φ} ⊢ φ := by
      apply Deduction.modusPonens
      · exact Deduction.premise
          (Set.mem_union_right (Γ ∪ {¬ ψ}) (Set.mem_singleton (¬ ¬ φ)))
      · apply weakening (show ∅ ⊆ (Γ ∪ {¬ ψ}) ∪ {¬ ¬ φ} by simp)
        exact double_neg_elim φ
    have h_ψ : (Γ ∪ {¬ ψ}) ∪ {¬ ¬ φ} ⊢ ψ := by
      apply Deduction.modusPonens
      · exact h_φ
      · apply weakening (show Γ ⊆ (Γ ∪ {¬ ψ}) ∪ {¬ ¬ φ} from
          Set.subset_union_of_subset_left (Set.subset_union_left) _)
        exact h_deriv
    apply Deduction.modusPonens
    · apply Deduction.modusPonens
      · exact @Deduction.premise ((Γ ∪ {¬ ψ}) ∪ {¬ ¬ φ}) (¬ ψ) (by simp)
      · apply Deduction.modusPonens
        · exact h_ψ
        · apply Deduction.axiom'
          apply Axiom.conjIntro
    · apply Deduction.axiom'
      apply Axiom.contradiction
  · apply Deduction.axiom'
    apply Axiom.classicalReductio

lemma impl_chain : ∀ {φ ψ χ : Formula},
    (⊢ φ → ψ) →
    (⊢ ψ → χ) →
    (⊢ φ → χ) := by
  intros _ _ _ h₁ h₂
  apply deduction_theorem
  apply Deduction.modusPonens
  · exact Deduction.modusPonens
      (Deduction.premise (Set.mem_union_right _ rfl))
      (weakening (Set.empty_subset _) h₁)
  · exact weakening (Set.empty_subset _) h₂

lemma disj_intro_left : ∀ {φ ψ : Formula},
    ⊢ (φ → (φ ∨ ψ)) := by
  intros φ ψ
  let θ := (¬ φ) ∧ (¬ ψ)
  show ∅ ⊢ (φ → ¬ θ)
  apply deduction_theorem
  apply Deduction.modusPonens
  · apply deduction_theorem
    have h_phi : (∅ ∪ {φ}) ∪ {θ} ⊢ φ :=
      Deduction.premise (Set.mem_union_left _ (Set.mem_union_right _ rfl))
    have h_theta : (∅ ∪ {φ}) ∪ {θ} ⊢ θ :=
      Deduction.premise (Set.mem_union_right _ rfl)
    have h_neg_phi : (∅ ∪ {φ}) ∪ {θ} ⊢ ¬ φ :=
      Deduction.modusPonens h_theta
        (Deduction.axiom' (Axiom.conjElimL (¬ φ) (¬ ψ)))
    have h_conj : (∅ ∪ {φ}) ∪ {θ} ⊢ (φ ∧ ¬ φ) :=
      Deduction.modusPonens h_neg_phi
        (Deduction.modusPonens h_phi (Deduction.axiom' (Axiom.conjIntro φ (¬ φ))))
    exact Deduction.modusPonens h_conj (Deduction.axiom' (Axiom.contradiction φ))
  · exact Deduction.axiom' (Axiom.negIntro θ)

lemma disj_intro_right : ∀ {φ ψ : Formula},
    ⊢ (ψ → (φ ∨ ψ)) := by
  intros φ ψ
  let θ := (¬ φ) ∧ (¬ ψ)
  show ∅ ⊢ (ψ → ¬ θ)
  apply deduction_theorem
  apply Deduction.modusPonens
  · apply deduction_theorem
    have h_psi : (∅ ∪ {ψ}) ∪ {θ} ⊢ ψ :=
      Deduction.premise (Set.mem_union_left _ (Set.mem_union_right _ rfl))
    have h_theta : (∅ ∪ {ψ}) ∪ {θ} ⊢ θ :=
      Deduction.premise (Set.mem_union_right _ rfl)
    have h_neg_psi : (∅ ∪ {ψ}) ∪ {θ} ⊢ ¬ ψ :=
      Deduction.modusPonens h_theta
        (Deduction.axiom' (Axiom.conjElimR (¬ φ) (¬ ψ)))
    have h_conj : (∅ ∪ {ψ}) ∪ {θ} ⊢ (ψ ∧ ¬ ψ) :=
      Deduction.modusPonens h_neg_psi
        (Deduction.modusPonens h_psi (Deduction.axiom' (Axiom.conjIntro ψ (¬ ψ))))
    exact Deduction.modusPonens h_conj (Deduction.axiom' (Axiom.contradiction ψ))
  · exact Deduction.axiom' (Axiom.negIntro θ)

lemma disj_from_neg_imp : ∀ {Γ : Set Formula} {φ ψ : Formula},
    (Γ ∪ {¬ φ} ⊢ ψ) →
    (Γ ⊢ φ ∨ ψ) := by
  intros Γ φ ψ h
  let θ := (¬ φ) ∧ (¬ ψ)
  suffices Γ ⊢ ¬ θ from this
  apply Deduction.modusPonens _ (Deduction.axiom' (Axiom.negIntro θ))
  apply deduction_theorem
  have h_neg_phi : Γ ∪ {θ} ⊢ ¬ φ :=
    Deduction.modusPonens (Deduction.premise (Set.mem_union_right _ rfl))
      (Deduction.axiom' (Axiom.conjElimL (¬ φ) (¬ ψ)))
  have h_neg_psi : Γ ∪ {θ} ⊢ ¬ ψ :=
    Deduction.modusPonens (Deduction.premise (Set.mem_union_right _ rfl))
      (Deduction.axiom' (Axiom.conjElimR (¬ φ) (¬ ψ)))
  have h_psi : Γ ∪ {θ} ⊢ ψ := by
    apply cut_admissibility h_neg_phi
    apply weakening _ h
    intro x hx
    cases hx with
    | inl hx => exact Set.mem_union_left _ (Set.mem_union_left _ hx)
    | inr hx => exact Set.mem_union_right _ hx
  exact Deduction.modusPonens
    (Deduction.modusPonens h_neg_psi
      (Deduction.modusPonens h_psi (Deduction.axiom' (Axiom.conjIntro ψ (¬ ψ)))))
    (Deduction.axiom' (Axiom.contradiction ψ))

lemma disj_elim : ∀ {φ ψ χ : Formula},
    (⊢ φ → χ) →
    (⊢ ψ → χ) →
    (⊢ (φ ∨ ψ) → χ) := by
  intros φ ψ χ h₁ h₂
  let θ := (¬ φ) ∧ (¬ ψ)
  apply deduction_theorem
  apply Deduction.modusPonens _ (Deduction.axiom' (Axiom.classicalReductio χ))
  apply deduction_theorem
  have h_neg_chi : (∅ ∪ {¬ θ}) ∪ {¬ χ} ⊢ ¬ χ :=
    Deduction.premise (Set.mem_union_right _ rfl)
  have h_neg_phi : (∅ ∪ {¬ θ}) ∪ {¬ χ} ⊢ ¬ φ := by
    apply Deduction.modusPonens h_neg_chi
    exact weakening (Set.empty_subset _) (contrapositive h₁)
  have h_neg_psi : (∅ ∪ {¬ θ}) ∪ {¬ χ} ⊢ ¬ ψ := by
    apply Deduction.modusPonens h_neg_chi
    exact weakening (Set.empty_subset _) (contrapositive h₂)
  have h_theta : (∅ ∪ {¬ θ}) ∪ {¬ χ} ⊢ θ :=
    Deduction.modusPonens h_neg_psi
      (Deduction.modusPonens h_neg_phi
        (Deduction.axiom' (Axiom.conjIntro (¬ φ) (¬ ψ))))
  have h_neg_theta : (∅ ∪ {¬ θ}) ∪ {¬ χ} ⊢ ¬ θ :=
    Deduction.premise (Set.mem_union_left _ (Set.mem_union_right _ rfl))
  exact Deduction.modusPonens
    (Deduction.modusPonens h_neg_theta
      (Deduction.modusPonens h_theta
        (Deduction.axiom' (Axiom.conjIntro θ (¬ θ)))))
    (Deduction.axiom' (Axiom.contradiction θ))

----------------------------------------------------------------------------------------------------
--- Modal Logic Lemmas
----------------------------------------------------------------------------------------------------

lemma diamond_monotonicity : ∀ {α : Program} {φ ψ : Formula},
    (⊢ (φ → ψ)) →
    (⊢ ((⟨α⟩ φ) → (⟨α⟩ ψ))) := by
  intros α φ ψ h_deriv
  apply deduction_theorem
  simp only [Set.union_singleton, insert_empty_eq]
  have h_dual_φ : {⟨α⟩ φ} ⊢ (⟨α⟩ φ) ↔ ¬ ([α] ¬ φ) :=
    Deduction.axiom' (Axiom.duality α φ)
  have h_to_box_φ : {⟨α⟩ φ} ⊢ ((⟨α⟩ φ) → ¬ ([α] ¬ φ)) :=
    iff_mp h_dual_φ
  have h_prem_φ : {⟨α⟩ φ} ⊢ (⟨α⟩ φ) :=
    Deduction.premise (Set.mem_singleton (⟨α⟩ φ))
  have h_neg_box_φ : {⟨α⟩ φ} ⊢ ¬ ([α] ¬ φ) :=
    Deduction.modusPonens h_prem_φ h_to_box_φ
  have h_nec : {⟨α⟩ φ} ⊢ [α] ((¬ ψ) → ¬ φ) :=
    Deduction.necessitation (contrapositive h_deriv)
  have h_modalK_ax : {⟨α⟩ φ} ⊢ ([α] ((¬ ψ) → ¬ φ)) → (([α] (¬ ψ)) → ([α] (¬ φ))) :=
    Deduction.axiom' (Axiom.modalK α (¬ ψ) (¬ φ))
  have h_modalK : {⟨α⟩ φ} ⊢ (([α] (¬ ψ)) → ([α] (¬ φ))) :=
    Deduction.modusPonens h_nec h_modalK_ax
  have h_neg_box_ψ : {⟨α⟩ φ} ⊢ ¬ ([α] ¬ ψ) :=
    Deduction.modusPonens h_neg_box_φ (contrapositive h_modalK)
  have h_dual_ψ : {⟨α⟩ φ} ⊢ (⟨α⟩ ψ) ↔ ¬ ([α] ¬ ψ) :=
    Deduction.axiom' (Axiom.duality α ψ)
  have h_from_box_ψ : {⟨α⟩ φ} ⊢ ((¬ ([α] ¬ ψ)) → (⟨α⟩ ψ)) :=
    iff_mpr h_dual_ψ
  exact Deduction.modusPonens h_neg_box_ψ h_from_box_ψ

lemma box_monotonicity : ∀ {α : Program} {φ ψ : Formula},
    (⊢ (φ → ψ)) →
    (⊢ (([α] φ) → ([α] ψ))) :=
  λ h => contrapositive (diamond_monotonicity (contrapositive h))

lemma diamond_box_neg_inconsistent : ∀ {Γ : Set Formula} {α : Program} {φ : Formula},
    (Γ ⊢ ⟨α⟩ φ) →
    (Γ ⊢ [α] ¬ φ) →
    Γ ⊢ ⊥' := by
  intros Γ α φ h₁ h₂
  have h_dual : Γ ⊢ (⟨α⟩ φ) ↔ ¬ ([α] ¬ φ) := Deduction.axiom' (Axiom.duality α φ)
  have h_to_neg_box : Γ ⊢ (⟨α⟩ φ) → ¬ ([α] ¬ φ) := iff_mp h_dual
  have h_neg_box : Γ ⊢ ¬ ([α] ¬ φ) := Deduction.modusPonens h₁ h_to_neg_box
  have h_conj : Γ ⊢ (([α] ¬ φ) → ((¬ ([α] ¬ φ)) → (([α] ¬ φ) ∧  ¬ ([α] ¬ φ)))) := by
    apply Deduction.axiom'
    apply Axiom.conjIntro
  have h_step₁ : Γ ⊢ ((¬ ([α] ¬ φ)) → (([α] ¬ φ) ∧  ¬ ([α] ¬ φ))) :=
    Deduction.modusPonens h₂ h_conj
  have h_step₂ : Γ ⊢ (([α] ¬ φ) ∧  ¬ ([α] ¬ φ)) :=
    Deduction.modusPonens h_neg_box h_step₁
  have h_contra : Γ ⊢ (([α] ¬ φ) ∧  ¬ ([α] ¬ φ)) → ⊥' :=
    Deduction.axiom' (Axiom.contradiction _)
  apply Deduction.modusPonens h_step₂ h_contra

lemma neg_diamond_to_box_neg (α : Program) (φ : Formula) :
    ⊢ ((¬ (⟨α⟩ φ)) →
    ([α] ¬ φ)) := by
  simp [box]
  exact contrapositive (diamond_monotonicity (double_neg_elim φ))

lemma box_of_derivation : ∀ {Γ : Set Formula} {α : Program} {Δ : Set Formula} {φ : Formula},
    (Δ ⊢ φ) →
    (∀ ψ ∈ Δ, ([α] ψ) ∈ Γ) →
    Γ ⊢ ([α] φ) := by
  intros Γ α Δ φ h_deriv h_box
  induction h_deriv with
  | @premise Ω ψ h_mem =>
      exact Deduction.premise (h_box ψ h_mem)
  | @axiom' Γ.val ψ h_ax =>
      exact weakening (Set.empty_subset _) (Deduction.necessitation (Deduction.axiom' h_ax))
  | @modusPonens Ω ψ χ h₁ h₂ ih₁ ih₂ =>
      have h_K : Γ ⊢ ([α] ψ → χ) → ([α] ψ) → ([α] χ) :=
        Deduction.axiom' (Axiom.modalK α ψ χ)
      exact Deduction.modusPonens (ih₁ h_box)
        (Deduction.modusPonens (ih₂ h_box) h_K)
  | @necessitation Ω β ψ h_empty ih =>
      exact weakening
        (Set.empty_subset _)
        (Deduction.necessitation (Deduction.necessitation h_empty))

----------------------------------------------------------------------------------------------------
-- Connective Lemmas
----------------------------------------------------------------------------------------------------

def list_conjunction : List Formula → Formula
  | [] => ⊤'
  | φ :: rest => φ ∧ (list_conjunction rest)

lemma list_conjunction_elim : ∀ {φ : Formula} {L : List Formula},
    (φ ∈ L) →
    ∅ ⊢ list_conjunction L → φ := by
  intros φ L h_in
  induction L with
  | nil =>
      by_contra
      exact (List.not_mem_nil h_in)
  | cons ψ tail ih =>
      have h_either : (φ = ψ) ∨ (φ ∈ tail) := List.mem_cons.mp h_in
      cases h_either with
      | inl h_eq =>
          subst h_eq
          exact Deduction.axiom' (Axiom.conjElimL φ (list_conjunction tail))
      | inr h_in' =>
          have h_empty_deriv : ∅ ⊢ list_conjunction tail → φ := ih h_in'
          exact
            impl_chain (Deduction.axiom' (Axiom.conjElimR ψ (list_conjunction tail))) h_empty_deriv

def list_disjunction : List Formula → Formula
  | [] => ⊥'
  | φ :: rest => φ ∨ list_disjunction rest

lemma neg_list_to_disj : ∀ {L : List Formula} {Δ : Set Formula},
    (Δ ∪ ↑(L.map Formula.neg).toFinset ⊢ ⊥') →
    (Δ ⊢ list_disjunction L) := by
  intro L
  induction L with
  | nil =>
      intro Δ h
      simp [list_disjunction, List.map, List.toFinset] at *
      exact h
  | cons φ rest ih =>
      intro Δ h
      simp only [list_disjunction]
      have h' : (Δ ∪ {¬ φ}) ∪ ↑(rest.map Formula.neg).toFinset ⊢ ⊥' := by
        apply weakening _ h
        intro x hx
        simp only [Set.mem_union, Finset.mem_coe, List.toFinset_cons, Finset.mem_insert,
          List.mem_toFinset, List.mem_map] at hx ⊢
        aesop
      have h_rest : Δ ∪ {¬ φ} ⊢ list_disjunction rest := ih h'
      exact disj_from_neg_imp h_rest

lemma list_disjunction_box_imp : ∀ {α : Program} (L : List Formula),
    ⊢ list_disjunction (L.map (box α)) →
    ([α] (list_disjunction L)) := by
  intro α L
  induction L with
  | nil =>
      simp only [list_disjunction, List.map]
      exact false_impl
  | cons φ rest ih =>
      simp only [list_disjunction, List.map]
      apply disj_elim
      · exact box_monotonicity disj_intro_left
      · exact impl_chain ih (box_monotonicity disj_intro_right)

----------------------------------------------------------------------------------------------------
--- Axiom 8
----------------------------------------------------------------------------------------------------

/- Axiom 8 of the paper, `⟨s₁ ; r₁⟩ φ → [s₁ ; r₁] φ` and its `s₂ ; r₂` twin, is not an axiom here:
   `unicity_derivable` and `unicity₂_derivable` derive it, together with the converse.
-/

lemma box_conj_dist {α : Program} {φ ψ : Formula} :
    ⊢ ([α] φ) → (([α] ψ) → ([α] (φ ∧ ψ))) := by
  have h_conj : ⊢ φ → (ψ → (φ ∧ ψ)) := Deduction.axiom' (Axiom.conjIntro φ ψ)
  have h_nec : ⊢ [α] (φ → (ψ → (φ ∧ ψ))) := Deduction.necessitation h_conj
  have h_step1 : ⊢ ([α] φ) → ([α] (ψ → (φ ∧ ψ))) :=
    Deduction.modusPonens
      h_nec
      (Deduction.axiom' (Axiom.modalK α φ (ψ → (φ ∧ ψ))))
  apply deduction_theorem
  have h_box_φ : (∅ : Set Formula) ∪ {[α] φ} ⊢ [α] φ :=
    Deduction.premise (Set.mem_union_right _ rfl)
  have h_mid : (∅ : Set Formula) ∪ {[α] φ} ⊢ [α] (ψ → (φ ∧ ψ)) :=
    Deduction.modusPonens h_box_φ (weakening (Set.empty_subset _) h_step1)
  exact
    Deduction.modusPonens
      h_mid
      (weakening (Set.empty_subset _) (Deduction.axiom' (Axiom.modalK α ψ (φ ∧ ψ))))

lemma box_bot_to_box_neg_top {α : Program} :
    ⊢ ([α] ⊥') → ([α] ¬ ⊤') := by
  have h_K : ⊢ (⊥' : Formula) → (⊤' → ⊥') := Deduction.axiom' (Axiom.axiomK ⊥' ⊤')
  have h_ni : ⊢ ((⊤' : Formula) → ⊥') → ¬ ⊤' := Deduction.axiom' (Axiom.negIntro ⊤')
  exact box_monotonicity (impl_chain h_K h_ni)

lemma modalComposition_diamond (α β : Program) (ψ : Formula) :
    ⊢ (⟨α ; β⟩ ψ) → (⟨α⟩ (⟨β⟩ ψ)) := by
  apply deduction_theorem
  have h_in : (∅ : Set Formula) ∪ {⟨α ; β⟩ ψ} ⊢ ⟨α ; β⟩ ψ :=
    Deduction.premise (Set.mem_union_right _ rfl)
  have h_dual_comp : (∅ : Set Formula) ∪ {⟨α ; β⟩ ψ} ⊢ (⟨α ; β⟩ ψ) ↔ ¬ ([α ; β] ¬ ψ) :=
    Deduction.axiom' (Axiom.duality (α ; β) ψ)
  have h_neg_box_comp : (∅ : Set Formula) ∪ {⟨α ; β⟩ ψ} ⊢ ¬ ([α ; β] ¬ ψ) :=
    Deduction.modusPonens h_in (iff_mp h_dual_comp)
  have h_mc : (∅ : Set Formula) ∪ {⟨α ; β⟩ ψ} ⊢ ([α ; β] (¬ ψ)) ↔ ([α] ([β] (¬ ψ))) :=
    Deduction.axiom' (Axiom.modalComposition α β (¬ ψ))
  have h_neg_nested : (∅ : Set Formula) ∪ {⟨α ; β⟩ ψ} ⊢ ¬ ([α] ([β] (¬ ψ))) :=
    Deduction.modusPonens h_neg_box_comp (contrapositive (iff_mpr h_mc))
  have h_dual_β : ⊢ (⟨β⟩ ψ) ↔ ¬ ([β] ¬ ψ) := Deduction.axiom' (Axiom.duality β ψ)
  have h_neg_dia_to_box : ⊢ (¬ (⟨β⟩ ψ)) → ([β] ¬ ψ) :=
    impl_chain (contrapositive (iff_mpr h_dual_β)) (double_neg_elim ([β] ¬ ψ))
  have h_box_mono₂ : ⊢ ([α] ¬ (⟨β⟩ ψ)) → ([α] ([β] ¬ ψ)) := box_monotonicity h_neg_dia_to_box
  have h_contra_box_mono₂ : ⊢ (¬ ([α] ([β] ¬ ψ))) → ¬ ([α] ¬ (⟨β⟩ ψ)) :=
    contrapositive h_box_mono₂
  have h_neg_box_neg_dia : (∅ : Set Formula) ∪ {⟨α ; β⟩ ψ} ⊢ ¬ ([α] ¬ (⟨β⟩ ψ)) :=
    Deduction.modusPonens
      h_neg_nested
      (weakening (Set.empty_subset _) h_contra_box_mono₂)
  have h_dual_α : (∅ : Set Formula) ∪ {⟨α ; β⟩ ψ} ⊢ (⟨α⟩ (⟨β⟩ ψ)) ↔ ¬ ([α] ¬ (⟨β⟩ ψ)) :=
    Deduction.axiom' (Axiom.duality α (⟨β⟩ ψ))
  exact Deduction.modusPonens h_neg_box_neg_dia (iff_mpr h_dual_α)

lemma diamond_to_modalComposition (α β : Program) (ψ : Formula) :
    ⊢ (⟨α⟩ (⟨β⟩ ψ)) → (⟨α ; β⟩ ψ) := by
  apply deduction_theorem
  have h_in : (∅ : Set Formula) ∪ {⟨α⟩ (⟨β⟩ ψ)} ⊢ ⟨α⟩ (⟨β⟩ ψ) :=
    Deduction.premise (Set.mem_union_right _ rfl)
  have h_dual_α : (∅ : Set Formula) ∪ {⟨α⟩ (⟨β⟩ ψ)} ⊢ (⟨α⟩ (⟨β⟩ ψ)) ↔ ¬ ([α] ¬ (⟨β⟩ ψ)) :=
    Deduction.axiom' (Axiom.duality α (⟨β⟩ ψ))
  have h_neg_box_neg_dia : (∅ : Set Formula) ∪ {⟨α⟩ (⟨β⟩ ψ)} ⊢ ¬ ([α] ¬ (⟨β⟩ ψ)) :=
    Deduction.modusPonens h_in (iff_mp h_dual_α)
  have h_dual_β : ⊢ (⟨β⟩ ψ) ↔ ¬ ([β] ¬ ψ) := Deduction.axiom' (Axiom.duality β ψ)
  have h_box_to_neg_dia : ⊢ ([β] ¬ ψ) → ¬ (⟨β⟩ ψ) :=
    impl_chain (double_neg_intro ([β] ¬ ψ)) (contrapositive (iff_mp h_dual_β))
  have h_box_mono : ⊢ ([α] ([β] ¬ ψ)) → ([α] ¬ (⟨β⟩ ψ)) := box_monotonicity h_box_to_neg_dia
  have h_contra_box_mono : ⊢ (¬ ([α] ¬ (⟨β⟩ ψ))) → ¬ ([α] ([β] ¬ ψ)) := contrapositive h_box_mono
  have h_neg_nested : (∅ : Set Formula) ∪ {⟨α⟩ (⟨β⟩ ψ)} ⊢ ¬ ([α] ([β] ¬ ψ)) :=
    Deduction.modusPonens h_neg_box_neg_dia
      (weakening (Set.empty_subset _) h_contra_box_mono)
  have h_mc : (∅ : Set Formula) ∪ {⟨α⟩ (⟨β⟩ ψ)} ⊢ ([α ; β] (¬ ψ)) ↔ ([α] ([β] (¬ ψ))) :=
    Deduction.axiom' (Axiom.modalComposition α β (¬ ψ))
  have h_neg_comp : (∅ : Set Formula) ∪ {⟨α⟩ (⟨β⟩ ψ)} ⊢ ¬ ([α ; β] (¬ ψ)) :=
    Deduction.modusPonens h_neg_nested (contrapositive (iff_mp h_mc))
  have h_dual_comp : (∅ : Set Formula) ∪ {⟨α⟩ (⟨β⟩ ψ)} ⊢ (⟨α ; β⟩ ψ) ↔ ¬ ([α ; β] ¬ ψ) :=
    Deduction.axiom' (Axiom.duality (α ; β) ψ)
  exact Deduction.modusPonens h_neg_comp (iff_mpr h_dual_comp)

lemma box_serial_to_diamond {α : Program} (φ : Formula) :
    ⊢ (⟨α⟩ ⊤') → (([α] φ) → (⟨α⟩ φ)) := by
  apply deduction_theorem
  apply deduction_theorem
  apply Deduction.modusPonens
  · apply deduction_theorem
    have h_neg_dia : ((∅ ∪ {⟨α⟩ ⊤'}) ∪ {[α] φ}) ∪ {¬ (⟨α⟩ φ)} ⊢ ¬ (⟨α⟩ φ) :=
      Deduction.premise (Set.mem_union_right _ rfl)
    have h_dual : ((∅ ∪ {⟨α⟩ ⊤'}) ∪ {[α] φ}) ∪ {¬ (⟨α⟩ φ)} ⊢ (⟨α⟩ φ) ↔ ¬ ([α] ¬ φ) :=
      Deduction.axiom' (Axiom.duality α φ)
    have h_dn : ((∅ ∪ {⟨α⟩ ⊤'}) ∪ {[α] φ}) ∪ {¬ (⟨α⟩ φ)} ⊢ ¬ ¬ ([α] ¬ φ) :=
      Deduction.modusPonens h_neg_dia (contrapositive (iff_mpr h_dual))
    have h_box_neg : ((∅ ∪ {⟨α⟩ ⊤'}) ∪ {[α] φ}) ∪ {¬ (⟨α⟩ φ)} ⊢ [α] ¬ φ :=
      Deduction.modusPonens
        h_dn
        (weakening (Set.empty_subset _) (double_neg_elim ([α] ¬ φ)))
    have h_box_φ : ((∅ ∪ {⟨α⟩ ⊤'}) ∪ {[α] φ}) ∪ {¬ (⟨α⟩ φ)} ⊢ [α] φ :=
      Deduction.premise (Set.mem_union_left _ (Set.mem_union_right _ rfl))
    have h_box_conj : ((∅ ∪ {⟨α⟩ ⊤'}) ∪ {[α] φ}) ∪ {¬ (⟨α⟩ φ)} ⊢ [α] (φ ∧ ¬ φ) :=
      Deduction.modusPonens
        h_box_neg
        (Deduction.modusPonens
          h_box_φ
          (weakening (Set.empty_subset _) box_conj_dist))
    have h_box_bot : ((∅ ∪ {⟨α⟩ ⊤'}) ∪ {[α] φ}) ∪ {¬ (⟨α⟩ φ)} ⊢ [α] ⊥' :=
      Deduction.modusPonens
        h_box_conj
        (weakening (Set.empty_subset _)
          (box_monotonicity (Deduction.axiom' (Axiom.contradiction φ))))
    have h_dia_top : ((∅ ∪ {⟨α⟩ ⊤'}) ∪ {[α] φ}) ∪ {¬ (⟨α⟩ φ)} ⊢ ⟨α⟩ ⊤' :=
      Deduction.premise (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ rfl)))
    have h_neg_box_neg_top : ((∅ ∪ {⟨α⟩ ⊤'}) ∪ {[α] φ}) ∪ {¬ (⟨α⟩ φ)} ⊢ ¬ ([α] ¬ ⊤') :=
      Deduction.modusPonens
        h_dia_top
        (iff_mp (Deduction.axiom' (Axiom.duality α ⊤')))
    have h_box_neg_top : ((∅ ∪ {⟨α⟩ ⊤'}) ∪ {[α] φ}) ∪ {¬ (⟨α⟩ φ)} ⊢ [α] ¬ ⊤' :=
      Deduction.modusPonens
        h_box_bot
        (weakening (Set.empty_subset _) box_bot_to_box_neg_top)
    exact
      Deduction.modusPonens
        (Deduction.modusPonens
          h_neg_box_neg_top
          (Deduction.modusPonens
            h_box_neg_top
            (Deduction.axiom' (Axiom.conjIntro ([α] ¬ ⊤') (¬ ([α] ¬ ⊤'))))))
        (Deduction.axiom' (Axiom.contradiction ([α] ¬ ⊤')))
  · exact Deduction.axiom' (Axiom.classicalReductio (⟨α⟩ φ))

lemma diamond_s₁_r₂ :
    ⊢ (⟨s₁ ; r₂⟩ ⊤') := by
  have h_sri : ⊢ ([s₁ ; r₂] ⊥') → ⊥' := Deduction.axiom' (Axiom.storeRestoreId ⊥')
  have h_contra : ⊢ (¬ ⊥') → ¬ ([s₁ ; r₂] ⊥') := contrapositive h_sri
  have h_neg_box_bot : ⊢ ¬ ([s₁ ; r₂] ⊥') := Deduction.modusPonens top_derivable h_contra
  have h_box_mono : ⊢ ([s₁ ; r₂] ¬ ⊤') → ([s₁ ; r₂] ⊥') := box_monotonicity (double_neg_elim ⊥')
  have h_neg_box_neg_top : ⊢ ¬ ([s₁ ; r₂] ¬ ⊤') :=
    Deduction.modusPonens h_neg_box_bot (contrapositive h_box_mono)
  exact
    Deduction.modusPonens
      h_neg_box_neg_top
      (iff_mpr (Deduction.axiom' (Axiom.duality (s₁ ; r₂) ⊤')))

lemma diamond_s₁_r₁ :
    ⊢ (⟨s₁ ; r₁⟩ ⊤') := by
  have h_step1 : ⊢ ⟨s₁⟩ (⟨r₂⟩ ⊤') :=
    Deduction.modusPonens diamond_s₁_r₂ (modalComposition_diamond s₁ r₂ ⊤')
  have h_r₂_to_r₁ : ⊢ (⟨r₂⟩ ⊤') → (⟨r₁⟩ ⊤') := iff_mpr (Deduction.axiom' Axiom.sameDomain)
  have h_step2 : ⊢ ⟨s₁⟩ (⟨r₁⟩ ⊤') :=
    Deduction.modusPonens h_step1 (diamond_monotonicity h_r₂_to_r₁)
  exact Deduction.modusPonens h_step2 (diamond_to_modalComposition s₁ r₁ ⊤')

lemma diamond_s₂ :
    ⊢ (⟨s₂⟩ ⊤') := by
  have h₁ : ⊢ ⟨s₁⟩ (⟨r₂⟩ ⊤') :=
    Deduction.modusPonens diamond_s₁_r₂ (modalComposition_diamond s₁ r₂ ⊤')
  have h_top : ⊢ (⟨r₂⟩ ⊤') → ⊤' :=
    Deduction.modusPonens top_derivable (Deduction.axiom' (Axiom.axiomK ⊤' (⟨r₂⟩ ⊤')))
  have h₂ : ⊢ ⟨s₁⟩ ⊤' := Deduction.modusPonens h₁ (diamond_monotonicity h_top)
  exact Deduction.modusPonens h₂ (iff_mp (Deduction.axiom' Axiom.sameDomain₂))

lemma diamond_s₂_r₂ :
    ⊢ (⟨s₂ ; r₂⟩ ⊤') := by
  have h_box : ⊢ [s₂] (⟨r₂⟩ ⊤') :=
    Deduction.modusPonens top_derivable (Deduction.axiom' (Axiom.temporalForward₂ ⊤'))
  have h_dia : ⊢ ⟨s₂⟩ (⟨r₂⟩ ⊤') :=
    Deduction.modusPonens h_box (Deduction.modusPonens diamond_s₂ (box_serial_to_diamond _))
  exact Deduction.modusPonens h_dia (diamond_to_modalComposition s₂ r₂ ⊤')

lemma box_s₁_r₁ (φ : Formula) :
    ⊢ φ → ([s₁ ; r₁] φ) := by
  have h_tf : ⊢ φ → ([s₁] (⟨r₁⟩ φ)) := Deduction.axiom' (Axiom.temporalForward φ)
  have h_fR₁ : ⊢ (⟨r₁⟩ φ) → ([r₁] φ) := Deduction.axiom' (Axiom.functionalR₁ φ)
  have h_step : ⊢ ([s₁] (⟨r₁⟩ φ)) → ([s₁] ([r₁] φ)) :=
    Deduction.modusPonens
      (Deduction.necessitation h_fR₁)
      (Deduction.axiom' (Axiom.modalK s₁ (⟨r₁⟩ φ) ([r₁] φ)))
  exact impl_chain (impl_chain h_tf h_step)
    (iff_mpr (Deduction.axiom' (Axiom.modalComposition s₁ r₁ φ)))

lemma box_s₂_r₂ (φ : Formula) :
    ⊢ φ → ([s₂ ; r₂] φ) := by
  have h_tf : ⊢ φ → ([s₂] (⟨r₂⟩ φ)) := Deduction.axiom' (Axiom.temporalForward₂ φ)
  have h_fR₂ : ⊢ (⟨r₂⟩ φ) → ([r₂] φ) := Deduction.axiom' (Axiom.functionalR₂ φ)
  have h_step : ⊢ ([s₂] (⟨r₂⟩ φ)) → ([s₂] ([r₂] φ)) :=
    Deduction.modusPonens
      (Deduction.necessitation h_fR₂)
      (Deduction.axiom' (Axiom.modalK s₂ (⟨r₂⟩ φ) ([r₂] φ)))
  exact impl_chain (impl_chain h_tf h_step)
    (iff_mpr (Deduction.axiom' (Axiom.modalComposition s₂ r₂ φ)))

lemma of_diamond_s₁_r₁ (φ : Formula) :
    ⊢ (⟨s₁ ; r₁⟩ φ) → φ := by
  have h_contra : ⊢ (¬ ([s₁ ; r₁] ¬ φ)) → (¬ ¬ φ) := contrapositive (box_s₁_r₁ (¬ φ))
  have h_to_neg : ⊢ (⟨s₁ ; r₁⟩ φ) → ¬ ([s₁ ; r₁] ¬ φ) :=
    iff_mp (Deduction.axiom' (Axiom.duality (s₁ ; r₁) φ))
  exact impl_chain (impl_chain h_to_neg h_contra) (double_neg_elim φ)

lemma of_diamond_s₂_r₂ (φ : Formula) :
    ⊢ (⟨s₂ ; r₂⟩ φ) → φ := by
  have h_contra : ⊢ (¬ ([s₂ ; r₂] ¬ φ)) → (¬ ¬ φ) := contrapositive (box_s₂_r₂ (¬ φ))
  have h_to_neg : ⊢ (⟨s₂ ; r₂⟩ φ) → ¬ ([s₂ ; r₂] ¬ φ) :=
    iff_mp (Deduction.axiom' (Axiom.duality (s₂ ; r₂) φ))
  exact impl_chain (impl_chain h_to_neg h_contra) (double_neg_elim φ)

theorem unicity_derivable (φ : Formula) :
    ⊢ ((⟨s₁ ; r₁⟩ φ) ↔ ([s₁ ; r₁] φ)) :=
  Deduction.modusPonens
    (Deduction.modusPonens diamond_s₁_r₁ (box_serial_to_diamond φ))
    (Deduction.modusPonens
      (impl_chain (of_diamond_s₁_r₁ φ) (box_s₁_r₁ φ))
      (Deduction.axiom' (Axiom.conjIntro ((⟨s₁ ; r₁⟩ φ) → ([s₁ ; r₁] φ))
                                         (([s₁ ; r₁] φ) → (⟨s₁ ; r₁⟩ φ)))))

theorem unicity₂_derivable (φ : Formula) :
    ⊢ ((⟨s₂ ; r₂⟩ φ) ↔ ([s₂ ; r₂] φ)) :=
  Deduction.modusPonens
    (Deduction.modusPonens diamond_s₂_r₂ (box_serial_to_diamond φ))
    (Deduction.modusPonens
      (impl_chain (of_diamond_s₂_r₂ φ) (box_s₂_r₂ φ))
      (Deduction.axiom' (Axiom.conjIntro ((⟨s₂ ; r₂⟩ φ) → ([s₂ ; r₂] φ))
                                         (([s₂ ; r₂] φ) → (⟨s₂ ; r₂⟩ φ)))))
