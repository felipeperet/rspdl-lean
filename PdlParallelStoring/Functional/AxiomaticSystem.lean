import Mathlib.Data.Set.Finite.Basic

import PdlParallelStoring.Syntax

open Classical Program

/-!
# Axiomatic System for RSPDL₀ (Benevides et al., 2011)

The original axiom system from Benevides et al., without `equivSubsume` (Axiom 12).
Used in `Functional.Incompleteness.lean` to show that Axiom 12 is valid but not derivable.

The `unicity` and `unicity₂` axioms (`⟨s₁ ; r₁⟩ φ ↔ [s₁ ; r₁] φ` and
`⟨s₂ ; r₂⟩ φ ↔ [s₂ ; r₂] φ`) are their Axiom 8, which the paper states only as `→`.
The end of this module derives the `s₁ ; r₁` case without using `unicity`.
-/

inductive Axiom' : Formula → Prop where
  | axiomI φ : Axiom' (φ → φ)
  | axiomK φ ψ : Axiom' (φ → (ψ → φ))
  | axiomS φ ψ χ : Axiom' ((φ → (ψ → χ)) → ((φ → ψ) → (φ → χ)))
  | conjIntro φ ψ : Axiom' (φ → (ψ → (φ ∧ ψ)))
  | conjElimL φ ψ : Axiom' ((φ ∧ ψ) → φ)
  | conjElimR φ ψ : Axiom' ((φ ∧ ψ) → ψ)
  | contradiction φ : Axiom' ((φ ∧ (¬ φ)) → ⊥')
  | negIntro φ : Axiom' ((φ → ⊥') → ¬ φ)
  | negElim φ : Axiom' ((¬ φ) → (φ → ⊥'))
  | classicalReductio φ : Axiom' (((¬ φ) → ⊥') → φ)
  | duality α φ : Axiom' ((⟨α⟩ φ) ↔ ¬ ([α] ¬ φ))
  | modalK α φ₁ φ₂ : Axiom' (([α] (φ₁ → φ₂)) → (([α] φ₁) → ([α] φ₂)))
  | modalComposition α β φ : Axiom' (([α ; β] φ) ↔ ([α] [β] φ))
  | modalChoice α β φ : Axiom' (([α ∪ β] φ) ↔ (([α] φ) ∧ ([β] φ)))
  | functionalR₁ φ : Axiom' ((⟨r₁⟩ φ) → ([r₁] φ))
  | functionalR₂ φ : Axiom' ((⟨r₂⟩ φ) → ([r₂] φ))
  | temporalForward φ : Axiom' (φ → ([s₁] ⟨r₁⟩ φ))
  | temporalBackward φ : Axiom' (φ → ([r₁] ⟨s₁⟩ φ))
  | temporalForward₂ φ : Axiom' (φ → ([s₂] ⟨r₂⟩ φ))
  | temporalBackward₂ φ : Axiom' (φ → ([r₂] ⟨s₂⟩ φ))
  | sameDomain : Axiom' ((⟨r₁⟩ ⊤') ↔ (⟨r₂⟩ ⊤'))
  | sameDomain₂ : Axiom' ((⟨s₁⟩ ⊤') ↔ (⟨s₂⟩ ⊤'))
  | unicity φ : Axiom' ((⟨s₁ ; r₁⟩ φ) ↔ ([s₁ ; r₁] φ))
  | unicity₂ φ : Axiom' ((⟨s₂ ; r₂⟩ φ) ↔ ([s₂ ; r₂] φ))
  | storeRestoreId φ : Axiom' (([s₁ ; r₂] φ) → φ)
  | storeRestoreDiamond φ : Axiom' (φ → ([s₁ ; r₂] ⟨s₁ ; r₂⟩ φ))
  | storeRestoreIterate φ : Axiom' (([s₁ ; r₂] φ) → ([s₁ ; r₂] [s₁ ; r₂] φ))

inductive Deduction' : Set Formula → Formula → Prop where
  | premise : ∀ {Γ : Set Formula} {φ : Formula},
      (φ ∈ Γ) → Deduction' Γ φ
  | axiom' {Γ : Set Formula} {φ : Formula} :
      Axiom' φ → Deduction' Γ φ
  | modusPonens : ∀ {Γ : Set Formula} {φ ψ : Formula},
      Deduction' Γ φ → Deduction' Γ (φ → ψ) → Deduction' Γ ψ
  | necessitation : ∀ {Γ : Set Formula} {α : Program} {φ : Formula},
      Deduction' ∅ φ → Deduction' Γ ([α] φ)

notation:40 Γ " ⊢' " φ => Deduction' Γ φ
notation:40 "⊢' " φ => ∅ ⊢' φ

----------------------------------------------------------------------------------------------------
-- Structural Properties
----------------------------------------------------------------------------------------------------

lemma weakening' : ∀ {Γ Δ : Set Formula} {φ : Formula},
    (Γ ⊆ Δ) →
    (Γ ⊢' φ) →
    Δ ⊢' φ := by
  intros _ _ _ h_sub h_deriv
  induction h_deriv with
  | premise h_mem =>
      apply Deduction'.premise
      exact h_sub h_mem
  | axiom' h_ax =>
      apply Deduction'.axiom'
      exact h_ax
  | modusPonens _ _ ih_phi ih_imp =>
      apply Deduction'.modusPonens
      · exact ih_phi h_sub
      · exact ih_imp h_sub
  | necessitation h_empty _ =>
      apply Deduction'.necessitation
      exact h_empty

lemma deduction_theorem_general' :
    ∀ {Δ : Set Formula} {ψ : Formula}, (Δ ⊢' ψ) →
    ∀ {Γ : Set Formula} {φ : Formula}, (Δ = Γ ∪ {φ}) →
    (Γ ⊢' (φ → ψ)) := by
  intros _ _ h Γ φ h_eq
  induction h with
  | @premise _ χ h_in =>
      rewrite [h_eq] at h_in
      cases h_in with
      | inl h_in₁ =>
          have h_deriv : Γ ⊢' χ := Deduction'.premise h_in₁
          have h_weak : Γ ⊢' (χ → (φ → χ)) := by
            apply Deduction'.axiom'
            apply Axiom'.axiomK
          exact Deduction'.modusPonens h_deriv h_weak
      | inr h_in₂ =>
          rewrite [Set.mem_singleton_iff] at h_in₂
          rewrite [h_in₂]
          apply Deduction'.axiom'
          apply Axiom'.axiomI
  | @axiom' _ χ ax =>
      have h_deriv : Γ ⊢' χ := Deduction'.axiom' ax
      have h_step : Γ ⊢' (χ → (φ → χ)) := by
        apply Deduction'.axiom'
        apply Axiom'.axiomK
      exact Deduction'.modusPonens h_deriv h_step
  | @modusPonens _ χ₁ χ₂ _ _ ih₁ ih₂ =>
      subst h_eq
      simp only [forall_const] at ih₁ ih₂
      have h_comp : Γ ⊢' ((φ → χ₁ → χ₂) → ((φ → χ₁) → (φ → χ₂))) := by
        apply Deduction'.axiom'
        apply Axiom'.axiomS
      have h_step : Γ ⊢' ((φ → χ₁) → (φ → χ₂)) :=
        Deduction'.modusPonens ih₂ h_comp
      exact Deduction'.modusPonens ih₁ h_step
  | @necessitation _ α χ h_empty_deriv ih =>
      subst h_eq
      simp only [forall_const] at ih
      have h_nec : Γ ⊢' [α] χ := by
        apply Deduction'.necessitation
        exact h_empty_deriv
      have h_weak : Γ ⊢' (([α] χ) → (φ → ([α] χ))) := by
        apply Deduction'.axiom'
        apply Axiom'.axiomK
      exact Deduction'.modusPonens h_nec h_weak

theorem deduction_theorem' : ∀ {Γ : Set Formula} {φ ψ : Formula},
    (Γ ∪ {φ} ⊢' ψ) →
    (Γ ⊢' (φ → ψ)) := by
  intros _ _ _ h_union_deriv
  exact deduction_theorem_general' h_union_deriv rfl

----------------------------------------------------------------------------------------------------
-- Propositional Logic Lemmas
----------------------------------------------------------------------------------------------------

lemma top_derivable' :
    ⊢' ⊤' := by
  show ⊢' ¬ ⊥'
  apply
    Deduction'.modusPonens
      (Deduction'.axiom' (Axiom'.axiomI ⊥'))
      (Deduction'.axiom' (Axiom'.negIntro ⊥'))

lemma iff_mp' {Γ : Set Formula} {φ ψ : Formula} :
    (Γ ⊢' (φ ↔ ψ)) →
    (Γ ⊢' (φ → ψ)) := by
  intro h
  exact Deduction'.modusPonens h
    (Deduction'.axiom' (Axiom'.conjElimL (φ → ψ) (ψ → φ)))

lemma iff_mpr' {Γ : Set Formula} {φ ψ : Formula} :
    (Γ ⊢' (φ ↔ ψ)) →
    (Γ ⊢' (ψ → φ)) := by
  intro h
  exact Deduction'.modusPonens h
    (Deduction'.axiom' (Axiom'.conjElimR (φ → ψ) (ψ → φ)))

lemma double_neg_elim' (φ : Formula) :
    ⊢' (((¬ (¬ φ)) → φ)) := by
  apply deduction_theorem'
  apply Deduction'.modusPonens
  · apply deduction_theorem'
    apply Deduction'.modusPonens
    · apply Deduction'.modusPonens
      · apply @Deduction'.premise ((∅ ∪ {¬ ¬ φ}) ∪ {¬ φ}) (¬ ¬ φ) (by simp)
      · apply Deduction'.modusPonens
        · exact @Deduction'.premise ((∅ ∪ {¬ ¬ φ}) ∪ {¬ φ}) (¬ φ) (by simp)
        · apply Deduction'.axiom'
          exact Axiom'.conjIntro (¬ φ) (¬ ¬ φ)
    · apply Deduction'.axiom'
      exact Axiom'.contradiction (¬ φ)
  · apply Deduction'.axiom'
    exact Axiom'.classicalReductio φ

lemma double_neg_intro' (φ : Formula) :
    ⊢' (φ → ¬ ¬ φ) := by
  apply deduction_theorem'
  apply Deduction'.modusPonens
  · apply deduction_theorem'
    have h_φ : (∅ ∪ {φ}) ∪ {¬ φ} ⊢' φ :=
      @Deduction'.premise ((∅ ∪ {φ}) ∪ {¬ φ}) φ (by simp)
    have h_neg_φ : (∅ ∪ {φ}) ∪ {¬ φ} ⊢' ¬ φ :=
      @Deduction'.premise ((∅ ∪ {φ}) ∪ {¬ φ}) (¬ φ) (by simp)
    have h_step : (∅ ∪ {φ}) ∪ {¬ φ} ⊢' (¬ φ) → (φ ∧ ¬ φ) :=
      Deduction'.modusPonens h_φ
        (Deduction'.axiom' (Axiom'.conjIntro φ (¬ φ)))
    have h_conj : (∅ ∪ {φ}) ∪ {¬ φ} ⊢' (φ ∧ ¬ φ) :=
      Deduction'.modusPonens h_neg_φ h_step
    exact Deduction'.modusPonens h_conj
      (Deduction'.axiom' (Axiom'.contradiction φ))
  · apply Deduction'.axiom'
    exact Axiom'.negIntro (¬ φ)

lemma contrapositive' {Γ : Set Formula} {φ ψ : Formula} :
    (Γ ⊢' (φ → ψ)) →
    (Γ ⊢' (( ¬ ψ) → (¬ φ))) := by
  intro h_deriv
  apply deduction_theorem'
  show Γ ∪ {¬ ψ} ⊢' ¬ φ
  apply Deduction'.modusPonens
  · apply deduction_theorem'
    show (Γ ∪ {¬ ψ}) ∪ {¬ ¬ φ} ⊢' ⊥'
    have h_φ : (Γ ∪ {¬ ψ}) ∪ {¬ ¬ φ} ⊢' φ := by
      apply Deduction'.modusPonens
      · exact Deduction'.premise
          (Set.mem_union_right (Γ ∪ {¬ ψ}) (Set.mem_singleton_iff.mpr rfl))
      · apply weakening' (show ∅ ⊆ (Γ ∪ {¬ ψ}) ∪ {¬ ¬ φ} by simp)
        exact double_neg_elim' φ
    have h_ψ : (Γ ∪ {¬ ψ}) ∪ {¬ ¬ φ} ⊢' ψ := by
      apply Deduction'.modusPonens
      · exact h_φ
      · apply weakening' (show Γ ⊆ (Γ ∪ {¬ ψ}) ∪ {¬ ¬ φ} from
          Set.subset_union_of_subset_left Set.subset_union_left _)
        exact h_deriv
    apply Deduction'.modusPonens
    · apply Deduction'.modusPonens
      · exact @Deduction'.premise ((Γ ∪ {¬ ψ}) ∪ {¬ ¬ φ}) (¬ ψ) (by simp)
      · apply Deduction'.modusPonens
        · exact h_ψ
        · apply Deduction'.axiom'
          apply Axiom'.conjIntro
    · apply Deduction'.axiom'
      apply Axiom'.contradiction
  · apply Deduction'.axiom'
    apply Axiom'.classicalReductio

lemma impl_chain' : ∀ {φ ψ χ : Formula},
    (⊢' φ → ψ) →
    (⊢' ψ → χ) →
    (⊢' φ → χ) := by
  intros _ _ _ h₁ h₂
  apply deduction_theorem'
  apply Deduction'.modusPonens
  · exact Deduction'.modusPonens
      (Deduction'.premise (Set.mem_union_right _ rfl))
      (weakening' (Set.empty_subset _) h₁)
  · exact weakening' (Set.empty_subset _) h₂

----------------------------------------------------------------------------------------------------
-- Modal Logic Lemmas
----------------------------------------------------------------------------------------------------

lemma diamond_monotonicity' : ∀ {α : Program} {φ ψ : Formula},
    (⊢' (φ → ψ)) →
    (⊢' ((⟨α⟩ φ) → (⟨α⟩ ψ))) := by
  intros α φ ψ h_deriv
  apply deduction_theorem'
  rewrite [Set.union_singleton, insert_empty_eq]
  have h_dual_φ : {⟨α⟩ φ} ⊢' (⟨α⟩ φ) ↔ ¬ ([α] ¬ φ) := Deduction'.axiom' (Axiom'.duality α φ)
  have h_to_box_φ : {⟨α⟩ φ} ⊢' ((⟨α⟩ φ) → ¬ ([α] ¬ φ)) := iff_mp' h_dual_φ
  have h_prem_φ : {⟨α⟩ φ} ⊢' (⟨α⟩ φ) := Deduction'.premise (Set.mem_singleton_iff.mpr rfl)
  have h_neg_box_φ : {⟨α⟩ φ} ⊢' ¬ ([α] ¬ φ) := Deduction'.modusPonens h_prem_φ h_to_box_φ
  have h_nec : {⟨α⟩ φ} ⊢' [α] ((¬ ψ) → ¬ φ) := Deduction'.necessitation (contrapositive' h_deriv)
  have h_modalK_ax : {⟨α⟩ φ} ⊢' ([α] ((¬ ψ) → ¬ φ)) → (([α] (¬ ψ)) → ([α] (¬ φ))) :=
    Deduction'.axiom' (Axiom'.modalK α (¬ ψ) (¬ φ))
  have h_modalK : {⟨α⟩ φ} ⊢' (([α] (¬ ψ)) → ([α] (¬ φ))) := Deduction'.modusPonens h_nec h_modalK_ax
  have h_neg_box_ψ : {⟨α⟩ φ} ⊢' ¬ ([α] ¬ ψ) :=
    Deduction'.modusPonens h_neg_box_φ (contrapositive' h_modalK)
  have h_dual_ψ : {⟨α⟩ φ} ⊢' (⟨α⟩ ψ) ↔ ¬ ([α] ¬ ψ) := Deduction'.axiom' (Axiom'.duality α ψ)
  have h_from_box_ψ : {⟨α⟩ φ} ⊢' ((¬ ([α] ¬ ψ)) → (⟨α⟩ ψ)) := iff_mpr' h_dual_ψ
  exact Deduction'.modusPonens h_neg_box_ψ h_from_box_ψ

lemma box_monotonicity' : ∀ {α : Program} {φ ψ : Formula},
    (⊢' (φ → ψ)) →
    (⊢' (([α] φ) → ([α] ψ))) :=
  λ h => contrapositive' (diamond_monotonicity' (contrapositive' h))

lemma box_conj_dist' {α : Program} {φ ψ : Formula} :
    ⊢' ([α] φ) → (([α] ψ) → ([α] (φ ∧ ψ))) := by
  have h_conj : ⊢' φ → (ψ → (φ ∧ ψ)) := Deduction'.axiom' (Axiom'.conjIntro φ ψ)
  have h_nec : ⊢' [α] (φ → (ψ → (φ ∧ ψ))) := Deduction'.necessitation h_conj
  have h_step1 : ⊢' ([α] φ) → ([α] (ψ → (φ ∧ ψ))) :=
    Deduction'.modusPonens
      h_nec
      (Deduction'.axiom' (Axiom'.modalK α φ (ψ → (φ ∧ ψ))))
  apply deduction_theorem'
  have h_box_φ : (∅ : Set Formula) ∪ {[α] φ} ⊢' [α] φ :=
    Deduction'.premise (Set.mem_union_right _ rfl)
  have h_mid : (∅ : Set Formula) ∪ {[α] φ} ⊢' [α] (ψ → (φ ∧ ψ)) :=
    Deduction'.modusPonens h_box_φ (weakening' (Set.empty_subset _) h_step1)
  exact
    Deduction'.modusPonens
      h_mid
      (weakening' (Set.empty_subset _) (Deduction'.axiom' (Axiom'.modalK α ψ (φ ∧ ψ))))

lemma box_bot_to_box_neg_top' {α : Program} :
    ⊢' ([α] ⊥') → ([α] ¬ ⊤') := by
  have h_bot_to_neg_top : ⊢' (⊥' : Formula) → ¬ ⊤' := by
    have h_K : ⊢' (⊥' : Formula) → (⊤' → ⊥') := Deduction'.axiom' (Axiom'.axiomK ⊥' ⊤')
    have h_ni : ⊢' ((⊤' : Formula) → ⊥') → ¬ ⊤' := Deduction'.axiom' (Axiom'.negIntro ⊤')
    exact impl_chain' h_K h_ni
  exact box_monotonicity' h_bot_to_neg_top

----------------------------------------------------------------------------------------------------
-- Part A: Determinism direction ⟨s₁;r₁⟩φ → [s₁;r₁]φ
----------------------------------------------------------------------------------------------------

lemma lemma_B_r₁ (φ : Formula) :
    ⊢' φ → ([s₁ ; r₁] φ) := by
  have h_tf : ⊢' φ → ([s₁] (⟨r₁⟩ φ)) := Deduction'.axiom' (Axiom'.temporalForward φ)
  have h_fR₁ : ⊢' (⟨r₁⟩ φ) → ([r₁] φ) := Deduction'.axiom' (Axiom'.functionalR₁ φ)
  have h_nec : ⊢' [s₁] ((⟨r₁⟩ φ) → ([r₁] φ)) := Deduction'.necessitation h_fR₁
  have h_step : ⊢' ([s₁] (⟨r₁⟩ φ)) → ([s₁] ([r₁] φ)) :=
    Deduction'.modusPonens h_nec (Deduction'.axiom' (Axiom'.modalK s₁ (⟨r₁⟩ φ) ([r₁] φ)))
  have h_to_nested : ⊢' φ → ([s₁] ([r₁] φ)) := impl_chain' h_tf h_step
  have h_nested_to_comp : ⊢' ([s₁] ([r₁] φ)) → ([s₁ ; r₁] φ) :=
    iff_mpr' (Deduction'.axiom' (Axiom'.modalComposition s₁ r₁ φ))
  exact impl_chain' h_to_nested h_nested_to_comp

lemma lemma_A_r₁ (φ : Formula) :
    ⊢' (⟨s₁ ; r₁⟩ φ) → φ := by
  have h_B : ⊢' (¬ φ) → ([s₁ ; r₁] ¬ φ) := lemma_B_r₁ (¬ φ)
  have h_contra : ⊢' (¬ ([s₁ ; r₁] ¬ φ)) → (¬ ¬ φ) := contrapositive' h_B
  have h_to_neg : ⊢' (⟨s₁ ; r₁⟩ φ) → ¬ ([s₁ ; r₁] ¬ φ) :=
    iff_mp' (Deduction'.axiom' (Axiom'.duality (s₁ ; r₁) φ))
  have h_to_dn : ⊢' (⟨s₁ ; r₁⟩ φ) → ¬ ¬ φ := impl_chain' h_to_neg h_contra
  exact impl_chain' h_to_dn (double_neg_elim' φ)

lemma unicity_forward_r₁ (φ : Formula) :
    ⊢' (⟨s₁ ; r₁⟩ φ) → ([s₁ ; r₁] φ) :=
  impl_chain' (lemma_A_r₁ φ) (lemma_B_r₁ φ)

----------------------------------------------------------------------------------------------------
-- Part B: Seriality direction [s₁;r₁]φ → ⟨s₁;r₁⟩φ
----------------------------------------------------------------------------------------------------

lemma modalComposition_diamond' (α β : Program) (ψ : Formula) :
    ⊢' (⟨α ; β⟩ ψ) → (⟨α⟩ (⟨β⟩ ψ)) := by
  apply deduction_theorem'
  have h_in : (∅ : Set Formula) ∪ {⟨α ; β⟩ ψ} ⊢' ⟨α ; β⟩ ψ :=
    Deduction'.premise (Set.mem_union_right _ rfl)
  have h_dual_comp : (∅ : Set Formula) ∪ {⟨α ; β⟩ ψ} ⊢' (⟨α ; β⟩ ψ) ↔ ¬ ([α ; β] ¬ ψ) :=
    Deduction'.axiom' (Axiom'.duality (α ; β) ψ)
  have h_neg_box_comp : (∅ : Set Formula) ∪ {⟨α ; β⟩ ψ} ⊢' ¬ ([α ; β] ¬ ψ) :=
    Deduction'.modusPonens h_in (iff_mp' h_dual_comp)
  have h_mc : (∅ : Set Formula) ∪ {⟨α ; β⟩ ψ} ⊢' ([α ; β] (¬ ψ)) ↔ ([α] ([β] (¬ ψ))) :=
    Deduction'.axiom' (Axiom'.modalComposition α β (¬ ψ))
  have h_neg_nested : (∅ : Set Formula) ∪ {⟨α ; β⟩ ψ} ⊢' ¬ ([α] ([β] (¬ ψ))) :=
    Deduction'.modusPonens h_neg_box_comp (contrapositive' (iff_mpr' h_mc))
  have h_dual_β : ⊢' (⟨β⟩ ψ) ↔ ¬ ([β] ¬ ψ) := Deduction'.axiom' (Axiom'.duality β ψ)
  have h_neg_dia_to_box : ⊢' (¬ (⟨β⟩ ψ)) → ([β] ¬ ψ) :=
    impl_chain' (contrapositive' (iff_mpr' h_dual_β)) (double_neg_elim' ([β] ¬ ψ))
  have h_box_mono₂ : ⊢' ([α] ¬ (⟨β⟩ ψ)) → ([α] ([β] ¬ ψ)) := box_monotonicity' h_neg_dia_to_box
  have h_contra_box_mono₂ : ⊢' (¬ ([α] ([β] ¬ ψ))) → ¬ ([α] ¬ (⟨β⟩ ψ)) :=
    contrapositive' h_box_mono₂
  have h_neg_box_neg_dia : (∅ : Set Formula) ∪ {⟨α ; β⟩ ψ} ⊢' ¬ ([α] ¬ (⟨β⟩ ψ)) :=
    Deduction'.modusPonens
      h_neg_nested
      (weakening' (Set.empty_subset _) h_contra_box_mono₂)
  have h_dual_α : (∅ : Set Formula) ∪ {⟨α ; β⟩ ψ} ⊢' (⟨α⟩ (⟨β⟩ ψ)) ↔ ¬ ([α] ¬ (⟨β⟩ ψ)) :=
    Deduction'.axiom' (Axiom'.duality α (⟨β⟩ ψ))
  exact Deduction'.modusPonens h_neg_box_neg_dia (iff_mpr' h_dual_α)

lemma diamond_to_modalComposition' (α β : Program) (ψ : Formula) :
    ⊢' (⟨α⟩ (⟨β⟩ ψ)) → (⟨α ; β⟩ ψ) := by
  apply deduction_theorem'
  have h_in : (∅ : Set Formula) ∪ {⟨α⟩ (⟨β⟩ ψ)} ⊢' ⟨α⟩ (⟨β⟩ ψ) :=
    Deduction'.premise (Set.mem_union_right _ rfl)
  have h_dual_α : (∅ : Set Formula) ∪ {⟨α⟩ (⟨β⟩ ψ)} ⊢' (⟨α⟩ (⟨β⟩ ψ)) ↔ ¬ ([α] ¬ (⟨β⟩ ψ)) :=
    Deduction'.axiom' (Axiom'.duality α (⟨β⟩ ψ))
  have h_neg_box_neg_dia : (∅ : Set Formula) ∪ {⟨α⟩ (⟨β⟩ ψ)} ⊢' ¬ ([α] ¬ (⟨β⟩ ψ)) :=
    Deduction'.modusPonens h_in (iff_mp' h_dual_α)
  have h_dual_β : ⊢' (⟨β⟩ ψ) ↔ ¬ ([β] ¬ ψ) := Deduction'.axiom' (Axiom'.duality β ψ)
  have h_box_to_neg_dia : ⊢' ([β] ¬ ψ) → ¬ (⟨β⟩ ψ) :=
    impl_chain' (double_neg_intro' ([β] ¬ ψ)) (contrapositive' (iff_mp' h_dual_β))
  have h_box_mono : ⊢' ([α] ([β] ¬ ψ)) → ([α] ¬ (⟨β⟩ ψ)) := box_monotonicity' h_box_to_neg_dia
  have h_contra_box_mono : ⊢' (¬ ([α] ¬ (⟨β⟩ ψ))) → ¬ ([α] ([β] ¬ ψ)) := contrapositive' h_box_mono
  have h_neg_nested : (∅ : Set Formula) ∪ {⟨α⟩ (⟨β⟩ ψ)} ⊢' ¬ ([α] ([β] ¬ ψ)) :=
    Deduction'.modusPonens h_neg_box_neg_dia
      (weakening' (Set.empty_subset _) h_contra_box_mono)
  have h_mc : (∅ : Set Formula) ∪ {⟨α⟩ (⟨β⟩ ψ)} ⊢' ([α ; β] (¬ ψ)) ↔ ([α] ([β] (¬ ψ))) :=
    Deduction'.axiom' (Axiom'.modalComposition α β (¬ ψ))
  have h_neg_comp : (∅ : Set Formula) ∪ {⟨α⟩ (⟨β⟩ ψ)} ⊢' ¬ ([α ; β] (¬ ψ)) :=
    Deduction'.modusPonens h_neg_nested (contrapositive' (iff_mp' h_mc))
  have h_dual_comp : (∅ : Set Formula) ∪ {⟨α⟩ (⟨β⟩ ψ)} ⊢' (⟨α ; β⟩ ψ) ↔ ¬ ([α ; β] ¬ ψ) :=
    Deduction'.axiom' (Axiom'.duality (α ; β) ψ)
  exact Deduction'.modusPonens h_neg_comp (iff_mpr' h_dual_comp)

lemma serial_s₁_r₂ :
    ⊢' (⟨s₁ ; r₂⟩ ⊤') := by
  have h_sri : ⊢' ([s₁ ; r₂] ⊥') → ⊥' := Deduction'.axiom' (Axiom'.storeRestoreId ⊥')
  have h_contra : ⊢' (¬ ⊥') → ¬ ([s₁ ; r₂] ⊥') := contrapositive' h_sri
  have h_neg_box_bot : ⊢' ¬ ([s₁ ; r₂] ⊥') := Deduction'.modusPonens top_derivable' h_contra
  have h_box_mono : ⊢' ([s₁ ; r₂] ¬ ⊤') → ([s₁ ; r₂] ⊥') := box_monotonicity' (double_neg_elim' ⊥')
  have h_neg_box_neg_top : ⊢' ¬ ([s₁ ; r₂] ¬ ⊤') :=
    Deduction'.modusPonens h_neg_box_bot (contrapositive' h_box_mono)
  exact
    Deduction'.modusPonens
      h_neg_box_neg_top
      (iff_mpr' (Deduction'.axiom' (Axiom'.duality (s₁ ; r₂) ⊤')))

lemma serial_s₁_r₁ :
    ⊢' (⟨s₁ ; r₁⟩ ⊤') := by
  have h_step1 : ⊢' (⟨s₁ ; r₂⟩ ⊤') := serial_s₁_r₂
  have h_step2 : ⊢' ⟨s₁⟩ (⟨r₂⟩ ⊤') :=
    Deduction'.modusPonens h_step1 (modalComposition_diamond' s₁ r₂ ⊤')
  have h_sd : ⊢' (⟨r₁⟩ ⊤') ↔ (⟨r₂⟩ ⊤') := Deduction'.axiom' Axiom'.sameDomain
  have h_r₂_to_r₁ : ⊢' (⟨r₂⟩ ⊤') → (⟨r₁⟩ ⊤') := iff_mpr' h_sd
  have h_step3 : ⊢' ⟨s₁⟩ (⟨r₁⟩ ⊤') :=
    Deduction'.modusPonens h_step2 (diamond_monotonicity' h_r₂_to_r₁)
  exact Deduction'.modusPonens h_step3 (diamond_to_modalComposition' s₁ r₁ ⊤')

lemma box_serial_to_diamond' {α : Program} (φ : Formula) :
    ⊢' (⟨α⟩ ⊤') → (([α] φ) → (⟨α⟩ φ)) := by
  apply deduction_theorem'
  apply deduction_theorem'
  apply Deduction'.modusPonens
  · apply deduction_theorem'
    have h_neg_dia : ((∅ ∪ {⟨α⟩ ⊤'}) ∪ {[α] φ}) ∪ {¬ (⟨α⟩ φ)} ⊢' ¬ (⟨α⟩ φ) :=
      Deduction'.premise (Set.mem_union_right _ rfl)
    have h_dual : ((∅ ∪ {⟨α⟩ ⊤'}) ∪ {[α] φ}) ∪ {¬ (⟨α⟩ φ)} ⊢' (⟨α⟩ φ) ↔ ¬ ([α] ¬ φ) :=
      Deduction'.axiom' (Axiom'.duality α φ)
    have h_dn : ((∅ ∪ {⟨α⟩ ⊤'}) ∪ {[α] φ}) ∪ {¬ (⟨α⟩ φ)} ⊢' ¬ ¬ ([α] ¬ φ) :=
      Deduction'.modusPonens h_neg_dia (contrapositive' (iff_mpr' h_dual))
    have h_box_neg : ((∅ ∪ {⟨α⟩ ⊤'}) ∪ {[α] φ}) ∪ {¬ (⟨α⟩ φ)} ⊢' [α] ¬ φ :=
      Deduction'.modusPonens
        h_dn
        (weakening' (Set.empty_subset _) (double_neg_elim' ([α] ¬ φ)))
    have h_box_φ : ((∅ ∪ {⟨α⟩ ⊤'}) ∪ {[α] φ}) ∪ {¬ (⟨α⟩ φ)} ⊢' [α] φ :=
      Deduction'.premise (Set.mem_union_left _ (Set.mem_union_right _ rfl))
    have h_box_conj : ((∅ ∪ {⟨α⟩ ⊤'}) ∪ {[α] φ}) ∪ {¬ (⟨α⟩ φ)} ⊢' [α] (φ ∧ ¬ φ) :=
      Deduction'.modusPonens
        h_box_neg
        (Deduction'.modusPonens
          h_box_φ
          (weakening' (Set.empty_subset _) box_conj_dist'))
    have h_box_bot : ((∅ ∪ {⟨α⟩ ⊤'}) ∪ {[α] φ}) ∪ {¬ (⟨α⟩ φ)} ⊢' [α] ⊥' :=
      Deduction'.modusPonens
        h_box_conj
        (weakening' (Set.empty_subset _)
          (box_monotonicity' (Deduction'.axiom' (Axiom'.contradiction φ))))
    have h_dia_top : ((∅ ∪ {⟨α⟩ ⊤'}) ∪ {[α] φ}) ∪ {¬ (⟨α⟩ φ)} ⊢' ⟨α⟩ ⊤' :=
      Deduction'.premise (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ rfl)))
    have h_neg_box_neg_top : ((∅ ∪ {⟨α⟩ ⊤'}) ∪ {[α] φ}) ∪ {¬ (⟨α⟩ φ)} ⊢' ¬ ([α] ¬ ⊤') :=
      Deduction'.modusPonens
        h_dia_top
        (iff_mp' (Deduction'.axiom' (Axiom'.duality α ⊤')))
    have h_box_neg_top : ((∅ ∪ {⟨α⟩ ⊤'}) ∪ {[α] φ}) ∪ {¬ (⟨α⟩ φ)} ⊢' [α] ¬ ⊤' :=
      Deduction'.modusPonens
        h_box_bot
        (weakening' (Set.empty_subset _) box_bot_to_box_neg_top')
    exact
      Deduction'.modusPonens
        (Deduction'.modusPonens
          h_neg_box_neg_top
          (Deduction'.modusPonens
            h_box_neg_top
            (Deduction'.axiom' (Axiom'.conjIntro ([α] ¬ ⊤') (¬ ([α] ¬ ⊤'))))))
        (Deduction'.axiom' (Axiom'.contradiction ([α] ¬ ⊤')))
  · exact Deduction'.axiom' (Axiom'.classicalReductio (⟨α⟩ φ))

lemma unicity_backward_r₁ (φ : Formula) :
    ⊢' ([s₁ ; r₁] φ) → (⟨s₁ ; r₁⟩ φ) :=
  Deduction'.modusPonens serial_s₁_r₁ (box_serial_to_diamond' φ)

----------------------------------------------------------------------------------------------------
-- Admissibility
----------------------------------------------------------------------------------------------------

theorem unicity_axioms_are_admissible₁ : ∀ {φ : Formula},
    ⊢' ((⟨s₁ ; r₁⟩ φ) ↔ ([s₁ ; r₁] φ)) := by
  intros φ
  exact
    Deduction'.modusPonens
      (unicity_backward_r₁ φ)
      (Deduction'.modusPonens
        (unicity_forward_r₁ φ)
        (Deduction'.axiom' (Axiom'.conjIntro ((⟨s₁ ; r₁⟩ φ) → ([s₁ ; r₁] φ))
                                             (([s₁ ; r₁] φ) → (⟨s₁ ; r₁⟩ φ)))))
