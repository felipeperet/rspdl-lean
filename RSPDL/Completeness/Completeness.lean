import RSPDL.Completeness.Unraveling

open Classical AxiomSystem Lindenbaum

/-!
# Completeness of RSPDL₀

Every valid formula is derivable in the corrected system: if ⊨ φ then ⊢[corrected] φ.

The proof follows the canonical model construction: maximal consistent sets serve as worlds, the
canonical relation is defined via the box operator, a generated submodel keeps the worlds that
[s₁ ; r₂] reaches (here Axiom 12 is used), and its unraveling is a proper standard₀ model that
refutes any non-theorem.
-/

lemma contrapositive_completeness : ∀ {φ : Formula},
    (¬ ⊢[corrected] φ) →
    ∃ (M : Model) (_ : ProperStandard₀ M), ¬ (M ⊨ φ) := by
  intros φ h_not_prov
  have h₁ : IsConsistent {¬ φ} := by
    rewrite [deduction_consistency] at h_not_prov
    exact Decidable.not_not.mp h_not_prov
  obtain ⟨Γ, h₂⟩ := lindenbaum h₁
  have h₃ : (¬ φ) ∈ Γ.val := h₂ (Set.mem_singleton (¬ φ))
  have h₄ : φ ∉ Γ.val := λ h_in => mcs_no_contradiction h_in h₃
  use Unraveling.model Γ, Unraveling.properStandard₀ Γ
  intro h_global_sat
  have h_sat : (Unraveling.model Γ, (gamma_is_world Γ, 0)) ⊨ φ := h_global_sat
  have h_sub : (generatedSubmodel Γ, gamma_is_world Γ) ⊨ φ := (Unraveling.truth Γ φ _).mp h_sat
  exact h₄ (submodel_truth_lemma.mp h_sub)

theorem completeness : ∀ {φ : Formula},
    (⊨ φ) →
    (⊢[corrected] φ) := by
  intros φ h_valid
  by_contra h_not_prov
  obtain ⟨M, _, h_not_global_sat⟩ := contrapositive_completeness h_not_prov
  exact h_not_global_sat (h_valid rfl)
