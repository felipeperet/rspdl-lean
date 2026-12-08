import RSPDL.Soundness

open Classical Program Formula AxiomSystem

/-!
# Incompleteness of the original system

The axioms of Table 1 of the paper are incomplete for its semantics: `[s₁ ; r₂] p → [a] p`, an
instance of Axiom 12, is valid but not derivable in the original system.
-/

lemma axiom12_valid : ∀ {α : Program} {φ : Formula},
    ⊨ (([s₁ ; r₂] φ) → ([α] φ)) :=
  soundness (Deduction.axiom' (Axiom.equivSubsume _ _))

def idR : Program → Bool → Bool → Prop
  | .s₁, w₁, w₂ => w₁ = w₂
  | .s₂, w₁, w₂ => w₁ = w₂
  | .r₁, w₁, w₂ => w₁ = w₂
  | .r₂, w₁, w₂ => w₁ = w₂
  | .atomic "a", _, _ => True
  | .atomic _, w₁, w₂ => w₁ = w₂
  | .comp α β, w₁, w₂ => ∃ w, idR α w₁ w ∧ idR β w w₂
  | .choice α β, w₁, w₂ => idR α w₁ w₂ ∨ idR β w₁ w₂

def idFrame : Frame where
  W := Bool
  R := idR
  nonempty := ⟨true⟩

/-- Counter-model: `a` links the two states, `s₁`, `s₂`, `r₁`, `r₂` stay put and `p` holds only at
    `true`. It validates every axiom of the original system but not `axiom12Instance` (it need not
    be proper).
-/
def idModel : Model where
  F := idFrame
  V := λ l w => if l = "p" then w = Bool.true else True

lemma idModel_validates_axioms : ∀ {φ : Formula},
    Axiom original φ →
    ∀ w : Bool, (idModel, w) ⊨ φ := by
  intro φ hax w
  cases hax with
  | tautology h => exact tautology_true h idModel w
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
                , Decidable.not_not, and_not_self, not_false_eq_true ]
  | unicity₂ φ =>
      simp only [ satisfies, idModel, idFrame, idR, exists_eq_right, exists_eq_left'
                , Decidable.not_not, and_not_self, not_false_eq_true ]
  | storeRestoreId φ =>
      simp only [ satisfies, idModel, idFrame, idR, exists_eq_right
                , exists_eq_left', Decidable.not_not, and_not_self, not_false_eq_true ]
  | storeRestoreDiamond φ =>
      simp only [ satisfies, idModel, idFrame, Decidable.not_not, idR, exists_eq_right
                , exists_eq_left', and_not_self, not_false_eq_true ]
  | storeRestoreIterate φ =>
      simp only [ satisfies, idModel, idFrame, idR, exists_eq_right, exists_eq_left'
                , Decidable.not_not, and_not_self, not_false_eq_true ]

def axiom12Instance : Formula :=
  ([s₁ ; r₂] (atom "p")) → ([(atomic "a")] (atom "p"))

lemma axiom12Instance_fails_in_idModel :
    ¬ (idModel, true) ⊨ axiom12Instance := by
  simp only [axiom12Instance, satisfies, idModel, idFrame, idR]
  push_neg
  constructor
  · intro w' ⟨w, hw₁, hw₂⟩
    subst hw₁; subst hw₂
    simp only [↓reduceIte]
  · exact ⟨false, trivial, by simp⟩

lemma axiom12Instance_not_derivable :
    ¬ ⊢[original] axiom12Instance :=
  λ h => axiom12Instance_fails_in_idModel
    (derivable_true idModel idModel_validates_axioms h (λ _ h => absurd h (Set.notMem_empty _)) true)

theorem incompleteness :
    ∃ (φ : Formula), (⊨ φ) ∧ ¬ (⊢[original] φ) :=
  ⟨ axiom12Instance
  , axiom12_valid
  , axiom12Instance_not_derivable ⟩
