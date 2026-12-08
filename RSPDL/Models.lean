import RSPDL.Soundness

open Program Formula AxiomSystem

/-!
# Two proper standard₀ models

The one-state model shows that validity is not vacuous: `⊥` is not valid, so neither system
derives it. The model on `ℕ`, with the Cantor pairing as `⋆`, `a` total and `b` empty, shows that
the corrected system does not identify programs: `p → [a] p` and `[a] ⊥ ↔ [b] ⊥` fail at `0`.
-/

def unitFrame : Frame where
  W := Unit
  R := λ _ _ _ => True

instance unitProper : Proper unitFrame where
  S := {
    nonempty := Nonempty.intro ()
    E := λ _ _ => True
    equiv := Equivalence.mk (λ _ => trivial) (λ _ => trivial) (λ _ _ => trivial)
    star := λ _ _ => ()
    inject := λ _ _ => ⟨λ _ => ⟨rfl, rfl⟩, λ _ => rfl⟩
  }
  respects_equiv := λ _ => trivial
  s₁ := by simp [unitFrame]
  s₂ := by simp [unitFrame]
  r₁ := by simp [unitFrame]
  r₂ := by simp [unitFrame]

def unitModel : Model where
  F := unitFrame
  V := λ _ _ => True

instance : ProperStandard₀ unitModel where
  toProper := unitProper
  comp := by intros; funext; simp [unitModel, unitFrame, Relation.Comp]
  choice := by intros; funext; simp [unitModel, unitFrame]

theorem not_valid_false : ¬ (⊨ ⊥') :=
  λ h => h (F := unitFrame) (M := unitModel) rfl (w := ())

theorem consistent : ∀ {S : AxiomSystem}, ¬ (⊢[S] ⊥') :=
  λ h => not_valid_false (soundness h)

def natR : Program → ℕ → ℕ → Prop
  | .comp α β => Relation.Comp (natR α) (natR β)
  | .choice α β => λ x y => natR α x y ∨ natR β x y
  | .s₁ => λ x y => ∃ z, y = Nat.pair x z
  | .s₂ => λ x y => ∃ z, y = Nat.pair z x
  | .r₁ => λ x y => ∃ z, x = Nat.pair y z
  | .r₂ => λ x y => ∃ z, x = Nat.pair z y
  | .atomic l => λ _ _ => l = "a"

abbrev natFrame : Frame where
  W := ℕ
  R := natR

instance natProper : Proper natFrame where
  S := {
    nonempty := Nonempty.intro 0
    E := λ _ _ => True
    equiv := Equivalence.mk (λ _ => trivial) (λ _ => trivial) (λ _ _ => trivial)
    star := Nat.pair
    inject := λ _ _ => Nat.pair_eq_pair
  }
  respects_equiv := λ _ => trivial
  s₁ := ⟨by rintro ⟨z, rfl⟩; exact ⟨_, z, rfl, rfl⟩, by rintro ⟨_, t, rfl, rfl⟩; exact ⟨t, rfl⟩⟩
  s₂ := ⟨by rintro ⟨z, rfl⟩; exact ⟨z, _, rfl, rfl⟩, by rintro ⟨s, _, rfl, rfl⟩; exact ⟨s, rfl⟩⟩
  r₁ := ⟨by rintro ⟨z, rfl⟩; exact ⟨_, z, rfl, rfl⟩, by rintro ⟨_, t, rfl, rfl⟩; exact ⟨t, rfl⟩⟩
  r₂ := ⟨by rintro ⟨z, rfl⟩; exact ⟨z, _, rfl, rfl⟩, by rintro ⟨s, _, rfl, rfl⟩; exact ⟨s, rfl⟩⟩

abbrev natModel : Model where
  F := natFrame
  V := λ _ w => w = 0

instance : ProperStandard₀ natModel where
  toProper := natProper
  comp := rfl
  choice := rfl

theorem not_derivable_p_imp_box_a_p :
    ¬ (⊢[corrected] ((atom "p") → ([(atomic "a")] (atom "p")))) := by
  intro h
  have := soundness h (F := natFrame) (M := natModel) rfl (w := 0)
  simp [satisfies, natR] at this
  exact absurd (this 1) (by decide)

theorem not_derivable_box_a_iff_box_b :
    ¬ (⊢[corrected] (([(atomic "a")] ⊥') ↔ ([(atomic "b")] ⊥'))) := by
  intro h
  have := soundness h (F := natFrame) (M := natModel) rfl (w := 0)
  simp [satisfies, natR] at this
