import Mathlib.SetTheory.Cardinal.Arithmetic

import RSPDL.Completeness.GeneratedSubmodel

open Classical Program Formula Cardinal

/-!
# Unraveling the generated submodel into a proper model

In the generated submodel several worlds may stand for the same pair, while in a proper model
`s ⋆ t` is a single state. The unraveling makes copies: its states are pairs `(w, i)` of a world
and an index `i` in the infinite group `W → ℤ`. A surjection `pick s t` onto the worlds that stand
for the pair of `s` and `t` colours each pair of indices `(i, j)` by `pick s t (i + j)`. Each colour
class is in bijection with the indices, and `(s, i) ⋆ (t, j)` is the copy of `pick s t (i + j)`
that this bijection gives to `(i, j)`. Forgetting the index preserves truth.
-/

namespace Unraveling

variable (Γ : MaximalConsistentSet)

abbrev W := (generatedSubmodel Γ).F.W

abbrev Idx := W Γ → ℤ

noncomputable def emb (a : W Γ) : Idx Γ := λ b => if b = a then 1 else 0

lemma emb_injective : Function.Injective (emb Γ) := by
  intro a a' h
  by_contra hne
  have := congrFun h a
  simp [emb, hne] at this

/-- A surjection from the indices onto the worlds that stand for the pair of `s` and `t`.
-/
noncomputable def pick (s t : W Γ) (k : Idx Γ) : W Γ :=
  if h : ∃ u, IsPair s t u ∧ (emb Γ u = k) then h.choose else (pair_exists s t).choose

lemma pick_pair (s t : W Γ) (k : Idx Γ) : IsPair s t (pick Γ s t k) := by
  unfold pick
  split
  · next h => exact h.choose_spec.1
  · exact (pair_exists s t).choose_spec

lemma pick_surjective {s t u : W Γ} (hu : IsPair s t u) : ∃ k, pick Γ s t k = u := by
  have h : ∃ v, IsPair s t v ∧ (emb Γ v = emb Γ u) := ⟨u, hu, rfl⟩
  use emb Γ u
  unfold pick
  rw [dif_pos h]
  exact emb_injective Γ h.choose_spec.2

/-- The pairs of indices coloured `u`.
-/
abbrev Cls (s t u : W Γ) := {p : Idx Γ × Idx Γ // pick Γ s t (p.1 + p.2) = u}

lemma cls_equiv {s t u : W Γ} (hu : IsPair s t u) : Nonempty (Cls Γ s t u ≃ Idx Γ) := by
  haveI : Nonempty (W Γ) := (generatedSubmodel Γ).F.nonempty
  obtain ⟨m, hm⟩ := pick_surjective Γ hu
  apply Cardinal.eq.mp
  apply le_antisymm
  · calc #(Cls Γ s t u)
        _ ≤ #(Idx Γ × Idx Γ) := Cardinal.mk_subtype_le _
        _ = #(Idx Γ) := by
          rw [Cardinal.mk_prod, Cardinal.lift_id]
          exact Cardinal.mul_eq_self (Cardinal.infinite_iff.mp inferInstance)
  · apply Cardinal.mk_le_of_injective (f := λ i => (⟨(i, m - i), by simpa using hm⟩ : Cls Γ s t u))
    intro i i' h
    exact congrArg (λ p : Cls Γ s t u => p.val.1) h

noncomputable def bij {s t u : W Γ} (hu : IsPair s t u) : Cls Γ s t u ≃ Idx Γ :=
  Classical.choice (cls_equiv Γ hu)

lemma bij_eq_iff {s t u u' : W Γ} (h : u = u') (hu : IsPair s t u) (hu' : IsPair s t u')
    (p : Cls Γ s t u) (p' : Cls Γ s t u') : (bij Γ hu p = bij Γ hu' p') ↔ (p.val = p'.val) := by
  subst h
  exact ⟨λ h => congrArg Subtype.val ((bij Γ hu).injective h), λ h => by rw [Subtype.ext h]⟩

/-- The pairing of the unraveling.
-/
noncomputable def star (x y : W Γ × Idx Γ) : W Γ × Idx Γ :=
  (pick Γ x.1 y.1 (x.2 + y.2), bij Γ (pick_pair Γ x.1 y.1 (x.2 + y.2)) ⟨(x.2, y.2), rfl⟩)

lemma star_injective {x y x' y' : W Γ × Idx Γ} (h : star Γ x y = star Γ x' y') :
    (x = x') ∧ (y = y') := by
  obtain ⟨a, i⟩ := x
  obtain ⟨b, j⟩ := y
  obtain ⟨a', i'⟩ := x'
  obtain ⟨b', j'⟩ := y'
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have h_pair := pick_pair Γ a' b' (i' + j')
  rw [← h₁] at h_pair
  obtain ⟨rfl, rfl⟩ := pair_unique (pick_pair Γ a b (i + j)) h_pair
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((bij_eq_iff Γ h₁ _ _ _ _).mp h₂)
  exact ⟨rfl, rfl⟩

lemma star_surjective {s t : W Γ} (z : W Γ × Idx Γ) (hz : IsPair s t z.1) :
    ∃ i j, star Γ (s, i) (t, j) = z := by
  let p := (bij Γ hz).symm z.2
  have h₂ : bij Γ (pick_pair Γ s t (p.val.1 + p.val.2)) ⟨(p.val.1, p.val.2), rfl⟩ = z.2 := by
    rw [(bij_eq_iff Γ p.property _ hz _ p).mpr rfl]
    exact Equiv.apply_symm_apply _ _
  exact ⟨p.val.1, p.val.2, Prod.ext p.property h₂⟩

/-- Composition and choice are standard, the store and recover programs follow `star`, and the
    atomic programs are lifted from the generated submodel.
-/
noncomputable def R : Program → (W Γ × Idx Γ) → (W Γ × Idx Γ) → Prop
  | .comp α β => Relation.Comp (R α) (R β)
  | .choice α β => λ x y => R α x y ∨ R β x y
  | .s₁ => λ x y => ∃ z, y = star Γ x z
  | .s₂ => λ x y => ∃ z, y = star Γ z x
  | .r₁ => λ x y => ∃ z, x = star Γ y z
  | .r₂ => λ x y => ∃ z, x = star Γ z y
  | .atomic a => λ x y => (generatedSubmodel Γ).F.R (atomic a) x.1 y.1

noncomputable def frame : Frame where
  W := W Γ × Idx Γ
  nonempty := Nonempty.intro (gamma_is_world Γ, 0)
  R := R Γ

noncomputable def state : State (W Γ × Idx Γ) where
  nonempty := Nonempty.intro (gamma_is_world Γ, 0)
  E := λ _ _ => True
  equiv := Equivalence.mk (λ _ => trivial) (λ _ => trivial) (λ _ _ => trivial)
  star := star Γ
  inject := λ _ _ => ⟨star_injective Γ, by rintro ⟨rfl, rfl⟩; rfl⟩

noncomputable instance proper : Proper (frame Γ) where
  S := state Γ
  respects_equiv := λ _ => trivial
  s₁ := ⟨by rintro ⟨z, rfl⟩; exact ⟨_, z, rfl, rfl⟩, by rintro ⟨_, t, rfl, rfl⟩; exact ⟨t, rfl⟩⟩
  s₂ := ⟨by rintro ⟨z, rfl⟩; exact ⟨z, _, rfl, rfl⟩, by rintro ⟨s, _, rfl, rfl⟩; exact ⟨s, rfl⟩⟩
  r₁ := ⟨by rintro ⟨z, rfl⟩; exact ⟨_, z, rfl, rfl⟩, by rintro ⟨_, t, rfl, rfl⟩; exact ⟨t, rfl⟩⟩
  r₂ := ⟨by rintro ⟨z, rfl⟩; exact ⟨z, _, rfl, rfl⟩, by rintro ⟨s, _, rfl, rfl⟩; exact ⟨s, rfl⟩⟩

noncomputable def model : Model where
  F := frame Γ
  V := λ p x => (generatedSubmodel Γ).V p x.1

noncomputable instance properStandard₀ : ProperStandard₀ (model Γ) where
  toProper := proper Γ
  comp := rfl
  choice := rfl

lemma forth : ∀ (α : Program) {x y : W Γ × Idx Γ},
    R Γ α x y → (generatedSubmodel Γ).F.R α x.1 y.1 := by
  intro α
  induction α with
  | comp α β ihα ihβ =>
      rintro x y ⟨z, h₁, h₂⟩
      rw [Standard₀.comp]
      exact ⟨z.1, ihα h₁, ihβ h₂⟩
  | choice α β ihα ihβ =>
      intro x y h
      rw [Standard₀.choice]
      exact h.imp ihα ihβ
  | s₁ =>
      rintro x _ ⟨z, rfl⟩
      exact submodel_s₁.mpr ⟨z.1, pick_pair Γ _ _ _⟩
  | s₂ =>
      rintro x _ ⟨z, rfl⟩
      exact submodel_s₂.mpr ⟨z.1, pick_pair Γ _ _ _⟩
  | r₁ =>
      rintro _ y ⟨z, rfl⟩
      exact submodel_r₁.mpr ⟨z.1, pick_pair Γ _ _ _⟩
  | r₂ =>
      rintro _ y ⟨z, rfl⟩
      exact submodel_r₂.mpr ⟨z.1, pick_pair Γ _ _ _⟩
  | atomic _ => exact id

lemma back : ∀ (α : Program) {x : W Γ × Idx Γ} {w : W Γ},
    (generatedSubmodel Γ).F.R α x.1 w → ∃ y, (R Γ α x y) ∧ (y.1 = w) := by
  intro α
  induction α with
  | comp α β ihα ihβ =>
      intro x w h
      rw [Standard₀.comp] at h
      obtain ⟨v, h₁, h₂⟩ := h
      obtain ⟨y, hy, rfl⟩ := ihα h₁
      obtain ⟨z, hz, rfl⟩ := ihβ h₂
      exact ⟨z, ⟨y, hy, hz⟩, rfl⟩
  | choice α β ihα ihβ =>
      intro x w h
      rw [Standard₀.choice] at h
      rcases h with h | h
      · obtain ⟨y, hy, rfl⟩ := ihα h
        exact ⟨y, Or.inl hy, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := ihβ h
        exact ⟨y, Or.inr hy, rfl⟩
  | s₁ =>
      intro x w h
      obtain ⟨t, hw⟩ := submodel_s₁.mp h
      obtain ⟨m, hm⟩ := pick_surjective Γ hw
      have h₁ : pick Γ x.1 t (x.2 + (m - x.2)) = w := by rwa [add_sub_cancel]
      exact ⟨star Γ x (t, m - x.2), ⟨(t, m - x.2), rfl⟩, h₁⟩
  | s₂ =>
      intro x w h
      obtain ⟨s, hw⟩ := submodel_s₂.mp h
      obtain ⟨m, hm⟩ := pick_surjective Γ hw
      have h₁ : pick Γ s x.1 (m - x.2 + x.2) = w := by rwa [sub_add_cancel]
      exact ⟨star Γ (s, m - x.2) x, ⟨(s, m - x.2), rfl⟩, h₁⟩
  | r₁ =>
      intro x w h
      obtain ⟨t, hx⟩ := submodel_r₁.mp h
      obtain ⟨i, j, hij⟩ := star_surjective Γ x hx
      exact ⟨(w, i), ⟨(t, j), hij.symm⟩, rfl⟩
  | r₂ =>
      intro x w h
      obtain ⟨s, hx⟩ := submodel_r₂.mp h
      obtain ⟨i, j, hij⟩ := star_surjective Γ x hx
      exact ⟨(w, j), ⟨(s, i), hij.symm⟩, rfl⟩
  | atomic _ => exact λ {_ w} h => ⟨(w, 0), h, rfl⟩

lemma truth : ∀ (φ : Formula) (x : W Γ × Idx Γ),
    ((model Γ, x) ⊨ φ) ↔ ((generatedSubmodel Γ, x.1) ⊨ φ) := by
  intro φ
  induction φ with
  | false => exact λ _ => Iff.rfl
  | atom _ => exact λ _ => Iff.rfl
  | neg _ ih => exact λ x => not_congr (ih x)
  | conj _ _ ih₁ ih₂ => exact λ x => and_congr (ih₁ x) (ih₂ x)
  | diamond α _ ih =>
      intro x
      constructor
      · rintro ⟨y, hR, hy⟩
        exact ⟨y.1, forth Γ α hR, (ih y).mp hy⟩
      · rintro ⟨w, hR, hw⟩
        obtain ⟨y, hy, rfl⟩ := back Γ α hR
        exact ⟨y, hy, (ih y).mpr hw⟩

end Unraveling
