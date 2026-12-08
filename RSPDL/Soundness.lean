import RSPDL.Semantics
import RSPDL.AxiomaticSystem

open Classical Program AxiomSystem

/-!
# Soundness of RSPDL₀

Every formula derivable in either system is valid: if ⊢[S] φ then ⊨ φ. For the original system
this is Theorem 4.1 of the paper.
-/

----------------------------------------------------------------------------------------------------
-- Satisfaction of the Derived Operators
----------------------------------------------------------------------------------------------------

variable {M : Model} {w : M.F.W} {α : Program} {φ ψ : Formula}

lemma satisfies_impl : ((M, w) ⊨ (φ → ψ)) ↔ (((M, w) ⊨ φ) → (M, w) ⊨ ψ) := by
  simp only [satisfies, not_and, not_not]

lemma satisfies_bicond : ((M, w) ⊨ (φ ↔ ψ)) ↔ (((M, w) ⊨ φ) ↔ (M, w) ⊨ ψ) := by
  simp only [satisfies, not_and, not_not]
  tauto

lemma satisfies_conj : ((M, w) ⊨ (φ ∧ ψ)) ↔ ((M, w) ⊨ φ) ∧ (M, w) ⊨ ψ :=
  Iff.rfl

lemma satisfies_box : ((M, w) ⊨ [α] φ) ↔ ∀ v, M.F.R α w v → (M, v) ⊨ φ := by
  simp only [satisfies, not_exists, not_and, not_not]

lemma satisfies_diamond_true : ((M, w) ⊨ ⟨α⟩ ⊤') ↔ ∃ v, M.F.R α w v := by
  simp only [satisfies, not_false_eq_true, and_true]

/-- Every tautology is true at every world of every model.
-/
lemma tautology_true (h : Tautology φ) (M : Model) (w : M.F.W) : (M, w) ⊨ φ := by
  have h_eq : ∀ ψ, propositionalValue (λ χ => (M, w) ⊨ χ) ψ ↔ (M, w) ⊨ ψ := by
    intro ψ
    induction ψ with
    | false => exact Iff.rfl
    | atom _ => exact Iff.rfl
    | neg _ ih => exact not_congr ih
    | conj _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂
    | diamond _ _ _ => exact Iff.rfl
  exact (h_eq φ).mp (h _)

/-- If every axiom of S is true at every world of a model, so is everything derivable in S from
    premises true at every world.
-/
lemma derivable_true {S : AxiomSystem} (M : Model)
    (h_ax : ∀ {φ}, Axiom S φ → ∀ w : M.F.W, (M, w) ⊨ φ) :
    ∀ {Γ : Set Formula} {φ : Formula},
    (Γ ⊢[S] φ) →
    (∀ ψ ∈ Γ, ∀ w : M.F.W, (M, w) ⊨ ψ) →
    ∀ w : M.F.W, (M, w) ⊨ φ := by
  intro Γ φ h
  induction h with
  | premise h_mem => exact λ h_Γ => h_Γ _ h_mem
  | axiom' h => exact λ _ => h_ax h
  | modusPonens _ _ ih₁ ih₂ => exact λ h_Γ w => satisfies_impl.mp (ih₂ h_Γ w) (ih₁ h_Γ w)
  | necessitation _ ih =>
      exact λ _ w => satisfies_box.mpr (λ v _ => ih (λ _ h => absurd h (Set.notMem_empty _)) v)

----------------------------------------------------------------------------------------------------
-- Proper Standard₀ Models
----------------------------------------------------------------------------------------------------

variable [P : ProperStandard₀ M]

lemma R_s₁ {x y : M.F.W} : M.F.R s₁ x y ↔ ∃ t, y = x ⋆ t := by
  rw [P.s₁]
  exact ⟨λ ⟨_, t, h₁, h₂⟩ => ⟨t, h₁ ▸ h₂⟩, λ ⟨t, h⟩ => ⟨x, t, rfl, h⟩⟩

lemma R_s₂ {x y : M.F.W} : M.F.R s₂ x y ↔ ∃ s, y = s ⋆ x := by
  rw [P.s₂]
  exact ⟨λ ⟨s, _, h₁, h₂⟩ => ⟨s, h₁ ▸ h₂⟩, λ ⟨s, h⟩ => ⟨s, x, rfl, h⟩⟩

lemma R_r₁ {x y : M.F.W} : M.F.R r₁ x y ↔ ∃ t, x = y ⋆ t := by
  rw [P.r₁]
  exact ⟨λ ⟨_, t, h₁, h₂⟩ => ⟨t, h₂ ▸ h₁⟩, λ ⟨t, h⟩ => ⟨y, t, h, rfl⟩⟩

lemma R_r₂ {x y : M.F.W} : M.F.R r₂ x y ↔ ∃ s, x = s ⋆ y := by
  rw [P.r₂]
  exact ⟨λ ⟨s, _, h₁, h₂⟩ => ⟨s, h₂ ▸ h₁⟩, λ ⟨s, h⟩ => ⟨s, y, h, rfl⟩⟩

/-- R(s₁ ; r₁) and R(s₂ ; r₂) are the identity.
-/
lemma R_s₁_r₁ {x y : M.F.W} : M.F.R (s₁ ; r₁) x y ↔ y = x := by
  rw [P.comp]
  constructor
  · rintro ⟨_, h₁, h₂⟩
    obtain ⟨t, rfl⟩ := R_s₁.mp h₁
    obtain ⟨t', h⟩ := R_r₁.mp h₂
    exact ((star_inject M.F).mp h).1.symm
  · intro h
    rw [h]
    exact ⟨x ⋆ x, R_s₁.mpr ⟨x, rfl⟩, R_r₁.mpr ⟨x, rfl⟩⟩

lemma R_s₂_r₂ {x y : M.F.W} : M.F.R (s₂ ; r₂) x y ↔ y = x := by
  rw [P.comp]
  constructor
  · rintro ⟨_, h₁, h₂⟩
    obtain ⟨s, rfl⟩ := R_s₂.mp h₁
    obtain ⟨s', h⟩ := R_r₂.mp h₂
    exact ((star_inject M.F).mp h).2.symm
  · intro h
    rw [h]
    exact ⟨x ⋆ x, R_s₂.mpr ⟨x, rfl⟩, R_r₂.mpr ⟨x, rfl⟩⟩

/-- [s₁ ; r₂] is the universal modality.
-/
lemma satisfies_box_s₁_r₂ : ((M, w) ⊨ [s₁ ; r₂] φ) ↔ ∀ v, (M, v) ⊨ φ :=
  satisfies_box.trans ⟨λ h v => h v (s₁_comp_r₂ M w v), λ h v _ => h v⟩

lemma axiom_true {S : AxiomSystem} {φ : Formula} : Axiom S φ → ∀ w : M.F.W, (M, w) ⊨ φ := by
  intro h w
  cases h with
  | tautology h => exact tautology_true h M w
  | duality α φ =>
      simp only [satisfies, not_exists, not_and, not_forall, not_not, imp_self, and_self]
  | modalK α φ₁ φ₂ =>
      simp only [satisfies_impl, satisfies_box]
      exact λ h₁ h₂ v hv => h₁ v hv (h₂ v hv)
  | modalComposition α β φ =>
      simp only [satisfies_bicond, satisfies_box, P.comp]
      exact ⟨λ h u hu v hv => h v ⟨u, hu, hv⟩, λ h v ⟨u, hu, hv⟩ => h u hu v hv⟩
  | modalChoice α β φ =>
      rw [satisfies_bicond, satisfies_conj, satisfies_box, satisfies_box, satisfies_box, P.choice]
      exact ⟨ λ h => ⟨λ v hv => h v (Or.inl hv), λ v hv => h v (Or.inr hv)⟩
            , λ ⟨h₁, h₂⟩ v hv => hv.elim (h₁ v) (h₂ v) ⟩
  | functionalR₁ φ =>
      simp only [satisfies_impl, satisfies_box]
      rintro ⟨v, hv, h⟩ u hu
      obtain ⟨t, rfl⟩ := R_r₁.mp hv
      obtain ⟨t', h_eq⟩ := R_r₁.mp hu
      rwa [((star_inject M.F).mp h_eq).1] at h
  | functionalR₂ φ =>
      simp only [satisfies_impl, satisfies_box]
      rintro ⟨v, hv, h⟩ u hu
      obtain ⟨s, rfl⟩ := R_r₂.mp hv
      obtain ⟨s', h_eq⟩ := R_r₂.mp hu
      rwa [((star_inject M.F).mp h_eq).2] at h
  | temporalForward φ =>
      simp only [satisfies_impl, satisfies_box]
      intro h v hv
      obtain ⟨t, rfl⟩ := R_s₁.mp hv
      exact ⟨w, R_r₁.mpr ⟨t, rfl⟩, h⟩
  | temporalBackward φ =>
      simp only [satisfies_impl, satisfies_box]
      intro h v hv
      obtain ⟨t, rfl⟩ := R_r₁.mp hv
      exact ⟨v ⋆ t, R_s₁.mpr ⟨t, rfl⟩, h⟩
  | temporalForward₂ φ =>
      simp only [satisfies_impl, satisfies_box]
      intro h v hv
      obtain ⟨s, rfl⟩ := R_s₂.mp hv
      exact ⟨w, R_r₂.mpr ⟨s, rfl⟩, h⟩
  | temporalBackward₂ φ =>
      simp only [satisfies_impl, satisfies_box]
      intro h v hv
      obtain ⟨s, rfl⟩ := R_r₂.mp hv
      exact ⟨s ⋆ v, R_s₂.mpr ⟨s, rfl⟩, h⟩
  | sameDomain =>
      simp only [satisfies_bicond, satisfies_diamond_true]
      constructor
      · rintro ⟨v, hv⟩
        obtain ⟨t, rfl⟩ := R_r₁.mp hv
        exact ⟨t, R_r₂.mpr ⟨v, rfl⟩⟩
      · rintro ⟨v, hv⟩
        obtain ⟨s, rfl⟩ := R_r₂.mp hv
        exact ⟨s, R_r₁.mpr ⟨v, rfl⟩⟩
  | sameDomain₂ =>
      simp only [satisfies_bicond, satisfies_diamond_true]
      exact ⟨λ _ => ⟨w ⋆ w, R_s₂.mpr ⟨w, rfl⟩⟩, λ _ => ⟨w ⋆ w, R_s₁.mpr ⟨w, rfl⟩⟩⟩
  | unicity φ =>
      simp only [satisfies_impl, satisfies_box]
      rintro ⟨v, hv, h⟩ u hu
      rwa [R_s₁_r₁.mp hu, ← R_s₁_r₁.mp hv]
  | unicity₂ φ =>
      simp only [satisfies_impl, satisfies_box]
      rintro ⟨v, hv, h⟩ u hu
      rwa [R_s₂_r₂.mp hu, ← R_s₂_r₂.mp hv]
  | storeRestoreId φ =>
      simp only [satisfies_impl, satisfies_box_s₁_r₂]
      exact λ h => h w
  | storeRestoreDiamond φ =>
      simp only [satisfies_impl, satisfies_box_s₁_r₂]
      exact λ h v => ⟨w, s₁_comp_r₂ M v w, h⟩
  | storeRestoreIterate φ =>
      simp only [satisfies_impl, satisfies_box_s₁_r₂]
      exact λ h _ => h
  | equivSubsume α φ =>
      rw [satisfies_impl, satisfies_box_s₁_r₂, satisfies_box]
      exact λ h v _ => h v

theorem soundness : ∀ {S : AxiomSystem} {φ : Formula},
    (⊢[S] φ) →
    ⊨ φ := by
  intro S φ h F _ M _ _ w
  exact derivable_true M axiom_true h (λ _ h => absurd h (Set.notMem_empty _)) w
