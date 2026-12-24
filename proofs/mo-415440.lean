import OMAStatements.S_mo_415440
import Mathlib

namespace OMA.S_mo_415440

theorem q1 (P : Type*) [Group P] : commutator P = ⊤ ↔ Subsingleton (Abelianization P) := by
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    induction a using QuotientGroup.induction_on with
    | H x =>
      induction b using QuotientGroup.induction_on with
      | H y =>
        apply QuotientGroup.eq.mpr
        rw [h]
        exact Subgroup.mem_top _
  · intro h
    rw [eq_top_iff]
    intro g _
    have h1 : (Abelianization.of g : Abelianization P) = 1 := Subsingleton.elim _ _
    have h2 : g ∈ (Abelianization.of : P →* Abelianization P).ker := MonoidHom.mem_ker.mpr h1
    rwa [Abelianization.ker_of] at h2

theorem q1b (P : Type*) [Group P] (h : commutator P = ⊤) (A : Type*) [CommGroup A]
    (φ : P →* A) : φ = 1 := by
  refine MonoidHom.ext fun x => ?_
  have h0 : x ∈ commutator P := by
    rw [h]
    exact Subgroup.mem_top x
  have h1 : x ∈ φ.ker := Abelianization.commutator_subset_ker φ h0
  exact MonoidHom.mem_ker.mp h1

theorem five {A₁ B₁ C₁ D₁ E₁ A₂ B₂ C₂ D₂ E₂ : Type*}
    [Group A₁] [Group B₁] [Group C₁] [Group D₁] [Group E₁]
    [Group A₂] [Group B₂] [Group C₂] [Group D₂] [Group E₂]
    (f₁ : A₁ →* B₁) (g₁ : B₁ →* C₁) (h₁ : C₁ →* D₁) (k₁ : D₁ →* E₁)
    (f₂ : A₂ →* B₂) (g₂ : B₂ →* C₂) (h₂ : C₂ →* D₂) (k₂ : D₂ →* E₂)
    (α : A₁ →* A₂) (β : B₁ →* B₂) (γ : C₁ →* C₂) (δ : D₁ →* D₂) (ε : E₁ →* E₂)
    (e1 : f₁.range = g₁.ker) (e2 : g₁.range = h₁.ker) (e3 : h₁.range = k₁.ker)
    (e4 : f₂.range = g₂.ker) (e5 : g₂.range = h₂.ker) (e6 : h₂.range = k₂.ker)
    (c1 : β.comp f₁ = f₂.comp α) (c2 : γ.comp g₁ = g₂.comp β)
    (c3 : δ.comp h₁ = h₂.comp γ) (c4 : ε.comp k₁ = k₂.comp δ)
    (hα : Function.Surjective α) (hβ : Function.Bijective β) (hδ : Function.Bijective δ)
    (hε : Function.Injective ε) : Function.Bijective γ := by
  have c1' : ∀ a, β (f₁ a) = f₂ (α a) := fun a => DFunLike.congr_fun c1 a
  have c2' : ∀ b, γ (g₁ b) = g₂ (β b) := fun b => DFunLike.congr_fun c2 b
  have c3' : ∀ c, δ (h₁ c) = h₂ (γ c) := fun c => DFunLike.congr_fun c3 c
  have c4' : ∀ d, ε (k₁ d) = k₂ (δ d) := fun d => DFunLike.congr_fun c4 d
  have x1 : ∀ a, g₁ (f₁ a) = 1 := fun a => by
    have hm : f₁ a ∈ g₁.ker := by
      rw [← e1]
      exact MonoidHom.mem_range.mpr ⟨a, rfl⟩
    exact MonoidHom.mem_ker.mp hm
  have x2 : ∀ c, h₁ c = 1 → ∃ b, g₁ b = c := fun c hc => by
    have hm : c ∈ g₁.range := by
      rw [e2]
      exact MonoidHom.mem_ker.mpr hc
    exact MonoidHom.mem_range.mp hm
  have x3 : ∀ d, k₁ d = 1 → ∃ c, h₁ c = d := fun d hd => by
    have hm : d ∈ h₁.range := by
      rw [e3]
      exact MonoidHom.mem_ker.mpr hd
    exact MonoidHom.mem_range.mp hm
  have y1 : ∀ b, g₂ b = 1 → ∃ a, f₂ a = b := fun b hb => by
    have hm : b ∈ f₂.range := by
      rw [e4]
      exact MonoidHom.mem_ker.mpr hb
    exact MonoidHom.mem_range.mp hm
  have y2 : ∀ c, h₂ c = 1 → ∃ b, g₂ b = c := fun c hc => by
    have hm : c ∈ g₂.range := by
      rw [e5]
      exact MonoidHom.mem_ker.mpr hc
    exact MonoidHom.mem_range.mp hm
  have y3 : ∀ c, k₂ (h₂ c) = 1 := fun c => by
    have hm : h₂ c ∈ k₂.ker := by
      rw [← e6]
      exact MonoidHom.mem_range.mpr ⟨c, rfl⟩
    exact MonoidHom.mem_ker.mp hm
  constructor
  · rw [injective_iff_map_eq_one]
    intro x hx
    have h1 : h₁ x = 1 := by
      apply hδ.1
      rw [c3', hx, map_one, map_one]
    obtain ⟨b, rfl⟩ := x2 x h1
    have h2 : g₂ (β b) = 1 := by rw [← c2', hx]
    obtain ⟨a₂, ha₂⟩ := y1 (β b) h2
    obtain ⟨a, rfl⟩ := hα a₂
    have h3 : b = f₁ a := by
      apply hβ.1
      rw [c1', ha₂]
    rw [h3, x1]
  · intro c₂
    obtain ⟨d, hd⟩ := hδ.2 (h₂ c₂)
    have h1 : k₁ d = 1 := by
      apply hε
      rw [c4', hd, y3, map_one]
    obtain ⟨c, rfl⟩ := x3 d h1
    have h2 : h₂ ((γ c)⁻¹ * c₂) = 1 := by
      rw [map_mul, map_inv, ← c3', hd, inv_mul_cancel]
    obtain ⟨b₂, hb₂⟩ := y2 _ h2
    obtain ⟨b, rfl⟩ := hβ.2 b₂
    refine ⟨c * g₁ b, ?_⟩
    rw [map_mul, c2', hb₂, mul_inv_cancel_left]

end OMA.S_mo_415440

theorem OMA.solution : type_of% @OMA.S_mo_415440.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P _
    exact ⟨OMA.S_mo_415440.q1 P, fun h A _ φ => OMA.S_mo_415440.q1b P h A φ⟩
  · intro P G Q H _ _ _ _ i q h α
    refine MonoidHom.ext fun p => ?_
    have hp : i p ∈ q.ker := by
      rw [← h]
      exact MonoidHom.mem_range.mpr ⟨p, rfl⟩
    have hq : q (i p) = 1 := MonoidHom.mem_ker.mp hp
    show α (q (i p)) = 1
    rw [hq, map_one]
  · intro P G Q _ _ _ i q hi h
    exact ⟨(MonoidHom.ofInjective hi).trans (MulEquiv.subgroupCongr h)⟩
  · intro A₁ B₁ C₁ D₁ E₁ A₂ B₂ C₂ D₂ E₂ _ _ _ _ _ _ _ _ _ _ f₁ g₁ h₁ k₁ f₂ g₂ h₂ k₂ α β γ δ ε
      e1 e2 e3 e4 e5 e6 c1 c2 c3 c4 hα hβ hδ hε
    exact OMA.S_mo_415440.five f₁ g₁ h₁ k₁ f₂ g₂ h₂ k₂ α β γ δ ε e1 e2 e3 e4 e5 e6 c1 c2 c3 c4
      hα hβ hδ hε
