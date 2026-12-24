import OMAStatements.S_mo_191476
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_191476.main := by
  intro C _ A _ G H i p _ _ _
  constructor
  · rintro ⟨s, hs⟩ x
    refine ⟨s.app x, ?_, fun ℓ => ?_⟩
    · have := congrArg (fun t => t.app x) hs
      simpa using this
    · exact s.naturality ℓ
  · intro h
    choose σ hσ1 hσ2 using h
    let r : Setoid C :=
      ⟨fun x y => Nonempty (x ⟶ y),
        ⟨fun x => ⟨𝟙 x⟩, fun ⟨f⟩ => ⟨inv f⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f ≫ g⟩⟩⟩
    let rep : C → C := fun x => (Quotient.mk r x).out
    have hrep : ∀ x, Nonempty (rep x ⟶ x) := fun x => Quotient.mk_out (s := r) x
    let γ : ∀ x, rep x ⟶ x := fun x => (hrep x).some
    have hrepeq : ∀ {x y : C} (f : x ⟶ y), rep x = rep y := fun {x y} f =>
      congrArg Quotient.out (Quotient.sound (s := r) ⟨f⟩)
    have key : ∀ (b x y : C) (g : b ⟶ x) (g' : b ⟶ y) (f : x ⟶ y),
        H.map f ≫ H.map (inv g') ≫ σ b ≫ G.map g' =
          (H.map (inv g) ≫ σ b ≫ G.map g) ≫ G.map f := by
      intro b x y g g' f
      have hl := hσ2 b (g ≫ f ≫ inv g')
      calc H.map f ≫ H.map (inv g') ≫ σ b ≫ G.map g'
          = H.map (inv g) ≫ (H.map (g ≫ f ≫ inv g') ≫ σ b) ≫ G.map g' := by simp
        _ = H.map (inv g) ≫ (σ b ≫ G.map (g ≫ f ≫ inv g')) ≫ G.map g' := by rw [hl]
        _ = (H.map (inv g) ≫ σ b ≫ G.map g) ≫ G.map f := by simp
    have key' : ∀ (b b' x y : C) (_ : b = b') (g : b ⟶ x) (g' : b' ⟶ y) (f : x ⟶ y),
        H.map f ≫ H.map (inv g') ≫ σ b' ≫ G.map g' =
          (H.map (inv g) ≫ σ b ≫ G.map g) ≫ G.map f := by
      intro b b' x y hb
      subst hb
      exact key b x y
    refine ⟨{ app := fun x => H.map (inv (γ x)) ≫ σ (rep x) ≫ G.map (γ x)
              naturality := fun x y f => key' (rep x) (rep y) x y (hrepeq f) (γ x) (γ y) f }, ?_⟩
    ext x : 2
    have h1 := hσ1 (rep x)
    have h2 := p.naturality (γ x)
    show (H.map (inv (γ x)) ≫ σ (rep x) ≫ G.map (γ x)) ≫ p.app x = 𝟙 (H.obj x)
    calc (H.map (inv (γ x)) ≫ σ (rep x) ≫ G.map (γ x)) ≫ p.app x
        = H.map (inv (γ x)) ≫ (σ (rep x) ≫ p.app (rep x)) ≫ H.map (γ x) := by
          simp only [Category.assoc, h2]
      _ = 𝟙 (H.obj x) := by rw [h1]; simp
