import Mathlib.Init

namespace OMA.S_mse_2728171

/-!
# The Etale Topos as a Classifying Topos of a Groupoid (mse-2728171)

By Joyal-Tierney, Butz-Moerdijk, and Grothendieck's Galois theory (SGA 1),
the etale topos of a connected scheme (and in particular `Spec k`) is the
classifying topos `BG` of its etale fundamental groupoid `G` (or the profinite
group `Gal(k^sep / k)`). We formalize:
1. Invertibility of groupoid actions in the classifying topos `BG`.
2. Morita equivalence `BG ≃ Bπ₁(G, x₀)`: for any connected groupoid `G` with
   basepoint `x₀` and spanning tree `γ`, restriction `Res` and induction `Ind`
   form an equivalence of categories (two-sided natural isomorphisms on objects
   and explicit bijections on hom-sets).
3. Galois orbit-stabilizer correspondence for `π₁(G, x₀)`-sets.
4. Explicit realization of the etale topos of `Spec ℝ` via a 2-object connected
   groupoid with vertex group `ℤ/2ℤ`, separating the connected cover `Spec ℂ`
   from the split cover `Spec ℝ ⊔ Spec ℝ`.
-/

/-- A small groupoid representing the etale fundamental groupoid. -/
structure SmallGroupoid where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x, Hom x x
  comp : ∀ {x y z}, Hom y z → Hom x y → Hom x z
  inv : ∀ {x y}, Hom x y → Hom y x
  id_comp : ∀ {x y} (g : Hom x y), comp (id y) g = g
  comp_id : ∀ {x y} (g : Hom x y), comp g (id x) = g
  comp_assoc : ∀ {w x y z} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp h (comp g f) = comp (comp h g) f
  inv_comp : ∀ {x y} (g : Hom x y), comp (inv g) g = id x
  comp_inv : ∀ {x y} (g : Hom x y), comp g (inv g) = id y

/-- An equivariant sheaf (groupoid action) in the classifying topos `BG`. -/
structure GpdAction (G : SmallGroupoid) where
  stalk : G.Obj → Type
  act : ∀ {x y}, G.Hom x y → stalk x → stalk y
  act_id : ∀ x (s : stalk x), act (G.id x) s = s
  act_comp : ∀ {x y z} (h : G.Hom y z) (g : G.Hom x y) (s : stalk x),
    act (G.comp h g) s = act h (act g s)

/-- A morphism of groupoid actions in the classifying topos `BG`. -/
structure GpdActionHom {G : SmallGroupoid} (F₁ F₂ : GpdAction G) where
  app : ∀ x, F₁.stalk x → F₂.stalk x
  equivar : ∀ {x y} (g : G.Hom x y) (s : F₁.stalk x),
    app y (F₁.act g s) = F₂.act g (app x s)

/-- The vertex (fundamental) group `π₁(G, x₀)` viewed as a one-object groupoid. -/
def VertexGroup (G : SmallGroupoid) (x₀ : G.Obj) : SmallGroupoid where
  Obj := Unit
  Hom := fun _ _ => G.Hom x₀ x₀
  id := fun _ => G.id x₀
  comp := fun h g => G.comp h g
  inv := fun g => G.inv g
  id_comp := fun g => G.id_comp g
  comp_id := fun g => G.comp_id g
  comp_assoc := fun h g f => G.comp_assoc h g f
  inv_comp := fun g => G.inv_comp g
  comp_inv := fun g => G.comp_inv g

/-- Restriction functor `Res : BG → Bπ₁(G, x₀)` taking the stalk at `x₀`. -/
def resAction (G : SmallGroupoid) (x₀ : G.Obj) (F : GpdAction G) :
    GpdAction (VertexGroup G x₀) where
  stalk := fun _ => F.stalk x₀
  act := fun g s => F.act g s
  act_id := fun _ s => F.act_id x₀ s
  act_comp := fun h g s => F.act_comp h g s

/-- Induction functor `Ind : Bπ₁(G, x₀) → BG` along a spanning tree `γ`. -/
def indAction (G : SmallGroupoid) (x₀ : G.Obj) (γ : ∀ x, G.Hom x₀ x)
    (S : GpdAction (VertexGroup G x₀)) : GpdAction G where
  stalk := fun _ => S.stalk ()
  act := fun {x y} g s => S.act (G.comp (G.inv (γ y)) (G.comp g (γ x))) s
  act_id := by
    intro x s
    rw [G.id_comp, G.inv_comp]
    exact S.act_id () s
  act_comp := by
    intro x y z h g s
    have hloop : G.comp (G.inv (γ z)) (G.comp (G.comp h g) (γ x)) =
        G.comp (G.comp (G.inv (γ z)) (G.comp h (γ y)))
          (G.comp (G.inv (γ y)) (G.comp g (γ x))) := by
      symm
      rw [← G.comp_assoc (G.inv (γ z)),
        ← G.comp_assoc h (γ y),
        G.comp_assoc (γ y) (G.inv (γ y)),
        G.comp_inv, G.id_comp, G.comp_assoc h g (γ x)]
    rw [hloop]
    exact S.act_comp _ _ s

/--
Main theorem on the classifying topos of the etale fundamental groupoid
(`mse-2728171`).
-/
theorem main :
    (∀ (G : SmallGroupoid) (F : GpdAction G) {x y : G.Obj} (g : G.Hom x y),
      (∀ s, F.act (G.inv g) (F.act g s) = s) ∧
      (∀ t, F.act g (F.act (G.inv g) t) = t)) ∧
    (∀ (G : SmallGroupoid) (x₀ : G.Obj) (γ : ∀ x, G.Hom x₀ x),
      γ x₀ = G.id x₀ →
      (∀ S : GpdAction (VertexGroup G x₀),
        ∃ (φ : GpdActionHom (resAction G x₀ (indAction G x₀ γ S)) S)
          (ψ : GpdActionHom S (resAction G x₀ (indAction G x₀ γ S))),
          (∀ u s, ψ.app u (φ.app u s) = s) ∧ (∀ u s, φ.app u (ψ.app u s) = s)) ∧
      (∀ F : GpdAction G,
        ∃ (η : GpdActionHom (indAction G x₀ γ (resAction G x₀ F)) F)
          (ε : GpdActionHom F (indAction G x₀ γ (resAction G x₀ F))),
          (∀ x s, ε.app x (η.app x s) = s) ∧ (∀ x s, η.app x (ε.app x s) = s)) ∧
      (∀ F₁ F₂ : GpdAction G,
        ∃ (toV : GpdActionHom F₁ F₂ → GpdActionHom (resAction G x₀ F₁) (resAction G x₀ F₂))
          (fromV : GpdActionHom (resAction G x₀ F₁) (resAction G x₀ F₂) → GpdActionHom F₁ F₂),
          (∀ f, fromV (toV f) = f) ∧ (∀ g, toV (fromV g) = g))) ∧
    (∀ (G : SmallGroupoid) (x₀ : G.Obj) (S : GpdAction (VertexGroup G x₀)) (s₀ : S.stalk ()),
      S.act (G.id x₀) s₀ = s₀ ∧
      (∀ g₁ g₂ : G.Hom x₀ x₀, S.act g₁ s₀ = s₀ → S.act g₂ s₀ = s₀ →
        S.act (G.comp g₁ g₂) s₀ = s₀) ∧
      (∀ g : G.Hom x₀ x₀, S.act g s₀ = s₀ → S.act (G.inv g) s₀ = s₀) ∧
      (∀ g₁ g₂ : G.Hom x₀ x₀, S.act (y := ()) g₁ s₀ = S.act (y := ()) g₂ s₀ ↔
        S.act (G.comp (G.inv g₂) g₁) s₀ = s₀)) ∧
    (∃ (G : SmallGroupoid) (x₀ x₁ : G.Obj) (F_C F_triv : GpdAction G),
      x₀ ≠ x₁ ∧
      (∀ a b : F_C.stalk x₀, ∃ g : G.Hom x₀ x₀, F_C.act g a = b) ∧
      (∀ g : G.Hom x₀ x₀, (∃ a : F_C.stalk x₀, F_C.act g a = a) → g = G.id x₀) ∧
      (∃ a b : F_triv.stalk x₀, a ≠ b ∧ ∀ g : G.Hom x₀ x₀, F_triv.act g a = a) ∧
      ¬ ∃ (φ : GpdActionHom F_C F_triv) (ψ : GpdActionHom F_triv F_C),
        ∀ x s, ψ.app x (φ.app x s) = s) := by
  sorry

end OMA.S_mse_2728171
