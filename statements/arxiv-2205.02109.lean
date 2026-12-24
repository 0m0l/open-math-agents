import Mathlib

/-!
# The van Est Map on Geometric Stacks: Algebraic Groupoid, Congruence, and Cohomology Lemmas

Source: https://arxiv.org/abs/2205.02109
(Joshua Lackman, "The van Est Map on Geometric Stacks", University of Toronto PhD thesis:
Lemma `MoritaEquiv` for submersion groupoids, Lemma `invariant` for invariant sections of
submersion groupoid representations, Corollary `power is zero`, Proposition on fibers of a
groupoid homomorphism, Proposition characterizing group fibrations as trivial bundles, and
Proposition on bijective correspondence between multiplicative foliations/congruences of a group
and normal subgroups.)

Conventions mapped to Mathlib:
- A submersion groupoid `Y ×_π Y ⇉ Y` is represented by pairs `(y₀, y₁)` with `π y₀ = π y₁`; a
  representation `M` assigns a type `M y` to each `y : Y` with functorial transport
  `act : ∀ {y₀ y₁}, π y₀ = π y₁ → M y₀ → M y₁` satisfying identity and composition axioms.
- A multiplicative equivalence relation (algebraic analogue of a Lie group foliation compatible
  with multiplication) is `IsGroupCongruence r`.
- A small groupoid is specified by objects `Obj`, morphisms `Hom : Obj → Obj → Type`, `id`, `comp`,
  and `inv` with associativity, unit, and inverse laws; a morphism `F : H → G` acts on objects and
  morphisms functorially.
- Set-theoretic sections replace smooth local sections where smoothness is not formalized.

Not stated:
- Smooth manifold structures, submersions, proper groupoids, Lie algebroids, LA-groupoids, sheaves
  and Godement resolutions, Deligne cohomology, the van Est isomorphism theorem, and topological
  triviality/homotopy groups of Lie groups.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2205_02109

def IsGroupCongruence {G : Type} [Group G] (r : G → G → Prop) : Prop :=
  Equivalence r ∧ ∀ a b c d : G, r a b → r c d → r (a * c) (b * d)

structure SmallGroupoid where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x, Hom x x
  comp : ∀ {x y z}, Hom x y → Hom y z → Hom x z
  inv : ∀ {x y}, Hom x y → Hom y x
  id_comp : ∀ {x y} (f : Hom x y), comp (id x) f = f
  comp_id : ∀ {x y} (f : Hom x y), comp f (id y) = f
  comp_assoc : ∀ {w x y z} (f : Hom w x) (g : Hom x y) (h : Hom y z),
    comp (comp f g) h = comp f (comp g h)
  inv_comp : ∀ {x y} (f : Hom x y), comp (inv f) f = id y
  comp_inv : ∀ {x y} (f : Hom x y), comp f (inv f) = id x

structure GroupoidHom (H G : SmallGroupoid) where
  obj : H.Obj → G.Obj
  map : ∀ {x y}, H.Hom x y → G.Hom (obj x) (obj y)

def MainClaim : Prop :=
  (∀ (G : Type) [Group G],
    ∃ e : {r : G → G → Prop // IsGroupCongruence r} ≃ {N : Subgroup G // N.Normal},
      (∀ r g, g ∈ (e r).1 ↔ r.1 g 1) ∧
      (∀ N a b, (e.symm N).1 a b ↔ a * b⁻¹ ∈ N.1)) ∧
  (∀ (G A : Type) [Group G] [Fintype G] [CommGroup A] (f : G →* A),
    ∀ g : G, (f g) ^ Fintype.card G = 1) ∧
  (∀ (H G : Type) [Group H] [Group G] (F : H →* G) (σ : G → H),
    (∀ g : G, F (σ g) = g) →
    ∃ e : H ≃ (F.ker × G),
      (∀ h : H, (e h).2 = F h) ∧
      (∀ p : F.ker × G, e.symm p = (p.1 : H) * σ p.2)) ∧
  (∀ (H G : SmallGroupoid) (F : GroupoidHom H G) {g₀ g₁ : G.Obj} (g : G.Hom g₀ g₁),
    ∃ e : (Σ h : H.Obj, G.Hom (F.obj h) g₀) ≃ (Σ h : H.Obj, G.Hom (F.obj h) g₁),
      ∀ p, e p = ⟨p.1, G.comp p.2 g⟩) ∧
  (∀ (X Y : Type) (π : Y → X) (σ : X → Y),
    (∀ x : X, π (σ x) = x) →
    Function.Surjective π ∧
    (∀ y₀ y₁ : Y, (∃ _ : π y₀ = π y₁, True) ↔ π y₀ = π y₁) ∧
    (∀ (M : Y → Type)
      (act : ∀ {y₀ y₁ : Y}, π y₀ = π y₁ → M y₀ → M y₁)
      (_ : ∀ (y : Y) (v : M y), act rfl v = v)
      (_ : ∀ {y₀ y₁ y₂ : Y} (h₁ : π y₀ = π y₁) (h₂ : π y₁ = π y₂) (v : M y₀),
        act h₂ (act h₁ v) = act (h₁.trans h₂) v),
      (∀ y : Y, Nonempty (M (σ (π y)) ≃ M y)) ∧
      (∃ e : (∀ x : X, M (σ x)) ≃
          {s : ∀ y : Y, M y // ∀ {y₀ y₁ : Y} (h : π y₀ = π y₁), act h (s y₀) = s y₁},
        (∀ s x, (e s).1 (σ x) = s x) ∧
        (∀ t x, e.symm t x = t.1 (σ x)))))

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2205_02109
