import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_362436

/-!
# *-Autonomous Structure of `Sup` and the Self-Duality Obstruction for `Set` / `Pres` (MO #362436)

Formalization of MathOverflow #362436 (*Can we make `Pres` \*-autonomous?*):
- **Part 1 (`Sup` is a `*-autonomous` category)**:
  - Complete lattices (`SupLat`) and supremum-preserving maps (`SupHom`), with opposite sup-lattice
    `opSupLat P` (`P^op`), right adjoint functor `rightAdj : SupHom P Q → SupHom Q^op P^op`,
    internal Hom `ihom P Q` (`[P, Q]`), dualizing object `dualObj` (`Prop^op`), and tensor product
    `tensor P Q := opSupLat (ihom P (opSupLat Q))` (`[P, Q^op]^op`).
  - **(1a) Contravariant involution**: `rightAdj` preserves identities, reverses composition, and
    satisfies `rightAdj (rightAdj f) = f` (up to `opSupLat (opSupLat P) = P`).
  - **(1b) Dualizing object**: For every `P : SupLat`, `[P, Prop^op]` is isomorphic in `Sup` to `P^op`.
  - **(1c) Tensor-Hom adjunction**: For every `P Q R : SupLat`,
    `SupHom (tensor P Q) R ≃ SupHom P (ihom Q R)`.
- **Part 2 (Categorical Obstruction in `Pres` — `Set` is not self-dual)**:
  - Any contravariant equivalence `F : Set^op ≃ Set` (i.e., `Type` with functions) is impossible:
    `Unit` is terminal in `Set` so `F Unit` must be initial (hence empty), forcing at most one
    morphism `F Bool → F Unit`, contradicting the two distinct morphisms `Unit → Bool`.
- **Part 3 (Concrete Non-Degenerate Witnesses)**:
  - Concrete non-trivial `SupLat` (`boolSupLat`, `false < true`) witnessing nontriviality of
    `Sup` (`false ≠ true`, `opSupLat` reverses order) alongside the concrete `Set` obstruction.
-/

/-- A complete lattice (sup-lattice): a poset with all arbitrary suprema. -/
structure SupLat where
  P : Type
  le : P → P → Prop
  le_refl : ∀ x : P, le x x
  le_trans : ∀ {x y z : P}, le x y → le y z → le x z
  le_antisymm : ∀ {x y : P}, le x y → le y x → x = y
  sSup : (P → Prop) → P
  le_sSup : ∀ (S : P → Prop) (x : P), S x → le x (sSup S)
  sSup_le : ∀ (S : P → Prop) (b : P), (∀ x : P, S x → le x b) → le (sSup S) b

/-- A supremum-preserving map between sup-lattices (morphism in `Sup`). -/
structure SupHom (P Q : SupLat) where
  fn : P.P → Q.P
  map_sSup : ∀ S : P.P → Prop, fn (P.sSup S) = Q.sSup (fun y => ∃ x : P.P, S x ∧ fn x = y)

/-- Identity morphism in `Sup`. -/
def idSupHom (P : SupLat) : SupHom P P where
  fn x := x
  map_sSup S := by
    apply P.le_antisymm
    · apply P.sSup_le
      intro x hx
      exact P.le_sSup _ x ⟨x, hx, rfl⟩
    · apply P.sSup_le
      intro y ⟨x, hx, hxy⟩
      rw [← hxy]
      exact P.le_sSup S x hx

/-- Composition of morphisms in `Sup`. -/
def compSupHom {P Q R : SupLat} (g : SupHom Q R) (f : SupHom P Q) : SupHom P R where
  fn x := g.fn (f.fn x)
  map_sSup S := by
    rw [f.map_sSup, g.map_sSup]
    apply R.le_antisymm
    · apply R.sSup_le
      intro z ⟨y, ⟨x, hx, hxy⟩, hyz⟩
      rw [← hxy] at hyz
      exact R.le_sSup _ z ⟨x, hx, hyz⟩
    · apply R.sSup_le
      intro z ⟨x, hx, hxz⟩
      exact R.le_sSup _ z ⟨f.fn x, ⟨x, hx, rfl⟩, hxz⟩

/-- Opposite sup-lattice `P^op`, with `sSup_op S = sInf S = ⋁ { b | ∀ x ∈ S, b ≤ x }`. -/
def opSupLat (P : SupLat) : SupLat where
  P := P.P
  le x y := P.le y x
  le_refl := P.le_refl
  le_trans h1 h2 := P.le_trans h2 h1
  le_antisymm h1 h2 := P.le_antisymm h2 h1
  sSup S := P.sSup (fun b => ∀ x : P.P, S x → P.le b x)
  le_sSup _ x hx := P.sSup_le _ x (fun _ hb => hb x hx)
  sSup_le _ b hb := P.le_sSup _ b hb

/-- Right adjoint `f* : Q^op → P^op` of `f : P → Q`, given by `f*(y) = ⋁ { x | f x ≤ y }`. -/
def rightAdj {P Q : SupLat} (f : SupHom P Q) : SupHom (opSupLat Q) (opSupLat P) where
  fn y := P.sSup (fun x => Q.le (f.fn x) y)
  map_sSup S := by
    have hmono : ∀ {x y : P.P}, P.le x y → Q.le (f.fn x) (f.fn y) := by
      intro x y h
      have hy : y = P.sSup (fun z => z = x ∨ z = y) := by
        apply P.le_antisymm
        · exact P.le_sSup _ y (Or.inr rfl)
        · apply P.sSup_le
          intro z hz
          cases hz with
          | inl hzx => rw [hzx]; exact h
          | inr hzy => rw [hzy]; exact P.le_refl y
      rw [hy, f.map_sSup]
      exact Q.le_sSup _ (f.fn x) ⟨x, Or.inl rfl, rfl⟩
    apply P.le_antisymm
    · apply P.sSup_le
      intro x hx
      apply P.le_sSup
      intro z ⟨y, hy, hyz⟩
      rw [← hyz]
      apply P.le_sSup
      exact Q.le_trans hx (Q.sSup_le _ y (fun _ hc => hc y hy))
    · apply P.sSup_le
      intro b hb
      apply P.le_sSup
      change Q.le (f.fn b) (Q.sSup (fun c => ∀ y : Q.P, S y → Q.le c y))
      apply Q.le_sSup
      intro y hy
      have hbf : P.le b (P.sSup (fun x => Q.le (f.fn x) y)) :=
        hb (P.sSup (fun x => Q.le (f.fn x) y)) ⟨y, hy, rfl⟩
      have h1 : Q.le (f.fn b) (f.fn (P.sSup (fun x => Q.le (f.fn x) y))) := hmono hbf
      rw [f.map_sSup] at h1
      exact Q.le_trans h1 (Q.sSup_le _ y (fun _ ⟨x, hx, hxz⟩ => hxz ▸ hx))

/-- Internal Hom `[P, Q]` in `Sup` (pointwise order and pointwise supremum). -/
def ihom (P Q : SupLat) : SupLat where
  P := SupHom P Q
  le f g := ∀ x : P.P, Q.le (f.fn x) (g.fn x)
  le_refl f x := Q.le_refl (f.fn x)
  le_trans h1 h2 x := Q.le_trans (h1 x) (h2 x)
  le_antisymm := fun {f g} h1 h2 => by
    cases f; cases g
    simp only [SupHom.mk.injEq]
    funext x
    exact Q.le_antisymm (h1 x) (h2 x)
  sSup S :=
    { fn := fun x => Q.sSup (fun y => ∃ f : SupHom P Q, S f ∧ f.fn x = y)
      map_sSup := fun T => by
        apply Q.le_antisymm
        · apply Q.sSup_le
          intro y ⟨f, hf, hfy⟩
          rw [← hfy, f.map_sSup]
          apply Q.sSup_le
          intro z ⟨x, hx, hxz⟩
          apply Q.le_trans _ (Q.le_sSup _ (Q.sSup (fun w => ∃ g : SupHom P Q, S g ∧ g.fn x = w)) ⟨x, hx, rfl⟩)
          rw [← hxz]
          exact Q.le_sSup _ (f.fn x) ⟨f, hf, rfl⟩
        · apply Q.sSup_le
          intro z ⟨x, hx, hxz⟩
          rw [← hxz]
          apply Q.sSup_le
          intro w ⟨f, hf, hfw⟩
          rw [← hfw]
          have hle : Q.le (f.fn x) (f.fn (P.sSup T)) := by
            have hy : P.sSup T = P.sSup (fun u => u = x ∨ u = P.sSup T) := by
              apply P.le_antisymm
              · exact P.le_sSup _ (P.sSup T) (Or.inr rfl)
              · apply P.sSup_le
                intro u hu
                cases hu with
                | inl hux => rw [hux]; exact P.le_sSup T x hx
                | inr hut => rw [hut]; exact P.le_refl _
            rw [hy, f.map_sSup]
            exact Q.le_sSup _ (f.fn x) ⟨x, Or.inl rfl, rfl⟩
          exact Q.le_trans hle (Q.le_sSup _ (f.fn (P.sSup T)) ⟨f, hf, rfl⟩) }
  le_sSup _ f hf x := Q.le_sSup _ (f.fn x) ⟨f, hf, rfl⟩
  sSup_le _ b hb x := Q.sSup_le _ (b.fn x) (fun _ ⟨f, hf, hfy⟩ => hfy ▸ hb f hf x)

/-- The subobject classifier `Ω = Prop` as a sup-lattice (`a ≤ b := a → b`, `sSup S := ∃ a, S a ∧ a`). -/
def propSupLat : SupLat where
  P := Prop
  le a b := a → b
  le_refl _ h := h
  le_trans h1 h2 h := h2 (h1 h)
  le_antisymm h1 h2 := propext ⟨h1, h2⟩
  sSup S := ∃ a : Prop, S a ∧ a
  le_sSup _ a ha h := ⟨a, ha, h⟩
  sSup_le _ _ hb := fun ⟨a, ha, h⟩ => hb a ha h

/-- Dualizing object `Ω^op = Prop^op` in `Sup`. -/
def dualObj : SupLat := opSupLat propSupLat

/-- Tensor product in `Sup`: `P ⊗ Q = [P, Q^op]^op`. -/
def tensor (P Q : SupLat) : SupLat :=
  opSupLat (ihom P (opSupLat Q))

/-- A contravariant equivalence between `Set` (types and functions) and itself (`Set^op ≃ Set`). -/
structure SetSelfDuality where
  F : Type → Type
  map : ∀ {A B : Type}, (A → B) → (F B → F A)
  map_id : ∀ A : Type, map (id : A → A) = id
  map_comp : ∀ {A B C : Type} (g : B → C) (f : A → B), map (g ∘ f) = map f ∘ map g
  G : Type → Type
  G_map : ∀ {A B : Type}, (A → B) → (G B → G A)
  homEquiv : ∀ A B : Type, (A → B) ≃ (F B → F A)
  homEquiv_apply : ∀ {A B : Type} (f : A → B), homEquiv A B f = map f

/-- Main theorem of MO #362436:
1. `Sup` is a `*-autonomous` category:
   - `(1a)` `rightAdj` is a strict contravariant involution (`rightAdj id = id`,
     `rightAdj (g ∘ f) = rightAdj f ∘ rightAdj g`, `rightAdj (rightAdj f) = f`).
   - `(1b)` `dualObj = Prop^op` is a dualizing object: `[P, Prop^op] ≅ P^op` in `Sup` for all `P`.
   - `(1c)` Tensor-Hom adjunction: `SupHom (tensor P Q) R ≃ SupHom P (ihom Q R)` for all `P, Q, R`.
2. Categorical obstruction in `Pres`: `Set` admits no contravariant self-duality `Set^op ≃ Set`.
3. Concrete non-degenerate `SupLat` witness (`false < true`) whose `opSupLat` strictly reverses order. -/
theorem main :
    -- (1a) Contravariant involution on `Sup`
    (∀ P : SupLat, rightAdj (idSupHom P) = idSupHom (opSupLat P)) ∧
    (∀ (P Q R : SupLat) (g : SupHom Q R) (f : SupHom P Q),
      rightAdj (compSupHom g f) = compSupHom (rightAdj f) (rightAdj g)) ∧
    (∀ (P Q : SupLat) (f : SupHom P Q) (x : P.P),
      (rightAdj (rightAdj f)).fn x = f.fn x) ∧
    -- (1b) Dualizing object `Prop^op`: `[P, Prop^op] ≅ P^op` in `Sup`
    (∀ P : SupLat,
      ∃ (toOp : SupHom (ihom P dualObj) (opSupLat P))
        (fromOp : SupHom (opSupLat P) (ihom P dualObj)),
        compSupHom fromOp toOp = idSupHom (ihom P dualObj) ∧
        compSupHom toOp fromOp = idSupHom (opSupLat P)) ∧
    -- (1c) `*-Autonomous` Tensor-Hom adjunction `SupHom (P ⊗ Q) R ≃ SupHom P [Q, R]`
    (∀ P Q R : SupLat, Nonempty (SupHom (tensor P Q) R ≃ SupHom P (ihom Q R))) ∧
    -- (2) Obstruction: `Set` is not self-dual (`¬ Nonempty SetSelfDuality`)
    (¬ Nonempty SetSelfDuality) ∧
    -- (3) Concrete non-degenerate `SupLat` witness with strict order reversal under `opSupLat`
    (∃ (P : SupLat) (a b : P.P),
      a ≠ b ∧ P.le a b ∧ ¬ P.le b a ∧ (opSupLat P).le b a ∧ ¬ (opSupLat P).le a b) := by
  sorry

end OMA.S_mo_362436
