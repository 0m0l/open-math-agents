import Mathlib.Logic.Basic

/-!
# Formalization of MathOverflow 211876: Bilax Functors and Gray's 2-Comma Construction

When `F : A -> C` is a normal lax functor and `G : C -> A` is a normal oplax functor between
strict 2-categories, the composite `G ∘ F` is in general neither lax nor oplax, because `F`
provides lax cells `F(g) ∘ F(f) => F(g ∘ f)` whereas `G` provides oplax cells
`G(k ∘ h) => G(k) ∘ G(h)`. Following the definition proposed in MathOverflow 211876, `G ∘ F`
carries the canonical structure of a normal bilax functor `H : A -> A` with binary intermediates
`[g, f] = G(F(g) ∘ F(f))`, ternary intermediates `[h, g, f] = G(F(h) ∘ F(g) ∘ F(f))`, and two
commuting coherence squares (the lax square and the oplax square).

Our main theorem establishes:
1. Canonical bilax composite: for any normal lax `F : A -> C` and normal oplax `G : C -> A`,
   there is a normal bilax functor `H : A -> A` on object map `G.obj ∘ F.obj` with 1-cell map
   `G.map1 ∘ F.map1`, binary intermediate `G(F(g) ∘ F(f))`, and ternary intermediate
   `G(F(h) ∘ F(g) ∘ F(f))`.
2. Exact embeddings: every normal lax functor embeds as a normal bilax functor with identity
   oplax face, and every normal oplax functor embeds as a normal bilax functor with identity
   lax face.
3. Gray's 2-comma / opclivage bijection: opclivage-preserving assignments `S` from `[F, C]` to
   `[A, G]` are in explicit bijection with bilax unit transformations `η : 1_A => G ∘ F`
   whose oplax-face and lax-face composites agree.
4. Non-degenerate strict separation benchmark: on the 1-object locally posetal strict 2-category
   `mon2Cat` (`Nat`, `+`, `<=`), the normal lax functor `n |-> n * n` and the normal oplax
   functor `0 |-> 0, n+1 |-> n+2` compose to a genuinely bilax functor whose binary intermediate
   at `(1, 1)` is `3`, strictly distinct from both `H(1) + H(1) = 4` (not lax) and `H(1 + 1) = 5`
   (not oplax).
-/

namespace OMA.S_mo_211876

/-- A strict 2-category with objects, 1-cells, 2-cells, vertical and horizontal composition. -/
structure Strict2Cat where
  Obj : Type
  Hom1 : Obj → Obj → Type
  Hom2 : ∀ {A B : Obj}, Hom1 A B → Hom1 A B → Type
  id1 : ∀ A : Obj, Hom1 A A
  comp1 : ∀ {A B C : Obj}, Hom1 B C → Hom1 A B → Hom1 A C
  id1_comp1 : ∀ {A B : Obj} (f : Hom1 A B), comp1 (id1 B) f = f
  comp1_id1 : ∀ {A B : Obj} (f : Hom1 A B), comp1 f (id1 A) = f
  assoc1 : ∀ {A B C D : Obj} (h : Hom1 C D) (g : Hom1 B C) (f : Hom1 A B),
    comp1 (comp1 h g) f = comp1 h (comp1 g f)
  id2 : ∀ {A B : Obj} (f : Hom1 A B), Hom2 f f
  vcomp : ∀ {A B : Obj} {f g h : Hom1 A B}, Hom2 g h → Hom2 f g → Hom2 f h
  id2_vcomp : ∀ {A B : Obj} {f g : Hom1 A B} (α : Hom2 f g), vcomp (id2 g) α = α
  vcomp_id2 : ∀ {A B : Obj} {f g : Hom1 A B} (α : Hom2 f g), vcomp α (id2 f) = α
  vassoc : ∀ {A B : Obj} {f g h k : Hom1 A B} (γ : Hom2 h k) (β : Hom2 g h) (α : Hom2 f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  hcomp : ∀ {A B C : Obj} {f₁ f₂ : Hom1 A B} {g₁ g₂ : Hom1 B C},
    Hom2 g₁ g₂ → Hom2 f₁ f₂ → Hom2 (comp1 g₁ f₁) (comp1 g₂ f₂)
  hcomp_id2 : ∀ {A B C : Obj} (g : Hom1 B C) (f : Hom1 A B),
    hcomp (id2 g) (id2 f) = id2 (comp1 g f)
  interchange : ∀ {A B C : Obj} {f₁ f₂ f₃ : Hom1 A B} {g₁ g₂ g₃ : Hom1 B C}
    (β₂ : Hom2 g₂ g₃) (β₁ : Hom2 g₁ g₂) (α₂ : Hom2 f₂ f₃) (α₁ : Hom2 f₁ f₂),
    vcomp (hcomp β₂ α₂) (hcomp β₁ α₁) = hcomp (vcomp β₂ β₁) (vcomp α₂ α₁)

/-- Transport a 2-cell along equalities of its source and target 1-cells. -/
def cast2 {C : Strict2Cat} {A B : C.Obj} {f₁ f₂ g₁ g₂ : C.Hom1 A B}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (α : C.Hom2 f₁ g₁) : C.Hom2 f₂ g₂ := by
  cases hf
  cases hg
  exact α

/-- A normal lax functor `F : A -> C` between strict 2-categories. -/
structure NormalLaxFunctor (A C : Strict2Cat) where
  obj : A.Obj → C.Obj
  map1 : ∀ {X Y : A.Obj}, A.Hom1 X Y → C.Hom1 (obj X) (obj Y)
  map2 : ∀ {X Y : A.Obj} {f g : A.Hom1 X Y}, A.Hom2 f g → C.Hom2 (map1 f) (map1 g)
  map2_id : ∀ {X Y : A.Obj} (f : A.Hom1 X Y), map2 (A.id2 f) = C.id2 (map1 f)
  map2_vcomp : ∀ {X Y : A.Obj} {f g h : A.Hom1 X Y} (β : A.Hom2 g h) (α : A.Hom2 f g),
    map2 (A.vcomp β α) = C.vcomp (map2 β) (map2 α)
  map1_id : ∀ X : A.Obj, map1 (A.id1 X) = C.id1 (obj X)
  laxComp : ∀ {X Y Z : A.Obj} (g : A.Hom1 Y Z) (f : A.Hom1 X Y),
    C.Hom2 (C.comp1 (map1 g) (map1 f)) (map1 (A.comp1 g f))
  laxComp_nat : ∀ {X Y Z : A.Obj} {f₁ f₂ : A.Hom1 X Y} {g₁ g₂ : A.Hom1 Y Z}
    (β : A.Hom2 g₁ g₂) (α : A.Hom2 f₁ f₂),
    C.vcomp (map2 (A.hcomp β α)) (laxComp g₁ f₁) =
    C.vcomp (laxComp g₂ f₂) (C.hcomp (map2 β) (map2 α))
  laxComp_assoc : ∀ {W X Y Z : A.Obj} (h : A.Hom1 Y Z) (g : A.Hom1 X Y) (f : A.Hom1 W X),
    cast2 (C.assoc1 (map1 h) (map1 g) (map1 f)) (congrArg map1 (A.assoc1 h g f))
      (C.vcomp (laxComp (A.comp1 h g) f) (C.hcomp (laxComp h g) (C.id2 (map1 f)))) =
    C.vcomp (laxComp h (A.comp1 g f)) (C.hcomp (C.id2 (map1 h)) (laxComp g f))

/-- A normal oplax functor `G : C -> A` between strict 2-categories. -/
structure NormalOplaxFunctor (C A : Strict2Cat) where
  obj : C.Obj → A.Obj
  map1 : ∀ {X Y : C.Obj}, C.Hom1 X Y → A.Hom1 (obj X) (obj Y)
  map2 : ∀ {X Y : C.Obj} {f g : C.Hom1 X Y}, C.Hom2 f g → A.Hom2 (map1 f) (map1 g)
  map2_id : ∀ {X Y : C.Obj} (f : C.Hom1 X Y), map2 (C.id2 f) = A.id2 (map1 f)
  map2_vcomp : ∀ {X Y : C.Obj} {f g h : C.Hom1 X Y} (β : C.Hom2 g h) (α : C.Hom2 f g),
    map2 (C.vcomp β α) = A.vcomp (map2 β) (map2 α)
  map1_id : ∀ X : C.Obj, map1 (C.id1 X) = A.id1 (obj X)
  oplaxComp : ∀ {X Y Z : C.Obj} (g : C.Hom1 Y Z) (f : C.Hom1 X Y),
    A.Hom2 (map1 (C.comp1 g f)) (A.comp1 (map1 g) (map1 f))
  oplaxComp_nat : ∀ {X Y Z : C.Obj} {f₁ f₂ : C.Hom1 X Y} {g₁ g₂ : C.Hom1 Y Z}
    (β : C.Hom2 g₁ g₂) (α : C.Hom2 f₁ f₂),
    A.vcomp (A.hcomp (map2 β) (map2 α)) (oplaxComp g₁ f₁) =
    A.vcomp (oplaxComp g₂ f₂) (map2 (C.hcomp β α))
  oplaxComp_assoc : ∀ {W X Y Z : C.Obj} (h : C.Hom1 Y Z) (g : C.Hom1 X Y) (f : C.Hom1 W X),
    cast2 (congrArg map1 (C.assoc1 h g f)) (A.assoc1 (map1 h) (map1 g) (map1 f))
      (A.vcomp (A.hcomp (oplaxComp h g) (A.id2 (map1 f))) (oplaxComp (C.comp1 h g) f)) =
    A.vcomp (A.hcomp (A.id2 (map1 h)) (oplaxComp g f)) (oplaxComp h (C.comp1 g f))

/-- A normal bilax functor `H : A -> C` on object map `obj : A.Obj -> C.Obj` as defined in
MathOverflow 211876: a normal Cat-graph morphism equipped with binary intermediates `[g, f]`,
ternary intermediates `[h, g, f]`, all six natural structure 2-cells, and both the lax
and oplax coherence squares. -/
structure NormalBilaxFunctor (A C : Strict2Cat) (obj : A.Obj → C.Obj) where
  map1 : ∀ {X Y : A.Obj}, A.Hom1 X Y → C.Hom1 (obj X) (obj Y)
  map2 : ∀ {X Y : A.Obj} {f g : A.Hom1 X Y}, A.Hom2 f g → C.Hom2 (map1 f) (map1 g)
  map2_id : ∀ {X Y : A.Obj} (f : A.Hom1 X Y), map2 (A.id2 f) = C.id2 (map1 f)
  map2_vcomp : ∀ {X Y : A.Obj} {f g h : A.Hom1 X Y} (β : A.Hom2 g h) (α : A.Hom2 f g),
    map2 (A.vcomp β α) = C.vcomp (map2 β) (map2 α)
  map1_id : ∀ X : A.Obj, map1 (A.id1 X) = C.id1 (obj X)
  bin : ∀ {X Y Z : A.Obj}, A.Hom1 Y Z → A.Hom1 X Y → C.Hom1 (obj X) (obj Z)
  tern : ∀ {W X Y Z : A.Obj}, A.Hom1 Y Z → A.Hom1 X Y → A.Hom1 W X → C.Hom1 (obj W) (obj Z)
  toOplax : ∀ {X Y Z : A.Obj} (g : A.Hom1 Y Z) (f : A.Hom1 X Y),
    C.Hom2 (bin g f) (C.comp1 (map1 g) (map1 f))
  toLax : ∀ {X Y Z : A.Obj} (g : A.Hom1 Y Z) (f : A.Hom1 X Y),
    C.Hom2 (bin g f) (map1 (A.comp1 g f))
  ternToLeftBin : ∀ {W X Y Z : A.Obj} (h : A.Hom1 Y Z) (g : A.Hom1 X Y) (f : A.Hom1 W X),
    C.Hom2 (tern h g f) (bin (A.comp1 h g) f)
  ternToRightBin : ∀ {W X Y Z : A.Obj} (h : A.Hom1 Y Z) (g : A.Hom1 X Y) (f : A.Hom1 W X),
    C.Hom2 (tern h g f) (bin h (A.comp1 g f))
  ternToLeftComp : ∀ {W X Y Z : A.Obj} (h : A.Hom1 Y Z) (g : A.Hom1 X Y) (f : A.Hom1 W X),
    C.Hom2 (tern h g f) (C.comp1 (bin h g) (map1 f))
  ternToRightComp : ∀ {W X Y Z : A.Obj} (h : A.Hom1 Y Z) (g : A.Hom1 X Y) (f : A.Hom1 W X),
    C.Hom2 (tern h g f) (C.comp1 (map1 h) (bin g f))
  lax_square : ∀ {W X Y Z : A.Obj} (h : A.Hom1 Y Z) (g : A.Hom1 X Y) (f : A.Hom1 W X),
    cast2 rfl (congrArg map1 (A.assoc1 h g f))
      (C.vcomp (toLax (A.comp1 h g) f) (ternToLeftBin h g f)) =
    C.vcomp (toLax h (A.comp1 g f)) (ternToRightBin h g f)
  oplax_square : ∀ {W X Y Z : A.Obj} (h : A.Hom1 Y Z) (g : A.Hom1 X Y) (f : A.Hom1 W X),
    cast2 rfl (C.assoc1 (map1 h) (map1 g) (map1 f))
      (C.vcomp (C.hcomp (toOplax h g) (C.id2 (map1 f))) (ternToLeftComp h g f)) =
    C.vcomp (C.hcomp (C.id2 (map1 h)) (toOplax g f)) (ternToRightComp h g f)

/-- A bilax functor is purely lax when `[g, f] = H(g) ∘ H(f)` and the oplax face is the identity. -/
def IsLaxFaceTrivial {A C : Strict2Cat} {obj : A.Obj → C.Obj}
    (H : NormalBilaxFunctor A C obj) : Prop :=
  ∀ {X Y Z : A.Obj} (g : A.Hom1 Y Z) (f : A.Hom1 X Y),
    ∃ eq : H.bin g f = C.comp1 (H.map1 g) (H.map1 f),
      cast2 eq rfl (H.toOplax g f) = C.id2 (C.comp1 (H.map1 g) (H.map1 f))

/-- A bilax functor is purely oplax when `[g, f] = H(g ∘ f)` and the lax face is the identity. -/
def IsOplaxFaceTrivial {A C : Strict2Cat} {obj : A.Obj → C.Obj}
    (H : NormalBilaxFunctor A C obj) : Prop :=
  ∀ {X Y Z : A.Obj} (g : A.Hom1 Y Z) (f : A.Hom1 X Y),
    ∃ eq : H.bin g f = H.map1 (A.comp1 g f),
      cast2 eq rfl (H.toLax g f) = C.id2 (H.map1 (A.comp1 g f))

/-- A bilax unit transformation `η : 1_A => G ∘ F` for normal lax `F : A -> C` and
normal oplax `G : C -> A`, capturing items (1)-(3) of MathOverflow 211876:
components `η_X : X -> G(F(X))` and 2-cells `η_f : G(F(f)) ∘ η_X => η_Y ∘ f` satisfying
the unit condition and equality of the oplax-face and lax-face composite 2-cells. -/
structure BilaxUnitTrans {A C : Strict2Cat}
    (F : NormalLaxFunctor A C) (G : NormalOplaxFunctor C A) where
  comp : ∀ X : A.Obj, A.Hom1 X (G.obj (F.obj X))
  cell : ∀ {X Y : A.Obj} (f : A.Hom1 X Y),
    A.Hom2 (A.comp1 (G.map1 (F.map1 f)) (comp X)) (A.comp1 (comp Y) f)
  cell_id : ∀ X : A.Obj,
    cast2
      ((congrArg (fun k => A.comp1 k (comp X))
          ((congrArg G.map1 (F.map1_id X)).trans (G.map1_id (F.obj X)))).trans
        (A.id1_comp1 (comp X)))
      (A.comp1_id1 (comp X))
      (cell (A.id1 X)) = A.id2 (comp X)
  cell_bilax : ∀ {X Y Z : A.Obj} (g : A.Hom1 Y Z) (f : A.Hom1 X Y),
    A.vcomp
      (cast2 (A.assoc1 (G.map1 (F.map1 g)) (comp Y) f)
        (A.assoc1 (comp Z) g f)
        (A.hcomp (cell g) (A.id2 f)))
      (A.vcomp
        (cast2 (A.assoc1 (G.map1 (F.map1 g)) (G.map1 (F.map1 f)) (comp X)).symm rfl
          (A.hcomp (A.id2 (G.map1 (F.map1 g))) (cell f)))
        (A.hcomp (G.oplaxComp (F.map1 g) (F.map1 f)) (A.id2 (comp X)))) =
    A.vcomp (cell (A.comp1 g f))
      (A.hcomp (G.map2 (F.laxComp g f)) (A.id2 (comp X)))

/-- An opclivage-preserving assignment `S : [F, C] -> [A, G]` over `A × C` (Gray [G] p. 174
generalized to normal lax `F` and normal oplax `G`): sends `h : F(X) -> W` to `S_obj h : X -> G(W)`
preserving the canonical opcartesian lifts `S_obj h = G(h) ∘ S_obj (id_{F(X)})`, and sends
the base generators `(f, F(f), id)` to `S_mor f` compatibly with identities and `[F, C]` composition. -/
structure OpClivageAssignment {A C : Strict2Cat}
    (F : NormalLaxFunctor A C) (G : NormalOplaxFunctor C A) where
  onObj : ∀ {X : A.Obj} {W : C.Obj}, C.Hom1 (F.obj X) W → A.Hom1 X (G.obj W)
  pres_opclivage : ∀ {X : A.Obj} {W : C.Obj} (h : C.Hom1 (F.obj X) W),
    onObj h = A.comp1 (G.map1 h) (onObj (C.id1 (F.obj X)))
  onBase : ∀ {X Y : A.Obj} (f : A.Hom1 X Y),
    A.Hom2 (onObj (F.map1 f)) (A.comp1 (onObj (C.id1 (F.obj Y))) f)
  onBase_id : ∀ X : A.Obj,
    cast2
      ((pres_opclivage (F.map1 (A.id1 X))).trans
        ((congrArg (fun k => A.comp1 k (onObj (C.id1 (F.obj X))))
            ((congrArg G.map1 (F.map1_id X)).trans (G.map1_id (F.obj X)))).trans
          (A.id1_comp1 (onObj (C.id1 (F.obj X))))))
      (A.comp1_id1 (onObj (C.id1 (F.obj X))))
      (onBase (A.id1 X)) = A.id2 (onObj (C.id1 (F.obj X)))
  onBase_comp : ∀ {X Y Z : A.Obj} (g : A.Hom1 Y Z) (f : A.Hom1 X Y),
    A.vcomp
      (cast2 (A.assoc1 (G.map1 (F.map1 g)) (onObj (C.id1 (F.obj Y))) f)
        (A.assoc1 (onObj (C.id1 (F.obj Z))) g f)
        (A.hcomp (cast2 (pres_opclivage (F.map1 g)) rfl (onBase g)) (A.id2 f)))
      (A.vcomp
        (cast2 (A.assoc1 (G.map1 (F.map1 g)) (G.map1 (F.map1 f)) (onObj (C.id1 (F.obj X)))).symm rfl
          (A.hcomp (A.id2 (G.map1 (F.map1 g)))
            (cast2 (pres_opclivage (F.map1 f)) rfl (onBase f))))
        (A.hcomp (G.oplaxComp (F.map1 g) (F.map1 f)) (A.id2 (onObj (C.id1 (F.obj X)))))) =
    A.vcomp (cast2 (pres_opclivage (F.map1 (A.comp1 g f))) rfl (onBase (A.comp1 g f)))
      (A.hcomp (G.map2 (F.laxComp g f)) (A.id2 (onObj (C.id1 (F.obj X)))))

def IsBijective {α β : Type} (f : α → β) : Prop :=
  ∃ g : β → α, (∀ a : α, g (f a) = a) ∧ (∀ b : β, f (g b) = b)

/-- Concrete 1-object locally posetal strict 2-category `(Nat, +, <=)`. -/
def mon2Cat : Strict2Cat where
  Obj := Unit
  Hom1 := fun _ _ => Nat
  Hom2 := fun m n => PLift (m ≤ n)
  id1 := fun _ => 0
  comp1 := fun g f => g + f
  id1_comp1 := fun f => Nat.zero_add f
  comp1_id1 := fun f => Nat.add_zero f
  assoc1 := fun h g f => Nat.add_assoc h g f
  id2 := fun m => ⟨Nat.le_refl m⟩
  vcomp := fun β α => ⟨Nat.le_trans α.down β.down⟩
  id2_vcomp := fun _ => rfl
  vcomp_id2 := fun _ => rfl
  vassoc := fun _ _ _ => rfl
  hcomp := fun β α => ⟨Nat.add_le_add β.down α.down⟩
  hcomp_id2 := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl

/-- Concrete normal lax functor `n |-> n * n` on `mon2Cat`. -/
def benchLax : NormalLaxFunctor mon2Cat mon2Cat where
  obj := fun _ => ()
  map1 := fun (n : Nat) => n * n
  map2 := fun α => ⟨Nat.mul_le_mul α.down α.down⟩
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  map1_id := fun _ => rfl
  laxComp := fun (g f : Nat) => ⟨by
    show g * g + f * f ≤ (g + f) * (g + f)
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega⟩
  laxComp_nat := fun _ _ => rfl
  laxComp_assoc := fun _ _ _ => rfl

/-- Concrete normal oplax functor `0 |-> 0, n + 1 |-> n + 2` on `mon2Cat`. -/
def benchOplaxMap : Nat → Nat
  | 0 => 0
  | n + 1 => n + 2

def benchOplax : NormalOplaxFunctor mon2Cat mon2Cat where
  obj := fun _ => ()
  map1 := benchOplaxMap
  map2 := fun {_ _ m n} α => ⟨by
    cases m with
    | zero => exact Nat.zero_le _
    | succ m' =>
      cases n with
      | zero => exact absurd α.down (Nat.not_succ_le_zero m')
      | succ n' =>
        dsimp only [benchOplaxMap]
        have h := α.down
        omega⟩
  map2_id := fun _ => rfl
  map2_vcomp := fun _ _ => rfl
  map1_id := fun _ => rfl
  oplaxComp := fun (g f : Nat) => ⟨by
    cases g with
    | zero =>
      show benchOplaxMap (0 + f) ≤ 0 + benchOplaxMap f
      rw [Nat.zero_add, Nat.zero_add]
      exact Nat.le_refl _
    | succ g' =>
      cases f with
      | zero =>
        show benchOplaxMap (g' + 1 + 0) ≤ benchOplaxMap (g' + 1) + 0
        rw [Nat.add_zero, Nat.add_zero]
        exact Nat.le_refl _
      | succ f' =>
        show benchOplaxMap (g' + 1 + (f' + 1)) ≤ benchOplaxMap (g' + 1) + benchOplaxMap (f' + 1)
        have h : g' + 1 + (f' + 1) = (g' + f' + 1) + 1 := by omega
        rw [h]
        dsimp only [benchOplaxMap]
        omega⟩
  oplaxComp_nat := fun _ _ => rfl
  oplaxComp_assoc := fun _ _ _ => rfl

theorem main :
    (∀ (A C : Strict2Cat) (F : NormalLaxFunctor A C) (G : NormalOplaxFunctor C A),
      ∃ H : NormalBilaxFunctor A A (fun X => G.obj (F.obj X)),
        (∀ (X Y : A.Obj) (f : A.Hom1 X Y), H.map1 f = G.map1 (F.map1 f)) ∧
        (∀ (X Y Z : A.Obj) (g : A.Hom1 Y Z) (f : A.Hom1 X Y),
          H.bin g f = G.map1 (C.comp1 (F.map1 g) (F.map1 f))) ∧
        (∀ (W X Y Z : A.Obj) (h : A.Hom1 Y Z) (g : A.Hom1 X Y) (f : A.Hom1 W X),
          H.tern h g f = G.map1 (C.comp1 (C.comp1 (F.map1 h) (F.map1 g)) (F.map1 f)))) ∧
    (∀ (A C : Strict2Cat) (F : NormalLaxFunctor A C),
      ∃ H : NormalBilaxFunctor A C F.obj,
        (∀ (X Y : A.Obj) (f : A.Hom1 X Y), H.map1 f = F.map1 f) ∧
        IsLaxFaceTrivial H) ∧
    (∀ (A C : Strict2Cat) (G : NormalOplaxFunctor A C),
      ∃ H : NormalBilaxFunctor A C G.obj,
        (∀ (X Y : A.Obj) (f : A.Hom1 X Y), H.map1 f = G.map1 f) ∧
        IsOplaxFaceTrivial H) ∧
    (∀ (A C : Strict2Cat) (F : NormalLaxFunctor A C) (G : NormalOplaxFunctor C A),
      ∃ Φ : OpClivageAssignment F G → BilaxUnitTrans F G, IsBijective Φ) ∧
    (∃ H : NormalBilaxFunctor mon2Cat mon2Cat (fun _ => ()),
      (∀ (f : mon2Cat.Hom1 () ()), H.map1 f = benchOplax.map1 (benchLax.map1 f)) ∧
      (∀ (g f : mon2Cat.Hom1 () ()),
        H.bin g f = benchOplax.map1 (mon2Cat.comp1 (benchLax.map1 g) (benchLax.map1 f))) ∧
      ¬ IsLaxFaceTrivial H ∧
      ¬ IsOplaxFaceTrivial H ∧
      H.bin (X := ()) (Y := ()) (Z := ()) (1 : Nat) (1 : Nat) = (3 : Nat) ∧
      mon2Cat.comp1 (H.map1 (X := ()) (Y := ()) (1 : Nat))
        (H.map1 (X := ()) (Y := ()) (1 : Nat)) = (4 : Nat) ∧
      H.map1 (X := ()) (Y := ()) (mon2Cat.comp1 (A := ()) (B := ()) (C := ()) (1 : Nat) (1 : Nat)) =
        (5 : Nat)) := by
  sorry

end OMA.S_mo_211876
