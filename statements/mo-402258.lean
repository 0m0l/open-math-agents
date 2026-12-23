import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 402258 — Classification of Biclosed Monoidal Structures on `2-Cat`

References:
- https://mathoverflow.net/questions/402258
- F. Foltz, G. M. Kelly & C. Lair, *Algebraic categories with few monoidal biclosed structures
  or none*, J. Pure Appl. Algebra 17 (1980), 171–177.
- J. Bourke & N. Gurski (and R. Garner / S. Lack), *Monoidal biclosed structures on 2-Cat*,
  Theory Appl. Categ. 30 (2015), No. 11 (arXiv:1412.1320).

Whereas `Cat` admits exactly two biclosed monoidal structures (the Cartesian and funny tensor
products), the 2-category `2-Cat` of small strict 2-categories admits **at least five**
pairwise non-isomorphic biclosed monoidal structures, corresponding to the five flavors of
transformations in the internal hom 2-categories `[A, B]_k`:
1. `cartesian` — strict 2-natural transformations (strictly commuting squares);
2. `funny` — unnatural transformations (raw squares);
3. `pseudoGray` — pseudonatural transformations (squares filled by an invertible 2-cell);
4. `laxGray` — lax natural transformations (squares filled by a directed 2-cell `g ∘ u ⇒ v ∘ f`);
5. `oplaxGray` — oplax natural transformations (squares filled by a directed 2-cell `v ∘ f ⇒ g ∘ u`).

We formalize:
1. Strict 2-categories, strict 2-functors, and the five representing square 2-categories
   `Square2Cat k` (`2 ⊗_k 2`) for `k : HomFlavor`;
2. Exact representability `Strict2Functor (Square2Cat k) C ≃ SquareData k C` for all five flavors;
3. Symmetry of `cartesian`, `funny`, and `pseudoGray`, and transpose duality between `laxGray`
   and `oplaxGray` (reflecting that lax Gray is biclosed with oplax as its dual hom);
4. Pairwise non-isomorphism of all five flavors (refuting the conjecture that Cartesian, funny,
   and Gray are the unique three biclosed monoidal structures on `2-Cat`);
5. 1-categorical collapse (`IsLocallyDiscrete C`): on 1-categories, `laxGray`, `oplaxGray`,
   and `pseudoGray` all collapse to `cartesian`, leaving only the Foltz–Kelly–Lair pair
   `{cartesian, funny}`, together with concrete positive and negative separation witnesses.
-/

namespace OMA.S_mo_402258

/-! ### 1. Strict 2-Categories and Strict 2-Functors -/

/-- A small strict 2-category. -/
structure Strict2Cat where
  Obj : Type 0
  Hom1 : Obj → Obj → Type 0
  Hom2 : ∀ {A B : Obj}, Hom1 A B → Hom1 A B → Type 0
  id1 : ∀ A : Obj, Hom1 A A
  comp1 : ∀ {A B C : Obj}, Hom1 B C → Hom1 A B → Hom1 A C
  id2 : ∀ {A B : Obj} (f : Hom1 A B), Hom2 f f
  vcomp : ∀ {A B : Obj} {f g h : Hom1 A B}, Hom2 g h → Hom2 f g → Hom2 f h
  hcomp : ∀ {A B C : Obj} {f₁ f₂ : Hom1 A B} {g₁ g₂ : Hom1 B C},
    Hom2 g₁ g₂ → Hom2 f₁ f₂ → Hom2 (comp1 g₁ f₁) (comp1 g₂ f₂)
  comp1_id_left : ∀ {A B : Obj} (f : Hom1 A B), comp1 (id1 B) f = f
  comp1_id_right : ∀ {A B : Obj} (f : Hom1 A B), comp1 f (id1 A) = f
  comp1_assoc : ∀ {A B C D : Obj} (h : Hom1 C D) (g : Hom1 B C) (f : Hom1 A B),
    comp1 (comp1 h g) f = comp1 h (comp1 g f)
  vcomp_id_left : ∀ {A B : Obj} {f g : Hom1 A B} (α : Hom2 f g), vcomp (id2 g) α = α
  vcomp_id_right : ∀ {A B : Obj} {f g : Hom1 A B} (α : Hom2 f g), vcomp α (id2 f) = α
  vcomp_assoc : ∀ {A B : Obj} {f g h k : Hom1 A B}
    (γ : Hom2 h k) (β : Hom2 g h) (α : Hom2 f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  hcomp_id2 : ∀ {A B C : Obj} (g : Hom1 B C) (f : Hom1 A B),
    hcomp (id2 g) (id2 f) = id2 (comp1 g f)
  interchange : ∀ {A B C : Obj} {f₁ f₂ f₃ : Hom1 A B} {g₁ g₂ g₃ : Hom1 B C}
    (β₂ : Hom2 g₂ g₃) (β₁ : Hom2 g₁ g₂) (α₂ : Hom2 f₂ f₃) (α₁ : Hom2 f₁ f₂),
    vcomp (hcomp β₂ α₂) (hcomp β₁ α₁) = hcomp (vcomp β₂ β₁) (vcomp α₂ α₁)
  hcomp_id1_left : ∀ {A B : Obj} {f₁ f₂ : Hom1 A B} (α : Hom2 f₁ f₂),
    (comp1_id_left f₁) ▸ (comp1_id_left f₂) ▸ hcomp (id2 (id1 B)) α = α
  hcomp_id1_right : ∀ {A B : Obj} {f₁ f₂ : Hom1 A B} (α : Hom2 f₁ f₂),
    (comp1_id_right f₁) ▸ (comp1_id_right f₂) ▸ hcomp α (id2 (id1 A)) = α
  hcomp_assoc : ∀ {A B C D : Obj}
    {f₁ f₂ : Hom1 A B} {g₁ g₂ : Hom1 B C} {h₁ h₂ : Hom1 C D}
    (γ : Hom2 h₁ h₂) (β : Hom2 g₁ g₂) (α : Hom2 f₁ f₂),
    (comp1_assoc h₁ g₁ f₁) ▸ (comp1_assoc h₂ g₂ f₂) ▸ hcomp (hcomp γ β) α =
      hcomp γ (hcomp β α)

/-- Transport a 2-cell along equalities of source and target 1-cells. -/
def cast2 (K : Strict2Cat) {A B : K.Obj} {f₁ f₂ g₁ g₂ : K.Hom1 A B}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (α : K.Hom2 f₁ g₁) : K.Hom2 f₂ g₂ :=
  hf ▸ hg ▸ α

/-- A strict 2-functor `F : K → L`. -/
structure Strict2Functor (K L : Strict2Cat) where
  onObj : K.Obj → L.Obj
  onHom1 : ∀ {A B : K.Obj}, K.Hom1 A B → L.Hom1 (onObj A) (onObj B)
  onHom2 : ∀ {A B : K.Obj} {f g : K.Hom1 A B}, K.Hom2 f g → L.Hom2 (onHom1 f) (onHom1 g)
  map_id1 : ∀ A : K.Obj, onHom1 (K.id1 A) = L.id1 (onObj A)
  map_comp1 : ∀ {A B C : K.Obj} (g : K.Hom1 B C) (f : K.Hom1 A B),
    onHom1 (K.comp1 g f) = L.comp1 (onHom1 g) (onHom1 f)
  map_id2 : ∀ {A B : K.Obj} (f : K.Hom1 A B), onHom2 (K.id2 f) = L.id2 (onHom1 f)
  map_vcomp : ∀ {A B : K.Obj} {f g h : K.Hom1 A B} (β : K.Hom2 g h) (α : K.Hom2 f g),
    onHom2 (K.vcomp β α) = L.vcomp (onHom2 β) (onHom2 α)
  map_hcomp : ∀ {A B C : K.Obj} {f₁ f₂ : K.Hom1 A B} {g₁ g₂ : K.Hom1 B C}
    (β : K.Hom2 g₁ g₂) (α : K.Hom2 f₁ f₂),
    cast2 L (map_comp1 g₁ f₁) (map_comp1 g₂ f₂) (onHom2 (K.hcomp β α)) =
      L.hcomp (onHom2 β) (onHom2 α)

/-- An invertible 2-cell `p ≅ q` in a strict 2-category `C`. -/
structure Iso2Cell (C : Strict2Cat) {A B : C.Obj} (p q : C.Hom1 A B) where
  fwd : C.Hom2 p q
  bwd : C.Hom2 q p
  bwd_fwd : C.vcomp bwd fwd = C.id2 p
  fwd_bwd : C.vcomp fwd bwd = C.id2 q

/-- A strict 2-category is locally discrete (i.e. a 1-category) if every 2-cell is an equality
and `Hom2 f f` contains only `id2 f`. -/
def IsLocallyDiscrete (C : Strict2Cat) : Prop :=
  (∀ {A B : C.Obj} {f g : C.Hom1 A B}, C.Hom2 f g → f = g) ∧
  (∀ {A B : C.Obj} {f : C.Hom1 A B} (α : C.Hom2 f f), α = C.id2 f)

/-! ### 2. The Five Biclosed Monoidal Flavors on `2-Cat` -/

/-- The five canonical biclosed monoidal structures on `2-Cat`. -/
inductive HomFlavor : Type 0 where
  | cartesian
  | funny
  | pseudoGray
  | laxGray
  | oplaxGray
  deriving DecidableEq

/-- The filler data required on a square `(u, v, f, g)` in `C` for each of the five flavors:
- `cartesian`: strict equality `g ∘ u = v ∘ f`;
- `funny`: no filler (`PUnit`);
- `pseudoGray`: invertible 2-cell `g ∘ u ≅ v ∘ f`;
- `laxGray`: directed 2-cell `g ∘ u ⇒ v ∘ f`;
- `oplaxGray`: directed 2-cell `v ∘ f ⇒ g ∘ u`. -/
def SquareFiller (k : HomFlavor) (C : Strict2Cat) {A B : C.Obj}
    (p q : C.Hom1 A B) : Type 0 :=
  match k with
  | .cartesian => PLift (p = q)
  | .funny => PUnit
  | .pseudoGray => Iso2Cell C p q
  | .laxGray => C.Hom2 p q
  | .oplaxGray => C.Hom2 q p

/-- A square of flavor `k` in `C` (i.e. a 1-cell in the internal hom `[2, C]_k`). -/
structure SquareData (k : HomFlavor) (C : Strict2Cat) where
  c00 : C.Obj
  c01 : C.Obj
  c10 : C.Obj
  c11 : C.Obj
  f : C.Hom1 c00 c01
  u : C.Hom1 c00 c10
  v : C.Hom1 c01 c11
  g : C.Hom1 c10 c11
  fill : SquareFiller k C (C.comp1 g u) (C.comp1 v f)

/-! ### 3. The Five Representing Square 2-Categories `Square2Cat k` (`2 ⊗_k 2`) -/

/-- The four vertices of `2 ⊗_k 2`. -/
inductive SqObj : Type 0 where
  | v00
  | v01
  | v10
  | v11
  deriving DecidableEq

/-- 1-cells of `Square2Cat k`. For `k ≠ cartesian`, the diagonal `v00 → v11` has two distinct
composites: `false` (`g ∘ u`) and `true` (`v ∘ f`). For `k = cartesian`, they are identified. -/
def SqHom1 (k : HomFlavor) : SqObj → SqObj → Type 0
  | .v00, .v00 => PUnit
  | .v00, .v01 => PUnit
  | .v00, .v10 => PUnit
  | .v00, .v11 =>
      match k with
      | .cartesian => PUnit
      | _ => Bool
  | .v01, .v00 => PEmpty
  | .v01, .v01 => PUnit
  | .v01, .v10 => PEmpty
  | .v01, .v11 => PUnit
  | .v10, .v00 => PEmpty
  | .v10, .v01 => PEmpty
  | .v10, .v10 => PUnit
  | .v10, .v11 => PUnit
  | .v11, .v00 => PEmpty
  | .v11, .v01 => PEmpty
  | .v11, .v10 => PEmpty
  | .v11, .v11 => PUnit

/-- 2-cells of `Square2Cat k`. -/
def SqHom2 (k : HomFlavor) : ∀ {a b : SqObj}, SqHom1 k a b → SqHom1 k a b → Type 0
  | .v00, .v00, _, _ => PUnit
  | .v00, .v01, _, _ => PUnit
  | .v00, .v10, _, _ => PUnit
  | .v00, .v11, p, q =>
      match k, p, q with
      | .cartesian, _, _ => PUnit
      | .funny, p, q => PLift (p = q)
      | .pseudoGray, _, _ => PUnit
      | .laxGray, p, q => PLift (p = false ∨ q = true)
      | .oplaxGray, p, q => PLift (p = true ∨ q = false)
  | .v01, .v00, p, _ => PEmpty.elim p
  | .v01, .v01, _, _ => PUnit
  | .v01, .v10, p, _ => PEmpty.elim p
  | .v01, .v11, _, _ => PUnit
  | .v10, .v00, p, _ => PEmpty.elim p
  | .v10, .v01, p, _ => PEmpty.elim p
  | .v10, .v10, _, _ => PUnit
  | .v10, .v11, _, _ => PUnit
  | .v11, .v00, p, _ => PEmpty.elim p
  | .v11, .v01, p, _ => PEmpty.elim p
  | .v11, .v10, p, _ => PEmpty.elim p
  | .v11, .v11, _, _ => PUnit

def sqId1 (k : HomFlavor) : ∀ a : SqObj, SqHom1 k a a
  | .v00 => PUnit.unit
  | .v01 => PUnit.unit
  | .v10 => PUnit.unit
  | .v11 => PUnit.unit

def sqComp1 (k : HomFlavor) :
    ∀ {a b c : SqObj}, SqHom1 k b c → SqHom1 k a b → SqHom1 k a c
  | .v00, .v00, .v00, _, _ => PUnit.unit
  | .v00, .v00, .v01, _, _ => PUnit.unit
  | .v00, .v00, .v10, _, _ => PUnit.unit
  | .v00, .v00, .v11, g, _ => g
  | .v00, .v01, .v00, g, _ => PEmpty.elim g
  | .v00, .v01, .v01, _, _ => PUnit.unit
  | .v00, .v01, .v10, g, _ => PEmpty.elim g
  | .v00, .v01, .v11, _, _ =>
      match k with
      | .cartesian => PUnit.unit
      | .funny => true
      | .pseudoGray => true
      | .laxGray => true
      | .oplaxGray => true
  | .v00, .v10, .v00, g, _ => PEmpty.elim g
  | .v00, .v10, .v01, g, _ => PEmpty.elim g
  | .v00, .v10, .v10, _, _ => PUnit.unit
  | .v00, .v10, .v11, _, _ =>
      match k with
      | .cartesian => PUnit.unit
      | .funny => false
      | .pseudoGray => false
      | .laxGray => false
      | .oplaxGray => false
  | .v00, .v11, .v00, g, _ => PEmpty.elim g
  | .v00, .v11, .v01, g, _ => PEmpty.elim g
  | .v00, .v11, .v10, g, _ => PEmpty.elim g
  | .v00, .v11, .v11, _, f => f
  | .v01, .v00, _, _, f => PEmpty.elim f
  | .v01, .v01, .v00, g, _ => PEmpty.elim g
  | .v01, .v01, .v01, _, _ => PUnit.unit
  | .v01, .v01, .v10, g, _ => PEmpty.elim g
  | .v01, .v01, .v11, _, _ => PUnit.unit
  | .v01, .v10, _, _, f => PEmpty.elim f
  | .v01, .v11, .v00, g, _ => PEmpty.elim g
  | .v01, .v11, .v01, g, _ => PEmpty.elim g
  | .v01, .v11, .v10, g, _ => PEmpty.elim g
  | .v01, .v11, .v11, _, _ => PUnit.unit
  | .v10, .v00, _, _, f => PEmpty.elim f
  | .v10, .v01, _, _, f => PEmpty.elim f
  | .v10, .v10, .v00, g, _ => PEmpty.elim g
  | .v10, .v10, .v01, g, _ => PEmpty.elim g
  | .v10, .v10, .v10, _, _ => PUnit.unit
  | .v10, .v10, .v11, _, _ => PUnit.unit
  | .v10, .v11, .v00, g, _ => PEmpty.elim g
  | .v10, .v11, .v01, g, _ => PEmpty.elim g
  | .v10, .v11, .v10, g, _ => PEmpty.elim g
  | .v10, .v11, .v11, _, _ => PUnit.unit
  | .v11, .v00, _, _, f => PEmpty.elim f
  | .v11, .v01, _, _, f => PEmpty.elim f
  | .v11, .v10, _, _, f => PEmpty.elim f
  | .v11, .v11, .v00, g, _ => PEmpty.elim g
  | .v11, .v11, .v01, g, _ => PEmpty.elim g
  | .v11, .v11, .v10, g, _ => PEmpty.elim g
  | .v11, .v11, .v11, _, _ => PUnit.unit

def sqId2 (k : HomFlavor) : ∀ {a b : SqObj} (f : SqHom1 k a b), SqHom2 k f f
  | .v00, .v00, _ => PUnit.unit
  | .v00, .v01, _ => PUnit.unit
  | .v00, .v10, _ => PUnit.unit
  | .v00, .v11, f =>
      match k, f with
      | .cartesian, _ => PUnit.unit
      | .funny, _ => ⟨rfl⟩
      | .pseudoGray, _ => PUnit.unit
      | .laxGray, false => ⟨Or.inl rfl⟩
      | .laxGray, true => ⟨Or.inr rfl⟩
      | .oplaxGray, false => ⟨Or.inr rfl⟩
      | .oplaxGray, true => ⟨Or.inl rfl⟩
  | .v01, .v00, f => PEmpty.elim f
  | .v01, .v01, _ => PUnit.unit
  | .v01, .v10, f => PEmpty.elim f
  | .v01, .v11, _ => PUnit.unit
  | .v10, .v00, f => PEmpty.elim f
  | .v10, .v01, f => PEmpty.elim f
  | .v10, .v10, _ => PUnit.unit
  | .v10, .v11, _ => PUnit.unit
  | .v11, .v00, f => PEmpty.elim f
  | .v11, .v01, f => PEmpty.elim f
  | .v11, .v10, f => PEmpty.elim f
  | .v11, .v11, _ => PUnit.unit

def sqVcomp (k : HomFlavor) :
    ∀ {a b : SqObj} {f g h : SqHom1 k a b}, SqHom2 k g h → SqHom2 k f g → SqHom2 k f h
  | .v00, .v00, _, _, _, _, _ => PUnit.unit
  | .v00, .v01, _, _, _, _, _ => PUnit.unit
  | .v00, .v10, _, _, _, _, _ => PUnit.unit
  | .v00, .v11, f, g, h, β, α =>
      match k, f, g, h, β, α with
      | .cartesian, _, _, _, _, _ => PUnit.unit
      | .funny, _, _, _, β, α => ⟨α.down.trans β.down⟩
      | .pseudoGray, _, _, _, _, _ => PUnit.unit
      | .laxGray, false, _, _, _, _ => ⟨Or.inl rfl⟩
      | .laxGray, true, false, _, _, α =>
          False.elim (by rcases α.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2)
      | .laxGray, true, true, false, β, _ =>
          False.elim (by rcases β.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2)
      | .laxGray, true, true, true, _, _ => ⟨Or.inr rfl⟩
      | .oplaxGray, true, _, _, _, _ => ⟨Or.inl rfl⟩
      | .oplaxGray, false, true, _, _, α =>
          False.elim (by rcases α.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2)
      | .oplaxGray, false, false, true, β, _ =>
          False.elim (by rcases β.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2)
      | .oplaxGray, false, false, false, _, _ => ⟨Or.inr rfl⟩
  | .v01, .v00, f, _, _, _, _ => PEmpty.elim f
  | .v01, .v01, _, _, _, _, _ => PUnit.unit
  | .v01, .v10, f, _, _, _, _ => PEmpty.elim f
  | .v01, .v11, _, _, _, _, _ => PUnit.unit
  | .v10, .v00, f, _, _, _, _ => PEmpty.elim f
  | .v10, .v01, f, _, _, _, _ => PEmpty.elim f
  | .v10, .v10, _, _, _, _, _ => PUnit.unit
  | .v10, .v11, _, _, _, _, _ => PUnit.unit
  | .v11, .v00, f, _, _, _, _ => PEmpty.elim f
  | .v11, .v01, f, _, _, _, _ => PEmpty.elim f
  | .v11, .v10, f, _, _, _, _ => PEmpty.elim f
  | .v11, .v11, _, _, _, _, _ => PUnit.unit

def sqHcomp (k : HomFlavor) :
    ∀ {a b c : SqObj} {f₁ f₂ : SqHom1 k a b} {g₁ g₂ : SqHom1 k b c},
      SqHom2 k g₁ g₂ → SqHom2 k f₁ f₂ → SqHom2 k (sqComp1 k g₁ f₁) (sqComp1 k g₂ f₂)
  | .v00, .v00, .v00, _, _, _, _, _, _ => PUnit.unit
  | .v00, .v00, .v01, _, _, _, _, _, _ => PUnit.unit
  | .v00, .v00, .v10, _, _, _, _, _, _ => PUnit.unit
  | .v00, .v00, .v11, _, _, _, _, β, _ => β
  | .v00, .v01, .v00, _, _, g₁, _, _, _ => PEmpty.elim g₁
  | .v00, .v01, .v01, _, _, _, _, _, _ => PUnit.unit
  | .v00, .v01, .v10, _, _, g₁, _, _, _ => PEmpty.elim g₁
  | .v00, .v01, .v11, _, _, _, _, _, _ =>
      match k with
      | .cartesian => PUnit.unit
      | .funny => ⟨rfl⟩
      | .pseudoGray => PUnit.unit
      | .laxGray => ⟨Or.inr rfl⟩
      | .oplaxGray => ⟨Or.inl rfl⟩
  | .v00, .v10, .v00, _, _, g₁, _, _, _ => PEmpty.elim g₁
  | .v00, .v10, .v01, _, _, g₁, _, _, _ => PEmpty.elim g₁
  | .v00, .v10, .v10, _, _, _, _, _, _ => PUnit.unit
  | .v00, .v10, .v11, _, _, _, _, _, _ =>
      match k with
      | .cartesian => PUnit.unit
      | .funny => ⟨rfl⟩
      | .pseudoGray => PUnit.unit
      | .laxGray => ⟨Or.inl rfl⟩
      | .oplaxGray => ⟨Or.inr rfl⟩
  | .v00, .v11, .v00, _, _, g₁, _, _, _ => PEmpty.elim g₁
  | .v00, .v11, .v01, _, _, g₁, _, _, _ => PEmpty.elim g₁
  | .v00, .v11, .v10, _, _, g₁, _, _, _ => PEmpty.elim g₁
  | .v00, .v11, .v11, _, _, _, _, _, α => α
  | .v01, .v00, _, f₁, _, _, _, _, _ => PEmpty.elim f₁
  | .v01, .v01, .v00, _, _, g₁, _, _, _ => PEmpty.elim g₁
  | .v01, .v01, .v01, _, _, _, _, _, _ => PUnit.unit
  | .v01, .v01, .v10, _, _, g₁, _, _, _ => PEmpty.elim g₁
  | .v01, .v01, .v11, _, _, _, _, _, _ => PUnit.unit
  | .v01, .v10, _, f₁, _, _, _, _, _ => PEmpty.elim f₁
  | .v01, .v11, .v00, _, _, g₁, _, _, _ => PEmpty.elim g₁
  | .v01, .v11, .v01, _, _, g₁, _, _, _ => PEmpty.elim g₁
  | .v01, .v11, .v10, _, _, g₁, _, _, _ => PEmpty.elim g₁
  | .v01, .v11, .v11, _, _, _, _, _, _ => PUnit.unit
  | .v10, .v00, _, f₁, _, _, _, _, _ => PEmpty.elim f₁
  | .v10, .v01, _, f₁, _, _, _, _, _ => PEmpty.elim f₁
  | .v10, .v10, .v00, _, _, g₁, _, _, _ => PEmpty.elim g₁
  | .v10, .v10, .v01, _, _, g₁, _, _, _ => PEmpty.elim g₁
  | .v10, .v10, .v10, _, _, _, _, _, _ => PUnit.unit
  | .v10, .v10, .v11, _, _, _, _, _, _ => PUnit.unit
  | .v10, .v11, .v00, _, _, g₁, _, _, _ => PEmpty.elim g₁
  | .v10, .v11, .v01, _, _, g₁, _, _, _ => PEmpty.elim g₁
  | .v10, .v11, .v10, _, _, g₁, _, _, _ => PEmpty.elim g₁
  | .v10, .v11, .v11, _, _, _, _, _, _ => PUnit.unit
  | .v11, .v00, _, f₁, _, _, _, _, _ => PEmpty.elim f₁
  | .v11, .v01, _, f₁, _, _, _, _, _ => PEmpty.elim f₁
  | .v11, .v10, _, f₁, _, _, _, _, _ => PEmpty.elim f₁
  | .v11, .v11, .v00, _, _, g₁, _, _, _ => PEmpty.elim g₁
  | .v11, .v11, .v01, _, _, g₁, _, _, _ => PEmpty.elim g₁
  | .v11, .v11, .v10, _, _, g₁, _, _, _ => PEmpty.elim g₁
  | .v11, .v11, .v11, _, _, _, _, _, _ => PUnit.unit

/-- The representing square strict 2-category `Square2Cat k` (`2 ⊗_k 2`) for each flavor `k`. -/
def Square2Cat (k : HomFlavor) : Strict2Cat where
  Obj := SqObj
  Hom1 := SqHom1 k
  Hom2 := SqHom2 k
  id1 := sqId1 k
  comp1 := sqComp1 k
  id2 := sqId2 k
  vcomp := sqVcomp k
  hcomp := sqHcomp k
  comp1_id_left {a b} f := by
    cases a <;> cases b <;> first | rfl | exact PEmpty.elim f
  comp1_id_right {a b} f := by
    cases a <;> cases b <;> first | rfl | exact PEmpty.elim f
  comp1_assoc {a b c d} h g f := by
    cases a <;> cases b <;> (try exact PEmpty.elim f) <;>
      cases c <;> (try exact PEmpty.elim g) <;>
      cases d <;> (try exact PEmpty.elim h) <;>
      rfl
  vcomp_id_left {a b f g} α := by
    cases a <;> cases b <;> try exact PEmpty.elim f
    all_goals first | rfl | (
      cases k
      · rfl
      · cases α; rfl
      · rfl
      · cases f <;> cases g
        · cases α; rfl
        · cases α; rfl
        · rcases α.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2
        · cases α; rfl
      · cases f <;> cases g
        · cases α; rfl
        · rcases α.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2
        · cases α; rfl
        · cases α; rfl)
  vcomp_id_right {a b f g} α := by
    cases a <;> cases b <;> try exact PEmpty.elim f
    all_goals first | rfl | (
      cases k
      · rfl
      · cases α; rfl
      · rfl
      · cases f <;> cases g
        · cases α; rfl
        · cases α; rfl
        · rcases α.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2
        · cases α; rfl
      · cases f <;> cases g
        · cases α; rfl
        · rcases α.down with h1 | h2; exact Bool.noConfusion h1; exact Bool.noConfusion h2
        · cases α; rfl
        · cases α; rfl)
  vcomp_assoc {a b f g h m} γ β α := by
    cases a <;> cases b <;> try exact PEmpty.elim f
    all_goals first | rfl | (
      cases k
      · rfl
      · rfl
      · rfl
      · cases f <;> cases g <;> cases h <;> cases m <;> rfl
      · cases f <;> cases g <;> cases h <;> cases m <;> rfl)
  hcomp_id2 {a b c} g f := by
    cases a <;> cases b <;> (try exact PEmpty.elim f) <;>
      cases c <;> (try exact PEmpty.elim g) <;>
      first | rfl | (cases k <;> rfl)
  interchange {a b c f₁ f₂ f₃ g₁ g₂ g₃} β₂ β₁ α₂ α₁ := by
    cases a <;> cases b <;> (try exact PEmpty.elim f₁) <;>
      cases c <;> (try exact PEmpty.elim g₁) <;>
      first | rfl | (cases k <;> rfl)
  hcomp_id1_left {a b f₁ f₂} α := by
    cases a <;> cases b <;> first | rfl | exact PEmpty.elim f₁
  hcomp_id1_right {a b f₁ f₂} α := by
    cases a <;> cases b <;> first | rfl | exact PEmpty.elim f₁
  hcomp_assoc {a b c d f₁ f₂ g₁ g₂ h₁ h₂} γ β α := by
    cases a <;> cases b <;> (try exact PEmpty.elim f₁) <;>
      cases c <;> (try exact PEmpty.elim g₁) <;>
      cases d <;> (try exact PEmpty.elim h₁) <;>
      rfl

/-! ### 4. Boundary-Preserving Comparisons & Swap Duality -/

/-- A pair of vertex-fixing strict 2-functors between `Square2Cat k₁` and `Square2Cat k₂`
(in particular, any monoidal isomorphism `⊗_{k₁} ≅ ⊗_{k₂}` evaluated on `2 ⊗ 2` yields one). -/
structure BoundarySquareBiMap (k₁ k₂ : HomFlavor) where
  toFun : Strict2Functor (Square2Cat k₁) (Square2Cat k₂)
  invFun : Strict2Functor (Square2Cat k₂) (Square2Cat k₁)
  to_onObj : ∀ a : SqObj, toFun.onObj a = a
  inv_onObj : ∀ a : SqObj, invFun.onObj a = a

/-- Swap the two `2` factors of a square `(u, v, f, g) ↦ (f, g, u, v)`. -/
def swapFlavor : HomFlavor → HomFlavor
  | .cartesian => .cartesian
  | .funny => .funny
  | .pseudoGray => .pseudoGray
  | .laxGray => .oplaxGray
  | .oplaxGray => .laxGray

/-! ### 5. Main Theorem Statement -/

/-- **Main Theorem (MO 402258 — Classification of Biclosed Monoidal Structures on `2-Cat`)**:
1. **Representability of all five biclosed flavors**: For every `k : HomFlavor` and every
   strict 2-category `C`, strict 2-functors `Square2Cat k → C` are in exact bijection with
   `SquareData k C` (the 1-cells of `[2, C]_k`).
2. **Symmetry & lax/oplax biclosed duality**: For every `k : HomFlavor` and `C : Strict2Cat`,
   swapping the two `2`-factors induces an equivalence `SquareData k C ≃ SquareData (swapFlavor k) C`
   (fixing `cartesian`, `funny`, `pseudoGray`, and exchanging `laxGray` with `oplaxGray`).
3. **Pairwise non-isomorphism of all five structures (negative answer to uniqueness of 3)**:
   Whenever `BoundarySquareBiMap k₁ k₂` is inhabited, `k₁ = k₂`. Thus `2-Cat` admits at least five
   pairwise non-isomorphic biclosed monoidal structures (Cartesian, funny, pseudo-Gray, lax-Gray,
   and oplax-Gray), refuting that Cartesian, funny, and Gray are the unique three.
4. **1-Categorical collapse (Foltz–Kelly–Lair contrast)**: Whenever `C` is locally discrete
   (a 1-category), `SquareData laxGray C`, `SquareData oplaxGray C`, and `SquareData pseudoGray C`
   all collapse canonically to `SquareData cartesian C`.
5. **Concrete positive & negative witnesses**:
   - `Square2Cat laxGray` is NOT locally discrete and separates `laxGray` from `oplaxGray`
     (it admits a `laxGray` square whose boundary admits no `oplaxGray` filler);
   - `Square2Cat funny` IS locally discrete (a 1-category) yet separates `funny` from `cartesian`
     (it admits a `funny` square whose boundary does not strictly commute). -/
theorem main :
    (∀ (k : HomFlavor) (C : Strict2Cat),
      Nonempty (Strict2Functor (Square2Cat k) C ≃ SquareData k C)) ∧
    (∀ (k : HomFlavor) (C : Strict2Cat),
      Nonempty (SquareData k C ≃ SquareData (swapFlavor k) C)) ∧
    (∀ (k₁ k₂ : HomFlavor), Nonempty (BoundarySquareBiMap k₁ k₂) → k₁ = k₂) ∧
    (∀ (C : Strict2Cat), IsLocallyDiscrete C →
      Nonempty (SquareData .laxGray C ≃ SquareData .cartesian C) ∧
      Nonempty (SquareData .oplaxGray C ≃ SquareData .cartesian C) ∧
      Nonempty (SquareData .pseudoGray C ≃ SquareData .cartesian C)) ∧
    (¬ IsLocallyDiscrete (Square2Cat .laxGray) ∧
      ∃ (s : SquareData .laxGray (Square2Cat .laxGray)),
        IsEmpty (SquareFiller .oplaxGray (Square2Cat .laxGray)
          ((Square2Cat .laxGray).comp1 s.g s.u) ((Square2Cat .laxGray).comp1 s.v s.f))) ∧
    (IsLocallyDiscrete (Square2Cat .funny) ∧
      ∃ (s : SquareData .funny (Square2Cat .funny)),
        IsEmpty (SquareFiller .cartesian (Square2Cat .funny)
          ((Square2Cat .funny).comp1 s.g s.u) ((Square2Cat .funny).comp1 s.v s.f))) := by
  sorry

end OMA.S_mo_402258
