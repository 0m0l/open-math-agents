import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_130745

/-- A small category `C`. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- A discrete fibration over `C`, presented via its classifying presheaf
    `φ : C^op → Set`. -/
structure DiscreteFibration (C : SmallCat) where
  obj : C.Obj → Type
  map : ∀ {c c'}, C.Hom c c' → obj c' → obj c
  map_id : ∀ {c} (x : obj c), map (C.id c) x = x
  map_comp : ∀ {c₁ c₂ c₃} (u : C.Hom c₁ c₂) (v : C.Hom c₂ c₃) (x : obj c₃),
    map (C.comp u v) x = map u (map v x)

/-- The Grothendieck construction `∫_C φ` (total category `D` of the discrete fibration
    `F : D → C`): objects are pairs `(c, x)` with `x ∈ φ(c)`, and morphisms `(c, x) → (c', x')`
    are morphisms `u : c → c'` in `C` such that `φ(u)(x') = x`. -/
def grothCat {C : SmallCat} (φ : DiscreteFibration C) : SmallCat where
  Obj := Sigma φ.obj
  Hom a b := { u : C.Hom a.1 b.1 // φ.map u b.2 = a.2 }
  id a := ⟨C.id a.1, φ.map_id a.2⟩
  comp f g := ⟨C.comp f.1 g.1, by rw [φ.map_comp, g.2, f.2]⟩
  id_comp f := Subtype.ext (C.id_comp f.1)
  comp_id f := Subtype.ext (C.comp_id f.1)
  comp_assoc f g h := Subtype.ext (C.comp_assoc f.1 g.1 h.1)

/-- Bijectivity of a function between types. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

/-- A local-system (covering-space / Quillen Theorem B) structure on a discrete fibration `φ`:
    every reindexing map `φ.map u : φ(c') → φ(c)` admits a two-sided inverse. -/
structure LocalSystemStructure {C : SmallCat} (φ : DiscreteFibration C) where
  invMap : ∀ {c c'}, C.Hom c c' → φ.obj c → φ.obj c'
  left_inv : ∀ {c c'} (u : C.Hom c c') (x : φ.obj c'), invMap u (φ.map u x) = x
  right_inv : ∀ {c c'} (u : C.Hom c c') (y : φ.obj c), φ.map u (invMap u y) = y

/-- Formal zig-zag paths in `C` representing morphisms in the fundamental groupoid `Π₁(BC)`. -/
inductive ZigZag (C : SmallCat) : C.Obj → C.Obj → Type
  | nil (c : C.Obj) : ZigZag C c c
  | fwd {c₁ c₂ c₃ : C.Obj} : C.Hom c₁ c₂ → ZigZag C c₂ c₃ → ZigZag C c₁ c₃
  | bwd {c₁ c₂ c₃ : C.Obj} : C.Hom c₂ c₁ → ZigZag C c₂ c₃ → ZigZag C c₁ c₃

/-- Concatenation of zig-zag paths. -/
def ZigZag.append {C : SmallCat} : ∀ {a b c : C.Obj}, ZigZag C a b → ZigZag C b c → ZigZag C a c
  | _, _, _, .nil _, q => q
  | _, _, _, .fwd u p, q => .fwd u (p.append q)
  | _, _, _, .bwd u p, q => .bwd u (p.append q)

/-- Reversal (formal inverse) of a zig-zag path. -/
def ZigZag.rev {C : SmallCat} : ∀ {a b : C.Obj}, ZigZag C a b → ZigZag C b a
  | _, _, .nil c => .nil c
  | _, _, .fwd u p => p.rev.append (.bwd u (.nil _))
  | _, _, .bwd u p => p.rev.append (.fwd u (.nil _))

/-- Two objects in a small category `C` lie in the same connected component of `BC`
    iff they are linked by a zig-zag of morphisms in `C`. -/
def SameComp (C : SmallCat) (a b : C.Obj) : Prop :=
  Nonempty (ZigZag C a b)

/-- Canonical contravariant transport along zig-zag paths in `Π₁(BC)` induced by a
    `LocalSystemStructure`. -/
def transport {C : SmallCat} {φ : DiscreteFibration C} (L : LocalSystemStructure φ) :
    ∀ {a b : C.Obj}, ZigZag C a b → φ.obj b → φ.obj a
  | _, _, .nil _, x => x
  | _, _, .fwd u p, x => φ.map u (transport L p x)
  | _, _, .bwd u p, x => L.invMap u (transport L p x)

/-- **Grothendieck fibrations (discrete fibrations) and classifying spaces (MO 130745).**

    1. *Factorization Through `Π₁(BC)` (Quillen Theorem B / Local-System Equivalence)*:
       - (1a) Every `LocalSystemStructure L` on `φ : C^op → Set` induces a contravariant
         monodromy transport `transport L` along all zig-zags in `Π₁(BC)` respecting
         concatenation and reversal (so `transport L p` and `transport L p.rev` are mutual
         inverses and every zig-zag acts by a bijection).
       - (1b) Conversely, if ANY contravariant action of `ZigZag C` on `φ.obj` extends `φ.map`
         and sends `rev` to two-sided inverses, then `φ.map u` is bijective for EVERY `u` in `C`.
    2. *Exact Monodromy-Orbit Formula for `π₀(B(∫ φ))`*:
       - (2a) For any `LocalSystemStructure L` on `φ`, two objects `⟨c, x⟩, ⟨c', x'⟩ ∈ ∫ φ`
         lie in the same connected component of `B(∫ φ)` iff there exists a zig-zag `p : c ⇝ c'`
         in `C` with `transport L p x' = x`.
       - (2b) Basepoint monodromy formula: given paths `p : c0 ⇝ c` and `q : c0 ⇝ c'` from a
         basepoint `c0`, `SameComp (grothCat φ) ⟨c, x⟩ ⟨c', x'⟩` holds iff there exists a
         **loop** `γ : c0 ⇝ c0` in `Π₁(BC)` such that `transport L γ (transport L q x') = transport L p x`.
         In particular, when every loop at `c0` acts trivially (`BC` simply connected),
         `SameComp (grothCat φ) ⟨c0, x⟩ ⟨c0, y⟩ ↔ x = y`.
    3. *Non-Degenerate Positive & Negative Witnesses*:
       - (3a) *Negative witness (non-local-system over contractible `Δ¹`)*: There exists a
         discrete fibration `φ` over the contractible walking arrow `Δ¹` whose reindexing map
         is NOT bijective (cannot factor through `Π₁(BΔ¹)`) and where two distinct elements in
         the same fiber collapse into the same connected component of `B(∫ φ)`.
       - (3b) *Positive non-trivial monodromy witness over `Bℤ ≃ S¹`*: There exists a locally
         constant discrete fibration `φ` over `Bℤ` (admitting a `LocalSystemStructure`) with
         two distinct fiber elements `x ≠ y` that become connected in `B(∫ φ)` via non-trivial
         monodromy (the connected 2-fold cover `S¹ → S¹`).
       - (3c) *Positive trivial-monodromy witness over `Bℤ ≃ S¹`*: Over the SAME base `Bℤ`,
         there exists a locally constant discrete fibration `φ` with two distinct fiber elements
         `x ≠ y` that remain in **distinct** connected components of `B(∫ φ)` (the trivial
         2-sheeted cover `S¹ ⊔ S¹ → S¹`). -/
theorem main :
    -- (1a) LocalSystemStructure yields functorial invertible transport on Π₁(BC)
    (∀ (C : SmallCat) (φ : DiscreteFibration C) (L : LocalSystemStructure φ),
      (∀ {a b c} (p : ZigZag C a b) (q : ZigZag C b c) (x : φ.obj c),
        transport L (p.append q) x = transport L p (transport L q x)) ∧
      (∀ {a b} (p : ZigZag C a b) (x : φ.obj a),
        transport L p (transport L p.rev x) = x) ∧
      (∀ {a b} (p : ZigZag C a b) (y : φ.obj b),
        transport L p.rev (transport L p y) = y)) ∧
    -- (1b) Converse: factoring through invertible ZigZag action forces every φ.map u bijective
    (∀ (C : SmallCat) (φ : DiscreteFibration C)
      (act : ∀ {a b}, ZigZag C a b → φ.obj b → φ.obj a),
      (∀ {a b} (u : C.Hom a b) (x : φ.obj b), act (.fwd u (.nil b)) x = φ.map u x) →
      (∀ {a b} (p : ZigZag C a b) (x : φ.obj a), act p (act p.rev x) = x) →
      (∀ {a b} (p : ZigZag C a b) (y : φ.obj b), act p.rev (act p y) = y) →
      ∀ {c c'} (u : C.Hom c c'), IsBijective (φ.map u)) ∧
    -- (2a) Exact π₀(B(∫ φ)) characterization via zig-zag transport
    (∀ (C : SmallCat) (φ : DiscreteFibration C) (L : LocalSystemStructure φ)
      (a b : (grothCat φ).Obj),
      SameComp (grothCat φ) a b ↔ ∃ p : ZigZag C a.1 b.1, transport L p b.2 = a.2) ∧
    -- (2b) Basepoint monodromy-orbit formula + simply-connected fiber bijection
    (∀ (C : SmallCat) (φ : DiscreteFibration C) (L : LocalSystemStructure φ)
      (c0 c c' : C.Obj) (p : ZigZag C c0 c) (q : ZigZag C c0 c')
      (x : φ.obj c) (x' : φ.obj c'),
      SameComp (grothCat φ) ⟨c, x⟩ ⟨c', x'⟩ ↔
        ∃ γ : ZigZag C c0 c0, transport L γ (transport L q x') = transport L p x) ∧
    -- (3a) Negative witness: non-locally-constant fibration over contractible Δ¹
    (∃ C : SmallCat, ∃ φ : DiscreteFibration C,
      (∀ a b : C.Obj, SameComp C a b) ∧
      (¬ ∀ {c c'} (u : C.Hom c c'), IsBijective (φ.map u)) ∧
      (∃ c : C.Obj, ∃ x y : φ.obj c, x ≠ y ∧ SameComp (grothCat φ) ⟨c, x⟩ ⟨c, y⟩)) ∧
    -- (3b) & (3c) Same base Bℤ: connected 2-fold cover (non-trivial monodromy) vs disconnected 2-fold cover
    (∃ C : SmallCat, ∃ c0 : C.Obj,
      (∃ φ₁ : DiscreteFibration C, ∃ _ : LocalSystemStructure φ₁,
        ∃ x y : φ₁.obj c0, x ≠ y ∧ SameComp (grothCat φ₁) ⟨c0, x⟩ ⟨c0, y⟩) ∧
      (∃ φ₂ : DiscreteFibration C, ∃ _ : LocalSystemStructure φ₂,
        ∃ x y : φ₂.obj c0, x ≠ y ∧ ¬ SameComp (grothCat φ₂) ⟨c0, x⟩ ⟨c0, y⟩)) := by
  sorry

end OMA.S_mo_130745
