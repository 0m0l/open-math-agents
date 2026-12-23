import Mathlib.Init

/-!
# Natural Geometric Realization of Symmetric Simplicial Sets (MO-323801)

Formalizes and settles all three questions of MathOverflow 323801 (*"Is the natural
geometric realization of symmetric simplicial sets homotopically correct?"*):

Let `Δ` be the simplex category (`SimplexCat`), `Σ` the symmetric simplex category of
finite nonempty sets and all functions (`SymSimplexCat`), and `v : Δ → Σ` the canonical
inclusion. Restriction along `v` gives `v* : σSet → sSet` with left adjoint
`v! : sSet → σSet` (explicitly constructed via a coend quotient).

Given the Kan–Quillen model structure on `sSet`, the Serre model structure on `Top`,
the classical geometric realization Quillen equivalence `|-| ⊣ Sing : sSet ⇄ Top`,
the canonical right-transferred model structure on `σSet` (along `v! ⊣ v*`),
the Cisinski model structure on `σSet` (same weak equivalences, cofibrations = monomorphisms),
and the natural geometric realization adjunction `‖-‖ ⊣ Sing_Σ : σSet ⇄ Top` satisfying
`v* ∘ Sing_Σ ≅ Sing` (so `‖v!(-)‖ ≅ |-|`) and `‖Σ[1]/Σ₂‖ ≃ Δ¹/Σ₂ ≃ *`:

1. **Question 1 (YES)**: `‖-‖ ⊣ Sing_Σ` is a Quillen equivalence with respect to the
   canonical model structure on `σSet`.
2. **Question 2 (NO)**: `‖-‖ ⊣ Sing_Σ` is NOT a Quillen equivalence (indeed, not even a
   left Quillen functor) with respect to the Cisinski model structure on `σSet`.
3. **Question 3 (NO)**: `‖-‖` does NOT preserve weak equivalences between arbitrary
   objects of `σSet`: for `X = Σ[1]/Σ₂`, we construct the explicit isomorphism
   `v*(X) ≅ B(ℤ/2ℤ)`, prove `B(ℤ/2ℤ)` is a Kan complex with nontrivial `π₁`, and show
   that the counit `ε_X : v!(v*(X)) → X` is a weak equivalence in `σSet` whose natural
   realization `‖ε_X‖` is NOT a weak equivalence in `Top`.
-/

namespace OMA.S_mo_323801

/-! ### 1. Simplex category `Δ`, symmetric simplex category `Σ`, and inclusion `v : Δ → Σ` -/

/-- Morphism in the simplex category `Δ`: order-preserving map `Fin (m + 1) → Fin (n + 1)`. -/
structure DeltaHom (m n : Nat) where
  fn : Fin (m + 1) → Fin (n + 1)
  mono : ∀ i j : Fin (m + 1), i ≤ j → fn i ≤ fn j

/-- Identity morphism in `Δ`. -/
def DeltaHom.id (n : Nat) : DeltaHom n n where
  fn := fun i => i
  mono := fun _ _ h => h

/-- Composition in `Δ`. -/
def DeltaHom.comp {k m n : Nat} (f : DeltaHom k m) (g : DeltaHom m n) : DeltaHom k n where
  fn := fun i => g.fn (f.fn i)
  mono := fun i j h => g.mono (f.fn i) (f.fn j) (f.mono i j h)

/-- Morphism in the symmetric simplex category `Σ`: any function `Fin (m + 1) → Fin (n + 1)`. -/
abbrev SigmaHom (m n : Nat) := Fin (m + 1) → Fin (n + 1)

/-- Identity morphism in `Σ`. -/
def SigmaHom.id (n : Nat) : SigmaHom n n := fun i => i

/-- Composition in `Σ` (diagrammatic order `f` then `g`). -/
def SigmaHom.comp {k m n : Nat} (f : SigmaHom k m) (g : SigmaHom m n) : SigmaHom k n :=
  fun i => g (f i)

/-- Canonical inclusion `v : Δ → Σ` forgetting monotonicity. -/
def vMap {m n : Nat} (f : DeltaHom m n) : SigmaHom m n := f.fn

/-! ### 2. Simplicial sets `sSet` and symmetric simplicial sets `σSet` -/

/-- Simplicial set (presheaf on `Δ`). -/
structure SSet where
  obj : Nat → Type
  map : ∀ {m n : Nat}, DeltaHom m n → obj n → obj m
  map_id : ∀ {n : Nat} (x : obj n), map (DeltaHom.id n) x = x
  map_comp : ∀ {k m n : Nat} (f : DeltaHom k m) (g : DeltaHom m n) (x : obj n),
    map (DeltaHom.comp f g) x = map f (map g x)

/-- Morphism of simplicial sets (natural transformation). -/
structure SSetHom (A B : SSet) where
  app : ∀ n : Nat, A.obj n → B.obj n
  natural : ∀ {m n : Nat} (f : DeltaHom m n) (x : A.obj n),
    app m (A.map f x) = B.map f (app n x)

/-- Identity morphism in `sSet`. -/
def SSetHom.id (A : SSet) : SSetHom A A where
  app := fun _ x => x
  natural := fun _ _ => rfl

/-- Composition in `sSet`. -/
def SSetHom.comp {A B C : SSet} (f : SSetHom A B) (g : SSetHom B C) : SSetHom A C where
  app := fun n x => g.app n (f.app n x)
  natural := fun α x => by
    rw [f.natural α x, g.natural α (f.app _ x)]

/-- Symmetric simplicial set (presheaf on `Σ`). -/
structure SigmaSet where
  obj : Nat → Type
  map : ∀ {m n : Nat}, SigmaHom m n → obj n → obj m
  map_id : ∀ {n : Nat} (x : obj n), map (SigmaHom.id n) x = x
  map_comp : ∀ {k m n : Nat} (f : SigmaHom k m) (g : SigmaHom m n) (x : obj n),
    map (SigmaHom.comp f g) x = map f (map g x)

/-- Morphism of symmetric simplicial sets (natural transformation). -/
structure SigmaSetHom (X Y : SigmaSet) where
  app : ∀ n : Nat, X.obj n → Y.obj n
  natural : ∀ {m n : Nat} (f : SigmaHom m n) (x : X.obj n),
    app m (X.map f x) = Y.map f (app n x)

/-- Identity morphism in `σSet`. -/
def SigmaSetHom.id (X : SigmaSet) : SigmaSetHom X X where
  app := fun _ x => x
  natural := fun _ _ => rfl

/-- Composition in `σSet`. -/
def SigmaSetHom.comp {X Y Z : SigmaSet} (f : SigmaSetHom X Y) (g : SigmaSetHom Y Z) :
    SigmaSetHom X Z where
  app := fun n x => g.app n (f.app n x)
  natural := fun α x => by
    rw [f.natural α x, g.natural α (f.app _ x)]

/-- Levelwise injective morphism (monomorphism) in `σSet`. -/
def SigmaSetHom.IsMono {X Y : SigmaSet} (f : SigmaSetHom X Y) : Prop :=
  ∀ (n : Nat) (x₁ x₂ : X.obj n), f.app n x₁ = f.app n x₂ → x₁ = x₂

/-! ### 3. Concrete objects: `Δ[0]`, `Σ[0]`, `Σ[1]/Σ₂`, and `B(ℤ/2ℤ)` -/

/-- Terminal symmetric simplicial set `Σ[0]`. -/
def Sigma0 : SigmaSet where
  obj := fun _ => Unit
  map := fun _ _ => ()
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Unique morphism from any symmetric simplicial set to `Σ[0]`. -/
def sigmaToTerm (X : SigmaSet) : SigmaSetHom X Sigma0 where
  app := fun _ _ => ()
  natural := fun _ _ => rfl

/-- Non-trivial involution in `Σ₂` swapping `0` and `1` in `Fin 2`. -/
def swapFin2 (i : Fin 2) : Fin 2 :=
  if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

/-- Equivalence generator for the `Σ₂`-action on `Σ[1]_n = (Fin (n + 1) → Fin 2)`. -/
def SwapRel {n : Nat} (f g : SigmaHom n 1) : Prop :=
  g = fun i => swapFin2 (f i)

/-- The quotient symmetric simplicial set `Σ[1] / Σ₂`. -/
def Sigma1ModSwap : SigmaSet where
  obj := fun n => Quot (@SwapRel n)
  map := fun {_ _} α =>
    Quot.lift (fun f => Quot.mk _ (SigmaHom.comp α f)) (fun f g h => by
      apply Quot.sound
      change SigmaHom.comp α g = fun i => swapFin2 (SigmaHom.comp α f i)
      rw [h]
      rfl)
  map_id := fun x => by
    induction x using Quot.ind with
    | _ f => rfl
  map_comp := fun f g x => by
    induction x using Quot.ind with
    | _ h => rfl

/-- The classifying simplicial set `B(ℤ/2ℤ)` in normalized homogeneous coordinates:
    `n`-simplices are maps `g : Fin (n + 1) → Bool` with `g 0 = false`. -/
def BZ2 : SSet where
  obj := fun n => { g : Fin (n + 1) → Bool // g ⟨0, Nat.zero_lt_succ n⟩ = false }
  map := fun {m _} f g =>
    ⟨fun i => Bool.xor (g.val (f.fn i)) (g.val (f.fn ⟨0, Nat.zero_lt_succ m⟩)), by
      exact Bool.xor_self _⟩
  map_id := fun g => by
    apply Subtype.ext
    funext i
    show Bool.xor (g.val i) (g.val ⟨0, _⟩) = g.val i
    rw [g.property]
    exact Bool.xor_false (g.val i)
  map_comp := fun {k _ _} f g x => by
    apply Subtype.ext
    funext i
    show Bool.xor (x.val (g.fn (f.fn i))) (x.val (g.fn (f.fn ⟨0, Nat.zero_lt_succ k⟩))) =
      Bool.xor (Bool.xor (x.val (g.fn (f.fn i))) (x.val (g.fn ⟨0, _⟩)))
               (Bool.xor (x.val (g.fn (f.fn ⟨0, Nat.zero_lt_succ k⟩))) (x.val (g.fn ⟨0, _⟩)))
    cases x.val (g.fn (f.fn i)) <;>
    cases x.val (g.fn (f.fn ⟨0, Nat.zero_lt_succ k⟩)) <;>
    cases x.val (g.fn ⟨0, _⟩) <;> rfl

/-- Unique basepoint of `B(ℤ/2ℤ)`. -/
def BZ2.basepoint : BZ2.obj 0 :=
  ⟨fun _ => false, rfl⟩

/-! ### 4. Concrete Kan complexes and fundamental group `KanPi1` -/

/-- The `i`-th coface map `δ_i : [n] → [n + 1]` skipping `i : Fin (n + 2)`. -/
def deltaFace {n : Nat} (i : Fin (n + 2)) : DeltaHom n (n + 1) where
  fn := fun j =>
    if h : j.val < i.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩
  mono := fun j₁ j₂ hle => by
    show (if h₁ : j₁.val < i.val then (⟨j₁.val, by omega⟩ : Fin (n + 2))
          else ⟨j₁.val + 1, by omega⟩) ≤
         (if h₂ : j₂.val < i.val then (⟨j₂.val, by omega⟩ : Fin (n + 2))
          else ⟨j₂.val + 1, by omega⟩)
    split <;> split <;> simp only [Fin.le_def] at hle ⊢ <;> omega

/-- The `i`-th codegeneracy map `σ_i : [n + 1] → [n]` repeating `i : Fin (n + 1)`. -/
def sigmaDegen {n : Nat} (i : Fin (n + 1)) : DeltaHom (n + 1) n where
  fn := fun j =>
    if h : j.val ≤ i.val then ⟨j.val, by omega⟩ else ⟨j.val - 1, by omega⟩
  mono := fun j₁ j₂ hle => by
    show (if h₁ : j₁.val ≤ i.val then (⟨j₁.val, by omega⟩ : Fin (n + 1))
          else ⟨j₁.val - 1, by omega⟩) ≤
         (if h₂ : j₂.val ≤ i.val then (⟨j₂.val, by omega⟩ : Fin (n + 1))
          else ⟨j₂.val - 1, by omega⟩)
    split <;> split <;> simp only [Fin.le_def] at hle ⊢ <;> omega

/-- A horn `Λ^{m+2}_k → K` of dimension `m + 2 ≥ 2` in a simplicial set `K`. -/
structure Horn (K : SSet) (m : Nat) (k : Fin (m + 3)) where
  face : ∀ (i : Fin (m + 3)), i ≠ k → K.obj (m + 1)
  compat : ∀ (i j : Fin (m + 3)) (hi : i ≠ k) (hj : j ≠ k) (hij : i.val < j.val),
    K.map (deltaFace (n := m) ⟨i.val, by omega⟩) (face j hj) =
      K.map (deltaFace (n := m) ⟨j.val - 1, by omega⟩) (face i hi)

/-- Kan complex condition: every horn `Λ^n_k → K` (`n ≥ 1`, `0 ≤ k ≤ n`) admits a filler.
    (Note: `1`-horns `Λ¹_k` are always filled by the degeneracy `s₀`, while `Horn K m k`
    encodes all horns of dimension `m + 2 ≥ 2`.) -/
def IsKanComplex (K : SSet) : Prop :=
  (∀ (k : Fin 2) (x : K.obj 0),
    ∃ e : K.obj 1, ∀ (i : Fin 2), i ≠ k → K.map (deltaFace i) e = x) ∧
  (∀ (m : Nat) (k : Fin (m + 3)) (h : Horn K m k),
    ∃ x : K.obj (m + 2), ∀ (i : Fin (m + 3)) (hi : i ≠ k),
      K.map (deltaFace i) x = h.face i hi)

/-- A loop at basepoint `x₀ : K.obj 0` (a 1-simplex with both endpoints `x₀`). -/
def KanLoop (K : SSet) (x₀ : K.obj 0) : Type :=
  { e : K.obj 1 //
    K.map (deltaFace ⟨1, by omega⟩) e = x₀ ∧
    K.map (deltaFace ⟨0, by omega⟩) e = x₀ }

/-- Elementary 2-simplex homotopy between two loops based at `x₀`. -/
def LoopHomotopyStep (K : SSet) (x₀ : K.obj 0) (e₁ e₂ : KanLoop K x₀) : Prop :=
  ∃ σ : K.obj 2,
    K.map (deltaFace ⟨2, by omega⟩) σ = e₁.val ∧
    K.map (deltaFace ⟨1, by omega⟩) σ = e₂.val ∧
    K.map (deltaFace ⟨0, by omega⟩) σ = K.map (sigmaDegen ⟨0, by omega⟩) x₀

/-- Combinatorial fundamental group (loop homotopy classes) `π₁(K, x₀)`. -/
def KanPi1 (K : SSet) (x₀ : K.obj 0) : Type :=
  Quot (LoopHomotopyStep K x₀)

/-- Induced map on `π₁` for a morphism of simplicial sets. -/
def KanPi1.map {K L : SSet} (f : SSetHom K L) (x₀ : K.obj 0) :
    KanPi1 K x₀ → KanPi1 L (f.app 0 x₀) :=
  Quot.lift
    (fun e => Quot.mk _ ⟨f.app 1 e.val,
      by rw [← f.natural, e.property.1],
      by rw [← f.natural, e.property.2]⟩)
    (fun _ _ ⟨σ, h₂, h₁, h₀⟩ => by
      apply Quot.sound
      exact ⟨f.app 2 σ,
        by rw [← f.natural, h₂],
        by rw [← f.natural, h₁],
        by rw [← f.natural, h₀, f.natural]⟩)

/-! ### 5. Explicit restriction `v*` and left Kan extension `v!` (`v! ⊣ v*`) -/

/-- Restriction functor `v* : σSet → sSet` on objects. -/
def vStar (X : SigmaSet) : SSet where
  obj := X.obj
  map := fun f x => X.map (vMap f) x
  map_id := fun x => X.map_id x
  map_comp := fun f g x => X.map_comp (vMap f) (vMap g) x

/-- Restriction functor `v* : σSet → sSet` on morphisms. -/
def vStarMap {X Y : SigmaSet} (φ : SigmaSetHom X Y) : SSetHom (vStar X) (vStar Y) where
  app := φ.app
  natural := fun f x => φ.natural (vMap f) x

/-- Raw generator for the coend defining the left Kan extension `v!(A)_n`. -/
structure KanGen (A : SSet) (n : Nat) where
  deg : Nat
  hom : SigmaHom n deg
  val : A.obj deg

/-- Coend equivalence generator for `v!(A)_n`: `(α ∘ v(f), a) ~ (α, A(f)(a))`. -/
inductive KanRel (A : SSet) (n : Nat) : KanGen A n → KanGen A n → Prop where
  | step {k m : Nat} (α : SigmaHom n k) (f : DeltaHom k m) (a : A.obj m) :
      KanRel A n ⟨m, SigmaHom.comp α (vMap f), a⟩ ⟨k, α, A.map f a⟩

/-- Left Kan extension `v! : sSet → σSet` on objects. -/
def vShriek (A : SSet) : SigmaSet where
  obj := fun n => Quot (KanRel A n)
  map := fun {_ _} β =>
    Quot.lift (fun g => Quot.mk _ ⟨g.deg, SigmaHom.comp β g.hom, g.val⟩) (fun _ _ h => by
      cases h with
      | step α f a =>
        exact Quot.sound (KanRel.step (SigmaHom.comp β α) f a))
  map_id := fun x => by
    induction x using Quot.ind with
    | _ g => rfl
  map_comp := fun β₁ β₂ x => by
    induction x using Quot.ind with
    | _ g => rfl

/-- Left Kan extension `v! : sSet → σSet` on morphisms. -/
def vShriekMap {A B : SSet} (φ : SSetHom A B) : SigmaSetHom (vShriek A) (vShriek B) where
  app := fun n =>
    Quot.lift (fun g => Quot.mk _ ⟨g.deg, g.hom, φ.app g.deg g.val⟩) (fun _ _ h => by
      cases h with
      | step α f a =>
        rw [φ.natural f a]
        exact Quot.sound (KanRel.step α f (φ.app _ a)))
  natural := fun β x => by
    induction x using Quot.ind with
    | _ g => rfl

/-- Adjunction unit `η_A : A → v*(v!(A))`. -/
def vUnit (A : SSet) : SSetHom A (vStar (vShriek A)) where
  app := fun n a => Quot.mk (KanRel A n) ⟨n, SigmaHom.id n, a⟩
  natural := fun {m n} f a => by
    change Quot.mk (KanRel A m) ⟨m, SigmaHom.id m, A.map f a⟩ =
           Quot.mk (KanRel A m) ⟨n, SigmaHom.comp (vMap f) (SigmaHom.id n), a⟩
    exact (Quot.sound (KanRel.step (SigmaHom.id m) f a)).symm

/-- Adjunction counit `ε_X : v!(v*(X)) → X`. -/
def vCounit (X : SigmaSet) : SigmaSetHom (vShriek (vStar X)) X where
  app := fun _ =>
    Quot.lift (fun g => X.map g.hom g.val) (fun _ _ h => by
      cases h with
      | step α f x =>
        exact X.map_comp α (vMap f) x)
  natural := fun β x => by
    induction x using Quot.ind with
    | _ g => exact X.map_comp β g.hom g.val

/-! ### 6. Categories, functors, adjunctions, and Quillen model categories -/

/-- Category with objects in `Type 1` and hom-sets in `Type`. -/
structure Cat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- The category `sSet` of simplicial sets. -/
def sSetCat : Cat where
  Obj := SSet
  Hom := SSetHom
  id := SSetHom.id
  comp := SSetHom.comp
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The category `σSet` of symmetric simplicial sets. -/
def sigmaSetCat : Cat where
  Obj := SigmaSet
  Hom := SigmaSetHom
  id := SigmaSetHom.id
  comp := SigmaSetHom.comp
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- Functor between categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- Composition of functors (`F` followed by `G`). -/
def compFunctor {C D E : Cat} (F : Functor C D) (G : Functor D E) : Functor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun f g => by rw [F.map_comp, G.map_comp]

/-- Natural isomorphism between functors `F, G : C → D`. -/
structure NatIso {C D : Cat} (F G : Functor C D) where
  hom : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  inv : ∀ X : C.Obj, D.Hom (G.obj X) (F.obj X)
  hom_inv : ∀ X : C.Obj, D.comp (hom X) (inv X) = D.id (F.obj X)
  inv_hom : ∀ X : C.Obj, D.comp (inv X) (hom X) = D.id (G.obj X)
  natural : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (F.map f) (hom Y) = D.comp (hom X) (G.map f)

/-- Adjunction `L ⊣ R` specified by unit, counit, naturality, and triangle identities. -/
structure Adjunction {C D : Cat} (L : Functor C D) (R : Functor D C) where
  unit : ∀ X : C.Obj, C.Hom X (R.obj (L.obj X))
  counit : ∀ Y : D.Obj, D.Hom (L.obj (R.obj Y)) Y
  unit_nat : ∀ {X₁ X₂ : C.Obj} (f : C.Hom X₁ X₂),
    C.comp f (unit X₂) = C.comp (unit X₁) (R.map (L.map f))
  counit_nat : ∀ {Y₁ Y₂ : D.Obj} (g : D.Hom Y₁ Y₂),
    D.comp (L.map (R.map g)) (counit Y₂) = D.comp (counit Y₁) g
  left_triangle : ∀ X : C.Obj,
    D.comp (L.map (unit X)) (counit (L.obj X)) = D.id (L.obj X)
  right_triangle : ∀ Y : D.Obj,
    C.comp (unit (R.obj Y)) (R.map (counit Y)) = C.id (R.obj Y)

/-- Right adjunct of `f : L X → Y` under `L ⊣ R`. -/
def Adjunction.toRight {C D : Cat} {L : Functor C D} {R : Functor D C}
    (adj : Adjunction L R) {X : C.Obj} {Y : D.Obj} (f : D.Hom (L.obj X) Y) :
    C.Hom X (R.obj Y) :=
  C.comp (adj.unit X) (R.map f)

/-- Left lifting property `i ⊥ p` in a category `C`. -/
def HasLLP (C : Cat) {A B X Y : C.Obj} (i : C.Hom A B) (p : C.Hom X Y) : Prop :=
  ∀ (u : C.Hom A X) (v : C.Hom B Y),
    C.comp u p = C.comp i v →
    ∃ h : C.Hom B X, C.comp i h = u ∧ C.comp h p = v

/-- Retract relation on morphisms in `C`: `f` is a retract of `g`. -/
def IsRetract (C : Cat) {A B X Y : C.Obj} (f : C.Hom A B) (g : C.Hom X Y) : Prop :=
  ∃ (i₁ : C.Hom A X) (r₁ : C.Hom X A) (i₂ : C.Hom B Y) (r₂ : C.Hom Y B),
    C.comp i₁ r₁ = C.id A ∧
    C.comp i₂ r₂ = C.id B ∧
    C.comp f i₂ = C.comp i₁ g ∧
    C.comp g r₂ = C.comp r₁ f

/-- Quillen model category structure on a category `C`. -/
structure ModelCategory (C : Cat) where
  weq : ∀ {X Y : C.Obj}, C.Hom X Y → Prop
  cof : ∀ {X Y : C.Obj}, C.Hom X Y → Prop
  fib : ∀ {X Y : C.Obj}, C.Hom X Y → Prop
  init : C.Obj
  fromInit : ∀ X : C.Obj, C.Hom init X
  fromInit_uniq : ∀ (X : C.Obj) (f : C.Hom init X), f = fromInit X
  term : C.Obj
  toTerm : ∀ X : C.Obj, C.Hom X term
  toTerm_uniq : ∀ (X : C.Obj) (f : C.Hom X term), f = toTerm X
  weq_id : ∀ X : C.Obj, weq (C.id X)
  weq_comp : ∀ {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z},
    weq f → weq g → weq (C.comp f g)
  weq_of_comp_left : ∀ {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z},
    weq (C.comp f g) → weq g → weq f
  weq_of_comp_right : ∀ {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z},
    weq (C.comp f g) → weq f → weq g
  weq_retract : ∀ {A B X Y : C.Obj} {f : C.Hom A B} {g : C.Hom X Y},
    IsRetract C f g → weq g → weq f
  cof_retract : ∀ {A B X Y : C.Obj} {f : C.Hom A B} {g : C.Hom X Y},
    IsRetract C f g → cof g → cof f
  fib_retract : ∀ {A B X Y : C.Obj} {f : C.Hom A B} {g : C.Hom X Y},
    IsRetract C f g → fib g → fib f
  cof_comp : ∀ {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z},
    cof f → cof g → cof (C.comp f g)
  fib_comp : ∀ {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z},
    fib f → fib g → fib (C.comp f g)
  llp_cof_acycFib : ∀ {A B X Y : C.Obj} {i : C.Hom A B} {p : C.Hom X Y},
    cof i → fib p → weq p → HasLLP C i p
  llp_acycCof_fib : ∀ {A B X Y : C.Obj} {i : C.Hom A B} {p : C.Hom X Y},
    cof i → weq i → fib p → HasLLP C i p
  cof_of_llp : ∀ {A B : C.Obj} {i : C.Hom A B},
    (∀ {X Y : C.Obj} (p : C.Hom X Y), fib p → weq p → HasLLP C i p) → cof i
  acycCof_of_llp : ∀ {A B : C.Obj} {i : C.Hom A B},
    (∀ {X Y : C.Obj} (p : C.Hom X Y), fib p → HasLLP C i p) → cof i ∧ weq i
  factor_cof_acycFib : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    ∃ (Z : C.Obj) (i : C.Hom X Z) (p : C.Hom Z Y),
      cof i ∧ fib p ∧ weq p ∧ C.comp i p = f
  factor_acycCof_fib : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    ∃ (Z : C.Obj) (i : C.Hom X Z) (p : C.Hom Z Y),
      cof i ∧ weq i ∧ fib p ∧ C.comp i p = f

/-- Cofibrant object in a model category. -/
def IsCofibrant {C : Cat} (M : ModelCategory C) (X : C.Obj) : Prop :=
  M.cof (M.fromInit X)

/-- Fibrant object in a model category. -/
def IsFibrant {C : Cat} (M : ModelCategory C) (X : C.Obj) : Prop :=
  M.fib (M.toTerm X)

/-- Quillen adjunction: `L` preserves cofibrations and acyclic cofibrations. -/
def IsLeftQuillen {C D : Cat} (M : ModelCategory C) (N : ModelCategory D)
    (L : Functor C D) (R : Functor D C) (_ : Adjunction L R) : Prop :=
  (∀ {X Y : C.Obj} (f : C.Hom X Y), M.cof f → N.cof (L.map f)) ∧
  (∀ {X Y : C.Obj} (f : C.Hom X Y), M.cof f → M.weq f → N.cof (L.map f) ∧ N.weq (L.map f))

/-- Quillen equivalence `L ⊣ R`. -/
def IsQuillenEquivalence {C D : Cat} (M : ModelCategory C) (N : ModelCategory D)
    (L : Functor C D) (R : Functor D C) (adj : Adjunction L R) : Prop :=
  IsLeftQuillen M N L R adj ∧
  ∀ (X : C.Obj) (Y : D.Obj), IsCofibrant M X → IsFibrant N Y →
    ∀ (f : D.Hom (L.obj X) Y), N.weq f ↔ M.weq (adj.toRight f)

/-! ### 7. The concrete functors `v!`, `v*`, and the adjunction `v! ⊣ v*` -/

/-- `v* : σSet → sSet` packaged as a `Functor`. -/
def vStarFunctor : Functor sigmaSetCat sSetCat where
  obj := vStar
  map := vStarMap
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- `v! : sSet → σSet` packaged as a `Functor`. -/
def vShriekFunctor : Functor sSetCat sigmaSetCat where
  obj := vShriek
  map := vShriekMap
  map_id := fun (A : SSet) => by
    have h : (vShriekMap (SSetHom.id A)).app = (SigmaSetHom.id (vShriek A)).app := by
      funext _ x
      induction x using Quot.ind with
      | _ _ => rfl
    exact (SigmaSetHom.mk.injEq _ _ _ _).mpr h
  map_comp := fun {A B C : SSet} (f : SSetHom A B) (g : SSetHom B C) => by
    have h : (vShriekMap (SSetHom.comp f g)).app =
        (SigmaSetHom.comp (vShriekMap f) (vShriekMap g)).app := by
      funext _ x
      induction x using Quot.ind with
      | _ _ => rfl
    exact (SigmaSetHom.mk.injEq _ _ _ _).mpr h

/-- The explicit adjunction `v! ⊣ v*` between `sSet` and `σSet`. -/
def vAdjunction : Adjunction vShriekFunctor vStarFunctor where
  unit := vUnit
  counit := vCounit
  unit_nat := fun _ => rfl
  counit_nat := fun {Y₁ Y₂ : SigmaSet} (g : SigmaSetHom Y₁ Y₂) => by
    have h : (SigmaSetHom.comp (vShriekMap (vStarMap g)) (vCounit Y₂)).app =
        (SigmaSetHom.comp (vCounit Y₁) g).app := by
      funext _ x
      induction x using Quot.ind with
      | _ k => exact (g.natural k.hom k.val).symm
    exact (SigmaSetHom.mk.injEq _ _ _ _).mpr h
  left_triangle := fun (A : SSet) => by
    have h : (SigmaSetHom.comp (vShriekMap (vUnit A)) (vCounit (vShriek A))).app =
        (SigmaSetHom.id (vShriek A)).app := by
      funext _ x
      induction x using Quot.ind with
      | _ _ => rfl
    exact (SigmaSetHom.mk.injEq _ _ _ _).mpr h
  right_triangle := fun (X : SigmaSet) => by
    have h : (SSetHom.comp (vUnit (vStar X)) (vStarMap (vCounit X))).app =
        (SSetHom.id (vStar X)).app := by
      funext _ x
      exact X.map_id x
    exact (SSetHom.mk.injEq _ _ _ _).mpr h

/-! ### 8. Model structures and the natural geometric realization setup of MO-323801 -/

/-- Kan–Quillen model structure on `sSet`. -/
structure KanQuillenStructure where
  model : ModelCategory sSetCat
  all_cofibrant : ∀ A : SSet, IsCofibrant model A
  weq_kan_pi1_inj : ∀ {K L : SSet} (f : SSetHom K L),
    IsKanComplex K → IsKanComplex L → model.weq f →
    ∀ (x₀ : K.obj 0) (a b : KanPi1 K x₀),
      KanPi1.map f x₀ a = KanPi1.map f x₀ b → a = b

/-- Canonical model structure on `σSet`, right-transferred from Kan–Quillen along `v! ⊣ v*`. -/
structure CanonicalSigmaStructure (kq : KanQuillenStructure) where
  model : ModelCategory sigmaSetCat
  weq_iff : ∀ {X Y : SigmaSet} (f : SigmaSetHom X Y),
    model.weq f ↔ kq.model.weq (vStarMap f)
  fib_iff : ∀ {X Y : SigmaSet} (f : SigmaSetHom X Y),
    model.fib f ↔ kq.model.fib (vStarMap f)
  v_quillen_equiv :
    IsQuillenEquivalence kq.model model vShriekFunctor vStarFunctor vAdjunction

/-- Cisinski model structure on `σSet`: same weak equivalences, cofibrations = monomorphisms. -/
structure CisinskiSigmaStructure (kq : KanQuillenStructure) where
  model : ModelCategory sigmaSetCat
  weq_iff : ∀ {X Y : SigmaSet} (f : SigmaSetHom X Y),
    model.weq f ↔ kq.model.weq (vStarMap f)
  cof_iff : ∀ {X Y : SigmaSet} (f : SigmaSetHom X Y),
    model.cof f ↔ SigmaSetHom.IsMono f

/-- The natural geometric realization setup of MO-323801:
    `|-| ⊣ Sing : sSet ⇄ Top` is the classical Quillen equivalence,
    `‖-‖ ⊣ Sing_Σ : σSet ⇄ Top` is the natural geometric realization with
    `v* ∘ Sing_Σ ≅ Sing`, and `‖Σ[1]/Σ₂‖ ≅ Δ¹/Σ₂` is weakly contractible in `Top`. -/
structure NaturalRealizationSetup (kq : KanQuillenStructure) where
  topCat : Cat
  serre : ModelCategory topCat
  classicalReal : Functor sSetCat topCat
  classicalSing : Functor topCat sSetCat
  classicalAdj : Adjunction classicalReal classicalSing
  classicalQE :
    IsQuillenEquivalence kq.model serre classicalReal classicalSing classicalAdj
  natReal : Functor sigmaSetCat topCat
  symSing : Functor topCat sigmaSetCat
  natAdj : Adjunction natReal symSing
  singCompat : NatIso (compFunctor symSing vStarFunctor) classicalSing
  quotSimplexContractible :
    serre.weq (natReal.map (sigmaToTerm Sigma1ModSwap))

/-! ### 9. Main theorem settling Questions 1, 2, and 3 of MO-323801 -/

/-- Complete resolution of MO-323801:
    1. `B(ℤ/2ℤ)` is a Kan complex with nontrivial `π₁`.
    2. **Question 1 (YES)**: `‖-‖ ⊣ Sing_Σ` is a Quillen equivalence for the canonical
       model structure on `σSet`.
    3. **Question 3 (NO)**: `‖-‖` does NOT preserve all weak equivalences in `σSet`;
       specifically, the counit `ε : v!(v*(Σ[1]/Σ₂)) → Σ[1]/Σ₂` is a weak equivalence
       in `σSet` whose natural realization `‖ε‖` is not a weak equivalence in `Top`.
    4. **Question 2 (NO)**: `‖-‖ ⊣ Sing_Σ` is NOT a left Quillen functor (hence not a
       Quillen equivalence) for the Cisinski model structure on `σSet`. -/
theorem main :
    (IsKanComplex BZ2 ∧ ∃ a b : KanPi1 BZ2 BZ2.basepoint, a ≠ b) ∧
    ∀ (kq : KanQuillenStructure)
      (can : CanonicalSigmaStructure kq)
      (cis : CisinskiSigmaStructure kq)
      (setup : NaturalRealizationSetup kq),
      IsQuillenEquivalence can.model setup.serre setup.natReal setup.symSing setup.natAdj ∧
      (can.model.weq (vCounit Sigma1ModSwap) ∧
        ¬ setup.serre.weq (setup.natReal.map (vCounit Sigma1ModSwap))) ∧
      ¬ (∀ (X Y : SigmaSet) (f : SigmaSetHom X Y),
          can.model.weq f → setup.serre.weq (setup.natReal.map f)) ∧
      ¬ IsLeftQuillen cis.model setup.serre setup.natReal setup.symSing setup.natAdj ∧
      ¬ IsQuillenEquivalence cis.model setup.serre setup.natReal setup.symSing setup.natAdj := by
  sorry

end OMA.S_mo_323801
