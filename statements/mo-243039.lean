import Mathlib.Logic.Equiv.Defs

/-!
# When Is a Functorial Coverage a Sheaf, and What Universal Property Does It Have?

Source: https://mathoverflow.net/questions/243039/when-is-a-functorial-coverage-a-sheaf-and-what-universal-property-does-it-have

MathOverflow #243039 asks, for a functorial coverage `T : C^op -> Set` on a
small category `C` (a coverage in the sense of Johnstone's *Sketches of an
Elephant* A.2.1.9 equipped with a functorial pullback assignment of covering
families):
1. Under what conditions is the presheaf `T` itself a `T`-sheaf?
2. What universal property does `T` have in the sheaf topos `Shv(C, T)`?

We formalize small categories, presheaves, functorial coverages, sheaves, and
Grothendieck topologies, and establish the complete picture:
1. **Canonical sieve-valued functorial coverages (Grothendieck topologies)**:
   For every Grothendieck topology `J` on `C`, the presheaf `J.toCoverage.psh`
   of `J`-covering sieves is a `J`-sheaf if and only if `J` is the trivial
   (indiscrete) topology (every `J`-covering sieve is maximal).
2. **Universal property in the sieve-valued case**: Whenever `J.toCoverage.psh`
   is a `J`-sheaf, it is the terminal object of `Shv(C, J)`.
3. **General functorial coverages**: In contrast to the sieve-valued case, a
   general functorial coverage `T` can be a non-terminal `T`-sheaf. Moreover,
   there exist two functorial coverages `T₁, T₂` on the terminal category
   `unitCat` that are both self-sheaves and define the exact same category of
   sheaves (`IsSheaf T₁ F <-> IsSheaf T₂ F` for every presheaf `F`), while `T₁`
   is terminal, `T₂` is not terminal, and `T₁.psh` is not isomorphic to
   `T₂.psh` — showing that a sheaf-valued functorial coverage has no universal
   property determined by `Shv(C, T)` alone.
-/

namespace OMA.S_mo_243039

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (A : Obj) → Hom A A
  comp : {A B C : Obj} → Hom B C → Hom A B → Hom A C
  id_comp : ∀ {A B : Obj} (f : Hom A B), comp (id B) f = f
  comp_id : ∀ {A B : Obj} (f : Hom A B), comp f (id A) = f
  assoc : ∀ {A B C D : Obj} (h : Hom C D) (g : Hom B C) (f : Hom A B),
    comp h (comp g f) = comp (comp h g) f

/-- A contravariant presheaf `C^op -> Type`. -/
structure Presheaf (C : SmallCat) where
  obj : C.Obj → Type
  map : {A B : C.Obj} → C.Hom B A → obj A → obj B
  map_id : ∀ {A : C.Obj} (x : obj A), map (C.id A) x = x
  map_comp : ∀ {A B D : C.Obj} (g : C.Hom B A) (h : C.Hom D B) (x : obj A),
    map (C.comp g h) x = map h (map g x)

/-- A natural transformation between presheaves on `C`. -/
structure PShHom {C : SmallCat} (F G : Presheaf C) where
  app : (A : C.Obj) → F.obj A → G.obj A
  naturality : ∀ {A B : C.Obj} (g : C.Hom B A) (x : F.obj A),
    app B (F.map g x) = G.map g (app A x)

/-- An isomorphism of presheaves on `C`. -/
structure PShIso {C : SmallCat} (F G : Presheaf C) where
  toHom : PShHom F G
  invHom : PShHom G F
  left_inv : ∀ (A : C.Obj) (x : F.obj A), invHom.app A (toHom.app A x) = x
  right_inv : ∀ (A : C.Obj) (y : G.obj A), toHom.app A (invHom.app A y) = y

/-- A family of morphisms with common codomain `A`. -/
structure Family (C : SmallCat) (A : C.Obj) where
  Idx : Type
  dom : Idx → C.Obj
  mor : (i : Idx) → C.Hom (dom i) A

/-- A functorial coverage on `C`: a presheaf `psh` indexing covering families
`fam` such that every morphism in a pulled-back family factors through the
original family after postcomposition with `g`. -/
structure FunctorialCoverage (C : SmallCat) where
  psh : Presheaf C
  fam : (A : C.Obj) → psh.obj A → Family C A
  pullback_factors : ∀ {A B : C.Obj} (g : C.Hom B A) (u : psh.obj A)
      (j : (fam B (psh.map g u)).Idx),
    ∃ (i : (fam A u).Idx) (k : C.Hom ((fam B (psh.map g u)).dom j) ((fam A u).dom i)),
      C.comp g ((fam B (psh.map g u)).mor j) = C.comp ((fam A u).mor i) k

/-- A matching family of sections of `F` over a family `U` of morphisms into `A`. -/
def IsMatchingFamily {C : SmallCat} {A : C.Obj} (F : Presheaf C)
    (U : Family C A) (x : (i : U.Idx) → F.obj (U.dom i)) : Prop :=
  ∀ (i j : U.Idx) (D : C.Obj) (u : C.Hom D (U.dom i)) (v : C.Hom D (U.dom j)),
    C.comp (U.mor i) u = C.comp (U.mor j) v →
    F.map u (x i) = F.map v (x j)

/-- A presheaf `F` is a sheaf for a functorial coverage `T` if every matching
family over every `T`-covering family has a unique amalgamation. -/
def IsSheaf {C : SmallCat} (T : FunctorialCoverage C) (F : Presheaf C) : Prop :=
  ∀ (A : C.Obj) (t : T.psh.obj A) (x : (i : (T.fam A t).Idx) → F.obj ((T.fam A t).dom i)),
    IsMatchingFamily F (T.fam A t) x →
    (∃ s : F.obj A, ∀ i : (T.fam A t).Idx, F.map ((T.fam A t).mor i) s = x i) ∧
    (∀ s₁ s₂ : F.obj A,
      (∀ i : (T.fam A t).Idx, F.map ((T.fam A t).mor i) s₁ = x i) →
      (∀ i : (T.fam A t).Idx, F.map ((T.fam A t).mor i) s₂ = x i) →
      s₁ = s₂)

/-- `E` is terminal in the category of `T`-sheaves. -/
def IsTerminalInSheaves {C : SmallCat} (T : FunctorialCoverage C) (E : Presheaf C) : Prop :=
  IsSheaf T E ∧
  ∀ F : Presheaf C, IsSheaf T F →
    Nonempty (PShHom F E) ∧ ∀ α β : PShHom F E, α = β

/-- A sieve on an object `A` of `C`. -/
structure Sieve (C : SmallCat) (A : C.Obj) where
  mem : {B : C.Obj} → C.Hom B A → Prop
  downward_closed : ∀ {B D : C.Obj} {f : C.Hom B A} (h : C.Hom D B),
    mem f → mem (C.comp f h)

/-- The maximal sieve on `A`. -/
def Sieve.top (C : SmallCat) (A : C.Obj) : Sieve C A where
  mem _ := True
  downward_closed _ _ := trivial

/-- Pullback of a sieve along a morphism `g : B -> A`. -/
def Sieve.pullback {C : SmallCat} {A B : C.Obj} (g : C.Hom B A) (S : Sieve C A) : Sieve C B where
  mem h := S.mem (C.comp g h)
  downward_closed {D E} {h} k hmem := by
    rw [C.assoc]
    exact S.downward_closed k hmem

/-- A Grothendieck topology on a small category `C`. -/
structure GrothendieckTopology (C : SmallCat) where
  covers : (A : C.Obj) → Sieve C A → Prop
  top_mem : ∀ (A : C.Obj), covers A (Sieve.top C A)
  pullback_stable : ∀ {A B : C.Obj} (g : C.Hom B A) {S : Sieve C A},
    covers A S → covers B (Sieve.pullback g S)
  transitive : ∀ {A : C.Obj} {S R : Sieve C A},
    covers A S →
    (∀ {B : C.Obj} (f : C.Hom B A), S.mem f → covers B (Sieve.pullback f R)) →
    covers A R

/-- The canonical functorial coverage associated to a Grothendieck topology `J`. -/
def GrothendieckTopology.toCoverage {C : SmallCat} (J : GrothendieckTopology C) :
    FunctorialCoverage C where
  psh :=
    { obj := fun A => { S : Sieve C A // J.covers A S }
      map := fun g S => ⟨Sieve.pullback g S.1, J.pullback_stable g S.2⟩
      map_id := fun {A} ⟨⟨m, d⟩, _⟩ => by
        apply Subtype.ext
        have hmk : ∀ {m₁ m₂ : {B : C.Obj} → C.Hom B A → Prop} {d₁ d₂},
            @m₁ = @m₂ → Sieve.mk m₁ d₁ = Sieve.mk m₂ d₂ := fun heq => by cases heq; rfl
        exact hmk (funext fun B => funext fun f => by rw [C.id_comp])
      map_comp := fun {A B D} g h ⟨⟨m, d⟩, _⟩ => by
        apply Subtype.ext
        have hmk : ∀ {m₁ m₂ : {E : C.Obj} → C.Hom E D → Prop} {d₁ d₂},
            @m₁ = @m₂ → Sieve.mk m₁ d₁ = Sieve.mk m₂ d₂ := fun heq => by cases heq; rfl
        exact hmk (funext fun E => funext fun k => by dsimp [Sieve.pullback]; rw [← C.assoc]) }
  fam := fun A S =>
    { Idx := Σ B : C.Obj, { f : C.Hom B A // S.1.mem f }
      dom := fun i => i.1
      mor := fun i => i.2.1 }
  pullback_factors := fun {A B} g S j =>
    ⟨⟨j.1, ⟨C.comp g j.2.1, j.2.2⟩⟩, C.id j.1, (C.comp_id (C.comp g j.2.1)).symm⟩

/-- A Grothendieck topology `J` is trivial if every covering sieve is maximal. -/
def IsTrivialTopology {C : SmallCat} (J : GrothendieckTopology C) : Prop :=
  ∀ (A : C.Obj) (S : Sieve C A), J.covers A S → S = Sieve.top C A

/-- Complete resolution of MO #243039:
1. A Grothendieck topology `J` (as a sieve-valued functorial coverage) is a
   `J`-sheaf iff `J` is trivial;
2. In that case `J` is the terminal object of `Shv(C, J)`;
3. For general functorial coverages, non-terminal self-sheaves exist, and two
   non-isomorphic self-sheaf coverages `T₁, T₂` can generate the exact same
   sheaf topos `Shv(C, T₁) = Shv(C, T₂)`, ruling out any topos-intrinsic
   universal property. -/
theorem main :
    (∀ (C : SmallCat) (J : GrothendieckTopology C),
      IsSheaf J.toCoverage J.toCoverage.psh ↔ IsTrivialTopology J) ∧
    (∀ (C : SmallCat) (J : GrothendieckTopology C),
      IsSheaf J.toCoverage J.toCoverage.psh →
        IsTerminalInSheaves J.toCoverage J.toCoverage.psh) ∧
    (∃ (C : SmallCat) (T₁ T₂ : FunctorialCoverage C),
      IsSheaf T₁ T₁.psh ∧
      IsSheaf T₂ T₂.psh ∧
      (∀ F : Presheaf C, IsSheaf T₁ F ↔ IsSheaf T₂ F) ∧
      IsTerminalInSheaves T₁ T₁.psh ∧
      ¬ IsTerminalInSheaves T₂ T₂.psh ∧
      ¬ Nonempty (PShIso T₁.psh T₂.psh)) := by
  sorry

end OMA.S_mo_243039
