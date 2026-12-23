import Mathlib.Init

/-!
# Induced Pretopologies on Simplicial Sets (`mo-65405`)

Formalizes the theory of singleton Grothendieck pretopologies on `Top` and their
pullbacks along pullback-preserving functors `sSet → Top` (such as geometric
realisation `| - | : sSet → kSpace`):

1. **Pullback of singleton Grothendieck pretopologies**: For any pullback-preserving
   functor `R : C → D` and any singleton Grothendieck pretopology `J` on `D`, the
   pullback class `R*(J)` is a singleton Grothendieck pretopology on `C`.
2. **Topological singleton pretopologies and strict separation**: In `TopCat`
   (with genuinely constructed pullbacks in the subspace topology), open surjections
   (`IsOpenSurj`), locally split maps (`IsLocallySplit`), and surjective local
   homeomorphisms (`IsLocalHomeoSurj`) all form singleton Grothendieck pretopologies;
   `IsLocalHomeoSurj ⊆ IsOpenSurj ∩ IsLocallySplit`; and `IsOpenSurj` and
   `IsLocallySplit` are strictly incomparable.
3. **Simplicial sets, epimorphisms, and subcanonicity**: In `SSetCat` (with
   degreewise pullbacks), epimorphisms are precisely levelwise surjections, form a
   singleton Grothendieck pretopology, and a singleton pretopology `P` on `SSetCat`
   is subcanonical (every representable presheaf satisfies unique descent along
   every `f ∈ P`) if and only if every `f ∈ P` is an epimorphism.
4. **Induced pretopologies on `SSetCat`**: For any pullback-preserving functor
   `R : SSetCat → TopCat`, `R*(IsOpenSurj)`, `R*(IsLocallySplit)`, and
   `R*(IsLocalHomeoSurj)` are singleton Grothendieck pretopologies on `SSetCat`;
   every split epimorphism lies in `R*(IsLocallySplit)`; when `R` preserves binary
   products and nonempty objects, every trivial simplicial bundle projection
   `B × F → B` (with `F₀` nonempty) lies in `R*(IsOpenSurj) ∩ R*(IsLocallySplit)`;
   and when `R` reflects surjectivity on simplices, both `R*(IsOpenSurj)` and
   `R*(IsLocallySplit)` are subcanonical.
-/

namespace OMA.S_mo_65405

universe u

/-! ### 1. Locally small categories, functors, pullbacks, and singleton pretopologies -/

/-- A locally small category. -/
structure Cat where
  Obj : Type (u + 1)
  Hom : Obj → Obj → Type u
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between locally small categories. -/
structure Functor (C D : Cat.{u}) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Isomorphisms in a category `C`. -/
def IsIso (C : Cat.{u}) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- Epimorphisms in a category `C`. -/
def IsEpi (C : Cat.{u}) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∀ {Z : C.Obj} (g₁ g₂ : C.Hom Y Z), C.comp g₁ f = C.comp g₂ f → g₁ = g₂

/-- Split epimorphisms in a category `C`. -/
def IsSplitEpi (C : Cat.{u}) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ s : C.Hom Y X, C.comp f s = C.id Y

/-- A pullback square for `f : X → Y` and `g : Z → Y` in `C`. -/
def IsPullback (C : Cat.{u}) {X Y Z P : C.Obj}
    (f : C.Hom X Y) (g : C.Hom Z Y) (p₁ : C.Hom P X) (p₂ : C.Hom P Z) : Prop :=
  C.comp f p₁ = C.comp g p₂ ∧
  ∀ {W : C.Obj} (q₁ : C.Hom W X) (q₂ : C.Hom W Z),
    C.comp f q₁ = C.comp g q₂ →
    ∃ u : C.Hom W P, (C.comp p₁ u = q₁ ∧ C.comp p₂ u = q₂) ∧
      ∀ u' : C.Hom W P, C.comp p₁ u' = q₁ ∧ C.comp p₂ u' = q₂ → u' = u

/-- A binary product diagram in `C`. -/
def IsProduct (C : Cat.{u}) {X Y P : C.Obj}
    (p₁ : C.Hom P X) (p₂ : C.Hom P Y) : Prop :=
  ∀ {W : C.Obj} (q₁ : C.Hom W X) (q₂ : C.Hom W Y),
    ∃ u : C.Hom W P, (C.comp p₁ u = q₁ ∧ C.comp p₂ u = q₂) ∧
      ∀ u' : C.Hom W P, C.comp p₁ u' = q₁ ∧ C.comp p₂ u' = q₂ → u' = u

/-- A functor preserves pullbacks if it sends every pullback square to a pullback square. -/
def PreservesPullbacks {C D : Cat.{u}} (R : Functor C D) : Prop :=
  ∀ {X Y Z P : C.Obj} {f : C.Hom X Y} {g : C.Hom Z Y}
    {p₁ : C.Hom P X} {p₂ : C.Hom P Z},
    IsPullback C f g p₁ p₂ →
    IsPullback D (R.map f) (R.map g) (R.map p₁) (R.map p₂)

/-- A functor preserves binary products if it sends every product diagram to a product diagram. -/
def PreservesProducts {C D : Cat.{u}} (R : Functor C D) : Prop :=
  ∀ {X Y P : C.Obj} {p₁ : C.Hom P X} {p₂ : C.Hom P Y},
    IsProduct C p₁ p₂ →
    IsProduct D (R.map p₁) (R.map p₂)

/-- A singleton Grothendieck pretopology on `C`: a class of covering morphisms
closed under isomorphisms, composition, and pullbacks. -/
structure SingletonPretop (C : Cat.{u}) where
  Cov : ∀ {X Y : C.Obj}, C.Hom X Y → Prop
  iso_mem : ∀ {X Y : C.Obj} (f : C.Hom X Y), IsIso C f → Cov f
  comp_mem : ∀ {X Y Z : C.Obj} {f : C.Hom X Y} {g : C.Hom Y Z},
    Cov f → Cov g → Cov (C.comp g f)
  pullback_mem : ∀ {X Y Z P : C.Obj} {f : C.Hom X Y} {g : C.Hom Z Y}
    {p₁ : C.Hom P X} {p₂ : C.Hom P Z},
    Cov f → IsPullback C f g p₁ p₂ → Cov p₂

/-- The pullback class `R*(J)` of a pretopology `J` along a functor `R`. -/
def pullbackCov {C D : Cat.{u}} (R : Functor C D) (J : SingletonPretop D)
    {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  J.Cov (R.map f)

/-! ### 2. Topological spaces, continuous maps, and `TopCat` -/

/-- A topological space from first principles. -/
structure TopSpace where
  Carrier : Type u
  IsOpen : (Carrier → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ U V, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ S : (Carrier → Prop) → Prop,
    (∀ U, S U → IsOpen U) → IsOpen (fun x => ∃ U, S U ∧ U x)

/-- Continuous maps between topological spaces. -/
structure ContMap (X Y : TopSpace.{u}) where
  toFun : X.Carrier → Y.Carrier
  continuous : ∀ V, Y.IsOpen V → X.IsOpen (fun x => V (toFun x))

/-- The category of topological spaces and continuous maps. -/
abbrev TopCat : Cat.{u} where
  Obj := TopSpace.{u}
  Hom := ContMap
  id _ := ⟨fun x => x, fun _ hV => hV⟩
  comp g f := ⟨fun x => g.toFun (f.toFun x), fun _ hV => f.continuous _ (g.continuous _ hV)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The subspace topology on `{x : X.Carrier // P x}`. -/
abbrev subspaceTop (X : TopSpace.{u}) (P : X.Carrier → Prop) : TopSpace.{u} where
  Carrier := {x : X.Carrier // P x}
  IsOpen W := ∃ U, X.IsOpen U ∧ ∀ x, W x ↔ U x.1
  isOpen_univ := ⟨fun _ => True, X.isOpen_univ, fun _ => Iff.rfl⟩
  isOpen_inter := fun _ _ ⟨U, hU, hWU⟩ ⟨V, hV, hWV⟩ =>
    ⟨fun x => U x ∧ V x, X.isOpen_inter U V hU hV, fun x =>
      ⟨fun ⟨h1, h2⟩ => ⟨(hWU x).mp h1, (hWV x).mp h2⟩,
       fun ⟨h1, h2⟩ => ⟨(hWU x).mpr h1, (hWV x).mpr h2⟩⟩⟩
  isOpen_sUnion := fun S hS =>
    ⟨fun x => ∃ U, (X.IsOpen U ∧ ∃ W, S W ∧ ∀ y : {x : X.Carrier // P x}, W y ↔ U y.1) ∧ U x,
     X.isOpen_sUnion (fun U => X.IsOpen U ∧ ∃ W, S W ∧ ∀ y : {x : X.Carrier // P x}, W y ↔ U y.1) (fun _ h => h.1),
     fun x =>
      ⟨fun ⟨W, hSW, hWx⟩ => by
        obtain ⟨U, hU, hWU⟩ := hS W hSW
        exact ⟨U, ⟨hU, ⟨W, hSW, hWU⟩⟩, (hWU x).mp hWx⟩,
       fun ⟨_, ⟨_, ⟨W, hSW, hWU⟩⟩, hUx⟩ => ⟨W, hSW, (hWU x).mpr hUx⟩⟩⟩

/-- Open surjective continuous maps in `TopCat`. -/
def IsOpenSurj {X Y : TopSpace.{u}} (f : ContMap X Y) : Prop :=
  (∀ y, ∃ x, f.toFun x = y) ∧
  (∀ U, X.IsOpen U → Y.IsOpen (fun y => ∃ x, U x ∧ f.toFun x = y))

/-- Locally split continuous maps (admitting local continuous sections) in `TopCat`. -/
def IsLocallySplit {X Y : TopSpace.{u}} (f : ContMap X Y) : Prop :=
  ∀ y : Y.Carrier, ∃ V : Y.Carrier → Prop, Y.IsOpen V ∧ V y ∧
    ∃ s : ContMap (subspaceTop Y V) X, ∀ v : {y : Y.Carrier // V y}, f.toFun (s.toFun v) = v.1

/-- Surjective local homeomorphisms (étale / open-cover maps) in `TopCat`. -/
def IsLocalHomeoSurj {X Y : TopSpace.{u}} (f : ContMap X Y) : Prop :=
  (∀ y, ∃ x, f.toFun x = y) ∧
  ∀ x : X.Carrier, ∃ (U : X.Carrier → Prop) (V : Y.Carrier → Prop),
    X.IsOpen U ∧ U x ∧ Y.IsOpen V ∧
    (∀ x', U x' → V (f.toFun x')) ∧
    ∃ s : ContMap (subspaceTop Y V) X,
      (∀ v : {y : Y.Carrier // V y}, U (s.toFun v)) ∧
      (∀ v : {y : Y.Carrier // V y}, f.toFun (s.toFun v) = v.1) ∧
      (∀ x', U x' → ∀ hv : V (f.toFun x'), s.toFun (Subtype.mk (f.toFun x') hv) = x')

/-! ### 3. Simplicial sets, `SSetCat`, products, and subcanonicity -/

/-- Order-preserving maps `[m] → [n]` in the simplex category `Δ`. -/
structure MonoMap (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  mono : ∀ {a b : Fin (m + 1)}, a.val ≤ b.val → (toFun a).val ≤ (toFun b).val

/-- Composition of monotone maps in `Δ`. -/
def MonoMap.comp {k m n : Nat} (g : MonoMap m n) (f : MonoMap k m) : MonoMap k n where
  toFun i := g.toFun (f.toFun i)
  mono h := g.mono (f.mono h)

/-- Identity monotone map in `Δ`. -/
def MonoMap.id (n : Nat) : MonoMap n n where
  toFun i := i
  mono h := h

/-- A simplicial set: a contravariant functor `Δ^op → Type u`. -/
structure SSet where
  obj : Nat → Type u
  map : ∀ {m n : Nat}, MonoMap m n → obj n → obj m
  map_id : ∀ (n : Nat) (x : obj n), map (MonoMap.id n) x = x
  map_comp : ∀ {k m n : Nat} (g : MonoMap m n) (f : MonoMap k m) (x : obj n),
    map (MonoMap.comp g f) x = map f (map g x)

/-- Morphisms of simplicial sets (natural transformations). -/
structure SSetHom (X Y : SSet.{u}) where
  app : ∀ n : Nat, X.obj n → Y.obj n
  natural : ∀ {m n : Nat} (α : MonoMap m n) (x : X.obj n),
    app m (X.map α x) = Y.map α (app n x)

/-- The category of simplicial sets. -/
abbrev SSetCat : Cat.{u} where
  Obj := SSet.{u}
  Hom := SSetHom
  id _ := ⟨fun _ x => x, fun _ _ => rfl⟩
  comp g f := ⟨fun n x => g.app n (f.app n x), fun α x => by
    rw [f.natural α x, g.natural α (f.app _ x)]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- Binary product of simplicial sets (computed degreewise). -/
def ssetProd (B F : SSet.{u}) : SSet.{u} where
  obj n := B.obj n × F.obj n
  map α p := (B.map α p.1, F.map α p.2)
  map_id n p := by
    cases p
    simp [B.map_id, F.map_id]
  map_comp g f p := by
    cases p
    simp [B.map_comp, F.map_comp]

/-- First projection of a simplicial product (trivial simplicial bundle `B × F → B`). -/
def ssetFst (B F : SSet.{u}) : SSetHom (ssetProd B F) B where
  app _ p := p.1
  natural _ _ := rfl

/-- Kernel pair of a simplicial morphism `f : X → Y`. -/
def ssetKernelObj {X Y : SSet.{u}} (f : SSetHom X Y) : SSet.{u} where
  obj n := {p : X.obj n × X.obj n // f.app n p.1 = f.app n p.2}
  map α p := ⟨(X.map α p.1.1, X.map α p.1.2), by
    rw [f.natural, f.natural, p.2]⟩
  map_id n p := by
    cases p with
    | mk q hq =>
      cases q
      apply Subtype.ext
      simp [X.map_id]
  map_comp g f' p := by
    cases p with
    | mk q hq =>
      cases q
      apply Subtype.ext
      simp [X.map_comp]

/-- First projection of the kernel pair of `f`. -/
def ssetKernelP1 {X Y : SSet.{u}} (f : SSetHom X Y) : SSetHom (ssetKernelObj f) X where
  app _ p := p.1.1
  natural _ _ := rfl

/-- Second projection of the kernel pair of `f`. -/
def ssetKernelP2 {X Y : SSet.{u}} (f : SSetHom X Y) : SSetHom (ssetKernelObj f) X where
  app _ p := p.1.2
  natural _ _ := rfl

/-- A singleton pretopology `P` on `SSetCat` is subcanonical if every representable
presheaf `Hom(-, Z)` satisfies the sheaf (unique descent) condition for every `f ∈ P`:
any morphism `h : X → Z` equalizing the kernel pair of `f` factors uniquely through `f`. -/
def IsSubcanonical (P : SingletonPretop SSetCat.{u}) : Prop :=
  ∀ {X Y Z : SSet.{u}} (f : SSetHom X Y),
    P.Cov f →
    ∀ h : SSetHom X Z,
      SSetCat.comp h (ssetKernelP1 f) = SSetCat.comp h (ssetKernelP2 f) →
      ∃ g : SSetHom Y Z, SSetCat.comp g f = h ∧
        ∀ g' : SSetHom Y Z, SSetCat.comp g' f = h → g' = g

/-- A functor `R : SSetCat → TopCat` reflects surjectivity on simplices if
whenever `R(f)` is surjective on points, `f` is surjective in every simplicial degree. -/
def ReflectsSimplicialSurj (R : Functor SSetCat.{u} TopCat.{u}) : Prop :=
  ∀ {X Y : SSet.{u}} (f : SSetHom X Y),
    (∀ y : (R.obj Y).Carrier, ∃ x : (R.obj X).Carrier, (R.map f).toFun x = y) →
    ∀ (n : Nat) (y : Y.obj n), ∃ x : X.obj n, f.app n x = y

/-! ### 4. Main Theorem -/

/-- Main theorem for `mo-65405` (*Induced pretopologies on sSet*):

1. Pullback of any singleton Grothendieck pretopology along any pullback-preserving
   functor `R : C → D` is a singleton Grothendieck pretopology on `C`.
2. In `TopCat`, `IsOpenSurj`, `IsLocallySplit`, and `IsLocalHomeoSurj` each form
   singleton Grothendieck pretopologies, with `IsLocalHomeoSurj ⊆ IsOpenSurj ∩ IsLocallySplit`,
   while `IsOpenSurj` and `IsLocallySplit` are strictly incomparable.
3. In `SSetCat`, `IsEpi SSetCat f ↔ ∀ n y, ∃ x, f.app n x = y`, epimorphisms form a
   singleton Grothendieck pretopology, and a singleton pretopology `P` on `SSetCat`
   is subcanonical iff every covering map in `P` is an epimorphism.
4. For any pullback-preserving functor `R : SSetCat → TopCat`, the pullbacks of
   `IsOpenSurj`, `IsLocallySplit`, and `IsLocalHomeoSurj` along `R` are singleton
   Grothendieck pretopologies on `SSetCat`; every split epimorphism lies in
   `R*(IsLocallySplit)`; when `R` preserves binary products and nonempty spaces,
   every trivial simplicial bundle projection `B × F → B` (with `F₀` nonempty) lies
   in `R*(IsOpenSurj) ∩ R*(IsLocallySplit)`; and when `R` reflects surjectivity on
   simplices, both `R*(IsOpenSurj)` and `R*(IsLocallySplit)` are subcanonical. -/
theorem main :
    -- (1) General pullback pretopology theorem
    (∀ {C D : Cat.{u}} (R : Functor C D), PreservesPullbacks R →
      ∀ J : SingletonPretop D,
        ∃ P : SingletonPretop C, ∀ {X Y : C.Obj} (f : C.Hom X Y),
          P.Cov f ↔ pullbackCov R J f) ∧
    -- (2) Topological singleton pretopologies and strict incomparability
    ((∃ Jopen : SingletonPretop TopCat.{u}, ∀ {X Y} (f : ContMap X Y), Jopen.Cov f ↔ IsOpenSurj f) ∧
     (∃ Jsplit : SingletonPretop TopCat.{u}, ∀ {X Y} (f : ContMap X Y), Jsplit.Cov f ↔ IsLocallySplit f) ∧
     (∃ Jlh : SingletonPretop TopCat.{u}, ∀ {X Y} (f : ContMap X Y), Jlh.Cov f ↔ IsLocalHomeoSurj f) ∧
     (∀ {X Y : TopSpace.{u}} (f : ContMap X Y), IsLocalHomeoSurj f → IsOpenSurj f ∧ IsLocallySplit f) ∧
     (∃ (X Y : TopSpace.{0}) (f : ContMap X Y), IsLocallySplit f ∧ ¬ IsOpenSurj f) ∧
     (∃ (X Y : TopSpace.{0}) (f : ContMap X Y), IsOpenSurj f ∧ ¬ IsLocallySplit f)) ∧
    -- (3) Simplicial epimorphisms and exact characterization of subcanonicity on sSet
    ((∀ {X Y : SSet.{u}} (f : SSetHom X Y),
        IsEpi SSetCat f ↔ ∀ (n : Nat) (y : Y.obj n), ∃ x : X.obj n, f.app n x = y) ∧
     (∃ Jepi : SingletonPretop SSetCat.{u}, ∀ {X Y} (f : SSetHom X Y), Jepi.Cov f ↔ IsEpi SSetCat f) ∧
     (∀ P : SingletonPretop SSetCat.{u},
        IsSubcanonical P ↔ ∀ {X Y} (f : SSetHom X Y), P.Cov f → IsEpi SSetCat f)) ∧
    -- (4) Induced pretopologies on sSet along pullback-preserving R : SSetCat → TopCat
    (∀ R : Functor SSetCat.{u} TopCat.{u}, PreservesPullbacks R →
      ∃ (P_open P_split P_lh : SingletonPretop SSetCat.{u}),
        (∀ {X Y} (f : SSetHom X Y), P_open.Cov f ↔ IsOpenSurj (R.map f)) ∧
        (∀ {X Y} (f : SSetHom X Y), P_split.Cov f ↔ IsLocallySplit (R.map f)) ∧
        (∀ {X Y} (f : SSetHom X Y), P_lh.Cov f ↔ IsLocalHomeoSurj (R.map f)) ∧
        (∀ {X Y} (f : SSetHom X Y), IsSplitEpi SSetCat f → P_split.Cov f) ∧
        (PreservesProducts R →
          (∀ F : SSet.{u}, Nonempty (F.obj 0) → Nonempty (R.obj F).Carrier) →
          ∀ B F : SSet.{u}, Nonempty (F.obj 0) →
            P_open.Cov (ssetFst B F) ∧ P_split.Cov (ssetFst B F)) ∧
        (ReflectsSimplicialSurj R → IsSubcanonical P_open ∧ IsSubcanonical P_split)) := by
  sorry

end OMA.S_mo_65405
