import Mathlib.Init

/-!
# Lax Monoidal Fibrant Replacement for Marked Simplicial Sets (`mo-373097`)

Formalizes the category `Set_Δ⁺` of marked simplicial sets (Lurie, *Higher Topos Theory*,
3.1.0.1), its Cartesian monoidal structure, the adjoint triple `(-)♭ ⊣ U ⊣ (-)♯`,
and the theory of lax monoidal pointed endofunctors and fibrant replacements:

1. **Cartesian structure and adjoint triple on `Set_Δ⁺`**: `MarkedSSet` with Cartesian
   products `markedProd` and terminal object `markedUnit` satisfies the Cartesian
   monoidal axioms; the minimal marking `flat`, underlying simplicial set `forgetMarked`,
   and maximal marking `sharp` form an adjoint triple `flat ⊣ forgetMarked ⊣ sharp`
   preserving Cartesian products.
2. **Rigidity, uniqueness, and composition of lax monoidal replacements**:
   - For any lax monoidal pointed endofunctor `(R, η, μ, ε)` on `MarkedSSet`, if
     `R(1⁺)` is terminal then `μ_{X,Y}` is automatically a section of the canonical
     comparison map `κ_{X,Y} = (R(π₁), R(π₂)) : R(X × Y) → R(X) × R(Y)`.
   - Conversely, any finite-product-preserving pointed endofunctor `(R, η)` admits a
     unique lax monoidal structure `(μ, ε)` (with `μ = κ⁻¹`), which automatically
     commutes with `η`.
   - Lax monoidal pointed endofunctors are closed under composition.
3. **Homotopical equivalence and monoid lifting**:
   - In any homotopical structure `(W, F)` on `MarkedSSet` whose weak equivalences `W`
     satisfy 2-out-of-3 and are closed under Cartesian products, every structure map
     `μ_{X,Y} : R(X) × R(Y) → R(X × Y)` of a lax monoidal fibrant replacement is
     necessarily a weak equivalence (and when `R(1⁺)` is terminal, so is `κ_{X,Y}`).
   - Every lax monoidal pointed endofunctor `(R, η, μ, ε)` maps any marked simplicial
     monoid `(M, m, u)` to a marked simplicial monoid on `R(M)` such that
     `η_M : M → R(M)` is a monoid homomorphism.
4. **Concrete realization and non-product-preserving contrast**:
   - The maximal-marking functor `R_♯(X) = (U(X))♯` is an idempotent lax monoidal
     fibrant replacement on `MarkedSSet` (for the all-edges-marked fibrancy class)
     whose structure maps `μ_{X,Y}` are isomorphisms.
   - By contrast, the pointed endofunctor `X ↦ X × (1⁺ ⊔ 1⁺)` fails to preserve
     binary products (its canonical comparison map at `(1⁺, 1⁺)` is not an isomorphism).
-/

namespace OMA.S_mo_373097

universe u

/-! ### 1. Simplex category `Δ`, simplicial sets, and marked simplicial sets -/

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

/-- The unique degeneracy map `s₀ : [1] → [0]` in `Δ`. -/
def degen0 : MonoMap 1 0 where
  toFun _ := ⟨0, Nat.zero_lt_one⟩
  mono _ := Nat.le_refl 0

/-- A simplicial set: a contravariant functor `Δ^op → Type u`. -/
structure SSet where
  obj : Nat → Type u
  map : ∀ {m n : Nat}, MonoMap m n → obj n → obj m
  map_id : ∀ (n : Nat) (x : obj n), map (MonoMap.id n) x = x
  map_comp : ∀ {k m n : Nat} (g : MonoMap m n) (f : MonoMap k m) (x : obj n),
    map (MonoMap.comp g f) x = map f (map g x)

/-- Morphisms of simplicial sets. -/
structure SSetHom (X Y : SSet.{u}) where
  app : ∀ n : Nat, X.obj n → Y.obj n
  natural : ∀ {m n : Nat} (α : MonoMap m n) (x : X.obj n),
    app m (X.map α x) = Y.map α (app n x)

/-- Composition of simplicial set morphisms. -/
def SSetHom.comp {X Y Z : SSet.{u}} (g : SSetHom Y Z) (f : SSetHom X Y) : SSetHom X Z where
  app n x := g.app n (f.app n x)
  natural α x := by
    rw [f.natural α x, g.natural α (f.app _ x)]

/-- A marked simplicial set `(X, E)` (Lurie HTT 3.1.0.1): a simplicial set `X`
together with a subset `marked ⊆ X₁` of marked edges containing all degenerate edges. -/
structure MarkedSSet where
  base : SSet.{u}
  marked : base.obj 1 → Prop
  degen_marked : ∀ x : base.obj 0, marked (base.map degen0 x)

/-- Morphisms of marked simplicial sets: simplicial maps preserving marked edges. -/
structure MarkedHom (X Y : MarkedSSet.{u}) where
  hom : SSetHom X.base Y.base
  pres_marked : ∀ e : X.base.obj 1, X.marked e → Y.marked (hom.app 1 e)

/-- Identity morphism of marked simplicial sets. -/
def MarkedHom.id (X : MarkedSSet.{u}) : MarkedHom X X where
  hom := ⟨fun _ x => x, fun _ _ => rfl⟩
  pres_marked _ h := h

/-- Composition of morphisms of marked simplicial sets. -/
def MarkedHom.comp {X Y Z : MarkedSSet.{u}}
    (g : MarkedHom Y Z) (f : MarkedHom X Y) : MarkedHom X Z where
  hom := SSetHom.comp g.hom f.hom
  pres_marked e h := g.pres_marked _ (f.pres_marked e h)

/-- Isomorphisms in `MarkedSSet`. -/
def MarkedIso {X Y : MarkedSSet.{u}} (f : MarkedHom X Y) : Prop :=
  ∃ g : MarkedHom Y X, MarkedHom.comp g f = MarkedHom.id X ∧ MarkedHom.comp f g = MarkedHom.id Y

/-! ### 2. Cartesian monoidal structure and `flat ⊣ U ⊣ sharp` on `MarkedSSet` -/

/-- Cartesian product of simplicial sets. -/
def ssetProd (X Y : SSet.{u}) : SSet.{u} where
  obj n := X.obj n × Y.obj n
  map α p := (X.map α p.1, Y.map α p.2)
  map_id n p := by
    cases p
    simp [X.map_id, Y.map_id]
  map_comp g f p := by
    cases p
    simp [X.map_comp, Y.map_comp]

/-- Cartesian product of marked simplicial sets: edges `(e₁, e₂)` are marked iff both
`e₁` and `e₂` are marked. -/
def markedProd (X Y : MarkedSSet.{u}) : MarkedSSet.{u} where
  base := ssetProd X.base Y.base
  marked p := X.marked p.1 ∧ Y.marked p.2
  degen_marked p := ⟨X.degen_marked p.1, Y.degen_marked p.2⟩

/-- First projection `X × Y → X` in `MarkedSSet`. -/
def markedFst (X Y : MarkedSSet.{u}) : MarkedHom (markedProd X Y) X where
  hom := ⟨fun _ p => p.1, fun _ _ => rfl⟩
  pres_marked _ h := h.1

/-- Second projection `X × Y → Y` in `MarkedSSet`. -/
def markedSnd (X Y : MarkedSSet.{u}) : MarkedHom (markedProd X Y) Y where
  hom := ⟨fun _ p => p.2, fun _ _ => rfl⟩
  pres_marked _ h := h.2

/-- Pairing of morphisms into a Cartesian product in `MarkedSSet`. -/
def markedPair {W X Y : MarkedSSet.{u}}
    (f : MarkedHom W X) (g : MarkedHom W Y) : MarkedHom W (markedProd X Y) where
  hom := ⟨fun n w => (f.hom.app n w, g.hom.app n w),
    fun α w => Prod.ext (f.hom.natural α w) (g.hom.natural α w)⟩
  pres_marked e h := ⟨f.pres_marked e h, g.pres_marked e h⟩

/-- Product of two morphisms `f × g : X × Y → X' × Y'` in `MarkedSSet`. -/
def markedProdMap {X X' Y Y' : MarkedSSet.{u}}
    (f : MarkedHom X X') (g : MarkedHom Y Y') :
    MarkedHom (markedProd X Y) (markedProd X' Y') :=
  markedPair (MarkedHom.comp f (markedFst X Y)) (MarkedHom.comp g (markedSnd X Y))

/-- Terminal marked simplicial set `1⁺ = (Δ⁰)♯`. -/
def markedUnit : MarkedSSet.{u} where
  base :=
    { obj := fun _ => PUnit.{u + 1}
      map := fun _ _ => PUnit.unit
      map_id := fun _ _ => rfl
      map_comp := fun _ _ _ => rfl }
  marked _ := True
  degen_marked _ := trivial

/-- Unique morphism `X → 1⁺` into the terminal marked simplicial set. -/
def markedTerm (X : MarkedSSet.{u}) : MarkedHom X markedUnit.{u} where
  hom := ⟨fun _ _ => PUnit.unit, fun _ _ => rfl⟩
  pres_marked _ _ := trivial

/-- Cartesian associator `(X × Y) × Z → X × (Y × Z)` in `MarkedSSet`. -/
def markedAssoc (X Y Z : MarkedSSet.{u}) :
    MarkedHom (markedProd (markedProd X Y) Z) (markedProd X (markedProd Y Z)) where
  hom := ⟨fun _ p => (p.1.1, (p.1.2, p.2)), fun _ _ => rfl⟩
  pres_marked _ h := ⟨h.1.1, h.1.2, h.2⟩

/-- Cartesian left unitor `1⁺ × X → X` in `MarkedSSet`. -/
def markedLeftUnitor (X : MarkedSSet.{u}) : MarkedHom (markedProd markedUnit X) X :=
  markedSnd markedUnit X

/-- Cartesian right unitor `X × 1⁺ → X` in `MarkedSSet`. -/
def markedRightUnitor (X : MarkedSSet.{u}) : MarkedHom (markedProd X markedUnit) X :=
  markedFst X markedUnit

/-- Minimal marking functor `(-)♭ : sSet → Set_Δ⁺` (only degenerate edges are marked). -/
def flatObj (X : SSet.{u}) : MarkedSSet.{u} where
  base := X
  marked e := ∃ x : X.obj 0, X.map degen0 x = e
  degen_marked x := ⟨x, rfl⟩

/-- Action of `(-)♭` on simplicial morphisms. -/
def flatMap {X Y : SSet.{u}} (f : SSetHom X Y) : MarkedHom (flatObj X) (flatObj Y) where
  hom := f
  pres_marked _ := fun ⟨x, hx⟩ => ⟨f.app 0 x, by rw [← f.natural degen0 x, hx]⟩

/-- Maximal marking functor `(-)♯ : sSet → Set_Δ⁺` (all edges are marked). -/
def sharpObj (X : SSet.{u}) : MarkedSSet.{u} where
  base := X
  marked _ := True
  degen_marked _ := trivial

/-- Action of `(-)♯` on simplicial morphisms. -/
def sharpMap {X Y : SSet.{u}} (f : SSetHom X Y) : MarkedHom (sharpObj X) (sharpObj Y) where
  hom := f
  pres_marked _ _ := trivial

/-! ### 3. Pointed endofunctors, lax monoidal structures, homotopical data, and monoids -/

/-- A pointed endofunctor `(R, η)` on `MarkedSSet`. -/
structure PointedEndofunctor where
  obj : MarkedSSet.{u} → MarkedSSet.{u}
  map : ∀ {X Y : MarkedSSet.{u}}, MarkedHom X Y → MarkedHom (obj X) (obj Y)
  map_id : ∀ X, map (MarkedHom.id X) = MarkedHom.id (obj X)
  map_comp : ∀ {X Y Z : MarkedSSet.{u}} (g : MarkedHom Y Z) (f : MarkedHom X Y),
    map (MarkedHom.comp g f) = MarkedHom.comp (map g) (map f)
  eta : ∀ X : MarkedSSet.{u}, MarkedHom X (obj X)
  eta_nat : ∀ {X Y : MarkedSSet.{u}} (f : MarkedHom X Y),
    MarkedHom.comp (map f) (eta X) = MarkedHom.comp (eta Y) f

/-- Canonical product comparison map `κ_{X,Y} = (R(π₁), R(π₂)) : R(X × Y) → R(X) × R(Y)`. -/
def prodComparison (R : PointedEndofunctor.{u}) (X Y : MarkedSSet.{u}) :
    MarkedHom (R.obj (markedProd X Y)) (markedProd (R.obj X) (R.obj Y)) :=
  markedPair (R.map (markedFst X Y)) (R.map (markedSnd X Y))

/-- A lax monoidal structure `(μ, ε)` on a pointed endofunctor `(R, η)` on `MarkedSSet`
commuting with the replacement maps `η` and satisfying associativity and unitality. -/
structure LaxMonoidalStruct (R : PointedEndofunctor.{u}) where
  eps : MarkedHom markedUnit.{u} (R.obj markedUnit.{u})
  mu : ∀ (X Y : MarkedSSet.{u}), MarkedHom (markedProd (R.obj X) (R.obj Y)) (R.obj (markedProd X Y))
  mu_nat : ∀ {X X' Y Y' : MarkedSSet.{u}} (f : MarkedHom X X') (g : MarkedHom Y Y'),
    MarkedHom.comp (R.map (markedProdMap f g)) (mu X Y) =
    MarkedHom.comp (mu X' Y') (markedProdMap (R.map f) (R.map g))
  eps_eta : eps = R.eta markedUnit.{u}
  mu_eta : ∀ (X Y : MarkedSSet.{u}),
    MarkedHom.comp (mu X Y) (markedProdMap (R.eta X) (R.eta Y)) = R.eta (markedProd X Y)
  assoc : ∀ (X Y Z : MarkedSSet.{u}),
    MarkedHom.comp (R.map (markedAssoc X Y Z))
      (MarkedHom.comp (mu (markedProd X Y) Z) (markedProdMap (mu X Y) (MarkedHom.id (R.obj Z)))) =
    MarkedHom.comp (mu X (markedProd Y Z))
      (MarkedHom.comp (markedProdMap (MarkedHom.id (R.obj X)) (mu Y Z))
        (markedAssoc (R.obj X) (R.obj Y) (R.obj Z)))
  left_unit : ∀ (X : MarkedSSet.{u}),
    MarkedHom.comp (R.map (markedLeftUnitor X))
      (MarkedHom.comp (mu markedUnit.{u} X) (markedProdMap eps (MarkedHom.id (R.obj X)))) =
    markedLeftUnitor (R.obj X)
  right_unit : ∀ (X : MarkedSSet.{u}),
    MarkedHom.comp (R.map (markedRightUnitor X))
      (MarkedHom.comp (mu X markedUnit.{u}) (markedProdMap (MarkedHom.id (R.obj X)) eps)) =
    markedRightUnitor (R.obj X)

/-- Composition of two pointed endofunctors on `MarkedSSet`. -/
def compPointed (R₂ R₁ : PointedEndofunctor.{u}) : PointedEndofunctor.{u} where
  obj X := R₂.obj (R₁.obj X)
  map f := R₂.map (R₁.map f)
  map_id X := by rw [R₁.map_id, R₂.map_id]
  map_comp g f := by rw [R₁.map_comp, R₂.map_comp]
  eta X := MarkedHom.comp (R₂.eta (R₁.obj X)) (R₁.eta X)
  eta_nat {X Y} f := by
    have h1 := R₁.eta_nat f
    have h2 := R₂.eta_nat (R₁.map f)
    change MarkedHom.comp (R₂.map (R₁.map f)) (MarkedHom.comp (R₂.eta (R₁.obj X)) (R₁.eta X)) =
      MarkedHom.comp (MarkedHom.comp (R₂.eta (R₁.obj Y)) (R₁.eta Y)) f
    have hassoc1 :
        MarkedHom.comp (R₂.map (R₁.map f)) (MarkedHom.comp (R₂.eta (R₁.obj X)) (R₁.eta X)) =
        MarkedHom.comp (MarkedHom.comp (R₂.map (R₁.map f)) (R₂.eta (R₁.obj X))) (R₁.eta X) := rfl
    have hassoc2 :
        MarkedHom.comp (MarkedHom.comp (R₂.eta (R₁.obj Y)) (R₁.map f)) (R₁.eta X) =
        MarkedHom.comp (R₂.eta (R₁.obj Y)) (MarkedHom.comp (R₁.map f) (R₁.eta X)) := rfl
    rw [hassoc1, h2, hassoc2, h1]
    rfl

/-- Homotopical data `(W, F)` on `MarkedSSet` whose weak equivalences `W` satisfy
2-out-of-3 and are closed under Cartesian products (as in Lurie's cartesian model structure). -/
structure HomotopicalData where
  W : ∀ {X Y : MarkedSSet.{u}}, MarkedHom X Y → Prop
  F : MarkedSSet.{u} → Prop
  w_id : ∀ X, W (MarkedHom.id X)
  w_two_of_three_comp : ∀ {X Y Z : MarkedSSet.{u}} {f : MarkedHom X Y} {g : MarkedHom Y Z},
    W f → W g → W (MarkedHom.comp g f)
  w_two_of_three_left : ∀ {X Y Z : MarkedSSet.{u}} {f : MarkedHom X Y} {g : MarkedHom Y Z},
    W f → W (MarkedHom.comp g f) → W g
  w_two_of_three_right : ∀ {X Y Z : MarkedSSet.{u}} {f : MarkedHom X Y} {g : MarkedHom Y Z},
    W g → W (MarkedHom.comp g f) → W f
  w_prod : ∀ {X X' Y Y' : MarkedSSet.{u}} {f : MarkedHom X X'} {g : MarkedHom Y Y'},
    W f → W g → W (markedProdMap f g)

/-- A pointed endofunctor `(R, η)` is a fibrant replacement for `(W, F)` if every `R(X)`
is fibrant and every `η_X : X → R(X)` is a weak equivalence. -/
def IsFibrantReplacement (H : HomotopicalData.{u}) (R : PointedEndofunctor.{u}) : Prop :=
  (∀ X, H.F (R.obj X)) ∧ (∀ X, H.W (R.eta X))

/-- A monoid object `(M, mul, one)` in the Cartesian monoidal category `MarkedSSet`. -/
structure MarkedMonoid where
  carrier : MarkedSSet.{u}
  mul : MarkedHom (markedProd carrier carrier) carrier
  one : MarkedHom markedUnit.{u} carrier
  mul_assoc :
    MarkedHom.comp mul (markedProdMap mul (MarkedHom.id carrier)) =
    MarkedHom.comp mul (MarkedHom.comp (markedProdMap (MarkedHom.id carrier) mul)
      (markedAssoc carrier carrier carrier))
  one_mul :
    MarkedHom.comp mul (markedProdMap one (MarkedHom.id carrier)) =
    markedLeftUnitor carrier
  mul_one :
    MarkedHom.comp mul (markedProdMap (MarkedHom.id carrier) one) =
    markedRightUnitor carrier

/-- A homomorphism of monoid objects in `MarkedSSet`. -/
def IsMarkedMonoidHom {M N : MarkedMonoid.{u}} (φ : MarkedHom M.carrier N.carrier) : Prop :=
  MarkedHom.comp φ M.mul = MarkedHom.comp N.mul (markedProdMap φ φ) ∧
  MarkedHom.comp φ M.one = N.one

/-- The maximal-marking pointed endofunctor `R_♯(X) = (U(X))♯` on `MarkedSSet`. -/
def sharpReplacement : PointedEndofunctor.{u} where
  obj X := sharpObj X.base
  map f := sharpMap f.hom
  map_id _ := rfl
  map_comp _ _ := rfl
  eta _ := ⟨⟨fun _ x => x, fun _ _ => rfl⟩, fun _ _ => trivial⟩
  eta_nat _ := rfl

/-- The two-point discrete marked simplicial set `1⁺ ⊔ 1⁺`. -/
def twoPointMarked : MarkedSSet.{u} where
  base :=
    { obj := fun _ => ULift.{u} Bool
      map := fun _ b => b
      map_id := fun _ _ => rfl
      map_comp := fun _ _ _ => rfl }
  marked _ := True
  degen_marked _ := trivial

/-- The pointed endofunctor `X ↦ X × (1⁺ ⊔ 1⁺)` with `η_X(x) = (x, true)`. -/
def doublePointed : PointedEndofunctor.{u} where
  obj X := markedProd X twoPointMarked.{u}
  map f := markedProdMap f (MarkedHom.id twoPointMarked.{u})
  map_id _ := rfl
  map_comp _ _ := rfl
  eta X := markedPair (MarkedHom.id X)
    ⟨⟨fun _ _ => ULift.up true, fun _ _ => rfl⟩, fun _ _ => trivial⟩
  eta_nat _ := rfl

/-! ### 4. Main Theorem -/

/-- Main theorem for `mo-373097` (*Lax monoidal fibrant replacement for marked simplicial sets*):

1. **Adjoint triple & product preservation**: `flat ⊣ forgetMarked ⊣ sharp` holds naturally
   on `MarkedSSet`, and `flat`, `forgetMarked`, and `sharp` preserve Cartesian products.
2. **Rigidity, uniqueness, and composition of lax monoidal replacements**:
   - Whenever `R(1⁺)` is terminal (`MarkedIso (markedTerm (R.obj markedUnit))`), every
     lax monoidal structure `L` on `R` satisfies `κ_{X,Y} ∘ L.mu X Y = id` for all `X, Y`.
   - Whenever `R` preserves finite products (`MarkedIso (markedTerm (R.obj markedUnit))`
     and `∀ X Y, MarkedIso (prodComparison R X Y)`), `R` admits a unique lax monoidal
     structure `L : LaxMonoidalStruct R` (determined by `L.mu = κ⁻¹`).
   - Lax monoidal pointed endofunctors are closed under composition `compPointed R₂ R₁`.
3. **Homotopical equivalence & monoid lifting**:
   - For any homotopical data `H` with 2-out-of-3 and product-closed weak equivalences,
     and any fibrant replacement `R` with a lax monoidal structure `L`, every structure map
     `L.mu X Y : R(X) × R(Y) → R(X × Y)` is a weak equivalence (and if `R(1⁺)` is terminal,
     `prodComparison R X Y` is also a weak equivalence).
   - Every lax monoidal pointed endofunctor `(R, L)` lifts any `MarkedMonoid M` to a
     `MarkedMonoid` on `R.obj M.carrier` such that `R.eta M.carrier` is a monoid homomorphism.
4. **Concrete realization & obstruction**:
   - `sharpReplacement` admits a lax monoidal structure `L` whose structure maps `L.mu X Y`
     are all isomorphisms, and is an idempotent fibrant replacement for the sharp fibrancy
     class `fun X => ∀ e, X.marked e`.
   - `doublePointed` fails to preserve binary products: `¬ MarkedIso (prodComparison doublePointed markedUnit markedUnit)`. -/
theorem main :
    -- (1) Adjoint triple flat ⊣ forgetMarked ⊣ sharp and product preservation
    ((∀ (X : SSet.{u}) (Y : MarkedSSet.{u}),
        ∃ (toF : MarkedHom (flatObj X) Y → SSetHom X Y.base)
          (invF : SSetHom X Y.base → MarkedHom (flatObj X) Y),
          (∀ f, invF (toF f) = f) ∧ (∀ g, toF (invF g) = g)) ∧
     (∀ (X : MarkedSSet.{u}) (Y : SSet.{u}),
        ∃ (toF : MarkedHom X (sharpObj Y) → SSetHom X.base Y)
          (invF : SSetHom X.base Y → MarkedHom X (sharpObj Y)),
          (∀ f, invF (toF f) = f) ∧ (∀ g, toF (invF g) = g)) ∧
     (∀ X Y : SSet.{u},
        MarkedIso (markedPair (flatMap ⟨fun _ p => p.1, fun _ _ => rfl⟩)
          (flatMap ⟨fun _ p => p.2, fun _ _ => rfl⟩) :
            MarkedHom (flatObj (ssetProd X Y)) (markedProd (flatObj X) (flatObj Y)))) ∧
     (∀ X Y : SSet.{u},
        MarkedIso (markedPair (sharpMap ⟨fun _ p => p.1, fun _ _ => rfl⟩)
          (sharpMap ⟨fun _ p => p.2, fun _ _ => rfl⟩) :
            MarkedHom (sharpObj (ssetProd X Y)) (markedProd (sharpObj X) (sharpObj Y))))) ∧
    -- (2) Rigidity, uniqueness, and composition of lax monoidal pointed endofunctors
    ((∀ (R : PointedEndofunctor.{u}) (L : LaxMonoidalStruct R),
        MarkedIso (markedTerm (R.obj markedUnit.{u})) →
        ∀ X Y : MarkedSSet.{u},
          MarkedHom.comp (prodComparison R X Y) (L.mu X Y) =
          MarkedHom.id (markedProd (R.obj X) (R.obj Y))) ∧
     (∀ (R : PointedEndofunctor.{u}),
        MarkedIso (markedTerm (R.obj markedUnit.{u})) →
        (∀ X Y : MarkedSSet.{u}, MarkedIso (prodComparison R X Y)) →
        ∃ L : LaxMonoidalStruct R,
          ∀ L' : LaxMonoidalStruct R,
            L'.eps = L.eps ∧ ∀ X Y, L'.mu X Y = L.mu X Y) ∧
     (∀ (R₂ R₁ : PointedEndofunctor.{u}),
        LaxMonoidalStruct R₂ → LaxMonoidalStruct R₁ →
        Nonempty (LaxMonoidalStruct (compPointed R₂ R₁)))) ∧
    -- (3) Homotopical equivalence and monoid lifting
    ((∀ (H : HomotopicalData.{u}) (R : PointedEndofunctor.{u}) (L : LaxMonoidalStruct R),
        IsFibrantReplacement H R →
        (∀ X Y : MarkedSSet.{u}, H.W (L.mu X Y)) ∧
        (MarkedIso (markedTerm (R.obj markedUnit.{u})) →
          ∀ X Y : MarkedSSet.{u}, H.W (prodComparison R X Y))) ∧
     (∀ (R : PointedEndofunctor.{u}) (_ : LaxMonoidalStruct R) (M : MarkedMonoid.{u}),
        ∃ N : MarkedMonoid.{u},
          N.carrier = R.obj M.carrier ∧
          ∃ (hEq : N.carrier = R.obj M.carrier),
            IsMarkedMonoidHom (M := M) (N := N) (hEq ▸ R.eta M.carrier))) ∧
    -- (4) Concrete realization (sharpReplacement) and non-product-preserving contrast (doublePointed)
    ((∃ L : LaxMonoidalStruct sharpReplacement.{u},
        (∀ X Y, MarkedIso (L.mu X Y)) ∧
        (∀ X, ∀ e, (sharpReplacement.obj X).marked e) ∧
        (∀ X, MarkedIso (sharpReplacement.eta (sharpReplacement.obj X)))) ∧
     ¬ MarkedIso (prodComparison doublePointed.{u} markedUnit.{u} markedUnit.{u})) := by
  sorry

end OMA.S_mo_373097
