import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 118659: Compatibility between strength and costrength of a monoidal monad

Source: https://mathoverflow.net/questions/118659/compatibility-between-strength-and-costrength-of-a-monoidal-monad

Let `C` be a (right-)closed monoidal category and `T : C -> C` a monad on `C`.
We formalize:
1. Kock's bijection between tensorial strengths `sigma_{A,B} : A (x) T B -> T (A (x) B)`
   and `C`-enrichments `tau_{A,B} : [A, B] -> [T A, T B]` compatible with `eta` and `mu`.
2. The 1-to-1 correspondence between cotensorial strengths `sigma'_{A,B} : T A (x) B -> T (A (x) B)`
   and natural transformations `tau'_{A,B} : T [A, B] -> [A, T B]` satisfying the unit,
   currying, and monad (`eta`, `mu`) compatibility diagrams.
3. The exact mate equivalences for the two monoidal-monad compatibility diagrams:
   - `(diamond)` on `T A (x) T B -> T (A (x) B)` is equivalent to the purely `(tau, tau')`
     diagram `[T A, mu_B] o tau'_{T A, T B} o T(tau_{A, B}) = [T A, mu_B] o tau_{A, T B} o tau'_{A, B}`.
   - `(heart)` on `(A (x) T B) (x) C -> T ((A (x) B) (x) C)` is equivalent to the mixed
     `(tau, tau', sigma')` diagram
     `c_{T B, C, T D} o [sigma'_{B, C}, T D] o tau_{B (x) C, D} = [T B, tau'_{C, D}] o tau_{B, [C, D]} o c_{B, C, D}`.
4. Non-degenerate witnesses:
   - Positive: the commutative `Z/2`-writer monad on `Set` satisfies both `(diamond)` and `(heart)`.
   - Negative (separating `(diamond)` from `(heart)`): a non-commutative 3-element writer monad
     on `Set` satisfies `(heart)` but fails `(diamond)` (and its `(tau, tau')` mate).
   - Negative (separating `(heart)` from mere strength/costrength): a `Z/2^3`-writer monad on
     `Z/2`-graded sets with non-commuting coordinate-swap automorphisms gives valid strength
     and costrength that fail `(heart)` (and its `(tau, tau', sigma')` mate).
-/

namespace OMA.S_mo_118659

/-! ### 1. Right-Closed Monoidal Categories -/

/-- A right-closed monoidal category (internal hom `[A, B]` right adjoint to `(-) (x) A`). -/
structure ClosedMonoidalCat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ A : Obj, Hom A A
  comp : ∀ {A B C : Obj}, Hom B C → Hom A B → Hom A C
  id_comp : ∀ {A B : Obj} (f : Hom A B), comp (id B) f = f
  comp_id : ∀ {A B : Obj} (f : Hom A B), comp f (id A) = f
  comp_assoc : ∀ {A B C D : Obj} (h : Hom C D) (g : Hom B C) (f : Hom A B),
    comp (comp h g) f = comp h (comp g f)
  unitObj : Obj
  tensor : Obj → Obj → Obj
  tensorHom : ∀ {A₁ A₂ B₁ B₂ : Obj}, Hom A₁ A₂ → Hom B₁ B₂ → Hom (tensor A₁ B₁) (tensor A₂ B₂)
  tensor_id : ∀ (A B : Obj), tensorHom (id A) (id B) = id (tensor A B)
  tensor_comp : ∀ {A₁ A₂ A₃ B₁ B₂ B₃ : Obj}
    (f₂ : Hom A₂ A₃) (f₁ : Hom A₁ A₂) (g₂ : Hom B₂ B₃) (g₁ : Hom B₁ B₂),
    tensorHom (comp f₂ f₁) (comp g₂ g₁) = comp (tensorHom f₂ g₂) (tensorHom f₁ g₁)
  assocHom : ∀ A B C : Obj, Hom (tensor (tensor A B) C) (tensor A (tensor B C))
  assocInv : ∀ A B C : Obj, Hom (tensor A (tensor B C)) (tensor (tensor A B) C)
  assoc_inv_hom : ∀ A B C : Obj, comp (assocInv A B C) (assocHom A B C) = id _
  assoc_hom_inv : ∀ A B C : Obj, comp (assocHom A B C) (assocInv A B C) = id _
  assoc_nat : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : Obj}
    (f : Hom A₁ A₂) (g : Hom B₁ B₂) (h : Hom C₁ C₂),
    comp (assocHom A₂ B₂ C₂) (tensorHom (tensorHom f g) h) =
    comp (tensorHom f (tensorHom g h)) (assocHom A₁ B₁ C₁)
  leftUnitHom : ∀ A : Obj, Hom (tensor unitObj A) A
  leftUnitInv : ∀ A : Obj, Hom A (tensor unitObj A)
  leftUnit_inv_hom : ∀ A : Obj, comp (leftUnitInv A) (leftUnitHom A) = id _
  leftUnit_hom_inv : ∀ A : Obj, comp (leftUnitHom A) (leftUnitInv A) = id _
  leftUnit_nat : ∀ {A B : Obj} (f : Hom A B),
    comp (leftUnitHom B) (tensorHom (id unitObj) f) = comp f (leftUnitHom A)
  rightUnitHom : ∀ A : Obj, Hom (tensor A unitObj) A
  rightUnitInv : ∀ A : Obj, Hom A (tensor A unitObj)
  rightUnit_inv_hom : ∀ A : Obj, comp (rightUnitInv A) (rightUnitHom A) = id _
  rightUnit_hom_inv : ∀ A : Obj, comp (rightUnitHom A) (rightUnitInv A) = id _
  rightUnit_nat : ∀ {A B : Obj} (f : Hom A B),
    comp (rightUnitHom B) (tensorHom f (id unitObj)) = comp f (rightUnitHom A)
  pentagon : ∀ A B C D : Obj,
    comp (assocHom A B (tensor C D)) (assocHom (tensor A B) C D) =
    comp (tensorHom (id A) (assocHom B C D))
      (comp (assocHom A (tensor B C) D) (tensorHom (assocHom A B C) (id D)))
  triangle : ∀ A B : Obj,
    comp (tensorHom (id A) (leftUnitHom B)) (assocHom A unitObj B) =
    tensorHom (rightUnitHom A) (id B)
  ihom : Obj → Obj → Obj
  curry : ∀ {X A B : Obj}, Hom (tensor X A) B → Hom X (ihom A B)
  uncurry : ∀ {X A B : Obj}, Hom X (ihom A B) → Hom (tensor X A) B
  curry_uncurry : ∀ {X A B : Obj} (g : Hom X (ihom A B)), curry (uncurry g) = g
  uncurry_curry : ∀ {X A B : Obj} (f : Hom (tensor X A) B), uncurry (curry f) = f
  curry_nat_left : ∀ {X Y A B : Obj} (f : Hom (tensor Y A) B) (g : Hom X Y),
    curry (comp f (tensorHom g (id A))) = comp (curry f) g

namespace ClosedMonoidalCat

variable (C : ClosedMonoidalCat)

/-- Evaluation morphism `ev_{A, B} : [A, B] (x) A -> B`. -/
def ev (A B : C.Obj) : C.Hom (C.tensor (C.ihom A B) A) B :=
  C.uncurry (C.id (C.ihom A B))

/-- Coevaluation morphism `coev_{X, A} : X -> [A, X (x) A]`. -/
def coev (X A : C.Obj) : C.Hom X (C.ihom A (C.tensor X A)) :=
  C.curry (C.id (C.tensor X A))

/-- Bifunctorial action of internal hom: `ihomMap f g : [A₂, B₁] -> [A₁, B₂]`. -/
def ihomMap {A₁ A₂ B₁ B₂ : C.Obj} (f : C.Hom A₁ A₂) (g : C.Hom B₁ B₂) :
    C.Hom (C.ihom A₂ B₁) (C.ihom A₁ B₂) :=
  C.curry (C.comp g (C.comp (C.ev A₂ B₁) (C.tensorHom (C.id (C.ihom A₂ B₁)) f)))

/-- Internal identity `iid_A : I -> [A, A]`. -/
def iid (A : C.Obj) : C.Hom C.unitObj (C.ihom A A) :=
  C.curry (C.leftUnitHom A)

/-- Internal composition `icompose_{A, B, C} : [B, C] (x) [A, B] -> [A, C]`. -/
def icompose (A B D : C.Obj) :
    C.Hom (C.tensor (C.ihom B D) (C.ihom A B)) (C.ihom A D) :=
  C.curry
    (C.comp (C.ev B D)
      (C.comp (C.tensorHom (C.id (C.ihom B D)) (C.ev A B))
        (C.assocHom (C.ihom B D) (C.ihom A B) A)))

/-- Canonical unit-hom morphism `j_B : B -> [I, B]`. -/
def unitIhomHom (B : C.Obj) : C.Hom B (C.ihom C.unitObj B) :=
  C.curry (C.rightUnitHom B)

/-- Canonical currying morphism `c_{A, B, D} : [A (x) B, D] -> [A, [B, D]]`. -/
def curryIhomHom (A B D : C.Obj) :
    C.Hom (C.ihom (C.tensor A B) D) (C.ihom A (C.ihom B D)) :=
  C.curry
    (C.curry
      (C.comp (C.ev (C.tensor A B) D)
        (C.assocHom (C.ihom (C.tensor A B) D) A B)))

end ClosedMonoidalCat

/-! ### 2. Monads, Strengths, Costrengths, and Their Mates -/

/-- A monad `(T, eta, mu)` on a right-closed monoidal category `C`. -/
structure MonadOn (C : ClosedMonoidalCat) where
  onObj : C.Obj → C.Obj
  onHom : ∀ {A B : C.Obj}, C.Hom A B → C.Hom (onObj A) (onObj B)
  map_id : ∀ A : C.Obj, onHom (C.id A) = C.id (onObj A)
  map_comp : ∀ {A B D : C.Obj} (g : C.Hom B D) (f : C.Hom A B),
    onHom (C.comp g f) = C.comp (onHom g) (onHom f)
  eta : ∀ A : C.Obj, C.Hom A (onObj A)
  eta_nat : ∀ {A B : C.Obj} (f : C.Hom A B),
    C.comp (onHom f) (eta A) = C.comp (eta B) f
  mu : ∀ A : C.Obj, C.Hom (onObj (onObj A)) (onObj A)
  mu_nat : ∀ {A B : C.Obj} (f : C.Hom A B),
    C.comp (onHom f) (mu A) = C.comp (mu B) (onHom (onHom f))
  mu_eta_left : ∀ A : C.Obj, C.comp (mu A) (eta (onObj A)) = C.id (onObj A)
  mu_eta_right : ∀ A : C.Obj, C.comp (mu A) (onHom (eta A)) = C.id (onObj A)
  mu_assoc : ∀ A : C.Obj,
    C.comp (mu A) (mu (onObj A)) = C.comp (mu A) (onHom (mu A))

/-- Left tensorial strength `sigma_{A, B} : A (x) T B -> T (A (x) B)` on a monad `T`. -/
structure TensorialStrength {C : ClosedMonoidalCat} (T : MonadOn C) where
  σ : ∀ A B : C.Obj, C.Hom (C.tensor A (T.onObj B)) (T.onObj (C.tensor A B))
  σ_nat : ∀ {A₁ A₂ B₁ B₂ : C.Obj} (f : C.Hom A₁ A₂) (g : C.Hom B₁ B₂),
    C.comp (T.onHom (C.tensorHom f g)) (σ A₁ B₁) =
    C.comp (σ A₂ B₂) (C.tensorHom f (T.onHom g))
  σ_leftUnit : ∀ B : C.Obj,
    C.comp (T.onHom (C.leftUnitHom B)) (σ C.unitObj B) = C.leftUnitHom (T.onObj B)
  σ_assoc : ∀ A B D : C.Obj,
    C.comp (T.onHom (C.assocHom A B D)) (σ (C.tensor A B) D) =
    C.comp (σ A (C.tensor B D))
      (C.comp (C.tensorHom (C.id A) (σ B D)) (C.assocHom A B (T.onObj D)))
  σ_eta : ∀ A B : C.Obj,
    C.comp (σ A B) (C.tensorHom (C.id A) (T.eta B)) = T.eta (C.tensor A B)
  σ_mu : ∀ A B : C.Obj,
    C.comp (σ A B) (C.tensorHom (C.id A) (T.mu B)) =
    C.comp (T.mu (C.tensor A B)) (C.comp (T.onHom (σ A B)) (σ A (T.onObj B)))

/-- Kock's `C`-enrichment `tau_{A, B} : [A, B] -> [T A, T B]` of a monad `T`. -/
structure KockEnrichment {C : ClosedMonoidalCat} (T : MonadOn C) where
  τ : ∀ A B : C.Obj, C.Hom (C.ihom A B) (C.ihom (T.onObj A) (T.onObj B))
  τ_nat : ∀ {A₁ A₂ B₁ B₂ : C.Obj} (f : C.Hom A₁ A₂) (g : C.Hom B₁ B₂),
    C.comp (C.ihomMap (T.onHom f) (T.onHom g)) (τ A₂ B₁) =
    C.comp (τ A₁ B₂) (C.ihomMap f g)
  τ_id : ∀ A : C.Obj,
    C.comp (τ A A) (C.iid A) = C.iid (T.onObj A)
  τ_comp : ∀ A B D : C.Obj,
    C.comp (τ A D) (C.icompose A B D) =
    C.comp (C.icompose (T.onObj A) (T.onObj B) (T.onObj D)) (C.tensorHom (τ B D) (τ A B))
  τ_eta : ∀ A B : C.Obj,
    C.comp (C.ihomMap (T.eta A) (C.id (T.onObj B))) (τ A B) =
    C.ihomMap (C.id A) (T.eta B)
  τ_mu : ∀ A B : C.Obj,
    C.comp (C.ihomMap (T.mu A) (C.id (T.onObj B))) (τ A B) =
    C.comp (C.ihomMap (C.id (T.onObj (T.onObj A))) (T.mu B))
      (C.comp (τ (T.onObj A) (T.onObj B)) (τ A B))

/-- Right tensorial strength (costrength) `sigma'_{A, B} : T A (x) B -> T (A (x) B)`. -/
structure CotensorialStrength {C : ClosedMonoidalCat} (T : MonadOn C) where
  σ' : ∀ A B : C.Obj, C.Hom (C.tensor (T.onObj A) B) (T.onObj (C.tensor A B))
  σ'_nat : ∀ {A₁ A₂ B₁ B₂ : C.Obj} (f : C.Hom A₁ A₂) (g : C.Hom B₁ B₂),
    C.comp (T.onHom (C.tensorHom f g)) (σ' A₁ B₁) =
    C.comp (σ' A₂ B₂) (C.tensorHom (T.onHom f) g)
  σ'_rightUnit : ∀ A : C.Obj,
    C.comp (T.onHom (C.rightUnitHom A)) (σ' A C.unitObj) = C.rightUnitHom (T.onObj A)
  σ'_assoc : ∀ A B D : C.Obj,
    C.comp (T.onHom (C.assocHom A B D))
      (C.comp (σ' (C.tensor A B) D) (C.tensorHom (σ' A B) (C.id D))) =
    C.comp (σ' A (C.tensor B D)) (C.assocHom (T.onObj A) B D)
  σ'_eta : ∀ A B : C.Obj,
    C.comp (σ' A B) (C.tensorHom (T.eta A) (C.id B)) = T.eta (C.tensor A B)
  σ'_mu : ∀ A B : C.Obj,
    C.comp (σ' A B) (C.tensorHom (T.mu A) (C.id B)) =
    C.comp (T.mu (C.tensor A B)) (C.comp (T.onHom (σ' A B)) (σ' (T.onObj A) B))

/-- Mate transformation `tau'_{A, B} : T [A, B] -> [A, T B]` corresponding to a costrength `sigma'`. -/
structure CotensorialMate {C : ClosedMonoidalCat} (T : MonadOn C) where
  τ' : ∀ A B : C.Obj, C.Hom (T.onObj (C.ihom A B)) (C.ihom A (T.onObj B))
  τ'_nat : ∀ {A₁ A₂ B₁ B₂ : C.Obj} (f : C.Hom A₁ A₂) (g : C.Hom B₁ B₂),
    C.comp (C.ihomMap f (T.onHom g)) (τ' A₂ B₁) =
    C.comp (τ' A₁ B₂) (T.onHom (C.ihomMap f g))
  τ'_unit : ∀ B : C.Obj,
    C.comp (τ' C.unitObj B) (T.onHom (C.unitIhomHom B)) = C.unitIhomHom (T.onObj B)
  τ'_curry : ∀ A B D : C.Obj,
    C.comp (C.curryIhomHom A B (T.onObj D)) (τ' (C.tensor A B) D) =
    C.comp (C.ihomMap (C.id A) (τ' B D))
      (C.comp (τ' A (C.ihom B D)) (T.onHom (C.curryIhomHom A B D)))
  τ'_eta : ∀ A B : C.Obj,
    C.comp (τ' A B) (T.eta (C.ihom A B)) = C.ihomMap (C.id A) (T.eta B)
  τ'_mu : ∀ A B : C.Obj,
    C.comp (τ' A B) (T.mu (C.ihom A B)) =
    C.comp (C.ihomMap (C.id A) (T.mu B))
      (C.comp (τ' A (T.onObj B)) (T.onHom (τ' A B)))

/-- Canonical map `sigma |-> tau` from left strength to `[A, B] -> [T A, T B]`. -/
def strengthToTau {C : ClosedMonoidalCat} {T : MonadOn C}
    (S : TensorialStrength T) (A B : C.Obj) :
    C.Hom (C.ihom A B) (C.ihom (T.onObj A) (T.onObj B)) :=
  C.curry (C.comp (T.onHom (C.ev A B)) (S.σ (C.ihom A B) A))

/-- Canonical map `sigma' |-> tau'` from right strength to `T [A, B] -> [A, T B]`. -/
def costrengthToTau' {C : ClosedMonoidalCat} {T : MonadOn C}
    (S' : CotensorialStrength T) (A B : C.Obj) :
    C.Hom (T.onObj (C.ihom A B)) (C.ihom A (T.onObj B)) :=
  C.curry (C.comp (T.onHom (C.ev A B)) (S'.σ' (C.ihom A B) A))

/-! ### 3. Compatibility Diagrams `(diamond)` and `(heart)` and Their Mates -/

/-- Compatibility diagram `(diamond)`: commutativity of `sigma` and `sigma'` on `T A (x) T B`. -/
def CompatDiamond {C : ClosedMonoidalCat} {T : MonadOn C}
    (S : TensorialStrength T) (S' : CotensorialStrength T) : Prop :=
  ∀ A B : C.Obj,
    C.comp (T.mu (C.tensor A B)) (C.comp (T.onHom (S'.σ' A B)) (S.σ (T.onObj A) B)) =
    C.comp (T.mu (C.tensor A B)) (C.comp (T.onHom (S.σ A B)) (S'.σ' A (T.onObj B)))

/-- Mate diagram for `(diamond)` purely in terms of `tau` and `tau'` (Brandenburg's conjecture / Shulman's comment). -/
def MateDiamond {C : ClosedMonoidalCat} {T : MonadOn C}
    (τ : ∀ A B : C.Obj, C.Hom (C.ihom A B) (C.ihom (T.onObj A) (T.onObj B)))
    (τ' : ∀ A B : C.Obj, C.Hom (T.onObj (C.ihom A B)) (C.ihom A (T.onObj B))) : Prop :=
  ∀ A B : C.Obj,
    C.comp (C.ihomMap (C.id (T.onObj A)) (T.mu B))
      (C.comp (τ' (T.onObj A) (T.onObj B)) (T.onHom (τ A B))) =
    C.comp (C.ihomMap (C.id (T.onObj A)) (T.mu B))
      (C.comp (τ A (T.onObj B)) (τ' A B))

/-- Compatibility diagram `(heart)`: associativity of `sigma` and `sigma'` on `(A (x) T B) (x) C`. -/
def CompatHeart {C : ClosedMonoidalCat} {T : MonadOn C}
    (S : TensorialStrength T) (S' : CotensorialStrength T) : Prop :=
  ∀ A B D : C.Obj,
    C.comp (T.onHom (C.assocHom A B D))
      (C.comp (S'.σ' (C.tensor A B) D) (C.tensorHom (S.σ A B) (C.id D))) =
    C.comp (S.σ A (C.tensor B D))
      (C.comp (C.tensorHom (C.id A) (S'.σ' B D)) (C.assocHom A (T.onObj B) D))

/-- Mate diagram for `(heart)` in terms of `tau`, `tau'`, and `sigma'`. -/
def MateHeart {C : ClosedMonoidalCat} {T : MonadOn C}
    (τ : ∀ A B : C.Obj, C.Hom (C.ihom A B) (C.ihom (T.onObj A) (T.onObj B)))
    (τ' : ∀ A B : C.Obj, C.Hom (T.onObj (C.ihom A B)) (C.ihom A (T.onObj B)))
    (S' : CotensorialStrength T) : Prop :=
  ∀ B D E : C.Obj,
    C.comp (C.curryIhomHom (T.onObj B) D (T.onObj E))
      (C.comp (C.ihomMap (S'.σ' B D) (C.id (T.onObj E))) (τ (C.tensor B D) E)) =
    C.comp (C.ihomMap (C.id (T.onObj B)) (τ' D E))
      (C.comp (τ B (C.ihom D E)) (C.curryIhomHom B D E))

/-! ### 4. Concrete Models and Non-Degenerate Witnesses -/

/-- Cartesian closed monoidal category of small types `Set`. -/
def setClosedCat : ClosedMonoidalCat where
  Obj := Type
  Hom A B := A → B
  id _ x := x
  comp g f x := g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  unitObj := PUnit
  tensor A B := A × B
  tensorHom f g p := (f p.1, g p.2)
  tensor_id _ _ := rfl
  tensor_comp _ _ _ _ := rfl
  assocHom _ _ _ p := (p.1.1, (p.1.2, p.2))
  assocInv _ _ _ p := ((p.1, p.2.1), p.2.2)
  assoc_inv_hom _ _ _ := rfl
  assoc_hom_inv _ _ _ := rfl
  assoc_nat _ _ _ := rfl
  leftUnitHom _ p := p.2
  leftUnitInv _ x := (PUnit.unit, x)
  leftUnit_inv_hom _ := rfl
  leftUnit_hom_inv _ := rfl
  leftUnit_nat _ := rfl
  rightUnitHom _ p := p.1
  rightUnitInv _ x := (x, PUnit.unit)
  rightUnit_inv_hom _ := rfl
  rightUnit_hom_inv _ := rfl
  rightUnit_nat _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl
  ihom A B := A → B
  curry f x a := f (x, a)
  uncurry g p := g p.1 p.2
  curry_uncurry _ := rfl
  uncurry_curry _ := rfl
  curry_nat_left _ _ := rfl

/-- Simple monoid structure for writer monads on `Set`. -/
structure SimpleMonoid where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)

/-- The writer monad `T_M(X) = M x X` on `setClosedCat`. -/
def writerMonad (M : SimpleMonoid) : MonadOn setClosedCat where
  onObj A := M.Carrier × A
  onHom f p := (p.1, f p.2)
  map_id _ := rfl
  map_comp _ _ := rfl
  eta _ a := (M.one, a)
  eta_nat _ := rfl
  mu _ p := (M.mul p.1 p.2.1, p.2.2)
  mu_nat _ := rfl
  mu_eta_left _ := funext fun p => Prod.ext (M.one_mul p.1) rfl
  mu_eta_right _ := funext fun p => Prod.ext (M.mul_one p.1) rfl
  mu_assoc _ := funext fun p => Prod.ext (M.mul_assoc p.1 p.2.1 p.2.2.1) rfl

/-- Canonical left strength of the writer monad on `Set`. -/
def writerStrength (M : SimpleMonoid) : TensorialStrength (writerMonad M) where
  σ _ _ p := (p.2.1, (p.1, p.2.2))
  σ_nat _ _ := rfl
  σ_leftUnit _ := rfl
  σ_assoc _ _ _ := rfl
  σ_eta _ _ := rfl
  σ_mu _ _ := rfl

/-- Canonical right strength (costrength) of the writer monad on `Set`. -/
def writerCostrength (M : SimpleMonoid) : CotensorialStrength (writerMonad M) where
  σ' _ _ p := (p.1.1, (p.1.2, p.2))
  σ'_nat _ _ := rfl
  σ'_rightUnit _ := rfl
  σ'_assoc _ _ _ := rfl
  σ'_eta _ _ := rfl
  σ'_mu _ _ := rfl

/-- Commutative monoid `Z/2 = (Bool, false, xor)`. -/
def z2Monoid : SimpleMonoid where
  Carrier := Bool
  one := false
  mul := xor
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

/-- Non-commutative 3-element monoid `Option Bool` with `none` as unit and left-zero multiplication on `some`. -/
def leftZeroMonoid : SimpleMonoid where
  Carrier := Option Bool
  one := none
  mul x y := match x, y with
    | none, y => y
    | some b, _ => some b
  one_mul _ := rfl
  mul_one x := by cases x <;> rfl
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl

/-- `Z/2`-graded sets with Day convolution monoidal structure and right internal hom. -/
def z2GradedObj : Type 1 := Bool → Type

/-- Day convolution `(A (x) B)_g = Sigma h k, PLift (xor h k = g) x A h x B k`. -/
def z2Tensor (A B : Bool → Type) (g : Bool) : Type :=
  Σ h : Bool, Σ k : Bool, PLift (xor h k = g) × A h × B k

/-- Unit object for `Z/2`-graded sets: `I_g = PLift (false = g)`. -/
def z2Unit (g : Bool) : Type := PLift (false = g)

/-- Right internal hom `[A, B]_g = forall h, A h -> B (xor g h)`. -/
def z2Ihom (A B : Bool → Type) (g : Bool) : Type :=
  ∀ h : Bool, A h → B (xor g h)


/-- Closed monoidal category of `Z/2`-graded sets under Day convolution. -/
def z2GradedClosedCat : ClosedMonoidalCat where
  Obj := Bool → Type
  Hom A B := ∀ g : Bool, A g → B g
  id _ _ x := x
  comp g f i x := g i (f i x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  unitObj := z2Unit
  tensor := z2Tensor
  tensorHom f g _ p := ⟨p.1, p.2.1, p.2.2.1, f p.1 p.2.2.2.1, g p.2.1 p.2.2.2.2⟩
  tensor_id _ _ := rfl
  tensor_comp _ _ _ _ := rfl
  assocHom _ _ _ _ p :=
    match p with
    | ⟨_, c, ⟨h123⟩, ⟨a, b, ⟨h12⟩, x, y⟩, z⟩ =>
      ⟨a, xor b c, ⟨by subst h12; subst h123; cases a <;> cases b <;> cases c <;> rfl⟩, x, ⟨b, c, ⟨rfl⟩, y, z⟩⟩
  assocInv _ _ _ _ p :=
    match p with
    | ⟨a, _, ⟨h123⟩, x, ⟨b, c, ⟨h23⟩, y, z⟩⟩ =>
      ⟨xor a b, c, ⟨by subst h23; subst h123; cases a <;> cases b <;> cases c <;> rfl⟩, ⟨a, b, ⟨rfl⟩, x, y⟩, z⟩
  assoc_inv_hom _ _ _ := funext fun _ => funext fun ⟨_, c, ⟨h123⟩, ⟨a, b, ⟨h12⟩, _, _⟩, _⟩ => by
    subst h12; subst h123; cases a <;> cases b <;> cases c <;> rfl
  assoc_hom_inv _ _ _ := funext fun _ => funext fun ⟨a, _, ⟨h123⟩, _, ⟨b, c, ⟨h23⟩, _, _⟩⟩ => by
    subst h23; subst h123; cases a <;> cases b <;> cases c <;> rfl
  assoc_nat _ _ _ := funext fun _ => funext fun ⟨_, c, ⟨h123⟩, ⟨a, b, ⟨h12⟩, _, _⟩, _⟩ => by
    subst h12; subst h123; cases a <;> cases b <;> cases c <;> rfl
  leftUnitHom _ _ p :=
    match p with
    | ⟨_, b, ⟨h⟩, ⟨h0⟩, y⟩ => ((by cases b <;> rfl : xor false b = b).symm.trans (h0 ▸ h)) ▸ y
  leftUnitInv _ g y := ⟨false, g, ⟨(by cases g <;> rfl : xor false g = g)⟩, ⟨rfl⟩, y⟩
  leftUnit_inv_hom _ := funext fun _ => funext fun ⟨_, b, ⟨h⟩, ⟨h0⟩, _⟩ => by
    subst h0; subst h; cases b <;> rfl
  leftUnit_hom_inv _ := funext fun g => funext fun _ => by cases g <;> rfl
  leftUnit_nat _ := funext fun _ => funext fun ⟨_, b, ⟨h⟩, ⟨h0⟩, _⟩ => by
    subst h0; subst h; cases b <;> rfl
  rightUnitHom _ _ p :=
    match p with
    | ⟨a, _, ⟨h⟩, x, ⟨h0⟩⟩ => ((by cases a <;> rfl : xor a false = a).symm.trans (h0 ▸ h)) ▸ x
  rightUnitInv _ g x := ⟨g, false, ⟨(by cases g <;> rfl : xor g false = g)⟩, x, ⟨rfl⟩⟩
  rightUnit_inv_hom _ := funext fun _ => funext fun ⟨a, _, ⟨h⟩, _, ⟨h0⟩⟩ => by
    subst h0; subst h; cases a <;> rfl
  rightUnit_hom_inv _ := funext fun g => funext fun _ => by cases g <;> rfl
  rightUnit_nat _ := funext fun _ => funext fun ⟨a, _, ⟨h⟩, _, ⟨h0⟩⟩ => by
    subst h0; subst h; cases a <;> rfl
  pentagon _ _ _ _ := funext fun _ => funext fun
    ⟨_, d, ⟨h4⟩, ⟨_, c, ⟨h3⟩, ⟨a, b, ⟨h2⟩, _, _⟩, _⟩, _⟩ => by
    subst h2; subst h3; subst h4; cases a <;> cases b <;> cases c <;> cases d <;> rfl
  triangle _ _ := funext fun _ => funext fun
    ⟨_, b, ⟨h2⟩, ⟨a, _, ⟨h1⟩, _, ⟨h0⟩⟩, _⟩ => by
    subst h0; subst h1; subst h2; cases a <;> cases b <;> rfl
  ihom := z2Ihom
  curry f g x h a := f (xor g h) ⟨g, h, ⟨rfl⟩, x, a⟩
  uncurry g _ p :=
    match p with
    | ⟨h, k, ⟨hk⟩, x, a⟩ => hk ▸ (g h x k a)
  curry_uncurry _ := rfl
  uncurry_curry _ := funext fun _ => funext fun ⟨_, _, ⟨hk⟩, _, _⟩ => by
    subst hk; rfl
  curry_nat_left _ _ := rfl

/-- Three-bit abelian group `Z/2^3 = Bool x Bool x Bool` under componentwise `xor`. -/
abbrev Bit3 := Bool × Bool × Bool

def bit3One : Bit3 := (false, false, false)

def bit3Mul (x y : Bit3) : Bit3 :=
  (xor x.1 y.1, xor x.2.1 y.2.1, xor x.2.2 y.2.2)

/-- Involution swapping coordinates 1 and 2 when `h = true`. -/
def phiSwap (h : Bool) (m : Bit3) : Bit3 :=
  if h then (m.2.1, m.1, m.2.2) else m

/-- Involution swapping coordinates 2 and 3 when `h = true`. -/
def psiSwap (h : Bool) (m : Bit3) : Bit3 :=
  if h then (m.1, m.2.2, m.2.1) else m

/-- Graded `Bit3`-writer monad on `z2GradedClosedCat`. -/
def gradedBit3Monad : MonadOn z2GradedClosedCat where
  onObj A g := Bit3 × A g
  onHom f g p := (p.1, f g p.2)
  map_id _ := rfl
  map_comp _ _ := rfl
  eta _ _ a := (bit3One, a)
  eta_nat _ := rfl
  mu _ _ p := (bit3Mul p.1 p.2.1, p.2.2)
  mu_nat _ := rfl
  mu_eta_left _ := funext fun _ => funext fun ⟨⟨b1, b2, b3⟩, _⟩ => by
    cases b1 <;> cases b2 <;> cases b3 <;> rfl
  mu_eta_right _ := funext fun _ => funext fun ⟨⟨b1, b2, b3⟩, _⟩ => by
    cases b1 <;> cases b2 <;> cases b3 <;> rfl
  mu_assoc _ := funext fun _ => funext fun ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩, _⟩ => by
    cases a1 <;> cases a2 <;> cases a3 <;>
    cases b1 <;> cases b2 <;> cases b3 <;>
    cases c1 <;> cases c2 <;> cases c3 <;> rfl

/-- Left strength twisted by `phiSwap` on `gradedBit3Monad`. -/
def gradedPhiStrength : TensorialStrength gradedBit3Monad where
  σ _ _ _ p := (phiSwap p.1 p.2.2.2.2.1, ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.2⟩)
  σ_nat _ _ := rfl
  σ_leftUnit _ := funext fun _ => funext fun ⟨_, b, ⟨h⟩, ⟨h0⟩, _⟩ => by
    subst h0; subst h; cases b <;> rfl
  σ_assoc _ _ _ := funext fun _ => funext fun
    ⟨_, _, ⟨h123⟩, ⟨a, b, ⟨h12⟩, _, _⟩, ⟨m1, m2, m3⟩, _⟩ => by
    subst h12; subst h123
    cases a <;> cases b <;> cases m1 <;> cases m2 <;> cases m3 <;> rfl
  σ_eta _ _ := funext fun _ => funext fun ⟨a, _, _, _, _⟩ => by
    cases a <;> rfl
  σ_mu _ _ := funext fun _ => funext fun
    ⟨a, _, _, _, ⟨m1, m2, m3⟩, ⟨n1, n2, n3⟩, _⟩ => by
    cases a <;> cases m1 <;> cases m2 <;> cases m3 <;>
    cases n1 <;> cases n2 <;> cases n3 <;> rfl

/-- Right strength (costrength) twisted by `psiSwap` on `gradedBit3Monad`. -/
def gradedPsiCostrength : CotensorialStrength gradedBit3Monad where
  σ' _ _ _ p := (psiSwap p.2.1 p.2.2.2.1.1, ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1.2, p.2.2.2.2⟩)
  σ'_nat _ _ := rfl
  σ'_rightUnit _ := funext fun _ => funext fun ⟨a, _, ⟨h⟩, _, ⟨h0⟩⟩ => by
    subst h0; subst h; cases a <;> rfl
  σ'_assoc _ _ _ := funext fun _ => funext fun
    ⟨_, c, ⟨h123⟩, ⟨a, b, ⟨h12⟩, ⟨⟨m1, m2, m3⟩, _⟩, _⟩, _⟩ => by
    subst h12; subst h123
    cases a <;> cases b <;> cases c <;> cases m1 <;> cases m2 <;> cases m3 <;> rfl
  σ'_eta _ _ := funext fun _ => funext fun ⟨_, b, _, _, _⟩ => by
    cases b <;> rfl
  σ'_mu _ _ := funext fun _ => funext fun
    ⟨_, b, _, ⟨⟨m1, m2, m3⟩, ⟨n1, n2, n3⟩, _⟩, _⟩ => by
    cases b <;> cases m1 <;> cases m2 <;> cases m3 <;>
    cases n1 <;> cases n2 <;> cases n3 <;> rfl

/-! ### 5. Main Theorem -/

/-- Main theorem for MathOverflow 118659:
1. Bijection between tensorial strengths `sigma` and Kock `C`-enrichments `tau`.
2. Bijection between cotensorial strengths `sigma'` and mate transformations `tau'`.
3. Exact mate equivalences for both monoidal-monad compatibility diagrams `(diamond)` and `(heart)`.
4. Non-degenerate positive and negative witnesses separating `(diamond)` and `(heart)`. -/
theorem main :
    (∀ (C : ClosedMonoidalCat) (T : MonadOn C),
      Nonempty (TensorialStrength T ≃ KockEnrichment T)) ∧
    (∀ (C : ClosedMonoidalCat) (T : MonadOn C),
      Nonempty (CotensorialStrength T ≃ CotensorialMate T)) ∧
    (∀ (C : ClosedMonoidalCat) (T : MonadOn C)
      (S : TensorialStrength T) (S' : CotensorialStrength T),
      (CompatDiamond S S' ↔ MateDiamond (strengthToTau S) (costrengthToTau' S')) ∧
      (CompatHeart S S' ↔ MateHeart (strengthToTau S) (costrengthToTau' S') S')) ∧
    ((CompatDiamond (writerStrength z2Monoid) (writerCostrength z2Monoid) ∧
      CompatHeart (writerStrength z2Monoid) (writerCostrength z2Monoid)) ∧
     (CompatHeart (writerStrength leftZeroMonoid) (writerCostrength leftZeroMonoid) ∧
      ¬ CompatDiamond (writerStrength leftZeroMonoid) (writerCostrength leftZeroMonoid)) ∧
     ¬ CompatHeart gradedPhiStrength gradedPsiCostrength) := by
  sorry

end OMA.S_mo_118659
