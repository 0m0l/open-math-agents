import Mathlib.Logic.Basic

/-!
# Formalization of MathOverflow 356829: Tensor Algebras and Hopf Monoids in 2Vect_KV vs 2Vect_BC

In Kapranov-Voevodsky 2-vector spaces (`2Vect_KV`), hom-categories are semiadditive without
additive inverses (decategorifying to free modules over the zerosumfree semiring `Nat`), whereas
in Baez-Crans 2-vector spaces (`2Vect_BC`), additive inverses exist (decategorifying to `Int`).
MathOverflow 356829 asks why the tensor bialgebra `T(V)` lacks an antipode in `2Vect_KV`,
whether an alternative (higher) Hopf algebra notion resolves this, and how this contrasts with
group-graded `2Vect_G`.

Our main theorem establishes:
1. Universal Hopf Monoid Equivalence (Street / Chikhladze-Lack-Street): in ANY strict monoidal
   category `C`, a bimonoid `H` admits a classical two-sided antipode `S` if and only if both
   fusion/shear operators `shearLeft H` and `shearRight H` are invertible.
2. Universal Zerosumfree (`2Vect_KV`) Obstruction for Primitive Tensor Bialgebras: over ANY
   zerosumfree commutative semiring `R` with `1 ≠ 0`, the 1-generator tensor bialgebra `T_R(x)`
   (with binomial comultiplication `Δ(x^n) = ∑_{k=0}^n C(n,k) x^k ⊗ x^{n-k}` and primitive `x`)
   admits NEITHER a classical antipode NOR an invertible shear/fusion operator.
3. Concrete `2Vect_KV` (`Nat`) vs `2Vect_BC` (`Int`) Separation: `T_Nat(x)` admits neither an
   antipode nor an invertible shear operator, whereas `T_Int(x)` admits both the classical
   antipode `S(x^n) = (-1)^n x^n` and an explicit two-sided inverse to its shear operator.
4. Concrete `2Vect_G` Group-Like Contrast in `2Vect_KV`: over the exact same zerosumfree
   semiring `Nat`, the group bialgebra `Nat[Z/2Z]` (with group-like comultiplication
   `Δ(g) = g ⊗ g`) admits BOTH a classical antipode and an invertible shear operator.
-/

namespace OMA.S_mo_356829

/-- A strict monoidal category. -/
structure StrictMonCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  unitObj : Obj
  tensorObj : Obj → Obj → Obj
  tensorObj_unit_left : ∀ X : Obj, tensorObj unitObj X = X
  tensorObj_unit_right : ∀ X : Obj, tensorObj X unitObj = X
  tensorObj_assoc : ∀ X Y Z : Obj,
    tensorObj (tensorObj X Y) Z = tensorObj X (tensorObj Y Z)
  tensorMor : ∀ {X₁ Y₁ X₂ Y₂ : Obj},
    Hom X₁ Y₁ → Hom X₂ Y₂ → Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensorMor_id : ∀ X Y : Obj, tensorMor (id X) (id Y) = id (tensorObj X Y)
  tensorMor_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj}
    (g₁ : Hom Y₁ Z₁) (f₁ : Hom X₁ Y₁) (g₂ : Hom Y₂ Z₂) (f₂ : Hom X₂ Y₂),
    comp (tensorMor g₁ g₂) (tensorMor f₁ f₂) = tensorMor (comp g₁ f₁) (comp g₂ f₂)
  tensorMor_unit_left : ∀ {X Y : Obj} (f : Hom X Y),
    Eq.rec (motive := fun U _ => Hom U Y)
      (Eq.rec (motive := fun V _ => Hom (tensorObj unitObj X) V)
        (tensorMor (id unitObj) f) (tensorObj_unit_left Y))
      (tensorObj_unit_left X) = f
  tensorMor_unit_right : ∀ {X Y : Obj} (f : Hom X Y),
    Eq.rec (motive := fun U _ => Hom U Y)
      (Eq.rec (motive := fun V _ => Hom (tensorObj X unitObj) V)
        (tensorMor f (id unitObj)) (tensorObj_unit_right Y))
      (tensorObj_unit_right X) = f
  tensorMor_assoc : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Obj}
    (f₁ : Hom X₁ Y₁) (f₂ : Hom X₂ Y₂) (f₃ : Hom X₃ Y₃),
    Eq.rec (motive := fun U _ => Hom U (tensorObj Y₁ (tensorObj Y₂ Y₃)))
      (Eq.rec (motive := fun V _ => Hom (tensorObj (tensorObj X₁ X₂) X₃) V)
        (tensorMor (tensorMor f₁ f₂) f₃) (tensorObj_assoc Y₁ Y₂ Y₃))
      (tensorObj_assoc X₁ X₂ X₃) = tensorMor f₁ (tensorMor f₂ f₃)

/-- Transport a morphism along equalities of domain and codomain objects. -/
def castHom {C : StrictMonCat} {X₁ X₂ Y₁ Y₂ : C.Obj}
    (hx : X₁ = X₂) (hy : Y₁ = Y₂) (f : C.Hom X₁ Y₁) : C.Hom X₂ Y₂ := by
  cases hx
  cases hy
  exact f

/-- Invertibility of a morphism in `C`. -/
def IsIso (C : StrictMonCat) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- A bimonoid (monoid + comonoid) in a strict monoidal category `C`, carrying the associativity,
unitality, coassociativity, and counitality axioms needed for convolution and shear operators. -/
structure Bimonoid (C : StrictMonCat) where
  X : C.Obj
  mul : C.Hom (C.tensorObj X X) X
  unit : C.Hom C.unitObj X
  comul : C.Hom X (C.tensorObj X X)
  counit : C.Hom X C.unitObj
  mul_assoc :
    C.comp mul (C.tensorMor mul (C.id X)) =
    C.comp mul (C.comp (C.tensorMor (C.id X) mul)
      (castHom rfl (C.tensorObj_assoc X X X) (C.id (C.tensorObj (C.tensorObj X X) X))))
  mul_unit_left :
    C.comp mul (C.tensorMor unit (C.id X)) =
    castHom (C.tensorObj_unit_left X).symm rfl (C.id X)
  mul_unit_right :
    C.comp mul (C.tensorMor (C.id X) unit) =
    castHom (C.tensorObj_unit_right X).symm rfl (C.id X)
  comul_coassoc :
    C.comp (C.tensorMor comul (C.id X)) comul =
    C.comp (castHom (C.tensorObj_assoc X X X) rfl (C.id (C.tensorObj (C.tensorObj X X) X)))
      (C.comp (C.tensorMor (C.id X) comul) comul)
  comul_counit_left :
    C.comp (C.tensorMor counit (C.id X)) comul =
    castHom rfl (C.tensorObj_unit_left X).symm (C.id X)
  comul_counit_right :
    C.comp (C.tensorMor (C.id X) counit) comul =
    castHom rfl (C.tensorObj_unit_right X).symm (C.id X)

/-- Classical two-sided antipode on a bimonoid `H` in `C`. -/
def HasAntipode {C : StrictMonCat} (H : Bimonoid C) : Prop :=
  ∃ S : C.Hom H.X H.X,
    C.comp H.mul (C.comp (C.tensorMor S (C.id H.X)) H.comul) = C.comp H.unit H.counit ∧
    C.comp H.mul (C.comp (C.tensorMor (C.id H.X) S) H.comul) = C.comp H.unit H.counit

/-- Left fusion / shear operator `(m ⊗ id) ∘ α⁻¹ ∘ (id ⊗ Δ) : X ⊗ X -> X ⊗ X`. -/
def shearLeft {C : StrictMonCat} (H : Bimonoid C) :
    C.Hom (C.tensorObj H.X H.X) (C.tensorObj H.X H.X) :=
  C.comp (C.tensorMor H.mul (C.id H.X))
    (C.comp
      (castHom (C.tensorObj_assoc H.X H.X H.X) rfl
        (C.id (C.tensorObj (C.tensorObj H.X H.X) H.X)))
      (C.tensorMor (C.id H.X) H.comul))

/-- Right fusion / shear operator `(id ⊗ m) ∘ α ∘ (Δ ⊗ id) : X ⊗ X -> X ⊗ X`. -/
def shearRight {C : StrictMonCat} (H : Bimonoid C) :
    C.Hom (C.tensorObj H.X H.X) (C.tensorObj H.X H.X) :=
  C.comp (C.tensorMor (C.id H.X) H.mul)
    (C.comp
      (castHom rfl (C.tensorObj_assoc H.X H.X H.X)
        (C.id (C.tensorObj (C.tensorObj H.X H.X) H.X)))
      (C.tensorMor H.comul (C.id H.X)))

/-- A commutative semiring (rig), modeling scalars of `2Vect_KV` (`Nat`) and `2Vect_BC` (`Int`). -/
structure CommSemiringData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_mul : ∀ a, mul zero a = zero
  mul_zero : ∀ a, mul a zero = zero
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- Zerosumfreeness: no nontrivial additive inverses (`a + b = 0 -> a = 0 ∧ b = 0`). -/
def IsZeroSumFree (R : CommSemiringData) : Prop :=
  ∀ a b : R.Carrier, R.add a b = R.zero → a = R.zero ∧ b = R.zero

def ofNatR (R : CommSemiringData) : Nat → R.Carrier
  | 0 => R.zero
  | n + 1 => R.add (ofNatR R n) R.one

def sumRange (R : CommSemiringData) : Nat → (Nat → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | n + 1, f => R.add (sumRange R n f) (f n)

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Concrete semiring `Nat` (decategorified scalar rig of `2Vect_KV`). -/
def natSemiring : CommSemiringData where
  Carrier := Nat
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  add_comm := Nat.add_comm
  add_assoc := Nat.add_assoc
  zero_mul := Nat.zero_mul
  mul_zero := Nat.mul_zero
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  mul_comm := Nat.mul_comm
  mul_assoc := Nat.mul_assoc
  left_distrib := Nat.mul_add
  right_distrib := Nat.add_mul

/-- Concrete ring `Int` (decategorified scalar ring of `2Vect_BC`). -/
def intSemiring : CommSemiringData where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  mul := Int.mul
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

/-! ### 1-Generator Tensor Bialgebra `T_R(x)` (primitive generator `x`, `Δ(x^n) = ∑ C(n,k) x^k ⊗ x^{n-k}`) -/

/-- Entry `(n, m)` of `m ∘ (S ⊗ id) ∘ Δ` on `T_R(x)`. -/
def tensorLeftConv (R : CommSemiringData) (S : Nat → Nat → R.Carrier) (n m : Nat) : R.Carrier :=
  sumRange R (n + 1) (fun k =>
    if n - k ≤ m then R.mul (ofNatR R (binom n k)) (S k (m - (n - k))) else R.zero)

/-- Entry `(n, m)` of `m ∘ (id ⊗ S) ∘ Δ` on `T_R(x)`. -/
def tensorRightConv (R : CommSemiringData) (S : Nat → Nat → R.Carrier) (n m : Nat) : R.Carrier :=
  sumRange R (n + 1) (fun k =>
    if k ≤ m then R.mul (ofNatR R (binom n k)) (S (n - k) (m - k)) else R.zero)

/-- Entry `(n, m)` of `η ∘ ε` on `T_R(x)`. -/
def tensorUnitCounit (R : CommSemiringData) (n m : Nat) : R.Carrier :=
  if n = 0 ∧ m = 0 then R.one else R.zero

/-- `S` is a classical two-sided antipode of the tensor bialgebra `T_R(x)`. -/
def IsTensorAntipode (R : CommSemiringData) (S : Nat → Nat → R.Carrier) : Prop :=
  ∀ n m : Nat,
    tensorLeftConv R S n m = tensorUnitCounit R n m ∧
    tensorRightConv R S n m = tensorUnitCounit R n m

/-- Entry `((a, b), (c, d))` of the left shear operator `sh_L(x^a ⊗ x^b) = ∑ C(b,d) x^{a+b-d} ⊗ x^d`. -/
def tensorShearLeft (R : CommSemiringData) (p q : Nat × Nat) : R.Carrier :=
  if q.2 ≤ p.2 ∧ p.1 + (p.2 - q.2) = q.1 then ofNatR R (binom p.2 q.2) else R.zero

/-- Entry `(p, q)` of the composition `B ∘ A` of degree-bounded matrices on `Nat × Nat`. -/
def pairMatComp (R : CommSemiringData)
    (B A : (Nat × Nat) → (Nat × Nat) → R.Carrier) (p q : Nat × Nat) : R.Carrier :=
  sumRange R (p.1 + p.2 + 1) (fun s =>
    sumRange R (s + 1) (fun a =>
      R.mul (A p (a, s - a)) (B (a, s - a) q)))

def pairKronecker (R : CommSemiringData) (p q : Nat × Nat) : R.Carrier :=
  if p = q then R.one else R.zero

/-- `T` is a degree-bounded two-sided inverse to the shear operator `tensorShearLeft R`. -/
def IsTensorShearLeftInv (R : CommSemiringData) (T : (Nat × Nat) → (Nat × Nat) → R.Carrier) : Prop :=
  (∀ p q : Nat × Nat, q.1 + q.2 > p.1 + p.2 → T p q = R.zero) ∧
  (∀ p q : Nat × Nat, pairMatComp R (tensorShearLeft R) T p q = pairKronecker R p q) ∧
  (∀ p q : Nat × Nat, pairMatComp R T (tensorShearLeft R) p q = pairKronecker R p q)

/-! ### Group-Like Bialgebra `R[Z/2Z]` (decategorification of `2Vect_{Z/2Z}`) -/

def z2LeftConv (R : CommSemiringData) (S : Bool → Bool → R.Carrier) (g h : Bool) : R.Carrier :=
  S g (xor h g)

def z2RightConv (R : CommSemiringData) (S : Bool → Bool → R.Carrier) (g h : Bool) : R.Carrier :=
  S g (xor g h)

def z2UnitCounit (R : CommSemiringData) (_g h : Bool) : R.Carrier :=
  if h = false then R.one else R.zero

def IsZ2Antipode (R : CommSemiringData) (S : Bool → Bool → R.Carrier) : Prop :=
  ∀ g h : Bool,
    z2LeftConv R S g h = z2UnitCounit R g h ∧
    z2RightConv R S g h = z2UnitCounit R g h

def z2ShearLeft (R : CommSemiringData) (p q : Bool × Bool) : R.Carrier :=
  if p.2 = q.2 ∧ xor p.1 p.2 = q.1 then R.one else R.zero

def z2PairMatComp (R : CommSemiringData)
    (B A : (Bool × Bool) → (Bool × Bool) → R.Carrier) (p q : Bool × Bool) : R.Carrier :=
  R.add
    (R.add (R.mul (A p (false, false)) (B (false, false) q))
           (R.mul (A p (false, true)) (B (false, true) q)))
    (R.add (R.mul (A p (true, false)) (B (true, false) q))
           (R.mul (A p (true, true)) (B (true, true) q)))

def z2PairKronecker (R : CommSemiringData) (p q : Bool × Bool) : R.Carrier :=
  if p = q then R.one else R.zero

def IsZ2ShearLeftInv (R : CommSemiringData) (T : (Bool × Bool) → (Bool × Bool) → R.Carrier) : Prop :=
  (∀ p q : Bool × Bool, z2PairMatComp R (z2ShearLeft R) T p q = z2PairKronecker R p q) ∧
  (∀ p q : Bool × Bool, z2PairMatComp R T (z2ShearLeft R) p q = z2PairKronecker R p q)

theorem main :
    -- (1) Universal Street Hopf Monoid Equivalence in any strict monoidal category:
    (∀ (C : StrictMonCat) (H : Bimonoid C),
      HasAntipode H ↔ (IsIso C (shearLeft H) ∧ IsIso C (shearRight H))) ∧
    -- (2) Universal Zerosumfree (`2Vect_KV`) Obstruction for Primitive Tensor Bialgebras:
    (∀ (R : CommSemiringData),
      IsZeroSumFree R → R.one ≠ R.zero →
      (¬ ∃ S : Nat → Nat → R.Carrier, IsTensorAntipode R S) ∧
      (¬ ∃ T : (Nat × Nat) → (Nat × Nat) → R.Carrier, IsTensorShearLeftInv R T)) ∧
    -- (3) Concrete `2Vect_KV` (`Nat`) vs `2Vect_BC` (`Int`) Separation on `T_R(x)`:
    (IsZeroSumFree natSemiring ∧
     natSemiring.one ≠ natSemiring.zero ∧
     (¬ ∃ S : Nat → Nat → Nat, IsTensorAntipode natSemiring S) ∧
     (¬ ∃ T : (Nat × Nat) → (Nat × Nat) → Nat, IsTensorShearLeftInv natSemiring T) ∧
     ¬ IsZeroSumFree intSemiring ∧
     (∃ S : Nat → Nat → Int, IsTensorAntipode intSemiring S) ∧
     (∃ T : (Nat × Nat) → (Nat × Nat) → Int, IsTensorShearLeftInv intSemiring T)) ∧
    -- (4) Concrete `2Vect_G` Group-Like Contrast in `2Vect_KV` (`Nat[Z/2Z]`):
    ((∃ S : Bool → Bool → Nat, IsZ2Antipode natSemiring S) ∧
     (∃ T : (Bool × Bool) → (Bool × Bool) → Nat, IsZ2ShearLeftInv natSemiring T)) := by
  sorry

end OMA.S_mo_356829
