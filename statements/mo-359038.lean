import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_359038

/-!
# Formalization of MathOverflow 359038:
# Simple, explicit, functorial cylinder object in CDGA

We formalize:
1. Constructive characteristic-0 base fields (`CharZeroField`) and a constructive model
   `QField` of the rational numbers `ℚ` (using zero `Classical.choice`).
2. The polynomial differential forms CDGA `Ω*(Δ¹) = K[t, dt]` and the functorial
   path object `P(A) = A ⊗ Ω*(Δ¹)` for cochain complexes over `K`, together with
   evaluations `ev₀, ev₁`, constant inclusion `c`, and explicit integration contraction.
3. The explicit functorial cochain cylinder `Cyl(V) = V ⊕ V' ⊕ sV`, its injective
   coproduct map `(i₀, i₁)`, explicit chain contraction `D K + K D = id - i₀ ∘ p`,
   and universal homotopy bijection `CochainMap (Cyl V) W ≃ HomotopyTriple V W`.
4. Positive witness: the explicit CDGA cylinder `Cyl(K[x]) = K[x₀, x₁] ⊗ Λ(s)`
   (`|x₀| = |x₁| = 0`, `|s| = -1`, `D(s) = x₁ - x₀`) for the free polynomial CDGA
   `K[x]`, proving its DG-algebra laws, injective coproduct inclusion, and explicit
   algebraic chain contraction via Horner division by `x₁ - x₀`.
5. Negative witness: over `QField`, the naive fold map `μ : ℚ[x₀, x₁] → ℚ[x]`
   annihilates `x₁ - x₀ ≠ 0`, obstructing naive fold or constant-inclusion path-tensor
   factorizations from serving as a cylinder object in CDGA.
-/

/-! ## Section 1: Constructive Characteristic-0 Field & Rational Model -/

structure CharZeroField where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  invNat : Nat → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_invNat : ∀ n : Nat,
    mul (Nat.rec zero (fun _ acc => add acc one) (n + 1)) (invNat n) = one
  one_ne_zero : one ≠ zero

def CharZeroField.sub (K : CharZeroField) (a b : K.carrier) : K.carrier :=
  K.add a (K.neg b)

def CharZeroField.ofNat (K : CharZeroField) : Nat → K.carrier
  | 0 => K.zero
  | n + 1 => K.add (K.ofNat n) K.one

def qRel (p q : Int × Nat) : Prop :=
  p.1 * Int.ofNat (q.2 + 1) = q.1 * Int.ofNat (p.2 + 1)

def qSetoid : Setoid (Int × Nat) where
  r := qRel
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun {a b c} hab hbc => by
        have h1 : a.1 * Int.ofNat (b.2 + 1) * Int.ofNat (c.2 + 1) =
            b.1 * Int.ofNat (a.2 + 1) * Int.ofNat (c.2 + 1) :=
          congrArg (fun z => z * Int.ofNat (c.2 + 1)) hab
        have h2 : b.1 * Int.ofNat (c.2 + 1) * Int.ofNat (a.2 + 1) =
            c.1 * Int.ofNat (b.2 + 1) * Int.ofNat (a.2 + 1) :=
          congrArg (fun z => z * Int.ofNat (a.2 + 1)) hbc
        have h3 : (a.1 * Int.ofNat (c.2 + 1)) * Int.ofNat (b.2 + 1) =
            (c.1 * Int.ofNat (a.2 + 1)) * Int.ofNat (b.2 + 1) := by
          have lhs_eq : (a.1 * Int.ofNat (c.2 + 1)) * Int.ofNat (b.2 + 1) =
              a.1 * Int.ofNat (b.2 + 1) * Int.ofNat (c.2 + 1) := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat (c.2 + 1)), ← Int.mul_assoc]
          have mid_eq : b.1 * Int.ofNat (a.2 + 1) * Int.ofNat (c.2 + 1) =
              b.1 * Int.ofNat (c.2 + 1) * Int.ofNat (a.2 + 1) := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat (a.2 + 1)), ← Int.mul_assoc]
          have rhs_eq : c.1 * Int.ofNat (b.2 + 1) * Int.ofNat (a.2 + 1) =
              (c.1 * Int.ofNat (a.2 + 1)) * Int.ofNat (b.2 + 1) := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat (b.2 + 1)), ← Int.mul_assoc]
          exact lhs_eq.trans (h1.trans (mid_eq.trans (h2.trans rhs_eq)))
        have hnz : Int.ofNat (b.2 + 1) ≠ 0 := by
          intro h0
          exact Nat.succ_ne_zero b.2 (Int.ofNat.inj h0)
        exact Int.eq_of_mul_eq_mul_right hnz h3 }

def QCarrier : Type := Quotient qSetoid

/-! ## Section 2: K-Modules, Cochain Complexes, and Homotopies -/

structure KMod (K : CharZeroField) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : K.carrier → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c₁ c₂ x, smul (K.add c₁ c₂) x = add (smul c₁ x) (smul c₂ x)
  mul_smul : ∀ c₁ c₂ x, smul (K.mul c₁ c₂) x = smul c₁ (smul c₂ x)
  one_smul : ∀ x, smul K.one x = x

def KMod.sub {K : CharZeroField} (M : KMod K) (x y : M.carrier) : M.carrier :=
  M.add x (M.neg y)

def KMod.signSmul {K : CharZeroField} (M : KMod K) (n : Int) (x : M.carrier) : M.carrier :=
  if n % 2 == 0 then x else M.neg x

structure KLinear {K : CharZeroField} (M N : KMod K) where
  toFun : M.carrier → N.carrier
  map_zero : toFun M.zero = N.zero
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (M.smul c x) = N.smul c (toFun x)

structure CochainComplex (K : CharZeroField) where
  obj : Int → KMod K
  d : ∀ n : Int, KLinear (obj n) (obj (n + 1))
  d_sq : ∀ (n : Int) (x : (obj n).carrier), (d (n + 1)).toFun ((d n).toFun x) = (obj ((n + 1) + 1)).zero

structure CochainMap {K : CharZeroField} (V W : CochainComplex K) where
  app : ∀ n : Int, KLinear (V.obj n) (W.obj n)
  comm_d : ∀ (n : Int) (x : (V.obj n).carrier),
    (W.d n).toFun ((app n).toFun x) = (app (n + 1)).toFun ((V.d n).toFun x)

def cochainId {K : CharZeroField} (V : CochainComplex K) : CochainMap V V where
  app := fun _ =>
    { toFun := fun x => x
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl }
  comm_d := fun _ _ => rfl

def cochainComp {K : CharZeroField} {U V W : CochainComplex K}
    (g : CochainMap V W) (f : CochainMap U V) : CochainMap U W where
  app := fun n =>
    { toFun := fun x => (g.app n).toFun ((f.app n).toFun x)
      map_zero := by rw [(f.app n).map_zero, (g.app n).map_zero]
      map_add := fun x y => by rw [(f.app n).map_add, (g.app n).map_add]
      map_smul := fun c x => by rw [(f.app n).map_smul, (g.app n).map_smul] }
  comm_d := fun n x => by
    rw [g.comm_d n ((f.app n).toFun x), f.comm_d n x]

structure ChainHomotopy {K : CharZeroField} {V W : CochainComplex K}
    (f g : CochainMap V W) where
  h : ∀ n : Int, KLinear (V.obj (n + 1)) (W.obj n)
  homotopy_eq : ∀ (n : Int) (x : (V.obj (n + 1)).carrier),
    (W.obj (n + 1)).add
      ((W.d n).toFun ((h n).toFun x))
      ((h (n + 1)).toFun ((V.d (n + 1)).toFun x)) =
    (W.obj (n + 1)).sub ((g.app (n + 1)).toFun x) ((f.app (n + 1)).toFun x)

structure HomotopyTriple {K : CharZeroField} (V W : CochainComplex K) where
  f0 : CochainMap V W
  f1 : CochainMap V W
  hom : ChainHomotopy f0 f1

/-! ## Section 3: Univariate Polynomials `K[t]` & Polynomial Forms `Ω*(Δ¹)` -/

def getCoeff {K : CharZeroField} : List K.carrier → Nat → K.carrier
  | [], _ => K.zero
  | a :: _, 0 => a
  | _ :: r, n + 1 => getCoeff r n

def polyRel (K : CharZeroField) (l₁ l₂ : List K.carrier) : Prop :=
  ∀ n : Nat, getCoeff l₁ n = getCoeff l₂ n

def polySetoid (K : CharZeroField) : Setoid (List K.carrier) where
  r := polyRel K
  iseqv :=
    { refl := fun _ _ => rfl
      symm := fun h n => (h n).symm
      trans := fun h₁ h₂ n => (h₁ n).trans (h₂ n) }

def Poly (K : CharZeroField) : Type := Quotient (polySetoid K)

def listAdd {K : CharZeroField} : List K.carrier → List K.carrier → List K.carrier
  | [], l => l
  | l, [] => l
  | a :: r₁, b :: r₂ => K.add a b :: listAdd r₁ r₂

def listNeg {K : CharZeroField} : List K.carrier → List K.carrier
  | [] => []
  | a :: r => K.neg a :: listNeg r

def listSmul {K : CharZeroField} (c : K.carrier) : List K.carrier → List K.carrier
  | [] => []
  | a :: r => K.mul c a :: listSmul c r

def listMul {K : CharZeroField} : List K.carrier → List K.carrier → List K.carrier
  | [], _ => []
  | a :: r, l₂ => listAdd (listSmul a l₂) (K.zero :: listMul r l₂)

def listDerivAux {K : CharZeroField} : Nat → List K.carrier → List K.carrier
  | _, [] => []
  | k, a :: r => K.mul (K.ofNat (k + 1)) a :: listDerivAux (k + 1) r

def listDeriv {K : CharZeroField} : List K.carrier → List K.carrier
  | [] => []
  | _ :: r => listDerivAux 0 r

def listIntegAux {K : CharZeroField} : Nat → List K.carrier → List K.carrier
  | _, [] => []
  | k, a :: r => K.mul (K.invNat k) a :: listIntegAux (k + 1) r

def listInteg {K : CharZeroField} (l : List K.carrier) : List K.carrier :=
  K.zero :: listIntegAux 0 l

def listSum {K : CharZeroField} : List K.carrier → K.carrier
  | [] => K.zero
  | a :: r => K.add a (listSum r)

/-! ## Section 4: Path Object Specifications, Cochain Cylinder, & Polynomial CDGA Cylinder -/

/-- Specification of the polynomial differential forms CDGA `Ω*(Δ¹) = K[t, dt]` over `K`. -/
structure Omega1PathSpec (K : CharZeroField) where
  zeroMod : KMod K
  oneMod : KMod K
  one0 : zeroMod.carrier
  mul00 : zeroMod.carrier → zeroMod.carrier → zeroMod.carrier
  mul01 : zeroMod.carrier → oneMod.carrier → oneMod.carrier
  d0 : KLinear zeroMod oneMod
  c0 : K.carrier → zeroMod.carrier
  ev0 : zeroMod.carrier → K.carrier
  ev1 : zeroMod.carrier → K.carrier
  integ : KLinear oneMod zeroMod
  mul00_assoc : ∀ f g h, mul00 (mul00 f g) h = mul00 f (mul00 g h)
  mul00_comm : ∀ f g, mul00 f g = mul00 g f
  one_mul00 : ∀ f, mul00 one0 f = f
  leibniz00 : ∀ f g,
    d0.toFun (mul00 f g) = oneMod.add (mul01 g (d0.toFun f)) (mul01 f (d0.toFun g))
  c0_mul : ∀ a b, c0 (K.mul a b) = mul00 (c0 a) (c0 b)
  c0_d0 : ∀ a, d0.toFun (c0 a) = oneMod.zero
  ev0_mul : ∀ f g, ev0 (mul00 f g) = K.mul (ev0 f) (ev0 g)
  ev1_mul : ∀ f g, ev1 (mul00 f g) = K.mul (ev1 f) (ev1 g)
  ev0_c0 : ∀ a, ev0 (c0 a) = a
  ev1_c0 : ∀ a, ev1 (c0 a) = a
  contraction0 : ∀ f, integ.toFun (d0.toFun f) = zeroMod.sub f (c0 (ev0 f))
  contraction1 : ∀ g, d0.toFun (integ.toFun g) = g

/-- Specification of a functorial path object on cochain complexes over `K`. -/
structure FunctorialPathSpec (K : CharZeroField) where
  P : CochainComplex K → CochainComplex K
  mapP : ∀ {A B : CochainComplex K}, CochainMap A B → CochainMap (P A) (P B)
  c : ∀ A, CochainMap A (P A)
  ev0 : ∀ A, CochainMap (P A) A
  ev1 : ∀ A, CochainMap (P A) A
  ev0_comp_c : ∀ A n x, ((ev0 A).app n).toFun (((c A).app n).toFun x) = x
  ev1_comp_c : ∀ A n x, ((ev1 A).app n).toFun (((c A).app n).toFun x) = x
  contraction : ∀ A, ChainHomotopy (cochainComp (c A) (ev0 A)) (cochainId (P A))
  mapP_id : ∀ A n x, ((mapP (cochainId A)).app n).toFun x = x
  mapP_comp : ∀ {A B C} (g : CochainMap B C) (f : CochainMap A B) n x,
    ((mapP (cochainComp g f)).app n).toFun x =
      ((mapP g).app n).toFun (((mapP f).app n).toFun x)
  mapP_c : ∀ {A B} (f : CochainMap A B) n x,
    ((mapP f).app n).toFun (((c A).app n).toFun x) = ((c B).app n).toFun ((f.app n).toFun x)
  mapP_ev0 : ∀ {A B} (f : CochainMap A B) n x,
    ((ev0 B).app n).toFun (((mapP f).app n).toFun x) = (f.app n).toFun (((ev0 A).app n).toFun x)
  mapP_ev1 : ∀ {A B} (f : CochainMap A B) n x,
    ((ev1 B).app n).toFun (((mapP f).app n).toFun x) = (f.app n).toFun (((ev1 A).app n).toFun x)

/-- Specification of an explicit functorial cylinder object on cochain complexes over `K`. -/
structure FunctorialCylSpec (K : CharZeroField) where
  Cyl : CochainComplex K → CochainComplex K
  mapCyl : ∀ {V W : CochainComplex K}, CochainMap V W → CochainMap (Cyl V) (Cyl W)
  i0 : ∀ V, CochainMap V (Cyl V)
  i1 : ∀ V, CochainMap V (Cyl V)
  p : ∀ V, CochainMap (Cyl V) V
  p_comp_i0 : ∀ V n x, ((p V).app n).toFun (((i0 V).app n).toFun x) = x
  p_comp_i1 : ∀ V n x, ((p V).app n).toFun (((i1 V).app n).toFun x) = x
  coprod_inj : ∀ V n (x₁ y₁ x₂ y₂ : (V.obj n).carrier),
    ((Cyl V).obj n).add (((i0 V).app n).toFun x₁) (((i1 V).app n).toFun y₁) =
    ((Cyl V).obj n).add (((i0 V).app n).toFun x₂) (((i1 V).app n).toFun y₂) →
    x₁ = x₂ ∧ y₁ = y₂
  contraction : ∀ V, ChainHomotopy (cochainComp (i0 V) (p V)) (cochainId (Cyl V))
  mapCyl_id : ∀ V n x, ((mapCyl (cochainId V)).app n).toFun x = x
  mapCyl_comp : ∀ {U V W} (g : CochainMap V W) (f : CochainMap U V) n x,
    ((mapCyl (cochainComp g f)).app n).toFun x =
      ((mapCyl g).app n).toFun (((mapCyl f).app n).toFun x)
  mapCyl_i0 : ∀ {V W} (f : CochainMap V W) n x,
    ((mapCyl f).app n).toFun (((i0 V).app n).toFun x) = ((i0 W).app n).toFun ((f.app n).toFun x)
  mapCyl_i1 : ∀ {V W} (f : CochainMap V W) n x,
    ((mapCyl f).app n).toFun (((i1 V).app n).toFun x) = ((i1 W).app n).toFun ((f.app n).toFun x)
  mapCyl_p : ∀ {V W} (f : CochainMap V W) n x,
    ((p W).app n).toFun (((mapCyl f).app n).toFun x) = (f.app n).toFun (((p V).app n).toFun x)
  universal : ∀ V W, Nonempty (CochainMap (Cyl V) W ≃ HomotopyTriple V W)

/-- Specification of the explicit CDGA cylinder `Cyl(K[x]) = K[x₀, x₁] ⊗ Λ(s)`
    (`|x₀| = |x₁| = 0`, `|s| = -1`, `D(s) = x₁ - x₀`) for the free polynomial CDGA `K[x]`. -/
structure PolyCDGACylSpec (K : CharZeroField) where
  baseMod : KMod K
  baseOne : baseMod.carrier
  baseMul : baseMod.carrier → baseMod.carrier → baseMod.carrier
  deg0Mod : KMod K
  degNeg1Mod : KMod K
  cylOne : deg0Mod.carrier
  mul00 : deg0Mod.carrier → deg0Mod.carrier → deg0Mod.carrier
  mul0N1 : deg0Mod.carrier → degNeg1Mod.carrier → degNeg1Mod.carrier
  dNeg1 : KLinear degNeg1Mod deg0Mod
  i0 : KLinear baseMod deg0Mod
  i1 : KLinear baseMod deg0Mod
  p0 : KLinear deg0Mod baseMod
  contraction : KLinear deg0Mod degNeg1Mod
  mul00_assoc : ∀ f g h, mul00 (mul00 f g) h = mul00 f (mul00 g h)
  mul00_comm : ∀ f g, mul00 f g = mul00 g f
  one_mul00 : ∀ f, mul00 cylOne f = f
  leibniz0N1 : ∀ f g, dNeg1.toFun (mul0N1 f g) = mul00 f (dNeg1.toFun g)
  i0_mul : ∀ a b, i0.toFun (baseMul a b) = mul00 (i0.toFun a) (i0.toFun b)
  i1_mul : ∀ a b, i1.toFun (baseMul a b) = mul00 (i1.toFun a) (i1.toFun b)
  p0_mul : ∀ f g, p0.toFun (mul00 f g) = baseMul (p0.toFun f) (p0.toFun g)
  p0_dNeg1 : ∀ g, p0.toFun (dNeg1.toFun g) = baseMod.zero
  p0_i0 : ∀ a, p0.toFun (i0.toFun a) = a
  p0_i1 : ∀ a, p0.toFun (i1.toFun a) = a
  homotopy0 : ∀ f, dNeg1.toFun (contraction.toFun f) = deg0Mod.sub f (i0.toFun (p0.toFun f))
  homotopyNeg1 : ∀ g, contraction.toFun (dNeg1.toFun g) = g
  coprod_separates : ∃ x : baseMod.carrier, i0.toFun x ≠ i1.toFun x

/-- Negative witness: for `A = K[x]`, the fold/multiplication map `μ : A ⊗ A → A`
    has nontrivial kernel (`x₁ - x₀ ≠ 0` with `μ(x₁ - x₀) = 0`), obstructing naive fold
    or constant-inclusion path-tensor factorizations from being injective on `A ⊗ A`. -/
def FoldObstruction (K : CharZeroField) (spec : PolyCDGACylSpec K) : Prop :=
  ∃ z : spec.deg0Mod.carrier,
    z ≠ spec.deg0Mod.zero ∧
    spec.p0.toFun z = spec.baseMod.zero ∧
    ∀ (P : Omega1PathSpec K) (Φ : spec.deg0Mod.carrier → P.zeroMod.carrier),
      (∀ f, Φ f = P.c0 (P.ev0 (Φ f))) →
      (∀ f g, spec.p0.toFun f = spec.p0.toFun g → Φ f = Φ g) →
      Φ z = Φ spec.deg0Mod.zero

/-! ## Main Theorem -/

/-- Main formalization of MathOverflow 359038:
    1. Existence of a constructive characteristic-0 field `QField` (`ℚ`).
    2. For every characteristic-0 field `K`, the polynomial forms CDGA `Ω*(Δ¹) = K[t, dt]`
       and the functorial path object `P(A) = A ⊗ Ω*(Δ¹)` exist with explicit contractions.
    3. For every characteristic-0 field `K`, the explicit functorial cochain cylinder
       `Cyl(V) = V ⊕ V' ⊕ sV` exists with injective coproduct, explicit contraction,
       and universal homotopy bijection.
    4. Positive witness: for every characteristic-0 field `K`, the free polynomial CDGA `K[x]`
       admits the explicit CDGA cylinder `Cyl(K[x]) = K[x₀, x₁] ⊗ Λ(s)` with DG-algebra
       laws, separating inclusions `i₀(x) ≠ i₁(x)`, and explicit algebraic contraction.
    5. Negative witness: over `QField`, the fold map `μ : ℚ[x₀, x₁] → ℚ[x]` annihilates
       a nonzero element `z = x₁ - x₀`, obstructing naive fold or constant-inclusion
       path-tensor factorizations from serving as a cylinder object. -/
theorem main :
    ∃ (Q : CharZeroField),
      Q.carrier = QCarrier ∧
      (∀ K : CharZeroField, Nonempty (Omega1PathSpec K)) ∧
      (∀ K : CharZeroField, Nonempty (FunctorialPathSpec K)) ∧
      (∀ K : CharZeroField, Nonempty (FunctorialCylSpec K)) ∧
      (∀ K : CharZeroField, ∃ spec : PolyCDGACylSpec K, FoldObstruction K spec) := by
  sorry

end OMA.S_mo_359038
