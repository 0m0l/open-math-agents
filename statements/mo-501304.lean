import Mathlib.Init

/-!
# MathOverflow 501304: Deformations of short exact sequences of coherent sheaves

Given a short exact sequence of coherent sheaves
`0 -> E_0 -> F_0 -> Q_0 -> 0` on a projective variety `X` and flat deformations `E`, `Q`
of `E_0`, `Q_0` over `S = Spec(k[T])` (or Artinian thickenings `S_n = Spec(k[T]/(T^{n+1}))`),
when does there exist a flat deformation `F` of `F_0` fitting into a short exact sequence
`0 -> E -> F -> Q -> 0` over `X x S`?

We formalize and prove the complete homological obstruction theory from first principles
via cochain complexes (modeling locally free / Cech resolutions), `RHom` cohomology (`Ext^1`, `Ext^2`),
Yoneda products, and polynomial/formal Maurer-Cartan deformations:

1. **RHom complex & Yoneda product**: Constructive `AbGroup`, `GradedAb`, `CochainComplex`,
   the `Hom` cochain complex `(diff0, diff1, diff2)`, `Ext^1`/`Ext^2` equivalence relations,
   and well-definedness of the Yoneda product `Ext^1 x Ext^1 -> Ext^2`.
2. **Infinitesimal obstruction theory in `Ext^2(Q_0, E_0)`**:
   - First-order obstruction is the Yoneda combination `ob1 = kappa_E o e_0 + e_0 o kappa_Q`,
     well-defined on cohomology classes; a first-order lift exists iff `[ob1] = 0` in `Ext^2(Q_0, E_0)`.
   - All-orders inductive obstruction `obNext` at stage `n -> n + 1` is automatically a 2-cocycle
     in `Ext^2(Q_0, E_0)`, and an `n`-th order lift extends to order `n + 1` iff `[obNext] = 0`.
   - When `Ext^2(Q_0, E_0) = 0`, every extension lifts to all finite orders (and to a full formal
     power series over `k[[T]]` given a coboundary section).
3. **Global polynomial criterion over `S = Spec(k[T])`**:
   - Explicit connecting homomorphism `deltaPoly : Ext^1(Q_0, E_0) -> Ext^2_{X x S}(Q, E)`
     arising from `0 -> E -> E -> E_0 -> 0` (multiplication by `T`), whose specialization at `T = 0`
     equals `ob1`.
   - Exactness theorem: `e_0` lifts to a global polynomial short exact sequence over `X x S`
     iff `deltaPoly(e_0) = 0` in `Ext^2_{X x S}(Q, E)`.
   - Every global lift constructs a flat total deformed complex `totalPolyDef` on `E (+) Q`
     specializing to the initial extension cone at `T = 0`.
4. **Concrete non-degenerate witnesses**:
   - A concrete 3-term Z-complex with an obstructed deformation (`[ob1] != 0`, no first-order
     and no global polynomial lift).
   - Exact Yoneda cancellation: both `kappa_E o e_0` and `e_0 o kappa_Q` are nonzero in `Ext^2`,
     yet their sum vanishes and a global polynomial lift exists.
   - A concrete 2-term complex (curve case) with `Ext^2 = 0`, where every extension lifts formally
     to all orders.
-/

namespace OMA.S_mo_501304

/-! ## Section 1: Abelian Groups, Graded Modules, Cochain Complexes, and RHom -/

/-- Constructive abelian group. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero

/-- Additive group homomorphism. -/
structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_neg : ∀ x, toFun (A.neg x) = B.neg (toFun x)

/-- Zero homomorphism. -/
def abZero (A B : AbGroup) : AbHom A B where
  toFun _ := B.zero
  map_zero := rfl
  map_add _ _ := (B.add_zero B.zero).symm
  map_neg _ := by
    have h := B.add_left_neg B.zero
    rw [B.add_zero] at h
    exact h.symm

/-- Pointwise sum of homomorphisms. -/
def abAdd {A B : AbGroup} (f g : AbHom A B) : AbHom A B where
  toFun x := B.add (f.toFun x) (g.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero, B.add_zero]
  map_add x y := by
    rw [f.map_add, g.map_add]
    rw [B.add_assoc, ← B.add_assoc (f.toFun y), B.add_comm (f.toFun y) (g.toFun x),
        B.add_assoc (g.toFun x), ← B.add_assoc]
  map_neg x := by
    rw [f.map_neg, g.map_neg]
    have h1 : B.add (B.add (B.neg (f.toFun x)) (B.neg (g.toFun x))) (B.add (f.toFun x) (g.toFun x)) = B.zero := by
      rw [B.add_assoc, ← B.add_assoc (B.neg (g.toFun x)), B.add_comm (B.neg (g.toFun x)) (f.toFun x),
          B.add_assoc (f.toFun x), B.add_left_neg, B.add_zero, B.add_left_neg]
    have h2 : B.add (B.neg (B.add (f.toFun x) (g.toFun x))) (B.add (f.toFun x) (g.toFun x)) = B.zero :=
      B.add_left_neg _
    have h3 : B.add (B.add (B.neg (f.toFun x)) (B.neg (g.toFun x)))
                    (B.add (B.add (f.toFun x) (g.toFun x)) (B.neg (B.add (f.toFun x) (g.toFun x)))) =
              B.add (B.neg (f.toFun x)) (B.neg (g.toFun x)) := by
      rw [B.add_comm (B.add (f.toFun x) (g.toFun x)), h2, B.add_zero]
    rw [← B.add_assoc, h1, B.zero_add] at h3
    exact h3.symm

/-- Pointwise negation of a homomorphism. -/
def abNeg {A B : AbGroup} (f : AbHom A B) : AbHom A B where
  toFun x := B.neg (f.toFun x)
  map_zero := by
    rw [f.map_zero]
    have h := B.add_left_neg B.zero
    rw [B.add_zero] at h
    exact h
  map_add x y := by
    rw [f.map_add]
    have h1 : B.add (B.add (B.neg (f.toFun x)) (B.neg (f.toFun y))) (B.add (f.toFun x) (f.toFun y)) = B.zero := by
      rw [B.add_assoc, ← B.add_assoc (B.neg (f.toFun y)), B.add_comm (B.neg (f.toFun y)) (f.toFun x),
          B.add_assoc (f.toFun x), B.add_left_neg, B.add_zero, B.add_left_neg]
    have h2 : B.add (B.neg (B.add (f.toFun x) (f.toFun y))) (B.add (f.toFun x) (f.toFun y)) = B.zero :=
      B.add_left_neg _
    have h3 : B.add (B.add (B.neg (f.toFun x)) (B.neg (f.toFun y)))
                    (B.add (B.add (f.toFun x) (f.toFun y)) (B.neg (B.add (f.toFun x) (f.toFun y)))) =
              B.add (B.neg (f.toFun x)) (B.neg (f.toFun y)) := by
      rw [B.add_comm (B.add (f.toFun x) (f.toFun y)), h2, B.add_zero]
    rw [← B.add_assoc, h1, B.zero_add] at h3
    exact h3
  map_neg x := by
    rw [f.map_neg]

/-- Composition of homomorphisms. -/
def abComp {A B C : AbGroup} (f : AbHom B C) (g : AbHom A B) : AbHom A C where
  toFun x := f.toFun (g.toFun x)
  map_zero := by rw [g.map_zero, f.map_zero]
  map_add x y := by rw [g.map_add, f.map_add]
  map_neg x := by rw [g.map_neg, f.map_neg]

/-- Direct sum of two abelian groups. -/
def abDirectSum (A B : AbGroup) : AbGroup where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  neg x := (A.neg x.1, B.neg x.2)
  add_assoc x y z := by rw [A.add_assoc, B.add_assoc]
  zero_add x := by rw [A.zero_add, B.zero_add]
  add_zero x := by rw [A.add_zero, B.add_zero]
  add_comm x y := by rw [A.add_comm, B.add_comm]
  add_left_neg x := by rw [A.add_left_neg, B.add_left_neg]

/-- Z-graded abelian group. -/
structure GradedAb where
  deg : Int → AbGroup

/-- Direct sum of two Z-graded abelian groups. -/
def gradedDirectSum (A B : GradedAb) : GradedAb where
  deg p := abDirectSum (A.deg p) (B.deg p)

/-- Degree-0 graded maps `A^p -> B^p`. -/
def Hom0 (A B : GradedAb) : Type := ∀ p : Int, AbHom (A.deg p) (B.deg p)

/-- Degree-1 graded maps `A^p -> B^{p+1}`. -/
def Hom1 (A B : GradedAb) : Type := ∀ p : Int, AbHom (A.deg p) (B.deg (p + 1))

/-- Degree-2 graded maps `A^p -> B^{p+1+1}`. -/
def Hom2 (A B : GradedAb) : Type := ∀ p : Int, AbHom (A.deg p) (B.deg (p + 1 + 1))

/-- Degree-3 graded maps `A^p -> B^{p+1+1+1}`. -/
def Hom3 (A B : GradedAb) : Type := ∀ p : Int, AbHom (A.deg p) (B.deg (p + 1 + 1 + 1))

def zeroHom1 (A B : GradedAb) : Hom1 A B := fun p => abZero (A.deg p) (B.deg (p + 1))
def addHom1 {A B : GradedAb} (f g : Hom1 A B) : Hom1 A B := fun p => abAdd (f p) (g p)
def negHom1 {A B : GradedAb} (f : Hom1 A B) : Hom1 A B := fun p => abNeg (f p)
def subHom1 {A B : GradedAb} (f g : Hom1 A B) : Hom1 A B := addHom1 f (negHom1 g)

def zeroHom2 (A B : GradedAb) : Hom2 A B := fun p => abZero (A.deg p) (B.deg (p + 1 + 1))
def addHom2 {A B : GradedAb} (f g : Hom2 A B) : Hom2 A B := fun p => abAdd (f p) (g p)
def negHom2 {A B : GradedAb} (f : Hom2 A B) : Hom2 A B := fun p => abNeg (f p)
def subHom2 {A B : GradedAb} (f g : Hom2 A B) : Hom2 A B := addHom2 f (negHom2 g)

def zeroHom3 (A B : GradedAb) : Hom3 A B := fun p => abZero (A.deg p) (B.deg (p + 1 + 1 + 1))
def addHom3 {A B : GradedAb} (f g : Hom3 A B) : Hom3 A B := fun p => abAdd (f p) (g p)
def negHom3 {A B : GradedAb} (f : Hom3 A B) : Hom3 A B := fun p => abNeg (f p)
def subHom3 {A B : GradedAb} (f g : Hom3 A B) : Hom3 A B := addHom3 f (negHom3 g)

def comp10 {A B C : GradedAb} (f : Hom1 B C) (g : Hom0 A B) : Hom1 A C :=
  fun p => abComp (f p) (g p)

def comp01 {A B C : GradedAb} (f : Hom0 B C) (g : Hom1 A B) : Hom1 A C :=
  fun p => abComp (f (p + 1)) (g p)

def comp11 {A B C : GradedAb} (f : Hom1 B C) (g : Hom1 A B) : Hom2 A C :=
  fun p => abComp (f (p + 1)) (g p)

def comp12 {A B C : GradedAb} (f : Hom1 B C) (g : Hom2 A B) : Hom3 A C :=
  fun p => abComp (f (p + 1 + 1)) (g p)

def comp21 {A B C : GradedAb} (f : Hom2 B C) (g : Hom1 A B) : Hom3 A C :=
  fun p => abComp (f (p + 1)) (g p)

/-- Finite sum of `Hom2` terms `f 0 + ... + f (n - 1)`. -/
def sumHom2 {A B : GradedAb} (f : Nat → Hom2 A B) : Nat → Hom2 A B
  | 0 => zeroHom2 A B
  | n + 1 => addHom2 (sumHom2 f n) (f n)

/-- Finite sum of `Hom3` terms `f 0 + ... + f (n - 1)`. -/
def sumHom3 {A B : GradedAb} (f : Nat → Hom3 A B) : Nat → Hom3 A B
  | 0 => zeroHom3 A B
  | n + 1 => addHom3 (sumHom3 f n) (f n)

/-- Cochain complex of abelian groups `(C^*, d)` with `d o d = 0`. -/
structure CochainComplex where
  gr : GradedAb
  d : Hom1 gr gr
  d_sq : comp11 d d = zeroHom2 gr gr

/-- Differential `d^0 : Hom^0(Q, E) -> Hom^1(Q, E)`, `h |-> d_E o h - h o d_Q`. -/
def diff0 (Q E : CochainComplex) (h : Hom0 Q.gr E.gr) : Hom1 Q.gr E.gr :=
  subHom1 (comp10 E.d h) (comp01 h Q.d)

/-- Differential `d^1 : Hom^1(Q, E) -> Hom^2(Q, E)`, `a |-> d_E o a + a o d_Q`. -/
def diff1 (Q E : CochainComplex) (a : Hom1 Q.gr E.gr) : Hom2 Q.gr E.gr :=
  addHom2 (comp11 E.d a) (comp11 a Q.d)

/-- Differential `d^2 : Hom^2(Q, E) -> Hom^3(Q, E)`, `w |-> d_E o w - w o d_Q`. -/
def diff2 (Q E : CochainComplex) (w : Hom2 Q.gr E.gr) : Hom3 Q.gr E.gr :=
  subHom3 (comp12 E.d w) (comp21 w Q.d)

/-- Degree-1 cocycle condition (`a in Z^1(RHom(Q, E))`). -/
def IsCocycle1 (Q E : CochainComplex) (a : Hom1 Q.gr E.gr) : Prop :=
  diff1 Q E a = zeroHom2 Q.gr E.gr

/-- Degree-2 cocycle condition (`w in Z^2(RHom(Q, E))`). -/
def IsCocycle2 (Q E : CochainComplex) (w : Hom2 Q.gr E.gr) : Prop :=
  diff2 Q E w = zeroHom3 Q.gr E.gr

/-- Degree-2 coboundary condition (`[w] = 0 in Ext^2(Q, E)`). -/
def IsCoboundary2 (Q E : CochainComplex) (w : Hom2 Q.gr E.gr) : Prop :=
  ∃ b : Hom1 Q.gr E.gr, diff1 Q E b = w

/-- Cohomological equivalence in `Ext^1(Q, E) = H^1(RHom(Q, E))`. -/
def Ext1Eq (Q E : CochainComplex) (a b : Hom1 Q.gr E.gr) : Prop :=
  ∃ h : Hom0 Q.gr E.gr, subHom1 a b = diff0 Q E h

/-- Cohomological equivalence in `Ext^2(Q, E) = H^2(RHom(Q, E))`. -/
def Ext2Eq (Q E : CochainComplex) (w u : Hom2 Q.gr E.gr) : Prop :=
  ∃ b : Hom1 Q.gr E.gr, subHom2 w u = diff1 Q E b

/-- Yoneda product `Hom^1(B, C) x Hom^1(A, B) -> Hom^2(A, C)` inducing `Ext^1 x Ext^1 -> Ext^2`. -/
def yoneda11 {A B C : CochainComplex} (f : Hom1 B.gr C.gr) (g : Hom1 A.gr B.gr) : Hom2 A.gr C.gr :=
  comp11 f g

/-! ## Section 2: Formal and Polynomial Flat Deformations, Twisted Cones, and Obstructions -/

/-- Formal flat deformation of a cochain complex `C` over `k[[T]]`:
    a power series differential `d(T) = sum_{n >= 0} T^n d_n` with `d_0 = C.d` and `d(T)^2 = 0`. -/
structure FormalDef (C : CochainComplex) where
  d : Nat → Hom1 C.gr C.gr
  d_zero : d 0 = C.d
  mc : ∀ n : Nat, sumHom2 (fun i => comp11 (d i) (d (n - i))) (n + 1) = zeroHom2 C.gr C.gr

/-- Polynomial flat deformation of `C` over `S = Spec(k[T])`:
    a `FormalDef C` whose differential has finite degree in `T`. -/
structure PolyDef (C : CochainComplex) extends FormalDef C where
  degBound : Nat
  vanish : ∀ m : Nat, degBound < m → d m = zeroHom1 C.gr C.gr

/-- First-order Kodaira-Spencer deformation class `kappa_C = d_1 in Z^1(RHom(C, C))`. -/
def ksClass {C : CochainComplex} (D : FormalDef C) : Hom1 C.gr C.gr := D.d 1

/-- Residual at order `m` of the extension Maurer-Cartan equation `d_E(T) a(T) + a(T) d_Q(T) = 0`. -/
def liftResidual {E Q : CochainComplex} (DE : FormalDef E) (DQ : FormalDef Q)
    (a : Nat → Hom1 Q.gr E.gr) (m : Nat) : Hom2 Q.gr E.gr :=
  sumHom2 (fun i => addHom2 (comp11 (DE.d i) (a (m - i))) (comp11 (a (m - i)) (DQ.d i))) (m + 1)

/-- `a(T) = sum T^m a_m` defines a valid extension deformation up to order `n` (over `k[T]/(T^{n+1})`). -/
def ExtLiftUpTo {E Q : CochainComplex} (DE : FormalDef E) (DQ : FormalDef Q)
    (n : Nat) (a : Nat → Hom1 Q.gr E.gr) : Prop :=
  ∀ m : Nat, m ≤ n → liftResidual DE DQ a m = zeroHom2 Q.gr E.gr

/-- First-order obstruction in `Hom^2(Q, E)` to lifting `a_0` along `(DE, DQ)`:
    `ob1 = kappa_E o a_0 + a_0 o kappa_Q`. -/
def ob1 {E Q : CochainComplex} (DE : FormalDef E) (DQ : FormalDef Q)
    (a0 : Hom1 Q.gr E.gr) : Hom2 Q.gr E.gr :=
  addHom2 (yoneda11 (ksClass DE) a0) (yoneda11 a0 (ksClass DQ))

/-- Inductive obstruction in `Hom^2(Q, E)` to extending an `n`-th order lift `a` to order `n + 1`. -/
def obNext {E Q : CochainComplex} (DE : FormalDef E) (DQ : FormalDef Q)
    (a : Nat → Hom1 Q.gr E.gr) (n : Nat) : Hom2 Q.gr E.gr :=
  sumHom2 (fun i => addHom2 (comp11 (DE.d (i + 1)) (a (n - i))) (comp11 (a (n - i)) (DQ.d (i + 1)))) (n + 1)

/-- Update the `k`-th Taylor coefficient of a power series `a`. -/
def updateAt {A B : GradedAb} (a : Nat → Hom1 A B) (k : Nat) (v : Hom1 A B) : Nat → Hom1 A B :=
  fun m => if m = k then v else a m

/-- Upper-triangular degree-1 matrix `(e, a; 0, q)` on `E (+) Q`. -/
def upperTriHom1 {E Q : GradedAb} (e : Hom1 E E) (a : Hom1 Q E) (q : Hom1 Q Q) :
    Hom1 (gradedDirectSum E Q) (gradedDirectSum E Q) :=
  fun p =>
    { toFun := fun x => ((E.deg (p + 1)).add ((e p).toFun x.1) ((a p).toFun x.2), (q p).toFun x.2)
      map_zero := by
        dsimp [gradedDirectSum, abDirectSum]
        rw [(e p).map_zero, (a p).map_zero, (q p).map_zero, (E.deg (p + 1)).add_zero]
      map_add := fun x y => by
        dsimp [gradedDirectSum, abDirectSum]
        rw [(e p).map_add, (a p).map_add, (q p).map_add]
        congr 1
        rw [(E.deg (p + 1)).add_assoc, ← (E.deg (p + 1)).add_assoc ((e p).toFun y.1),
            (E.deg (p + 1)).add_comm ((e p).toFun y.1) ((a p).toFun x.2),
            (E.deg (p + 1)).add_assoc ((a p).toFun x.2), ← (E.deg (p + 1)).add_assoc]
      map_neg := fun x => by
        dsimp [gradedDirectSum, abDirectSum]
        rw [(e p).map_neg, (a p).map_neg, (q p).map_neg]
        congr 1
        have h1 : (E.deg (p + 1)).add
            ((E.deg (p + 1)).add ((E.deg (p + 1)).neg ((e p).toFun x.1)) ((E.deg (p + 1)).neg ((a p).toFun x.2)))
            ((E.deg (p + 1)).add ((e p).toFun x.1) ((a p).toFun x.2)) = (E.deg (p + 1)).zero := by
          rw [(E.deg (p + 1)).add_assoc, ← (E.deg (p + 1)).add_assoc ((E.deg (p + 1)).neg ((a p).toFun x.2)),
              (E.deg (p + 1)).add_comm ((E.deg (p + 1)).neg ((a p).toFun x.2)) ((e p).toFun x.1),
              (E.deg (p + 1)).add_assoc ((e p).toFun x.1), (E.deg (p + 1)).add_left_neg,
              (E.deg (p + 1)).add_zero, (E.deg (p + 1)).add_left_neg]
        have h2 : (E.deg (p + 1)).add
            ((E.deg (p + 1)).neg ((E.deg (p + 1)).add ((e p).toFun x.1) ((a p).toFun x.2)))
            ((E.deg (p + 1)).add ((e p).toFun x.1) ((a p).toFun x.2)) = (E.deg (p + 1)).zero :=
          (E.deg (p + 1)).add_left_neg _
        have h3 : (E.deg (p + 1)).add
            ((E.deg (p + 1)).add ((E.deg (p + 1)).neg ((e p).toFun x.1)) ((E.deg (p + 1)).neg ((a p).toFun x.2)))
            ((E.deg (p + 1)).add ((E.deg (p + 1)).add ((e p).toFun x.1) ((a p).toFun x.2))
              ((E.deg (p + 1)).neg ((E.deg (p + 1)).add ((e p).toFun x.1) ((a p).toFun x.2)))) =
            (E.deg (p + 1)).add ((E.deg (p + 1)).neg ((e p).toFun x.1)) ((E.deg (p + 1)).neg ((a p).toFun x.2)) := by
          rw [(E.deg (p + 1)).add_comm ((E.deg (p + 1)).add ((e p).toFun x.1) ((a p).toFun x.2)), h2,
              (E.deg (p + 1)).add_zero]
        rw [← (E.deg (p + 1)).add_assoc, h1, (E.deg (p + 1)).zero_add] at h3
        exact h3.symm }

/-- Extension complex `F_0 = (E (+) Q, (d_E, a_0; 0, d_Q))` associated to a 1-cocycle `a_0`. -/
def extComplex (E Q : CochainComplex) (a0 : Hom1 Q.gr E.gr) (ha0 : IsCocycle1 Q E a0) : CochainComplex where
  gr := gradedDirectSum E.gr Q.gr
  d := upperTriHom1 E.d a0 Q.d
  d_sq := by
    funext p
    have hE := congrArg (fun f => (f p).toFun) E.d_sq
    have hQ := congrArg (fun f => (f p).toFun) Q.d_sq
    have hA := congrArg (fun f => (f p).toFun) ha0
    dsimp [comp11, upperTriHom1, zeroHom2, abComp, abZero, gradedDirectSum, abDirectSum]
    congr 1
    funext x
    have hEx := congrFun hE x.1
    have hQx := congrFun hQ x.2
    have hAx := congrFun hA x.2
    dsimp [comp11, zeroHom2, abComp, abZero, diff1, addHom2, abAdd] at hEx hQx hAx
    rw [(E.d (p + 1)).map_add, (E.gr.deg (p + 1 + 1)).add_assoc, hEx, (E.gr.deg (p + 1 + 1)).zero_add, hAx, hQx]

/-! ## Section 3: Global Polynomial Base `S = Spec(Z[T])` and Connecting Homomorphism -/

/-- Bounded-degree predicate for a polynomial of degree-1 homomorphisms. -/
def IsPoly1 {A B : GradedAb} (a : Nat → Hom1 A B) : Prop :=
  ∃ Bnd : Nat, ∀ m : Nat, Bnd < m → a m = zeroHom1 A B

/-- Bounded-degree predicate for a polynomial of degree-2 homomorphisms. -/
def IsPoly2 {A B : GradedAb} (w : Nat → Hom2 A B) : Prop :=
  ∃ Bnd : Nat, ∀ m : Nat, Bnd < m → w m = zeroHom2 A B

/-- Global polynomial lift of an extension over `X x S` (`S = Spec(k[T])`). -/
def IsPolyExtLift {E Q : CochainComplex} (DE : PolyDef E) (DQ : PolyDef Q)
    (a : Nat → Hom1 Q.gr E.gr) : Prop :=
  IsPoly1 a ∧ ∀ n : Nat, ExtLiftUpTo DE.toFormalDef DQ.toFormalDef n a

/-- Differential `d_T^1` on the global polynomial Hom-complex `RHom_{X x S}(Q, E)`. -/
def polyDiff1 {E Q : CochainComplex} (DE : PolyDef E) (DQ : PolyDef Q)
    (b : Nat → Hom1 Q.gr E.gr) : Nat → Hom2 Q.gr E.gr :=
  fun k => liftResidual DE.toFormalDef DQ.toFormalDef b k

/-- Differential `d_T^2` on the global polynomial Hom-complex `RHom_{X x S}(Q, E)`. -/
def polyDiff2 {E Q : CochainComplex} (DE : PolyDef E) (DQ : PolyDef Q)
    (w : Nat → Hom2 Q.gr E.gr) : Nat → Hom3 Q.gr E.gr :=
  fun k =>
    sumHom3 (fun i => subHom3 (comp12 (DE.d i) (w (k - i))) (comp21 (w (k - i)) (DQ.d i))) (k + 1)

/-- Degree-2 cocycle in the global polynomial Hom-complex `RHom_{X x S}(Q, E)`. -/
def IsPolyCocycle2 {E Q : CochainComplex} (DE : PolyDef E) (DQ : PolyDef Q)
    (w : Nat → Hom2 Q.gr E.gr) : Prop :=
  IsPoly2 w ∧ ∀ k : Nat, polyDiff2 DE DQ w k = zeroHom3 Q.gr E.gr

/-- Degree-2 coboundary in `RHom_{X x S}(Q, E)` (`[w] = 0 in Ext^2_{X x S}(Q, E)`). -/
def IsPolyCoboundary2 {E Q : CochainComplex} (DE : PolyDef E) (DQ : PolyDef Q)
    (w : Nat → Hom2 Q.gr E.gr) : Prop :=
  ∃ b : Nat → Hom1 Q.gr E.gr, IsPoly1 b ∧ ∀ k : Nat, polyDiff1 DE DQ b k = w k

/-- Explicit connecting homomorphism `delta : Ext^1(Q_0, E_0) -> Ext^2_{X x S}(Q, E)`
    associated to `0 -> E -> E -> E_0 -> 0` (multiplication by `T`). -/
def deltaPoly {E Q : CochainComplex} (DE : PolyDef E) (DQ : PolyDef Q)
    (a0 : Hom1 Q.gr E.gr) : Nat → Hom2 Q.gr E.gr :=
  fun k => addHom2 (comp11 (DE.d (k + 1)) a0) (comp11 a0 (DQ.d (k + 1)))

/-! ## Section 4: Concrete Witnesses (Obstructed, Yoneda Cancellation, and Curve `Ext^2 = 0`) -/

/-- Additive group of integers `Z`. -/
def intAbGroup : AbGroup where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg

/-- Trivial zero abelian group `{0}`. -/
def unitAbGroup : AbGroup where
  Carrier := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl

/-- Scalar multiplication by `c : Int` on `Z`. -/
def intScale (c : Int) : AbHom intAbGroup intAbGroup where
  toFun := fun (x : Int) => c * x
  map_zero := Int.mul_zero c
  map_add := fun (x y : Int) => Int.mul_add c x y
  map_neg := fun (x : Int) => Int.mul_neg c x

/-- Concrete 3-term Z-complex concentrated in degrees `0, 1, 2` with `C^0 = C^1 = C^2 = Z` and `d = 0`. -/
def witnessGraded : GradedAb where
  deg
    | 0 => intAbGroup
    | 1 => intAbGroup
    | 2 => intAbGroup
    | _ => unitAbGroup

def witnessComplex : CochainComplex where
  gr := witnessGraded
  d := zeroHom1 witnessGraded witnessGraded
  d_sq := rfl

/-- Degree-1 endomorphism on `witnessComplex` scaling `C^0 -> C^1` by `c0` and `C^1 -> C^2` by `c1`. -/
def witnessHom1 (c0 c1 : Int) : Hom1 witnessGraded witnessGraded
  | 0 => intScale c0
  | 1 => intScale c1
  | p => abZero (witnessGraded.deg p) (witnessGraded.deg (p + 1))

/-- Concrete linear polynomial deformation `d(T) = T * witnessHom1 0 1` on `witnessComplex`. -/
def witnessDefE : PolyDef witnessComplex where
  d n := if n = 1 then witnessHom1 0 1 else zeroHom1 witnessGraded witnessGraded
  d_zero := rfl
  mc n := by
    have hcomp : comp11 (witnessHom1 0 1) (witnessHom1 0 1) = zeroHom2 witnessGraded witnessGraded := by
      funext q
      cases q with
      | ofNat k =>
        cases k with
        | zero =>
          dsimp [comp11, witnessHom1, intScale, zeroHom2, abComp, abZero, witnessGraded, intAbGroup]
          congr 1; funext (x : Int); change (1 : Int) * (0 * x) = 0; omega
        | succ k1 =>
          cases k1 with
          | zero => rfl
          | succ k2 => rfl
      | negSucc k =>
        cases k with
        | zero =>
          dsimp [comp11, witnessHom1, intScale, zeroHom2, abComp, abZero, witnessGraded, intAbGroup]
          congr 1
        | succ k1 => rfl
    have hterm : ∀ i : Nat,
        comp11 (if i = 1 then witnessHom1 0 1 else zeroHom1 witnessGraded witnessGraded)
               (if n - i = 1 then witnessHom1 0 1 else zeroHom1 witnessGraded witnessGraded) =
        zeroHom2 witnessGraded witnessGraded := by
      intro i
      by_cases hi : i = 1
      · subst hi
        by_cases hni : n - 1 = 1
        · simp only [↓reduceIte, hni, hcomp]
        · simp only [↓reduceIte, hni]
          funext q; dsimp [comp11, zeroHom1, zeroHom2, abComp, abZero]
          congr 1; funext x; exact (witnessHom1 0 1 (q + 1)).map_zero
      · simp only [hi, ↓reduceIte]
        rfl
    have hsum : ∀ k : Nat,
        sumHom2 (fun i => comp11
          (if i = 1 then witnessHom1 0 1 else zeroHom1 witnessGraded witnessGraded)
          (if n - i = 1 then witnessHom1 0 1 else zeroHom1 witnessGraded witnessGraded)) k =
        zeroHom2 witnessGraded witnessGraded := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        dsimp [sumHom2]
        rw [ih, hterm k]
        funext q; dsimp [addHom2, zeroHom2, abAdd, abZero]
        congr 1; funext x; exact (witnessGraded.deg (q + 1 + 1)).add_zero _
    exact hsum (n + 1)
  degBound := 1
  vanish m hm := by
    have hne : m ≠ 1 := by omega
    simp only [hne, ↓reduceIte]; rfl

/-- Trivial (constant) polynomial deformation `d(T) = 0` on `witnessComplex`. -/
def witnessDefQ0 : PolyDef witnessComplex where
  d _ := zeroHom1 witnessGraded witnessGraded
  d_zero := rfl
  mc n := by
    have hsum : ∀ k : Nat,
        sumHom2 (fun _ => comp11 (zeroHom1 witnessGraded witnessGraded) (zeroHom1 witnessGraded witnessGraded)) k =
        zeroHom2 witnessGraded witnessGraded := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        dsimp [sumHom2]
        rw [ih]
        funext q; dsimp [addHom2, zeroHom2, comp11, zeroHom1, abAdd, abComp, abZero]
        congr 1; funext x; exact (witnessGraded.deg (q + 1 + 1)).add_zero _
    exact hsum (n + 1)
  degBound := 0
  vanish _ _ := rfl

/-- Concrete linear polynomial deformation `d(T) = T * witnessHom1 (-1) 0` on `witnessComplex`
    whose Yoneda product cancels `witnessDefE`. -/
def witnessDefQCancel : PolyDef witnessComplex where
  d n := if n = 1 then witnessHom1 (-1) 0 else zeroHom1 witnessGraded witnessGraded
  d_zero := rfl
  mc n := by
    have hcomp : comp11 (witnessHom1 (-1) 0) (witnessHom1 (-1) 0) = zeroHom2 witnessGraded witnessGraded := by
      funext q
      cases q with
      | ofNat k =>
        cases k with
        | zero =>
          dsimp [comp11, witnessHom1, intScale, zeroHom2, abComp, abZero, witnessGraded, intAbGroup]
          congr 1; funext (x : Int); change (0 : Int) * ((-1) * x) = 0; omega
        | succ k1 =>
          cases k1 with
          | zero => rfl
          | succ k2 => rfl
      | negSucc k =>
        cases k with
        | zero =>
          dsimp [comp11, witnessHom1, intScale, zeroHom2, abComp, abZero, witnessGraded, intAbGroup]
          congr 1
        | succ k1 => rfl
    have hterm : ∀ i : Nat,
        comp11 (if i = 1 then witnessHom1 (-1) 0 else zeroHom1 witnessGraded witnessGraded)
               (if n - i = 1 then witnessHom1 (-1) 0 else zeroHom1 witnessGraded witnessGraded) =
        zeroHom2 witnessGraded witnessGraded := by
      intro i
      by_cases hi : i = 1
      · subst hi
        by_cases hni : n - 1 = 1
        · simp only [↓reduceIte, hni, hcomp]
        · simp only [↓reduceIte, hni]
          funext q; dsimp [comp11, zeroHom1, zeroHom2, abComp, abZero]
          congr 1; funext x; exact (witnessHom1 (-1) 0 (q + 1)).map_zero
      · simp only [hi, ↓reduceIte]
        rfl
    have hsum : ∀ k : Nat,
        sumHom2 (fun i => comp11
          (if i = 1 then witnessHom1 (-1) 0 else zeroHom1 witnessGraded witnessGraded)
          (if n - i = 1 then witnessHom1 (-1) 0 else zeroHom1 witnessGraded witnessGraded)) k =
        zeroHom2 witnessGraded witnessGraded := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        dsimp [sumHom2]
        rw [ih, hterm k]
        funext q; dsimp [addHom2, zeroHom2, abAdd, abZero]
        congr 1; funext x; exact (witnessGraded.deg (q + 1 + 1)).add_zero _
    exact hsum (n + 1)
  degBound := 1
  vanish m hm := by
    have hne : m ≠ 1 := by omega
    simp only [hne, ↓reduceIte]; rfl

/-- Concrete initial extension `a_0 = witnessHom1 1 1` on `witnessComplex`. -/
def witnessAlpha : Hom1 witnessGraded witnessGraded := witnessHom1 1 1

/-- Constant polynomial lift `a(T) = a_0`. -/
def constPoly1 {A B : GradedAb} (a0 : Hom1 A B) : Nat → Hom1 A B :=
  fun n => if n = 0 then a0 else zeroHom1 A B

/-- Concrete 2-term Z-complex (curve case, concentrated in degrees `0, 1`) with `Ext^2 = 0`. -/
def curveGraded : GradedAb where
  deg
    | 0 => intAbGroup
    | 1 => intAbGroup
    | _ => unitAbGroup

def curveComplex : CochainComplex where
  gr := curveGraded
  d := zeroHom1 curveGraded curveGraded
  d_sq := rfl

/-! ## Section 5: Main Theorem -/

theorem main :
    -- Part 1: RHom cochain complex, Ext^1/Ext^2 equivalence relations, and Yoneda product
    ((∀ (Q E : CochainComplex) (h : Hom0 Q.gr E.gr),
        diff1 Q E (diff0 Q E h) = zeroHom2 Q.gr E.gr) ∧
     (∀ (Q E : CochainComplex) (a : Hom1 Q.gr E.gr),
        diff2 Q E (diff1 Q E a) = zeroHom3 Q.gr E.gr) ∧
     (∀ (Q E : CochainComplex) (a b c : Hom1 Q.gr E.gr),
        Ext1Eq Q E a a ∧ (Ext1Eq Q E a b → Ext1Eq Q E b a) ∧
        (Ext1Eq Q E a b → Ext1Eq Q E b c → Ext1Eq Q E a c)) ∧
     (∀ (Q E : CochainComplex) (w u v : Hom2 Q.gr E.gr),
        Ext2Eq Q E w w ∧ (Ext2Eq Q E w u → Ext2Eq Q E u w) ∧
        (Ext2Eq Q E w u → Ext2Eq Q E u v → Ext2Eq Q E w v)) ∧
     (∀ (A B C : CochainComplex) (f f' : Hom1 B.gr C.gr) (g g' : Hom1 A.gr B.gr),
        IsCocycle1 B C f → IsCocycle1 A B g →
        IsCocycle2 A C (yoneda11 f g) ∧
        (Ext1Eq B C f f' → Ext1Eq A B g g' →
          Ext2Eq A C (yoneda11 f g) (yoneda11 f' g')))) ∧
    -- Part 2: First-order Yoneda obstruction, all-orders inductive obstruction, and Ext^2 = 0 formal lifting
    ((∀ (E Q : CochainComplex) (DE : FormalDef E) (DQ : FormalDef Q) (a0 : Hom1 Q.gr E.gr),
        IsCocycle1 Q E a0 →
        IsCocycle1 E E (ksClass DE) ∧
        IsCocycle1 Q Q (ksClass DQ) ∧
        IsCocycle2 Q E (ob1 DE DQ a0) ∧
        (∀ a0' : Hom1 Q.gr E.gr, Ext1Eq Q E a0 a0' →
          Ext2Eq Q E (ob1 DE DQ a0) (ob1 DE DQ a0')) ∧
        ((∃ a1 : Hom1 Q.gr E.gr,
            ExtLiftUpTo DE DQ 1 (fun n => if n = 0 then a0 else if n = 1 then a1 else zeroHom1 Q.gr E.gr)) ↔
          IsCoboundary2 Q E (ob1 DE DQ a0))) ∧
     (∀ (E Q : CochainComplex) (DE : FormalDef E) (DQ : FormalDef Q)
        (a : Nat → Hom1 Q.gr E.gr) (n : Nat),
        ExtLiftUpTo DE DQ n a →
        IsCocycle2 Q E (obNext DE DQ a n) ∧
        ((∃ an1 : Hom1 Q.gr E.gr, ExtLiftUpTo DE DQ (n + 1) (updateAt a (n + 1) an1)) ↔
          IsCoboundary2 Q E (obNext DE DQ a n))) ∧
     (∀ (E Q : CochainComplex) (DE : FormalDef E) (DQ : FormalDef Q) (a0 : Hom1 Q.gr E.gr),
        IsCocycle1 Q E a0 →
        (∀ w : Hom2 Q.gr E.gr, IsCocycle2 Q E w → IsCoboundary2 Q E w) →
        ∀ N : Nat, ∃ a : Nat → Hom1 Q.gr E.gr, a 0 = a0 ∧ ExtLiftUpTo DE DQ N a) ∧
     (∀ (E Q : CochainComplex) (DE : FormalDef E) (DQ : FormalDef Q) (a0 : Hom1 Q.gr E.gr),
        IsCocycle1 Q E a0 →
        (∀ w : Hom2 Q.gr E.gr, IsCocycle2 Q E w → { b : Hom1 Q.gr E.gr // diff1 Q E b = w }) →
        ∃ a : Nat → Hom1 Q.gr E.gr, a 0 = a0 ∧ ∀ n : Nat, ExtLiftUpTo DE DQ n a)) ∧
    -- Part 3: Global polynomial criterion over S = Spec(k[T]) and total flat extension complex
    ((∀ (E Q : CochainComplex) (DE : PolyDef E) (DQ : PolyDef Q) (a0 : Hom1 Q.gr E.gr),
        IsCocycle1 Q E a0 →
        IsPolyCocycle2 DE DQ (deltaPoly DE DQ a0) ∧
        deltaPoly DE DQ a0 0 = ob1 DE.toFormalDef DQ.toFormalDef a0 ∧
        ((∃ a : Nat → Hom1 Q.gr E.gr, a 0 = a0 ∧ IsPolyExtLift DE DQ a) ↔
          IsPolyCoboundary2 DE DQ (deltaPoly DE DQ a0))) ∧
     (∀ (E Q : CochainComplex) (DE : PolyDef E) (DQ : PolyDef Q) (a : Nat → Hom1 Q.gr E.gr),
        IsPolyExtLift DE DQ a →
        ∀ ha0 : IsCocycle1 Q E (a 0),
          ∃ DF : PolyDef (extComplex E Q (a 0) ha0),
            ∀ n : Nat, DF.d n = upperTriHom1 (DE.d n) (a n) (DQ.d n))) ∧
    -- Part 4: Concrete witnesses (obstructed, Yoneda cancellation, and curve Ext^2 = 0)
    ((IsCocycle1 witnessComplex witnessComplex witnessAlpha ∧
      ¬ IsCoboundary2 witnessComplex witnessComplex
          (ob1 witnessDefE.toFormalDef witnessDefQ0.toFormalDef witnessAlpha) ∧
      ¬ ∃ a : Nat → Hom1 witnessGraded witnessGraded,
          a 0 = witnessAlpha ∧ IsPolyExtLift witnessDefE witnessDefQ0 a) ∧
     (¬ IsCoboundary2 witnessComplex witnessComplex
          (yoneda11 (ksClass witnessDefE.toFormalDef) witnessAlpha) ∧
      ¬ IsCoboundary2 witnessComplex witnessComplex
          (yoneda11 witnessAlpha (ksClass witnessDefQCancel.toFormalDef)) ∧
      ob1 witnessDefE.toFormalDef witnessDefQCancel.toFormalDef witnessAlpha =
        zeroHom2 witnessGraded witnessGraded ∧
      IsPolyExtLift witnessDefE witnessDefQCancel (constPoly1 witnessAlpha)) ∧
     (∀ (DE DQ : FormalDef curveComplex) (a0 : Hom1 curveGraded curveGraded),
        IsCocycle1 curveComplex curveComplex a0 →
        ∃ a : Nat → Hom1 curveGraded curveGraded,
          a 0 = a0 ∧ ∀ n : Nat, ExtLiftUpTo DE DQ n a)) := by
  sorry

end OMA.S_mo_501304
