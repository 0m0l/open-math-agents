import Mathlib.Logic.Equiv.Defs

/-!
# 2d TQFT from the 2d Foam Category (MO-306990)

Formalizes the algebraic structure corresponding to 2d TQFTs defined on the 2d foam
category (with trivalent seams where facets meet) in comparison with 2d cobordism
TQFTs (commutative Frobenius algebras):

1. Commutative Frobenius algebras over a commutative ring `R` via trace and Casimir
   copairing: canonical Riesz self-duality `A ≃ RLinMap R A R`, Frobenius relation,
   cocommutativity, and coassociativity.
2. 2d foam Frobenius algebras `(A, B, zip, unzip)` (facet commutative Frobenius
   algebra `A`, seam commutative Frobenius algebra `B`, unital algebra homomorphism
   `zip : A -> B`, and Frobenius-adjoint `unzip : B -> A`): existence and uniqueness
   of `unzip`, yielding a canonical equivalence `FoamFrobAlgebra R ≃ FrobAlgHomData R`.
3. Automatic 2d foam identities: Frobenius reciprocity (zip-unzip projection formula),
   seam-bubble / blister evaluation `unzip (zip a) = a * blister`, and full
   S3-symmetry of the trivalent seam operation `trivSeam a1 a2 a3`.
4. Canonical embedding of 2d cobordism TQFTs (`CommFrobAlg R`) as trivial-seam foam
   algebras with identity unzip and unit blister element.
5. Non-degenerate positive and negative witnesses on Khovanov's algebra `Z[X]/(X^2)`
   and its seam algebra `A x A`, verifying non-trivial handle (`2X`) and blister (`2`)
   elements as well as the impossibility of a Frobenius structure for the degenerate
   augmentation trace.
-/

namespace OMA.S_mo_306990

structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier -> Carrier -> Carrier
  neg : Carrier -> Carrier
  mul : Carrier -> Carrier -> Carrier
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
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

structure RMod (R : CommRingData) where
  Carrier : Type
  zero : Carrier
  add : Carrier -> Carrier -> Carrier
  neg : Carrier -> Carrier
  smul : R.Carrier -> Carrier -> Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul R.one x = x
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)

abbrev ringMod (R : CommRingData) : RMod R where
  Carrier := R.Carrier
  zero := R.zero
  add := R.add
  neg := R.neg
  smul := R.mul
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_zero := R.add_zero
  add_comm := R.add_comm
  add_left_neg := R.add_left_neg
  one_smul := R.one_mul
  mul_smul := R.mul_assoc
  smul_add := R.left_distrib
  add_smul := R.right_distrib

structure RLinMap (R : CommRingData) (M N : RMod R) where
  toFun : M.Carrier -> N.Carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

structure CommRAlg (R : CommRingData) where
  mod : RMod R
  one : mod.Carrier
  mul : mod.Carrier -> mod.Carrier -> mod.Carrier
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  mul_comm : ∀ x y, mul x y = mul y x
  left_distrib : ∀ x y z, mul x (mod.add y z) = mod.add (mul x y) (mul x z)
  right_distrib : ∀ x y z, mul (mod.add x y) z = mod.add (mul x z) (mul y z)
  smul_mul_assoc : ∀ r x y, mul (mod.smul r x) y = mod.smul r (mul x y)
  mul_smul_comm : ∀ r x y, mul x (mod.smul r y) = mod.smul r (mul x y)

structure RAlgHom (R : CommRingData) (A B : CommRAlg R) where
  lin : RLinMap R A.mod B.mod
  map_one : lin.toFun A.one = B.one
  map_mul : ∀ x y, lin.toFun (A.mul x y) = B.mul (lin.toFun x) (lin.toFun y)

def modSum {R : CommRingData} (M : RMod R) : List M.Carrier -> M.Carrier
  | [] => M.zero
  | x :: xs => M.add x (modSum M xs)

def ringSum (R : CommRingData) : List R.Carrier -> R.Carrier :=
  modSum (ringMod R)

/-- Commutative Frobenius algebra over `R` (corresponding to a 2d cobordism TQFT):
    a commutative unital `R`-algebra with an `R`-linear trace `eps` and a finite
    Casimir copairing list `casimir` satisfying both snake (non-degeneracy) identities. -/
structure CommFrobAlg (R : CommRingData) where
  alg : CommRAlg R
  eps : RLinMap R alg.mod (ringMod R)
  casimir : List (alg.mod.Carrier × alg.mod.Carrier)
  snake_left : ∀ x : alg.mod.Carrier,
    modSum alg.mod (casimir.map fun p => alg.mod.smul (eps.toFun (alg.mul x p.1)) p.2) = x
  snake_right : ∀ x : alg.mod.Carrier,
    modSum alg.mod (casimir.map fun p => alg.mod.smul (eps.toFun (alg.mul p.2 x)) p.1) = x

/-- Canonical pairing-induced map from `A` to its `R`-linear dual `RLinMap R A R`. -/
def dualEvalFun {R : CommRingData} (A : CommFrobAlg R) (u : A.alg.mod.Carrier) :
    RLinMap R A.alg.mod (ringMod R) where
  toFun := fun x => A.eps.toFun (A.alg.mul x u)
  map_add := fun x y => by
    rw [A.alg.right_distrib, A.eps.map_add]
  map_smul := fun r x => by
    rw [A.alg.smul_mul_assoc, A.eps.map_smul]

/-- Canonical Frobenius pairing `beta(x, y) = eps(x * y)`. -/
def frobPair {R : CommRingData} (A : CommFrobAlg R) (x y : A.alg.mod.Carrier) : R.Carrier :=
  A.eps.toFun (A.alg.mul x y)

/-- Handle (Euler) element `omega = sum_i e_i * f_i` of a 2d cobordism TQFT. -/
def handleElem {R : CommRingData} (A : CommFrobAlg R) : A.alg.mod.Carrier :=
  modSum A.alg.mod (A.casimir.map fun p => A.alg.mul p.1 p.2)

/-- Evaluation of the comultiplication `Delta(x) = sum_i (x * e_i) otimes f_i`
    against two linear functionals `phi, psi : A -> R`. -/
def comulEval {R : CommRingData} (A : CommFrobAlg R)
    (phi psi : RLinMap R A.alg.mod (ringMod R)) (x : A.alg.mod.Carrier) : R.Carrier :=
  ringSum R (A.casimir.map fun p => R.mul (phi.toFun (A.alg.mul x p.1)) (psi.toFun p.2))

/-- A 2d foam Frobenius algebra: a facet commutative Frobenius algebra `facet`,
    a seam commutative Frobenius algebra `seam`, a unital algebra homomorphism
    `zip : facet -> seam` (seam creation), and a Frobenius-adjoint `R`-linear map
    `unzip : seam -> facet` (seam splitting). -/
structure FoamFrobAlgebra (R : CommRingData) where
  facet : CommFrobAlg R
  seam : CommFrobAlg R
  zip : RAlgHom R facet.alg seam.alg
  unzip : RLinMap R seam.alg.mod facet.alg.mod
  adjoint : ∀ (a : facet.alg.mod.Carrier) (b : seam.alg.mod.Carrier),
    frobPair seam (zip.lin.toFun a) b = frobPair facet a (unzip.toFun b)

/-- Underlying Frobenius algebra homomorphism triple `(facet, seam, zip)`. -/
structure FrobAlgHomData (R : CommRingData) where
  facet : CommFrobAlg R
  seam : CommFrobAlg R
  zip : RAlgHom R facet.alg seam.alg

/-- Canonical unzip formula constructed from the facet Casimir copairing and seam trace. -/
def canonicalUnzipFun {R : CommRingData} (A B : CommFrobAlg R)
    (zip : RAlgHom R A.alg B.alg) (b : B.alg.mod.Carrier) : A.alg.mod.Carrier :=
  modSum A.alg.mod
    (A.casimir.map fun p => A.alg.mod.smul (frobPair B (zip.lin.toFun p.1) b) p.2)

/-- Blister / theta-foam element `theta = unzip(1_seam)` in the facet algebra. -/
def blisterElem {R : CommRingData} (F : FoamFrobAlgebra R) : F.facet.alg.mod.Carrier :=
  F.unzip.toFun F.seam.alg.one

/-- Trivalent seam operation `A x A x A -> B` multiplying three facet inputs along a seam. -/
def trivSeam {R : CommRingData} (F : FoamFrobAlgebra R)
    (a1 a2 a3 : F.facet.alg.mod.Carrier) : F.seam.alg.mod.Carrier :=
  F.seam.alg.mul (F.seam.alg.mul (F.zip.lin.toFun a1) (F.zip.lin.toFun a2)) (F.zip.lin.toFun a3)

/-- Trivial-seam 2d foam algebra induced by a 2d cobordism Frobenius algebra `A`. -/
def trivialFoam {R : CommRingData} (A : CommFrobAlg R) : FoamFrobAlgebra R where
  facet := A
  seam := A
  zip :=
    { lin := { toFun := fun x => x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
      map_one := rfl
      map_mul := fun _ _ => rfl }
  unzip := { toFun := fun x => x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  adjoint := fun _ _ => rfl

/-! ## Concrete Witnesses: Khovanov Algebra `Z[X]/(X^2)` and Seam Algebra `A x A` -/

abbrev intRing : CommRingData where
  Carrier := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add
  right_distrib := Int.add_mul

abbrev khovanovMod : RMod intRing where
  Carrier := Int × Int
  zero := (0, 0)
  add := fun p q => (p.1 + q.1, p.2 + q.2)
  neg := fun p => (-p.1, -p.2)
  smul := fun r p => (r * p.1, r * p.2)
  add_assoc := fun _ _ _ => Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  zero_add := fun _ => Prod.ext (Int.zero_add _) (Int.zero_add _)
  add_zero := fun _ => Prod.ext (Int.add_zero _) (Int.add_zero _)
  add_comm := fun _ _ => Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)
  add_left_neg := fun _ => Prod.ext (Int.add_left_neg _) (Int.add_left_neg _)
  one_smul := fun _ => Prod.ext (Int.one_mul _) (Int.one_mul _)
  mul_smul := fun _ _ _ => Prod.ext (Int.mul_assoc _ _ _) (Int.mul_assoc _ _ _)
  smul_add := fun _ _ _ => Prod.ext (Int.mul_add _ _ _) (Int.mul_add _ _ _)
  add_smul := fun _ _ _ => Prod.ext (Int.add_mul _ _ _) (Int.add_mul _ _ _)

/-- Khovanov's commutative algebra `Z[X]/(X^2)`, with `(a, b)` representing `a + bX`. -/
abbrev khovanovAlg : CommRAlg intRing where
  mod := khovanovMod
  one := (1, 0)
  mul := fun p q => (p.1 * q.1, p.1 * q.2 + p.2 * q.1)
  mul_assoc := fun x y z => by
    apply Prod.ext
    · exact Int.mul_assoc x.1 y.1 z.1
    · dsimp only
      rw [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.add_assoc]
  one_mul := fun x => by
    apply Prod.ext
    · exact Int.one_mul x.1
    · dsimp only
      rw [Int.one_mul, Int.zero_mul, Int.add_zero]
  mul_one := fun x => by
    apply Prod.ext
    · exact Int.mul_one x.1
    · dsimp only
      rw [Int.mul_zero, Int.mul_one, Int.zero_add]
  mul_comm := fun x y => by
    apply Prod.ext
    · exact Int.mul_comm x.1 y.1
    · dsimp only
      rw [Int.mul_comm x.1 y.2, Int.mul_comm x.2 y.1, Int.add_comm]
  left_distrib := fun x y z => by
    apply Prod.ext
    · exact Int.mul_add x.1 y.1 z.1
    · dsimp only [khovanovMod]
      rw [Int.mul_add, Int.mul_add]
      omega
  right_distrib := fun x y z => by
    apply Prod.ext
    · exact Int.add_mul x.1 y.1 z.1
    · dsimp only [khovanovMod]
      rw [Int.add_mul, Int.add_mul]
      omega
  smul_mul_assoc := fun r x y => by
    apply Prod.ext
    · exact Int.mul_assoc r x.1 y.1
    · dsimp only [khovanovMod]
      rw [Int.mul_add, Int.mul_assoc, Int.mul_assoc]
  mul_smul_comm := fun r x y => by
    apply Prod.ext
    · rw [← Int.mul_assoc, Int.mul_comm x.1 r, Int.mul_assoc]
    · dsimp only [khovanovMod]
      rw [Int.mul_add, ← Int.mul_assoc x.1 r y.2, Int.mul_comm x.1 r, Int.mul_assoc r x.1 y.2,
          ← Int.mul_assoc x.2 r y.1, Int.mul_comm x.2 r, Int.mul_assoc r x.2 y.1]

/-- Degenerate augmentation trace `a + bX |-> a` on `Z[X]/(X^2)`. -/
def augTrace (p : Int × Int) : Int := p.1

/-- Main theorem for MO-306990 (2d TQFT from the 2d foam category):
    1. Every commutative Frobenius algebra `A` admits canonical Riesz self-duality
       `dualEvalFun A` (`Equiv`), Frobenius symmetry, cocommutativity, and coassociativity.
    2. For any two commutative Frobenius algebras `A, B` and unital algebra homomorphism
       `zip : A -> B`, there exists a unique Frobenius-adjoint unzip map `B -> A`
       given by `canonicalUnzipFun`, inducing a canonical equivalence
       `FoamFrobAlgebra R ≃ FrobAlgHomData R` whose forward map forgets `unzip`.
    3. Every 2d foam Frobenius algebra automatically satisfies Frobenius reciprocity,
       the seam-bubble / blister evaluation formula `unzip (zip a) = a * blister`,
       and full S3-symmetry + blister evaluation of `trivSeam`.
    4. Every 2d cobordism Frobenius algebra embeds as `trivialFoam A` with identity
       unzip and unit blister element.
    5. Concrete witnesses on Khovanov's algebra `Z[X]/(X^2)`: there exists a
       non-degenerate 2d foam algebra with `facet.alg = khovanovAlg`, non-zero handle
       element `(0, 2)`, and non-unit non-zero blister element `(2, 0)`; conversely,
       the augmentation trace `augTrace` admits no Frobenius Casimir structure. -/
theorem main :
    (∀ {R : CommRingData} (A : CommFrobAlg R),
      (∃ e : A.alg.mod.Carrier ≃ RLinMap R A.alg.mod (ringMod R),
        ∀ u, e u = dualEvalFun A u) ∧
      (∀ (phi psi : RLinMap R A.alg.mod (ringMod R)) (x : A.alg.mod.Carrier),
        comulEval A phi psi x =
          ringSum R (A.casimir.map fun p => R.mul (phi.toFun p.1) (psi.toFun (A.alg.mul x p.2))) ∧
        comulEval A phi psi x = comulEval A psi phi x) ∧
      (∀ (phi psi chi : RLinMap R A.alg.mod (ringMod R)) (x : A.alg.mod.Carrier),
        ringSum R (A.casimir.map fun p =>
          R.mul (comulEval A phi psi (A.alg.mul x p.1)) (chi.toFun p.2)) =
        ringSum R (A.casimir.map fun p =>
          R.mul (phi.toFun (A.alg.mul x p.1)) (comulEval A psi chi p.2)))) ∧
    (∀ {R : CommRingData} (A B : CommFrobAlg R) (zip : RAlgHom R A.alg B.alg),
      ∃ (u : RLinMap R B.alg.mod A.alg.mod),
        (∀ b, u.toFun b = canonicalUnzipFun A B zip b) ∧
        (∀ a b, frobPair B (zip.lin.toFun a) b = frobPair A a (u.toFun b)) ∧
        (∀ (u' : RLinMap R B.alg.mod A.alg.mod),
          (∀ a b, frobPair B (zip.lin.toFun a) b = frobPair A a (u'.toFun b)) -> u' = u)) ∧
    (∀ (R : CommRingData),
      ∃ e : FoamFrobAlgebra R ≃ FrobAlgHomData R,
        ∀ F, e F = ⟨F.facet, F.seam, F.zip⟩) ∧
    (∀ {R : CommRingData} (F : FoamFrobAlgebra R),
      (∀ a b, F.unzip.toFun (F.seam.alg.mul (F.zip.lin.toFun a) b) =
        F.facet.alg.mul a (F.unzip.toFun b)) ∧
      (∀ a, F.unzip.toFun (F.zip.lin.toFun a) = F.facet.alg.mul a (blisterElem F)) ∧
      (∀ a1 a2 a3,
        trivSeam F a1 a2 a3 = trivSeam F a2 a1 a3 ∧
        trivSeam F a1 a2 a3 = trivSeam F a1 a3 a2 ∧
        F.unzip.toFun (trivSeam F a1 a2 a3) =
          F.facet.alg.mul (F.facet.alg.mul (F.facet.alg.mul a1 a2) a3) (blisterElem F))) ∧
    (∀ {R : CommRingData} (A : CommFrobAlg R),
      blisterElem (trivialFoam A) = A.alg.one ∧
      (∀ x, (trivialFoam A).unzip.toFun x = x)) ∧
    ((∃ (F : FoamFrobAlgebra intRing) (hAlg : F.facet.alg = khovanovAlg),
        Eq.mp (congrArg (fun X => X.mod.Carrier) hAlg) (handleElem F.facet) = (0, 2) ∧
        Eq.mp (congrArg (fun X => X.mod.Carrier) hAlg) (blisterElem F) = (2, 0)) ∧
      IsEmpty { A : CommFrobAlg intRing //
        ∃ hAlg : A.alg = khovanovAlg,
          ∀ x, A.eps.toFun (Eq.mpr (congrArg (fun X => X.mod.Carrier) hAlg) x) = augTrace x }) := by
  sorry

end OMA.S_mo_306990
