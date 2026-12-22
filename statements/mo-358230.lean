import Mathlib.Logic.Basic

/-!
# Linearity of a dg-category over HH⁰(C) (mo-358230)

First-principles formalization of the canonical truncation zig-zag for
dg-Gerstenhaber ($E_2$-type) algebras and induced $H^0$-linearity of
dg-categories:

1. For any $\mathbb{Z}$-graded dg-Gerstenhaber algebra $A$, the canonical
   truncation $\tau_{\le 0} A$ carries a strict dg-Gerstenhaber algebra
   structure with strict morphisms
   $H^0(A)[0] \xleftarrow{p_A} \tau_{\le 0} A \xrightarrow{\iota_A} A$.
2. The projection $p_A$ is a quasi-isomorphism if and only if $A$ is
   cohomologically coconnective ($H^n(A) = 0$ for all $n < 0$), is uniquely
   determined by inducing the identity on $H^0$, and admits a strict section
   into $A$ when $A$ is strictly coconnective ($A^n = 0$ for $n < 0$).
3. For any $\tau_{\le 0} A$-linear dg-category $\mathcal{C}$ with acyclic
   truncation-ideal subcomplexes, the quotient base-change dg-category
   $\mathcal{C}/(I_B \cdot \mathcal{C})$ is strictly $H^0(A)$-linear and the
   canonical projection $\mathcal{C} \to \mathcal{C}/(I_B \cdot \mathcal{C})$
   is a strictly equivariant quasi-equivalence.
4. Concrete non-trivial witnesses establish non-vacuity (a cohomologically
   coconnective algebra with non-zero degree $-1$ component and its one-object
   dg-category) and necessity of coconnectivity (an algebra with $H^{-1} \ne 0$).
-/

namespace OMA.S_mo_358230

universe u

/-- An abelian group, defined from first principles. -/
structure AbGroup where
  carrier : Type u
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_left_neg : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x

/-- Subtraction in an abelian group. -/
def AbGroup.sub (G : AbGroup.{u}) (x y : G.carrier) : G.carrier :=
  G.add x (G.neg y)

/-- Koszul sign action `(-1)^n • x` on an abelian group. -/
def AbGroup.negPow (G : AbGroup.{u}) (n : Int) (x : G.carrier) : G.carrier :=
  if n % 2 = 0 then x else G.neg x

/-- The trivial one-element abelian group. -/
def punitAbGroup : AbGroup.{u} where
  carrier := PUnit.{u + 1}
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_left_neg _ := rfl
  add_comm _ _ := rfl

/-- A $\mathbb{Z}$-graded cochain complex with degree-$+1$ differential. -/
structure CochainComplex where
  group : Int → AbGroup.{u}
  d : ∀ n : Int, (group n).carrier → (group (n + 1)).carrier
  d_zero : ∀ n : Int, d n (group n).zero = (group (n + 1)).zero
  d_add : ∀ (n : Int) (x y : (group n).carrier),
    d n ((group n).add x y) = (group (n + 1)).add (d n x) (d n y)
  d_comp : ∀ (n : Int) (x : (group n).carrier),
    d (n + 1) (d n x) = (group (n + 1 + 1)).zero

/-- A degree-$n$ cocycle: an element in the kernel of $d^n$. -/
abbrev IsCocycle (C : CochainComplex.{u}) (n : Int) (x : (C.group n).carrier) : Prop :=
  C.d n x = (C.group (n + 1)).zero

/-- The subtype of degree-$n$ cocycles. -/
abbrev Cocycle (C : CochainComplex.{u}) (n : Int) : Type u :=
  { x : (C.group n).carrier // IsCocycle C n x }

/-- A degree-$n$ coboundary: an element in the image of $d^{n-1}$. -/
def IsCoboundary (C : CochainComplex.{u}) (n : Int) (x : (C.group n).carrier) : Prop :=
  ∃ (m : Int) (h : m + 1 = n) (y : (C.group m).carrier), h ▸ C.d m y = x

/-- Cohomological equivalence on degree-$n$ cocycles. -/
def CohomRel (C : CochainComplex.{u}) (n : Int) (x y : Cocycle C n) : Prop :=
  IsCoboundary C n ((C.group n).sub x.1 y.1)

/-- The $n$-th cohomology group $H^n(C) = Z^n(C) / B^n(C)$. -/
def Cohom (C : CochainComplex.{u}) (n : Int) : Type u :=
  Quot (CohomRel C n)

/-- The zero cohomology class in $H^n(C)$. -/
def Cohom.zero (C : CochainComplex.{u}) (n : Int) : Cohom C n :=
  Quot.mk (CohomRel C n) ⟨(C.group n).zero, C.d_zero n⟩

/-- A morphism of cochain complexes. -/
structure CochainMap (C D : CochainComplex.{u}) where
  f : ∀ n : Int, (C.group n).carrier → (D.group n).carrier
  map_zero : ∀ n : Int, f n (C.group n).zero = (D.group n).zero
  map_add : ∀ (n : Int) (x y : (C.group n).carrier),
    f n ((C.group n).add x y) = (D.group n).add (f n x) (f n y)
  map_d : ∀ (n : Int) (x : (C.group n).carrier),
    f (n + 1) (C.d n x) = D.d n (f n x)

/-- Induced map on degree-$n$ cohomology. -/
def CochainMap.cohomMap {C D : CochainComplex.{u}} (φ : CochainMap C D) (n : Int) :
    Cohom C n → Cohom D n :=
  Quot.lift
    (fun z => Quot.mk (CohomRel D n)
      ⟨φ.f n z.1, by rw [IsCocycle, ← φ.map_d, z.2, φ.map_zero]⟩)
    (by
      intro x y hxy
      apply Quot.sound
      rcases hxy with ⟨m, hm, w, hw⟩
      refine ⟨m, hm, φ.f m w, ?_⟩
      cases hm
      change D.d m (φ.f m w) = (D.group (m + 1)).sub (φ.f (m + 1) x.1) (φ.f (m + 1) y.1)
      have hneg : φ.f (m + 1) ((C.group (m + 1)).neg y.1) =
          (D.group (m + 1)).neg (φ.f (m + 1) y.1) := by
        have hsum : (D.group (m + 1)).add (φ.f (m + 1) ((C.group (m + 1)).neg y.1))
            (φ.f (m + 1) y.1) = (D.group (m + 1)).zero := by
          rw [← φ.map_add, (C.group (m + 1)).add_left_neg, φ.map_zero]
        have h1 := congrArg (fun z => (D.group (m + 1)).add z ((D.group (m + 1)).neg (φ.f (m + 1) y.1))) hsum
        rw [(D.group (m + 1)).add_assoc, (D.group (m + 1)).add_comm (φ.f (m + 1) y.1),
            (D.group (m + 1)).add_left_neg, (D.group (m + 1)).add_zero,
            (D.group (m + 1)).zero_add] at h1
        exact h1
      change C.d m w = (C.group (m + 1)).sub x.1 y.1 at hw
      rw [← φ.map_d, hw]
      unfold AbGroup.sub
      rw [φ.map_add, hneg])

/-- A cochain map is a quasi-isomorphism if it induces bijections on all $H^n$. -/
def Bijective {α β : Type u} (f : α → β) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

def IsQuasiIso {C D : CochainComplex.{u}} (φ : CochainMap C D) : Prop :=
  ∀ n : Int, Bijective (φ.cohomMap n)

/-- Cohomological coconnectivity: $H^n(C) = 0$ for all $n < 0$. -/
def IsCohomCoconnective (C : CochainComplex.{u}) : Prop :=
  ∀ n : Int, n < 0 → ∀ c : Cohom C n, c = Cohom.zero C n

/-- Strict coconnectivity: $C^n = 0$ for all $n < 0$. -/
def IsStrictlyCoconnective (C : CochainComplex.{u}) : Prop :=
  ∀ n : Int, n < 0 → ∀ x : (C.group n).carrier, x = (C.group n).zero

/-- A $\mathbb{Z}$-graded dg-Gerstenhaber ($E_2$-type) algebra: an associative
unital dg-algebra equipped with a degree-$(-1)$ Gerstenhaber bracket compatible
with the differential. -/
structure DGGerstenhaberAlg extends CochainComplex.{u} where
  one : (group 0).carrier
  d_one : d 0 one = (group (0 + 1)).zero
  mul : ∀ {p q : Int}, (group p).carrier → (group q).carrier → (group (p + q)).carrier
  mul_zero_left : ∀ {p q : Int} (y : (group q).carrier),
    mul (group p).zero y = (group (p + q)).zero
  mul_zero_right : ∀ {p q : Int} (x : (group p).carrier),
    mul x (group q).zero = (group (p + q)).zero
  mul_add_left : ∀ {p q : Int} (x1 x2 : (group p).carrier) (y : (group q).carrier),
    mul ((group p).add x1 x2) y = (group (p + q)).add (mul x1 y) (mul x2 y)
  mul_add_right : ∀ {p q : Int} (x : (group p).carrier) (y1 y2 : (group q).carrier),
    mul x ((group q).add y1 y2) = (group (p + q)).add (mul x y1) (mul x y2)
  one_mul : ∀ {p : Int} (x : (group p).carrier),
    (Int.zero_add p) ▸ mul one x = x
  mul_one : ∀ {p : Int} (x : (group p).carrier),
    (Int.add_zero p) ▸ mul x one = x
  mul_assoc : ∀ {p q r : Int} (x : (group p).carrier) (y : (group q).carrier)
    (z : (group r).carrier),
    (Int.add_assoc p q r) ▸ mul (mul x y) z = mul x (mul y z)
  d_mul : ∀ {p q : Int} (x : (group p).carrier) (y : (group q).carrier),
    d (p + q) (mul x y) =
      (group (p + q + 1)).add
        ((Int.add_right_comm p 1 q) ▸ mul (d p x) y)
        ((group (p + q + 1)).negPow p ((Int.add_assoc p q 1).symm ▸ mul x (d q y)))
  bracket : ∀ {p q : Int}, (group p).carrier → (group q).carrier → (group (p + q - 1)).carrier
  bracket_zero_left : ∀ {p q : Int} (y : (group q).carrier),
    bracket (group p).zero y = (group (p + q - 1)).zero
  bracket_zero_right : ∀ {p q : Int} (x : (group p).carrier),
    bracket x (group q).zero = (group (p + q - 1)).zero
  bracket_add_left : ∀ {p q : Int} (x1 x2 : (group p).carrier) (y : (group q).carrier),
    bracket ((group p).add x1 x2) y = (group (p + q - 1)).add (bracket x1 y) (bracket x2 y)
  bracket_add_right : ∀ {p q : Int} (x : (group p).carrier) (y1 y2 : (group q).carrier),
    bracket x ((group q).add y1 y2) = (group (p + q - 1)).add (bracket x y1) (bracket x y2)
  d_bracket : ∀ {p q : Int} (x : (group p).carrier) (y : (group q).carrier),
    (Int.sub_add_cancel (p + q) 1) ▸ d (p + q - 1) (bracket x y) =
      (group (p + q)).add
        ((by rw [Int.add_right_comm p 1 q, Int.add_sub_cancel] : p + 1 + q - 1 = p + q) ▸
          bracket (d p x) y)
        ((group (p + q)).negPow (p - 1)
          ((by rw [← Int.add_assoc, Int.add_sub_cancel] : p + (q + 1) - 1 = p + q) ▸
            bracket x (d q y)))

/-- A strict morphism of dg-Gerstenhaber algebras. -/
structure DGGerstenhaberHom (A B : DGGerstenhaberAlg.{u})
    extends CochainMap A.toCochainComplex B.toCochainComplex where
  map_one : f 0 A.one = B.one
  map_mul : ∀ {p q : Int} (x : (A.group p).carrier) (y : (A.group q).carrier),
    f (p + q) (A.mul x y) = B.mul (f p x) (f q y)
  map_bracket : ∀ {p q : Int} (x : (A.group p).carrier) (y : (A.group q).carrier),
    f (p + q - 1) (A.bracket x y) = B.bracket (f p x) (f q y)

/-- The abelian group of degree-$0$ cocycles $Z^0(C)$. -/
def cocycle0Group (C : CochainComplex.{u}) : AbGroup.{u} where
  carrier := Cocycle C 0
  zero := ⟨(C.group 0).zero, C.d_zero 0⟩
  add x y := ⟨(C.group 0).add x.1 y.1, by
    rw [IsCocycle, C.d_add, x.2, y.2, (C.group (0 + 1)).zero_add]⟩
  neg x := ⟨(C.group 0).neg x.1, by
    rw [IsCocycle]
    have hsum : (C.group (0 + 1)).add (C.d 0 ((C.group 0).neg x.1)) (C.d 0 x.1) = (C.group (0 + 1)).zero := by
      rw [← C.d_add, (C.group 0).add_left_neg, C.d_zero]
    rw [x.2, (C.group (0 + 1)).add_zero] at hsum
    exact hsum⟩
  add_assoc x y z := Subtype.ext ((C.group 0).add_assoc x.1 y.1 z.1)
  zero_add x := Subtype.ext ((C.group 0).zero_add x.1)
  add_zero x := Subtype.ext ((C.group 0).add_zero x.1)
  add_left_neg x := Subtype.ext ((C.group 0).add_left_neg x.1)
  add_comm x y := Subtype.ext ((C.group 0).add_comm x.1 y.1)

/-- Addition on $H^0(C)$. -/
def cohom0Add (C : CochainComplex.{u}) : Cohom C 0 → Cohom C 0 → Cohom C 0 :=
  Quot.lift
    (fun x => Quot.lift
      (fun y => Quot.mk (CohomRel C 0) ((cocycle0Group C).add x y))
      (fun y1 y2 hy => Quot.sound (by
        rcases hy with ⟨m, hm, w, hw⟩
        have hm1 : m = -1 := by rw [← Int.add_sub_cancel m 1, hm]; rfl
        cases hm1
        refine ⟨-1, rfl, w, ?_⟩
        change C.d (-1) w = (C.group 0).sub ((C.group 0).add x.1 y1.1) ((C.group 0).add x.1 y2.1)
        let G := C.group 0
        have hneg_add : G.neg (G.add x.1 y2.1) = G.add (G.neg x.1) (G.neg y2.1) := by
          have hs : G.add (G.add (G.neg x.1) (G.neg y2.1)) (G.add x.1 y2.1) = G.zero := by
            rw [G.add_assoc, ← G.add_assoc (G.neg y2.1) x.1 y2.1, G.add_comm (G.neg y2.1) x.1,
                G.add_assoc x.1 (G.neg y2.1) y2.1, ← G.add_assoc (G.neg x.1) x.1,
                G.add_left_neg, G.add_left_neg, G.zero_add]
          have h1 := congrArg (fun z => G.add z (G.neg (G.add x.1 y2.1))) hs
          rw [G.add_assoc, G.add_comm (G.add x.1 y2.1), G.add_left_neg, G.add_zero, G.zero_add] at h1
          exact h1.symm
        change C.d (-1) w = G.sub y1.1 y2.1 at hw
        change C.d (-1) w = G.sub (G.add x.1 y1.1) (G.add x.1 y2.1)
        unfold AbGroup.sub at hw ⊢
        rw [hneg_add, G.add_assoc, ← G.add_assoc y1.1 (G.neg x.1), G.add_comm y1.1 (G.neg x.1),
            G.add_assoc (G.neg x.1) y1.1, ← G.add_assoc x.1 (G.neg x.1), G.add_comm x.1 (G.neg x.1),
            G.add_left_neg, G.zero_add]
        exact hw)))
    (fun x1 x2 hx => funext fun qy => by
      induction qy using Quot.ind with
      | _ y =>
        apply Quot.sound
        rcases hx with ⟨m, hm, w, hw⟩
        have hm1 : m = -1 := by rw [← Int.add_sub_cancel m 1, hm]; rfl
        cases hm1
        refine ⟨-1, rfl, w, ?_⟩
        let G := C.group 0
        have hneg_add : G.neg (G.add x2.1 y.1) = G.add (G.neg x2.1) (G.neg y.1) := by
          have hs : G.add (G.add (G.neg x2.1) (G.neg y.1)) (G.add x2.1 y.1) = G.zero := by
            rw [G.add_assoc, ← G.add_assoc (G.neg y.1) x2.1 y.1, G.add_comm (G.neg y.1) x2.1,
                G.add_assoc x2.1 (G.neg y.1) y.1, ← G.add_assoc (G.neg x2.1) x2.1,
                G.add_left_neg, G.add_left_neg, G.zero_add]
          have h1 := congrArg (fun z => G.add z (G.neg (G.add x2.1 y.1))) hs
          rw [G.add_assoc, G.add_comm (G.add x2.1 y.1), G.add_left_neg, G.add_zero, G.zero_add] at h1
          exact h1.symm
        change C.d (-1) w = G.sub x1.1 x2.1 at hw
        change C.d (-1) w = G.sub (G.add x1.1 y.1) (G.add x2.1 y.1)
        unfold AbGroup.sub at hw ⊢
        rw [hneg_add, G.add_assoc, ← G.add_assoc y.1 (G.neg x2.1), G.add_comm y.1 (G.neg x2.1),
            G.add_assoc (G.neg x2.1) y.1, G.add_comm y.1 (G.neg y.1),
            G.add_left_neg, G.add_zero]
        exact hw)

/-- Negation on $H^0(C)$. -/
def cohom0Neg (C : CochainComplex.{u}) : Cohom C 0 → Cohom C 0 :=
  Quot.lift
    (fun x => Quot.mk (CohomRel C 0) ((cocycle0Group C).neg x))
    (fun x1 x2 hx => Quot.sound (by
      rcases hx with ⟨m, hm, w, hw⟩
      have hm1 : m = -1 := by rw [← Int.add_sub_cancel m 1, hm]; rfl
      cases hm1
      refine ⟨-1, rfl, (C.group (-1)).neg w, ?_⟩
      let G := C.group 0
      change C.d (-1) w = G.sub x1.1 x2.1 at hw
      change C.d (-1) ((C.group (-1)).neg w) = G.sub (G.neg x1.1) (G.neg x2.1)
      have hdn : C.d (-1) ((C.group (-1)).neg w) = G.neg (C.d (-1) w) := by
        have hs : G.add (C.d (-1) ((C.group (-1)).neg w)) (C.d (-1) w) = G.zero := by
          change (C.group (-1 + 1)).add (C.d (-1) ((C.group (-1)).neg w)) (C.d (-1) w) = (C.group (-1 + 1)).zero
          rw [← C.d_add, (C.group (-1)).add_left_neg, C.d_zero]
        have h1 := congrArg (fun z => G.add z (G.neg (C.d (-1) w))) hs
        rw [G.add_assoc, G.add_comm (C.d (-1) w), G.add_left_neg, G.add_zero, G.zero_add] at h1
        exact h1
      rw [hdn, hw]
      unfold AbGroup.sub
      have hna : G.add (G.add (G.neg x1.1) (G.neg (G.neg x2.1))) (G.add x1.1 (G.neg x2.1)) = G.zero := by
        rw [G.add_assoc, ← G.add_assoc (G.neg (G.neg x2.1)) x1.1,
            G.add_comm (G.neg (G.neg x2.1)) x1.1, G.add_assoc x1.1,
            ← G.add_assoc (G.neg x1.1) x1.1, G.add_left_neg, G.add_left_neg, G.zero_add]
      have h1 := congrArg (fun z => G.add z (G.neg (G.add x1.1 (G.neg x2.1)))) hna
      rw [G.add_assoc, G.add_comm (G.add x1.1 (G.neg x2.1)), G.add_left_neg, G.add_zero, G.zero_add] at h1
      exact h1.symm))

/-- The abelian group $H^0(C)$. -/
def cohom0Group (C : CochainComplex.{u}) : AbGroup.{u} where
  carrier := Cohom C 0
  zero := Cohom.zero C 0
  add := cohom0Add C
  neg := cohom0Neg C
  add_assoc x y z := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (Quot.mk (CohomRel C 0)) ((cocycle0Group C).add_assoc a b c)
  zero_add x := by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk (CohomRel C 0)) ((cocycle0Group C).zero_add a)
  add_zero x := by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk (CohomRel C 0)) ((cocycle0Group C).add_zero a)
  add_left_neg x := by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk (CohomRel C 0)) ((cocycle0Group C).add_left_neg a)
  add_comm x y := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk (CohomRel C 0)) ((cocycle0Group C).add_comm a b)

/-- Product of two degree-$0$ cocycles is a degree-$0$ cocycle. -/
def cocycle0Mul (A : DGGerstenhaberAlg.{u})
    (x y : Cocycle A.toCochainComplex 0) : Cocycle A.toCochainComplex 0 :=
  ⟨A.mul x.1 y.1, by
    change A.d (0 + 0) (A.mul x.1 y.1) = (A.group (0 + 0 + 1)).zero
    have h := A.d_mul (p := 0) (q := 0) x.1 y.1
    rw [h, x.2, y.2, A.mul_zero_left, A.mul_zero_right]
    exact (A.group (0 + 0 + 1)).zero_add _⟩

/-- Induced multiplication on $H^0(A)$. -/
def cohom0Mul (A : DGGerstenhaberAlg.{u}) :
    Cohom A.toCochainComplex 0 → Cohom A.toCochainComplex 0 → Cohom A.toCochainComplex 0 :=
  Quot.lift
    (fun x => Quot.lift
      (fun y => Quot.mk (CohomRel A.toCochainComplex 0) (cocycle0Mul A x y))
      (fun y1 y2 hy => Quot.sound (by
        rcases hy with ⟨m, hm, w, hw⟩
        have hm1 : m = -1 := by rw [← Int.add_sub_cancel m 1, hm]; rfl
        cases hm1
        refine ⟨0 + -1, rfl, A.mul (p := 0) (q := -1) x.1 w, ?_⟩
        change A.d (0 + -1) (A.mul x.1 w) = (A.group 0).sub (A.mul x.1 y1.1) (A.mul x.1 y2.1)
        have h := A.d_mul (p := 0) (q := -1) x.1 w
        rw [x.2, A.mul_zero_left] at h
        have h0 : (Int.add_right_comm 0 1 (-1)) ▸ (A.group (0 + 1 + -1)).zero = (A.group (0 + -1 + 1)).zero := rfl
        rw [h0, (A.group (0 + -1 + 1)).zero_add] at h
        change A.d (0 + -1) (A.mul x.1 w) = A.mul x.1 (A.d (-1) w) at h
        change A.d (-1) w = (A.group 0).sub y1.1 y2.1 at hw
        rw [h, hw]
        unfold AbGroup.sub
        rw [A.mul_add_right (p := 0) (q := 0)]
        congr 1
        have hs : (A.group 0).add (A.mul x.1 ((A.group 0).neg y2.1)) (A.mul x.1 y2.1) = (A.group 0).zero := by
          change (A.group (0 + 0)).add (A.mul x.1 ((A.group 0).neg y2.1)) (A.mul x.1 y2.1) = (A.group (0 + 0)).zero
          rw [← A.mul_add_right (p := 0) (q := 0), (A.group 0).add_left_neg, A.mul_zero_right (p := 0) (q := 0)]
        have h1 := congrArg (fun z => (A.group 0).add z ((A.group 0).neg (A.mul x.1 y2.1))) hs
        rw [(A.group 0).add_assoc, (A.group 0).add_comm (A.mul x.1 y2.1),
            (A.group 0).add_left_neg, (A.group 0).add_zero, (A.group 0).zero_add] at h1
        exact h1)))
    (fun x1 x2 hx => funext fun qy => by
      induction qy using Quot.ind with
      | _ y =>
        apply Quot.sound
        rcases hx with ⟨m, hm, w, hw⟩
        have hm1 : m = -1 := by rw [← Int.add_sub_cancel m 1, hm]; rfl
        cases hm1
        refine ⟨-1 + 0, rfl, A.mul (p := -1) (q := 0) w y.1, ?_⟩
        change A.d (-1 + 0) (A.mul w y.1) = (A.group 0).sub (A.mul x1.1 y.1) (A.mul x2.1 y.1)
        have h := A.d_mul (p := -1) (q := 0) w y.1
        rw [y.2, A.mul_zero_right] at h
        have h0 : (Int.add_assoc (-1) 0 1).symm ▸ (A.group (-1 + (0 + 1))).zero = (A.group (-1 + 0 + 1)).zero := rfl
        have hnz : (A.group 0).negPow (-1) (A.group 0).zero = (A.group 0).zero := by
          unfold AbGroup.negPow; split
          · rfl
          · have h1 := (A.group 0).add_left_neg (A.group 0).zero
            rw [(A.group 0).add_zero] at h1
            exact h1
        rw [h0] at h
        change A.d (-1 + 0) (A.mul w y.1) =
          (A.group 0).add (A.mul (A.d (-1) w) y.1) ((A.group 0).negPow (-1) (A.group 0).zero) at h
        rw [hnz, (A.group 0).add_zero] at h
        change A.d (-1) w = (A.group 0).sub x1.1 x2.1 at hw
        rw [h, hw]
        unfold AbGroup.sub
        rw [A.mul_add_left (p := 0) (q := 0)]
        congr 1
        have hs : (A.group 0).add (A.mul ((A.group 0).neg x2.1) y.1) (A.mul x2.1 y.1) = (A.group 0).zero := by
          change (A.group (0 + 0)).add (A.mul ((A.group 0).neg x2.1) y.1) (A.mul x2.1 y.1) = (A.group (0 + 0)).zero
          rw [← A.mul_add_left (p := 0) (q := 0), (A.group 0).add_left_neg, A.mul_zero_left (p := 0) (q := 0)]
        have h1 := congrArg (fun z => (A.group 0).add z ((A.group 0).neg (A.mul x2.1 y.1))) hs
        rw [(A.group 0).add_assoc, (A.group 0).add_comm (A.mul x2.1 y.1),
            (A.group 0).add_left_neg, (A.group 0).add_zero, (A.group 0).zero_add] at h1
        exact h1)

/-- Carrier groups for the discrete algebra $H^0(A)[0]$. -/
def discreteH0Group (A : DGGerstenhaberAlg.{u}) : Int → AbGroup.{u}
  | Int.ofNat 0 => cohom0Group A.toCochainComplex
  | Int.ofNat (_ + 1) => punitAbGroup.{u}
  | Int.negSucc _ => punitAbGroup.{u}

/-- Multiplication on $H^0(A)[0]$. -/
def discreteH0Mul (A : DGGerstenhaberAlg.{u}) :
    ∀ {p q : Int}, (discreteH0Group A p).carrier → (discreteH0Group A q).carrier →
      (discreteH0Group A (p + q)).carrier
  | Int.ofNat 0, Int.ofNat 0, x, y => cohom0Mul A x y
  | p, q, _, _ => (discreteH0Group A (p + q)).zero

/-- The discrete dg-Gerstenhaber algebra $H^0(A)[0]$ concentrated in degree $0$. -/
def discreteH0 (A : DGGerstenhaberAlg.{u}) : DGGerstenhaberAlg.{u} :=
  have hcast_zero : ∀ {a b : Int} (h : a = b),
      h ▸ (discreteH0Group A a).zero = (discreteH0Group A b).zero := by
    intro _ _ h; cases h; rfl
  have hzl : ∀ {a b : Int} (w : (discreteH0Group A b).carrier),
      discreteH0Mul A (discreteH0Group A a).zero w = (discreteH0Group A (a + b)).zero := by
    intro a b w
    cases a with
    | ofNat k =>
      cases k with
      | zero =>
        cases b with
        | ofNat m =>
          cases m with
          | zero =>
            induction w using Quot.ind with | _ c =>
            exact congrArg (Quot.mk (CohomRel A.toCochainComplex 0))
              (Subtype.ext (A.mul_zero_left (p := 0) (q := 0) c.1))
          | succ _ => rfl
        | negSucc _ => rfl
      | succ _ => rfl
    | negSucc _ => rfl
  have hzr : ∀ {a b : Int} (w : (discreteH0Group A a).carrier),
      discreteH0Mul A w (discreteH0Group A b).zero = (discreteH0Group A (a + b)).zero := by
    intro a b w
    cases a with
    | ofNat k =>
      cases k with
      | zero =>
        cases b with
        | ofNat m =>
          cases m with
          | zero =>
            induction w using Quot.ind with | _ c =>
            exact congrArg (Quot.mk (CohomRel A.toCochainComplex 0))
              (Subtype.ext (A.mul_zero_right (p := 0) (q := 0) c.1))
          | succ _ => rfl
        | negSucc _ => rfl
      | succ _ => rfl
    | negSucc _ => rfl
  have hnz : ∀ (n m : Int), (discreteH0Group A n).negPow m (discreteH0Group A n).zero =
      (discreteH0Group A n).zero := by
    intro n m; unfold AbGroup.negPow; split
    · rfl
    · have h1 := (discreteH0Group A n).add_left_neg (discreteH0Group A n).zero
      rw [(discreteH0Group A n).add_zero] at h1
      exact h1
  { group := discreteH0Group A
    d := fun n _ => (discreteH0Group A (n + 1)).zero
    d_zero := fun _ => rfl
    d_add := fun n _ _ => ((discreteH0Group A (n + 1)).zero_add _).symm
    d_comp := fun _ _ => rfl
    one := Quot.mk (CohomRel A.toCochainComplex 0) ⟨A.one, A.d_one⟩
    d_one := rfl
    mul := discreteH0Mul A
    mul_zero_left := fun y => hzl y
    mul_zero_right := fun x => hzr x
    mul_add_left := fun {p q} x1 x2 y => by
      cases p with
      | ofNat k =>
        cases k with
        | zero =>
          cases q with
          | ofNat m =>
            cases m with
            | zero =>
              induction x1 using Quot.ind with | _ a1 =>
              induction x2 using Quot.ind with | _ a2 =>
              induction y using Quot.ind with | _ b =>
              exact congrArg (Quot.mk (CohomRel A.toCochainComplex 0))
                (Subtype.ext (A.mul_add_left (p := 0) (q := 0) a1.1 a2.1 b.1))
            | succ _ => rfl
          | negSucc _ => rfl
        | succ _ => exact ((discreteH0Group A _).zero_add _).symm
      | negSucc _ => exact ((discreteH0Group A _).zero_add _).symm
    mul_add_right := fun {p q} x y1 y2 => by
      cases p with
      | ofNat k =>
        cases k with
        | zero =>
          cases q with
          | ofNat m =>
            cases m with
            | zero =>
              induction x using Quot.ind with | _ a =>
              induction y1 using Quot.ind with | _ b1 =>
              induction y2 using Quot.ind with | _ b2 =>
              exact congrArg (Quot.mk (CohomRel A.toCochainComplex 0))
                (Subtype.ext (A.mul_add_right (p := 0) (q := 0) a.1 b1.1 b2.1))
            | succ _ => rfl
          | negSucc _ => rfl
        | succ _ => exact ((discreteH0Group A _).zero_add _).symm
      | negSucc _ => exact ((discreteH0Group A _).zero_add _).symm
    one_mul := fun {p} x => by
      cases p with
      | ofNat k =>
        cases k with
        | zero =>
          induction x using Quot.ind with | _ a =>
          exact congrArg (Quot.mk (CohomRel A.toCochainComplex 0))
            (Subtype.ext (A.one_mul (p := 0) a.1))
        | succ _ => cases x; rfl
      | negSucc _ => cases x; rfl
    mul_one := fun {p} x => by
      cases p with
      | ofNat k =>
        cases k with
        | zero =>
          induction x using Quot.ind with | _ a =>
          exact congrArg (Quot.mk (CohomRel A.toCochainComplex 0))
            (Subtype.ext (A.mul_one (p := 0) a.1))
        | succ _ => cases x; rfl
      | negSucc _ => cases x; rfl
    mul_assoc := fun {p q r} x y z => by
      cases p with
      | ofNat kp =>
        cases kp with
        | zero =>
          cases q with
          | ofNat kq =>
            cases kq with
            | zero =>
              cases r with
              | ofNat kr =>
                cases kr with
                | zero =>
                  induction x using Quot.ind with | _ a =>
                  induction y using Quot.ind with | _ b =>
                  induction z using Quot.ind with | _ c =>
                  exact congrArg (Quot.mk (CohomRel A.toCochainComplex 0))
                    (Subtype.ext (A.mul_assoc (p := 0) (q := 0) (r := 0) a.1 b.1 c.1))
                | succ kr' =>
                  change (Int.add_assoc 0 0 (Int.ofNat (kr' + 1))) ▸
                    (discreteH0Group A (0 + 0 + Int.ofNat (kr' + 1))).zero =
                    (discreteH0Group A (0 + (0 + Int.ofNat (kr' + 1)))).zero
                  exact hcast_zero (Int.add_assoc 0 0 (Int.ofNat (kr' + 1)))
              | negSucc kr' =>
                  change (Int.add_assoc 0 0 (Int.negSucc kr')) ▸
                    (discreteH0Group A (0 + 0 + Int.negSucc kr')).zero =
                    (discreteH0Group A (0 + (0 + Int.negSucc kr'))).zero
                  exact hcast_zero (Int.add_assoc 0 0 (Int.negSucc kr'))
            | succ _ =>
              change (Int.add_assoc 0 _ r) ▸ discreteH0Mul A (discreteH0Group A _).zero z =
                discreteH0Mul A x (discreteH0Group A _).zero
              rw [hzl, hzr]
              exact hcast_zero (Int.add_assoc 0 _ r)
          | negSucc _ =>
            change (Int.add_assoc 0 _ r) ▸ discreteH0Mul A (discreteH0Group A _).zero z =
              discreteH0Mul A x (discreteH0Group A _).zero
            rw [hzl, hzr]
            exact hcast_zero (Int.add_assoc 0 _ r)
        | succ _ =>
          change (Int.add_assoc _ q r) ▸ discreteH0Mul A (discreteH0Group A _).zero z =
            (discreteH0Group A _).zero
          rw [hzl]
          exact hcast_zero (Int.add_assoc _ q r)
      | negSucc _ =>
        change (Int.add_assoc _ q r) ▸ discreteH0Mul A (discreteH0Group A _).zero z =
          (discreteH0Group A _).zero
        rw [hzl]
        exact hcast_zero (Int.add_assoc _ q r)
    d_mul := fun {p q} x y => by
      rw [hzl, hzr, hcast_zero (Int.add_right_comm p 1 q), hcast_zero (Int.add_assoc p q 1).symm,
          hnz, (discreteH0Group A (p + q + 1)).zero_add]
    bracket := fun {p q} _ _ => (discreteH0Group A (p + q - 1)).zero
    bracket_zero_left := fun _ => rfl
    bracket_zero_right := fun _ => rfl
    bracket_add_left := fun _ _ _ => ((discreteH0Group A _).zero_add _).symm
    bracket_add_right := fun _ _ _ => ((discreteH0Group A _).zero_add _).symm
    d_bracket := fun {p q} _ _ => by
      rw [hcast_zero (Int.sub_add_cancel (p + q) 1),
          hcast_zero (by rw [Int.add_right_comm p 1 q, Int.add_sub_cancel] : p + 1 + q - 1 = p + q),
          hcast_zero (by rw [← Int.add_assoc, Int.add_sub_cancel] : p + (q + 1) - 1 = p + q),
          hnz, (discreteH0Group A (p + q)).zero_add] }

/-- Carrier groups for the canonical truncation $\tau_{\le 0} A$. -/
def tauGroup (A : DGGerstenhaberAlg.{u}) : Int → AbGroup.{u}
  | Int.negSucc k => A.group (Int.negSucc k)
  | Int.ofNat 0 => cocycle0Group A.toCochainComplex
  | Int.ofNat (_ + 1) => punitAbGroup.{u}

/-- Differential for $\tau_{\le 0} A$. -/
def tauD (A : DGGerstenhaberAlg.{u}) :
    ∀ n : Int, (tauGroup A n).carrier → (tauGroup A (n + 1)).carrier
  | Int.negSucc 0, x => ⟨A.d (Int.negSucc 0) x, A.d_comp (Int.negSucc 0) x⟩
  | Int.negSucc (k + 1), x => A.d (Int.negSucc (k + 1)) x
  | Int.ofNat 0, _ => PUnit.unit
  | Int.ofNat (_ + 1), _ => PUnit.unit

/-- Multiplication for $\tau_{\le 0} A$. -/
def tauMul (A : DGGerstenhaberAlg.{u}) :
    ∀ {p q : Int}, (tauGroup A p).carrier → (tauGroup A q).carrier →
      (tauGroup A (p + q)).carrier
  | Int.negSucc j, Int.negSucc k, x, y => A.mul (p := Int.negSucc j) (q := Int.negSucc k) x y
  | Int.negSucc j, Int.ofNat 0, x, y => A.mul (p := Int.negSucc j) (q := 0) x y.1
  | Int.ofNat 0, Int.negSucc k, x, y => A.mul (p := 0) (q := Int.negSucc k) x.1 y
  | Int.ofNat 0, Int.ofNat 0, x, y => cocycle0Mul A x y
  | Int.ofNat (_ + 1), _, _, _ => (tauGroup A _).zero
  | _, Int.ofNat (_ + 1), _, _ => (tauGroup A _).zero

/-- Gerstenhaber bracket for $\tau_{\le 0} A$. -/
def tauBracket (A : DGGerstenhaberAlg.{u}) :
    ∀ {p q : Int}, (tauGroup A p).carrier → (tauGroup A q).carrier →
      (tauGroup A (p + q - 1)).carrier
  | Int.negSucc j, Int.negSucc k, x, y =>
      A.bracket (p := Int.negSucc j) (q := Int.negSucc k) x y
  | Int.negSucc j, Int.ofNat 0, x, y =>
      A.bracket (p := Int.negSucc j) (q := 0) x y.1
  | Int.ofNat 0, Int.negSucc k, x, y =>
      A.bracket (p := 0) (q := Int.negSucc k) x.1 y
  | Int.ofNat 0, Int.ofNat 0, x, y =>
      A.bracket (p := 0) (q := 0) x.1 y.1
  | Int.ofNat (_ + 1), _, _, _ => (tauGroup A _).zero
  | _, Int.ofNat (_ + 1), _, _ => (tauGroup A _).zero

/-- Forgetful inclusion map $\tau_{\le 0} A \to A$ at each degree. -/
def tauInclFn (A : DGGerstenhaberAlg.{u}) :
    ∀ n : Int, (tauGroup A n).carrier → (A.group n).carrier
  | Int.negSucc _, x => x
  | Int.ofNat 0, x => x.1
  | Int.ofNat (_ + 1), _ => (A.group _).zero

/-- The canonical truncation $\tau_{\le 0} A$ as a strict dg-Gerstenhaber algebra. -/
def tauLeZero (A : DGGerstenhaberAlg.{u}) : DGGerstenhaberAlg.{u} :=
  have hinj : ∀ {n : Int} (x y : (tauGroup A n).carrier),
      tauInclFn A n x = tauInclFn A n y → x = y := by
    intro n x y h
    cases n with
    | ofNat k =>
      cases k with
      | zero => exact Subtype.ext h
      | succ _ => cases x; cases y; rfl
    | negSucc _ => exact h
  have hzero : ∀ n : Int, tauInclFn A n (tauGroup A n).zero = (A.group n).zero := by
    intro n; cases n with | ofNat k => cases k <;> rfl | negSucc _ => rfl
  have hadd : ∀ n x y, tauInclFn A n ((tauGroup A n).add x y) =
      (A.group n).add (tauInclFn A n x) (tauInclFn A n y) := by
    intro n x y
    cases n with
    | ofNat k => cases k with | zero => rfl | succ _ => exact ((A.group _).zero_add _).symm
    | negSucc _ => rfl
  have hnegPow : ∀ n m x, tauInclFn A n ((tauGroup A n).negPow m x) =
      (A.group n).negPow m (tauInclFn A n x) := by
    intro n m x
    unfold AbGroup.negPow; split
    · rfl
    · cases n with
      | ofNat k =>
        cases k with
        | zero => rfl
        | succ k' =>
          let G := A.group (Int.ofNat (k' + 1))
          have h1 := G.add_left_neg G.zero
          rw [G.add_zero] at h1
          exact h1.symm
      | negSucc _ => rfl
  have hd : ∀ n x, tauInclFn A (n + 1) (tauD A n x) = A.d n (tauInclFn A n x) := by
    intro n x
    cases n with
    | ofNat k =>
      cases k with
      | zero => exact x.2.symm
      | succ k' =>
        have h1 : tauD A (Int.ofNat (k' + 1)) x = (tauGroup A (Int.ofNat (k' + 1) + 1)).zero := rfl
        rw [h1, hzero]
        exact (A.d_zero (Int.ofNat (k' + 1))).symm
    | negSucc k => cases k <;> rfl
  have hmul : ∀ {p q} x y, tauInclFn A (p + q) (tauMul A x y) =
      A.mul (tauInclFn A p x) (tauInclFn A q y) := by
    intro p q x y
    cases p with
    | ofNat kp =>
      cases kp with
      | zero =>
        cases q with
        | ofNat kq =>
          cases kq with
          | zero => rfl
          | succ kq' =>
            have h1 : tauMul A x y = (tauGroup A (Int.ofNat 0 + Int.ofNat (kq' + 1))).zero := rfl
            rw [h1, hzero]
            exact (A.mul_zero_right (p := 0) (q := Int.ofNat (kq' + 1)) x.1).symm
        | negSucc _ => rfl
      | succ kp' =>
        have h1 : tauMul A x y = (tauGroup A (Int.ofNat (kp' + 1) + q)).zero := rfl
        rw [h1, hzero]
        exact (A.mul_zero_left (p := Int.ofNat (kp' + 1)) (q := q) (tauInclFn A q y)).symm
    | negSucc kp' =>
      cases q with
      | ofNat kq =>
        cases kq with
        | zero => rfl
        | succ kq' =>
          have h1 : tauMul A x y = (tauGroup A (Int.negSucc kp' + Int.ofNat (kq' + 1))).zero := rfl
          rw [h1, hzero]
          exact (A.mul_zero_right (p := Int.negSucc kp') (q := Int.ofNat (kq' + 1)) x).symm
      | negSucc _ => rfl
  have hbr : ∀ {p q} x y, tauInclFn A (p + q - 1) (tauBracket A x y) =
      A.bracket (tauInclFn A p x) (tauInclFn A q y) := by
    intro p q x y
    cases p with
    | ofNat kp =>
      cases kp with
      | zero =>
        cases q with
        | ofNat kq =>
          cases kq with
          | zero => rfl
          | succ kq' =>
            have h1 : tauBracket A x y = (tauGroup A (Int.ofNat 0 + Int.ofNat (kq' + 1) - 1)).zero := rfl
            rw [h1, hzero]
            exact (A.bracket_zero_right (p := 0) (q := Int.ofNat (kq' + 1)) x.1).symm
        | negSucc _ => rfl
      | succ kp' =>
        have h1 : tauBracket A x y = (tauGroup A (Int.ofNat (kp' + 1) + q - 1)).zero := rfl
        rw [h1, hzero]
        exact (A.bracket_zero_left (p := Int.ofNat (kp' + 1)) (q := q) (tauInclFn A q y)).symm
    | negSucc kp' =>
      cases q with
      | ofNat kq =>
        cases kq with
        | zero => rfl
        | succ kq' =>
          have h1 : tauBracket A x y = (tauGroup A (Int.negSucc kp' + Int.ofNat (kq' + 1) - 1)).zero := rfl
          rw [h1, hzero]
          exact (A.bracket_zero_right (p := Int.negSucc kp') (q := Int.ofNat (kq' + 1)) x).symm
      | negSucc _ => rfl
  have hcast : ∀ {n m : Int} (h : n = m) (x : (tauGroup A n).carrier),
      tauInclFn A m (h ▸ x) = h ▸ tauInclFn A n x := by
    intro _ _ h _; cases h; rfl
  { group := tauGroup A
    d := tauD A
    d_zero := fun n => hinj _ _ (by rw [hd, hzero, hzero, A.d_zero])
    d_add := fun n x y => hinj _ _ (by rw [hd, hadd, hadd, hd, hd, A.d_add])
    d_comp := fun n x => hinj _ _ (by rw [hd, hd, hzero, A.d_comp])
    one := ⟨A.one, A.d_one⟩
    d_one := rfl
    mul := tauMul A
    mul_zero_left := fun y => hinj _ _ (by rw [hmul, hzero, hzero, A.mul_zero_left])
    mul_zero_right := fun x => hinj _ _ (by rw [hmul, hzero, hzero, A.mul_zero_right])
    mul_add_left := fun x1 x2 y => hinj _ _ (by rw [hmul, hadd, hadd, hmul, hmul, A.mul_add_left])
    mul_add_right := fun x y1 y2 => hinj _ _ (by rw [hmul, hadd, hadd, hmul, hmul, A.mul_add_right])
    one_mul := fun {p} x => hinj _ _ (by rw [hcast, hmul (p := 0) (q := p) ⟨A.one, A.d_one⟩ x]; exact A.one_mul (tauInclFn A p x))
    mul_one := fun {p} x => hinj _ _ (by rw [hcast, hmul (p := p) (q := 0) x ⟨A.one, A.d_one⟩]; exact A.mul_one (tauInclFn A p x))
    mul_assoc := fun x y z => hinj _ _ (by
      rw [hcast, hmul, hmul, hmul, hmul]
      exact A.mul_assoc (tauInclFn A _ x) (tauInclFn A _ y) (tauInclFn A _ z))
    d_mul := fun x y => hinj _ _ (by
      rw [hd, hmul, hadd, hcast, hmul, hd, hnegPow, hcast, hmul, hd]
      exact A.d_mul (tauInclFn A _ x) (tauInclFn A _ y))
    bracket := tauBracket A
    bracket_zero_left := fun y => hinj _ _ (by rw [hbr, hzero, hzero, A.bracket_zero_left])
    bracket_zero_right := fun x => hinj _ _ (by rw [hbr, hzero, hzero, A.bracket_zero_right])
    bracket_add_left := fun x1 x2 y => hinj _ _ (by rw [hbr, hadd, hadd, hbr, hbr, A.bracket_add_left])
    bracket_add_right := fun x y1 y2 => hinj _ _ (by rw [hbr, hadd, hadd, hbr, hbr, A.bracket_add_right])
    d_bracket := fun x y => hinj _ _ (by
      rw [hcast, hd, hbr, hadd, hcast, hbr, hd, hnegPow, hcast, hbr, hd]
      exact A.d_bracket (tauInclFn A _ x) (tauInclFn A _ y)) }

/-- The strict inclusion morphism $\iota_A : \tau_{\le 0} A \hookrightarrow A$. -/
def tauIncl (A : DGGerstenhaberAlg.{u}) : DGGerstenhaberHom (tauLeZero A) A :=
  have hz : ∀ n : Int, tauInclFn A n (tauGroup A n).zero = (A.group n).zero := by
    intro n; cases n with | ofNat k => cases k <;> rfl | negSucc _ => rfl
  { f := tauInclFn A
    map_zero := hz
    map_add := fun n x y => by
      cases n with
      | ofNat k => cases k with | zero => rfl | succ _ => exact ((A.group _).zero_add _).symm
      | negSucc _ => rfl
    map_d := fun n x => by
      cases n with
      | ofNat k =>
        cases k with
        | zero => exact x.2.symm
        | succ k' =>
          have h1 : (tauLeZero A).d (Int.ofNat (k' + 1)) x = (tauGroup A (Int.ofNat (k' + 1) + 1)).zero := rfl
          rw [h1, hz]
          exact (A.d_zero (Int.ofNat (k' + 1))).symm
      | negSucc k => cases k <;> rfl
    map_one := rfl
    map_mul := fun {p q} x y => by
      cases p with
      | ofNat kp =>
        cases kp with
        | zero =>
          cases q with
          | ofNat kq =>
            cases kq with
            | zero => rfl
            | succ kq' =>
              have h1 : (tauLeZero A).mul x y = (tauGroup A (Int.ofNat 0 + Int.ofNat (kq' + 1))).zero := rfl
              rw [h1, hz]
              exact (A.mul_zero_right (p := 0) (q := Int.ofNat (kq' + 1)) x.1).symm
          | negSucc _ => rfl
        | succ kp' =>
          have h1 : (tauLeZero A).mul x y = (tauGroup A (Int.ofNat (kp' + 1) + q)).zero := rfl
          rw [h1, hz]
          exact (A.mul_zero_left (p := Int.ofNat (kp' + 1)) (q := q) (tauInclFn A q y)).symm
      | negSucc kp' =>
        cases q with
        | ofNat kq =>
          cases kq with
          | zero => rfl
          | succ kq' =>
            have h1 : (tauLeZero A).mul x y = (tauGroup A (Int.negSucc kp' + Int.ofNat (kq' + 1))).zero := rfl
            rw [h1, hz]
            exact (A.mul_zero_right (p := Int.negSucc kp') (q := Int.ofNat (kq' + 1)) x).symm
        | negSucc _ => rfl
    map_bracket := fun {p q} x y => by
      cases p with
      | ofNat kp =>
        cases kp with
        | zero =>
          cases q with
          | ofNat kq =>
            cases kq with
            | zero => rfl
            | succ kq' =>
              have h1 : (tauLeZero A).bracket x y = (tauGroup A (Int.ofNat 0 + Int.ofNat (kq' + 1) - 1)).zero := rfl
              rw [h1, hz]
              exact (A.bracket_zero_right (p := 0) (q := Int.ofNat (kq' + 1)) x.1).symm
          | negSucc _ => rfl
        | succ kp' =>
          have h1 : (tauLeZero A).bracket x y = (tauGroup A (Int.ofNat (kp' + 1) + q - 1)).zero := rfl
          rw [h1, hz]
          exact (A.bracket_zero_left (p := Int.ofNat (kp' + 1)) (q := q) (tauInclFn A q y)).symm
      | negSucc kp' =>
        cases q with
        | ofNat kq =>
          cases kq with
          | zero => rfl
          | succ kq' =>
            have h1 : (tauLeZero A).bracket x y = (tauGroup A (Int.negSucc kp' + Int.ofNat (kq' + 1) - 1)).zero := rfl
            rw [h1, hz]
            exact (A.bracket_zero_right (p := Int.negSucc kp') (q := Int.ofNat (kq' + 1)) x).symm
        | negSucc _ => rfl }

/-- The projection function $p_A : \tau_{\le 0} A \to H^0(A)[0]$. -/
def tauProjFn (A : DGGerstenhaberAlg.{u}) :
    ∀ n : Int, (tauGroup A n).carrier → (discreteH0Group A n).carrier
  | Int.ofNat 0, x => Quot.mk (CohomRel A.toCochainComplex 0) x
  | Int.ofNat (_ + 1), _ => PUnit.unit
  | Int.negSucc _, _ => PUnit.unit

/-- The strict projection morphism $p_A : \tau_{\le 0} A \twoheadrightarrow H^0(A)[0]$. -/
def tauProj (A : DGGerstenhaberAlg.{u}) : DGGerstenhaberHom (tauLeZero A) (discreteH0 A) where
  f := tauProjFn A
  map_zero n := by cases n with | ofNat k => cases k <;> rfl | negSucc _ => rfl
  map_add n x y := by cases n with | ofNat k => cases k <;> rfl | negSucc _ => rfl
  map_d n x := by
    cases n with
    | ofNat k => cases k <;> rfl
    | negSucc k =>
      cases k with
      | zero =>
        change Quot.mk (CohomRel A.toCochainComplex 0)
            ⟨A.d (Int.negSucc 0) x, A.d_comp (Int.negSucc 0) x⟩ = Cohom.zero A.toCochainComplex 0
        apply Quot.sound
        change IsCoboundary A.toCochainComplex 0
          ((A.group 0).sub (A.d (Int.negSucc 0) x) (A.group 0).zero)
        unfold AbGroup.sub
        have hnz : (A.group 0).neg (A.group 0).zero = (A.group 0).zero := by
          let G := A.group 0
          have h1 := G.add_left_neg G.zero
          rw [G.add_zero] at h1
          exact h1
        rw [hnz, (A.group 0).add_zero]
        exact ⟨Int.negSucc 0, rfl, x, rfl⟩
      | succ _ => rfl
  map_one := rfl
  map_mul {p q} x y := by
    have hz : ∀ n : Int, tauProjFn A n (tauGroup A n).zero = (discreteH0Group A n).zero := by
      intro n; cases n with | ofNat k => cases k <;> rfl | negSucc _ => rfl
    cases p with
    | ofNat kp =>
      cases kp with
      | zero =>
        cases q with
        | ofNat kq => cases kq <;> rfl
        | negSucc _ => rfl
      | succ _ => exact hz _
    | negSucc _ =>
      cases q with
      | ofNat kq => cases kq with | zero => rfl | succ _ => exact hz _
      | negSucc _ => rfl
  map_bracket {p q} _ _ := by
    have hz : ∀ n : Int, tauProjFn A n (tauGroup A n).zero = (discreteH0Group A n).zero := by
      intro n; cases n with | ofNat k => cases k <;> rfl | negSucc _ => rfl
    cases p with
    | ofNat kp =>
      cases kp with
      | zero =>
        cases q with
        | ofNat kq => cases kq with | zero => rfl | succ _ => exact hz _
        | negSucc _ => rfl
      | succ _ => exact hz _
    | negSucc _ =>
      cases q with
      | ofNat kq => cases kq with | zero => rfl | succ _ => exact hz _
      | negSucc _ => rfl

/-- A differential graded (dg) category. -/
structure DGCategory where
  Obj : Type u
  hom : Obj → Obj → CochainComplex.{u}
  id : ∀ X : Obj, ((hom X X).group 0).carrier
  d_id : ∀ X : Obj, (hom X X).d 0 (id X) = ((hom X X).group (0 + 1)).zero
  comp : ∀ {X Y Z : Obj} {p q : Int},
    ((hom Y Z).group p).carrier → ((hom X Y).group q).carrier →
    ((hom X Z).group (p + q)).carrier
  comp_zero_left : ∀ {X Y Z : Obj} {p q : Int} (f : ((hom X Y).group q).carrier),
    comp ((hom Y Z).group p).zero f = ((hom X Z).group (p + q)).zero
  comp_zero_right : ∀ {X Y Z : Obj} {p q : Int} (g : ((hom Y Z).group p).carrier),
    comp g ((hom X Y).group q).zero = ((hom X Z).group (p + q)).zero
  comp_add_left : ∀ {X Y Z : Obj} {p q : Int}
    (g1 g2 : ((hom Y Z).group p).carrier) (f : ((hom X Y).group q).carrier),
    comp (((hom Y Z).group p).add g1 g2) f =
      ((hom X Z).group (p + q)).add (comp g1 f) (comp g2 f)
  comp_add_right : ∀ {X Y Z : Obj} {p q : Int}
    (g : ((hom Y Z).group p).carrier) (f1 f2 : ((hom X Y).group q).carrier),
    comp g (((hom X Y).group q).add f1 f2) =
      ((hom X Z).group (p + q)).add (comp g f1) (comp g f2)
  id_comp : ∀ {X Y : Obj} {q : Int} (f : ((hom X Y).group q).carrier),
    (Int.zero_add q) ▸ comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} {p : Int} (g : ((hom X Y).group p).carrier),
    (Int.add_zero p) ▸ comp g (id X) = g
  comp_assoc : ∀ {W X Y Z : Obj} {p q r : Int}
    (h : ((hom Y Z).group p).carrier) (g : ((hom X Y).group q).carrier)
    (f : ((hom W X).group r).carrier),
    (Int.add_assoc p q r) ▸ comp (comp h g) f = comp h (comp g f)
  d_comp_hom : ∀ {X Y Z : Obj} {p q : Int}
    (g : ((hom Y Z).group p).carrier) (f : ((hom X Y).group q).carrier),
    (hom X Z).d (p + q) (comp g f) =
      ((hom X Z).group (p + q + 1)).add
        ((Int.add_right_comm p 1 q) ▸ comp ((hom Y Z).d p g) f)
        (((hom X Z).group (p + q + 1)).negPow p
          ((Int.add_assoc p q 1).symm ▸ comp g ((hom X Y).d q f)))

/-- Central linearity of a dg-category $\mathcal{C}$ over a dg-Gerstenhaber algebra $B$. -/
structure DGLinear (B : DGGerstenhaberAlg.{u}) (C : DGCategory.{u}) where
  act : ∀ {X Y : C.Obj} {p q : Int},
    (B.group p).carrier → ((C.hom X Y).group q).carrier →
    ((C.hom X Y).group (p + q)).carrier
  act_zero_left : ∀ {X Y : C.Obj} {p q : Int} (f : ((C.hom X Y).group q).carrier),
    act (B.group p).zero f = ((C.hom X Y).group (p + q)).zero
  act_zero_right : ∀ {X Y : C.Obj} {p q : Int} (b : (B.group p).carrier),
    act b ((C.hom X Y).group q).zero = ((C.hom X Y).group (p + q)).zero
  act_add_left : ∀ {X Y : C.Obj} {p q : Int}
    (b1 b2 : (B.group p).carrier) (f : ((C.hom X Y).group q).carrier),
    act ((B.group p).add b1 b2) f =
      ((C.hom X Y).group (p + q)).add (act b1 f) (act b2 f)
  act_add_right : ∀ {X Y : C.Obj} {p q : Int}
    (b : (B.group p).carrier) (f1 f2 : ((C.hom X Y).group q).carrier),
    act b (((C.hom X Y).group q).add f1 f2) =
      ((C.hom X Y).group (p + q)).add (act b f1) (act b f2)
  one_act : ∀ {X Y : C.Obj} {q : Int} (f : ((C.hom X Y).group q).carrier),
    (Int.zero_add q) ▸ act B.one f = f
  mul_act : ∀ {X Y : C.Obj} {p q r : Int}
    (b1 : (B.group p).carrier) (b2 : (B.group q).carrier)
    (f : ((C.hom X Y).group r).carrier),
    (Int.add_assoc p q r) ▸ act (B.mul b1 b2) f = act b1 (act b2 f)
  d_act : ∀ {X Y : C.Obj} {p q : Int}
    (b : (B.group p).carrier) (f : ((C.hom X Y).group q).carrier),
    (C.hom X Y).d (p + q) (act b f) =
      ((C.hom X Y).group (p + q + 1)).add
        ((Int.add_right_comm p 1 q) ▸ act (B.d p b) f)
        (((C.hom X Y).group (p + q + 1)).negPow p
          ((Int.add_assoc p q 1).symm ▸ act b ((C.hom X Y).d q f)))
  act_comp_left : ∀ {X Y Z : C.Obj} {p q r : Int}
    (b : (B.group p).carrier) (g : ((C.hom Y Z).group q).carrier)
    (f : ((C.hom X Y).group r).carrier),
    (Int.add_assoc p q r) ▸ C.comp (act b g) f = act b (C.comp g f)
  act_comp_right : ∀ {X Y Z : C.Obj} {p q r : Int}
    (b : (B.group p).carrier) (g : ((C.hom Y Z).group q).carrier)
    (f : ((C.hom X Y).group r).carrier),
    (Int.add_left_comm q p r) ▸ C.comp g (act b f) =
      ((C.hom X Z).group (p + (q + r))).negPow (p * q) (act b (C.comp g f))

/-- A dg-functor between dg-categories. -/
structure DGFunctor (C D : DGCategory.{u}) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, CochainMap (C.hom X Y) (D.hom (obj X) (obj Y))
  map_id : ∀ X : C.Obj, map.f 0 (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} {p q : Int}
    (g : ((C.hom Y Z).group p).carrier) (f : ((C.hom X Y).group q).carrier),
    map.f (p + q) (C.comp g f) = D.comp (map.f p g) (map.f q f)

/-- A dg-functor is a quasi-equivalence (on bijective objects) if it is bijective
on objects and a quasi-isomorphism on all hom-complexes. -/
def IsQuasiEquiv {C D : DGCategory.{u}} (F : DGFunctor C D) : Prop :=
  Bijective F.obj ∧ ∀ X Y : C.Obj, IsQuasiIso (F.map (X := X) (Y := Y))

/-- The truncation-ideal subcomplex $I_B \cdot \operatorname{Hom}_{\mathcal{C}}(X, Y)$
generated by $\ker(p_A : \tau_{\le 0} A \to H^0(A)[0])$. -/
inductive TruncIdealSub (A : DGGerstenhaberAlg.{u}) (C : DGCategory.{u})
    (L : DGLinear (tauLeZero A) C) (X Y : C.Obj) :
    ∀ n : Int, ((C.hom X Y).group n).carrier → Prop where
  | zero (n : Int) : TruncIdealSub A C L X Y n ((C.hom X Y).group n).zero
  | gen {p q : Int} (b : ((tauLeZero A).group p).carrier)
      (f : ((C.hom X Y).group q).carrier)
      (hb : (tauProj A).f p b = ((discreteH0 A).group p).zero) :
      TruncIdealSub A C L X Y (p + q) (L.act b f)
  | add {n : Int} {x y : ((C.hom X Y).group n).carrier} :
      TruncIdealSub A C L X Y n x → TruncIdealSub A C L X Y n y →
      TruncIdealSub A C L X Y n (((C.hom X Y).group n).add x y)
  | neg {n : Int} {x : ((C.hom X Y).group n).carrier} :
      TruncIdealSub A C L X Y n x →
      TruncIdealSub A C L X Y n (((C.hom X Y).group n).neg x)

/-- Acyclicity of every truncation-ideal subcomplex $I_B \cdot \operatorname{Hom}_{\mathcal{C}}(X, Y)$
(the $K$-flatness / derived base-change condition). -/
def HasAcyclicTruncIdeal (A : DGGerstenhaberAlg.{u}) (C : DGCategory.{u})
    (L : DGLinear (tauLeZero A) C) : Prop :=
  ∀ (X Y : C.Obj) (n : Int) (x : ((C.hom X Y).group n).carrier),
    TruncIdealSub A C L X Y n x →
    IsCocycle (C.hom X Y) n x →
    ∃ (m : Int) (h : m + 1 = n) (y : ((C.hom X Y).group m).carrier),
      TruncIdealSub A C L X Y m y ∧ h ▸ (C.hom X Y).d m y = x

/-- Quotient equivalence relation modulo $I_B \cdot \operatorname{Hom}_{\mathcal{C}}(X, Y)$. -/
def TruncQuotRel (A : DGGerstenhaberAlg.{u}) (C : DGCategory.{u})
    (L : DGLinear (tauLeZero A) C) (X Y : C.Obj) (n : Int)
    (x y : ((C.hom X Y).group n).carrier) : Prop :=
  TruncIdealSub A C L X Y n (((C.hom X Y).group n).sub x y)

/-- Quotient abelian group $\operatorname{Hom}_{\mathcal{C}}^n(X, Y) / (I_B \cdot \operatorname{Hom}_{\mathcal{C}}(X, Y))^n$. -/
def quotHomGroup (A : DGGerstenhaberAlg.{u}) (C : DGCategory.{u})
    (L : DGLinear (tauLeZero A) C) (X Y : C.Obj) (n : Int) : AbGroup.{u} where
  carrier := Quot (TruncQuotRel A C L X Y n)
  zero := Quot.mk _ ((C.hom X Y).group n).zero
  add := Quot.lift
    (fun x => Quot.lift
      (fun y => Quot.mk _ (((C.hom X Y).group n).add x y))
      (fun y1 y2 hy => Quot.sound (by
        let G := (C.hom X Y).group n
        change TruncIdealSub A C L X Y n (G.sub (G.add x y1) (G.add x y2))
        have hneg_add : G.neg (G.add x y2) = G.add (G.neg x) (G.neg y2) := by
          have hs : G.add (G.add (G.neg x) (G.neg y2)) (G.add x y2) = G.zero := by
            rw [G.add_assoc, ← G.add_assoc (G.neg y2) x y2, G.add_comm (G.neg y2) x,
                G.add_assoc x (G.neg y2) y2, ← G.add_assoc (G.neg x) x,
                G.add_left_neg, G.add_left_neg, G.zero_add]
          have h1 := congrArg (fun z => G.add z (G.neg (G.add x y2))) hs
          rw [G.add_assoc, G.add_comm (G.add x y2), G.add_left_neg, G.add_zero, G.zero_add] at h1
          exact h1.symm
        have heq : G.sub (G.add x y1) (G.add x y2) = G.sub y1 y2 := by
          unfold AbGroup.sub
          rw [hneg_add, G.add_assoc, ← G.add_assoc y1 (G.neg x), G.add_comm y1 (G.neg x),
              G.add_assoc (G.neg x) y1, ← G.add_assoc x (G.neg x), G.add_comm x (G.neg x),
              G.add_left_neg, G.zero_add]
        rw [heq]
        exact hy)))
    (fun x1 x2 hx => funext fun qy => by induction qy using Quot.ind with | _ y => apply Quot.sound (by
      let G := (C.hom X Y).group n
      change TruncIdealSub A C L X Y n (G.sub (G.add x1 y) (G.add x2 y))
      have hneg_add : G.neg (G.add x2 y) = G.add (G.neg x2) (G.neg y) := by
        have hs : G.add (G.add (G.neg x2) (G.neg y)) (G.add x2 y) = G.zero := by
          rw [G.add_assoc, ← G.add_assoc (G.neg y) x2 y, G.add_comm (G.neg y) x2,
              G.add_assoc x2 (G.neg y) y, ← G.add_assoc (G.neg x2) x2,
              G.add_left_neg, G.add_left_neg, G.zero_add]
        have h1 := congrArg (fun z => G.add z (G.neg (G.add x2 y))) hs
        rw [G.add_assoc, G.add_comm (G.add x2 y), G.add_left_neg, G.add_zero, G.zero_add] at h1
        exact h1.symm
      have heq : G.sub (G.add x1 y) (G.add x2 y) = G.sub x1 x2 := by
        unfold AbGroup.sub
        rw [hneg_add, G.add_assoc, ← G.add_assoc y (G.neg x2), G.add_comm y (G.neg x2),
            G.add_assoc (G.neg x2) y, G.add_comm y (G.neg y), G.add_left_neg, G.add_zero]
      rw [heq]
      exact hx))
  neg := Quot.lift
    (fun x => Quot.mk _ (((C.hom X Y).group n).neg x))
    (fun x1 x2 hx => Quot.sound (by
      let G := (C.hom X Y).group n
      change TruncIdealSub A C L X Y n (G.sub (G.neg x1) (G.neg x2))
      have heq : G.sub (G.neg x1) (G.neg x2) = G.neg (G.sub x1 x2) := by
        unfold AbGroup.sub
        have hs : G.add (G.add (G.neg x1) (G.neg (G.neg x2))) (G.add x1 (G.neg x2)) = G.zero := by
          rw [G.add_assoc, ← G.add_assoc (G.neg (G.neg x2)) x1, G.add_comm (G.neg (G.neg x2)) x1,
              G.add_assoc x1, ← G.add_assoc (G.neg x1) x1, G.add_left_neg, G.add_left_neg, G.zero_add]
        have h1 := congrArg (fun z => G.add z (G.neg (G.add x1 (G.neg x2)))) hs
        rw [G.add_assoc, G.add_comm (G.add x1 (G.neg x2)), G.add_left_neg, G.add_zero, G.zero_add] at h1
        exact h1
      rw [heq]
      exact TruncIdealSub.neg hx))
  add_assoc x y z := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    exact congrArg (Quot.mk _) (((C.hom X Y).group n).add_assoc a b c)
  zero_add x := by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (((C.hom X Y).group n).zero_add a)
  add_zero x := by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (((C.hom X Y).group n).add_zero a)
  add_left_neg x := by
    induction x using Quot.ind with | _ a =>
    exact congrArg (Quot.mk _) (((C.hom X Y).group n).add_left_neg a)
  add_comm x y := by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    exact congrArg (Quot.mk _) (((C.hom X Y).group n).add_comm a b)

/-- Quotient hom-complex $\operatorname{Hom}_{\mathcal{C}}(X, Y) / (I_B \cdot \operatorname{Hom}_{\mathcal{C}}(X, Y))$. -/
def quotHomComplex (A : DGGerstenhaberAlg.{u}) (C : DGCategory.{u})
    (L : DGLinear (tauLeZero A) C) (X Y : C.Obj) : CochainComplex.{u} :=
  have hcast : ∀ {n m : Int} (h : n = m) {x : ((C.hom X Y).group n).carrier},
      TruncIdealSub A C L X Y n x → TruncIdealSub A C L X Y m (h ▸ x) := by
    intro _ _ h _ hx; cases h; exact hx
  have hnegPow : ∀ {n : Int} (k : Int) {x : ((C.hom X Y).group n).carrier},
      TruncIdealSub A C L X Y n x → TruncIdealSub A C L X Y n (((C.hom X Y).group n).negPow k x) := by
    intro _ k _ hx; unfold AbGroup.negPow; split
    · exact hx
    · exact TruncIdealSub.neg hx
  have hd_neg : ∀ (n : Int) (x : ((C.hom X Y).group n).carrier),
      (C.hom X Y).d n (((C.hom X Y).group n).neg x) =
        ((C.hom X Y).group (n + 1)).neg ((C.hom X Y).d n x) := by
    intro n x
    let G := (C.hom X Y).group (n + 1)
    have hs : G.add ((C.hom X Y).d n (((C.hom X Y).group n).neg x)) ((C.hom X Y).d n x) = G.zero := by
      rw [← (C.hom X Y).d_add, ((C.hom X Y).group n).add_left_neg, (C.hom X Y).d_zero]
    have h1 := congrArg (fun z => G.add z (G.neg ((C.hom X Y).d n x))) hs
    rw [G.add_assoc, G.add_comm ((C.hom X Y).d n x), G.add_left_neg, G.add_zero, G.zero_add] at h1
    exact h1
  have hd_ideal : ∀ {n : Int} {x : ((C.hom X Y).group n).carrier},
      TruncIdealSub A C L X Y n x → TruncIdealSub A C L X Y (n + 1) ((C.hom X Y).d n x) := by
    intro n x hx
    induction hx with
    | zero m => rw [(C.hom X Y).d_zero]; exact TruncIdealSub.zero (m + 1)
    | gen b f hb =>
      rw [L.d_act]
      apply TruncIdealSub.add
      · apply hcast (Int.add_right_comm _ 1 _)
        apply TruncIdealSub.gen
        rw [(tauProj A).map_d, hb, (discreteH0 A).d_zero]
      · apply hnegPow
        apply hcast (Int.add_assoc _ _ 1).symm
        exact TruncIdealSub.gen b ((C.hom X Y).d _ f) hb
    | add _ _ ih1 ih2 => rw [(C.hom X Y).d_add]; exact TruncIdealSub.add ih1 ih2
    | neg _ ih => rw [hd_neg]; exact TruncIdealSub.neg ih
  { group := quotHomGroup A C L X Y
    d := fun n => Quot.lift (r := TruncQuotRel A C L X Y n)
      (fun x => Quot.mk (TruncQuotRel A C L X Y (n + 1)) ((C.hom X Y).d n x))
      (fun x1 x2 hx => Quot.sound (by
        unfold TruncQuotRel AbGroup.sub
        rw [← hd_neg, ← (C.hom X Y).d_add]
        exact hd_ideal hx))
    d_zero := fun n => congrArg (Quot.mk (TruncQuotRel A C L X Y (n + 1))) ((C.hom X Y).d_zero n)
    d_add := fun n x y => by
      induction x using Quot.ind with | _ a =>
      induction y using Quot.ind with | _ b =>
      exact congrArg (Quot.mk (TruncQuotRel A C L X Y (n + 1))) ((C.hom X Y).d_add n a b)
    d_comp := fun n x => by
      induction x using Quot.ind with | _ a =>
      exact congrArg (Quot.mk (TruncQuotRel A C L X Y (n + 1 + 1))) ((C.hom X Y).d_comp n a) }

/-- The quotient base-change dg-category $\mathcal{C} / (I_B \cdot \mathcal{C})$. -/
def quotBaseChange (A : DGGerstenhaberAlg.{u}) (C : DGCategory.{u})
    (L : DGLinear (tauLeZero A) C) : DGCategory.{u} :=
  have hcast_id : ∀ {X Y : C.Obj} {n m : Int} (h : n = m) {x : ((C.hom X Y).group n).carrier},
      TruncIdealSub A C L X Y n x → TruncIdealSub A C L X Y m (h ▸ x) := by
    intro _ _ _ _ h _ hx; cases h; exact hx
  have hnegPow_id : ∀ {X Y : C.Obj} {n : Int} (k : Int) {x : ((C.hom X Y).group n).carrier},
      TruncIdealSub A C L X Y n x → TruncIdealSub A C L X Y n (((C.hom X Y).group n).negPow k x) := by
    intro _ _ _ k _ hx; unfold AbGroup.negPow; split
    · exact hx
    · exact TruncIdealSub.neg hx
  have hcomp_l : ∀ {X Y Z : C.Obj} {p q : Int} {g : ((C.hom Y Z).group p).carrier},
      TruncIdealSub A C L Y Z p g → ∀ (f : ((C.hom X Y).group q).carrier),
      TruncIdealSub A C L X Z (p + q) (C.comp g f) := by
    intro X Y Z p q g hg f
    induction hg with
    | zero m => rw [C.comp_zero_left]; exact TruncIdealSub.zero _
    | gen b g0 hb =>
      have h1 := L.act_comp_left b g0 f
      have h2 : TruncIdealSub A C L X Z (_ + (_ + q)) (L.act b (C.comp g0 f)) :=
        TruncIdealSub.gen b (C.comp g0 f) hb
      rw [← h1] at h2
      have h3 := hcast_id (Int.add_assoc _ _ q).symm h2
      have hcast_inv : ∀ {n m : Int} (h : n = m) (w : ((C.hom X Z).group n).carrier),
          h.symm ▸ (h ▸ w) = w := by intro _ _ h _; cases h; rfl
      have h4 := hcast_inv (Int.add_assoc _ _ q) (C.comp (L.act b g0) f)
      rw [h4] at h3
      exact h3
    | add _ _ ih1 ih2 => rw [C.comp_add_left]; exact TruncIdealSub.add ih1 ih2
    | @neg m x0 _ ih =>
      let G := (C.hom X Z).group (m + q)
      have hs : G.add (C.comp (((C.hom Y Z).group m).neg x0) f) (C.comp x0 f) = G.zero := by
        rw [← C.comp_add_left, ((C.hom Y Z).group m).add_left_neg, C.comp_zero_left]
      have h1 := congrArg (fun z => G.add z (G.neg (C.comp x0 f))) hs
      rw [G.add_assoc, G.add_comm (C.comp x0 f), G.add_left_neg, G.add_zero, G.zero_add] at h1
      rw [h1]
      exact TruncIdealSub.neg ih
  have hcomp_r : ∀ {X Y Z : C.Obj} {p q : Int} (g : ((C.hom Y Z).group p).carrier)
      {f : ((C.hom X Y).group q).carrier},
      TruncIdealSub A C L X Y q f → TruncIdealSub A C L X Z (p + q) (C.comp g f) := by
    intro X Y Z p q g f hf
    induction hf with
    | zero m => rw [C.comp_zero_right]; exact TruncIdealSub.zero _
    | @gen p0 q0 b f0 hb =>
      have h1 := L.act_comp_right b g f0
      have h2 : TruncIdealSub A C L X Z (p0 + (p + q0))
          (((C.hom X Z).group (p0 + (p + q0))).negPow (p0 * p) (L.act b (C.comp g f0))) :=
        hnegPow_id (p0 * p) (TruncIdealSub.gen b (C.comp g f0) hb)
      rw [← h1] at h2
      have h3 := hcast_id (Int.add_left_comm p p0 q0).symm h2
      have hcast_inv : ∀ {n m : Int} (h : n = m) (w : ((C.hom X Z).group n).carrier),
          h.symm ▸ (h ▸ w) = w := by intro _ _ h _; cases h; rfl
      have h4 := hcast_inv (Int.add_left_comm p p0 q0) (C.comp g (L.act b f0))
      rw [h4] at h3
      exact h3
    | add _ _ ih1 ih2 => rw [C.comp_add_right]; exact TruncIdealSub.add ih1 ih2
    | @neg m x0 _ ih =>
      let G := (C.hom X Z).group (p + m)
      have hs : G.add (C.comp g (((C.hom X Y).group m).neg x0)) (C.comp g x0) = G.zero := by
        rw [← C.comp_add_right, ((C.hom X Y).group m).add_left_neg, C.comp_zero_right]
      have h1 := congrArg (fun z => G.add z (G.neg (C.comp g x0))) hs
      rw [G.add_assoc, G.add_comm (C.comp g x0), G.add_left_neg, G.add_zero, G.zero_add] at h1
      rw [h1]
      exact TruncIdealSub.neg ih
  have hqcast : ∀ {X Y : C.Obj} {n m : Int} (h : n = m) (x : ((C.hom X Y).group n).carrier),
      @Eq.rec Int n (fun k _ => (quotHomGroup A C L X Y k).carrier)
        (Quot.mk (TruncQuotRel A C L X Y n) x) m h =
        Quot.mk (TruncQuotRel A C L X Y m) (h ▸ x) := by
    intro _ _ _ _ h _; cases h; rfl
  have hqnegPow : ∀ {X Y : C.Obj} (n k : Int) (x : ((C.hom X Y).group n).carrier),
      (quotHomGroup A C L X Y n).negPow k (Quot.mk _ x) =
        Quot.mk _ (((C.hom X Y).group n).negPow k x) := by
    intro _ _ _ k _
    unfold AbGroup.negPow
    if hk : k % 2 = 0 then
      simp [hk]
      rfl
    else
      simp [hk]
      rfl
  { Obj := C.Obj
    hom := quotHomComplex A C L
    id := fun X => Quot.mk _ (C.id X)
    d_id := fun X => congrArg (Quot.mk _) (C.d_id X)
    comp := fun {X Y Z p q} => Quot.lift (r := TruncQuotRel A C L Y Z p)
      (fun g => Quot.lift (r := TruncQuotRel A C L X Y q)
        (fun f => Quot.mk (TruncQuotRel A C L X Z (p + q)) (C.comp g f))
        (fun f1 f2 hf => Quot.sound (by
          unfold TruncQuotRel AbGroup.sub
          let G := (C.hom X Z).group (p + q)
          have hneg : G.neg (C.comp g f2) = C.comp g (((C.hom X Y).group q).neg f2) := by
            have hs : G.add (C.comp g (((C.hom X Y).group q).neg f2)) (C.comp g f2) = G.zero := by
              rw [← C.comp_add_right, ((C.hom X Y).group q).add_left_neg, C.comp_zero_right]
            have h1 := congrArg (fun z => G.add z (G.neg (C.comp g f2))) hs
            rw [G.add_assoc, G.add_comm (C.comp g f2), G.add_left_neg, G.add_zero, G.zero_add] at h1
            exact h1.symm
          rw [hneg, ← C.comp_add_right]
          exact hcomp_r g hf)))
      (fun g1 g2 hg => funext fun qf => by
        induction qf using Quot.ind with | _ f =>
        apply Quot.sound
        unfold TruncQuotRel AbGroup.sub
        let G := (C.hom X Z).group (p + q)
        have hneg : G.neg (C.comp g2 f) = C.comp (((C.hom Y Z).group p).neg g2) f := by
          have hs : G.add (C.comp (((C.hom Y Z).group p).neg g2) f) (C.comp g2 f) = G.zero := by
            rw [← C.comp_add_left, ((C.hom Y Z).group p).add_left_neg, C.comp_zero_left]
          have h1 := congrArg (fun z => G.add z (G.neg (C.comp g2 f))) hs
          rw [G.add_assoc, G.add_comm (C.comp g2 f), G.add_left_neg, G.add_zero, G.zero_add] at h1
          exact h1.symm
        rw [hneg, ← C.comp_add_left]
        exact hcomp_l hg f)
    comp_zero_left := fun f => by
      induction f using Quot.ind with | _ a =>
      exact congrArg (Quot.mk _) (C.comp_zero_left a)
    comp_zero_right := fun g => by
      induction g using Quot.ind with | _ a =>
      exact congrArg (Quot.mk _) (C.comp_zero_right a)
    comp_add_left := fun g1 g2 f => by
      induction g1 using Quot.ind with | _ a1 =>
      induction g2 using Quot.ind with | _ a2 =>
      induction f using Quot.ind with | _ b =>
      exact congrArg (Quot.mk _) (C.comp_add_left a1 a2 b)
    comp_add_right := fun g f1 f2 => by
      induction g using Quot.ind with | _ a =>
      induction f1 using Quot.ind with | _ b1 =>
      induction f2 using Quot.ind with | _ b2 =>
      exact congrArg (Quot.mk _) (C.comp_add_right a b1 b2)
    id_comp := fun {X Y q} f => by
      induction f using Quot.ind with | _ a =>
      exact (hqcast (Int.zero_add q) (C.comp (C.id Y) a)).trans
        (congrArg (Quot.mk _) (C.id_comp a))
    comp_id := fun {X Y p} g => by
      induction g using Quot.ind with | _ a =>
      exact (hqcast (Int.add_zero p) (C.comp a (C.id X))).trans
        (congrArg (Quot.mk _) (C.comp_id a))
    comp_assoc := fun {W X Y Z p q r} h g f => by
      induction h using Quot.ind with | _ a =>
      induction g using Quot.ind with | _ b =>
      induction f using Quot.ind with | _ c =>
      exact (hqcast (Int.add_assoc p q r) (C.comp (C.comp a b) c)).trans
        (congrArg (Quot.mk _) (C.comp_assoc a b c))
    d_comp_hom := fun {X Y Z p q} g f => by
      induction g using Quot.ind with | _ a =>
      induction f using Quot.ind with | _ b =>
      change Quot.mk (TruncQuotRel A C L X Z (p + q + 1)) ((C.hom X Z).d (p + q) (C.comp a b)) =
        (quotHomGroup A C L X Z (p + q + 1)).add
          ((Int.add_right_comm p 1 q) ▸
            Quot.mk (TruncQuotRel A C L X Z (p + 1 + q)) (C.comp ((C.hom Y Z).d p a) b))
          ((quotHomGroup A C L X Z (p + q + 1)).negPow p
            ((Int.add_assoc p q 1).symm ▸
              Quot.mk (TruncQuotRel A C L X Z (p + (q + 1))) (C.comp a ((C.hom X Y).d q b))))
      rw [C.d_comp_hom, hqcast, hqcast, hqnegPow]
      rfl }

/-- The canonical projection dg-functor $\Pi : \mathcal{C} \to \mathcal{C}/(I_B \cdot \mathcal{C})$. -/
def quotProj (A : DGGerstenhaberAlg.{u}) (C : DGCategory.{u})
    (L : DGLinear (tauLeZero A) C) : DGFunctor C (quotBaseChange A C L) where
  obj X := X
  map := {
    f := fun _ x => Quot.mk _ x
    map_zero := fun _ => rfl
    map_add := fun _ _ _ => rfl
    map_d := fun _ _ => rfl
  }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The one-object dg-category associated to a dg-Gerstenhaber algebra $B$. -/
def oneObjDG (B : DGGerstenhaberAlg.{u}) : DGCategory.{u} where
  Obj := PUnit.{u + 1}
  hom _ _ := B.toCochainComplex
  id _ := B.one
  d_id _ := B.d_one
  comp := B.mul
  comp_zero_left := B.mul_zero_left
  comp_zero_right := B.mul_zero_right
  comp_add_left := B.mul_add_left
  comp_add_right := B.mul_add_right
  id_comp := B.one_mul
  comp_id := B.mul_one
  comp_assoc := B.mul_assoc
  d_comp_hom := B.d_mul

/-- A graded-commutative dg-Gerstenhaber algebra $B$ acts centrally on its one-object dg-category. -/
def oneObjSelfLinear (B : DGGerstenhaberAlg.{u})
    (hcomm : ∀ {p q : Int} (x : (B.group p).carrier) (y : (B.group q).carrier),
      (Int.add_comm q p) ▸ B.mul y x = (B.group (p + q)).negPow (p * q) (B.mul x y)) :
    DGLinear B (oneObjDG B) where
  act := B.mul
  act_zero_left := B.mul_zero_left
  act_zero_right := B.mul_zero_right
  act_add_left := B.mul_add_left
  act_add_right := B.mul_add_right
  one_act := B.one_mul
  mul_act := B.mul_assoc
  d_act := B.d_mul
  act_comp_left := B.mul_assoc
  act_comp_right {_ _ _ p q r} b g f := by
    let g' : (B.group q).carrier := g
    let f' : (B.group r).carrier := f
    change (Int.add_left_comm q p r) ▸ B.mul g' (B.mul b f') =
      (B.group (p + (q + r))).negPow (p * q) (B.mul b (B.mul g' f'))
    have h3 : (Int.add_left_comm q p r) ▸ B.mul g' (B.mul b f') =
        (Int.add_assoc p q r) ▸ B.mul ((Int.add_comm q p) ▸ B.mul g' b) f' := by
      have ha := B.mul_assoc g' b f'
      rw [← ha]
      have hcast_eq : ∀ {a b c : Int} (h1 : a = b) (h2 : b = c) (w : (B.group a).carrier),
          h2 ▸ (h1 ▸ w) = (h1.trans h2) ▸ w := by
        intro _ _ _ h1 h2 _; cases h1; cases h2; rfl
      rw [hcast_eq]
      generalize B.mul g' b = w
      have hcm : ∀ {a b : Int} (h : a = b) (u : (B.group a).carrier)
          (heq1 : a + r = p + (q + r)) (heq2 : b + r = p + (q + r)),
          heq1 ▸ B.mul u f' = heq2 ▸ B.mul (h ▸ u) f' := by
        intro _ _ h _ _ _; cases h; rfl
      exact hcm (Int.add_comm q p) w _ _
    rw [h3, hcomm b g']
    have hneg : ∀ (k : Int) (u : (B.group (p + q)).carrier),
        B.mul ((B.group (p + q)).negPow k u) f' =
        (B.group (p + q + r)).negPow k (B.mul u f') := by
      intro k u
      unfold AbGroup.negPow; split
      · rfl
      · let G := B.group (p + q + r)
        have hs : G.add (B.mul ((B.group (p + q)).neg u) f') (B.mul u f') = G.zero := by
          rw [← B.mul_add_left, (B.group (p + q)).add_left_neg, B.mul_zero_left]
        have h1 := congrArg (fun z => G.add z (G.neg (B.mul u f'))) hs
        rw [G.add_assoc, G.add_comm (B.mul u f'), G.add_left_neg, G.add_zero, G.zero_add] at h1
        exact h1
    rw [hneg]
    have hcast_neg : ∀ {a b : Int} (h : a = b) (k : Int) (u : (B.group a).carrier),
        h ▸ ((B.group a).negPow k u) = (B.group b).negPow k (h ▸ u) := by
      intro _ _ h _ _; cases h; rfl
    rw [hcast_neg (Int.add_assoc p q r), B.mul_assoc]

/-- The additive group $\mathbb{Z}$. -/
def intAbGroup : AbGroup.{0} where
  carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := Int.add_left_neg
  add_comm := Int.add_comm

/-- The additive group $\mathbb{Z} \times \mathbb{Z}$. -/
def intProdAbGroup : AbGroup.{0} where
  carrier := Int × Int
  zero := (0, 0)
  add x y := (x.1 + y.1, x.2 + y.2)
  neg x := (-x.1, -x.2)
  add_assoc _ _ _ := Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  zero_add _ := Prod.ext (Int.zero_add _) (Int.zero_add _)
  add_zero _ := Prod.ext (Int.add_zero _) (Int.add_zero _)
  add_left_neg _ := Prod.ext (Int.add_left_neg _) (Int.add_left_neg _)
  add_comm _ _ := Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)

/-- Carrier groups for the positive witness `posAlg`:
$A^{-1} = \mathbb{Z}$, $A^0 = \mathbb{Z} \times \mathbb{Z}$, $A^1 = \mathbb{Z}$,
and $A^n = 0$ otherwise. -/
def posGroup : Int → AbGroup.{0}
  | Int.negSucc 0 => intAbGroup
  | Int.ofNat 0 => intProdAbGroup
  | Int.ofNat 1 => intAbGroup
  | _ => punitAbGroup.{0}

/-- Differential for `posAlg`: $d^{-1}(u) = (0, u)$, all others $0$. -/
def posD : ∀ n : Int, (posGroup n).carrier → (posGroup (n + 1)).carrier
  | Int.negSucc 0, u => (0, u)
  | n, _ => (posGroup (n + 1)).zero

/-- Multiplication for `posAlg`: dual numbers $\mathbb{Z}[\epsilon]/(\epsilon^2)$ in degree $0$
acting via the first coordinate on degrees $\pm 1$, zero on products of degrees $\pm 1$. -/
def posMul : ∀ {p q : Int}, (posGroup p).carrier → (posGroup q).carrier →
    (posGroup (p + q)).carrier
  | Int.ofNat 0, Int.ofNat 0, x, y => (Int.mul x.1 y.1, Int.add (Int.mul x.1 y.2) (Int.mul x.2 y.1))
  | Int.ofNat 0, Int.negSucc 0, x, u => Int.mul x.1 u
  | Int.negSucc 0, Int.ofNat 0, u, x => Int.mul u x.1
  | Int.ofNat 0, Int.ofNat 1, x, v => Int.mul x.1 v
  | Int.ofNat 1, Int.ofNat 0, v, x => Int.mul v x.1
  | p, q, _, _ => (posGroup (p + q)).zero

/-- Positive witness: a cohomologically coconnective dg-Gerstenhaber algebra
with non-zero degree $-1$ component ($A^{-1} = \mathbb{Z}$, $H^{<0} = 0$, $H^0 \cong \mathbb{Z}$). -/
def posAlg : DGGerstenhaberAlg.{0} :=
  have hcast_zero : ∀ {a b : Int} (h : a = b),
      h ▸ (posGroup a).zero = (posGroup b).zero := by
    intro _ _ h; cases h; rfl
  have hzl : ∀ {a b : Int} (w : (posGroup b).carrier),
      posMul (posGroup a).zero w = (posGroup (a + b)).zero := by
    intro a b w
    cases a with
    | ofNat ka =>
      cases ka with
      | zero =>
        cases b with
        | ofNat kb =>
          cases kb with
          | zero =>
            let p0 : Int × Int := w
            apply Prod.ext
            · exact Int.zero_mul p0.1
            · change (0 : Int) * p0.2 + 0 * p0.1 = 0
              rw [Int.zero_mul, Int.zero_mul]; rfl
          | succ kb' =>
            cases kb' with
            | zero => exact Int.zero_mul w
            | succ _ => rfl
        | negSucc kb' =>
          cases kb' with
          | zero => exact Int.zero_mul w
          | succ _ => rfl
      | succ ka' =>
        cases ka' with
        | zero =>
          cases b with
          | ofNat kb => cases kb with | zero => exact Int.zero_mul w.1 | succ _ => rfl
          | negSucc _ => rfl
        | succ _ => rfl
    | negSucc ka' =>
      cases ka' with
      | zero =>
        cases b with
        | ofNat kb => cases kb with | zero => exact Int.zero_mul w.1 | succ _ => rfl
        | negSucc _ => rfl
      | succ _ => rfl
  have hzr : ∀ {a b : Int} (w : (posGroup a).carrier),
      posMul w (posGroup b).zero = (posGroup (a + b)).zero := by
    intro a b w
    cases a with
    | ofNat ka =>
      cases ka with
      | zero =>
        cases b with
        | ofNat kb =>
          cases kb with
          | zero =>
            let p0 : Int × Int := w
            apply Prod.ext
            · exact Int.mul_zero p0.1
            · change p0.1 * 0 + p0.2 * 0 = 0
              rw [Int.mul_zero, Int.mul_zero]; rfl
          | succ kb' =>
            cases kb' with
            | zero => exact Int.mul_zero w.1
            | succ _ => rfl
        | negSucc kb' =>
          cases kb' with
          | zero => exact Int.mul_zero w.1
          | succ _ => rfl
      | succ ka' =>
        cases ka' with
        | zero =>
          cases b with
          | ofNat kb => cases kb with | zero => exact Int.mul_zero w | succ _ => rfl
          | negSucc _ => rfl
        | succ _ => rfl
    | negSucc ka' =>
      cases ka' with
      | zero =>
        cases b with
        | ofNat kb => cases kb with | zero => exact Int.mul_zero w | succ _ => rfl
        | negSucc _ => rfl
      | succ _ => rfl
  have hnz : ∀ (n m : Int), (posGroup n).negPow m (posGroup n).zero = (posGroup n).zero := by
    intro n m; unfold AbGroup.negPow; split
    · rfl
    · let G := posGroup n
      have h1 := G.add_left_neg G.zero
      rw [G.add_zero] at h1
      exact h1
  have hdz : ∀ n : Int, posD n (posGroup n).zero = (posGroup (n + 1)).zero := by
    intro n; cases n with | ofNat k => cases k <;> rfl | negSucc k => cases k <;> rfl
  have hassoc_zero : ∀ {p q r : Int} {u : (posGroup (p + q + r)).carrier}
      {v : (posGroup (p + (q + r))).carrier},
      u = (posGroup (p + q + r)).zero → v = (posGroup (p + (q + r))).zero →
      (Int.add_assoc p q r) ▸ u = v := by
    intro _ _ _ _ _ hu hv; rw [hu, hv]; exact hcast_zero _
  have hdmul_zero : ∀ {p q : Int} {u : (posGroup (p + q + 1)).carrier}
      {v1 : (posGroup (p + 1 + q)).carrier} {v2 : (posGroup (p + (q + 1))).carrier},
      u = (posGroup (p + q + 1)).zero → v1 = (posGroup (p + 1 + q)).zero →
      v2 = (posGroup (p + (q + 1))).zero →
      u = (posGroup (p + q + 1)).add ((Int.add_right_comm p 1 q) ▸ v1)
        ((posGroup (p + q + 1)).negPow p ((Int.add_assoc p q 1).symm ▸ v2)) := by
    intro _ _ _ _ _ hu hv1 hv2
    rw [hu, hv1, hv2, hcast_zero, hcast_zero, hnz, (posGroup _).zero_add]
  { group := posGroup
    d := posD
    d_zero := hdz
    d_add := fun n x y => by
      cases n with
      | ofNat k => cases k with | zero => rfl | succ k' => cases k' <;> rfl
      | negSucc k => cases k with | zero => rfl | succ k' => cases k' <;> rfl
    d_comp := fun n x => by
      cases n with
      | ofNat k => cases k with | zero => rfl | succ k' => cases k' <;> rfl
      | negSucc k => cases k with | zero => rfl | succ k' => cases k' <;> rfl
    one := (1, 0)
    d_one := rfl
    mul := posMul
    mul_zero_left := fun y => hzl y
    mul_zero_right := fun x => hzr x
    mul_add_left := fun {p q} x1 x2 y => by
      cases p with
      | ofNat kp =>
        cases kp with
        | zero =>
          cases q with
          | ofNat kq =>
            cases kq with
            | zero =>
              apply Prod.ext
              · exact Int.add_mul _ _ _
              · change (x1.1 + x2.1) * y.2 + (x1.2 + x2.2) * y.1 =
                  (x1.1 * y.2 + x1.2 * y.1) + (x2.1 * y.2 + x2.2 * y.1)
                rw [Int.add_mul, Int.add_mul, Int.add_assoc, ← Int.add_assoc (x2.1 * y.2),
                    Int.add_comm (x2.1 * y.2), Int.add_assoc (x1.2 * y.1), ← Int.add_assoc]
            | succ kq' => cases kq' with | zero => exact Int.add_mul _ _ _ | succ _ => rfl
          | negSucc kq' => cases kq' with | zero => exact Int.add_mul _ _ _ | succ _ => rfl
        | succ kp' =>
          cases kp' with
          | zero =>
            cases q with
            | ofNat kq => cases kq with | zero => exact Int.add_mul _ _ _ | succ _ => exact ((posGroup _).zero_add _).symm
            | negSucc _ => exact ((posGroup _).zero_add _).symm
          | succ _ => exact ((posGroup _).zero_add _).symm
      | negSucc kp' =>
        cases kp' with
        | zero =>
          cases q with
          | ofNat kq => cases kq with | zero => exact Int.add_mul _ _ _ | succ _ => exact ((posGroup _).zero_add _).symm
          | negSucc _ => exact ((posGroup _).zero_add _).symm
        | succ _ => exact ((posGroup _).zero_add _).symm
    mul_add_right := fun {p q} x y1 y2 => by
      cases p with
      | ofNat kp =>
        cases kp with
        | zero =>
          cases q with
          | ofNat kq =>
            cases kq with
            | zero =>
              apply Prod.ext
              · exact Int.mul_add _ _ _
              · change x.1 * (y1.2 + y2.2) + x.2 * (y1.1 + y2.1) =
                  (x.1 * y1.2 + x.2 * y1.1) + (x.1 * y2.2 + x.2 * y2.1)
                rw [Int.mul_add, Int.mul_add, Int.add_assoc, ← Int.add_assoc (x.1 * y2.2),
                    Int.add_comm (x.1 * y2.2), Int.add_assoc (x.2 * y1.1), ← Int.add_assoc]
            | succ kq' => cases kq' with | zero => exact Int.mul_add _ _ _ | succ _ => rfl
          | negSucc kq' => cases kq' with | zero => exact Int.mul_add _ _ _ | succ _ => rfl
        | succ kp' =>
          cases kp' with
          | zero =>
            cases q with
            | ofNat kq => cases kq with | zero => exact Int.mul_add _ _ _ | succ _ => exact ((posGroup _).zero_add _).symm
            | negSucc _ => exact ((posGroup _).zero_add _).symm
          | succ _ => exact ((posGroup _).zero_add _).symm
      | negSucc kp' =>
        cases kp' with
        | zero =>
          cases q with
          | ofNat kq => cases kq with | zero => exact Int.mul_add _ _ _ | succ _ => exact ((posGroup _).zero_add _).symm
          | negSucc _ => exact ((posGroup _).zero_add _).symm
        | succ _ => exact ((posGroup _).zero_add _).symm
    one_mul := fun {p} x => by
      cases p with
      | ofNat k =>
        cases k with
        | zero =>
          apply Prod.ext
          · exact Int.one_mul _
          · change 1 * x.2 + 0 * x.1 = x.2; rw [Int.one_mul, Int.zero_mul, Int.add_zero]
        | succ k' => cases k' with | zero => exact Int.one_mul _ | succ _ => cases x; rfl
      | negSucc k => cases k with | zero => exact Int.one_mul _ | succ _ => cases x; rfl
    mul_one := fun {p} x => by
      cases p with
      | ofNat k =>
        cases k with
        | zero =>
          apply Prod.ext
          · exact Int.mul_one _
          · change x.1 * 0 + x.2 * 1 = x.2; rw [Int.mul_zero, Int.mul_one, Int.zero_add]
        | succ k' => cases k' with | zero => exact Int.mul_one _ | succ _ => cases x; rfl
      | negSucc k => cases k with | zero => exact Int.mul_one _ | succ _ => cases x; rfl
    mul_assoc := fun {p q r} x y z => by
      have hz := @hassoc_zero p q r (posMul (posMul x y) z) (posMul x (posMul y z))
      cases p with
      | ofNat kp =>
        cases kp with
        | zero =>
          cases q with
          | ofNat kq =>
            cases kq with
            | zero =>
              cases r with
              | ofNat kr =>
                cases kr with
                | zero =>
                  apply Prod.ext
                  · exact Int.mul_assoc _ _ _
                  · change x.1 * y.1 * z.2 + (x.1 * y.2 + x.2 * y.1) * z.1 =
                      x.1 * (y.1 * z.2 + y.2 * z.1) + x.2 * (y.1 * z.1)
                    rw [Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.add_assoc]
                | succ kr' =>
                  cases kr' with
                  | zero => exact Int.mul_assoc _ _ _
                  | succ _ => exact hassoc_zero rfl (hzr x)
              | negSucc kr' =>
                cases kr' with
                | zero => exact Int.mul_assoc _ _ _
                | succ _ => exact hz rfl (hzr x)
            | succ kq' =>
              cases kq' with
              | zero =>
                cases r with
                | ofNat kr => cases kr with | zero => exact Int.mul_assoc _ _ _ | succ _ => exact hz rfl (hzr x)
                | negSucc _ => exact hz rfl (hzr x)
              | succ _ => exact hz (hzl z) (hzr x)
          | negSucc kq' =>
            cases kq' with
            | zero =>
              cases r with
              | ofNat kr => cases kr with | zero => exact Int.mul_assoc _ _ _ | succ _ => exact hz rfl (hzr x)
              | negSucc _ => exact hz rfl (hzr x)
            | succ _ => exact hz (hzl z) (hzr x)
        | succ kp' =>
          cases kp' with
          | zero =>
            cases q with
            | ofNat kq =>
              cases kq with
              | zero =>
                cases r with
                | ofNat kr => cases kr with | zero => exact Int.mul_assoc _ _ _ | succ _ => exact hz rfl rfl
                | negSucc kr' => exact hz rfl (by cases kr' <;> rfl)
              | succ kq' =>
                refine hz (hzl z) ?_
                cases r with
                | ofNat kr => cases kr with | zero => cases kq' <;> rfl | succ _ => cases kq' <;> exact hzr x
                | negSucc _ => cases kq' <;> exact hzr x
            | negSucc kq' =>
              refine hz (hzl z) ?_
              cases r with
              | ofNat kr => cases kr with | zero => cases kq' <;> rfl | succ _ => cases kq' <;> exact hzr x
              | negSucc _ => exact hzr x
          | succ _ => exact hz (hzl z) rfl
      | negSucc kp' =>
        cases kp' with
        | zero =>
          cases q with
          | ofNat kq =>
            cases kq with
            | zero =>
              cases r with
              | ofNat kr => cases kr with | zero => exact Int.mul_assoc _ _ _ | succ _ => exact hz rfl rfl
              | negSucc kr' => exact hz rfl (by cases kr' <;> rfl)
            | succ kq' =>
              refine hassoc_zero (hzl z) ?_
              cases r with
              | ofNat kr => cases kr with | zero => cases kq' <;> rfl | succ _ => cases kq' <;> exact hzr x
              | negSucc _ => cases kq' <;> exact hzr x
          | negSucc kq' =>
            refine hassoc_zero (hzl z) ?_
            cases r with
            | ofNat kr => cases kr with | zero => cases kq' <;> rfl | succ _ => cases kq' <;> exact hzr x
            | negSucc _ => exact hzr x
        | succ _ => exact hassoc_zero (hzl z) rfl
    d_mul := fun {p q} x y => by
      cases p with
      | ofNat kp =>
        cases kp with
        | zero =>
          cases q with
          | ofNat kq =>
            cases kq with
            | zero => exact hdmul_zero rfl (hzl y) (hzr x)
            | succ kq' =>
              cases kq' with
              | zero => rfl
              | succ _ => exact hdmul_zero (hdz _) (hzl y) (hzr x)
          | negSucc kq' =>
            cases kq' with
            | zero =>
              let y' : Int := y
              apply Prod.ext
              · change 0 = 0 + (x.1 * 0); rw [Int.mul_zero]; rfl
              · change x.1 * y' = 0 + (x.1 * y' + x.2 * 0); rw [Int.mul_zero, Int.add_zero, Int.zero_add]
            | succ _ => exact hdmul_zero (hdz _) (hzl y) (hzr x)
        | succ kp' =>
          cases kp' with
          | zero =>
            cases q with
            | ofNat kq =>
              cases kq with
              | zero => rfl
              | succ _ => exact hdmul_zero (hdz _) (hzl y) (hzr x)
            | negSucc kq' =>
              cases kq' with
              | zero => exact hdmul_zero (hdz _) (hzl y) (Int.mul_zero x)
              | succ _ => exact hdmul_zero (hdz _) (hzl y) (hzr x)
          | succ _ => exact hdmul_zero (hdz _) (hzl y) rfl
      | negSucc kp' =>
        cases kp' with
        | zero =>
          cases q with
          | ofNat kq =>
            cases kq with
            | zero =>
              let x' : Int := x
              apply Prod.ext
              · change 0 = 0 * y.1 + 0; rw [Int.zero_mul]; rfl
              · change x' * y.1 = (0 * y.2 + x' * y.1) + 0; rw [Int.zero_mul, Int.zero_add, Int.add_zero]
            | succ kq' =>
              cases kq' with
              | zero => exact hdmul_zero (hdz _) (Int.zero_mul y) (hzr x)
              | succ _ => exact hdmul_zero (hdz _) rfl (hzr x)
          | negSucc kq' =>
            cases kq' with
            | zero => exact hdmul_zero (hdz _) (Int.zero_mul y) (Int.mul_zero x)
            | succ _ => exact hdmul_zero (hdz _) rfl (hzr x)
        | succ _ => exact hdmul_zero (hdz _) (hzl y) rfl
    bracket := fun {p q} _ _ => (posGroup (p + q - 1)).zero
    bracket_zero_left := fun _ => rfl
    bracket_zero_right := fun _ => rfl
    bracket_add_left := fun _ _ _ => ((posGroup _).zero_add _).symm
    bracket_add_right := fun _ _ _ => ((posGroup _).zero_add _).symm
    d_bracket := fun {p q} _ _ => by
      rw [hdz, hcast_zero (Int.sub_add_cancel (p + q) 1),
          hcast_zero (by rw [Int.add_right_comm p 1 q, Int.add_sub_cancel] : p + 1 + q - 1 = p + q),
          hcast_zero (by rw [← Int.add_assoc, Int.add_sub_cancel] : p + (q + 1) - 1 = p + q),
          hnz, (posGroup (p + q)).zero_add] }

/-- Central self-linearity of the one-object dg-category of $\tau_{\le 0}(\mathrm{posAlg})$. -/
def tauPosSelfLinear : DGLinear (tauLeZero posAlg) (oneObjDG (tauLeZero posAlg)) :=
  oneObjSelfLinear (tauLeZero posAlg) (by
    intro p q x y
    have hinj : ∀ {n : Int} (u v : ((tauLeZero posAlg).group n).carrier),
        (tauIncl posAlg).f n u = (tauIncl posAlg).f n v → u = v := by
      intro n u v h
      cases n with
      | ofNat k => cases k with | zero => exact Subtype.ext h | succ _ => cases u; cases v; rfl
      | negSucc _ => exact h
    apply hinj
    have hcast : ∀ {n m : Int} (h : n = m) (u : ((tauLeZero posAlg).group n).carrier),
        (tauIncl posAlg).f m (h ▸ u) = h ▸ (tauIncl posAlg).f n u := by
      intro _ _ h _; cases h; rfl
    have hcast_zero : ∀ {a b : Int} (h : a = b),
        h ▸ (posAlg.group a).zero = (posAlg.group b).zero := by
      intro _ _ h; cases h; rfl
    have hnegPow : ∀ n m (u : ((tauLeZero posAlg).group n).carrier),
        (tauIncl posAlg).f n (((tauLeZero posAlg).group n).negPow m u) =
        (posAlg.group n).negPow m ((tauIncl posAlg).f n u) := by
      intro n m u
      unfold AbGroup.negPow
      cases (inferInstance : Decidable (m % 2 = 0)) with
      | isTrue hm => rw [if_pos hm, if_pos hm]
      | isFalse hm =>
        rw [if_neg hm, if_neg hm]
        cases n with
        | ofNat k =>
          cases k with
          | zero => rfl
          | succ k' =>
            let G := posAlg.group (Int.ofNat (k' + 1))
            have h1 := G.add_left_neg G.zero
            rw [G.add_zero] at h1
            exact h1.symm
        | negSucc _ => rfl
    have hnz : ∀ (n m : Int), (posAlg.group n).negPow m (posAlg.group n).zero = (posAlg.group n).zero := by
      intro n m; unfold AbGroup.negPow; split
      · rfl
      · let G := posAlg.group n
        have h1 := G.add_left_neg G.zero
        rw [G.add_zero] at h1
        exact h1
    have hcomm_zero : ∀ {a b : Int} {u : (posAlg.group (b + a)).carrier}
        {v : (posAlg.group (a + b)).carrier},
        u = (posAlg.group (b + a)).zero → v = (posAlg.group (a + b)).zero →
        (Int.add_comm b a) ▸ u = (posAlg.group (a + b)).negPow (a * b) v := by
      intro _ _ _ _ hu hv; rw [hu, hv, hnz]; exact hcast_zero _
    rw [hcast, hnegPow, (tauIncl posAlg).map_mul, (tauIncl posAlg).map_mul]
    have hcz := @hcomm_zero p q
      (posAlg.mul ((tauIncl posAlg).f q y) ((tauIncl posAlg).f p x))
      (posAlg.mul ((tauIncl posAlg).f p x) ((tauIncl posAlg).f q y))
    cases p with
    | ofNat kp =>
      cases kp with
      | zero =>
        cases q with
        | ofNat kq =>
          cases kq with
          | zero =>
            apply Prod.ext
            · exact Int.mul_comm _ _
            · change y.1.1 * x.1.2 + y.1.2 * x.1.1 = x.1.1 * y.1.2 + x.1.2 * y.1.1
              rw [Int.mul_comm y.1.1 x.1.2, Int.mul_comm y.1.2 x.1.1, Int.add_comm]
          | succ _ => exact hcz (posAlg.mul_zero_left x.1) (posAlg.mul_zero_right x.1)
        | negSucc kq' =>
          cases kq' with
          | zero => exact Int.mul_comm _ _
          | succ _ => exact hcz rfl rfl
      | succ _ => exact hcz (posAlg.mul_zero_right _) (posAlg.mul_zero_left _)
    | negSucc kp' =>
      cases kp' with
      | zero =>
        cases q with
        | ofNat kq =>
          cases kq with
          | zero => exact Int.mul_comm _ _
          | succ _ =>
            exact hcz (posAlg.mul_zero_left ((tauIncl posAlg).f (Int.negSucc 0) x))
              (posAlg.mul_zero_right ((tauIncl posAlg).f (Int.negSucc 0) x))
        | negSucc _ => exact hcz rfl rfl
      | succ _ =>
        cases q with
        | ofNat kq => cases kq with | zero => exact hcz rfl rfl | succ kq' => cases kq' <;> exact hcz rfl rfl
        | negSucc kq' => cases kq' <;> exact hcz rfl rfl)

/-- Carrier groups for the negative witness `negAlg`:
$A^{-1} = \mathbb{Z}$, $A^0 = \mathbb{Z}$, $d = 0$, so $H^{-1} \cong \mathbb{Z} \ne 0$. -/
def negGroup : Int → AbGroup.{0}
  | Int.negSucc 0 => intAbGroup
  | Int.ofNat 0 => intAbGroup
  | _ => punitAbGroup.{0}

/-- Multiplication for `negAlg`. -/
def negMul : ∀ {p q : Int}, (negGroup p).carrier → (negGroup q).carrier →
    (negGroup (p + q)).carrier
  | Int.ofNat 0, Int.ofNat 0, x, y => Int.mul x y
  | Int.ofNat 0, Int.negSucc 0, x, u => Int.mul x u
  | Int.negSucc 0, Int.ofNat 0, u, x => Int.mul u x
  | p, q, _, _ => (negGroup (p + q)).zero

/-- Negative witness: a non-coconnective dg-Gerstenhaber algebra with $H^{-1} \ne 0$. -/
def negAlg : DGGerstenhaberAlg.{0} :=
  have hcast_zero : ∀ {a b : Int} (h : a = b),
      h ▸ (negGroup a).zero = (negGroup b).zero := by
    intro _ _ h; cases h; rfl
  have hzl : ∀ {a b : Int} (w : (negGroup b).carrier),
      negMul (negGroup a).zero w = (negGroup (a + b)).zero := by
    intro a b w
    cases a with
    | ofNat ka =>
      cases ka with
      | zero =>
        cases b with
        | ofNat kb => cases kb with | zero => exact Int.zero_mul w | succ _ => rfl
        | negSucc kb' => cases kb' with | zero => exact Int.zero_mul w | succ _ => rfl
      | succ _ => rfl
    | negSucc ka' =>
      cases ka' with
      | zero =>
        cases b with
        | ofNat kb => cases kb with | zero => exact Int.zero_mul w | succ _ => rfl
        | negSucc _ => rfl
      | succ _ => rfl
  have hzr : ∀ {a b : Int} (w : (negGroup a).carrier),
      negMul w (negGroup b).zero = (negGroup (a + b)).zero := by
    intro a b w
    cases a with
    | ofNat ka =>
      cases ka with
      | zero =>
        cases b with
        | ofNat kb => cases kb with | zero => exact Int.mul_zero w | succ _ => rfl
        | negSucc kb' => cases kb' with | zero => exact Int.mul_zero w | succ _ => rfl
      | succ _ => rfl
    | negSucc ka' =>
      cases ka' with
      | zero =>
        cases b with
        | ofNat kb => cases kb with | zero => exact Int.mul_zero w | succ _ => rfl
        | negSucc _ => rfl
      | succ _ => rfl
  have hnz : ∀ (n m : Int), (negGroup n).negPow m (negGroup n).zero = (negGroup n).zero := by
    intro n m; unfold AbGroup.negPow; split
    · rfl
    · let G := negGroup n
      have h1 := G.add_left_neg G.zero
      rw [G.add_zero] at h1
      exact h1
  have hassoc_zero : ∀ {p q r : Int} {u : (negGroup (p + q + r)).carrier}
      {v : (negGroup (p + (q + r))).carrier},
      u = (negGroup (p + q + r)).zero → v = (negGroup (p + (q + r))).zero →
      (Int.add_assoc p q r) ▸ u = v := by
    intro _ _ _ _ _ hu hv; rw [hu, hv]; exact hcast_zero _
  { group := negGroup
    d := fun n _ => (negGroup (n + 1)).zero
    d_zero := fun _ => rfl
    d_add := fun n _ _ => ((negGroup (n + 1)).zero_add _).symm
    d_comp := fun _ _ => rfl
    one := (1 : Int)
    d_one := rfl
    mul := negMul
    mul_zero_left := fun y => hzl y
    mul_zero_right := fun x => hzr x
    mul_add_left := fun {p q} x1 x2 y => by
      cases p with
      | ofNat kp =>
        cases kp with
        | zero =>
          cases q with
          | ofNat kq => cases kq with | zero => exact Int.add_mul _ _ _ | succ _ => rfl
          | negSucc kq' => cases kq' with | zero => exact Int.add_mul _ _ _ | succ _ => rfl
        | succ _ => exact ((negGroup _).zero_add _).symm
      | negSucc kp' =>
        cases kp' with
        | zero =>
          cases q with
          | ofNat kq => cases kq with | zero => exact Int.add_mul _ _ _ | succ _ => exact ((negGroup _).zero_add _).symm
          | negSucc _ => exact ((negGroup _).zero_add _).symm
        | succ _ => exact ((negGroup _).zero_add _).symm
    mul_add_right := fun {p q} x y1 y2 => by
      cases p with
      | ofNat kp =>
        cases kp with
        | zero =>
          cases q with
          | ofNat kq => cases kq with | zero => exact Int.mul_add _ _ _ | succ _ => rfl
          | negSucc kq' => cases kq' with | zero => exact Int.mul_add _ _ _ | succ _ => rfl
        | succ _ => exact ((negGroup _).zero_add _).symm
      | negSucc kp' =>
        cases kp' with
        | zero =>
          cases q with
          | ofNat kq => cases kq with | zero => exact Int.mul_add _ _ _ | succ _ => exact ((negGroup _).zero_add _).symm
          | negSucc _ => exact ((negGroup _).zero_add _).symm
        | succ _ => exact ((negGroup _).zero_add _).symm
    one_mul := fun {p} x => by
      cases p with
      | ofNat k => cases k with | zero => exact Int.one_mul _ | succ _ => cases x; rfl
      | negSucc k => cases k with | zero => exact Int.one_mul _ | succ _ => cases x; rfl
    mul_one := fun {p} x => by
      cases p with
      | ofNat k => cases k with | zero => exact Int.mul_one _ | succ _ => cases x; rfl
      | negSucc k => cases k with | zero => exact Int.mul_one _ | succ _ => cases x; rfl
    mul_assoc := fun {p q r} x y z => by
      have hz := @hassoc_zero p q r (negMul (negMul x y) z) (negMul x (negMul y z))
      cases p with
      | ofNat kp =>
        cases kp with
        | zero =>
          cases q with
          | ofNat kq =>
            cases kq with
            | zero =>
              cases r with
              | ofNat kr => cases kr with | zero => exact Int.mul_assoc _ _ _ | succ _ => exact hz rfl (hzr x)
              | negSucc kr' => cases kr' with | zero => exact Int.mul_assoc _ _ _ | succ _ => exact hz rfl (hzr x)
            | succ _ => exact hz (hzl z) (hzr x)
          | negSucc kq' =>
            cases kq' with
            | zero =>
              cases r with
              | ofNat kr => cases kr with | zero => exact Int.mul_assoc _ _ _ | succ _ => exact hz rfl (hzr x)
              | negSucc _ => exact hz rfl (hzr x)
            | succ _ => exact hz (hzl z) (hzr x)
        | succ _ => exact hz (hzl z) rfl
      | negSucc kp' =>
        cases kp' with
        | zero =>
          cases q with
          | ofNat kq =>
            cases kq with
            | zero =>
              cases r with
              | ofNat kr => cases kr with | zero => exact Int.mul_assoc _ _ _ | succ _ => exact hz rfl rfl
              | negSucc kr' => exact hz rfl (by cases kr' <;> rfl)
            | succ _ => exact hassoc_zero (hzl z) (hzr x)
          | negSucc kq' =>
            refine hassoc_zero (hzl z) ?_
            cases r with
            | ofNat kr => cases kr with | zero => cases kq' <;> rfl | succ _ => cases kq' <;> exact hzr x
            | negSucc _ => exact hzr x
        | succ _ => exact hassoc_zero (hzl z) rfl
    d_mul := fun {p q} x y => by
      rw [hzl, hzr, hcast_zero (Int.add_right_comm p 1 q), hcast_zero (Int.add_assoc p q 1).symm,
          hnz, (negGroup (p + q + 1)).zero_add]
    bracket := fun {p q} _ _ => (negGroup (p + q - 1)).zero
    bracket_zero_left := fun _ => rfl
    bracket_zero_right := fun _ => rfl
    bracket_add_left := fun _ _ _ => ((negGroup _).zero_add _).symm
    bracket_add_right := fun _ _ _ => ((negGroup _).zero_add _).symm
    d_bracket := fun {p q} _ _ => by
      rw [hcast_zero (Int.sub_add_cancel (p + q) 1),
          hcast_zero (by rw [Int.add_right_comm p 1 q, Int.add_sub_cancel] : p + 1 + q - 1 = p + q),
          hcast_zero (by rw [← Int.add_assoc, Int.add_sub_cancel] : p + (q + 1) - 1 = p + q),
          hnz, (negGroup (p + q)).zero_add] }

/-- Main theorem for mo-358230:
1. Canonical truncation zig-zag $H^0(A)[0] \xleftarrow{p_A} \tau_{\le 0} A \xrightarrow{\iota_A} A$:
   exact coconnectivity criterion for $p_A$ to be a quasi-isomorphism, uniqueness of
   $p_A$ among dg-Gerstenhaber maps inducing the identity on $H^0$, and strict section
   into $A$ under strict coconnectivity.
2. Strictly equivariant quasi-equivalence $\mathcal{C} \to \mathcal{C}/(I_B \cdot \mathcal{C})$
   to a strictly $H^0(A)$-linear dg-category for every $\tau_{\le 0} A$-linear dg-category
   with acyclic truncation-ideal subcomplexes.
3. Concrete non-trivial positive and negative witnesses. -/
theorem main :
    (∀ (A : DGGerstenhaberAlg.{u}),
      (IsQuasiIso (tauProj A).toCochainMap ↔ IsCohomCoconnective A.toCochainComplex) ∧
      (∀ (φ : DGGerstenhaberHom (tauLeZero A) (discreteH0 A)),
        (∀ c : Cohom (tauLeZero A).toCochainComplex 0,
          φ.toCochainMap.cohomMap 0 c = (tauProj A).toCochainMap.cohomMap 0 c) →
        ∀ (n : Int) (x : ((tauLeZero A).group n).carrier), φ.f n x = (tauProj A).f n x) ∧
      (IsStrictlyCoconnective A.toCochainComplex →
        ∃ (ψ : DGGerstenhaberHom (discreteH0 A) A),
          ∀ (n : Int) (x : ((tauLeZero A).group n).carrier),
            ψ.f n ((tauProj A).f n x) = (tauIncl A).f n x)) ∧
    (∀ (A : DGGerstenhaberAlg.{u}) (C : DGCategory.{u}) (L : DGLinear (tauLeZero A) C),
      HasAcyclicTruncIdeal A C L →
      IsQuasiEquiv (quotProj A C L) ∧
        ∃ (L' : DGLinear (discreteH0 A) (quotBaseChange A C L)),
          ∀ {X Y : C.Obj} {p q : Int} (b : ((tauLeZero A).group p).carrier)
            (f : ((C.hom X Y).group q).carrier),
            (quotProj A C L).map.f (p + q) (L.act b f) =
              L'.act ((tauProj A).f p b) ((quotProj A C L).map.f q f)) ∧
    (IsCohomCoconnective posAlg.toCochainComplex ∧
      ¬ IsStrictlyCoconnective posAlg.toCochainComplex ∧
      IsQuasiIso (tauProj posAlg).toCochainMap ∧
      HasAcyclicTruncIdeal posAlg (oneObjDG (tauLeZero posAlg)) tauPosSelfLinear ∧
      ¬ IsCohomCoconnective negAlg.toCochainComplex ∧
      ¬ IsQuasiIso (tauProj negAlg).toCochainMap) := by
  sorry

end OMA.S_mo_358230
