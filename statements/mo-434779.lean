import Mathlib.Logic.Basic

namespace OMA.S_mo_434779

/-- Concrete commutative ring operations on a carrier type R. -/
structure RingData (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R

/-- Commutative ring axioms needed for derivations and principal parts modules. -/
def IsCommRing {R : Type} (Rg : RingData R) : Prop :=
  (∀ x y z : R, Rg.add (Rg.add x y) z = Rg.add x (Rg.add y z)) ∧
  (∀ x : R, Rg.add Rg.zero x = x) ∧
  (∀ x : R, Rg.add x Rg.zero = x) ∧
  (∀ x y : R, Rg.add x y = Rg.add y x) ∧
  (∀ x : R, Rg.add x (Rg.neg x) = Rg.zero) ∧
  (∀ x y z : R, Rg.mul (Rg.mul x y) z = Rg.mul x (Rg.mul y z)) ∧
  (∀ x : R, Rg.mul Rg.one x = x) ∧
  (∀ x y : R, Rg.mul x y = Rg.mul y x) ∧
  (∀ x y z : R, Rg.mul (Rg.add x y) z = Rg.add (Rg.mul x z) (Rg.mul y z))

/-- Concrete abelian group operations on a carrier type A. -/
structure AbGroupData (A : Type) where
  zero : A
  add : A → A → A
  neg : A → A

/-- Abelian group axioms for AbGroupData. -/
def IsAbGroup {A : Type} (G : AbGroupData A) : Prop :=
  (∀ x y z : A, G.add (G.add x y) z = G.add x (G.add y z)) ∧
  (∀ x : A, G.add G.zero x = x) ∧
  (∀ x : A, G.add x G.zero = x) ∧
  (∀ x y : A, G.add x y = G.add y x) ∧
  (∀ x : A, G.add x (G.neg x) = G.zero)

/-- Group homomorphism predicate between abelian groups. -/
def IsGroupHom {A B : Type} (GA : AbGroupData A) (GB : AbGroupData B) (f : A → B) : Prop :=
  f GA.zero = GB.zero ∧
  (∀ x y : A, f (GA.add x y) = GB.add (f x) (f y)) ∧
  (∀ x : A, f (GA.neg x) = GB.neg (f x))

/-- Derivation D : R -> R (additive and satisfying the Leibniz rule). -/
def IsDerivation {R : Type} (Rg : RingData R) (D : R → R) : Prop :=
  (∀ r s : R, D (Rg.add r s) = Rg.add (D r) (D s)) ∧
  (∀ r s : R, D (Rg.mul r s) = Rg.add (Rg.mul (D r) s) (Rg.mul r (D s)))

/-- Left R-module scalar action axioms on an abelian group M. -/
def IsModule {R M : Type} (Rg : RingData R) (GM : AbGroupData M) (smul : R → M → M) : Prop :=
  IsAbGroup GM ∧
  (∀ m : M, smul Rg.one m = m) ∧
  (∀ r s : R, ∀ m : M, smul (Rg.mul r s) m = smul r (smul s m)) ∧
  (∀ r s : R, ∀ m : M, smul (Rg.add r s) m = GM.add (smul r m) (smul s m)) ∧
  (∀ r : R, ∀ m n : M, smul r (GM.add m n) = GM.add (smul r m) (smul r n))

/-- Left R-module action on the first principal parts module P^1(M) = M x M
    determined by a derivation D : R -> R:
    r * (m0, m1) = (r * m0, r * m1 - D(r) * m0). -/
def p1Smul {R M : Type} (GM : AbGroupData M) (smul : R → M → M) (D : R → R)
    (r : R) (p : M × M) : M × M :=
  (smul r p.1, GM.add (smul r p.2) (GM.neg (smul (D r) p.1)))

/-- Canonical left R-module isomorphism P^1(R) -> R x R sending (a, b) |-> (a, b + D a). -/
def p1Triv {R : Type} (Rg : RingData R) (D : R → R) (p : R × R) : R × R :=
  (p.1, Rg.add p.2 (D p.1))

/-- Bivariate formal power series Z[[x, y]] represented as coefficient tables Nat -> Nat -> Int. -/
abbrev PS2 : Type := Nat → Nat → Int

/-- Zero power series in Z[[x, y]]. -/
def psZero : PS2 := fun _ _ => 0

/-- Unit power series 1 in Z[[x, y]]. -/
def psOne : PS2 := fun i j => if i = 0 ∧ j = 0 then 1 else 0

/-- Multiplication by x in Z[[x, y]]. -/
def mulX (f : PS2) : PS2 := fun i j => match i with | 0 => 0 | i' + 1 => f i' j

/-- Multiplication by y in Z[[x, y]]. -/
def mulY (f : PS2) : PS2 := fun i j => match j with | 0 => 0 | j' + 1 => f i j'

/-- Division by x (shifting x-degree down by 1) in Z[[x, y]]. -/
def shiftX (f : PS2) : PS2 := fun i j => f (i + 1) j

/-- Division by x^2 (shifting x-degree down by 2) in Z[[x, y]]. -/
def shiftX2 (f : PS2) : PS2 := fun i j => f (i + 2) j

/-- Membership in the maximal ideal m = (x, y) of Z[[x, y]]: vanishing constant term. -/
def InMax (f : PS2) : Prop := f 0 0 = 0

/-- Membership in the first principal parts submodule P^1(m) subset P^1(R) = R^3:
    the leading component lies in m = (x, y). -/
def InP1Max (t : PS2 × PS2 × PS2) : Prop := t.1 0 0 = 0

/-- Main theorem for mo-434779 (When is the sheaf of principal parts P_X^n(E) reflexive?):
    1. Extension closure of j_*-reflexivity (the 5-lemma mechanism on a smooth scheme X):
       for any commutative ladder of short exact sequences of abelian groups
       (0 -> A -> B -> C -> 0) -> (0 -> A_U -> B_U -> C_U -> 0), if the restriction maps
       rA : A -> A_U and rC : C -> C_U are bijective (A and C are reflexive), then
       rB : B -> B_U is bijective (B is reflexive). By induction on n using the exact sequence
       0 -> Sym^n(Omega^1) otimes E -> P^n(E) -> P^(n-1)(E) -> 0, E reflexive implies P^n(E)
       is reflexive for all n.
    2. Concrete EGA IV first principal parts module P^1(M) for any ring R with derivation D:
       (a) p1Smul makes M x M a left R-module;
       (b) the inclusion m |-> (0, m) and projection (m0, m1) |-> m0 are R-linear and form
           a short exact sequence 0 -> M -> P^1(M) -> M -> 0;
       (c) for M = R, p1Triv : P^1(R) -> R x R is an explicit left R-module bijection
           intertwining p1Smul with the diagonal action on R^2 (showing P^1(R) is free,
           hence reflexive).
    3. Concrete non-reflexive counterexample over the 2D regular local ring Z[[x, y]]:
       (a) for the maximal ideal m = (x, y), every (mulX, mulY)-equivariant functional
           phi : m -> Z[[x, y]] satisfies mulX (shiftX (phi x)) = phi x, so the double-dual
           element Phi(phi) = shiftX (phi x) evaluates to 1 on the inclusion id : m -> Z[[x, y]]
           and cannot be represented by any m in InMax (m is not reflexive);
       (b) likewise for P^1(m) subset Z[[x, y]]^3, every (mulX, mulY)-equivariant functional
           psi : P^1(m) -> Z[[x, y]] satisfies mulX^2 (shiftX2 (psi (x^2, 0, 0))) = psi (x^2, 0, 0),
           so Psi(psi) = shiftX2 (psi (x^2, 0, 0)) evaluates to 1 on Prod.fst and cannot be
           represented by any t in InP1Max (P^1(m) is not reflexive). -/
theorem main :
    (∀ {A B C AU BU CU : Type}
      (GA : AbGroupData A) (GB : AbGroupData B) (GC : AbGroupData C)
      (GAU : AbGroupData AU) (GBU : AbGroupData BU) (GCU : AbGroupData CU)
      (i : A → B) (p : B → C) (iU : AU → BU) (pU : BU → CU)
      (rA : A → AU) (rB : B → BU) (rC : C → CU),
      IsAbGroup GA → IsAbGroup GB → IsAbGroup GC →
      IsAbGroup GAU → IsAbGroup GBU → IsAbGroup GCU →
      IsGroupHom GA GB i → IsGroupHom GB GC p →
      IsGroupHom GAU GBU iU → IsGroupHom GBU GCU pU →
      IsGroupHom GA GAU rA → IsGroupHom GB GBU rB → IsGroupHom GC GCU rC →
      (∀ c : C, ∃ b : B, p b = c) →
      (∀ b : B, p b = GC.zero ↔ ∃ a : A, i a = b) →
      (∀ a1 a2 : AU, iU a1 = iU a2 → a1 = a2) →
      (∀ bU : BU, pU bU = GCU.zero ↔ ∃ aU : AU, iU aU = bU) →
      (∀ a : A, rB (i a) = iU (rA a)) →
      (∀ b : B, rC (p b) = pU (rB b)) →
      (∀ a1 a2 : A, rA a1 = rA a2 → a1 = a2) →
      (∀ aU : AU, ∃ a : A, rA a = aU) →
      (∀ c1 c2 : C, rC c1 = rC c2 → c1 = c2) →
      (∀ cU : CU, ∃ c : C, rC c = cU) →
      (∀ b1 b2 : B, rB b1 = rB b2 → b1 = b2) ∧ (∀ bU : BU, ∃ b : B, rB b = bU)) ∧
    (∀ {R M : Type} (Rg : RingData R) (GM : AbGroupData M)
      (smul : R → M → M) (D : R → R),
      IsCommRing Rg → IsModule Rg GM smul → IsDerivation Rg D →
      (∀ r s : R, ∀ p : M × M,
        p1Smul GM smul D (Rg.mul r s) p = p1Smul GM smul D r (p1Smul GM smul D s p)) ∧
      (∀ r s : R, ∀ p : M × M,
        p1Smul GM smul D (Rg.add r s) p =
          (GM.add (p1Smul GM smul D r p).1 (p1Smul GM smul D s p).1,
           GM.add (p1Smul GM smul D r p).2 (p1Smul GM smul D s p).2)) ∧
      (∀ r : R, ∀ m : M, p1Smul GM smul D r (GM.zero, m) = (GM.zero, smul r m)) ∧
      (∀ r : R, ∀ p : M × M, (p1Smul GM smul D r p).1 = smul r p.1) ∧
      (∀ p : M × M, p.1 = GM.zero ↔ ∃ m : M, (GM.zero, m) = p) ∧
      (∀ r : R, ∀ p : R × R,
        p1Triv Rg D (p1Smul ⟨Rg.zero, Rg.add, Rg.neg⟩ Rg.mul D r p) =
          (Rg.mul r (p1Triv Rg D p).1, Rg.mul r (p1Triv Rg D p).2)) ∧
      (∀ q : R × R, ∃ p : R × R, p1Triv Rg D p = q ∧ ∀ p' : R × R, p1Triv Rg D p' = q → p' = p)) ∧
    (((∀ phi : PS2 → PS2,
        (∀ f : PS2, InMax f → phi (mulX f) = mulX (phi f)) →
        (∀ f : PS2, InMax f → phi (mulY f) = mulY (phi f)) →
        mulX (shiftX (phi (mulX psOne))) = phi (mulX psOne)) ∧
      shiftX (mulX psOne) = psOne ∧
      (∀ m : PS2, InMax m → m ≠ psOne)) ∧
      ((∀ psi : PS2 × PS2 × PS2 → PS2,
        (∀ t : PS2 × PS2 × PS2, InP1Max t →
          psi (mulX t.1, mulX t.2.1, mulX t.2.2) = mulX (psi t)) →
        (∀ t : PS2 × PS2 × PS2, InP1Max t →
          psi (mulY t.1, mulY t.2.1, mulY t.2.2) = mulY (psi t)) →
        mulX (mulX (shiftX2 (psi (mulX (mulX psOne), psZero, psZero)))) =
          psi (mulX (mulX psOne), psZero, psZero)) ∧
      shiftX2 (Prod.fst (mulX (mulX psOne), psZero, psZero)) = psOne ∧
      (∀ t : PS2 × PS2 × PS2, InP1Max t → Prod.fst t ≠ psOne))) := by
  sorry

end OMA.S_mo_434779
