import Mathlib.Init

/-!
# Abel-Jacobi Map for Divisors When H^1(X, C) = 0 (mo-146490)

First-principles formalization answering MathOverflow 146490 in pure `Mathlib.Init`:
For a smooth projective variety X over a number field with H^1(X, C) = 0 (so the
intermediate Jacobian Jac^1(X) = H^1(X, O_X) / im(H^1(X, Z)) vanishes and AJ_1 is trivial):
  (1) Tensoring with Q kills precisely the torsion subgroup:
      toTensorQ a = 0 <-> IsTorsion a, and A tensor_Z Q = 0 <-> every element of A is torsion.
  (2) By Hodge decomposition H^1(X, C) = H^{1,0}(X) + H^{0,1}(X) = 0, we have H^1(X, O_X) = 0,
      hence Jac^1(X) = 0 and c_1 : Pic(X) -> H^2(X, Z) is injective (so Pic^0(X) = 0 integrally).
  (3) For cohomologically trivial divisors CH^1_0(X) = ker(c_1 tensor Q : Pic(X) -> H^2(X, Z) tensor Q):
      since H^2(X, O_X) is a Q-vector space (hence torsion-free), c_1 restricts to an explicit
      group isomorphism CH^1_0(X) ~= H^2(X, Z)_tors, and CH^1_0(X) tensor_Z Q = 0 ALWAYS holds.
  (4) Integrally, CH^1_0(X) = 0 iff H^2(X, Z) is torsion-free.
  (5) For every m >= 2 (e.g. m = 2 Enriques surface, m = 5 Godeaux surface), there is an explicit
      exponential-Hodge realization with H^1(X, C) = 0 and H^2(X, Z)_tors ~= Z / m Z where
      CH^1_0(X) != 0 (containing an element of exact order m) yet CH^1_0(X) tensor_Z Q = 0.
-/

namespace OMA.S_mo_146490

/-- First-principles abelian group structure. -/
structure AbGrp (A : Type) where
  zero : A
  add : A → A → A
  neg : A → A
  add_assoc : ∀ x y z : A, add (add x y) z = add x (add y z)
  add_comm : ∀ x y : A, add x y = add y x
  zero_add : ∀ x : A, add zero x = x
  add_left_neg : ∀ x : A, add (neg x) x = zero

/-- Homomorphism of abelian groups. -/
def IsAbHom {A B : Type} (GA : AbGrp A) (GB : AbGrp B) (f : A → B) : Prop :=
  ∀ x y : A, f (GA.add x y) = GB.add (f x) (f y)

/-- Exactness of A --f--> B --g--> C at B. -/
def IsExactAt {A B C : Type} (GC : AbGrp C) (f : A → B) (g : B → C) : Prop :=
  ∀ b : B, g b = GC.zero ↔ ∃ a : A, f a = b

/-- Trivial (zero) abelian group predicate. -/
def IsZeroAb {A : Type} (GA : AbGrp A) : Prop :=
  ∀ x : A, x = GA.zero

/-- Natural-number scalar multiplication n * x in an abelian group. -/
def nsmul {A : Type} (GA : AbGrp A) : Nat → A → A
  | 0, _ => GA.zero
  | n + 1, x => GA.add (nsmul GA n x) x

/-- Torsion predicate: there exists n > 0 with n * x = 0. -/
def IsTorsion {A : Type} (GA : AbGrp A) (x : A) : Prop :=
  ∃ n : Nat, 0 < n ∧ nsmul GA n x = GA.zero

/-- Torsion-free abelian group: only 0 is torsion. -/
def IsTorsionFree {A : Type} (GA : AbGrp A) : Prop :=
  ∀ x : A, IsTorsion GA x → x = GA.zero

/-- Q-vector space structure on an abelian group: every positive integer acts bijectively. -/
structure QVecSpace (V : Type) extends AbGrp V where
  divNat : (n : Nat) → 0 < n → V → V
  nsmul_divNat : ∀ (n : Nat) (hn : 0 < n) (v : V), nsmul toAbGrp n (divNat n hn v) = v
  divNat_nsmul : ∀ (n : Nat) (hn : 0 < n) (v : V), divNat n hn (nsmul toAbGrp n v) = v

/-- Equivalence relation defining the tensor product A tensor_Z Q as fractions a / d (d > 0). -/
def TensorQRel {A : Type} (GA : AbGrp A) (p q : A × { d : Nat // 0 < d }) : Prop :=
  ∃ k : Nat, 0 < k ∧ nsmul GA (k * q.2.val) p.1 = nsmul GA (k * p.2.val) q.1

/-- First-principles tensor product A tensor_Z Q := (A x N_{>0}) / TensorQRel. -/
def TensorQ {A : Type} (GA : AbGrp A) : Type :=
  Quot (TensorQRel GA)

/-- Canonical map a |-> a tensor 1 from A to A tensor_Z Q. -/
def toTensorQ {A : Type} (GA : AbGrp A) (a : A) : TensorQ GA :=
  Quot.mk (TensorQRel GA) (a, ⟨1, Nat.zero_lt_one⟩)

/-- Zero element 0 tensor 1 in A tensor_Z Q. -/
def tensorQZero {A : Type} (GA : AbGrp A) : TensorQ GA :=
  toTensorQ GA GA.zero

/-- Equivalence relation defining a quotient abelian group B / im(f). -/
def CokerRel {A B : Type} (GB : AbGrp B) (f : A → B) (x y : B) : Prop :=
  ∃ a : A, GB.add x (GB.neg y) = f a

/-- Quotient B / im(f), used to construct the intermediate Jacobian Jac^1(X). -/
def Coker {A B : Type} (GB : AbGrp B) (f : A → B) : Type :=
  Quot (CokerRel GB f)

/-- Zero coset in B / im(f). -/
def cokerZero {A B : Type} (GB : AbGrp B) (f : A → B) : Coker GB f :=
  Quot.mk (CokerRel GB f) GB.zero

/-- Exponential cohomology & Hodge-decomposition package for a smooth projective variety X:
    H^1(X, C) = H^{1,0}(X) + H^{0,1}(X) with H^{0,1}(X) = H^1(X, O_X), and
    H^1(X, Z) --iota--> H^1(X, O_X) --exp--> Pic(X) --c1--> H^2(X, Z) --j--> H^2(X, O_X). -/
structure ExpHodgeData where
  H10 : Type
  H1O : Type
  H1Z : Type
  Pic : Type
  H2Z : Type
  H2O : Type
  gH10 : QVecSpace H10
  gH1O : QVecSpace H1O
  gH1Z : AbGrp H1Z
  gPic : AbGrp Pic
  gH2Z : AbGrp H2Z
  gH2O : QVecSpace H2O
  iota : H1Z → H1O
  expMap : H1O → Pic
  c1 : Pic → H2Z
  jMap : H2Z → H2O
  iota_hom : IsAbHom gH1Z gH1O.toAbGrp iota
  exp_hom : IsAbHom gH1O.toAbGrp gPic expMap
  c1_hom : IsAbHom gPic gH2Z c1
  j_hom : IsAbHom gH2Z gH2O.toAbGrp jMap
  exact_Pic : IsExactAt gH2Z expMap c1
  exact_H2Z : IsExactAt gH2O.toAbGrp c1 jMap

/-- Vanishing of H^1(X, C) = H^{1,0}(X) + H^1(X, O_X). -/
def H1CVanishes (D : ExpHodgeData) : Prop :=
  IsZeroAb D.gH10.toAbGrp ∧ IsZeroAb D.gH1O.toAbGrp

/-- Intermediate Jacobian Jac^1(X) = H^1(X, O_X) / im(H^1(X, Z)). -/
def Jac1 (D : ExpHodgeData) : Type :=
  Coker D.gH1O.toAbGrp D.iota

/-- Integrally cohomologically trivial divisors Pic^0(X) = ker(c_1 : Pic(X) -> H^2(X, Z)). -/
def IsPic0 (D : ExpHodgeData) (L : D.Pic) : Prop :=
  D.c1 L = D.gH2Z.zero

/-- Rationally/cohomologically trivial divisors CH^1_0(X) = ker(c_1 tensor Q : Pic(X) -> H^2(X, Z) tensor Q). -/
def IsCH1Zero (D : ExpHodgeData) (L : D.Pic) : Prop :=
  toTensorQ D.gH2Z (D.c1 L) = tensorQZero D.gH2Z

/-- Subtype of cohomologically trivial divisors CH^1_0(X). -/
def CH1Zero (D : ExpHodgeData) : Type :=
  { L : D.Pic // IsCH1Zero D L }

/-- Subtype of torsion classes H^2(X, Z)_tors. -/
def H2ZTors (D : ExpHodgeData) : Type :=
  { x : D.H2Z // IsTorsion D.gH2Z x }

/-- Abelian group structure induced on CH^1_0(X) as a subgroup of Pic(X). -/
def IsCH1ZeroGrp (D : ExpHodgeData) (G : AbGrp (CH1Zero D)) : Prop :=
  G.zero.val = D.gPic.zero ∧
  (∀ x y : CH1Zero D, (G.add x y).val = D.gPic.add x.val y.val) ∧
  (∀ x : CH1Zero D, (G.neg x).val = D.gPic.neg x.val)

/-- Main theorem completely answering mo-146490:
    (1) Exact torsion characterization of A tensor_Z Q:
        ker(A -> A tensor_Z Q) = A_tors, and A tensor_Z Q = 0 <-> every element of A is torsion.
    (2) When H^1(X, C) = 0: Jac^1(X) = 0, c_1 : Pic(X) -> H^2(X, Z) is injective, and Pic^0(X) = 0.
    (3) When H^1(X, C) = 0: c_1 restricts to a bijection CH^1_0(X) ~= H^2(X, Z)_tors (preserving
        addition), every element of CH^1_0(X) is torsion, and CH^1_0(X) tensor_Z Q = 0 ALWAYS holds.
    (4) When H^1(X, C) = 0: CH^1_0(X) = 0 iff H^2(X, Z) is torsion-free.
    (5) For every integer m >= 2 (e.g. m = 2 Enriques surface, m = 5 Godeaux surface), there exists
        an explicit ExpHodgeData D with H^1(X, C) = 0 such that CH^1_0(X) contains a nonzero element
        L of exact order m (so CH^1_0(X) != 0), while CH^1_0(X) tensor_Z Q = 0. -/
theorem main :
    -- Part 1: Exact kernel & vanishing criterion for A tensor_Z Q
    (∀ {A : Type} (GA : AbGrp A),
      (∀ a : A, toTensorQ GA a = tensorQZero GA ↔ IsTorsion GA a) ∧
      ((∀ q : TensorQ GA, q = tensorQZero GA) ↔ (∀ a : A, IsTorsion GA a))) ∧
    -- Part 2: H^1(X, C) = 0 => Jac^1(X) = 0, c_1 injective, Pic^0(X) = 0
    (∀ D : ExpHodgeData, H1CVanishes D →
      (∀ z : Jac1 D, z = cokerZero D.gH1O.toAbGrp D.iota) ∧
      (∀ L1 L2 : D.Pic, D.c1 L1 = D.c1 L2 → L1 = L2) ∧
      (∀ L : D.Pic, IsPic0 D L → L = D.gPic.zero)) ∧
    -- Part 3: H^1(X, C) = 0 => CH^1_0(X) ~= H^2(X, Z)_tors and CH^1_0(X) tensor_Z Q = 0
    (∀ D : ExpHodgeData, H1CVanishes D →
      ∃ (GCH : AbGrp (CH1Zero D)) (phi : CH1Zero D → H2ZTors D),
        IsCH1ZeroGrp D GCH ∧
        (∀ x : CH1Zero D, (phi x).val = D.c1 x.val) ∧
        (∀ x y : CH1Zero D, phi x = phi y → x = y) ∧
        (∀ y : H2ZTors D, ∃ x : CH1Zero D, phi x = y) ∧
        (∀ x : CH1Zero D, IsTorsion GCH x) ∧
        (∀ q : TensorQ GCH, q = tensorQZero GCH)) ∧
    -- Part 4: H^1(X, C) = 0 => (CH^1_0(X) = 0 <-> H^2(X, Z) torsion-free)
    (∀ D : ExpHodgeData, H1CVanishes D →
      ((∀ L : D.Pic, IsCH1Zero D L → L = D.gPic.zero) ↔ IsTorsionFree D.gH2Z)) ∧
    -- Part 5: Explicit counterexample family for every m >= 2 (Enriques m = 2, Godeaux m = 5, ...)
    (∀ m : Nat, 2 ≤ m →
      ∃ (D : ExpHodgeData) (GCH : AbGrp (CH1Zero D)) (L : CH1Zero D),
        H1CVanishes D ∧
        IsCH1ZeroGrp D GCH ∧
        L.val ≠ D.gPic.zero ∧
        nsmul GCH m L = GCH.zero ∧
        (∀ k : Nat, 0 < k → k < m → nsmul GCH k L ≠ GCH.zero) ∧
        (∀ q : TensorQ GCH, q = tensorQZero GCH)) := by
  sorry

end OMA.S_mo_146490
