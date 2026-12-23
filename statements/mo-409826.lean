import Mathlib.Init

/-!
# MathOverflow 409826: Nearby cycle is tamely ramified?

Problem statement (MathOverflow 409826):
Let `S` be the henselization of a closed point `s` in a smooth algebraic curve `C` over a finite
field `F_q` (characteristic `p`), with generic point `eta`, Galois group `G = Gal(bar_eta / eta)`,
inertia subgroup `I <= G` fitting into `1 -> I -> G -> Gal(bar_s / s) -> 1`, and canonical
l-adic tame quotient `t_l : I ->> Z_l(1)` (`l != p`).
Question: When does the action of `G` on the nearby cycle complex `R Psi_X(F)` (or `R Phi_X(F)`)
factor through the l-tame semidirect product `G ->> Z_l(1) |x Gal(bar_s / s)`?

Mathematical answer:
1. **Exact group-theoretic factorization criterion**:
   Let `K_l = ker(G ->> Z_l(1) |x Gal(bar_s / s)) = ker(t_l : I ->> Z_l(1))`, which is generated
   by the wild inertia subgroup `P <= I` and the prime-to-l tame inertia `I_{t, != l}`.
   For any exact sequence `1 -> K -> G -> Q -> 1` (with a set-theoretic section) and any
   representation `rho : G -> H`, `rho` factors through `G ->> Q` if and only if `K <= ker(rho)`.
   Hence the `G`-action factors through `Z_l(1) |x Gal(bar_s / s)` if and only if BOTH:
   (i) the action is tamely ramified (`P` acts trivially), AND
   (ii) the prime-to-l tame inertia `I_{t, != l}` acts trivially (unipotent / l-primary inertia).
2. **Sufficient condition — Semistable / unipotent monodromy (characteristic 0)**:
   Over any characteristic-0 field `E` (such as `Q_l`) and any associative unital `E`-algebra `A`
   (such as `End_{Q_l}(V)`), any element `T in A` that is BOTH unipotent (`(T - 1)^N = 0`) AND
   of finite order (`T^m = 1`, `m >= 1`) MUST equal `1`.
   Consequently, whenever inertia acts unipotently (e.g. semistable reduction `X -> S`), every
   finite-order element of `I` (in particular every element of finite-quotient wild inertia `P`
   and prime-to-l tame inertia `I_{t, != l}`) acts trivially, so the `G`-action automatically
   factors through `Z_l(1) |x Gal(bar_s / s)`.
3. **Positive semistable witness (Tate-curve / nodal Frobenius-monodromy relation)**:
   For every `q >= 2` and every characteristic-0 field `E`, the 2x2 matrices
   `tau = [[1, 1], [0, 1]]` and `phi = [[q, 0], [0, 1]]` satisfy the exact semidirect-product
   relation `phi * tau * phi^{-1} = tau^q`, with `(tau - I_2)^2 = 0` and `tau != I_2`.
4. **Sharpness counterexamples (both tame and l-primary hypotheses are strictly necessary)**:
   - (a) **Tame but non-l-primary (Kummer cover, `d = 2`, `l = 3`)**: on `G_kum = Z/2Z x Z/3Z`
     with trivial wild inertia, the quadratic Kummer character is tamely ramified yet does NOT
     factor through `G_kum ->> Z/3Z`;
   - (b) **Wildly ramified (Artin-Schreier cover, `p = 3`, `l = 2`)**: over every characteristic-0
     field `E`, the companion matrix `A = [[0, -1], [1, -1]]` satisfies `A^3 = I_2` and `A != I_2`,
     yielding a nontrivial wild-inertia `Z/3Z`-action that cannot factor through any quotient
     killing wild inertia.
-/

namespace OMA.S_mo_409826

/-! ## 1. Groups, Split-Surjective Exact Sequences, and Factorization -/

/-- A concrete group. -/
structure GroupData where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_left_inv : ∀ a, mul (inv a) a = one

/-- A group homomorphism. -/
structure GroupHom (G H : GroupData) where
  toFun : G.Carrier → H.Carrier
  map_mul : ∀ x y, toFun (G.mul x y) = H.mul (toFun x) (toFun y)

/-- A short exact sequence `1 -> K -i-> G -pi-> Q -> 1` equipped with a set-theoretic section
    `sec : Q -> G` of `pi` (modeling `1 -> K_l -> G -> Z_l(1) |x Gal(bar_s/s) -> 1`). -/
structure ExactSeqWithSec where
  K : GroupData
  G : GroupData
  Q : GroupData
  ι : GroupHom K G
  π : GroupHom G Q
  sec : Q.Carrier → G.Carrier
  π_sec : ∀ q, π.toFun (sec q) = q
  π_ι : ∀ k, π.toFun (ι.toFun k) = Q.one
  exact : ∀ g, π.toFun g = Q.one → ∃ k, ι.toFun k = g

/-- A homomorphism `rho : G -> H` factors through `pi : G -> Q`. -/
def FactorsThrough {G Q H : GroupData} (π : GroupHom G Q) (ρ : GroupHom G H) : Prop :=
  ∃ ρbar : GroupHom Q H, ∀ g, ρbar.toFun (π.toFun g) = ρ.toFun g

/-- Decomposition of the kernel `K` into wild inertia `P` and prime-to-l tame inertia `T_prim`. -/
structure InertiaKernelSplit (S : ExactSeqWithSec) where
  P : GroupData
  Tprim : GroupData
  embP : GroupHom P S.K
  embT : GroupHom Tprim S.K
  gen : ∀ k : S.K.Carrier, ∃ (p : P.Carrier) (t : Tprim.Carrier),
    k = S.K.mul (embP.toFun p) (embT.toFun t)

/-! ## 2. Characteristic-0 Fields, Unital Algebras, and Unipotent + Finite-Order Vanishing -/

/-- A commutative field of characteristic 0 (with explicit `natCast`). -/
structure CharZeroFieldData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  char_zero : ∀ m : Nat, 0 < m →
    Nat.rec zero (fun _ acc => add acc one) m ≠ zero

/-- Canonical embedding `Nat -> E`. -/
def natCastF (E : CharZeroFieldData) : Nat → E.Carrier
  | 0 => E.zero
  | n + 1 => E.add (natCastF E n) E.one

/-- An associative unital `E`-algebra (modeling `End_E(V)`). -/
structure UnitalEAlg (E : CharZeroFieldData) where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  smul : E.Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  one_smul : ∀ x, smul E.one x = x
  mul_smul : ∀ r s x, smul (E.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (E.add r s) x = add (smul r x) (smul s x)
  smul_mul_left : ∀ r x y, mul (smul r x) y = smul r (mul x y)
  smul_mul_right : ∀ r x y, mul x (smul r y) = smul r (mul x y)

/-- Natural-number power `a^n` in an associative unital `E`-algebra. -/
def algPow {E : CharZeroFieldData} (A : UnitalEAlg E) (a : A.Carrier) : Nat → A.Carrier
  | 0 => A.one
  | n + 1 => A.mul a (algPow A a n)

/-! ## 3. Concrete 2x2 Matrices for Semistable & Wildly Ramified Witnesses -/

/-- Concrete 2x2 matrices over `E`. -/
structure Mat2 (E : CharZeroFieldData) where
  a : E.Carrier
  b : E.Carrier
  c : E.Carrier
  d : E.Carrier

/-- Identity 2x2 matrix. -/
def mat2One (E : CharZeroFieldData) : Mat2 E :=
  ⟨E.one, E.zero, E.zero, E.one⟩

/-- Zero 2x2 matrix. -/
def mat2Zero (E : CharZeroFieldData) : Mat2 E :=
  ⟨E.zero, E.zero, E.zero, E.zero⟩

/-- Addition of 2x2 matrices. -/
def mat2Add {E : CharZeroFieldData} (x y : Mat2 E) : Mat2 E :=
  ⟨E.add x.a y.a, E.add x.b y.b, E.add x.c y.c, E.add x.d y.d⟩

/-- Negation of 2x2 matrices. -/
def mat2Neg {E : CharZeroFieldData} (x : Mat2 E) : Mat2 E :=
  ⟨E.neg x.a, E.neg x.b, E.neg x.c, E.neg x.d⟩

/-- Multiplication of 2x2 matrices. -/
def mat2Mul {E : CharZeroFieldData} (x y : Mat2 E) : Mat2 E :=
  ⟨E.add (E.mul x.a y.a) (E.mul x.b y.c),
   E.add (E.mul x.a y.b) (E.mul x.b y.d),
   E.add (E.mul x.c y.a) (E.mul x.d y.c),
   E.add (E.mul x.c y.b) (E.mul x.d y.d)⟩

/-- Natural-number power of a 2x2 matrix. -/
def mat2Pow {E : CharZeroFieldData} (x : Mat2 E) : Nat → Mat2 E
  | 0 => mat2One E
  | n + 1 => mat2Mul x (mat2Pow x n)

/-- Unipotent Tate-curve monodromy generator `tau = [[1, 1], [0, 1]]`. -/
def tateTau (E : CharZeroFieldData) : Mat2 E :=
  ⟨E.one, E.one, E.zero, E.one⟩

/-- Frobenius matrix `phi = [[q, 0], [0, 1]]` for residue cardinality `q >= 2`. -/
def tatePhi (E : CharZeroFieldData) (q : Nat) : Mat2 E :=
  ⟨natCastF E q, E.zero, E.zero, E.one⟩

/-- Inverse Frobenius matrix `phi^{-1} = [[q^{-1}, 0], [0, 1]]`. -/
def tatePhiInv (E : CharZeroFieldData) (q : Nat) : Mat2 E :=
  ⟨E.inv (natCastF E q), E.zero, E.zero, E.one⟩

/-- Order-3 Artin-Schreier wild-inertia companion matrix `A = [[0, -1], [1, -1]]`. -/
def wildMat3 (E : CharZeroFieldData) : Mat2 E :=
  ⟨E.zero, E.neg E.one, E.one, E.neg E.one⟩

/-! ## 4. Concrete Kummer Finite-Quotient Group Model (`Z/2Z x Z/3Z`) -/

/-- Concrete group `Z/2Z` (prime-to-3 tame inertia). -/
def z2Grp : GroupData where
  Carrier := Bool
  one := false
  mul := xor
  inv x := x
  mul_assoc := by decide
  one_mul := by decide
  mul_left_inv := by decide

/-- Concrete group `Z/3Z` (3-tame inertia quotient). -/
def z3Grp : GroupData where
  Carrier := Fin 3
  one := ⟨0, by decide⟩
  mul a b := ⟨(a.1 + b.1) % 3, Nat.mod_lt _ (by decide)⟩
  inv a := ⟨(3 - a.1) % 3, Nat.mod_lt _ (by decide)⟩
  mul_assoc := by decide
  one_mul := by decide
  mul_left_inv := by decide

/-- Direct product `Z/2Z x Z/3Z` modeling tame inertia `I_{t, != 3} x I_{t, 3}`. -/
def kummerGrp : GroupData where
  Carrier := Bool × Fin 3
  one := (false, ⟨0, by decide⟩)
  mul x y := (xor x.1 y.1, z3Grp.mul x.2 y.2)
  inv x := (x.1, z3Grp.inv x.2)
  mul_assoc := by rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩; exact Prod.ext (z2Grp.mul_assoc a1 b1 c1) (z3Grp.mul_assoc a2 b2 c2)
  one_mul := by rintro ⟨a1, a2⟩; exact Prod.ext (z2Grp.one_mul a1) (z3Grp.one_mul a2)
  mul_left_inv := by rintro ⟨a1, a2⟩; exact Prod.ext (z2Grp.mul_left_inv a1) (z3Grp.mul_left_inv a2)

/-- Projection `pi_3 : Z/2Z x Z/3Z ->> Z/3Z` onto the 3-tame quotient. -/
def kummerProj3 : GroupHom kummerGrp z3Grp where
  toFun x := x.2
  map_mul _ _ := rfl

/-- Quadratic Kummer character `rho_kum : Z/2Z x Z/3Z -> Z/2Z` (`(a, b) |-> a`). -/
def kummerChar : GroupHom kummerGrp z2Grp where
  toFun x := x.1
  map_mul _ _ := rfl

/-! ## 5. Main Theorem -/

/--
Complete first-principles formalization of MathOverflow 409826:

1. **Part 1 (Exact Factorization Criterion Through `Z_l(1) |x Gal(bar_s / s)`)**:
   For any exact sequence `1 -> K_l -> G -pi-> Q -> 1` (with section) and any representation
   `rho : G -> H`:
   - `FactorsThrough pi rho <-> ∀ k, rho(iota k) = 1`;
   - Whenever `K_l` is generated by wild inertia `P` and prime-to-l tame inertia `T_prim`
     (`InertiaKernelSplit S`), `FactorsThrough pi rho` holds if and only if BOTH `P` acts
     trivially AND `T_prim` acts trivially.

2. **Part 2 (Semistable / Unipotent Monodromy Vanishing Theorem in Characteristic 0)**:
   Over any characteristic-0 field `E` and any associative unital `E`-algebra `A`:
   - Every element `T in A` that is both unipotent (`(T - 1)^N = 0`) and of finite order
     (`T^m = 1`, `m >= 1`) satisfies `T = 1`;
   - Consequently, if every element of `K_l` has finite order in `G` and `rho(K_l)` acts
     unipotently in `A`, then `rho` acts trivially on `K_l` (hence factors through `Q`).

3. **Part 3 (Positive Semistable Witness: Frobenius-Monodromy Semidirect Product)**:
   For every characteristic-0 field `E` and every residue cardinality `q >= 2`:
   - `tatePhi E q * tatePhiInv E q = I_2` and `tatePhiInv E q * tatePhi E q = I_2`;
   - `tatePhi E q * tateTau E * tatePhiInv E q = (tateTau E)^q`;
   - `(tateTau E - I_2)^2 = 0` (unipotent of index 2) and `tateTau E != I_2`.

4. **Part 4 (Sharpness Counterexamples — Tame Alone Is Insufficient; Wild Fails)**:
   - (a) **Tame non-l-primary Kummer counterexample**: `kummerChar : Z/2Z x Z/3Z -> Z/2Z`
     does NOT factor through `kummerProj3 : Z/2Z x Z/3Z ->> Z/3Z`;
   - (b) **Wildly ramified Artin-Schreier counterexample (`p = 3`)**: over every
     characteristic-0 field `E`, `wildMat3 E` has order 3 (`(wildMat3 E)^3 = I_2`) and
     `wildMat3 E != I_2`, so it cannot act trivially on wild inertia `Z/3Z`.
-/
theorem main :
    -- Part 1: Exact factorization criterion & wild + prime-to-l tame decomposition
    (∀ (S : ExactSeqWithSec) (H : GroupData) (ρ : GroupHom S.G H),
      (FactorsThrough S.π ρ ↔ ∀ k : S.K.Carrier, ρ.toFun (S.ι.toFun k) = H.one) ∧
      (∀ (sp : InertiaKernelSplit S),
        FactorsThrough S.π ρ ↔
          (∀ p : sp.P.Carrier, ρ.toFun (S.ι.toFun (sp.embP.toFun p)) = H.one) ∧
          (∀ t : sp.Tprim.Carrier, ρ.toFun (S.ι.toFun (sp.embT.toFun t)) = H.one))) ∧
    -- Part 2: Unipotent + finite-order vanishing in any char-0 unital algebra
    (∀ (E : CharZeroFieldData) (A : UnitalEAlg E) (T : A.Carrier) (m N : Nat),
      0 < m →
      algPow A T m = A.one →
      algPow A (A.add T (A.neg A.one)) N = A.zero →
      T = A.one) ∧
    -- Part 3: Concrete semistable Frobenius-monodromy witness phi * tau * phi^{-1} = tau^q
    (∀ (E : CharZeroFieldData) (q : Nat),
      0 < q →
      mat2Mul (tatePhi E q) (tatePhiInv E q) = mat2One E ∧
      mat2Mul (tatePhiInv E q) (tatePhi E q) = mat2One E ∧
      mat2Mul (mat2Mul (tatePhi E q) (tateTau E)) (tatePhiInv E q) = mat2Pow (tateTau E) q ∧
      mat2Pow (mat2Add (tateTau E) (mat2Neg (mat2One E))) 2 = mat2Zero E ∧
      tateTau E ≠ mat2One E) ∧
    -- Part 4: Sharpness counterexamples (Kummer tame non-l-primary & Artin-Schreier wild)
    (¬ FactorsThrough kummerProj3 kummerChar ∧
     (∀ E : CharZeroFieldData,
       mat2Pow (wildMat3 E) 3 = mat2One E ∧ wildMat3 E ≠ mat2One E)) := by
  sorry

end OMA.S_mo_409826
