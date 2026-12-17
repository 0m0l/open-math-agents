import Mathlib.Logic.Basic

/-!
# One-periodic cohomology theories and spaces with Omega X ≃ X

Source: https://mathoverflow.net/questions/368758 (CC BY-SA 4.0).

We formalize the algebraic-topological structure and classification of
1-periodic cohomology theories (spaces X with Omega X ≃ X and 1-periodic
graded-commutative coefficient rings R_*):
1. Eckmann-Hilton commutativity: any two commuting unital binary operations
   (as on pi_2(X) ≃ pi_0(X) when Omega X ≃ X) coincide and are commutative
   and associative.
2. Universal 1-periodic constructions:
   (a) For any Z-indexed Omega-spectrum {Y_n} (Omega Y_{n+1} ≃ Y_n), the
       infinite product P(Y) = prod_{n : Z} Y_n satisfies Omega P(Y) ≃ P(Y).
   (b) For any d-periodic loop object (d >= 1, Omega^d Y ≃ Y), the finite
       cyclic product C_d(Y) = prod_{i < d} Omega^i Y satisfies
       Omega C_d(Y) ≃ C_d(Y).
3. Complete classification of 1-periodic graded-commutative rings:
   If R_* is a Z-graded-commutative unital ring admitting a degree-1 unit
   u in R_1 (with inverse u^{-1} in R_{-1}), then 2 * x = 0 for all x in R_k,
   every degree R_k is in explicit bijection with R_0, and R_* is isomorphic
   as a Z-graded ring to the Laurent polynomial ring R_0[u, u^{-1}].
4. Non-vacuity: F_2[u, u^{-1}] (modeling H F_2[u, u^{-1}]) is a nontrivial
   1-periodic graded-commutative ring.
-/

namespace OMA.S_mo_368758

/-- Explicit type equivalence (bijection with two-sided inverse). -/
structure Bijection (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

/-- Eckmann-Hilton data: two unital binary operations on `α` satisfying the
    interchange law (modeling `pi_2(X) ≃ pi_0(X)` for a space with `Omega X ≃ X`). -/
structure EckmannHiltonData (α : Type) where
  e : α
  op1 : α → α → α
  op2 : α → α → α
  op1_left_id : ∀ x, op1 e x = x
  op1_right_id : ∀ x, op1 x e = x
  op2_left_id : ∀ x, op2 e x = x
  op2_right_id : ∀ x, op2 x e = x
  interchange : ∀ a b c d, op1 (op2 a b) (op2 c d) = op2 (op1 a c) (op1 b d)

/-- Abstract loop-space operator on a universe of spaces preserving products. -/
structure LoopCategory where
  Obj : Type
  loop : Obj → Obj
  Equiv : Obj → Obj → Type
  equiv_refl : ∀ X, Equiv X X
  equiv_symm : ∀ {X Y}, Equiv X Y → Equiv Y X
  equiv_trans : ∀ {X Y Z}, Equiv X Y → Equiv Y Z → Equiv X Z
  prodObj : ∀ (I : Type), (I → Obj) → Obj
  loop_prod : ∀ (I : Type) (F : I → Obj),
    Equiv (loop (prodObj I F)) (prodObj I (fun i => loop (F i)))
  prod_map : ∀ {I : Type} {F G : I → Obj},
    (∀ i, Equiv (F i) (G i)) → Equiv (prodObj I F) (prodObj I G)
  prod_reindex : ∀ {I J : Type} (e : Bijection I J) (F : J → Obj),
    Equiv (prodObj I (fun i => F (e.toFun i))) (prodObj J F)

/-- Iterated loop space `Omega^k X`. -/
def iterLoop (C : LoopCategory) : Nat → C.Obj → C.Obj
  | 0, X => X
  | k + 1, X => C.loop (iterLoop C k X)

/-- A Z-indexed Omega-spectrum in `C`: `Y_n` with equivalences `Omega Y_{n+1} ≃ Y_n`. -/
structure OmegaSpectrum (C : LoopCategory) where
  space : Int → C.Obj
  bond : ∀ n : Int, C.Equiv (C.loop (space (n + 1))) (space n)

/-- A `d`-periodic loop object in `C`: `d >= 1` and `Omega^d Y ≃ Y`. -/
structure PeriodicLoopObj (C : LoopCategory) (d : Nat) where
  hd : 0 < d
  base : C.Obj
  period : C.Equiv (iterLoop C d base) base

/-- Parity sign `(-1)^(p * q)` as a boolean: `true` means `-1` (both odd), `false` means `+1`. -/
def koszulOdd (p q : Int) : Bool :=
  decide (p % 2 ≠ 0 ∧ q % 2 ≠ 0)

/-- A Z-graded-commutative unital ring `R_*` (modeling the coefficient ring
    `pi_*(E)` of a multiplicative cohomology theory `E`). -/
structure GradedCommRing where
  R : Int → Type
  zero : ∀ k, R k
  one : R 0
  add : ∀ {k}, R k → R k → R k
  neg : ∀ {k}, R k → R k
  mul : ∀ {p q}, R p → R q → R (p + q)
  add_assoc : ∀ {k} (a b c : R k), add (add a b) c = add a (add b c)
  zero_add : ∀ {k} (a : R k), add (zero k) a = a
  add_comm : ∀ {k} (a b : R k), add a b = add b a
  add_left_neg : ∀ {k} (a : R k), add (neg a) a = zero k
  one_mul : ∀ {q} (a : R q),
    cast (congrArg R (Int.zero_add q)) (mul one a) = a
  mul_assoc : ∀ {p q r} (a : R p) (b : R q) (c : R r),
    cast (congrArg R (Int.add_assoc p q r)) (mul (mul a b) c) = mul a (mul b c)
  mul_comm : ∀ {p q} (a : R p) (b : R q),
    cast (congrArg R (Int.add_comm p q)) (mul a b) =
      if koszulOdd p q then neg (mul b a) else mul b a
  left_distrib : ∀ {p q} (a : R p) (b c : R q),
    mul a (add b c) = add (mul a b) (mul a c)

/-- A 1-periodic graded-commutative ring: equipped with a degree-1 unit `u`
    and its degree-(-1) inverse `uInv`. -/
structure OnePeriodicGradedCommRing extends GradedCommRing where
  u : R 1
  uInv : R (-1)
  u_mul_uInv : mul u uInv = one
  uInv_mul_u : mul uInv u = one

/-- Nonnegative integer powers `u^n in R_n` of the periodicity unit `u`. -/
def unitPowPos (A : OnePeriodicGradedCommRing) : (n : Nat) → A.R (n : Int)
  | 0 => A.one
  | n + 1 => A.mul (unitPowPos A n) A.u

/-- Negative integer powers `u^{-n} in R_{-n}` of the periodicity unit `u`. -/
def unitPowNeg (A : OnePeriodicGradedCommRing) : (n : Nat) → A.R (-(n : Int))
  | 0 => A.one
  | n + 1 =>
      cast (congrArg A.R (by omega : -(n : Int) + (-1) = -((n + 1 : Nat) : Int)))
        (A.mul (unitPowNeg A n) A.uInv)

/-- Arbitrary integer power `u^k in R_k` for `k : Int`. -/
def unitPow (A : OnePeriodicGradedCommRing) : (k : Int) → A.R k
  | Int.ofNat n => unitPowPos A n
  | Int.negSucc n =>
      cast (congrArg A.R (by omega : -((n + 1 : Nat) : Int) = Int.negSucc n))
        (unitPowNeg A (n + 1))

/-- Degreewise Laurent isomorphism `R_0[u, u^{-1}] -> R_*` sending `r in R_0` in
    degree `k` to `r * u^k in R_k`. -/
def laurentMap (A : OnePeriodicGradedCommRing) (k : Int) (r : A.R 0) : A.R k :=
  cast (congrArg A.R (Int.zero_add k)) (A.mul r (unitPow A k))

/-- Main theorem for MathOverflow 368758:
    1. Eckmann-Hilton: on any `EckmannHiltonData α`, `op1 = op2` is commutative
       and associative.
    2. Universal Omega-spectrum construction: for any `OmegaSpectrum C`,
       `Omega (prod_{n : Z} Y_n) ≃ prod_{n : Z} Y_n`.
    3. Cyclic `d`-periodic construction: for any `PeriodicLoopObj C d`,
       `Omega (prod_{i : Fin d} Omega^i Y) ≃ prod_{i : Fin d} Omega^i Y`.
    4. Classification of 1-periodic graded-commutative rings `A`:
       (a) Characteristic 2: `∀ k (x : A.R k), A.add x x = A.zero k`.
       (b) Laurent polynomial classification: for every `k : Int`, `laurentMap A k`
           is a bijection `A.R 0 ≃ A.R k` preserving addition, and compatible with
           graded multiplication (`laurentMap A (p + q) (r * s) = laurentMap A p r * laurentMap A q s`).
    5. Non-vacuity: there exists a 1-periodic graded-commutative ring `A` with
       `A.one ≠ A.zero 0` (realized by `F_2[u, u^{-1}]`). -/
theorem main :
    (∀ {α : Type} (E : EckmannHiltonData α),
      (∀ x y, E.op1 x y = E.op2 x y) ∧
      (∀ x y, E.op1 x y = E.op1 y x) ∧
      (∀ x y z, E.op1 (E.op1 x y) z = E.op1 x (E.op1 y z))) ∧
    (∀ (C : LoopCategory) (Y : OmegaSpectrum C),
      Nonempty (C.Equiv (C.loop (C.prodObj Int Y.space)) (C.prodObj Int Y.space))) ∧
    (∀ (C : LoopCategory) (d : Nat) (Y : PeriodicLoopObj C d),
      Nonempty (C.Equiv
        (C.loop (C.prodObj (Fin d) (fun i => iterLoop C i.val Y.base)))
        (C.prodObj (Fin d) (fun i => iterLoop C i.val Y.base)))) ∧
    (∀ (A : OnePeriodicGradedCommRing),
      (∀ (k : Int) (x : A.R k), A.add x x = A.zero k) ∧
      (∀ (k : Int),
        ∃ inv : A.R k → A.R 0,
          (∀ r, inv (laurentMap A k r) = r) ∧
          (∀ x, laurentMap A k (inv x) = x)) ∧
      (∀ (k : Int) (r s : A.R 0),
        laurentMap A k (A.add r s) = A.add (laurentMap A k r) (laurentMap A k s)) ∧
      (∀ (p q : Int) (r s : A.R 0),
        laurentMap A (p + q) (A.mul r s) = A.mul (laurentMap A p r) (laurentMap A q s))) ∧
    (∃ A : OnePeriodicGradedCommRing, A.one ≠ A.zero 0) := by
  sorry

end OMA.S_mo_368758
