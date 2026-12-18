import Mathlib.Init

namespace OMA.S_mo_420727

/-- Apply a Boolean Koszul sign (true = negate, false = identity) in an additive group. -/
def signAct {α : Type} (neg : α → α) (s : Bool) (x : α) : α :=
  if s then neg x else x

/-- A Z/2-graded commutative Batalin-Vilkovisky (BV) algebra, modeling the
algebraic structure induced by the S¹-action on THH(R) for an E∞-ring R
(and on H_*(LM) in Chas-Sullivan string topology). -/
structure BVAlgebra where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  delta : Carrier → Carrier
  isHom : Bool → Carrier → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  hom_zero : ∀ p, isHom p zero
  hom_one : isHom false one
  hom_add : ∀ {p a b}, isHom p a → isHom p b → isHom p (add a b)
  hom_neg : ∀ {p a}, isHom p a → isHom p (neg a)
  hom_mul : ∀ {p q a b}, isHom p a → isHom q b → isHom (xor p q) (mul a b)
  hom_delta : ∀ {p a}, isHom p a → isHom (!p) (delta a)
  mul_comm_graded :
    ∀ {p q a b}, isHom p a → isHom q b → mul b a = signAct neg (p && q) (mul a b)
  delta_add : ∀ a b, delta (add a b) = add (delta a) (delta b)
  delta_one : delta one = zero
  delta_sq : ∀ a, delta (delta a) = zero
  delta_second_order :
    ∀ {p q r a b c}, isHom p a → isHom q b → isHom r c →
      add (delta (mul (mul a b) c))
        (add (mul (delta a) (mul b c))
          (add (signAct neg p (mul a (mul (delta b) c)))
            (signAct neg (xor p q) (mul (mul a b) (delta c))))) =
      add (mul (delta (mul a b)) c)
        (add (signAct neg p (mul a (delta (mul b c))))
          (signAct neg (q && !p) (mul b (delta (mul a c)))))

/-- The Chas-Sullivan / BV Gerstenhaber bracket derived from the circle-action
BV operator delta on homogeneous elements of parity p:
{a, b} = (-1)^|a| (Δ(ab) - Δ(a)b - (-1)^|a| a Δ(b)). -/
def bvBracket (A : BVAlgebra) (p : Bool) (a b : A.Carrier) : A.Carrier :=
  signAct A.neg p
    (A.add (A.delta (A.mul a b))
      (A.neg (A.add (A.mul (A.delta a) b) (signAct A.neg p (A.mul a (A.delta b))))))

/-- String topology operations from the S¹-action on THH(R) (Getzler / Chas-Sullivan):
For every BV algebra A, the derived bracket {a, b} makes A into a Gerstenhaber algebra:
(1) Homogeneity: {a, b} has shifted parity xor (!p) q.
(2) Graded antisymmetry: {b, a} = -(-1)^((|a|+1)(|b|+1)) {a, b}.
(3) Graded Leibniz rule: {a, bc} = {a, b}c + (-1)^((|a|+1)|b|) b{a, c}.
(4) Delta is a graded derivation of the bracket:
    Δ({a, b}) = {Δa, b} + (-1)^(|a|+1) {a, Δb}.
(5) Graded Jacobi identity:
    {a, {b, c}} = {{a, b}, c} + (-1)^((|a|+1)(|b|+1)) {b, {a, c}}.
(6) Non-vacuity witness: there exists a BV algebra A with homogeneous elements a, b
    such that the derived Chas-Sullivan bracket {a, b} is strictly nonzero. -/
theorem main :
    (∀ (A : BVAlgebra) {p q : Bool} {a b : A.Carrier},
      A.isHom p a → A.isHom q b →
      A.isHom (xor (!p) q) (bvBracket A p a b)) ∧
    (∀ (A : BVAlgebra) {p q : Bool} {a b : A.Carrier},
      A.isHom p a → A.isHom q b →
      bvBracket A q b a = A.neg (signAct A.neg (!p && !q) (bvBracket A p a b))) ∧
    (∀ (A : BVAlgebra) {p q r : Bool} {a b c : A.Carrier},
      A.isHom p a → A.isHom q b → A.isHom r c →
      bvBracket A p a (A.mul b c) =
        A.add (A.mul (bvBracket A p a b) c)
          (signAct A.neg (!p && q) (A.mul b (bvBracket A p a c)))) ∧
    (∀ (A : BVAlgebra) {p q : Bool} {a b : A.Carrier},
      A.isHom p a → A.isHom q b →
      A.delta (bvBracket A p a b) =
        A.add (bvBracket A (!p) (A.delta a) b)
          (signAct A.neg (!p) (bvBracket A p a (A.delta b)))) ∧
    (∀ (A : BVAlgebra) {p q r : Bool} {a b c : A.Carrier},
      A.isHom p a → A.isHom q b → A.isHom r c →
      bvBracket A p a (bvBracket A q b c) =
        A.add (bvBracket A (xor (!p) q) (bvBracket A p a b) c)
          (signAct A.neg (!p && !q) (bvBracket A q b (bvBracket A p a c)))) ∧
    (∃ (A : BVAlgebra) (p q : Bool) (a b : A.Carrier),
      A.isHom p a ∧ A.isHom q b ∧ bvBracket A p a b ≠ A.zero) := by
  sorry

end OMA.S_mo_420727
