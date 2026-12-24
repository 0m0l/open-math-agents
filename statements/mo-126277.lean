import Mathlib.Logic.Basic

namespace OMA.S_mo_126277

/-- Field with decidable equality for Dedekind's linear independence of characters
    on the constant term of an Eisenstein series. -/
structure Field where
  K : Type
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ x y z : K, add (add x y) z = add x (add y z)
  zero_add : ∀ x : K, add zero x = x
  neg_add : ∀ x : K, add (neg x) x = zero
  add_comm : ∀ x y : K, add x y = add y x
  mul_assoc : ∀ x y z : K, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x : K, mul one x = x
  mul_comm : ∀ x y : K, mul x y = mul y x
  left_distrib : ∀ x y z : K, mul x (add y z) = add (mul x y) (mul x z)
  inv_mul : ∀ x : K, x ≠ zero → mul (inv x) x = one
  zero_ne_one : zero ≠ one

/-- Multiplicative monoid (modeling the split torus A(R)^0 or M(A)). -/
structure Monoid where
  M : Type
  one : M
  mul : M → M → M
  mul_assoc : ∀ x y z : M, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x : M, mul one x = x

/-- A multiplicative character chi : M -> K^x. -/
structure Character (M : Monoid) (F : Field) where
  toFun : M.M → F.K
  map_one : toFun M.one = F.one
  map_mul : ∀ x y : M.M, toFun (M.mul x y) = F.mul (toFun x) (toFun y)
  map_ne_zero : ∀ x : M.M, toFun x ≠ F.zero

/-- Finite linear combination sum_{i=0}^{n-1} c_i * chi_i(a) in F. -/
def charSum (M : Monoid) (F : Field) :
    (n : Nat) → (Fin n → F.K) → (Fin n → Character M F) → M.M → F.K
  | 0, _, _, _ => F.zero
  | n + 1, c, χ, a =>
      F.add
        (charSum M F n (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          (fun i => χ ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) a)
        (F.mul (c ⟨n, Nat.lt_succ_self n⟩) ((χ ⟨n, Nat.lt_succ_self n⟩).toFun a))

/-- Pairwise distinctness of a finite family of characters. -/
def PairwiseDistinct {M : Monoid} {F : Field} {n : Nat} (χ : Fin n → Character M F) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∃ a : M.M, (χ i).toFun a ≠ (χ j).toFun a

/-- Constant term expansion of an Eisenstein series E_P(a) = sum_{w in W} c_w * chi_w(a)
    indexed by Fin (m + 1), where index 0 corresponds to the trivial Weyl element w = 1
    with leading coefficient c_0 = phi(1) != 0 and regular exponent chi_0 distinct
    from all chi_w (w != 0). -/
structure ConstantTermData (M : Monoid) (F : Field) (m : Nat) where
  coeff : Fin (m + 1) → F.K
  char : Fin (m + 1) → Character M F
  distinct : PairwiseDistinct char
  leading_ne_zero : coeff ⟨0, Nat.zero_lt_succ m⟩ ≠ F.zero

/-- Non-negative convergent series model over Q (represented by exact Int/Nat ratios
    with positive denominators): partial sums of a non-negative series f : Nat -> Int
    over a countable coset space P(k)\G(k) indexed by Nat. -/
def partialSumNat (f : Nat → Int) : Nat → Int
  | 0 => 0
  | N + 1 => partialSumNat f N + f N

/-- Rational-valued (or integer-scaled) upper/lower bound for absolute convergence:
    if f(n) >= 0 for all n and f(0) > 0, then every partial sum past index 0 is >= f(0) > 0,
    and any limit L >= partialSumNat f N for all N >= 1 satisfies L >= f(0) > 0. -/
def IsSeriesLimit (f : Nat → Int) (L : Int) : Prop :=
  ∀ N : Nat, N ≥ 1 → partialSumNat f N ≤ L

/-- Main theorem for mo-126277 (Is Eisenstein series not identically zero?):
    (1) Non-vanishing in the domain of absolute convergence for non-negative test
        functions phi >= 0 with phi(1) > 0:
        for any non-negative function f : Nat -> Int on P(k)\G(k) with f(0) = phi(1) > 0,
        every partial sum past the identity coset satisfies S_N >= f(0) > 0, and hence
        the Eisenstein series value E(1, phi) >= phi(1) > 0 is strictly positive.
    (2) Dedekind's Linear Independence of Characters:
        for any monoid M, field F, and pairwise distinct characters chi_0, ..., chi_{n-1},
        if sum_{i=0}^{n-1} c_i * chi_i(a) = 0 for all a in M, then c_i = 0 for all i.
    (3) Non-vanishing for arbitrary regular parameters via the Constant Term E_P:
        for any Eisenstein constant term expansion E_P(a) = sum_{w=0}^m c_w chi_w(a)
        with regular exponent (pairwise distinct chi_w) and c_0 = phi(1) != 0,
        there exists a in M such that E_P(a) != 0 (so the Eisenstein series is not
        identically zero). -/
theorem main :
    (∀ (f : Nat → Int), (∀ n : Nat, f n ≥ 0) → f 0 > 0 →
      (∀ N : Nat, N ≥ 1 → partialSumNat f N ≥ f 0) ∧
      (∀ L : Int, IsSeriesLimit f L → L > 0)) ∧
    (∀ (M : Monoid) (F : Field) (n : Nat) (c : Fin n → F.K) (χ : Fin n → Character M F),
      PairwiseDistinct χ →
      (∀ a : M.M, charSum M F n c χ a = F.zero) →
      ∀ i : Fin n, c i = F.zero) ∧
    (∀ (M : Monoid) (F : Field) (m : Nat) (E : ConstantTermData M F m),
      ∃ a : M.M, charSum M F (m + 1) E.coeff E.char a ≠ F.zero) := by
  sorry

end OMA.S_mo_126277
