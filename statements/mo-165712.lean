import Mathlib.Logic.Basic

namespace OMA.S_mo_165712

/-- A commutative ring of characteristic 2, modeling the mod-2 cohomology ring H*(M; Z/2). -/
structure F2Ring where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_self : ∀ a, add a a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  zero_mul : ∀ a, mul zero a = zero
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Finite sum ∑_{i=0}^{m-1} f(i) in an F2-ring. -/
def sumRange (R : F2Ring) : Nat → (Nat → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | m + 1, f => R.add (sumRange R m f) (f m)

/-- Degree-k Whitney sum product (u ∪ v)_k = ∑_{i=0}^{k} u_i * v_{k-i}. -/
def whitneySum (R : F2Ring) (u v : Nat → R.Carrier) (k : Nat) : R.Carrier :=
  sumRange R (k + 1) (fun i => R.mul (u i) (v (k - i)))

/-- Total Stiefel-Whitney class of a trivial real line bundle (e.g. pullback of TS^1). -/
def trivialLineSW (R : F2Ring) : Nat → R.Carrier
  | 0 => R.one
  | _ + 1 => R.zero

/-- Mod-2 Pontryagin class p_k(E) mod 2 = c_{2k}(E ⊗ C) mod 2 = w_{4k}(E ⊕ E). -/
def pontryaginMod2 (R : F2Ring) (w : Nat → R.Carrier) (k : Nat) : R.Carrier :=
  whitneySum R w w (4 * k)

/-- Stiefel-Whitney data of an oriented n-dimensional mapping torus M_f -> S^1,
whose tangent bundle splits as TM_f = T^vert M_f ⊕ pi*(TS^1) with rank(T^vert M_f) = n - 1. -/
structure OrientedMappingTorusSW (R : F2Ring) (n : Nat) where
  vert : Nat → R.Carrier
  vert_zero : vert 0 = R.one
  vert_rank : ∀ k, n ≤ k → vert k = R.zero
  total : Nat → R.Carrier
  bundle_split : ∀ k, total k = whitneySum R vert (trivialLineSW R) k
  oriented : total 1 = R.zero

/-- On any oriented n-dimensional mapping torus M_f -> S^1:
1. w(TM_f) = w(T^vert M_f) by stability under adding the trivial line bundle pi*(TS^1);
2. the top Stiefel-Whitney class w_n(TM_f) (and all higher w_k for k >= n) vanish;
3. for any Stiefel-Whitney class w in char 2, w_{2r+1}(E ⊕ E) = 0 and w_{2r}(E ⊕ E) = w_r(E)^2;
4. the mod-2 Pontryagin classes satisfy p_k(TM_f) mod 2 = w_{2k}(TM_f)^2 and vanish for 2k >= n. -/
theorem main :
    (∀ (R : F2Ring) (n : Nat) (M : OrientedMappingTorusSW R n) (k : Nat),
      M.total k = M.vert k) ∧
    (∀ (R : F2Ring) (n : Nat) (M : OrientedMappingTorusSW R n) (k : Nat),
      n ≤ k → M.total k = R.zero) ∧
    (∀ (R : F2Ring) (w : Nat → R.Carrier) (r : Nat),
      whitneySum R w w (2 * r + 1) = R.zero ∧
      whitneySum R w w (2 * r) = R.mul (w r) (w r)) ∧
    (∀ (R : F2Ring) (n : Nat) (M : OrientedMappingTorusSW R n) (k : Nat),
      pontryaginMod2 R M.total k = R.mul (M.total (2 * k)) (M.total (2 * k)) ∧
      (n ≤ 2 * k → pontryaginMod2 R M.total k = R.zero)) := by
  sorry

end OMA.S_mo_165712
