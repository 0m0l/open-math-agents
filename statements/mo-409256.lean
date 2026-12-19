import Mathlib.Algebra.Ring.Defs

/-!
# Problem mo-409256: Drinfel'd polynomials for evaluation representations of U_q(L g)

For type A_n (g = sl_{n+1}), Jimbo's evaluation homomorphism ev_a : U_q(L sl_{n+1}) -> U_q(sl_{n+1})
pulls back every finite-dimensional irreducible module L(lambda) with dominant integral weight
lambda (represented by a weakly decreasing integer tuple lam : Fin (n + 1) -> Int with Dynkin
labels m_i = lam_i - lam_{i+1} >= 0) to a simple U_q(L sl_{n+1})-module ev_a^* L(lambda).

We formalize from first principles over any commutative ring R with invertible parameters q, a:
1. The polynomial ring R[u] (represented as coefficient sequences Nat -> R with Cauchy convolution
   polyMul, scaling polySmul, dilation polyDilate, evaluation polyEval, and monic Y-products
   drinfeldProd of Y_x(u) = u - x) satisfies commutative ring laws, dilation multiplicativity,
   and concatenation multiplicativity corresponding to tensor products of l-highest weight modules.
2. The i-th Drinfel'd polynomial P_i(u) of ev_a^* L(lambda) is the q^2-string product of length
   m_i = lam_i - lam_{i+1} with roots exclusively in the q-lattice a^{-1} q^Z, and satisfies the
   exact Drinfel'd-Jimbo polynomial functional equation in R[u]:
     (q^{-lam_{i+1}} q^{c_i} u - a^{-1} q^{lam_{i+1}}) * (q^{m_i} P_i(q^{-1} u))
       = (q^{-lam_i} q^{c_i} u - a^{-1} q^{lam_i}) * P_i(q u).
3. Specialization to sl_2 (n = 1) recovers the symmetric q^2-string prod_{k=0}^{d-1} (u - a^{-1} q^{d-1-2k});
   specialization to Kirillov-Reshetikhin modules W_{m,a}^{(i)} = ev_a^* L(m omega_i) yields
   P_j(u) = 1 for j != i and a single q^2-string of length m at node i; and every evaluation module
   factors componentwise as a product of shifted Kirillov-Reshetikhin Drinfel'd tuples.
4. Nakajima quiver variety framing-space reading: at each vertex i, P_i(u) is monic of degree
   w_i = m_i = dim W_i, evaluates to the characteristic polynomial prod_{k < w_i} (u - T_i(k))
   of the equivariant framing action on W_i, and its subleading coefficient equals -tr(T_i).
-/

namespace OMA.S_mo_409256

section AlgebraHelpers

variable {R : Type*} [CommRing R]

/-- Finite sum sum_{k=0}^{n-1} f k in a commutative ring. -/
def sumNat : ℕ → (ℕ → R) → R
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

/-- Finite product prod_{k=0}^{n-1} f k in a commutative ring. -/
def prodNat : ℕ → (ℕ → R) → R
  | 0, _ => 1
  | n + 1, f => prodNat n f * f n

/-- Natural-number power x^n in a commutative ring. -/
def powNat (x : R) : ℕ → R
  | 0 => 1
  | n + 1 => powNat x n * x

/-- Integer power q^k using an explicit inverse qInv (with q * qInv = 1). -/
def zpowR (q qInv : R) : ℤ → R
  | Int.ofNat n => powNat q n
  | Int.negSucc n => powNat qInv (n + 1)

/-- Zero polynomial in R[u]. -/
def polyZero : ℕ → R := fun _ => 0

/-- Constant polynomial 1 in R[u]. -/
def polyOne : ℕ → R := fun k => if k = 0 then 1 else 0

/-- Pointwise addition of polynomials in R[u]. -/
def polyAdd (f g : ℕ → R) : ℕ → R := fun k => f k + g k

/-- Scalar multiplication of a polynomial in R[u]. -/
def polySmul (c : R) (f : ℕ → R) : ℕ → R := fun k => c * f k

/-- Cauchy convolution multiplication of polynomials in R[u]. -/
def polyMul (f g : ℕ → R) : ℕ → R :=
  fun k => sumNat (k + 1) (fun j => f j * g (k - j))

/-- Monic linear Drinfel'd factor Y_x(u) = u - x in R[u]. -/
def polyLinear (x : R) : ℕ → R :=
  fun k => if k = 0 then -x else if k = 1 then 1 else 0

/-- General linear polynomial a * u - b in R[u]. -/
def polyLinearAB (a b : R) : ℕ → R :=
  fun k => if k = 0 then -b else if k = 1 then a else 0

/-- Variable dilation p(c * u) in R[u]. -/
def polyDilate (c : R) (p : ℕ → R) : ℕ → R :=
  fun k => powNat c k * p k

/-- Evaluation of a polynomial truncated at degree d at u in R. -/
def polyEval (p : ℕ → R) (d : ℕ) (u : R) : R :=
  sumNat (d + 1) (fun k => p k * powNat u k)

/-- Monic Drinfel'd polynomial prod_{x in roots} (u - x) in R[u]. -/
def drinfeldProd : List R → (ℕ → R)
  | [] => polyOne
  | x :: xs => polyMul (polyLinear x) (drinfeldProd xs)

/-- Product of a list of polynomials in R[u]. -/
def polyListProd : List (ℕ → R) → (ℕ → R)
  | [] => polyOne
  | p :: ps => polyMul p (polyListProd ps)

/-- q^2-string of length m starting at x0: [x0, x0 * q^{-2}, ..., x0 * q^{-2(m-1)}]. -/
def qString (q qInv x0 : R) (m : ℕ) : List R :=
  (List.range m).map (fun (k : ℕ) => x0 * zpowR q qInv (-2 * Int.ofNat k))

/-- i-th Dynkin label m_i = lam_i - lam_{i+1} of a type A_n partition weight. -/
def dynkinLabel (n : ℕ) (lam : Fin (n + 1) → ℤ) (i : Fin n) : ℕ :=
  Int.toNat (lam ⟨i.1, Nat.lt_succ_of_lt i.2⟩ - lam ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)

/-- Equivariant weight of the k-th basis vector in the i-th Nakajima framing space W_i. -/
def nakajimaFramingWeight (q qInv aInv : R) (n : ℕ)
    (lam : Fin (n + 1) → ℤ) (c : Fin n → ℤ) (i : Fin n) (k : ℕ) : R :=
  aInv * zpowR q qInv (2 * lam ⟨i.1, Nat.lt_succ_of_lt i.2⟩ - c i - 1 - 2 * Int.ofNat k)

/-- Root list of the i-th Drinfel'd polynomial of the evaluation module ev_a^* L(lam). -/
def evalDrinfeldRoots (q qInv aInv : R) (n : ℕ)
    (lam : Fin (n + 1) → ℤ) (c : Fin n → ℤ) (i : Fin n) : List R :=
  qString q qInv
    (aInv * zpowR q qInv (2 * lam ⟨i.1, Nat.lt_succ_of_lt i.2⟩ - c i - 1))
    (dynkinLabel n lam i)

/-- i-th Drinfel'd polynomial P_i(u) of the type A_n evaluation module ev_a^* L(lam). -/
def evalDrinfeldPoly (q qInv aInv : R) (n : ℕ)
    (lam : Fin (n + 1) → ℤ) (c : Fin n → ℤ) (i : Fin n) : ℕ → R :=
  drinfeldProd (evalDrinfeldRoots q qInv aInv n lam c i)

/-- Partition weight for the Kirillov-Reshetikhin weight m * omega_i in type A_n. -/
def krPartition (n : ℕ) (i : Fin n) (m : ℕ) : Fin (n + 1) → ℤ :=
  fun j => if j.1 ≤ i.1 then (m : ℤ) else 0

/-- j-th Drinfel'd polynomial of the Kirillov-Reshetikhin evaluation module W_{m, a}^{(i)}. -/
def krDrinfeldPoly (q qInv aInv : R) (n : ℕ)
    (i : Fin n) (m : ℕ) (c : Fin n → ℤ) (j : Fin n) : ℕ → R :=
  evalDrinfeldPoly q qInv aInv n (krPartition n i m) c j

/-- Componentwise product of the shifted KR Drinfel'd tuples decomposing ev_a^* L(lam). -/
def krFactorProduct (q qInv aInv : R) (n : ℕ)
    (lam : Fin (n + 1) → ℤ) (c : Fin n → ℤ) (j : Fin n) : ℕ → R :=
  polyListProd ((List.finRange n).map (fun i =>
    krDrinfeldPoly q qInv
      (aInv * zpowR q qInv (2 * lam ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))
      n i (dynkinLabel n lam i) c j))

end AlgebraHelpers

/-- Main theorem for mo-409256: Drinfel'd polynomials of type A_n evaluation representations
of U_q(L sl_{n+1}), their exact Drinfel'd-Jimbo Cartan eigenvalue equation in R[u],
q-lattice root characterization, sl_2 and Kirillov-Reshetikhin specializations,
KR tensor-product factorization, and Nakajima quiver variety framing reading. -/
theorem main :
    -- (1) Polynomial ring R[u] laws, dilation homomorphism, and Drinfel'd tensor multiplicativity
    (∀ (R : Type) [CommRing R] (f g h : ℕ → R) (c : R) (l₁ l₂ : List R),
      polyMul f g = polyMul g f ∧
      polyMul (polyMul f g) h = polyMul f (polyMul g h) ∧
      polyMul polyOne f = f ∧
      polyMul polyZero f = polyZero ∧
      polyMul f (polyAdd g h) = polyAdd (polyMul f g) (polyMul f h) ∧
      polyDilate c polyOne = polyOne ∧
      polyDilate c (polyMul f g) = polyMul (polyDilate c f) (polyDilate c g) ∧
      drinfeldProd (l₁ ++ l₂) = polyMul (drinfeldProd l₁) (drinfeldProd l₂)) ∧
    -- (2) Exact Drinfel'd-Jimbo Cartan eigenvalue equation in R[u] and q-lattice roots
    (∀ (R : Type) [CommRing R] (q qInv aInv : R)
      (_hq : q * qInv = 1) (n : ℕ) (lam : Fin (n + 1) → ℤ)
      (_hdom : ∀ i : Fin n, lam ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ≤ lam ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      (c : Fin n → ℤ) (i : Fin n),
      polyMul
        (polyLinearAB
          (zpowR q qInv (c i - lam ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩))
          (aInv * zpowR q qInv (lam ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩)))
        (polySmul (powNat q (dynkinLabel n lam i))
          (polyDilate qInv (evalDrinfeldPoly q qInv aInv n lam c i))) =
      polyMul
        (polyLinearAB
          (zpowR q qInv (c i - lam ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
          (aInv * zpowR q qInv (lam ⟨i.1, Nat.lt_succ_of_lt i.2⟩)))
        (polyDilate q (evalDrinfeldPoly q qInv aInv n lam c i)) ∧
      (∀ x ∈ evalDrinfeldRoots q qInv aInv n lam c i,
        ∃ e : ℤ, x = aInv * zpowR q qInv e)) ∧
    -- (3) sl_2 symmetric q^2-string, Kirillov-Reshetikhin modules, and KR tensor factorization
    (∀ (R : Type) [CommRing R] (q qInv aInv : R) (_hq : q * qInv = 1),
      -- (3a) sl_2 (n = 1): ev_a^* L(d omega) has the symmetric q^2-string roots a^{-1} q^{d-1-2k}
      (∀ d : ℕ,
        evalDrinfeldRoots q qInv aInv 1
          (fun j => if j.1 = 0 then (d : ℤ) else 0)
          (fun _ => (d : ℤ))
          ⟨0, Nat.zero_lt_one⟩ =
        (List.range d).map (fun (k : ℕ) => aInv * zpowR q qInv (Int.ofNat d - 1 - 2 * Int.ofNat k))) ∧
      -- (3b) Kirillov-Reshetikhin module W_{m,a}^{(i)} = ev_a^* L(m omega_i):
      --      P_j = 1 for j != i, and at j = i with centered shift c_i = m,
      --      P_i has the exact same symmetric q^2-string as sl_2
      (∀ (n : ℕ) (i j : Fin n) (m : ℕ) (c : Fin n → ℤ),
        (j ≠ i → krDrinfeldPoly q qInv aInv n i m c j = polyOne) ∧
        (c i = (m : ℤ) →
          evalDrinfeldRoots q qInv aInv n (krPartition n i m) c i =
          (List.range m).map (fun (k : ℕ) => aInv * zpowR q qInv (Int.ofNat m - 1 - 2 * Int.ofNat k)))) ∧
      -- (3c) Componentwise KR factorization of every evaluation module ev_a^* L(lam)
      (∀ (n : ℕ) (lam : Fin (n + 1) → ℤ)
        (_hdom : ∀ i : Fin n, lam ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ ≤ lam ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (c : Fin n → ℤ) (j : Fin n),
        evalDrinfeldPoly q qInv aInv n lam c j =
          krFactorProduct q qInv aInv n lam c j)) ∧
    -- (4) Nakajima quiver variety framing-space reading: monicity, degree w_i = m_i,
    --     characteristic polynomial evaluation, and Vieta negative-trace identity
    (∀ (R : Type) [CommRing R] (q qInv aInv : R) (_hq : q * qInv = 1)
      (n : ℕ) (lam : Fin (n + 1) → ℤ) (c : Fin n → ℤ) (i : Fin n),
      let w := dynkinLabel n lam i
      let P := evalDrinfeldPoly q qInv aInv n lam c i
      P w = 1 ∧
      (∀ d : ℕ, w < d → P d = 0) ∧
      (∀ u : R, polyEval P w u =
        prodNat w (fun k => u - nakajimaFramingWeight q qInv aInv n lam c i k)) ∧
      (1 ≤ w → P (w - 1) =
        -(sumNat w (fun k => nakajimaFramingWeight q qInv aInv n lam c i k)))) := by
  sorry

end OMA.S_mo_409256
