import Mathlib.Algebra.BigOperators.Fin

namespace OMA.S_mo_462348

/-!
# Quantum Schubert Cell Algebra and Quantum Odd-Dimensional Euclidean Space (MO 462348)

We prove from first principles that the single-parameter odd-dimensional quantum
Euclidean space of Goodearl and Launois (arXiv:0705.3486, Section 2.5, eq. (2-7),
with p_i = q^{-2}, p_i^{1/2} = q^{-1}, q_i = 1, gamma_{ij} = q^{-1} for i < j)
is a special case of the De Concini-Kac-Procesi quantum Schubert cell algebra
U_q^+[w] for the simple Lie algebra of type B_{n+1} (so_{2n+3}) and the cominuscule
Weyl group element w = s_0 s_1 ... s_{n-1} s_n s_{n-1} ... s_1 s_0 of length 2n + 1:

1. Type B_{n+1} root system & Weyl reflection w:
   The length-(2n+1) reduced word w acts on ℤ^{n+1} by negating coordinate 0 and
   fixing coordinates 1, ..., n. Its inversion set Φ^+(w) consists of precisely the
   2n + 1 positive roots β_0, ..., β_{2n} in Lusztig convex order:
     β_k = e_0 - e_{k+1} (0 ≤ k < n), β_n = e_0, β_{2n-k} = e_0 + e_{k+1} (0 ≤ k < n).
2. Inner products & Levendorskii-Soibelman support classification:
   For r < s, ⟨β_r, β_s⟩ = 0 if r + s = 2n and ⟨β_r, β_s⟩ = 1 otherwise; moreover,
   an intermediate pair r < u ≤ v < s satisfies β_u + β_v = β_r + β_s if and only if
   r + s = 2n and u + v = 2n (giving the z_0^2 and y_l x_l terms).
3. Exact isomorphism of presentations:
   Over any associative ring A with central scalars q, qInv, lam satisfying
   q * qInv = 1, the Goodearl-Launois single-parameter odd quantum Euclidean
   relations on (z_0, x, y) are equivalent under the explicit bijection
     E_n = z_0, E_{n-1-i} = y_i, E_{n+1+i} = x_i
   to the type B_{n+1} quantum Schubert cell Levendorskii-Soibelman relations on
   (E_0, ..., E_{2n}).
4. Central quantum Euclidean quadratic radius:
   The quadratic element Ω = lam * z_0^2 + (1 - q^{-2}) * ∑_l y_l * x_l
   (= lam * E_n^2 + (1 - q^{-2}) * ∑_{u < n} E_u * E_{2n-u}) commutes with every
   generator of the algebra.
-/

/-- Standard basis vector e_a ∈ ℤ^{n+1} in the root lattice of type B_{n+1}. -/
def rootBasis {n : ℕ} (a : Fin (n + 1)) : Fin (n + 1) → ℤ :=
  fun b => if b = a then 1 else 0

/-- Standard symmetric bilinear form ⟨u, v⟩ = ∑_a u_a v_a on ℤ^{n+1}
(normalized so short roots have norm² 1 and long roots have norm² 2). -/
def rootInner {n : ℕ} (u v : Fin (n + 1) → ℤ) : ℤ :=
  ∑ a : Fin (n + 1), u a * v a

/-- Simple reflection s_k (0 ≤ k ≤ n) of the Weyl group W(B_{n+1}) on ℤ^{n+1}:
for k < n it swaps coordinates k and k + 1; for k = n it negates coordinate n. -/
def simpleRefl {n : ℕ} (k : Fin (n + 1)) (v : Fin (n + 1) → ℤ) : Fin (n + 1) → ℤ :=
  if h : k.val < n then
    let k1 : Fin (n + 1) := ⟨k.val + 1, by omega⟩
    fun a => if a = k then v k1 else if a = k1 then v k else v a
  else
    fun a => if a = k then -v k else v a

/-- Left-to-right composition of simple reflections along a word in W(B_{n+1}). -/
def applyWord {n : ℕ} : List (Fin (n + 1)) → (Fin (n + 1) → ℤ) → (Fin (n + 1) → ℤ)
  | [], v => v
  | k :: ks, v => simpleRefl k (applyWord ks v)

/-- Ascending list [0, 1, ..., m - 1] inside Fin (n + 1) for m ≤ n + 1. -/
def ascPrefix (n : ℕ) : ∀ (m : ℕ), m ≤ n + 1 → List (Fin (n + 1))
  | 0, _ => []
  | m + 1, h => ascPrefix n m (by omega) ++ [⟨m, h⟩]

/-- Reduced word w = s_0 s_1 ... s_{n-1} s_n s_{n-1} ... s_1 s_0 ∈ W(B_{n+1}) of length 2n + 1. -/
def weylWord (n : ℕ) : List (Fin (n + 1)) :=
  ascPrefix n n (by omega) ++ [Fin.last n] ++ (ascPrefix n n (by omega)).reverse

/-- Positive roots of type B_{n+1}: e_a (0 ≤ a ≤ n) and e_a ± e_b (0 ≤ a < b ≤ n). -/
def isPosRootB {n : ℕ} (v : Fin (n + 1) → ℤ) : Prop :=
  (∃ a : Fin (n + 1), v = rootBasis a) ∨
  (∃ a b : Fin (n + 1), a < b ∧
    (v = (fun c => rootBasis a c - rootBasis b c) ∨
     v = (fun c => rootBasis a c + rootBasis b c)))

/-- Negation of a root vector in ℤ^{n+1}. -/
def negRoot {n : ℕ} (v : Fin (n + 1) → ℤ) : Fin (n + 1) → ℤ :=
  fun a => -v a

/-- The 2n + 1 positive roots in Φ^+(w) in Lusztig convex order for w = s_0 ... s_n ... s_0:
β_k = e_0 - e_{k+1} (k < n), β_n = e_0, β_{2n-k} = e_0 + e_{k+1} (k < n). -/
def convexRoot (n : ℕ) (r : Fin (2 * n + 1)) : Fin (n + 1) → ℤ :=
  if h1 : r.val < n then
    fun a => rootBasis (0 : Fin (n + 1)) a - rootBasis ⟨r.val + 1, by omega⟩ a
  else if h2 : r.val = n then
    rootBasis (0 : Fin (n + 1))
  else
    fun a => rootBasis (0 : Fin (n + 1)) a + rootBasis ⟨2 * n + 1 - r.val, by omega⟩ a

/-- Single-parameter Goodearl-Launois odd-dimensional quantum Euclidean space relations
(arXiv:0705.3486, Section 2.5, eq. (2-7) with p_i = q^{-2}, p_i^{1/2} = q^{-1}, q_i = 1,
gamma_{ij} = q^{-1} for i < j) in an associative ring A. -/
def satisfiesOddQuantumEuclidean {A : Type*} [Ring A] {n : ℕ}
    (q qInv lam : A) (z0 : A) (x y : Fin n → A) : Prop :=
  (∀ i : Fin n, z0 * x i = q * (x i * z0)) ∧
  (∀ i : Fin n, z0 * y i = qInv * (y i * z0)) ∧
  (∀ i j : Fin n, i < j → y i * y j = qInv * (y j * y i)) ∧
  (∀ i j : Fin n, i ≠ j → x i * y j = qInv * (y j * x i)) ∧
  (∀ i j : Fin n, i < j → x i * x j = q * (x j * x i)) ∧
  (∀ i : Fin n,
    x i * y i = y i * x i +
      (1 - qInv * qInv) * (∑ l : Fin n, if l < i then y l * x l else 0) +
      lam * (z0 * z0))

/-- Levendorskii-Soibelman relations of the type B_{n+1} quantum Schubert cell algebra
U_q^+[w] on its 2n + 1 root vectors E_0, ..., E_{2n} indexed by Φ^+(w). -/
def satisfiesSchubertCellB {A : Type*} [Ring A] {n : ℕ}
    (qInv lam : A) (E : Fin (2 * n + 1) → A) : Prop :=
  (∀ r s : Fin (2 * n + 1), r < s → r.val + s.val ≠ 2 * n →
    E s * E r = qInv * (E r * E s)) ∧
  (∀ r : Fin (2 * n + 1), (hr : r.val < n) →
    E ⟨2 * n - r.val, by omega⟩ * E r =
      E r * E ⟨2 * n - r.val, by omega⟩ +
      (1 - qInv * qInv) *
        (∑ u : Fin (2 * n + 1),
          if hu : r.val < u.val ∧ u.val < n then
            E u * E ⟨2 * n - u.val, by omega⟩
          else 0) +
      lam * (E ⟨n, by omega⟩ * E ⟨n, by omega⟩))

/-- Explicit bijection sending Goodearl-Launois generators (z_0, x, y) to the
2n + 1 quantum Schubert cell root vectors E_0, ..., E_{2n} of U_q^+[w]. -/
def eucToSchubert {A : Type*} {n : ℕ}
    (z0 : A) (x y : Fin n → A) (r : Fin (2 * n + 1)) : A :=
  if h1 : r.val < n then
    y ⟨n - 1 - r.val, by omega⟩
  else if h2 : r.val = n then
    z0
  else
    x ⟨r.val - (n + 1), by omega⟩

/-- Inverse bijection recovering (z_0, x, y) from the root vectors E_0, ..., E_{2n}. -/
def schubertToEucZ {A : Type*} {n : ℕ} (E : Fin (2 * n + 1) → A) : A :=
  E ⟨n, by omega⟩

def schubertToEucX {A : Type*} {n : ℕ} (E : Fin (2 * n + 1) → A) (i : Fin n) : A :=
  E ⟨n + 1 + i.val, by omega⟩

def schubertToEucY {A : Type*} {n : ℕ} (E : Fin (2 * n + 1) → A) (i : Fin n) : A :=
  E ⟨n - 1 - i.val, by omega⟩

/-- Centrality predicate for a scalar in a ring A. -/
def isCentralScalar {A : Type*} [Ring A] (c : A) : Prop :=
  ∀ a : A, c * a = a * c

/-- Quantum Euclidean quadratic radius element Ω = lam * z_0² + (1 - q^{-2}) ∑_l y_l x_l. -/
def quantumRadius {A : Type*} [Ring A] {n : ℕ}
    (qInv lam : A) (z0 : A) (x y : Fin n → A) : A :=
  lam * (z0 * z0) + (1 - qInv * qInv) * (∑ l : Fin n, y l * x l)

/-- Main theorem for MO 462348: the odd-dimensional quantum Euclidean space is
isomorphic to the type B_{n+1} quantum Schubert cell algebra U_q^+[w] for
w = s_0 ... s_n ... s_0 of length 2n + 1. -/
theorem main :
    -- (1) Type B_{n+1} Weyl element w has length 2n + 1, negates e_0 while fixing e_1,...,e_n,
    -- and its inversion set Φ^+(w) is precisely {convexRoot n r | r : Fin (2n + 1)}:
    (∀ n : ℕ,
      (weylWord n).length = 2 * n + 1 ∧
      (∀ v : Fin (n + 1) → ℤ,
        applyWord (weylWord n) v 0 = -v 0 ∧
        ∀ a : Fin (n + 1), a ≠ 0 → applyWord (weylWord n) v a = v a) ∧
      (∀ r : Fin (2 * n + 1),
        isPosRootB (convexRoot n r) ∧
        applyWord (weylWord n) (convexRoot n r) = negRoot (convexRoot n ⟨2 * n - r.val, by omega⟩)) ∧
      (∀ γ : Fin (n + 1) → ℤ,
        isPosRootB γ → isPosRootB (negRoot (applyWord (weylWord n) γ)) →
        ∃ r : Fin (2 * n + 1), γ = convexRoot n r)) ∧
    -- (2) Exact inner products on Φ^+(w) and Levendorskii-Soibelman intermediate-pair support:
    (∀ (n : ℕ) (r s : Fin (2 * n + 1)), r < s →
      (r.val + s.val = 2 * n →
        rootInner (convexRoot n r) (convexRoot n s) = 0 ∧
        (fun a => convexRoot n r a + convexRoot n s a) = (fun a => 2 * rootBasis (0 : Fin (n + 1)) a)) ∧
      (r.val + s.val ≠ 2 * n →
        rootInner (convexRoot n r) (convexRoot n s) = 1) ∧
      (∀ u v : Fin (2 * n + 1), r < u → u ≤ v → v < s →
        ((fun a => convexRoot n u a + convexRoot n v a) =
         (fun a => convexRoot n r a + convexRoot n s a) ↔
         r.val + s.val = 2 * n ∧ u.val + v.val = 2 * n))) ∧
    -- (3) Exact presentation isomorphism between odd quantum Euclidean space and U_q^+[w]:
    (∀ {A : Type*} [Ring A] {n : ℕ} (q qInv lam : A),
      isCentralScalar q →
      q * qInv = 1 →
      (∀ (z0 : A) (x y : Fin n → A),
        satisfiesOddQuantumEuclidean q qInv lam z0 x y ↔
        satisfiesSchubertCellB qInv lam (eucToSchubert z0 x y)) ∧
      (∀ (E : Fin (2 * n + 1) → A),
        eucToSchubert (schubertToEucZ E) (schubertToEucX E) (schubertToEucY E) = E) ∧
      (∀ (z0 : A) (x y : Fin n → A),
        schubertToEucZ (eucToSchubert z0 x y) = z0 ∧
        schubertToEucX (eucToSchubert z0 x y) = x ∧
        schubertToEucY (eucToSchubert z0 x y) = y)) ∧
    -- (4) Centrality of the quantum Euclidean quadratic radius Ω with all 2n + 1 generators:
    (∀ {A : Type*} [Ring A] {n : ℕ} (q qInv lam : A) (z0 : A) (x y : Fin n → A),
      isCentralScalar q → isCentralScalar qInv → isCentralScalar lam →
      q * qInv = 1 →
      satisfiesOddQuantumEuclidean q qInv lam z0 x y →
      z0 * quantumRadius qInv lam z0 x y = quantumRadius qInv lam z0 x y * z0 ∧
      (∀ i : Fin n, y i * quantumRadius qInv lam z0 x y = quantumRadius qInv lam z0 x y * y i) ∧
      (∀ i : Fin n, x i * quantumRadius qInv lam z0 x y = quantumRadius qInv lam z0 x y * x i)) := by
  sorry

end OMA.S_mo_462348
