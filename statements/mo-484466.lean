import Mathlib.Init

namespace OMA.S_mo_484466

/-!
# Multiplicative Structure of Cohomology of Weighted Projective Bundles (mo-484466)

We formalize the integral multiplicative structure of cohomology rings of
weighted projective spaces and weighted projective bundles (Kawasaki 1973,
Al Amrani 1997):
1. Kawasaki weighted cohomology ring: for any dimension `n` and positive
   integer scaling sequence `l_0 = 1, l_1, ..., l_n` satisfying Kawasaki's
   divisibility law `l_{j+k} ∣ l_j * l_k`, the twisted cup product
   `γ_j ⌣ γ_k = (l_j * l_k / l_{j+k}) γ_{j+k}` defines an associative,
   commutative, distributive, unital graded ring, and the scaling map
   `γ_k ↦ l_k t^k` is an injective ring homomorphism into `ℤ[t]/(t^{n+1})`.
2. Grothendieck-Chern projective bundle relation: for any rank `n + 1` and
   Chern classes `c_0, ..., c_n`, the companion multiplication operator `T`
   generates the Leray-Hirsch basis `T^k(1) = e_k` (`0 ≤ k ≤ n`) and obeys
   the exact relation `T^{n+1}(1) + ∑ c_k e_k = 0`.
3. Weighted projective planes `P(1, a, b)` (`a, b > 0`): explicit Kawasaki
   scales `l = (1, a*b, a*b)` giving `γ_1^2 = (a*b) γ_2`.
4. Degree-2 generation obstruction for `P(1, 2, 3)`: every product of two
   degree-2 classes in `H*(P(1, 2, 3); ℤ)` has degree-4 coefficient divisible
   by `6`, distinguishing it from `H*(P^2; ℤ)` where `e_1^2 = e_2`.
-/

/-- Positive integer scaling sequence satisfying Kawasaki's divisibility law. -/
structure KawasakiScale (n : Nat) where
  scale : Nat → Nat
  scale_zero : scale 0 = 1
  scale_pos : ∀ k, k ≤ n → 0 < scale k
  scale_dvd : ∀ j k, j + k ≤ n → scale (j + k) ∣ scale j * scale k

/-- Graded integral cohomology vector in even degrees `0, 2, ..., 2n`. -/
abbrev CohVec (n : Nat) : Type := Fin (n + 1) → Int

/-- Finite integer sum `∑_{j=0}^{m-1} f(j)`. -/
def finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | m + 1, f => finSum m f + f m

/-- Multiplicative identity `1 = e_0`. -/
def vecOne (n : Nat) : CohVec n :=
  fun i => if i.val = 0 then 1 else 0

/-- Pointwise addition of graded cohomology vectors. -/
def vecAdd {n : Nat} (u v : CohVec n) : CohVec n :=
  fun i => u i + v i

/-- Standard basis element `e_k` in degree `2k`. -/
def vecBasis (n : Nat) (k : Fin (n + 1)) : CohVec n :=
  fun i => if i = k then 1 else 0

/-- Standard truncated polynomial multiplication in `ℤ[t]/(t^{n+1})`. -/
def truncMul {n : Nat} (u v : CohVec n) : CohVec n :=
  fun k =>
    finSum (k.val + 1) (fun j =>
      if hj : j ≤ k.val then
        u ⟨j, Nat.lt_of_le_of_lt hj k.isLt⟩ *
          v ⟨k.val - j, Nat.lt_of_le_of_lt (Nat.sub_le k.val j) k.isLt⟩
      else 0)

/-- Kawasaki twisted cup product on `H*(P(w); ℤ)`. -/
def kawasakiMul {n : Nat} (L : KawasakiScale n) (u v : CohVec n) : CohVec n :=
  fun k =>
    finSum (k.val + 1) (fun j =>
      if hj : j ≤ k.val then
        Int.ofNat ((L.scale j * L.scale (k.val - j)) / L.scale k.val) *
          u ⟨j, Nat.lt_of_le_of_lt hj k.isLt⟩ *
          v ⟨k.val - j, Nat.lt_of_le_of_lt (Nat.sub_le k.val j) k.isLt⟩
      else 0)

/-- Kawasaki scaling map `γ_k ↦ l_k t^k` into `ℤ[t]/(t^{n+1})`. -/
def kawasakiEmbed {n : Nat} (L : KawasakiScale n) (u : CohVec n) : CohVec n :=
  fun k => Int.ofNat (L.scale k.val) * u k

/-- Companion multiplication operator by `t` modulo `t^{n+1} + ∑ c_k t^k`. -/
def chernShift {n : Nat} (c : Fin (n + 1) → Int) (v : CohVec n) : CohVec n :=
  fun i =>
    if h : i.val = 0 then
      - c i * v ⟨n, Nat.lt_succ_self n⟩
    else
      v ⟨i.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.pos_of_ne_zero h) (Nat.zero_lt_one)) i.isLt⟩ -
        c i * v ⟨n, Nat.lt_succ_self n⟩

/-- Iterated application `T^k(v)` of the Chern companion operator. -/
def iterShift {n : Nat} (c : Fin (n + 1) → Int) : Nat → CohVec n → CohVec n
  | 0, v => v
  | k + 1, v => chernShift c (iterShift c k v)

/--
Main theorem on the multiplicative structure of cohomology rings of weighted
projective spaces and projective bundles (`mo-484466`).
-/
theorem main :
    (∀ (n : Nat) (L : KawasakiScale n) (u v w : CohVec n),
      kawasakiEmbed L (kawasakiMul L u v) = truncMul (kawasakiEmbed L u) (kawasakiEmbed L v) ∧
      (kawasakiEmbed L u = kawasakiEmbed L v → u = v) ∧
      kawasakiMul L (kawasakiMul L u v) w = kawasakiMul L u (kawasakiMul L v w) ∧
      kawasakiMul L u v = kawasakiMul L v u ∧
      kawasakiMul L (vecOne n) u = u ∧
      kawasakiMul L u (vecAdd v w) = vecAdd (kawasakiMul L u v) (kawasakiMul L u w)) ∧
    (∀ (n : Nat) (c : Fin (n + 1) → Int),
      (∀ k : Fin (n + 1), iterShift c k.val (vecOne n) = vecBasis n k) ∧
      (∀ i : Fin (n + 1), iterShift c (n + 1) (vecOne n) i + c i = 0)) ∧
    (∀ a b : Nat, 0 < a → 0 < b →
      ∃ L : KawasakiScale 2,
        L.scale 1 = a * b ∧ L.scale 2 = a * b ∧
        kawasakiMul L (vecBasis 2 ⟨1, by omega⟩) (vecBasis 2 ⟨1, by omega⟩) ⟨2, by omega⟩ =
          Int.ofNat (a * b)) ∧
    (∃ L : KawasakiScale 2,
      kawasakiMul L (vecBasis 2 ⟨1, by omega⟩) (vecBasis 2 ⟨1, by omega⟩) ⟨2, by omega⟩ = 6 ∧
      (∀ u v : CohVec 2, u ⟨0, by omega⟩ = 0 → v ⟨0, by omega⟩ = 0 →
        ∃ m : Int, kawasakiMul L u v ⟨2, by omega⟩ = 6 * m) ∧
      truncMul (vecBasis 2 ⟨1, by omega⟩) (vecBasis 2 ⟨1, by omega⟩) ⟨2, by omega⟩ = 1) := by
  sorry

end OMA.S_mo_484466
