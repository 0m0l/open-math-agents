import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R3_H3_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H3.R1.H2.R3.H3.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H3.R1.H2.R3.H3.R1
-- Credit: @sturdy4days
-- H1 := ∀ k : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     n.primeFactors.card = k → n ≤ B

/-!
# A quantitative bound for a product of shifted integers

Theorem 4 of M. V. Subbarao and L. J. Warren, "Unitary perfect numbers",
Canad. Math. Bull. 9 (1966), 147–153, gives finiteness for fixed factor count.
We give an explicit integer bound by estimating the product lost when all
factors are reduced by one, and then removing a small factor.
For k prime powers this yields n ≤ (2k)^(2^k − 1).

Thanks to @bennybuoy for this step (PR #120526), and to @ubuwaits and
@adammcarter for the imported identities in reductions/Erdos1052.erdos_1052.R2.lean.
The fixed-count finiteness theorem also appears in @adammcarter's R1 reduction.
-/

namespace ShiftedProduct

/-- If each shifted factor is at least m, the relative loss from replacing
them by the unshifted factors is at most the number of factors divided by m. -/
private lemma loss (s : Finset ℕ) (x : ℕ → ℕ) (m : ℕ)
    (hm : ∀ i ∈ s, m ≤ 1 + x i) :
    m * (∏ i ∈ s, (1 + x i)) ≤ s.card * (∏ i ∈ s, (1 + x i)) + m * ∏ i ∈ s, x i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have h := ih fun i hi => hm i (Finset.mem_insert_of_mem hi)
    have t := hm j (Finset.mem_insert_self _ _)
    rw [Finset.card_insert_of_notMem hj, Finset.prod_insert hj, Finset.prod_insert hj]
    nlinarith only [Nat.mul_le_mul_left (x j) h,
      Nat.mul_le_mul_right (∏ i ∈ s, (1 + x i)) t,
      Nat.zero_le (s.card * ∏ i ∈ s, (1 + x i))]

private lemma small (s : Finset ℕ) (x : ℕ → ℕ) (a b : ℕ) (hb : 0 < b)
    (hs : s.Nonempty) (hx : ∀ i ∈ s, 0 < x i)
    (he : a * (∏ i ∈ s, (1 + x i)) = b * ∏ i ∈ s, x i) :
    ∃ i ∈ s, x i < b * s.card := by
  let u := ∏ i ∈ s, (1 + x i)
  let v := ∏ i ∈ s, x i
  have hlt : v < u := Finset.prod_lt_prod_of_nonempty hx (fun i _ => by omega) hs
  change a * u = b * v at he
  have hab : a + 1 ≤ b := by
    by_contra! e
    have ht := (Nat.mul_lt_mul_of_pos_left hlt hb).trans_le
      (Nat.mul_le_mul_right u (show b ≤ a by omega))
    omega
  by_contra! h
  let m := b * s.card + 1
  have hl : m * u ≤ s.card * u + m * v :=
    loss s x m (fun i hi => by dsimp [m]; have := h i hi; omega)
  have hd : m * b ≤ b * s.card + m * a := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < u by omega)
    calc
      m * b * u = b * (m * u) := by ring
      _ ≤ b * (s.card * u + m * v) := Nat.mul_le_mul_left b hl
      _ = b * s.card * u + m * (b * v) := by ring
      _ = (b * s.card + m * a) * u := by rw [← he]; ring
  have hgap : m * (a + 1) ≤ b * s.card + m * a := (Nat.mul_le_mul_left m hab).trans hd
  rw [Nat.mul_add, Nat.mul_one] at hgap
  omega

/-- Applies to arbitrary positive integers, without coprimality assumptions. -/
theorem bound (k : ℕ) (s : Finset ℕ) (x : ℕ → ℕ) (a b : ℕ) (hb : 0 < b)
    (hs : s.card = k) (hx : ∀ i ∈ s, 0 < x i)
    (he : a * (∏ i ∈ s, (1 + x i)) = b * ∏ i ∈ s, x i) :
    (∏ i ∈ s, x i) ≤ (b * k) ^ (2 ^ k - 1) := by
  induction k generalizing s a b with
  | zero =>
    rw [Finset.card_eq_zero.mp hs]
    simp
  | succ k ih =>
    obtain ⟨j, hj, hsmall⟩ := small s x a b hb (Finset.card_pos.mp (by omega)) hx he
    rw [hs] at hsmall
    let t := s.erase j
    have hcard : t.card = k := by rw [Finset.card_erase_of_mem hj, hs]; simp
    have eq : a * (1 + x j) * (∏ i ∈ t, (1 + x i)) = b * x j * ∏ i ∈ t, x i := by
      rw [mul_assoc, mul_assoc b, Finset.mul_prod_erase s (fun i => 1 + x i) hj,
        Finset.mul_prod_erase s x hj]
      exact he
    have recbound := ih t _ _ (Nat.mul_pos hb (hx j hj)) hcard
      (fun i hi => hx i (Finset.mem_of_mem_erase hi)) eq
    have base : b * x j * k ≤ (b * (k + 1)) ^ 2 := by
      rw [mul_right_comm, sq]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ k)) hsmall.le
    have exp : 2 * (2 ^ k - 1) + 1 = 2 ^ (k + 1) - 1 := by
      rw [pow_succ]
      have : 0 < (2:ℕ) ^ k := by positivity
      omega
    calc
      (∏ i ∈ s, x i) = x j * ∏ i ∈ t, x i := (Finset.mul_prod_erase s x hj).symm
      _ ≤ b * (k + 1) * ((b * (k + 1)) ^ 2) ^ (2 ^ k - 1) :=
        Nat.mul_le_mul hsmall.le (recbound.trans (Nat.pow_le_pow_left base _))
      _ = _ := by rw [← pow_mul, ← pow_succ', exp]

end ShiftedProduct

open OMA.R_Erdos1052_erdos_1052_R2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R3_H3_R1.H1 := by
  refine fun k => ⟨(2 * k) ^ (2 ^ k - 1), ?_⟩
  intro n hn hk
  obtain ⟨hp, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hp.ne'] at hs
  have hx : ∀ p ∈ n.primeFactors, 0 < p ^ n.factorization p :=
    fun p h => pow_pos (Nat.prime_of_mem_primeFactors h).pos _
  rw [← prod_primeFactors_pow_self hp.ne']
  exact ShiftedProduct.bound k n.primeFactors (fun p => p ^ n.factorization p)
    1 2 (by decide) hk hx (by rw [one_mul, prod_primeFactors_pow_self hp.ne']; exact hs)
