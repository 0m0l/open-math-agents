import OMAReductions.R_oeis_a338472_R1

import Mathlib

-- Reduction oeis-a338472.R1.H2.R2 of step oeis-a338472.R1.H2
-- Credit: @zepedroc

namespace OMA.R_oeis_a338472_R1_H2_R2

/-! Giuga's theorem (G. Giuga, 1950). For odd `p` the residues `p - 2j` are the odd residues below
`p`, and `p - 1` is even, so the sum of the target is the full power sum `∑_{i=1}^{p-1} i^(p-1)`
modulo `p` (lemma `full_sum_eq`, used in `main`). Giuga's criterion turns the congruence
`p ∣ 1 + ∑_{i=1}^{p-1} i^(p-1)` into two arithmetic conditions on every prime `q ∣ p`; what is left is
the statement that no odd composite number meets both of them, which is Giuga's conjecture in the
form studied by Borwein, Borwein, Borwein and Girgensohn. -/

/-- For odd `n = 2m + 1`, modulo `n`: the power sum over `1 .. n - 1` splits into the even residues
`2j` and the odd residues `n - 2j`, and both give the same term because the exponent is even. -/
private theorem full_sum_eq (n m : ℕ) (hn : n = 2 * m + 1) :
    (∑ i ∈ Finset.Ioo 0 n, (i : ZMod n) ^ (n - 1)) =
      ∑ j ∈ Finset.Icc 1 ((n - 1) / 2), (2 : ZMod n) * (2 * (j : ZMod n)) ^ (n - 1) := by
  have e1 : n - 1 = 2 * m := by omega
  have e2 : (n - 1) / 2 = m := by omega
  rw [e2, e1]
  have hE : ∑ i ∈ (Finset.Ioo 0 n).filter (fun i => i % 2 = 0), (i : ZMod n) ^ (2 * m) =
      ∑ j ∈ Finset.Icc 1 m, (2 * (j : ZMod n)) ^ (2 * m) := by
    refine Finset.sum_nbij' (fun i => i / 2) (fun j => 2 * j) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Ioo] at hi
      simp only [Finset.mem_Icc]
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      simp only [Finset.mem_filter, Finset.mem_Ioo]
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Ioo] at hi
      show 2 * (i / 2) = i
      omega
    · intro j _
      show 2 * j / 2 = j
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Ioo] at hi
      have h2 : 2 * (i / 2) = i := by omega
      have h3 : ((2 * (i / 2) : ℕ) : ZMod n) = (i : ZMod n) := by rw [h2]
      rw [← h3]
      push_cast
      rfl
  have hO : ∑ i ∈ (Finset.Ioo 0 n).filter (fun i => ¬ i % 2 = 0), (i : ZMod n) ^ (2 * m) =
      ∑ j ∈ Finset.Icc 1 m, (2 * (j : ZMod n)) ^ (2 * m) := by
    refine Finset.sum_nbij' (fun i => (n - i) / 2) (fun j => n - 2 * j) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Ioo] at hi
      simp only [Finset.mem_Icc]
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      simp only [Finset.mem_filter, Finset.mem_Ioo]
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Ioo] at hi
      show n - 2 * ((n - i) / 2) = i
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      show (n - (n - 2 * j)) / 2 = j
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Ioo] at hi
      have h2 : i + 2 * ((n - i) / 2) = n := by omega
      have h3 : (i : ZMod n) + 2 * (((n - i) / 2 : ℕ) : ZMod n) = 0 := by
        have h4 : ((i + 2 * ((n - i) / 2) : ℕ) : ZMod n) = 0 := by
          rw [h2]
          exact ZMod.natCast_self n
        push_cast at h4
        exact h4
      show (i : ZMod n) ^ (2 * m) = (2 * (((n - i) / 2 : ℕ) : ZMod n)) ^ (2 * m)
      rw [eq_neg_of_add_eq_zero_left h3, pow_mul, neg_sq, ← pow_mul]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioo 0 n) (fun i => i % 2 = 0), hE, hO,
    ← two_mul, Finset.mul_sum]

/-- Giuga's criterion (G. Giuga, 1950, Ist. Lombardo Sci. Lett. Rend. A 83; Theorem 1 of Borwein,
Borwein, Borwein and Girgensohn, Giuga's conjecture on primality, Amer. Math. Monthly 103, 1996),
the elementary half: if `n ∣ 1 + ∑_{i=1}^{n-1} i^(n-1)` then every prime `q ∣ n` satisfies
`q - 1 ∣ n / q - 1` and `q ∣ n / q - 1`. Modulo `q` the numbers `0 .. n - 1` are `n / q` complete
residue systems and `∑_{r ≠ 0} r^(n-1)` is `-1` or `0` according to whether `q - 1 ∣ n - 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ∣ 1 + ∑ i ∈ Finset.Ioo 0 n, i ^ (n - 1) →
    ∀ q : ℕ, q.Prime → q ∣ n → (q - 1) ∣ (n / q - 1) ∧ q ∣ (n / q - 1)

/-- The open core, Giuga's conjecture in arithmetic form: an odd `n ≥ 2` such that every prime
`q ∣ n` has `q - 1 ∣ n / q - 1` (Korselt's condition: `n` is prime or a Carmichael number) and
`q ∣ n / q - 1` (`n` is prime or a Giuga number) is prime. Equivalently, no odd number is at once
a Carmichael number and a Giuga number. Open: by Borwein, Borwein, Borwein and Girgensohn (1996)
a counterexample has more than 13000 decimal digits. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n →
    (∀ q : ℕ, q.Prime → q ∣ n → (q - 1) ∣ (n / q - 1) ∧ q ∣ (n / q - 1)) → n.Prime

theorem main : H1 → H2 → OMA.R_oeis_a338472_R1.H2 := by
  intro h1 h2 p hp hodd hdiv
  refine h2 p hp hodd (h1 p hp ?_)
  obtain ⟨m, hm⟩ := hodd
  rw [← ZMod.natCast_eq_zero_iff] at hdiv ⊢
  push_cast at hdiv ⊢
  rw [full_sum_eq p m hm]
  exact hdiv

end OMA.R_oeis_a338472_R1_H2_R2
