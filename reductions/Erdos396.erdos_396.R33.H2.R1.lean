import OMAReductions.R_Erdos396_erdos_396_R33

namespace OMA.R_Erdos396_erdos_396_R33_H2_R1

/-- Square sieve estimate. For p > B the window meets at most one multiple
of p. Each offset costs density 1/p² by coprimality with the progression
modulus. Summing up to √X leaves room for rounding in the factor 2. -/
def H1 : Prop :=
  let progression (k B X : ℕ) : Finset ℕ := by
    classical
    exact (Finset.Ioc k X).filter fun n =>
      ∀ p : ℕ, p.Prime → p ≤ B →
        p ^ (max ((k + 1).factorial.factorization p) (Nat.log p (k + 1) + 1)) ∣ n + 1
  let repeated (k B X : ℕ) : Finset ℕ := by
    classical
    exact (progression k B X).filter fun n =>
      ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n.descFactorial (k + 1)
  ∀ k B : ℕ, 2 * (k + 1) ≤ B → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    B * (repeated k B X).card ≤ 2 * (k + 1) * (progression k B X).card

/-- Lower density along a subsequence for the one-carry test.
The cutoff can depend on the window length. -/
def H2 : Prop :=
  let progression (k B X : ℕ) : Finset ℕ := by
    classical
    exact (Finset.Ioc k X).filter fun n =>
      ∀ p : ℕ, p.Prime → p ≤ B →
        p ^ (max ((k + 1).factorial.factorization p) (Nat.log p (k + 1) + 1)) ∣ n + 1
  let survivors (k B X : ℕ) : Finset ℕ := by
    classical
    exact (progression k B X).filter fun n =>
      ∀ p : ℕ, p.Prime → B < p → p ≤ n → n % p ≤ k →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ n % p ^ j + n % p ^ j
  ∀ k : ℕ, ∃ B : ℕ, 2 * (k + 1) ≤ B ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    2 * (k + 1) * (progression k B X).card < B * (survivors k B X).card

lemma window_offset (n p m : ℕ) (hp : p.Prime) (hd : p ∣ n.descFactorial m) :
    ∃ i : ℕ, i < m ∧ p ∣ n - i := by
  induction m with
  | zero => simp [hp.not_dvd_one] at hd
  | succ m ih =>
    rw [Nat.descFactorial_succ] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact ⟨m, by omega, h⟩
    obtain ⟨i, hi, hdi⟩ := ih h
    exact ⟨i, by omega, hdi⟩

lemma carry_pos (n p j : ℕ) (hp : p.Prime) (hj : 1 ≤ j)
    (hc : p ^ j ≤ n % p ^ j + n % p ^ j) :
    0 < n.centralBinom.factorization p := by
  let b := Nat.log p (n + n) + j + 1
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (show Nat.log p (n + n) < b by unfold b; omega)]
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hj, by unfold b; omega⟩, hc⟩⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R33.H2 := by
  classical
  let progression (k B X : ℕ) : Finset ℕ := by
    classical
    exact (Finset.Ioc k X).filter fun n =>
      ∀ p : ℕ, p.Prime → p ≤ B →
        p ^ (max ((k + 1).factorial.factorization p) (Nat.log p (k + 1) + 1)) ∣ n + 1
  let repeated (k B X : ℕ) : Finset ℕ := by
    classical
    exact (progression k B X).filter fun n =>
      ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ 2 ∣ n.descFactorial (k + 1)
  let survivors (k B X : ℕ) : Finset ℕ := by
    classical
    exact (progression k B X).filter fun n =>
      ∀ p : ℕ, p.Prime → B < p → p ≤ n → n % p ≤ k →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ n % p ^ j + n % p ^ j
  intro hs hc k
  obtain ⟨B, hB, hcount⟩ := hc k
  obtain ⟨N, hN⟩ := hs k B hB
  obtain ⟨X, hX, hx⟩ := hcount N
  have hnsub : ¬ survivors k B X ⊆ repeated k B X := by
    intro h
    exact (not_lt_of_ge (Nat.mul_le_mul_left B (Finset.card_le_card h)))
      (lt_of_le_of_lt (hN X hX) hx)
  obtain ⟨n, hn, hr⟩ := Set.not_subset.mp (show ¬ (↑(survivors k B X) : Set ℕ) ⊆
    ↑(repeated k B X) from hnsub)
  obtain ⟨hprog, htest⟩ := Finset.mem_filter.mp (show n ∈ survivors k B X from hn)
  obtain ⟨hI, hsmall⟩ := Finset.mem_filter.mp hprog
  have hkn := (Finset.mem_Ioc.mp hI).1
  refine ⟨B, n, by omega, hsmall, ?_⟩
  intro p hp hlarge
  have hnz := OMA.R_Erdos396_erdos_396_R33.descFactorial_ne_zero_of_le
    (show k + 1 ≤ n by omega)
  have hlt : (n.descFactorial (k + 1)).factorization p < 2 := by
    by_contra! h
    exact hr (Finset.mem_filter.mpr ⟨hprog, p, hp, hlarge,
      (hp.pow_dvd_iff_le_factorization hnz).mpr h⟩)
  by_cases hd : p ∣ n.descFactorial (k + 1)
  · obtain ⟨i, hi, hdiv⟩ := window_offset n p (k + 1) hp hd
    have hpn := Nat.le_of_dvd (show 0 < n - i by omega) hdiv
    have hmod : n % p = i := by
      calc
        n % p = ((n - i) + i) % p := by rw [Nat.sub_add_cancel (by omega)]
        _ = i := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, zero_add,
          Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨j, hj, hcarr⟩ := htest p hp hlarge (by omega) (by omega)
    exact (Nat.le_of_lt_succ hlt).trans (carry_pos n p j hp hj hcarr)
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R33_H2_R1
