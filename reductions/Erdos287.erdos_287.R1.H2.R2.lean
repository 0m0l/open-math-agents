import OMAReductions.R_Erdos287_erdos_287_R1

namespace OMA.R_Erdos287_erdos_287_R1_H2_R2

open Erdos287

/-- Clear denominators after multiplying by 6p. The nonempty subset of
weights 6, 3, 2 contributed by multiples of p cannot sum to zero mod p. -/
def H1 : Prop :=
  ∀ (m k : ℕ) (s : Fin k → ℕ), Function.Injective s →
    (∀ i, 0 < s i ∧ s i ≤ m) →
    ∑ i : Fin k, 1 / (s i : ℝ) = 1 → ∀ i, ¬ (∃ p : ℕ, Nat.Prime p ∧ 11 < p ∧ m < 4 * p ∧ p ∣ (s i))

/-- Finite search among subsets of 2 through 37 surviving the prime test. -/
def H2 : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (s : Fin k → ℕ), StrictMono s →
    1 < s ⟨0, by omega⟩ →
    (∀ i, s i ≤ 37 ∧ ¬ (∃ p : ℕ, Nat.Prime p ∧ 11 < p ∧ 37 < 4 * p ∧ p ∣ (s i))) →
    max_gap k s = 2 → ∑ i : Fin k, 1 / (s i : ℝ) ≠ 1

/-- Open prime distribution input. For instance, a prime 2q+1 with q prime
and m/4 < q ≤ (m-1)/2 supplies such a pair when q > 11. -/
def H3 : Prop :=
  ∀ m : ℕ, 38 ≤ m → ∃ x : ℕ, m ≤ 2 * x ∧ x < m ∧
    (∃ p : ℕ, Nat.Prime p ∧ 11 < p ∧ m < 4 * p ∧ p ∣ x) ∧ (∃ p : ℕ, Nat.Prime p ∧ 11 < p ∧ m < 4 * p ∧ p ∣ (x + 1))

theorem main : H1 → H2 → H3 → OMA.R_Erdos287_erdos_287_R1.H2 := by
  intro sieve small pairs k hk s hs h0 hsum gap
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨k - 1, by omega⟩
  have ha : 1 < s a := h0
  have lo (i : Fin k) : s a ≤ s i := hs.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hi (i : Fin k) : s i ≤ s b := hs.monotone (by
    change i.val ≤ k - 1
    omega)
  have pos (i : Fin k) : 0 < s i := lt_trans Nat.zero_lt_one (ha.trans_le (lo i))
  by_cases h : s b ≤ 37
  · have avoid := sieve 37 k s hs.injective (fun i => ⟨pos i, (hi i).trans h⟩) hsum
    exact small k hk s hs h0 (fun i => ⟨(hi i).trans h, avoid i⟩) gap hsum
  have avoid := sieve (s b) k s hs.injective (fun i => ⟨pos i, hi i⟩) hsum
  obtain ⟨x, hx, hxb, ex, ey⟩ := pairs (s b) (by omega)
  have count : s a ≤ k := by
    have hp : (0 : ℝ) < s a := by exact_mod_cast pos a
    have bound : (1 : ℝ) ≤ (k : ℝ) / s a := calc
      1 = ∑ i : Fin k, 1 / (s i : ℝ) := hsum.symm
      _ ≤ ∑ _i : Fin k, 1 / (s a : ℝ) :=
        Finset.sum_le_sum fun i _ => one_div_le_one_div_of_le hp (by exact_mod_cast lo i)
      _ = _ := by simp [div_eq_mul_inv]
    exact_mod_cast (one_le_div hp).mp bound
  have span (n : ℕ) (hn : n < k) :
      s a + n ≤ s ⟨n, hn⟩ ∧ s ⟨n, hn⟩ ≤ x := by
    induction n with
    | zero =>
      have lower : s a + (k - 1) ≤ s b := by
        have step (j : ℕ) (hj : j < k) : s a + j ≤ s ⟨j, hj⟩ := by
          induction j with
          | zero => exact le_rfl
          | succ j ih =>
            have inc := hs (show (⟨j, by omega⟩ : Fin k) < ⟨j+1, hj⟩ from Fin.mk_lt_mk.mpr (by omega))
            exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) inc)
        exact step (k-1) (by omega)
      change s a + 0 ≤ s a ∧ s a ≤ x
      omega
    | succ n ih =>
      let i : Fin k := ⟨n, by omega⟩
      let j : Fin k := ⟨n+1, hn⟩
      obtain ⟨l, u⟩ := ih (by omega)
      change s a + n ≤ s i at l
      change s i ≤ x at u
      have inc : s i < s j := hs (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
      have d : s j - s i ≤ 2 := by
        rw [← gap]
        exact Finset.le_sup (f := fun t : Fin (k-1) =>
          s ⟨t.val+1, by omega⟩ - s ⟨t.val, by omega⟩)
          (Finset.mem_univ (⟨n, by omega⟩ : Fin (k-1)))
      have ne : s i ≠ x := fun e => avoid i (e.symm ▸ ex)
      have ne' : s j ≠ x + 1 := fun e => avoid j (e.symm ▸ ey)
      change s a + (n+1) ≤ s j ∧ s j ≤ x
      omega
  exact (Nat.not_le_of_lt hxb) (span (k-1) (by omega)).2

end OMA.R_Erdos287_erdos_287_R1_H2_R2
