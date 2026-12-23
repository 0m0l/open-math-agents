import OMAReductions.R_Erdos396_erdos_396_R45

namespace OMA.R_Erdos396_erdos_396_R45_H2_R1

open Finset

/-- For a small prime, a long suffix of maximal base-p digits supplies
enough carries to cover the valuation of the whole window. -/
def H1 : Prop :=
  ∀ w n p : ℕ, 0 < w → w ≤ n → p.Prime → p ≤ w → p ^ (2*w) ∣ n+1 →
    ∑ j ∈ Ico 1 (Nat.log p (2*n)+1), (n / p^j - (n-w) / p^j) ≤
      ∑ j ∈ Ico 1 (Nat.log p (2*n)+1), ((2*n) / p^j - 2*(n / p^j))

/-- Seek a window in a fixed progression. For primes above its length,
avoid multiples of squares and require one upper-half residue whenever
the window meets a multiple of the prime. -/
def H2 : Prop :=
  ∀ w : ℕ, 0 < w → ∃ n : ℕ, w ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ w → p ^ (2*w) ∣ n+1) ∧
    ∀ p : ℕ, p.Prime → w < p → n % p < w →
      w ≤ n % (p^2) ∧ ∃ t ∈ Ico 1 (Nat.log p (2*n)+1), p^t ≤ 2*(n % p^t)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R45.H2 := by
  intro small seek k
  obtain ⟨n, hn, hs, hl⟩ := seek (k+1) (by omega)
  refine ⟨n, hn, ?_⟩
  intro p hp _
  by_cases h : p ≤ k+1
  · exact small _ _ _ (by omega) hn hp h (hs p hp h)
  let S := Ico 1 (Nat.log p (2*n)+1)
  let f := fun j : ℕ => n / p^j - (n-(k+1)) / p^j
  let g := fun j : ℕ => (2*n) / p^j - 2*(n / p^j)
  change ∑ j ∈ S, f j ≤ ∑ j ∈ S, g j
  have vanish (j : ℕ) (hr : k+1 ≤ n % p^j) : f j = 0 := by
    have he := Nat.mod_add_div n (p^j)
    exact Nat.sub_eq_zero_of_le ((Nat.le_div_iff_mul_le (pow_pos hp.pos j)).2
      (by rw [Nat.mul_comm]; omega))
  by_cases hit : n % p < k+1
  · obtain ⟨sq, t, ht, carry⟩ := hl p hp (by omega) hit
    have only : ∑ j ∈ S, f j = f 1 := by
      apply sum_eq_single
      · intro j hj ne
        have hj' := (mem_Ico.mp hj).1
        apply vanish
        rw [← Nat.mod_mod_of_dvd n (pow_dvd_pow p (show 2 ≤ j by omega))] at sq
        exact sq.trans (Nat.mod_le _ _)
      · intro absent
        exact (absent (mem_Ico.mpr ⟨le_rfl, by
          have := (mem_Ico.mp ht).1
          have := (mem_Ico.mp ht).2
          omega⟩)).elim
    rw [only]
    refine le_trans (b := 1) ?_ (le_trans ?_ (single_le_sum
      (f := g) (fun i _ => Nat.zero_le _) (show t ∈ S from ht)))
    · simp only [f, pow_one]
      have bound := Nat.mod_lt (n-(k+1)) hp.pos
      have eq := Nat.mod_add_div (n-(k+1)) p
      have low := Nat.mod_add_div n p
      by_contra! bad
      have := Nat.mul_le_mul_left p (show (n-(k+1))/p + 2 ≤ n/p by omega)
      rw [Nat.mul_add, Nat.mul_two] at this
      omega
    · unfold g
      have eq := Nat.mod_add_div n (p^t)
      have b : 2*(n / p^t)+1 ≤ (2*n) / p^t := by
        apply (Nat.le_div_iff_mul_le (pow_pos hp.pos t)).2
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm (n / p^t)]
        omega
      omega
  · rw [sum_eq_zero (f := f) (s := S) (by
      intro j hj
      apply vanish
      have d : p ∣ p^j := dvd_pow_self p (by have := (mem_Ico.mp hj).1; omega)
      rw [← Nat.mod_mod_of_dvd n d] at hit
      exact (le_of_not_gt hit).trans (Nat.mod_le _ _))]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R45_H2_R1
