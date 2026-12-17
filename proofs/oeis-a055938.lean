import OMAStatements.S_oeis_a055938

/-! Ralf Stephan's recurrence for the complement of A005187 (OEIS A055938).
First proof #29449, intermediate shortening #64698. We retain the gap invariant
and identify the term by counting the excluded values below it. -/

namespace OMA.S_oeis_a055938

private theorem c_eq (n : ℕ) : c n = c (n / 2) + n := by
  cases n with
  | zero => rfl
  | succ n => rw [c.eq_2]

private theorem c_even (k : ℕ) : c (2 * k) = c k + 2 * k := by
  rw [c_eq (2 * k), show 2 * k / 2 = k by omega]

private theorem c_odd (k : ℕ) : c (2 * k + 1) = c k + 2 * k + 1 := by
  rw [c_eq (2 * k + 1), show (2 * k + 1) / 2 = k by omega]
  omega

private theorem c_strictMono : StrictMono c := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [c_eq n, c_eq (n + 1)]
    by_cases same : n / 2 = (n + 1) / 2
    · rw [same]
      omega
    · rw [show (n + 1) / 2 = n / 2 + 1 by omega]
      have := ih (n / 2) (by omega)
      omega

private theorem index_le_c (k : ℕ) : k ≤ c k := by
  rw [c_eq k]
  omega

private theorem gap_outside_range {k r : ℕ} (hlo : c k < r) (hhi : r < c (k + 1)) :
    r ∉ Set.range c := by
  rintro ⟨j, rfl⟩
  exact (c_strictMono.lt_iff_lt.mp hlo).not_ge
    (Nat.lt_succ_iff.mp (c_strictMono.lt_iff_lt.mp hhi))

private theorem b_gap (n : ℕ) :
    ∃ k : ℕ, c k < n + 1 ∧ n + 1 ≤ c (k + 1) ∧ b (n + 1) = (n + 1) + 2 * k + 1 := by
  classical
  induction n with
  | zero => exact ⟨0, by simp [c.eq_1], index_le_c 1, by simp [b]⟩
  | succ n ih =>
    obtain ⟨k, hlo, hhi, hb⟩ := ih
    by_cases he : n + 1 = c (k + 1)
    · have hn : n + 1 ∉ S := fun h => h.2 ⟨k + 1, he.symm⟩
      have hnext : c (k + 1) < c (k + 1 + 1) := c_strictMono (by omega)
      refine ⟨k + 1, by omega, by omega, ?_⟩
      rw [b.eq_3, if_neg hn, hb]
      omega
    · have hn : n + 1 ∈ S := ⟨by omega, gap_outside_range hlo (by omega)⟩
      refine ⟨k, by omega, by omega, ?_⟩
      rw [b.eq_3, if_pos hn, hb]
      omega

open Classical in
private theorem complement_rank {k x : ℕ} (lo : c k < x) (hi : x < c (k + 1)) :
    (Nat.count (· ∈ S) x) + (k + 1) = x := by
  classical
  have excluded : (Finset.range x).filter (fun t => t ∉ S) =
      (Finset.range (k + 1)).image c := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨ht, h⟩
      have hr : t ∈ Set.range c := by
        by_contra hn
        apply h
        refine ⟨Nat.pos_of_ne_zero ?_, hn⟩
        rintro rfl
        exact hn ⟨0, c.eq_1⟩
      obtain ⟨j, rfl⟩ := hr
      exact ⟨j, c_strictMono.lt_iff_lt.mp (ht.trans hi), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(c_strictMono.monotone (by omega : j ≤ k)).trans_lt lo,
        fun h => h.2 ⟨j, rfl⟩⟩
  rw [Nat.count_eq_card_filter_range]
  simpa only [excluded, Finset.card_image_of_injective _ c_strictMono.injective,
    Finset.card_range] using (Finset.range x).card_filter_add_card_filter_not (· ∈ S)

end OMA.S_oeis_a055938

open OMA.S_oeis_a055938 in
theorem OMA.solution : type_of% @OMA.S_oeis_a055938.main := by
  classical
  rintro (_ | n) hn
  · omega
  obtain ⟨k, lo, hi, hb⟩ := b_gap n
  have h₁ : c (2*k+1) < b (n+1) := by rw [c_odd]; omega
  have h₂ : b (n+1) < c (2*k+1+1) := by
    rw [show 2*k+1+1 = 2*(k+1) by omega, c_even]
    omega
  have hm : b (n+1) ∈ S := ⟨by omega, gap_outside_range h₁ h₂⟩
  have rank := complement_rank h₁ h₂
  simpa only [show Nat.count (· ∈ S) (b (n+1)) = n by omega, Nat.add_sub_cancel]
    using (Nat.nth_count (p := fun m => m ∈ S) hm).symm
