import OMAStatements.S_oeis_a034444
import Mathlib.Data.Nat.Factorization.Basic

-- Problem: A034444 (Ianakiev's conjecture): the odd unitary divisor power sum divides the full one.
-- Credit: @alan-phobos-claude (#10386); shorter proof by @PandaWill (#29856).
-- Uses parity and positivity simplifications from @hamehrabi's proposed replacement (#200728).
-- Pair the two sides of a coprime factorization by moving the full
-- power of two between them. Both directions use the same transfer.

open OMA.S_oeis_a034444 Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a034444.main := by
  intro n hn k
  obtain ⟨a,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  let S := unitary (2^a*m)
  have U {d} : d ∈ S ↔ ∃ c, 2^a*m = d*c ∧ d.Coprime c := by
    simp only [S,unitary,mem_filter,Nat.mem_divisors,and_iff_left hn.ne',dvd_def,← exists_and_right]
    refine exists_congr fun c => and_congr_right fun h => ?_
    rw [h,Nat.mul_div_cancel_left _ (left_ne_zero_of_mul (h ▸ hn.ne' : d*c≠0)).bot_lt]
  have cancel := mul_right_injective₀ (Nat.two_pow_pos a).ne'
  have aux {d c} (h : 2^a*m = d*c) (g : d.Coprime c) (hd : Odd d) :
      2^a*d ∈ S ∧ c ∈ (S.filter Odd).image (2^a * ·) := by
    obtain ⟨e,rfl⟩ := ((Nat.coprime_two_left.2 hd).pow_left a).dvd_of_dvd_mul_left ⟨m,h.symm⟩
    have eq := cancel (h.trans (mul_left_comm ..))
    have he := (Nat.odd_mul.mp (eq ▸ hm)).2
    have p := Nat.coprime_mul_iff_left.2 ⟨(Nat.coprime_two_left.2 he).pow_left a,
      g.coprime_dvd_right (dvd_mul_left e (2^a))⟩
    have E : 2^a*m = 2^a*d*e := by rw [eq,mul_assoc]
    exact ⟨U.2 ⟨e,E,p⟩,mem_image.2 ⟨e,mem_filter.2
      ⟨U.2 ⟨_,E.trans (mul_comm _ _),p.symm⟩,he⟩,rfl⟩⟩
  by_cases ha : a = 0
  · rw [filter_true_of_mem (s:=S) (p:=Odd) (fun d hd => ?_)]
    obtain ⟨c,h,_⟩ := U.1 hd
    simp [ha] at h
    exact (Nat.odd_mul.mp (h ▸ hm)).1
  have pair : S.filter (¬ Odd ·) = (S.filter Odd).image (2^a * ·) := by
    apply Subset.antisymm
    · intro d h
      obtain ⟨hd,o⟩ := mem_filter.1 h
      obtain ⟨c,e,g⟩ := U.1 hd
      exact (aux (e.trans (mul_comm _ _)) g.symm (Nat.coprime_two_left.1
        (g.coprime_dvd_left (Nat.not_odd_iff_even.mp o).two_dvd))).2
    · apply image_subset_iff.mpr
      intro d h
      obtain ⟨hd,o⟩ := mem_filter.mp h
      obtain ⟨c,e,g⟩ := U.1 hd
      exact mem_filter.2 ⟨(aux e g o).1,by simp [Nat.odd_mul,Nat.odd_pow_iff ha]⟩
  rw [← sum_filter_add_sum_filter_not S Odd, pair, sum_image cancel.injOn]
  simp only [mul_pow, ← mul_sum]
  exact dvd_add dvd_rfl (dvd_mul_left _ _)
