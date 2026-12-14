import OMAStatements.S_arxiv_2003_04134
import Mathlib

open OMA.S_arxiv_2003_04134 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_04134.main := by
  intro n hn
  constructor
  · have := Nat.sum_div_divisors n (fun e => if e % 2 = n % 2 then 1 else 0)
    rw [D, Finset.card_filter, this, ← Finset.card_filter]
    rcases Nat.even_or_odd n with ⟨r, hr⟩ | ho
    · refine Finset.card_bij' (fun d _ => if d % 4 = 2 then d / 2 else d) (fun d _ => if d % 2 = 1 then 2 * d else d) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
        split_ifs with h
        · exact ⟨⟨(Nat.div_dvd_of_dvd (by omega)).trans hd.1.1, by omega⟩, by omega⟩
        · exact ⟨hd.1, h⟩
      · intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
        split_ifs with h
        · exact ⟨⟨Nat.Coprime.mul_dvd_of_dvd_of_dvd (by simp [Nat.coprime_two_left, Nat.odd_iff, h]) ⟨r, by omega⟩ hd.1.1, by omega⟩, by omega⟩
        · exact ⟨hd.1, by omega⟩
      · intro d hd
        simp only [Finset.mem_filter] at hd
        split_ifs <;> omega
      · intro d hd
        simp only [Finset.mem_filter] at hd
        split_ifs <;> omega
    · congr 1
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor <;> rintro ⟨⟨h, _⟩, -⟩ <;> have := (Odd.of_dvd_nat ho h) <;> simp_all [Nat.odd_iff] <;> omega
  · intro m hm
    obtain ⟨q, hq⟩ := Nat.gcd_dvd_left n m
    set g := n.gcd m
    have hg := Nat.gcd_pos_of_pos_left m hn
    have hng : n / g = q := by rw [hq, Nat.mul_div_cancel_left _ hg]
    simp only [D, C, Finset.mem_filter, Nat.mem_divisors]
    by_cases h : q % 2 = n % 2
    · refine ⟨g, ⟨⟨⟨Dvd.intro _ hq.symm, hn.ne'⟩, by rwa [hng]⟩, hm, .inl rfl⟩, ?_⟩
      rintro k ⟨⟨⟨⟨c, hc⟩, -⟩, -⟩, -, e | ⟨h4, e⟩⟩
      · exact e.symm
      · have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; omega)
        change g = 2 * k at e
        have e2 : n = k * (2 * q) := by rw [hq, e]; ring
        rw [e2, Nat.mul_div_cancel_left _ hk] at h4
        have : n % 2 = 0 := by rw [e2, mul_left_comm, Nat.mul_mod_right]
        omega
    · have h2 : n % 2 = 0 := by
        by_contra h'
        exact h (by have := Odd.of_dvd_nat (Nat.odd_iff.2 (by omega)) (Dvd.intro_left _ hq.symm); simp [Nat.odd_iff] at this; omega)
      have : g % 2 = 0 := by
        have := Nat.mul_mod g q 2
        rw [← hq] at this
        rcases Nat.mod_two_eq_zero_or_one g with h' | h' <;> simp_all
      have hk' : n = g / 2 * (2 * q) := by rw [hq, ← mul_assoc, Nat.div_mul_cancel (by omega : 2 ∣ g)]
      have e : n / (g / 2) = 2 * q := by rw [hk', Nat.mul_div_cancel_left _ (by omega)]
      refine ⟨g / 2, ⟨⟨⟨Dvd.intro _ hk'.symm, hn.ne'⟩, by omega⟩, hm, .inr ⟨by omega, by omega⟩⟩, ?_⟩
      rintro k ⟨⟨-, hD⟩, -, e' | ⟨-, e'⟩⟩
      · change g = k at e'
        rw [← e', hng] at hD
        exact absurd hD h
      · change g = 2 * k at e'
        omega
