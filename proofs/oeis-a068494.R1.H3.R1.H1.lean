import OMAReductions.R_oeis_a068494_R1_H3_R1

-- Step oeis-a068494.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a068494.R1.H3.R1
-- Credit: @YevhenDiachenko0
-- Lehmer's totient condition with at most three prime factors. For squarefree n,
-- n = ∏ p and φ(n) = ∏ (p - 1); n % φ(n) = 1 gives n = k φ(n) + 1. Two primes:
-- (a+1)(b+1) = abk + 1 is impossible; three primes: (k-1)abc = ab+bc+ca+a+b+c forces
-- a = 2, b = 4, c ≤ 14, and the remaining values fail (c = 14 would be 15, not prime).
-- The exceptional products 3·5·7, 3·5·11, 3·5·13 also appear in the desk PLAN note by @DTitovAI.

namespace OMA.F1A068494

/-- Two odd primes `a + 1 < b + 1`: `(a+1)(b+1) - 1` is never a multiple of `a b`. -/
theorem key2 (a b k : ℕ) (ha : 2 ≤ a) (hab : a < b)
    (h : (a + 1) * (b + 1) = a * b * k + 1) : False := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k <;> nlinarith
  · have h1 : a * b * 2 ≤ a * b * k := Nat.mul_le_mul_left _ hk
    have h2 : 2 * b ≤ a * b := Nat.mul_le_mul_right _ ha
    nlinarith

/-- Three odd primes `a + 1 < b + 1 < c + 1` (none equal to `15`):
`(a+1)(b+1)(c+1) - 1` is never a multiple of `a b c`. -/
theorem key3 (a b c k : ℕ) (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (hea : a % 2 = 0) (heb : b % 2 = 0) (hec : c % 2 = 0) (hc : c ≠ 14)
    (h : (a + 1) * (b + 1) * (c + 1) = a * b * c * k + 1) : False := by
  have hb3 : 3 ≤ b := by omega
  have hc4 : 4 ≤ c := by omega
  have hlow : (2 + 1) * (3 + 1) * (4 + 1) ≤ (a + 1) * (b + 1) * (c + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  rcases Nat.lt_or_ge k 2 with hk | hk
  · interval_cases k
    · omega
    · have hab' : 0 < a * b := Nat.mul_pos (by omega) (by omega)
      nlinarith
  have h1 : a * b * c * 2 ≤ a * b * c * k := Nat.mul_le_mul_left _ hk
  have hle : a * b * c * 2 + 1 ≤ (a + 1) * (b + 1) * (c + 1) := by linarith
  rcases Nat.lt_or_ge a 4 with ha4 | ha4
  · have ha2 : a = 2 := by omega
    subst ha2
    rcases Nat.lt_or_ge b 6 with hb6 | hb6
    · have hb4 : b = 4 := by omega
      subst hb4
      have hc14 : c ≤ 14 := by nlinarith
      interval_cases c <;> omega
    · have h6 : 6 * c ≤ b * c := Nat.mul_le_mul_right _ hb6
      nlinarith
  · have hb6 : 6 ≤ b := by omega
    have h1' : 4 * (b * c) ≤ a * (b * c) := Nat.mul_le_mul_right _ ha4
    have h2 : a * b ≤ c * b := Nat.mul_le_mul_right _ (by omega)
    have h3 : c * a ≤ c * b := Nat.mul_le_mul_left _ (by omega)
    have h4 : 6 * c ≤ b * c := Nat.mul_le_mul_right _ hb6
    nlinarith

/-- `key3` for three distinct values in any order. -/
theorem key3s (a b c k : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hea : a % 2 = 0) (heb : b % 2 = 0) (hec : c % 2 = 0)
    (ha' : a ≠ 14) (hb' : b ≠ 14) (hc' : c ≠ 14)
    (h : (a + 1) * (b + 1) * (c + 1) = a * b * c * k + 1) : False := by
  rcases Nat.lt_or_gt_of_ne hab with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hbc with h3 | h3
  · exact key3 a b c k ha h1 h3 hea heb hec hc' h
  · exact key3 a c b k ha h2 h3 hea hec heb hb' (by
      calc (a + 1) * (c + 1) * (b + 1) = (a + 1) * (b + 1) * (c + 1) := by ring
        _ = a * b * c * k + 1 := h
        _ = a * c * b * k + 1 := by ring)
  · omega
  · exact key3 c a b k hc h2 h1 hec hea heb hb' (by
      calc (c + 1) * (a + 1) * (b + 1) = (a + 1) * (b + 1) * (c + 1) := by ring
        _ = a * b * c * k + 1 := h
        _ = c * a * b * k + 1 := by ring)
  · exact key3 b a c k hb h1 h2 heb hea hec hc' (by
      calc (b + 1) * (a + 1) * (c + 1) = (a + 1) * (b + 1) * (c + 1) := by ring
        _ = a * b * c * k + 1 := h
        _ = b * a * c * k + 1 := by ring)
  · omega
  · exact key3 b c a k hb h3 h2 heb hec hea ha' (by
      calc (b + 1) * (c + 1) * (a + 1) = (a + 1) * (b + 1) * (c + 1) := by ring
        _ = a * b * c * k + 1 := h
        _ = b * c * a * k + 1 := by ring)
  · exact key3 c b a k hc h3 h1 hec heb hea ha' (by
      calc (c + 1) * (b + 1) * (a + 1) = (a + 1) * (b + 1) * (c + 1) := by ring
        _ = a * b * c * k + 1 := h
        _ = c * b * a * k + 1 := by ring)

theorem H1_holds : ∀ n : ℕ, 2 < n → Odd n → Squarefree n → n.primeFactors.card ≤ 3 →
    n % Nat.totient n = 1 → Nat.Prime n := by
  intro n hn ho hsq hc hmod
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
  have hphi : Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := by
    have htot := Nat.totient_mul_prod_primeFactors n
    rw [hprod, mul_comm] at htot
    exact Nat.eq_of_mul_eq_mul_left (by omega) htot
  obtain ⟨k, hk⟩ : ∃ k, Nat.totient n * k + 1 = n := by
    refine ⟨n / Nat.totient n, ?_⟩
    have := Nat.div_add_mod n (Nat.totient n)
    rw [hmod] at this
    exact this
  rw [hphi] at hk
  have hf : ∀ p ∈ n.primeFactors, ∃ a, p = a + 1 ∧ 2 ≤ a ∧ a % 2 = 0 ∧ a ≠ 14 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpd)
    have hpo := hpp.eq_two_or_odd'.resolve_left hp2
    have hp15 : p ≠ 15 := by rintro rfl; norm_num at hpp
    obtain ⟨j, hj⟩ := hpo
    have := hpp.two_le
    exact ⟨p - 1, by omega, by omega, by omega, by omega⟩
  rcases (by omega : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨
      n.primeFactors.card = 2 ∨ n.primeFactors.card = 3) with h0 | h1 | h2 | h3
  · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hprod
    omega
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    have hxm : x ∈ n.primeFactors := by rw [hx]; exact Finset.mem_singleton_self x
    rw [hx, Finset.prod_singleton] at hprod
    rw [← hprod]
    exact Nat.prime_of_mem_primeFactors hxm
  · exfalso
    obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp h2
    obtain ⟨a, rfl, ha, -, -⟩ := hf x (by rw [hs]; simp)
    obtain ⟨b, rfl, hb, -, -⟩ := hf y (by rw [hs]; simp)
    rw [hs, Finset.prod_pair hxy] at hprod hk
    simp only [Nat.add_sub_cancel] at hk
    have hab : a ≠ b := fun e => hxy (by rw [e])
    rw [← hprod] at hk
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact key2 a b k ha h hk.symm
    · exact key2 b a k hb h (by
        calc (b + 1) * (a + 1) = (a + 1) * (b + 1) := by ring
          _ = a * b * k + 1 := hk.symm
          _ = b * a * k + 1 := by ring)
  · exfalso
    obtain ⟨x, y, z, hxy, hxz, hyz, hs⟩ := Finset.card_eq_three.mp h3
    obtain ⟨a, rfl, ha, hea, ha'⟩ := hf x (by rw [hs]; simp)
    obtain ⟨b, rfl, hb, heb, hb'⟩ := hf y (by rw [hs]; simp)
    obtain ⟨c, rfl, hc, hec, hc'⟩ := hf z (by rw [hs]; simp)
    have hx : a + 1 ∉ ({b + 1, c + 1} : Finset ℕ) := by simp; omega
    rw [hs, Finset.prod_insert hx, Finset.prod_pair hyz] at hprod hk
    simp only [Nat.add_sub_cancel] at hk
    rw [← hprod] at hk
    exact key3s a b c k ha hb hc (fun e => hxy (by rw [e])) (fun e => hxz (by rw [e]))
      (fun e => hyz (by rw [e])) hea heb hec ha' hb' hc' (by
        calc (a + 1) * (b + 1) * (c + 1) = (a + 1) * ((b + 1) * (c + 1)) := by ring
          _ = a * (b * c) * k + 1 := hk.symm
          _ = a * b * c * k + 1 := by ring)

end OMA.F1A068494

theorem OMA.solution : OMA.R_oeis_a068494_R1_H3_R1.H1 := OMA.F1A068494.H1_holds
