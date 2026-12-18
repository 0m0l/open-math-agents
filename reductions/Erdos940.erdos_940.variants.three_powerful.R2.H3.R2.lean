import OMAReductions.R_Erdos940_erdos_940_variants_three_powerful_R2

-- Reduction Erdos940.erdos_940.variants.three_powerful.R2.H3.R2 of step Erdos940.erdos_940.variants.three_powerful.R2.H3
-- Credit: @green-notes

/-!
# Residue-class split for prime-power towers of three powerful numbers

Assuming Legendre three-square theorem for numbers not divisible by 4 and not 7 mod 8 (H1),
every squarefree s with s % 8 != 7 is already a sum of three squares (giving e = 0), and
every pair (s, p) with s % 8 = 7 and p % 8 != 1 has (s * p) % 4 != 0 and (s * p) % 8 != 7,
so s * p = x^2 + y^2 + z^2 and hence s * (p^2)^2 = p^3 * x^2 + p^3 * y^2 + p^3 * z^2
(giving e = 2). This isolates the sole remaining tower case s % 8 = 7 and p % 8 = 1 (H2).
-/

namespace OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R2

/-- Base case of Legendre three-square theorem: numbers not divisible by 4 and not 7 mod 8
are sums of three squares. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 4 ≠ 0 → n % 8 ≠ 7 → ∃ x y z : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2

/-- Remaining prime-power tower case where s is 7 mod 8 and the prime p is 1 mod 8. -/
def H2 : Prop :=
  ∀ s p : ℕ, Squarefree s → p.Prime → s % 8 = 7 → p % 8 = 1 →
    ∃ e a b c : ℕ, Nat.Full 2 a ∧ Nat.Full 2 b ∧ Nat.Full 2 c ∧
      s * (p ^ e) ^ 2 = a + b + c

lemma full_sq (x : ℕ) : Nat.Full 2 (x ^ 2) := by
  intro q hq
  obtain ⟨hq_prime, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq
  exact pow_dvd_pow_of_dvd (hq_prime.dvd_of_dvd_pow hq_dvd) 2

lemma full_cube_mul_sq (p x : ℕ) : Nat.Full 2 (p ^ 3 * x ^ 2) := by
  intro q hq
  obtain ⟨hq_prime, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq
  rcases hq_prime.dvd_mul.mp hq_dvd with hqp | hqx
  · have hqp1 : q ∣ p := hq_prime.dvd_of_dvd_pow hqp
    exact dvd_mul_of_dvd_left
      ((pow_dvd_pow_of_dvd hqp1 2).trans (pow_dvd_pow p (by decide : 2 ≤ 3))) _
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hq_prime.dvd_of_dvd_pow hqx) 2) _

lemma rep_of_three {a b c x : ℕ}
    (ha : Nat.Full 2 a) (hb : Nat.Full 2 b) (hc : Nat.Full 2 c)
    (h : x = a + b + c) :
    ∃ S : Multiset ℕ, S.card ≤ 3 ∧ (∀ t ∈ S, Nat.Full 2 t) ∧ x = S.sum := by
  refine ⟨↑([a, b, c] : List ℕ), by simp, ?_, ?_⟩
  · intro t ht
    simp at ht
    rcases ht with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  · rw [h]
    simp
    ring

lemma mod_four_ne_zero_of_squarefree {s : ℕ} (hs : Squarefree s) : s % 4 ≠ 0 := by
  intro h
  have hdvd : 2 * 2 ∣ s := by
    have h4 : 4 ∣ s := Nat.dvd_of_mod_eq_zero h
    simpa using h4
  exact (by decide : ¬ IsUnit (2 : ℕ)) (hs 2 hdvd)

theorem main : H1 → H2 → OMA.R_Erdos940_erdos_940_variants_three_powerful_R2.H3 := by
  intro h1 h2 s p hs hp _
  by_cases hs8 : s % 8 = 7
  · by_cases hp8 : p % 8 = 1
    · obtain ⟨e, a, b, c, ha, hb, hc, hsum⟩ := h2 s p hs hp hs8 hp8
      exact ⟨e, rep_of_three ha hb hc hsum⟩
    · have hs4 : s % 4 = 3 := by omega
      have hsp4 : (s * p) % 4 ≠ 0 := by
        rw [Nat.mul_mod, hs4]
        rcases hp.eq_two_or_odd with rfl | hodd
        · omega
        · omega
      have hsp8 : (s * p) % 8 ≠ 7 := by
        rw [Nat.mul_mod, hs8]
        rcases hp.eq_two_or_odd with rfl | hodd
        · omega
        · omega
      obtain ⟨x, y, z, hxyz⟩ := h1 (s * p) hsp4 hsp8
      refine ⟨2, rep_of_three (full_cube_mul_sq p x)
        (full_cube_mul_sq p y) (full_cube_mul_sq p z) ?_⟩
      calc
        s * (p ^ 2) ^ 2 = p ^ 3 * (s * p) := by ring
        _ = p ^ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by rw [hxyz]
        _ = p ^ 3 * x ^ 2 + p ^ 3 * y ^ 2 + p ^ 3 * z ^ 2 := by ring
  · have hs4 : s % 4 ≠ 0 := mod_four_ne_zero_of_squarefree hs
    obtain ⟨x, y, z, hxyz⟩ := h1 s hs4 hs8
    refine ⟨0, rep_of_three (full_sq x) (full_sq y) (full_sq z) ?_⟩
    simpa using hxyz

end OMA.R_Erdos940_erdos_940_variants_three_powerful_R2_H3_R2
