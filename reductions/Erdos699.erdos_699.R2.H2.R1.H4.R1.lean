import OMAReductions.R_Erdos699_erdos_699_R2_H2_R1
import Mathlib

-- Credit: @TheBeems
/-!
# Odd rows and restrictions on the even rows

If an odd row has no common prime, the part of `n` prime to three must
divide `j`. This forces `n = 3*j`. A prime divisor of `n-2` is then a
common prime: it divides none of `j`, `j-1`, `j-2`.

For an even row, the same binomial identity at index two forces the
part of `n-1` prime to three to divide `j*(j-1)`. The two remaining
hypotheses distinguish whether three divides `n-1`.

See the cubic-case analysis in the primary research note
https://erdosproblems.ai/wiki/research/erdos_699/proofs/details/cutoff_and_cubic .
-/

namespace OMA.R_Erdos699_erdos_699_R2_H2_R1_H4_R1

private theorem six_choose (n : ℕ) : n*(n-1)*(n-2) = 6*n.choose 3 := by
  simpa [Nat.descFactorial, Nat.factorial, mul_comm, mul_left_comm, mul_assoc] using
    Nat.descFactorial_eq_factorial_mul_choose n 3

private theorem twice_choose (n : ℕ) : n*(n-1) = 2*n.choose 2 := by
  simpa [Nat.descFactorial, Nat.factorial, mul_comm, mul_left_comm, mul_assoc] using
    Nat.descFactorial_eq_factorial_mul_choose n 2

private theorem choose_times_index {n j : ℕ} (hj : 1 ≤ j) :
    n.choose j * j = n*(n-1).choose (j-1) := by
  simpa only [Nat.choose_one_right] using (Nat.choose_mul (n:=n) hj)

private theorem choose_times_two_indices {n j : ℕ} (hj : 2 ≤ j) :
    n.choose j * (j*(j-1)) = (n*(n-1))*(n-2).choose (j-2) := by
  calc
    _ = 2*(n.choose j * j.choose 2) := by rw [twice_choose j]; ring
    _ = 2*(n.choose 2 * (n-2).choose (j-2)) := by rw [Nat.choose_mul hj]
    _ = _ := by rw [twice_choose n]; ring

private theorem prime_at_least_five {p m : ℕ} (hp : p.Prime) (hd : p ∣ m)
    (h₂ : ¬ 2 ∣ m) (h₃ : ¬ 3 ∣ m) : 5 ≤ p := by
  have hp₂ : p ≠ 2 := fun h => h₂ (h ▸ hd)
  have hp₃ : p ≠ 3 := fun h => h₃ (h ▸ hd)
  have hodd := hp.odd_of_ne_two hp₂
  rw [Nat.odd_iff] at hodd
  have hlo := hp.two_le
  omega

private theorem prime_dvd_choose_three {n p : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p)
    (hd : p ∣ n*(n-1)*(n-2)) : p ∣ n.choose 3 := by
  rw [six_choose] at hd
  rcases hp.dvd_mul.mp hd with h6 | h
  · have h23 : p ∣ 2*3 := h6
    rcases hp.dvd_mul.mp h23 with h2 | h3
    · exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < (2 : ℕ)) (by omega) h2).elim
    · exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < (3 : ℕ)) (by omega) h3).elim
  · exact h

private theorem nine_not_dvd_product {n : ℕ} (h₃ : ¬ 3 ∣ n.choose 3) :
    ¬ 9 ∣ n*(n-1)*(n-2) := by
  rintro ⟨k,hk⟩
  rw [six_choose] at hk
  have hd : 3 ∣ 2*n.choose 3 := ⟨k, by omega⟩
  rcases (by decide : Nat.Prime 3).dvd_mul.mp hd with h | h
  · exact (by decide : ¬ (3 : ℕ) ∣ 2) h
  · exact h₃ h

private theorem three_free_quotient {a m : ℕ} (hm : m = 3*a) (h₉ : ¬ 9 ∣ m) :
    ¬ 3 ∣ a := by
  rintro ⟨k,hk⟩
  apply h₉
  refine ⟨k, ?_⟩
  rw [hm, hk]
  ring

private theorem coprime_without_common {t n j : ℕ} (h₂ : ¬ 2 ∣ t) (h₃ : ¬ 3 ∣ t)
    (ht : t ∣ n*(n-1)*(n-2))
    (hno : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    t.Coprime (n.choose j) := by
  by_contra h
  obtain ⟨p,hp,hpt,hpj⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hp₅ := prime_at_least_five hp hpt h₂ h₃
  have hpn := prime_dvd_choose_three hp hp₅ (hpt.trans ht)
  exact hno ⟨p,hp,by omega,Nat.dvd_gcd hpn hpj⟩

private theorem top_divides_index {t n j : ℕ} (hj : 1 ≤ j) (ht : t ∣ n)
    (h₂ : ¬ 2 ∣ t) (h₃ : ¬ 3 ∣ t)
    (hno : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) : t ∣ j := by
  have htProd : t ∣ n*(n-1)*(n-2) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ht (n-1)) (n-2)
  have hcop := coprime_without_common h₂ h₃ htProd hno
  apply hcop.dvd_of_dvd_mul_left
  rw [choose_times_index hj]
  exact dvd_mul_of_dvd_left ht _

private theorem next_divides_two_indices {t n j : ℕ} (hj : 2 ≤ j) (ht : t ∣ n-1)
    (h₂ : ¬ 2 ∣ t) (h₃ : ¬ 3 ∣ t)
    (hno : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)) :
    t ∣ j*(j-1) := by
  have hpair := dvd_mul_of_dvd_right ht n
  have htProd : t ∣ n*(n-1)*(n-2) := dvd_mul_of_dvd_left hpair (n-2)
  have hcop := coprime_without_common h₂ h₃ htProd hno
  apply hcop.dvd_of_dvd_mul_left
  rw [choose_times_two_indices hj]
  exact dvd_mul_of_dvd_left hpair _

private theorem no_divisor_at_index_offsets {n j p k : ℕ} (hn : n = 3*j) (hj : 4 ≤ j)
    (hp : 5 ≤ p) (hpn : p ∣ n-2) (hk : k ≤ 2) : ¬ p ∣ j-k := by
  intro hd
  have hscaled := dvd_mul_of_dvd_right hd 3
  rw [show 3*(j-k) = n-3*k by omega] at hscaled
  by_cases hz : k = 0
  · have hsub := Nat.dvd_sub hscaled hpn
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hsub
  · have hsub := Nat.dvd_sub hpn hscaled
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hsub

private theorem one_third_common {n j : ℕ} (hn : n = 3*j) (hj : 4 ≤ j) (hodd : n%2 = 1) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (show n-2 ≠ 1 by omega)
  have hp₅ := prime_at_least_five hp hpn (by omega) (by omega)
  have hpTop : p ∣ n*(n-1)*(n-2) := dvd_mul_of_dvd_right hpn (n*(n-1))
  have hC₃ := prime_dvd_choose_three hp hp₅ hpTop
  have hNot : ¬ p ∣ j.choose 3 := by
    intro h
    have hprod : p ∣ j*(j-1)*(j-2) := by
      rw [six_choose]
      exact dvd_mul_of_dvd_right h 6
    rcases hp.dvd_mul.mp hprod with h01 | h2
    · rcases hp.dvd_mul.mp h01 with h0 | h1
      · exact no_divisor_at_index_offsets (k:=0) hn hj hp₅ hpn (by decide) (by simpa using h0)
      · exact no_divisor_at_index_offsets (k:=1) hn hj hp₅ hpn (by decide) h1
    · exact no_divisor_at_index_offsets (k:=2) hn hj hp₅ hpn (by decide) h2
  have hpMul : p ∣ n.choose j * j.choose 3 := by
    rw [Nat.choose_mul (by omega : 3 ≤ j)]
    exact dvd_mul_of_dvd_left hC₃ _
  exact ⟨p,hp,by omega,Nat.dvd_gcd hC₃ ((hp.dvd_mul.mp hpMul).resolve_right hNot)⟩

private theorem odd_common {n j : ℕ} (hj : 4 ≤ j) (hhalf : j ≤ n/2)
    (hodd : n%2 = 1) (h₃ : ¬ 3 ∣ n.choose 3) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j) := by
  by_contra hno
  have hn₂ : ¬ 2 ∣ n := by omega
  have hnTop : n ∣ n*(n-1)*(n-2) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl n) (n-1)) (n-2)
  have hn₉ : ¬ 9 ∣ n := fun h => nine_not_dvd_product h₃ (h.trans hnTop)
  by_cases hn₃ : 3 ∣ n
  · obtain ⟨a,ha⟩ := hn₃
    have haN : a ∣ n := by rw [ha]; exact dvd_mul_of_dvd_right (dvd_refl a) 3
    have ha₂ : ¬ 2 ∣ a := fun h => hn₂ (h.trans haN)
    have ha₃ := three_free_quotient ha hn₉
    have haJ := top_divides_index (by omega : 1 ≤ j) haN ha₂ ha₃ hno
    obtain ⟨k,hk⟩ := haJ
    have hapos : 0 < a := by omega
    have hkpos : 0 < k := by
      by_contra! hsmall
      have hk0 : k = 0 := by omega
      rw [hk0, mul_zero] at hk
      omega
    have hk1 : k = 1 := by
      by_contra hc
      have hk2 : 2 ≤ k := by omega
      have hlarge : a*2 ≤ j := by rw [hk]; exact Nat.mul_le_mul_left _ hk2
      omega
    rw [hk1, mul_one] at hk
    have hnj : n = 3*j := by rw [hk]; exact ha
    exact hno (one_third_common hnj hj hodd)
  · have hnJ := top_divides_index (by omega : 1 ≤ j) (dvd_refl n) hn₂ hn₃ hno
    have hn_le := Nat.le_of_dvd (by omega : 0 < j) hnJ
    omega

/-- In the even rows with `3 ∤ n-1`, the full odd neighbor divides the two indices. -/
def H1 : Prop := ∀ n j : ℕ, 4 ≤ j → j ≤ n/2 →
  2 < (n/2-1).primeFactors.card → ¬ 3 ∣ n.choose 3 →
  n%2 = 0 → ¬ 3 ∣ n-1 → (n-1) ∣ j*(j-1) →
  ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)

/-- If three divides the odd neighbor, its prime-to-three part divides the two indices. -/
def H2 : Prop := ∀ n j : ℕ, 4 ≤ j → j ≤ n/2 →
  2 < (n/2-1).primeFactors.card → ¬ 3 ∣ n.choose 3 →
  n%2 = 0 → 3 ∣ n-1 → ¬ 3 ∣ (n-1)/3 → (n-1)/3 ∣ j*(j-1) →
  ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R2_H2_R1.H4 := by
  intro h1 h2 n j hj hhalf hcard h₃
  by_cases hodd : n%2 = 1
  · exact odd_common hj hhalf hodd h₃
  · have heven : n%2 = 0 := by omega
    have hn₂ : ¬ 2 ∣ n-1 := by omega
    by_cases hno : ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (n.choose 3) (n.choose j)
    · exact hno
    · by_cases hm₃ : 3 ∣ n-1
      · obtain ⟨a,ha⟩ := hm₃
        have hmTop : n-1 ∣ n*(n-1)*(n-2) :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl (n-1)) n) (n-2)
        have hm₉ : ¬ 9 ∣ n-1 := fun h => nine_not_dvd_product h₃ (h.trans hmTop)
        have haM : a ∣ n-1 := by rw [ha]; exact dvd_mul_of_dvd_right (dvd_refl a) 3
        have ha₂ : ¬ 2 ∣ a := fun h => hn₂ (h.trans haM)
        have ha₃ := three_free_quotient ha hm₉
        have haJ := next_divides_two_indices (by omega : 2 ≤ j) haM ha₂ ha₃ hno
        have he : (n-1)/3 = a := by omega
        exact h2 n j hj hhalf hcard h₃ heven ⟨a,ha⟩
          (by simpa only [he] using ha₃) (by simpa only [he] using haJ)
      · have hmJ := next_divides_two_indices (by omega : 2 ≤ j) (dvd_refl (n-1)) hn₂ hm₃ hno
        exact h1 n j hj hhalf hcard h₃ heven hm₃ hmJ

end OMA.R_Erdos699_erdos_699_R2_H2_R1_H4_R1
