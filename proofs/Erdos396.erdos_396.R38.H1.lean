import OMAReductions.R_Erdos396_erdos_396_R38
import Mathlib

namespace OMAFaddatE396R38

open Nat

theorem dsum (p : ℕ) (hp : p.Prime) (t m r : ℕ) (ht : t < p ^ r) :
    (p.digits (t + p ^ r * m)).sum = (p.digits t).sum + (p.digits m).sum := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hL : (p.digits t).length ≤ r := (Nat.digits_length_le_iff hp.one_lt t).mpr ht
  have h := Nat.digits_append_zeroes_append_digits (b := p) (k := r - (p.digits t).length)
    (m := m) (n := t) hp.one_lt hm
  rw [show (p.digits t).length + (r - (p.digits t).length) = r by omega] at h
  rw [← h]
  simp [List.sum_append, List.sum_replicate]

theorem key (p : ℕ) (hp : p.Prime) (x : ℕ) :
    (p - 1) * (x.centralBinom).factorization p + (p.digits (2 * x)).sum = 2 * (p.digits x).sum := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp]
  have h1 : padicValNat p ((2 * x)!) =
      padicValNat p x.centralBinom + padicValNat p (x !) + padicValNat p (x !) := by
    rw [← padicValNat.mul (Nat.centralBinom_ne_zero x) (Nat.factorial_ne_zero x),
      ← padicValNat.mul (mul_ne_zero (Nat.centralBinom_ne_zero x) (Nat.factorial_ne_zero x))
        (Nat.factorial_ne_zero x)]
    congr 1
    rw [Nat.centralBinom]
    have := Nat.choose_mul_factorial_mul_factorial (show x ≤ 2 * x by omega)
    rw [show 2 * x - x = x by omega] at this
    exact this.symm
  have h2 := sub_one_mul_padicValNat_factorial (p := p) (2 * x)
  have h3 := sub_one_mul_padicValNat_factorial (p := p) x
  have h4 := Nat.digit_sum_le p (2 * x)
  have h5 := Nat.digit_sum_le p x
  rw [h1, mul_add, mul_add] at h2
  generalize (p - 1) * padicValNat p x.centralBinom = A at h2 ⊢
  generalize (p - 1) * padicValNat p (x !) = B at h2 h3
  omega

theorem part1 (p r q t : ℕ) (hp : p.Prime) (ht : 2 * t < p ^ r) :
    ((p ^ r * q + t).centralBinom).factorization p =
      (q.centralBinom).factorization p + (t.centralBinom).factorization p := by
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have kn := key p hp (p ^ r * q + t)
  have kq := key p hp q
  have kt := key p hp t
  have s1 : (p.digits (p ^ r * q + t)).sum = (p.digits t).sum + (p.digits q).sum := by
    rw [add_comm]; exact dsum p hp t q r (by omega)
  have s2 : (p.digits (2 * (p ^ r * q + t))).sum = (p.digits (2 * t)).sum + (p.digits (2 * q)).sum := by
    rw [show 2 * (p ^ r * q + t) = 2 * t + p ^ r * (2 * q) by ring]
    exact dsum p hp (2 * t) (2 * q) r ht
  rw [s1] at kn
  rw [s2] at kn
  apply Nat.eq_of_mul_eq_mul_left hp1
  rw [mul_add]
  generalize (p - 1) * ((p ^ r * q + t).centralBinom).factorization p = A at kn ⊢
  generalize (p - 1) * (q.centralBinom).factorization p = B at kq ⊢
  generalize (p - 1) * (t.centralBinom).factorization p = C at kt ⊢
  omega

end OMAFaddatE396R38

open OMAFaddatE396R38 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R38.H1 := by
  refine ⟨fun p r q t hp ht => part1 p r q t hp ht, ?_, ?_⟩
  · intro p r q hp
    have h := part1 p r q 0 hp (by have := hp.pos; positivity)
    simpa using h
  · intro k n hkn h
    have hD : n.descFactorial (k + 1) ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    have hC : n.centralBinom ≠ 0 := Nat.centralBinom_ne_zero n
    rw [← Nat.factorization_le_iff_dvd hD hC, Finsupp.le_def]
    intro p
    by_cases hp : p.Prime
    · by_cases hdvd : p ∣ n.descFactorial (k + 1)
      · rcases h p hp hdvd with ⟨r, hr, hle⟩ | hle
        · have e := part1 p r (n / p ^ r) (n % p ^ r) hp hr
          rw [Nat.div_add_mod] at e
          rw [e]
          omega
        · exact hle
      · rw [Nat.factorization_eq_zero_of_not_dvd hdvd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
