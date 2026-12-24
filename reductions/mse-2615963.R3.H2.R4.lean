import OMAReductions.R_mse_2615963_R3
import Mathlib

/-! Additional arithmetic constraints on signed Chebyshev candidates. -/

namespace OMA.R_mse_2615963_R3_H2_R4

open OMA.R_mse_2615963_R3

private theorem period_coprime {n d : ℕ} (hn : 1 ≤ n) (hd : d ∣ n - 1) : d.Coprime n := by
  change d.gcd n = 1
  apply Nat.dvd_one.mp
  have h := Nat.dvd_sub (Nat.gcd_dvd_right d n) ((Nat.gcd_dvd_left d n).trans hd)
  rw [show n - (n - 1) = 1 by omega] at h
  exact h

private theorem double_period {s t : ℕ} (hs : s % 4 = 2) (ht : 4 ∣ t)
    (hst : s ∣ t) : 2 * s ∣ t := by
  let u := s / 2
  have hu : 2 * u = s := by dsimp [u]; omega
  have ho : Odd u := by
    rw [Nat.odd_iff]
    dsimp [u]
    omega
  have hc : Nat.Coprime (2 ^ 2) u := ho.coprime_two_right.symm.pow_left 2
  have hdu : u ∣ s := ⟨2, by omega⟩
  have hd := hc.mul_dvd_of_dvd_of_dvd (by simpa using ht) (hdu.trans hst)
  convert hd using 1
  omega

private theorem plus_cofactor {p m : ℕ} (hp : 1 < p) (hm : 1 ≤ m)
    (h : p - 1 ∣ p * m - 1) : p - 1 ∣ m - 1 := by
  have hh : p * m - 1 = (p - 1) * m + (m - 1) := by
    have hp' : p - 1 + 1 = p := by omega
    have hm' : m - 1 + 1 = m := by omega
    have he : (p - 1) * m + (m - 1) + 1 = p * m := by
      calc
        (p - 1) * m + (m - 1) + 1 = (p - 1) * m + m := by omega
        _ = ((p - 1) + 1) * m := by ring
        _ = p * m := by rw [hp']
    omega
  rw [hh] at h
  exact (Nat.dvd_add_iff_right (dvd_mul_right _ _)).mpr h

private theorem minus_cofactor {p m : ℕ} (h : p + 1 ∣ p * m - 1)
    (hpos : 0 < p * m) : p + 1 ∣ m + 1 := by
  have hsum : (p * m - 1) + (m + 1) = (p + 1) * m := by
    have he : (p + 1) * m = p * m + m := by ring
    omega
  have hd : p + 1 ∣ (p * m - 1) + (m + 1) := by rw [hsum]; exact dvd_mul_right _ _
  exact (Nat.dvd_add_iff_right h).mpr hd

private theorem signed_three_mod4 {n p : ℕ} (hn : 1 < n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpd : p ∣ n) (hn4 : n % 4 = 3)
    (h : ((p - 1) ∣ (n - 1) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) 1) ∨
      ((p + 1) ∣ (n - 1) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) (-1))) :
    (p % 4 = 3 ∧ (2 * (p - 1) * p) ∣ (n / p - 1)) ∨
    (p % 4 = 1 ∧ (2 * (p + 1) * p) ∣ (n / p + 1)) := by
  let m := n / p
  have heq : p * m = n := by simpa [m, Nat.mul_comm] using Nat.div_mul_cancel hpd
  have hm : 1 ≤ m := by
    have hnp : p ≤ n := Nat.le_of_dvd (by omega) hpd
    exact Nat.div_pos hnp hp.pos
  have hpOdd := hp.odd_of_ne_two hp2
  have hprem := Nat.odd_iff.mp hpOdd
  have hnMinus : ¬ 4 ∣ n - 1 := by
    intro hdiv
    have hm := Nat.dvd_iff_mod_eq_zero.mp hdiv
    omega
  have h2 : ¬ p ∣ 2 := by
    intro hh
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hh
    have := hp.two_le
    omega
  have hmul4 : (p % 4 * (m % 4)) % 4 = 3 := by
    rw [← Nat.mul_mod, heq, hn4]
  rcases h with ⟨hper, hloc⟩ | ⟨hper, hloc⟩
  · have hp4 : p % 4 = 3 := by
      by_contra hh
      have hp1 : p % 4 = 1 := by omega
      exact hnMinus ((Nat.dvd_iff_mod_eq_zero.mpr (by omega : (p - 1) % 4 = 0)).trans hper)
    have hm4 : m % 4 = 1 := by
      rw [hp4] at hmul4
      omega
    have hperiod : p - 1 ∣ m - 1 := plus_cofactor hp.one_lt hm (heq.symm ▸ hper)
    have hdouble : 2 * (p - 1) ∣ m - 1 :=
      double_period (by omega) (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) hperiod
    have hlocal : p ∣ m - 1 := by
      have hd := Int.modEq_iff_dvd.mp hloc
      change (p : ℤ) ∣ 1 - (m : ℤ) at hd
      have hz : (p : ℤ) ∣ (m : ℤ) - 1 := by
        simpa only [neg_sub] using (dvd_neg.mpr hd)
      have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
      have hz' : (p : ℤ) ∣ ((m - 1 : ℕ) : ℤ) := by simpa only [hcast] using hz
      exact_mod_cast hz'
    have hc : (2 * (p - 1)).Coprime p := (hp.coprime_iff_not_dvd.mpr (fun h => by
      rcases hp.dvd_mul.mp h with ht | ht
      · exact h2 ht
      · have he := Nat.le_of_dvd (by have := hp.one_lt; omega : 0 < p - 1) ht
        omega)).symm
    exact Or.inl ⟨hp4, hc.mul_dvd_of_dvd_of_dvd hdouble hlocal⟩
  · have hp4 : p % 4 = 1 := by
      by_contra hh
      have hp3 : p % 4 = 3 := by omega
      exact hnMinus ((Nat.dvd_iff_mod_eq_zero.mpr (by omega : (p + 1) % 4 = 0)).trans hper)
    have hm4 : m % 4 = 3 := by
      rw [hp4] at hmul4
      omega
    have hperiod : p + 1 ∣ m + 1 := minus_cofactor (heq.symm ▸ hper) (by omega)
    have hdouble : 2 * (p + 1) ∣ m + 1 :=
      double_period (by omega) (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) hperiod
    have hlocal : p ∣ m + 1 := by
      have hd := Int.modEq_iff_dvd.mp hloc
      change (p : ℤ) ∣ -1 - (m : ℤ) at hd
      have hz : (p : ℤ) ∣ (m : ℤ) + 1 := by
        simpa only [neg_sub, sub_neg_eq_add] using (dvd_neg.mpr hd)
      exact_mod_cast hz
    have hc : (2 * (p + 1)).Coprime p := (hp.coprime_iff_not_dvd.mpr (fun h => by
      rcases hp.dvd_mul.mp h with ht | ht
      · exact h2 ht
      · have he := Nat.dvd_sub ht (dvd_rfl : p ∣ p)
        exact hp.ne_one (Nat.dvd_one.mp (by simpa using he)))).symm
    exact Or.inr ⟨hp4, hc.mul_dvd_of_dvd_of_dvd hdouble hlocal⟩

/-- The class equal to one modulo four has no factor of three. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → Squarefree n → Odd n → 5 ≤ n.primeFactors.card →
    n % 4 = 1 → ¬ 3 ∣ n →
    (∀ p ∈ n.primeFactors,
      ((p - 1) ∣ (n - 1) ∧ ¬ ((p + 1) ∣ (n - 1)) ∧
        Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) 1) ∨
      ((p + 1) ∣ (n - 1) ∧ ¬ ((p - 1) ∣ (n - 1)) ∧
        Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) (-1))) →
    (∀ p ∈ n.primeFactors, (p - 1).Coprime n ∨ (p + 1).Coprime n) → False

/-- The class equal to three modulo four fixes the sign and doubles the cofactor period. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ n.Prime → Squarefree n → Odd n → 5 ≤ n.primeFactors.card →
    n % 4 = 3 →
    (∀ p ∈ n.primeFactors,
      (p % 4 = 3 ∧ ¬ ((p + 1) ∣ (n - 1)) ∧ (2 * (p - 1) * p) ∣ (n / p - 1)) ∨
      (p % 4 = 1 ∧ ¬ ((p - 1) ∣ (n - 1)) ∧ (2 * (p + 1) * p) ∣ (n / p + 1))) →
    False

theorem main : H1 → H2 → OMA.R_mse_2615963_R3.H2 := by
  intro hone hthree n hn hnp hs ho hcard hall
  have ho' := Nat.odd_iff.mp ho
  rcases (by omega : n % 4 = 1 ∨ n % 4 = 3) with h4 | h4
  · have h3 : ¬ 3 ∣ n := by
      intro hd
      have hp : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hd, by omega⟩
      rcases hall 3 hp with ⟨_, hnot, _⟩ | ⟨_, hnot, _⟩
      · exact hnot (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
      · exact hnot (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
    apply hone n hn hnp hs ho hcard h4 h3 hall
    intro p hp
    rcases hall p hp with ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact Or.inl (period_coprime hn.le h)
    · exact Or.inr (period_coprime hn.le h)
  · apply hthree n hn hnp hs ho hcard h4
    intro p hp
    obtain ⟨hprime, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    have hp2 : p ≠ 2 := fun he =>
      Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr (he ▸ hpd))
    have h4n : ¬ 4 ∣ n - 1 := by
      intro hdiv
      have hz := Nat.dvd_iff_mod_eq_zero.mp hdiv
      omega
    rcases hall p hp with ⟨hper, hnot, hloc⟩ | ⟨hper, hnot, hloc⟩
    · rcases signed_three_mod4 hn hprime hp2 hpd h4 (Or.inl ⟨hper, hloc⟩) with
        ⟨hmod, hd⟩ | ⟨hmod, _⟩
      · exact Or.inl ⟨hmod, hnot, hd⟩
      · exact (h4n ((Nat.dvd_iff_mod_eq_zero.mpr (by omega : (p - 1) % 4 = 0)).trans hper)).elim
    · rcases signed_three_mod4 hn hprime hp2 hpd h4 (Or.inr ⟨hper, hloc⟩) with
        ⟨hmod, _⟩ | ⟨hmod, hd⟩
      · exact (h4n ((Nat.dvd_iff_mod_eq_zero.mpr (by omega : (p + 1) % 4 = 0)).trans hper)).elim
      · exact Or.inr ⟨hmod, hnot, hd⟩

end OMA.R_mse_2615963_R3_H2_R4
