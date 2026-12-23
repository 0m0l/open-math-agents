import OMAReductions.R_oeis_a067803_R1_H1_R1
import Mathlib

/-!
# Parity obstruction for A067803 when n is 5 mod 8

For odd integers `n` congruent to `5 mod 8`, neither `n` nor `(n + 1) / 2` (which is `3 mod 4`)
is a perfect square. Pairing complementary divisors `d` and `m / d` shows that `sigma 1 m`
is even for every odd non-square `m`. By multiplicativity of `sigma 1` on `n + 1 = 2 * m`
with `m` odd, both `sigma 1 n` and `sigma 1 (n + 1)` are even, so `sigma 1 (n + 1) + n`
is odd and cannot equal `sigma 1 n`.
-/

open ArithmeticFunction

private lemma not_sq_mod_eight_five {m : ℕ} (hm : m % 8 = 5) (d : ℕ) : d * d ≠ m := by
  intro hd
  have hmod : (d * d) % 8 = 5 := by omega
  rw [Nat.mul_mod] at hmod
  rcases (by omega :
      d % 8 = 0 ∨ d % 8 = 1 ∨ d % 8 = 2 ∨ d % 8 = 3 ∨
      d % 8 = 4 ∨ d % 8 = 5 ∨ d % 8 = 6 ∨ d % 8 = 7) with
    h | h | h | h | h | h | h | h <;> simp [h] at hmod

private lemma not_sq_mod_four_three {m : ℕ} (hm : m % 4 = 3) (d : ℕ) : d * d ≠ m := by
  intro hd
  have hmod : (d * d) % 4 = 3 := by omega
  rw [Nat.mul_mod] at hmod
  rcases (by omega : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3) with
    h | h | h | h <;> simp [h] at hmod

private lemma odd_dvd_of_odd {m d : ℕ} (hm : Odd m) (hd : d ∣ m) : d % 2 = 1 := by
  have hnot : ¬ 2 ∣ d := fun h2d =>
    (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr (h2d.trans hd))
  have hmod : d % 2 ≠ 0 := fun h0 => hnot (Nat.dvd_of_mod_eq_zero h0)
  omega

private lemma even_sigma_one_of_odd_not_sq {m : ℕ} (hm_pos : 0 < m) (hm_odd : Odd m)
    (hm_nsq : ∀ d : ℕ, d * d ≠ m) : Even (sigma 1 m) := by
  rw [sigma_one_apply]
  let L := m.divisors.filter fun d => d < m / d
  let U := m.divisors.filter fun d => ¬ d < m / d
  have hsplit : ∑ d ∈ m.divisors, d = (∑ d ∈ L, d) + ∑ d ∈ U, d := by
    simpa [L, U] using (Finset.sum_filter_add_sum_filter_not m.divisors (fun d => d < m / d) id).symm
  have hbij : ∑ d ∈ U, d = ∑ d ∈ L, m / d := by
    refine Finset.sum_bij (fun d _ => m / d) ?_ ?_ ?_ ?_
    · intro d hd
      have hd_div : d ∈ m.divisors := (Finset.mem_filter.mp hd).1
      have hd_dvd : d ∣ m := (Nat.mem_divisors.mp hd_div).1
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd
      have hdiv_dvd : m / d ∣ m := Nat.div_dvd_of_dvd hd_dvd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hm_pos
      have hquot_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm_pos hd_dvd) hd_pos
      have hdiv_div : m / (m / d) = d :=
        Nat.div_eq_of_eq_mul_left hquot_pos hmul.symm
      have hne : d ≠ m / d := by
        intro heq
        apply hm_nsq d
        simpa [← heq] using hmul
      have hlt : m / d < d := lt_of_le_of_ne (Nat.le_of_not_lt (Finset.mem_filter.mp hd).2) hne.symm
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv_dvd, hm_pos.ne'⟩, ?_⟩
      simpa [hdiv_div] using hlt
    · intro d₁ hd₁ d₂ hd₂ heq
      have hd₁_dvd : d₁ ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₁).1).1
      have hd₂_dvd : d₂ ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₂).1).1
      have h₁ : d₁ * (m / d₁) = m := Nat.mul_div_cancel' hd₁_dvd
      have h₂ : d₂ * (m / d₂) = m := Nat.mul_div_cancel' hd₂_dvd
      have hq₁ : 0 < m / d₁ :=
        Nat.div_pos (Nat.le_of_dvd hm_pos hd₁_dvd) (Nat.pos_of_dvd_of_pos hd₁_dvd hm_pos)
      have hmul_eq : d₁ * (m / d₁) = d₂ * (m / d₁) := by
        calc
          d₁ * (m / d₁) = m := h₁
          _ = d₂ * (m / d₂) := h₂.symm
          _ = d₂ * (m / d₁) := by rw [heq]
      exact Nat.eq_of_mul_eq_mul_right hq₁ hmul_eq
    · intro u hu
      have hu_div : u ∈ m.divisors := (Finset.mem_filter.mp hu).1
      have hu_dvd : u ∣ m := (Nat.mem_divisors.mp hu_div).1
      have hlt : u < m / u := (Finset.mem_filter.mp hu).2
      have hmul : u * (m / u) = m := Nat.mul_div_cancel' hu_dvd
      have hu_pos : 0 < u := Nat.pos_of_dvd_of_pos hu_dvd hm_pos
      have hdiv_div : m / (m / u) = u :=
        Nat.div_eq_of_eq_mul_left (Nat.div_pos (Nat.le_of_dvd hm_pos hu_dvd) hu_pos) hmul.symm
      refine ⟨m / u, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hu_dvd, hm_pos.ne'⟩, ?_⟩, hdiv_div⟩
      rw [hdiv_div]
      exact not_lt.mpr hlt.le
    · intro d ha
      have hd_dvd : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hd_dvd
      have hquot_pos : 0 < m / d :=
        Nat.div_pos (Nat.le_of_dvd hm_pos hd_dvd) (Nat.pos_of_dvd_of_pos hd_dvd hm_pos)
      exact (Nat.div_eq_of_eq_mul_left hquot_pos hmul.symm).symm
  rw [hsplit, hbij, ← Finset.sum_add_distrib]
  refine even_iff_two_dvd.mpr (Finset.dvd_sum fun d hd => ?_)
  have hd_dvd : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
  have hqd_dvd : m / d ∣ m := Nat.div_dvd_of_dvd hd_dvd
  have hd_mod : d % 2 = 1 := odd_dvd_of_odd hm_odd hd_dvd
  have hqd_mod : (m / d) % 2 = 1 := odd_dvd_of_odd hm_odd hqd_dvd
  exact ⟨(d + m / d) / 2, by omega⟩

theorem OMA.solution : OMA.R_oeis_a067803_R1_H1_R1.H2 := by
  intro n hodd hn8 _ heq
  have hn_pos : 0 < n := by omega
  have heven_n : Even (sigma 1 n) :=
    even_sigma_one_of_odd_not_sq hn_pos hodd (not_sq_mod_eight_five hn8)
  let m : ℕ := (n + 1) / 2
  have hm_eq : n + 1 = 2 * m := by dsimp [m]; omega
  have hm_mod : m % 4 = 3 := by dsimp [m]; omega
  have hm_pos : 0 < m := by dsimp [m]; omega
  have hm_odd : Odd m := Nat.odd_iff.mpr (by omega)
  have heven_m : Even (sigma 1 m) :=
    even_sigma_one_of_odd_not_sq hm_pos hm_odd (not_sq_mod_four_three hm_mod)
  have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm_odd
  have hmult : sigma 1 (2 * m) = sigma 1 2 * sigma 1 m :=
    (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
  have heven_n1 : Even (sigma 1 (n + 1)) := by
    rw [hm_eq, hmult]
    exact heven_m.mul_left (sigma 1 2)
  rw [even_iff_two_dvd] at heven_n heven_n1
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  omega
