import OMAReductions.R_oeis_a190275_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step oeis-a190275.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a190275.R1.H2.R1.H2.R1.H2.R1
-- Credit: @survexman
-- H2 := ∀ m : ℕ, 1 < m →   ((Finset.Ico m (2*m)).filter fun t => m ∣ t^2+1).card ≤ m.divisors.card

namespace OMA.S100A190275

lemma sq_add_one_mod_four (t : ℤ) : ¬ (4 : ℤ) ∣ t ^ 2 + 1 := by
  intro h
  have h4 := Int.emod_emod_of_dvd t (by norm_num : (4:ℤ) ∣ 4)
  have : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  have hz : (t ^ 2 + 1) % 4 = 0 := Int.emod_eq_zero_of_dvd h
  rcases this with h0 | h0 | h0 | h0 <;>
    simp [pow_two, Int.add_emod, Int.mul_emod, h0] at hz

lemma key (m t0 x y : ℤ) (hm : m ≠ 0) (h0 : m ∣ t0 ^ 2 + 1) (hx : m ∣ x ^ 2 + 1)
    (hy : m ∣ y ^ 2 + 1) (hg0 : Int.gcd (x - t0) m = Int.gcd (y - t0) m) : m ∣ x - y := by
  obtain ⟨a, ha⟩ : ∃ a, a = x - t0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = y - t0 := ⟨_, rfl⟩
  rw [← ha, ← hb] at hg0
  obtain ⟨g, hgdef⟩ : ∃ g, g = Int.gcd a m := ⟨_, rfl⟩
  have hg : g = Int.gcd b m := hgdef.trans hg0
  have gpos : 0 < g := hgdef ▸ Int.gcd_pos_of_ne_zero_right _ hm
  obtain ⟨a', ea⟩ : (g : ℤ) ∣ a := hgdef ▸ Int.gcd_dvd_left a m
  obtain ⟨h, em⟩ : (g : ℤ) ∣ m := hgdef ▸ Int.gcd_dvd_right a m
  obtain ⟨b', eb⟩ : (g : ℤ) ∣ b := hg ▸ Int.gcd_dvd_left b m
  have gne : (g : ℤ) ≠ 0 := by exact_mod_cast gpos.ne'
  -- coprimality of a' and h, b' and h
  have ca : Int.gcd a' h = 1 := by
    have : Int.gcd a m = g * Int.gcd a' h := by
      rw [ea, em, Int.gcd_mul_left]; simp
    have : g * Int.gcd a' h = g * 1 := by rw [← this, mul_one, hgdef]
    exact Nat.eq_of_mul_eq_mul_left gpos this
  have cb : Int.gcd b' h = 1 := by
    have : Int.gcd b m = g * Int.gcd b' h := by
      rw [eb, em, Int.gcd_mul_left]; simp
    have : g * Int.gcd b' h = g * 1 := by rw [← this, mul_one, hg]
    exact Nat.eq_of_mul_eq_mul_left gpos this
  -- m ∣ a (a + 2 t0)
  have da : m ∣ a * (a + 2 * t0) := by
    have : a * (a + 2 * t0) = (x ^ 2 + 1) - (t0 ^ 2 + 1) := by rw [ha]; ring
    rw [this]; exact dvd_sub hx h0
  have db : m ∣ b * (b + 2 * t0) := by
    have : b * (b + 2 * t0) = (y ^ 2 + 1) - (t0 ^ 2 + 1) := by rw [hb]; ring
    rw [this]; exact dvd_sub hy h0
  have ha2 : h ∣ a + 2 * t0 := by
    have : (g : ℤ) * h ∣ (g : ℤ) * (a' * (a + 2 * t0)) := by
      rw [← em, ← mul_assoc, ← ea]; exact da
    have := (mul_dvd_mul_iff_left gne).mp this
    exact Int.dvd_of_dvd_mul_right_of_gcd_one this (by rw [Int.gcd_comm]; exact ca)
  have hb2 : h ∣ b + 2 * t0 := by
    have : (g : ℤ) * h ∣ (g : ℤ) * (b' * (b + 2 * t0)) := by
      rw [← em, ← mul_assoc, ← eb]; exact db
    have := (mul_dvd_mul_iff_left gne).mp this
    exact Int.dvd_of_dvd_mul_right_of_gcd_one this (by rw [Int.gcd_comm]; exact cb)
  have hab : x - y = a - b := by rw [ha, hb]; ring
  have dh : h ∣ x - y := by
    rw [hab]
    have := dvd_sub ha2 hb2
    simpa using this
  have dg : (g : ℤ) ∣ x - y := by
    rw [hab]; exact dvd_sub ⟨a', ea⟩ ⟨b', eb⟩
  -- g and h coprime
  have cop : IsCoprime (g : ℤ) h := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    obtain ⟨d, hd⟩ : ∃ d, d = Int.gcd (g : ℤ) h := ⟨_, rfl⟩
    rw [← hd]
    have d1 : (d : ℤ) ∣ g := hd ▸ Int.gcd_dvd_left _ _
    have d2 : (d : ℤ) ∣ h := hd ▸ Int.gcd_dvd_right _ _
    have dm : (d : ℤ) * d ∣ m := by rw [em]; exact mul_dvd_mul d1 d2
    have dA : (d : ℤ) ∣ a := d1.trans ⟨a', ea⟩
    have d2t : (d : ℤ) ∣ 2 * t0 := by
      have := dvd_sub (d2.trans ha2) dA
      simpa using this
    have ct : IsCoprime (d : ℤ) t0 := by
      obtain ⟨k, hk⟩ := ((dvd_mul_right (d : ℤ) d).trans dm).trans h0
      refine ⟨k, -t0, ?_⟩
      linear_combination (-1 : ℤ) * hk
    have dtwo : (d : ℤ) ∣ 2 := ct.dvd_of_dvd_mul_right d2t
    have dle : d ≤ 2 := by
      have := Int.le_of_dvd (by norm_num) dtwo
      omega
    have dpos : 0 < d := hd ▸ Int.gcd_pos_of_ne_zero_left _ gne
    interval_cases d
    · rfl
    · exfalso
      exact sq_add_one_mod_four t0 ((by simpa using dm : (4:ℤ) ∣ m).trans h0)
  rw [em]
  exact cop.mul_dvd dg dh

theorem main_thm : ∀ m : ℕ, 1 < m →
    ((Finset.Ico m (2*m)).filter fun t => m ∣ t^2+1).card ≤ m.divisors.card := by
  intro m hm
  set S := (Finset.Ico m (2*m)).filter fun t => m ∣ t^2+1 with hS
  rcases S.eq_empty_or_nonempty with he | ⟨t0, ht0⟩
  · rw [he]; simp
  have mem : ∀ t ∈ S, m ≤ t ∧ t < 2 * m ∧ (m : ℤ) ∣ (t : ℤ) ^ 2 + 1 := by
    intro t ht
    rw [hS, Finset.mem_filter, Finset.mem_Ico] at ht
    exact ⟨ht.1.1, ht.1.2, by exact_mod_cast ht.2⟩
  apply Finset.card_le_card_of_injOn (fun t : ℕ => Int.gcd ((t : ℤ) - (t0 : ℤ)) (m : ℤ))
  · intro t _
    simp only [Finset.mem_coe]
    rw [Nat.mem_divisors]
    refine ⟨?_, by omega⟩
    show Nat.gcd _ _ ∣ m
    simpa using Nat.gcd_dvd_right ((t : ℤ) - t0).natAbs m
  · intro x hx y hy hxy
    obtain ⟨x1, x2, x3⟩ := mem x hx
    obtain ⟨y1, y2, y3⟩ := mem y hy
    obtain ⟨_, _, t3⟩ := mem t0 ht0
    have := key m t0 x y (by exact_mod_cast (show m ≠ 0 by omega)) t3 x3 y3 hxy
    have h0 := Int.eq_zero_of_abs_lt_dvd this (by
      rw [abs_lt]; constructor <;> omega)
    omega

end OMA.S100A190275

theorem OMA.solution : OMA.R_oeis_a190275_R1_H2_R1_H2_R1_H2_R1.H2 := by
  exact OMA.S100A190275.main_thm
