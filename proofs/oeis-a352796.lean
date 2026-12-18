import OMAStatements.S_oeis_a352796
import Mathlib.Tactic

open OMA.S_oeis_a352796 Finset

lemma sA {m s : ℕ} (hm : 0 < m) : s ∈ sums m ↔ ∃ a b, a*b = m ∧ a+b = s := by
  simp only [sums, mem_image, Nat.mem_divisors]
  constructor
  · rintro ⟨a, ⟨h, -⟩, rfl⟩
    exact ⟨a, m/a, Nat.mul_div_cancel' h, rfl⟩
  · rintro ⟨a, b, rfl, rfl⟩
    exact ⟨a, ⟨dvd_mul_right a b, hm.ne'⟩, by
      rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (left_ne_zero_of_mul hm.ne'))]⟩

lemma lA {a b c d : ℕ} (hab : a ≤ b) (hp : a*b = c*d) (hs : a+b = c+d+1) : a ≤ c := by
  nlinarith

lemma bA {a b c d : ℕ} (hab : a ≤ b) (hp : a*b = c*d) (hs : a+b = c+d+1) : bipronic (a*b) := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le (lA hab hp hs)
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (lA hab (hp.trans (mul_comm _ _)) (by omega))
  obtain rfl : b = a+x+y+1 := by omega
  obtain rfl : a = x*y := by nlinarith
  exact ⟨x, y, by ring⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a352796.main := by
  intro m
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [show bipronic 0 from ⟨0, 0, rfl⟩]
  simp only [hm, true_and, not_iff_not]
  constructor
  · rintro ⟨s, h₁, h₂⟩
    obtain ⟨a, b, rfl, hs⟩ := (sA hm).1 h₂
    obtain ⟨c, d, hcd, rfl⟩ := (sA hm).1 h₁
    rcases le_total a b with h | h
    · exact bA h hcd.symm (by omega)
    · rw [mul_comm]
      exact bA h ((mul_comm b a).trans hcd.symm) (by omega)
  · rintro ⟨x, y, rfl⟩
    exact ⟨_, (sA hm).2 ⟨x*(y+1), (x+1)*y, by ring, rfl⟩, (sA hm).2 ⟨x*y, (x+1)*(y+1), by ring, by ring⟩⟩
