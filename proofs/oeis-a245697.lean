import OMAStatements.S_oeis_a245697
import Mathlib

namespace OMA.S_oeis_a245697

theorem key (j k : ℕ) : A (j + 1) k ↔ ∃ m, k = (j + 1) * m ∧ B j.factorial m := by
  unfold A
  rw [Nat.factorial_succ]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨m, rfl⟩ := (Nat.dvd_add_right (dvd_mul_right _ _)).1 h1
    rw [← Nat.mul_add, Nat.mul_div_cancel_left _ j.succ_pos] at h2
    rw [← Nat.mul_sub, Nat.mul_div_cancel_left _ j.succ_pos] at h5
    exact ⟨m, rfl, h2, Nat.le_of_mul_le_mul_left h3 j.succ_pos, h5⟩
  · rintro ⟨m, rfl, h2, h3, h5⟩
    rw [← Nat.mul_add, ← Nat.mul_sub, Nat.mul_div_cancel_left _ j.succ_pos, Nat.mul_div_cancel_left _ j.succ_pos]
    exact ⟨dvd_mul_right _ _, h2, Nat.mul_le_mul_left _ h3, dvd_mul_right _ _, h5⟩

theorem least (j k : ℕ) :
    IsLeast {k | A (j + 1) k} k ↔ ∃ m, k = (j + 1) * m ∧ IsLeast {m | B j.factorial m} m := by
  constructor
  · rintro ⟨hk, hmin⟩
    obtain ⟨m, rfl, hm⟩ := (key j k).1 hk
    refine ⟨m, rfl, hm, fun m' hm' => ?_⟩
    have := hmin ((key j _).2 ⟨m', rfl, hm'⟩)
    exact Nat.le_of_mul_le_mul_left this (Nat.succ_pos j)
  · rintro ⟨m, rfl, hm, hmin⟩
    refine ⟨(key j _).2 ⟨m, rfl, hm⟩, fun k' hk' => ?_⟩
    obtain ⟨m', rfl, hm'⟩ := (key j k').1 hk'
    exact Nat.mul_le_mul_left _ (hmin hm')

end OMA.S_oeis_a245697

open OMA.S_oeis_a245697 in
theorem OMA.solution : type_of% @OMA.S_oeis_a245697.main := by
  constructor
  · intro n hn k
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    exact least j k
  · intro hG n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    have hN : 2 ≤ j.factorial := le_trans (by omega) (Nat.self_le_factorial j)
    obtain ⟨p, q, hp, hq, hpq⟩ := hG (j.factorial + j.factorial) (by omega) ⟨j.factorial, rfl⟩
    have hne : {m | B j.factorial m}.Nonempty := by
      rcases Nat.le_total p q with hle | hle
      · exact ⟨q - j.factorial, by rwa [show j.factorial + (q - j.factorial) = q by omega], by omega,
          by rwa [show j.factorial - (q - j.factorial) = p by omega]⟩
      · exact ⟨p - j.factorial, by rwa [show j.factorial + (p - j.factorial) = p by omega], by omega,
          by rwa [show j.factorial - (p - j.factorial) = q by omega]⟩
    exact ⟨(j + 1) * sInf {m | B j.factorial m},
      (least j _).2 ⟨_, rfl, Nat.sInf_mem hne, fun x hx => Nat.sInf_le hx⟩⟩
