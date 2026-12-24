import OMAStatements.S_mo_440981
import Mathlib

open OMA.S_mo_440981

private lemma choose_two_eq (n : ℕ) : Nat.choose n 2 = n * (n - 1) / 2 :=
  Nat.choose_two_right n

theorem OMA.solution : type_of% @OMA.S_mo_440981.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Genus, canonical degree, and H^0(P^2, O(d-3)) = d(d-3)/2 + 1
    intro d hd
    have h2g : 2 * planeGenus d = (d - 1) * (d - 2) := by
      unfold planeGenus
      have hev : 2 ∣ (d - 1) * (d - 2) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
        rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨(t + 1) * (2 * t + 1), by rw [show t + t + 3 - 1 = 2 * t + 2 by omega, show t + t + 3 - 2 = 2 * t + 1 by omega]; ring⟩
        · exact ⟨(2 * t + 3) * (t + 1), by rw [show 2 * t + 1 + 3 - 1 = 2 * t + 3 by omega, show 2 * t + 1 + 3 - 2 = 2 * t + 2 by omega]; ring⟩
      exact Nat.mul_div_cancel' hev
    have hK : d * (d - 3) + 2 = 2 * planeGenus d := by
      rw [h2g]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
      simp; ring
    have hc : Nat.choose (d - 1) 2 = planeGenus d := by
      rw [choose_two_eq]; unfold planeGenus; congr 1
    have hd3 : d * (d - 3) / 2 + 1 = planeGenus d := by omega
    exact ⟨h2g, hK, hc.trans hd3.symm, hc⟩
  · -- 2. Odd-degree plane curve O_C((d-3)/2): h^0 >= 3, odd iff k ≡ 1, 2 (mod 4)
    intro k hk d
    have hc : Nat.choose (k + 1) 2 = k * (k + 1) / 2 := by
      rw [choose_two_eq]; simp [mul_comm]
    have h2c : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
      have hev : 2 ∣ k * (k + 1) := by
        rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t * (2 * t + 1), by ring⟩
        · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
      exact Nat.mul_div_cancel' hev
    refine ⟨by omega, by omega, hc, by rw [hc]; nlinarith, ?_⟩
    rw [hc]
    have hmod : (k * (k + 1) / 2) % 2 = 1 ↔ k % 4 = 1 ∨ k % 4 = 2 := by
      have hq : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
      set r := k % 4
      set q := k / 4
      have hr : r < 4 := Nat.mod_lt k (by norm_num)
      have hcalc : k * (k + 1) = 2 * (8 * q ^ 2 + 4 * q * r + 2 * q + r * (r + 1) / 2) := by
        have hr2 : 2 * (r * (r + 1) / 2) = r * (r + 1) := by
          interval_cases r <;> decide
        rw [hq]; linarith
      have hdiv : k * (k + 1) / 2 = 8 * q ^ 2 + 4 * q * r + 2 * q + r * (r + 1) / 2 := by omega
      rw [hdiv]
      interval_cases r <;> omega
    exact Nat.odd_iff.trans hmod
  · -- 3. Quartic (g = 3, 28 bitangents) and sextic (g = 10) counts
    decide
