import OMAReductions.R_OeisA103662_conjecture_variants_a_40_R2
import Mathlib

/-!
# Zero digits in 40th powers of odd bases and multiples of ten

Credit: @bigdegenenergy
-/

private lemma residue_modEq (b m : ℕ) : b % m ≡ b [MOD m] := by
  change b % m % m = b % m
  exact Nat.mod_mod b m

private lemma odd_pow_mod_sixteen (b : ℕ) (hb : b % 2 = 1) : b ^ 40 ≡ 1 [MOD 16] := by
  have hr : b % 16 < 16 := Nat.mod_lt _ (by decide)
  have hodd : b % 16 % 2 = 1 := (Nat.mod_mod_of_dvd b (by decide : 2 ∣ 16)).trans hb
  refine ((residue_modEq b 16).pow 40).symm.trans ?_
  generalize b % 16 = r at hr hodd ⊢
  interval_cases r <;> (try norm_num at hodd) <;> norm_num

private lemma unit_pow_mod_twentyfive (b : ℕ) (hb : ¬ 5 ∣ b) : b ^ 40 ≡ 1 [MOD 25] := by
  have hr : b % 25 < 25 := Nat.mod_lt _ (by decide)
  have hu : b % 25 % 5 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd b (by decide : 5 ∣ 25)]
    exact fun h => hb (Nat.dvd_of_mod_eq_zero h)
  refine ((residue_modEq b 25).pow 40).symm.trans ?_
  generalize b % 25 = r at hr hu ⊢
  interval_cases r <;> (try norm_num at hu) <;> norm_num

private lemma zero_digit_of_place {n i : ℕ} (hsize : 10 ^ i ≤ n)
    (hdigit : n / 10 ^ i % 10 = 0) : 0 ∈ Nat.digits 10 n := by
  have hi : i < (Nat.digits 10 n).length :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) n).2 hsize
  have h := Nat.getD_digits n i (by decide : 2 ≤ 10)
  rw [List.getD_eq_getElem _ _ hi, hdigit] at h
  rw [← h]
  exact List.getElem_mem hi

theorem OMA.solution : OMA.R_OeisA103662_conjecture_variants_a_40_R2.H1 := by
  intro b hb h
  have hsize : 1000 ≤ b ^ 40 :=
    (by norm_num : 1000 ≤ (2 : ℕ) ^ 40).trans (Nat.pow_le_pow_left (by omega : 2 ≤ b) 40)
  rcases h with hodd | hten
  · have h16 := odd_pow_mod_sixteen b hodd
    by_cases hfive : 5 ∣ b
    · obtain ⟨k, hk⟩ := hfive
      have hp : 625 ∣ b ^ 40 := by
        refine ⟨5 ^ 36 * k ^ 40, ?_⟩
        rw [hk, mul_pow]
        rw [show (40 : ℕ) = 4 + 36 by decide, pow_add (5 : ℕ)]
        rw [← mul_assoc]
        norm_num
      have h625 : b ^ 40 ≡ 625 [MOD 625] := by
        change b ^ 40 % 625 = 625 % 625
        rw [Nat.mod_eq_zero_of_dvd hp, Nat.mod_self]
      have h16' : b ^ 40 ≡ 625 [MOD 16] := h16.trans (by decide)
      have h10000 := (Nat.modEq_and_modEq_iff_modEq_mul
        (by decide : Nat.Coprime 16 625)).1 ⟨h16', h625⟩
      change b ^ 40 % 10000 = 625 at h10000
      apply zero_digit_of_place (i := 3) (by simpa using hsize)
      change b ^ 40 / 1000 % 10 = 0
      omega
    · have h4 := h16.of_dvd (by decide : 4 ∣ 16)
      have h25 := unit_pow_mod_twentyfive b hfive
      have h100 := (Nat.modEq_and_modEq_iff_modEq_mul
        (by decide : Nat.Coprime 4 25)).1 ⟨h4, h25⟩
      change b ^ 40 % 100 = 1 at h100
      apply zero_digit_of_place (i := 1) (by norm_num; omega)
      change b ^ 40 / 10 % 10 = 0
      omega
  · apply zero_digit_of_place (i := 0) (by norm_num; omega)
    simpa using Nat.mod_eq_zero_of_dvd (dvd_pow hten (by decide : 40 ≠ 0))
