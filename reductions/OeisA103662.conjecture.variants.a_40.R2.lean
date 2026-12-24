import FormalConjectures.OEIS.«103662»
import Mathlib

/-!
# A103662 at exponent 40

Odd bases and multiples of ten can be excluded by inspecting their final decimal digits.
The reduction leaves only the even bases not divisible by five.

Credit: @bigdegenenergy
-/

namespace OMA.R_OeisA103662_conjecture_variants_a_40_R2

/-- Odd bases and multiples of ten have a zero among the digits of their 40th powers. -/
def H1 : Prop :=
  ∀ b : ℕ, 1 < b → (b % 2 = 1 ∨ 10 ∣ b) → 0 ∈ Nat.digits 10 (b ^ 40)

/-- The complementary case: even bases not divisible by five. -/
def H2 : Prop :=
  ∀ b : ℕ, 1 < b → b % 2 = 0 → ¬ 5 ∣ b → 0 ∈ Nat.digits 10 (b ^ 40)

lemma residue_modEq (b m : ℕ) : b % m ≡ b [MOD m] := by
  simp [Nat.ModEq]

lemma odd_pow_mod_sixteen (b : ℕ) (hb : b % 2 = 1) : b ^ 40 ≡ 1 [MOD 16] := by
  have hr := residue_modEq b 16
  have hr₂ : (b % 16) % 2 = b % 2 := hr.of_dvd (by decide : 2 ∣ 16)
  have hpar := hr₂.trans hb
  have hlt : b % 16 < 16 := Nat.mod_lt _ (by decide)
  refine (hr.pow 40).symm.trans ?_
  generalize b % 16 = r at hpar hlt ⊢
  interval_cases r <;> first | contradiction | decide

lemma unit_pow_mod_twentyfive (b : ℕ) (hb : ¬ 5 ∣ b) : b ^ 40 ≡ 1 [MOD 25] := by
  have hr := residue_modEq b 25
  have hr₅ : (b % 25) % 5 = b % 5 := hr.of_dvd (by decide : 5 ∣ 25)
  have hnot : (b % 25) % 5 ≠ 0 := by
    intro hz
    exact hb (Nat.dvd_iff_mod_eq_zero.mpr (hr₅.symm.trans hz))
  have hlt : b % 25 < 25 := Nat.mod_lt _ (by decide)
  refine (hr.pow 40).symm.trans ?_
  generalize b % 25 = r at hnot hlt ⊢
  interval_cases r <;> first | contradiction | decide

lemma zero_digit_of_place {n i : ℕ} (hsize : 10 ^ i ≤ n)
    (hdigit : n / 10 ^ i % 10 = 0) : 0 ∈ Nat.digits 10 n := by
  have hi : i < (Nat.digits 10 n).length :=
    (Nat.lt_digits_length_iff (by decide) n).mpr hsize
  have hval := Nat.getD_digits n i (b := 10) (by decide)
  rw [List.getD_eq_getElem _ _ hi, hdigit] at hval
  rw [← hval]
  exact List.getElem_mem hi

theorem prove_H1 : H1 := by
  intro b hb hsplit
  have hlarge : 10000 ≤ b ^ 40 := calc
    10000 ≤ (2 : ℕ) ^ 40 := by decide
    _ ≤ b ^ 40 := Nat.pow_le_pow_left hb 40
  rcases hsplit with hodd | hten
  · have h16 := odd_pow_mod_sixteen b hodd
    by_cases hfive : 5 ∣ b
    · have hdvd : 625 ∣ b ^ 40 := by
        obtain ⟨c, hc⟩ := hfive
        rw [hc, mul_pow]
        exact dvd_mul_of_dvd_left (by decide : 625 ∣ (5 : ℕ) ^ 40) _
      have h625 : b ^ 40 ≡ 625 [MOD 625] :=
        (Nat.modEq_zero_iff_dvd.mpr hdvd).trans (by decide)
      have h10000 : b ^ 40 ≡ 625 [MOD 10000] :=
        (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 16 625)).mp
          ⟨h16.trans (by decide), h625⟩
      have hmod : b ^ 40 % 10000 = 625 := h10000
      apply zero_digit_of_place (i := 3)
      · norm_num
        omega
      · norm_num
        omega
    · have h4 : b ^ 40 ≡ 1 [MOD 4] := h16.of_dvd (by decide)
      have h100 : b ^ 40 ≡ 1 [MOD 100] :=
        (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 4 25)).mp
          ⟨h4, unit_pow_mod_twentyfive b hfive⟩
      have hmod : b ^ 40 % 100 = 1 := h100
      apply zero_digit_of_place (i := 1)
      · norm_num
        omega
      · norm_num
        omega
  · have hdvd : 10 ∣ b ^ 40 := dvd_trans hten (dvd_pow_self b (by decide))
    apply zero_digit_of_place (i := 0)
    · norm_num
      omega
    · simpa using Nat.dvd_iff_mod_eq_zero.mp hdvd

theorem main : H1 → H2 → type_of% @OeisA103662.conjecture.variants.a_40 := by
  intro h1 h2 ⟨b, hb, hzero⟩
  apply hzero
  by_cases hodd : b % 2 = 1
  · exact h1 b hb (Or.inl hodd)
  · by_cases hfive : 5 ∣ b
    · have hten : 10 ∣ b := by
        rw [Nat.dvd_iff_mod_eq_zero] at hfive ⊢
        omega
      exact h1 b hb (Or.inr hten)
    · exact h2 b hb (by omega) hfive

end OMA.R_OeisA103662_conjecture_variants_a_40_R2
