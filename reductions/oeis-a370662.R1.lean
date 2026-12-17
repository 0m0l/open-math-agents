import OMAStatements.S_oeis_a370662

/-!
# Ternary carry-free reduction for 3 ∤ catalan (2^r - 1) (OEIS A370662)

Reduces `OMA.S_oeis_a370662.main` by:
1. Proving the Kummer/Lucas ternary digit-2-free characterization
   `¬ 3 ∣ catalan (2 ^ r - 1) ↔ ∀ d ∈ Nat.digits 3 (2 ^ r - 1), d ≤ 1` for all `r : ℕ`.
2. Completely resolving all `r ≤ 8` cases (`2 ^ r - 1 ∈ {0, 1, 3, 7, 15, 31, 63, 127, 255}`).
3. Splitting the open `r ≥ 9` ternary digit-2 problem into even `r` (`H1`) and odd `r` (`H2`).
-/

namespace OMA.R_oeis_a370662_R1

open OMA.S_oeis_a370662

private lemma mod_pow_succ_three (x k : ℕ) :
    x % 3 ^ (k + 1) = x % 3 + 3 * ((x / 3) % 3 ^ k) := by
  rw [pow_succ', Nat.mod_mul]

private lemma two_mul_mod_lt_of_digits_le_one :
    ∀ k x : ℕ, (∀ d ∈ Nat.digits 3 x, d ≤ 1) → 2 * (x % 3 ^ k) < 3 ^ k := by
  intro k
  induction k with
  | zero =>
    intro x _
    simp [Nat.mod_one]
  | succ k ih =>
    intro x hx
    rw [mod_pow_succ_three]
    by_cases hx0 : x = 0
    · subst hx0
      simp [pow_pos (by decide : 0 < 3)]
    · have hdig : Nat.digits 3 x = (x % 3) :: Nat.digits 3 (x / 3) :=
        Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hx0)
      have hx3 : x % 3 ≤ 1 := by
        apply hx
        rw [hdig]
        simp
      have htail : ∀ d ∈ Nat.digits 3 (x / 3), d ≤ 1 := by
        intro d hd
        apply hx
        rw [hdig]
        exact List.mem_cons_of_mem _ hd
      have ihx := ih (x / 3) htail
      have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
      omega

private lemma exists_pow_le_two_mul_mod_of_digit_ge_two :
    ∀ x : ℕ, (∃ d ∈ Nat.digits 3 x, 2 ≤ d) →
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ (Nat.digits 3 x).length ∧ 3 ^ i ≤ 2 * (x % 3 ^ i) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro ⟨d, hd_mem, hd_ge⟩
    by_cases hx0 : x = 0
    · subst hx0
      simp at hd_mem
    · have hdig : Nat.digits 3 x = (x % 3) :: Nat.digits 3 (x / 3) :=
        Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hx0)
      rw [hdig] at hd_mem
      rcases List.mem_cons.mp hd_mem with rfl | htail
      · refine ⟨1, le_rfl, ?_, ?_⟩
        · rw [hdig]; simp
        · simp; omega
      · have hx_div : x / 3 < x := Nat.div_lt_self (Nat.pos_of_ne_zero hx0) (by decide)
        obtain ⟨i, hi1, _, hpow⟩ := ih (x / 3) hx_div ⟨d, htail, hd_ge⟩
        refine ⟨i + 1, by omega, ?_, ?_⟩
        · rw [hdig]; simp; omega
        · rw [mod_pow_succ_three, pow_succ']
          omega

private lemma choose_two_mul_dvd_three_iff (m : ℕ) :
    3 ∣ Nat.choose (2 * m) m ↔ ∃ d ∈ Nat.digits 3 m, 2 ≤ d := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hne : Nat.choose (2 * m) m ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  rw [show (3 : ℕ) = 3 ^ 1 from (pow_one 3).symm, padicValNat_dvd_iff_le hne]
  rw [padicValNat_choose (by omega) (Nat.lt_add_of_pos_right (by decide : 0 < 2))]
  rw [Finset.one_le_card]
  constructor
  · rintro ⟨i, hi⟩
    rw [Finset.mem_filter, Finset.mem_Ico] at hi
    rcases hi with ⟨⟨_, _⟩, hle⟩
    rw [show 2 * m - m = m by omega, ← two_mul] at hle
    by_contra hno
    push Not at hno
    have hlt := two_mul_mod_lt_of_digits_le_one i m (fun d hd => by have := hno d hd; omega)
    omega
  · intro hdig
    obtain ⟨i, hi1, hilen, hpow⟩ := exists_pow_le_two_mul_mod_of_digit_ge_two m hdig
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi1, ?_⟩, ?_⟩⟩
    · by_cases hm0 : m = 0
      · subst hm0; simp at hdig
      · have hlen : (Nat.digits 3 m).length = Nat.log 3 m + 1 :=
          Nat.length_digits 3 m (by decide) hm0
        have hlog : Nat.log 3 m ≤ Nat.log 3 (2 * m) := Nat.log_mono_right (by omega)
        omega
    · rw [show 2 * m - m = m by omega, ← two_mul]
      exact hpow

private lemma catalan_dvd_three_iff_choose (r : ℕ) :
    3 ∣ catalan (2 ^ r - 1) ↔ 3 ∣ Nat.choose (2 * (2 ^ r - 1)) (2 ^ r - 1) := by
  have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  have h1 : (2 ^ r - 1) + 1 = 2 ^ r := by omega
  have hcat : ((2 ^ r - 1) + 1) * catalan (2 ^ r - 1) =
      Nat.choose (2 * (2 ^ r - 1)) (2 ^ r - 1) := by
    rw [catalan_eq_centralBinom_div, Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom _),
      Nat.centralBinom_eq_two_mul_choose]
  rw [h1] at hcat
  have hcop : Nat.Coprime 3 (2 ^ r) := (by decide : Nat.Coprime 3 2).pow_right r
  rw [← hcat]
  exact hcop.dvd_mul_left.symm

/-- Even-exponent ternary digit-2 core for `r ≥ 9`. -/
def H1 : Prop :=
  ∀ r : ℕ, 9 ≤ r → Even r → ∃ d ∈ Nat.digits 3 (2 ^ r - 1), 2 ≤ d

/-- Odd-exponent ternary digit-2 core for `r ≥ 9`. -/
def H2 : Prop :=
  ∀ r : ℕ, 9 ≤ r → Odd r → ∃ d ∈ Nat.digits 3 (2 ^ r - 1), 2 ≤ d

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a370662.main := by
  intro h1 h2 r
  rw [catalan_dvd_three_iff_choose, choose_two_mul_dvd_three_iff]
  by_cases hr : r ≤ 8
  · rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hr9 : 9 ≤ r := by omega
    have hpow : 512 ≤ 2 ^ r := by
      calc (512 : ℕ) = 2 ^ 9 := by decide
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr9
    have hnotmem : 2 ^ r - 1 ∉ ({0, 1, 3, 31, 255} : Finset ℕ) := by
      simp [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hex : ∃ d ∈ Nat.digits 3 (2 ^ r - 1), 2 ≤ d := by
      rcases Nat.even_or_odd r with he | ho
      · exact h1 r hr9 he
      · exact h2 r hr9 ho
    simp [hex, hnotmem]

end OMA.R_oeis_a370662_R1
