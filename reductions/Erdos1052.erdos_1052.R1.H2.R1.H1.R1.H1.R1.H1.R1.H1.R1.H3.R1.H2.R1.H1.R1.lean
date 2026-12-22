import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1
-- Credit: @sn31122

/-! Reduce compositeness of F₂₄ to verifying its 36-bit Pépin residue and
the half-exponent Pépin criterion for primes congruent to 5 mod 12. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  Nat.rec (3 % (2 ^ (2 ^ 24 : ℕ) + 1)) (fun _ r => r ^ 2 % (2 ^ (2 ^ 24 : ℕ) + 1)) (2 ^ 24 - 1) % 2 ^ 36 =
    60450279532

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 1 → p % 3 = 2 → (3 : ZMod p) ^ (p / 2) = -1

lemma pepin_rec_correct (N i : ℕ) :
    Nat.rec (3 % N) (fun _ r => r ^ 2 % N) i = 3 ^ (2 ^ i) % N := by
  induction i with
  | zero => simp
  | succ i ih =>
    change (Nat.rec (3 % N) (fun _ r => r ^ 2 % N) i) ^ 2 % N = 3 ^ (2 ^ (i + 1)) % N
    rw [ih, ← Nat.pow_mod, ← pow_mul, ← pow_succ]

lemma half_pow (m : ℕ) (hm : 0 < m) : 2 ^ m / 2 = 2 ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  simp

lemma composite_of_low_residue
    (h2 : ∀ p : ℕ, p.Prime → p % 4 = 1 → p % 3 = 2 → (3 : ZMod p) ^ (p / 2) = -1)
    {m : ℕ} (hm : 36 ≤ m) (he : Even m)
    (hc : ((3 ^ (2 ^ m / 2) % (2 ^ m + 1)) % 2 ^ 36) ≠ 0) :
    ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ 2 ^ m + 1 = a * b := by
  let p := 2 ^ m + 1
  have hpow : 2 ≤ 2 ^ m := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  have hp2 : 2 ≤ p := by dsimp [p]; omega
  have h4 : p % 4 = 1 := by
    have hd : 4 ∣ 2 ^ m := by
      change 2 ^ 2 ∣ 2 ^ m
      exact pow_dvd_pow 2 (by omega)
    dsimp [p]
    omega
  have h3 : p % 3 = 2 := by
    obtain ⟨k, hk⟩ := he
    have hmod : 2 ^ m % 3 = 1 := by
      rw [hk, ← two_mul, pow_mul]
      simp [Nat.pow_mod]
    dsimp [p]
    omega
  have hnp : ¬ p.Prime := by
    intro hp
    have h := h2 p hp h4 h3
    have hhalf : p / 2 = 2 ^ m / 2 := by
      have hd : 2 ∣ 2 ^ m := by
        change 2 ^ 1 ∣ 2 ^ m
        exact pow_dvd_pow 2 (by omega)
      dsimp [p]
      omega
    rw [hhalf] at h
    change ((3 : ℕ) : ZMod p) ^ (2 ^ m / 2) = -1 at h
    rw [← Nat.cast_pow] at h
    have hres := congrArg (fun x : ZMod p => x.val) h
    have hpos : 0 < p := by omega
    let : NeZero p := ⟨by omega⟩
    have hneg : ∀ j : ℕ, 0 < j → (-1 : ZMod j).val = j - 1 := by
      intro j hj
      cases j with
      | zero => omega
      | succ j => simp only [ZMod.val_neg_one, Nat.succ_sub_one]
    have hval : (3 ^ (2 ^ m / 2) : ℕ) % p = p - 1 := by
      simpa only [ZMod.val_natCast, hneg p hpos] using hres
    have hd : 2 ^ 36 ∣ 2 ^ m := pow_dvd_pow 2 hm
    apply hc
    change (3 ^ (2 ^ m / 2) % p) % 2 ^ 36 = 0
    rw [hval]
    have heq : p - 1 = 2 ^ m := by simp [p]
    rw [heq]
    exact Nat.mod_eq_zero_of_dvd hd
  obtain ⟨a, ha, ha2, halt⟩ := (Nat.not_prime_iff_exists_dvd_lt hp2).mp hnp
  obtain ⟨b, hab⟩ := ha
  refine ⟨a, b, by omega, ?_, hab⟩
  by_contra hb
  have hb' : b = 0 ∨ b = 1 := by omega
  rcases hb' with rfl | rfl <;> simp_all

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2
  have hc : ((3 ^ (2 ^ (2 ^ 24 : ℕ) / 2) % (2 ^ (2 ^ 24 : ℕ) + 1)) % 2 ^ 36) ≠ 0 := by
    rw [half_pow (2 ^ 24) (by decide), ← pepin_rec_correct, h1]
    decide
  exact composite_of_low_residue h2 (m := 2 ^ 24) (by decide) (by decide) hc

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
