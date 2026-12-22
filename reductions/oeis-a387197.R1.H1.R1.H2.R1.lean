import OMAReductions.R_oeis_a387197_R1_H1_R1

-- Credit: @kimihiro64

namespace OMA.R_oeis_a387197_R1_H1_R1_H2_R1

open OMA.R_oeis_a387197_R1_H1_R1 (sieve_kills)

private theorem period2003 : 3 ^ 1001 ≡ 1 [MOD 2003] := by
  have h : 3 ^ 7 ≡ 184 [MOD 2003] := by decide
  have a : (3 ^ 7) ^ 143 ≡ 184 ^ 143 [MOD 2003] := h.pow 143
  have b : 184 ^ 143 ≡ 1 [MOD 2003] := by norm_num [Nat.ModEq]
  rw [show (1001 : ℕ) = 7 * 143 by rfl, pow_mul]
  exact a.trans b

private theorem residue2003 : (32 * 3 ^ 973) % 2003 = 2003 - 1 := by
  have h : 3 ^ 7 ≡ 184 [MOD 2003] := by decide
  have a : 32 * (3 ^ 7) ^ 139 ≡ 32 * 184 ^ 139 [MOD 2003] :=
    (h.pow 139).mul_left 32
  have b : 32 * 184 ^ 139 ≡ 2003 - 1 [MOD 2003] := by norm_num [Nat.ModEq]
  rw [show (973 : ℕ) = 7 * 139 by rfl, pow_mul]
  have hab := a.trans b
  change (32 * (3 ^ 7) ^ 139) % 2003 = (2003 - 1) % 2003 at hab
  rwa [show (2003 - 1) % 2003 = 2003 - 1 by decide] at hab

/-- Remaining starts congruent to 16 modulo 60. -/
def H1 : Prop :=
  ∀ k : ℕ, k % 60 = 16 →
    (∀ t ∈ ([(19, 18, 10), (23, 11, 9), (89, 88, 8), (89, 88, 52), (113, 112, 52),
      (113, 112, 108), (463, 462, 292), (353, 352, 60), (353, 352, 236), (617, 616, 16),
      (617, 616, 324)] : List (ℕ × ℕ × ℕ)), k % t.2.1 ≠ t.2.2) →
    k % 78 ≠ 58 → k % 1001 ≠ 973 →
    (32 * 3 ^ k - 1).Prime → ¬ (32 * 3 ^ k + 1).Prime

/-- Remaining starts in the other two classes. -/
def H2 : Prop :=
  ∀ k : ℕ, (k % 60 = 28 ∨ k % 60 = 52) →
    (∀ t ∈ ([(19, 18, 10), (23, 11, 9), (89, 88, 8), (89, 88, 52), (113, 112, 52),
      (113, 112, 108), (463, 462, 292), (353, 352, 60), (353, 352, 236), (617, 616, 16),
      (617, 616, 324)] : List (ℕ × ℕ × ℕ)), k % t.2.1 ≠ t.2.2) →
    k % 78 ≠ 58 → k % 1001 ≠ 973 →
    (32 * 3 ^ k - 1).Prime → ¬ (32 * 3 ^ k + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a387197_R1_H1_R1.H2 := by
  intro case16 case28or52 k hclasses hprior hminus hplus
  have h16 : 16 ≤ k := by
    rcases hclasses with h | h | h <;> have hm := Nat.mod_le k 60 <;> omega
  have hpow : 3 ^ 4 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  have h79 := sieve_kills (k := k) (p := 79) (d := 78) (r := 58)
    (by norm_num) (by norm_num at hpow; omega)
    (by decide) (Or.inl (by decide)) hminus hplus
  have h2003 := sieve_kills (k := k) (p := 2003) (d := 1001) (r := 973)
    (by norm_num) (by norm_num at hpow; omega)
    period2003 (Or.inr residue2003) hminus hplus
  rcases hclasses with h | h
  · exact case16 k h hprior h79 h2003 hminus hplus
  · exact case28or52 k h hprior h79 h2003 hminus hplus

end OMA.R_oeis_a387197_R1_H1_R1_H2_R1
