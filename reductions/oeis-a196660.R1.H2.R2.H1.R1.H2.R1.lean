import OMAReductions.R_oeis_a196660_R1_H2_R2_H1_R1
import Mathlib

/-
Every odd n with 1151 < n <= 1171 has a prime p < n*n with 2*n dividing p + 1.
Even inputs in that range are impossible. The leftover is every odd n > 1171.
-/

namespace OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1

private theorem exists_1152 (ho : Odd 1152) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * 1152) ∣ p + 1 ∧ p < 1152 * 1152 :=
  absurd ho (by decide)
private theorem exists_1153 (ho : Odd 1153) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * 1153) ∣ p + 1 ∧ p < 1153 * 1153 :=
  ⟨6917, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1154 (ho : Odd 1154) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * 1154) ∣ p + 1 ∧ p < 1154 * 1154 :=
  absurd ho (by decide)
private theorem exists_1155 (ho : Odd 1155) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * 1155) ∣ p + 1 ∧ p < 1155 * 1155 :=
  ⟨2309, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1156 (ho : Odd 1156) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * 1156) ∣ p + 1 ∧ p < 1156 * 1156 :=
  absurd ho (by decide)
private theorem exists_1157 (ho : Odd 1157) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * 1157) ∣ p + 1 ∧ p < 1157 * 1157 :=
  ⟨13883, by norm_num, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_1158 (ho : Odd 1158) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * 1158) ∣ p + 1 ∧ p < 1158 * 1158 :=
  absurd ho (by decide)
private theorem exists_1159 (ho : Odd 1159) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * 1159) ∣ p + 1 ∧ p < 1159 * 1159 :=
  ⟨13907, by norm_num, ⟨6, by norm_num⟩, by norm_num⟩
private theorem exists_1160 (ho : Odd 1160) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * 1160) ∣ p + 1 ∧ p < 1160 * 1160 :=
  absurd ho (by decide)
private theorem exists_1161 (ho : Odd 1161) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * 1161) ∣ p + 1 ∧ p < 1161 * 1161 :=
  ⟨4643, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1162 (ho : Odd 1162) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * 1162) ∣ p + 1 ∧ p < 1162 * 1162 :=
  absurd ho (by decide)
private theorem exists_1163 (ho : Odd 1163) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * 1163) ∣ p + 1 ∧ p < 1163 * 1163 :=
  ⟨4651, by norm_num, ⟨2, by norm_num⟩, by norm_num⟩
private theorem exists_1164 (ho : Odd 1164) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * 1164) ∣ p + 1 ∧ p < 1164 * 1164 :=
  absurd ho (by decide)
private theorem exists_1165 (ho : Odd 1165) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * 1165) ∣ p + 1 ∧ p < 1165 * 1165 :=
  ⟨9319, by norm_num, ⟨4, by norm_num⟩, by norm_num⟩
private theorem exists_1166 (ho : Odd 1166) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * 1166) ∣ p + 1 ∧ p < 1166 * 1166 :=
  absurd ho (by decide)
private theorem exists_1167 (ho : Odd 1167) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * 1167) ∣ p + 1 ∧ p < 1167 * 1167 :=
  ⟨2333, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
private theorem exists_1168 (ho : Odd 1168) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * 1168) ∣ p + 1 ∧ p < 1168 * 1168 :=
  absurd ho (by decide)
private theorem exists_1169 (ho : Odd 1169) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * 1169) ∣ p + 1 ∧ p < 1169 * 1169 :=
  ⟨7013, by norm_num, ⟨3, by norm_num⟩, by norm_num⟩
private theorem exists_1170 (ho : Odd 1170) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * 1170) ∣ p + 1 ∧ p < 1170 * 1170 :=
  absurd ho (by decide)
private theorem exists_1171 (ho : Odd 1171) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * 1171) ∣ p + 1 ∧ p < 1171 * 1171 :=
  ⟨2341, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 1151 < n) (hN : n ≤ 1171) (ho : Odd n) :
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n := by
  have h0 : 1152 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_1152 ho
  · exact exists_1153 ho
  · exact exists_1154 ho
  · exact exists_1155 ho
  · exact exists_1156 ho
  · exact exists_1157 ho
  · exact exists_1158 ho
  · exact exists_1159 ho
  · exact exists_1160 ho
  · exact exists_1161 ho
  · exact exists_1162 ho
  · exact exists_1163 ho
  · exact exists_1164 ho
  · exact exists_1165 ho
  · exact exists_1166 ho
  · exact exists_1167 ho
  · exact exists_1168 ho
  · exact exists_1169 ho
  · exact exists_1170 ho
  · exact exists_1171 ho

def H1 : Prop :=
  ∀ n : ℕ, 1151 < n → n ≤ 1171 → Odd n →
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

def H2 : Prop :=
  ∀ n : ℕ, 1171 < n → Odd n →
    ∃ p : ℕ, Nat.Prime p ∧ (2 * n) ∣ p + 1 ∧ p < n * n

theorem H1_holds : H1 := by
  intro n hn hN ho
  exact exists_of_range n hn hN ho

theorem main : H1 → H2 → OMA.R_oeis_a196660_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 n hgt ho
  by_cases hle : n ≤ 1171
  · exact h1 n hgt hle ho
  · exact h2 n (Nat.lt_of_not_ge hle) ho

end OMA.R_oeis_a196660_R1_H2_R2_H1_R1_H2_R1
