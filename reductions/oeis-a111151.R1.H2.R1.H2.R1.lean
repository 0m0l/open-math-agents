import OMAReductions.R_oeis_a111151_R1_H2_R1
import Mathlib

/-
Every n with 300150 < n <= 300170 is a^2 + b^3 + c^4 + d^5.
The leftover is every n > 300170.
-/

namespace OMA.R_oeis_a111151_R1_H2_R1_H2_R1

private theorem exists_300151 :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300151 :=
  ⟨511, 29, 11, 0, by norm_num⟩
private theorem exists_300152 :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300152 :=
  ⟨541, 15, 8, 0, by norm_num⟩
private theorem exists_300153 :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300153 :=
  ⟨443, 47, 3, 0, by norm_num⟩
private theorem exists_300154 :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300154 :=
  ⟨398, 45, 15, 0, by norm_num⟩
private theorem exists_300155 :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300155 :=
  ⟨545, 9, 7, 0, by norm_num⟩
private theorem exists_300156 :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300156 :=
  ⟨526, 14, 12, 0, by norm_num⟩
private theorem exists_300157 :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300157 :=
  ⟨544, 5, 8, 0, by norm_num⟩
private theorem exists_300158 :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300158 :=
  ⟨474, 41, 9, 0, by norm_num⟩
private theorem exists_300159 :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300159 :=
  ⟨474, 41, 9, 1, by norm_num⟩
private theorem exists_300160 :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300160 :=
  ⟨408, 15, 19, 0, by norm_num⟩
private theorem exists_300161 :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300161 :=
  ⟨530, 21, 10, 0, by norm_num⟩
private theorem exists_300162 :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300162 :=
  ⟨159, 65, 4, 0, by norm_num⟩
private theorem exists_300163 :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300163 :=
  ⟨492, 27, 14, 0, by norm_num⟩
private theorem exists_300164 :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300164 :=
  ⟨243, 19, 22, 0, by norm_num⟩
private theorem exists_300165 :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300165 :=
  ⟨541, 19, 5, 0, by norm_num⟩
private theorem exists_300166 :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300166 :=
  ⟨541, 19, 5, 1, by norm_num⟩
private theorem exists_300167 :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300167 :=
  ⟨364, 55, 6, 0, by norm_num⟩
private theorem exists_300168 :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300168 :=
  ⟨348, 42, 18, 0, by norm_num⟩
private theorem exists_300169 :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300169 :=
  ⟨195, 64, 0, 0, by norm_num⟩
private theorem exists_300170 :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = 300170 :=
  ⟨195, 64, 1, 0, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 300150 < n) (hN : n ≤ 300170) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n := by
  have h0 : 300151 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_300151
  · exact exists_300152
  · exact exists_300153
  · exact exists_300154
  · exact exists_300155
  · exact exists_300156
  · exact exists_300157
  · exact exists_300158
  · exact exists_300159
  · exact exists_300160
  · exact exists_300161
  · exact exists_300162
  · exact exists_300163
  · exact exists_300164
  · exact exists_300165
  · exact exists_300166
  · exact exists_300167
  · exact exists_300168
  · exact exists_300169
  · exact exists_300170

def H1 : Prop :=
  ∀ n : ℕ, 300150 < n → n ≤ 300170 →
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n

def H2 : Prop :=
  ∀ n : ℕ, 300170 < n →
    ∃ a b c d : ℕ, a ^ 2 + b ^ 3 + c ^ 4 + d ^ 5 = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a111151_R1_H2_R1.H2 := by
  intro h1 h2 n hgt
  by_cases hle : n ≤ 300170
  · exact h1 n hgt hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a111151_R1_H2_R1_H2_R1
