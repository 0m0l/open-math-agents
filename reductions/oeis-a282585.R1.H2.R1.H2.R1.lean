import OMAReductions.R_oeis_a282585_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282585.R1.H2.R1 at n = 2300 (cases in [2151, 2300]). -/

namespace OMA.R_oeis_a282585_R1_H2_R1_H2_R1

open OMA.S_oeis_a282585

private theorem exists_2151 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2151 :=
  ⟨1, 2, 707, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2152 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2152 :=
  ⟨1, 1, 929, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 929).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2153 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2153 :=
  ⟨1, 2, 929, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 929).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2154 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2154 :=
  ⟨1, 1, 161, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2155 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2155 :=
  ⟨1, 1, 151, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 151).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2156 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2156 :=
  ⟨1, 1, 383, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 383).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2157 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2157 :=
  ⟨1, 1, 494, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2158 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2158 :=
  ⟨1, 2, 494, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2159 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2159 :=
  ⟨1, 1, 606, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2160 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2160 :=
  ⟨1, 1, 717, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 239).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2161 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2161 :=
  ⟨1, 2, 717, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 239).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2162 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2162 :=
  ⟨1, 1, 939, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2163 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2163 :=
  ⟨1, 2, 939, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2164 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2164 :=
  ⟨1, 3, 939, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2165 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2165 :=
  ⟨1, 1, 161, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2166 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2166 :=
  ⟨1, 1, 393, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2167 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2167 :=
  ⟨1, 2, 393, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2168 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2168 :=
  ⟨1, 1, 505, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2169 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2169 :=
  ⟨1, 2, 505, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2170 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2170 :=
  ⟨1, 1, 727, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 727).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2171 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2171 :=
  ⟨1, 2, 727, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 727).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2172 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2172 :=
  ⟨1, 1, 949, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 73).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2173 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2173 :=
  ⟨1, 2, 949, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 73).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2174 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2174 :=
  ⟨1, 1, 181, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 181).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2175 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2175 :=
  ⟨1, 2, 181, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 181).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2176 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2176 :=
  ⟨1, 3, 181, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 181).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2177 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2177 :=
  ⟨1, 6, 949, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 73).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2178 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2178 :=
  ⟨1, 1, 515, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 103).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2179 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2179 :=
  ⟨1, 1, 626, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2180 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2180 :=
  ⟨1, 1, 737, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 67).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2181 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2181 :=
  ⟨1, 2, 737, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 67).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2182 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2182 :=
  ⟨1, 1, 959, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 137).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2183 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2183 :=
  ⟨1, 2, 959, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 137).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2184 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2184 :=
  ⟨1, 1, 191, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 191).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2185 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2185 :=
  ⟨1, 1, 181, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 181).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2186 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2186 :=
  ⟨1, 2, 181, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 181).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2187 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2187 :=
  ⟨1, 3, 181, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 181).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2188 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2188 :=
  ⟨1, 5, 191, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 191).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2189 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2189 :=
  ⟨1, 5, 181, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 181).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2190 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2190 :=
  ⟨1, 6, 181, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 181).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2191 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2191 :=
  ⟨1, 7, 181, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 181).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2192 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2192 :=
  ⟨1, 1, 969, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2193 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2193 :=
  ⟨1, 2, 969, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2194 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2194 :=
  ⟨1, 3, 969, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2195 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2195 :=
  ⟨1, 1, 191, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 191).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2196 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2196 :=
  ⟨1, 2, 191, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 191).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2197 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2197 :=
  ⟨1, 3, 191, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 191).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2198 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2198 :=
  ⟨1, 1, 535, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 107).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2199 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2199 :=
  ⟨1, 1, 646, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 17).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2200 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2200 :=
  ⟨1, 1, 757, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 757).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2201 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2201 :=
  ⟨1, 2, 757, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 757).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2202 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2202 :=
  ⟨1, 1, 979, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2203 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2203 :=
  ⟨1, 2, 979, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2204 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2204 :=
  ⟨1, 3, 979, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 89).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2205 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2205 :=
  ⟨1, 6, 757, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 757).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2206 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2206 :=
  ⟨1, 1, 202, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2207 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2207 :=
  ⟨1, 1, 434, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 31).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2208 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2208 :=
  ⟨1, 1, 545, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 109).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2209 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2209 :=
  ⟨1, 2, 545, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 109).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2210 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2210 :=
  ⟨1, 1, 767, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 59).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2211 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2211 :=
  ⟨1, 2, 767, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 59).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2212 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2212 :=
  ⟨1, 1, 989, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2213 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2213 :=
  ⟨1, 2, 989, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2214 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2214 :=
  ⟨1, 3, 989, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 23).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2215 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2215 :=
  ⟨1, 1, 222, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2216 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2216 :=
  ⟨1, 2, 222, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2217 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2217 :=
  ⟨1, 3, 222, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2218 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2218 :=
  ⟨1, 1, 555, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2219 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2219 :=
  ⟨1, 2, 555, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2220 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2220 :=
  ⟨1, 1, 777, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2221 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2221 :=
  ⟨1, 2, 777, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2222 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2222 :=
  ⟨1, 3, 777, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2223 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2223 :=
  ⟨1, 6, 555, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2224 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2224 :=
  ⟨1, 1, 1001, 1221, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 37).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2225 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2225 :=
  ⟨1, 1, 1, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2226 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2226 :=
  ⟨1, 1, 2, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2227 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2227 :=
  ⟨1, 1, 3, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2228 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2228 :=
  ⟨1, 1, 565, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 113).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2229 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2229 :=
  ⟨1, 1, 5, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2230 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2230 :=
  ⟨1, 1, 6, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2231 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2231 :=
  ⟨1, 1, 7, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2232 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2232 :=
  ⟨1, 2, 7, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2233 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2233 :=
  ⟨1, 3, 7, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2234 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2234 :=
  ⟨1, 5, 6, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2235 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2235 :=
  ⟨1, 1, 11, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 11).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2236 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2236 :=
  ⟨1, 2, 11, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 11).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2237 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2237 :=
  ⟨1, 3, 11, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 11).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2238 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2238 :=
  ⟨1, 11, 565, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 11).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 113).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2239 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2239 :=
  ⟨1, 5, 11, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 11).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2240 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2240 :=
  ⟨1, 1, 797, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2241 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2241 :=
  ⟨1, 2, 797, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2242 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2242 :=
  ⟨1, 3, 797, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2243 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2243 :=
  ⟨1, 66, 515, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 103).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2244 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2244 :=
  ⟨1, 5, 797, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2245 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2245 :=
  ⟨1, 6, 797, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 797).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2246 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2246 :=
  ⟨1, 1, 22, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2247 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2247 :=
  ⟨1, 1, 474, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 79).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2248 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2248 :=
  ⟨1, 2, 474, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 79).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2249 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2249 :=
  ⟨1, 3, 474, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 79).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2250 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2250 :=
  ⟨1, 5, 22, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2251 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2251 :=
  ⟨1, 5, 474, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 79).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2252 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2252 :=
  ⟨1, 6, 474, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 79).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2253 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2253 :=
  ⟨1, 7, 474, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 7).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 79).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2254 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2254 :=
  ⟨1, 55, 757, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 757).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2255 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2255 :=
  ⟨1, 1, 262, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2256 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2256 :=
  ⟨1, 2, 262, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2257 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2257 :=
  ⟨1, 1, 33, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2258 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2258 :=
  ⟨1, 1, 595, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 17).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2259 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2259 :=
  ⟨1, 2, 595, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 17).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2260 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2260 :=
  ⟨1, 1, 707, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2261 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2261 :=
  ⟨1, 1, 818, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 409).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2262 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2262 :=
  ⟨1, 2, 818, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 409).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2263 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2263 :=
  ⟨1, 3, 818, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 409).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2264 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2264 :=
  ⟨1, 5, 707, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2265 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2265 :=
  ⟨1, 5, 818, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 409).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2266 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2266 :=
  ⟨1, 1, 262, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2267 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2267 :=
  ⟨1, 1, 494, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2268 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2268 :=
  ⟨1, 2, 494, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 13).squarefree, (by norm_num : Nat.Prime 19).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2269 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2269 :=
  ⟨1, 1, 606, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2270 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2270 :=
  ⟨1, 1, 717, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 239).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2271 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2271 :=
  ⟨1, 2, 717, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 239).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2272 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2272 :=
  ⟨1, 3, 717, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 239).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2273 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2273 :=
  ⟨1, 5, 606, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2274 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2274 :=
  ⟨1, 5, 717, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 239).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2275 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2275 :=
  ⟨1, 1, 282, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2276 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2276 :=
  ⟨1, 2, 282, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2277 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2277 :=
  ⟨1, 3, 282, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2278 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2278 :=
  ⟨1, 1, 505, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2279 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2279 :=
  ⟨1, 1, 55, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2280 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2280 :=
  ⟨1, 1, 727, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 727).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2281 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2281 :=
  ⟨1, 1, 838, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 419).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2282 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2282 :=
  ⟨1, 2, 838, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 419).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2283 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2283 :=
  ⟨1, 3, 838, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 419).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2284 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2284 :=
  ⟨1, 5, 727, 1551, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 727).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2285 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2285 :=
  ⟨1, 5, 838, 1441, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 419).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 131).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2286 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2286 :=
  ⟨1, 1, 282, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2287 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2287 :=
  ⟨1, 2, 282, 2002, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 47).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2288 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2288 :=
  ⟨1, 1, 515, 1771, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 103).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 7).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 23).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2289 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2289 :=
  ⟨1, 1, 626, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2290 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2290 :=
  ⟨1, 1, 66, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2291 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2291 :=
  ⟨1, 2, 66, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2292 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2292 :=
  ⟨1, 3, 66, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2293 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2293 :=
  ⟨1, 5, 626, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2294 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2294 :=
  ⟨1, 5, 66, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2295 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2295 :=
  ⟨1, 6, 66, 2222, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 3).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩⟩, by decide⟩, by norm_num⟩
private theorem exists_2296 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2296 :=
  ⟨1, 1, 303, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2297 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2297 :=
  ⟨1, 2, 303, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 2).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2298 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2298 :=
  ⟨1, 3, 303, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 3).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2299 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2299 :=
  ⟨1, 11, 626, 1661, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 11).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 2).squarefree, (by norm_num : Nat.Prime 313).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 151).squarefree⟩, by decide⟩, by norm_num⟩
private theorem exists_2300 :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = 2300 :=
  ⟨1, 5, 303, 1991, ⟨by norm_num, squarefree_one, by decide⟩, ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 101).squarefree⟩, by decide⟩, ⟨by norm_num, (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 11).squarefree, (by norm_num : Nat.Prime 181).squarefree⟩, by decide⟩, by norm_num⟩

private theorem block_2151_2175 (n : ℕ) (hlo : 2151 ≤ n) (hhi : n ≤ 2175) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_2151
  · exact exists_2152
  · exact exists_2153
  · exact exists_2154
  · exact exists_2155
  · exact exists_2156
  · exact exists_2157
  · exact exists_2158
  · exact exists_2159
  · exact exists_2160
  · exact exists_2161
  · exact exists_2162
  · exact exists_2163
  · exact exists_2164
  · exact exists_2165
  · exact exists_2166
  · exact exists_2167
  · exact exists_2168
  · exact exists_2169
  · exact exists_2170
  · exact exists_2171
  · exact exists_2172
  · exact exists_2173
  · exact exists_2174
  · exact exists_2175
private theorem block_2176_2200 (n : ℕ) (hlo : 2176 ≤ n) (hhi : n ≤ 2200) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_2176
  · exact exists_2177
  · exact exists_2178
  · exact exists_2179
  · exact exists_2180
  · exact exists_2181
  · exact exists_2182
  · exact exists_2183
  · exact exists_2184
  · exact exists_2185
  · exact exists_2186
  · exact exists_2187
  · exact exists_2188
  · exact exists_2189
  · exact exists_2190
  · exact exists_2191
  · exact exists_2192
  · exact exists_2193
  · exact exists_2194
  · exact exists_2195
  · exact exists_2196
  · exact exists_2197
  · exact exists_2198
  · exact exists_2199
  · exact exists_2200
private theorem block_2201_2225 (n : ℕ) (hlo : 2201 ≤ n) (hhi : n ≤ 2225) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_2201
  · exact exists_2202
  · exact exists_2203
  · exact exists_2204
  · exact exists_2205
  · exact exists_2206
  · exact exists_2207
  · exact exists_2208
  · exact exists_2209
  · exact exists_2210
  · exact exists_2211
  · exact exists_2212
  · exact exists_2213
  · exact exists_2214
  · exact exists_2215
  · exact exists_2216
  · exact exists_2217
  · exact exists_2218
  · exact exists_2219
  · exact exists_2220
  · exact exists_2221
  · exact exists_2222
  · exact exists_2223
  · exact exists_2224
  · exact exists_2225
private theorem block_2226_2250 (n : ℕ) (hlo : 2226 ≤ n) (hhi : n ≤ 2250) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_2226
  · exact exists_2227
  · exact exists_2228
  · exact exists_2229
  · exact exists_2230
  · exact exists_2231
  · exact exists_2232
  · exact exists_2233
  · exact exists_2234
  · exact exists_2235
  · exact exists_2236
  · exact exists_2237
  · exact exists_2238
  · exact exists_2239
  · exact exists_2240
  · exact exists_2241
  · exact exists_2242
  · exact exists_2243
  · exact exists_2244
  · exact exists_2245
  · exact exists_2246
  · exact exists_2247
  · exact exists_2248
  · exact exists_2249
  · exact exists_2250
private theorem block_2251_2275 (n : ℕ) (hlo : 2251 ≤ n) (hhi : n ≤ 2275) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_2251
  · exact exists_2252
  · exact exists_2253
  · exact exists_2254
  · exact exists_2255
  · exact exists_2256
  · exact exists_2257
  · exact exists_2258
  · exact exists_2259
  · exact exists_2260
  · exact exists_2261
  · exact exists_2262
  · exact exists_2263
  · exact exists_2264
  · exact exists_2265
  · exact exists_2266
  · exact exists_2267
  · exact exists_2268
  · exact exists_2269
  · exact exists_2270
  · exact exists_2271
  · exact exists_2272
  · exact exists_2273
  · exact exists_2274
  · exact exists_2275
private theorem block_2276_2300 (n : ℕ) (hlo : 2276 ≤ n) (hhi : n ≤ 2300) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  interval_cases n
  · exact exists_2276
  · exact exists_2277
  · exact exists_2278
  · exact exists_2279
  · exact exists_2280
  · exact exists_2281
  · exact exists_2282
  · exact exists_2283
  · exact exists_2284
  · exact exists_2285
  · exact exists_2286
  · exact exists_2287
  · exact exists_2288
  · exact exists_2289
  · exact exists_2290
  · exact exists_2291
  · exact exists_2292
  · exact exists_2293
  · exact exists_2294
  · exact exists_2295
  · exact exists_2296
  · exact exists_2297
  · exact exists_2298
  · exact exists_2299
  · exact exists_2300

private theorem of_range (n : ℕ) (hlo : 2151 ≤ n) (hN : n ≤ 2300) :
    ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n := by
  rcases Nat.lt_or_ge n 2176 with h2176 | h2176
  · exact block_2151_2175 n hlo (Nat.lt_succ_iff.mp h2176)
  rcases Nat.lt_or_ge n 2201 with h2201 | h2201
  · exact block_2176_2200 n h2176 (Nat.lt_succ_iff.mp h2201)
  rcases Nat.lt_or_ge n 2226 with h2226 | h2226
  · exact block_2201_2225 n h2201 (Nat.lt_succ_iff.mp h2226)
  rcases Nat.lt_or_ge n 2251 with h2251 | h2251
  · exact block_2226_2250 n h2226 (Nat.lt_succ_iff.mp h2251)
  rcases Nat.lt_or_ge n 2276 with h2276 | h2276
  · exact block_2251_2275 n h2251 (Nat.lt_succ_iff.mp h2276)
  exact block_2276_2300 n h2276 hN

def H1 : Prop := ∀ n : ℕ, 2150 < n → n ≤ 2300 → ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n

def H2 : Prop := ∀ n : ℕ, 2300 < n → ∃ a b c d : ℕ, IsSquarefreePalindrome a ∧ IsSquarefreePalindrome b ∧
    IsSquarefreePalindrome c ∧ IsSquarefreePalindrome d ∧ a + b + c + d = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 2151 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a282585_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a282585_R1_H2_R1_H2_R1
