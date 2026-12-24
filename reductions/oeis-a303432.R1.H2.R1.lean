import OMAReductions.R_oeis_a303432_R1
import Mathlib

/-
  Every n with 10000 < n ≤ 10150 has all three representations of A303432, by explicit witnesses.
  The leftover is every n > 10150.
-/

namespace OMA.R_oeis_a303432_R1_H2_R1

private theorem rep1_10001 : (∃ a b c d : ℕ, 10001 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 70, 7, 7, by norm_num⟩
private theorem rep2_10001 : (∃ a b c d : ℕ, 10001 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 54, 4, 12, by norm_num⟩
private theorem rep3_10001 : (∃ a b c d : ℕ, 10001 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 70, 1, 7, by norm_num⟩
private theorem exists_10001 :
    (∃ a b c d : ℕ, 10001 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10001 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10001 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10001, rep2_10001, rep3_10001⟩
private theorem rep1_10002 : (∃ a b c d : ℕ, 10002 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 54, 7, 12, by norm_num⟩
private theorem rep2_10002 : (∃ a b c d : ℕ, 10002 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 70, 2, 7, by norm_num⟩
private theorem rep3_10002 : (∃ a b c d : ℕ, 10002 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 70, 2, 7, by norm_num⟩
private theorem exists_10002 :
    (∃ a b c d : ℕ, 10002 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10002 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10002 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10002, rep2_10002, rep3_10002⟩
private theorem rep1_10003 : (∃ a b c d : ℕ, 10003 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 54, 7, 12, by norm_num⟩
private theorem rep2_10003 : (∃ a b c d : ℕ, 10003 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 70, 1, 7, by norm_num⟩
private theorem rep3_10003 : (∃ a b c d : ℕ, 10003 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 70, 2, 7, by norm_num⟩
private theorem exists_10003 :
    (∃ a b c d : ℕ, 10003 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10003 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10003 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10003, rep2_10003, rep3_10003⟩
private theorem rep1_10004 : (∃ a b c d : ℕ, 10004 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨6, 54, 6, 12, by norm_num⟩
private theorem rep2_10004 : (∃ a b c d : ℕ, 10004 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 54, 0, 12, by norm_num⟩
private theorem rep3_10004 : (∃ a b c d : ℕ, 10004 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 54, 4, 12, by norm_num⟩
private theorem exists_10004 :
    (∃ a b c d : ℕ, 10004 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10004 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10004 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10004, rep2_10004, rep3_10004⟩
private theorem rep1_10005 : (∃ a b c d : ℕ, 10005 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 67, 6, 10, by norm_num⟩
private theorem rep2_10005 : (∃ a b c d : ℕ, 10005 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 70, 2, 7, by norm_num⟩
private theorem rep3_10005 : (∃ a b c d : ℕ, 10005 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 70, 0, 7, by norm_num⟩
private theorem exists_10005 :
    (∃ a b c d : ℕ, 10005 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10005 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10005 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10005, rep2_10005, rep3_10005⟩
private theorem rep1_10006 : (∃ a b c d : ℕ, 10006 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 30, 4, 13, by norm_num⟩
private theorem rep2_10006 : (∃ a b c d : ℕ, 10006 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 70, 3, 7, by norm_num⟩
private theorem rep3_10006 : (∃ a b c d : ℕ, 10006 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 70, 3, 7, by norm_num⟩
private theorem exists_10006 :
    (∃ a b c d : ℕ, 10006 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10006 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10006 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10006, rep2_10006, rep3_10006⟩
private theorem rep1_10007 : (∃ a b c d : ℕ, 10007 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨5, 30, 12, 12, by norm_num⟩
private theorem rep2_10007 : (∃ a b c d : ℕ, 10007 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 54, 2, 12, by norm_num⟩
private theorem rep3_10007 : (∃ a b c d : ℕ, 10007 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 70, 3, 7, by norm_num⟩
private theorem exists_10007 :
    (∃ a b c d : ℕ, 10007 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10007 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10007 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10007, rep2_10007, rep3_10007⟩
private theorem rep1_10008 : (∃ a b c d : ℕ, 10008 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 54, 7, 12, by norm_num⟩
private theorem rep2_10008 : (∃ a b c d : ℕ, 10008 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 54, 4, 12, by norm_num⟩
private theorem rep3_10008 : (∃ a b c d : ℕ, 10008 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 70, 2, 7, by norm_num⟩
private theorem exists_10008 :
    (∃ a b c d : ℕ, 10008 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10008 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10008 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10008, rep2_10008, rep3_10008⟩
private theorem rep1_10009 : (∃ a b c d : ℕ, 10009 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 30, 5, 13, by norm_num⟩
private theorem rep2_10009 : (∃ a b c d : ℕ, 10009 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 70, 3, 7, by norm_num⟩
private theorem rep3_10009 : (∃ a b c d : ℕ, 10009 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨7, 70, 4, 5, by norm_num⟩
private theorem exists_10009 :
    (∃ a b c d : ℕ, 10009 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10009 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10009 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10009, rep2_10009, rep3_10009⟩
private theorem rep1_10010 : (∃ a b c d : ℕ, 10010 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨5, 69, 8, 8, by norm_num⟩
private theorem rep2_10010 : (∃ a b c d : ℕ, 10010 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 70, 1, 7, by norm_num⟩
private theorem rep3_10010 : (∃ a b c d : ℕ, 10010 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 54, 11, 11, by norm_num⟩
private theorem exists_10010 :
    (∃ a b c d : ℕ, 10010 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10010 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10010 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10010, rep2_10010, rep3_10010⟩
private theorem rep1_10011 : (∃ a b c d : ℕ, 10011 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 20, 10, 13, by norm_num⟩
private theorem rep2_10011 : (∃ a b c d : ℕ, 10011 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 54, 3, 12, by norm_num⟩
private theorem rep3_10011 : (∃ a b c d : ℕ, 10011 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 54, 0, 12, by norm_num⟩
private theorem exists_10011 :
    (∃ a b c d : ℕ, 10011 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10011 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10011 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10011, rep2_10011, rep3_10011⟩
private theorem rep1_10012 : (∃ a b c d : ℕ, 10012 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 69, 5, 9, by norm_num⟩
private theorem rep2_10012 : (∃ a b c d : ℕ, 10012 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 70, 2, 7, by norm_num⟩
private theorem rep3_10012 : (∃ a b c d : ℕ, 10012 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 70, 3, 7, by norm_num⟩
private theorem exists_10012 :
    (∃ a b c d : ℕ, 10012 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10012 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10012 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10012, rep2_10012, rep3_10012⟩
private theorem rep1_10013 : (∃ a b c d : ℕ, 10013 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 0, 0, by norm_num⟩
private theorem rep2_10013 : (∃ a b c d : ℕ, 10013 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨6, 29, 5, 13, by norm_num⟩
private theorem rep3_10013 : (∃ a b c d : ℕ, 10013 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 54, 4, 12, by norm_num⟩
private theorem exists_10013 :
    (∃ a b c d : ℕ, 10013 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10013 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10013 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10013, rep2_10013, rep3_10013⟩
private theorem rep1_10014 : (∃ a b c d : ℕ, 10014 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 0, 1, by norm_num⟩
private theorem rep2_10014 : (∃ a b c d : ℕ, 10014 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 54, 5, 12, by norm_num⟩
private theorem rep3_10014 : (∃ a b c d : ℕ, 10014 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 54, 5, 12, by norm_num⟩
private theorem exists_10014 :
    (∃ a b c d : ℕ, 10014 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10014 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10014 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10014, rep2_10014, rep3_10014⟩
private theorem rep1_10015 : (∃ a b c d : ℕ, 10015 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 1, 1, by norm_num⟩
private theorem rep2_10015 : (∃ a b c d : ℕ, 10015 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 25, 9, 13, by norm_num⟩
private theorem rep3_10015 : (∃ a b c d : ℕ, 10015 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 54, 5, 12, by norm_num⟩
private theorem exists_10015 :
    (∃ a b c d : ℕ, 10015 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10015 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10015 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10015, rep2_10015, rep3_10015⟩
private theorem rep1_10016 : (∃ a b c d : ℕ, 10016 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 0, 2, by norm_num⟩
private theorem rep2_10016 : (∃ a b c d : ℕ, 10016 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 70, 3, 7, by norm_num⟩
private theorem rep3_10016 : (∃ a b c d : ℕ, 10016 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨5, 49, 10, 12, by norm_num⟩
private theorem exists_10016 :
    (∃ a b c d : ℕ, 10016 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10016 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10016 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10016, rep2_10016, rep3_10016⟩
private theorem rep1_10017 : (∃ a b c d : ℕ, 10017 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 1, 2, by norm_num⟩
private theorem rep2_10017 : (∃ a b c d : ℕ, 10017 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 54, 5, 12, by norm_num⟩
private theorem rep3_10017 : (∃ a b c d : ℕ, 10017 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 70, 2, 7, by norm_num⟩
private theorem exists_10017 :
    (∃ a b c d : ℕ, 10017 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10017 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10017 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10017, rep2_10017, rep3_10017⟩
private theorem rep1_10018 : (∃ a b c d : ℕ, 10018 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 70, 5, 8, by norm_num⟩
private theorem rep2_10018 : (∃ a b c d : ℕ, 10018 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 54, 11, 11, by norm_num⟩
private theorem rep3_10018 : (∃ a b c d : ℕ, 10018 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 54, 3, 12, by norm_num⟩
private theorem exists_10018 :
    (∃ a b c d : ℕ, 10018 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10018 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10018 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10018, rep2_10018, rep3_10018⟩
private theorem rep1_10019 : (∃ a b c d : ℕ, 10019 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 2, 2, by norm_num⟩
private theorem rep2_10019 : (∃ a b c d : ℕ, 10019 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 54, 4, 12, by norm_num⟩
private theorem rep3_10019 : (∃ a b c d : ℕ, 10019 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨9, 66, 6, 10, by norm_num⟩
private theorem exists_10019 :
    (∃ a b c d : ℕ, 10019 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10019 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10019 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10019, rep2_10019, rep3_10019⟩
private theorem rep1_10020 : (∃ a b c d : ℕ, 10020 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 0, 3, by norm_num⟩
private theorem rep2_10020 : (∃ a b c d : ℕ, 10020 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 70, 0, 7, by norm_num⟩
private theorem rep3_10020 : (∃ a b c d : ℕ, 10020 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 54, 5, 12, by norm_num⟩
private theorem exists_10020 :
    (∃ a b c d : ℕ, 10020 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10020 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10020 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10020, rep2_10020, rep3_10020⟩
private theorem rep1_10021 : (∃ a b c d : ℕ, 10021 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 1, 3, by norm_num⟩
private theorem rep2_10021 : (∃ a b c d : ℕ, 10021 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 70, 1, 7, by norm_num⟩
private theorem rep3_10021 : (∃ a b c d : ℕ, 10021 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 70, 3, 7, by norm_num⟩
private theorem exists_10021 :
    (∃ a b c d : ℕ, 10021 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10021 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10021 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10021, rep2_10021, rep3_10021⟩
private theorem rep1_10022 : (∃ a b c d : ℕ, 10022 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 71, 1, 3, by norm_num⟩
private theorem rep2_10022 : (∃ a b c d : ℕ, 10022 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 30, 12, 12, by norm_num⟩
private theorem rep3_10022 : (∃ a b c d : ℕ, 10022 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 30, 12, 12, by norm_num⟩
private theorem exists_10022 :
    (∃ a b c d : ℕ, 10022 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10022 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10022 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10022, rep2_10022, rep3_10022⟩
private theorem rep1_10023 : (∃ a b c d : ℕ, 10023 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 2, 3, by norm_num⟩
private theorem rep2_10023 : (∃ a b c d : ℕ, 10023 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 30, 0, 13, by norm_num⟩
private theorem rep3_10023 : (∃ a b c d : ℕ, 10023 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 30, 0, 13, by norm_num⟩
private theorem exists_10023 :
    (∃ a b c d : ℕ, 10023 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10023 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10023 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10023, rep2_10023, rep3_10023⟩
private theorem rep1_10024 : (∃ a b c d : ℕ, 10024 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 71, 2, 3, by norm_num⟩
private theorem rep2_10024 : (∃ a b c d : ℕ, 10024 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 30, 1, 13, by norm_num⟩
private theorem rep3_10024 : (∃ a b c d : ℕ, 10024 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 30, 1, 13, by norm_num⟩
private theorem exists_10024 :
    (∃ a b c d : ℕ, 10024 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10024 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10024 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10024, rep2_10024, rep3_10024⟩
private theorem rep1_10025 : (∃ a b c d : ℕ, 10025 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 71, 2, 2, by norm_num⟩
private theorem rep2_10025 : (∃ a b c d : ℕ, 10025 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 30, 12, 12, by norm_num⟩
private theorem rep3_10025 : (∃ a b c d : ℕ, 10025 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 30, 1, 13, by norm_num⟩
private theorem exists_10025 :
    (∃ a b c d : ℕ, 10025 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10025 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10025 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10025, rep2_10025, rep3_10025⟩
private theorem rep1_10026 : (∃ a b c d : ℕ, 10026 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 30, 6, 13, by norm_num⟩
private theorem rep2_10026 : (∃ a b c d : ℕ, 10026 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 30, 2, 13, by norm_num⟩
private theorem rep3_10026 : (∃ a b c d : ℕ, 10026 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 30, 2, 13, by norm_num⟩
private theorem exists_10026 :
    (∃ a b c d : ℕ, 10026 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10026 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10026 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10026, rep2_10026, rep3_10026⟩
private theorem rep1_10027 : (∃ a b c d : ℕ, 10027 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 3, 3, by norm_num⟩
private theorem rep2_10027 : (∃ a b c d : ℕ, 10027 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 30, 1, 13, by norm_num⟩
private theorem rep3_10027 : (∃ a b c d : ℕ, 10027 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 30, 2, 13, by norm_num⟩
private theorem exists_10027 :
    (∃ a b c d : ℕ, 10027 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10027 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10027 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10027, rep2_10027, rep3_10027⟩
private theorem rep1_10028 : (∃ a b c d : ℕ, 10028 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 0, 4, by norm_num⟩
private theorem rep2_10028 : (∃ a b c d : ℕ, 10028 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨6, 70, 4, 6, by norm_num⟩
private theorem rep3_10028 : (∃ a b c d : ℕ, 10028 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 30, 12, 12, by norm_num⟩
private theorem exists_10028 :
    (∃ a b c d : ℕ, 10028 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10028 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10028 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10028, rep2_10028, rep3_10028⟩
private theorem rep1_10029 : (∃ a b c d : ℕ, 10029 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 69, 6, 9, by norm_num⟩
private theorem rep2_10029 : (∃ a b c d : ℕ, 10029 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 30, 2, 13, by norm_num⟩
private theorem rep3_10029 : (∃ a b c d : ℕ, 10029 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 30, 0, 13, by norm_num⟩
private theorem exists_10029 :
    (∃ a b c d : ℕ, 10029 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10029 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10029 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10029, rep2_10029, rep3_10029⟩
private theorem rep1_10030 : (∃ a b c d : ℕ, 10030 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 26, 9, 13, by norm_num⟩
private theorem rep2_10030 : (∃ a b c d : ℕ, 10030 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 30, 3, 13, by norm_num⟩
private theorem rep3_10030 : (∃ a b c d : ℕ, 10030 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 30, 3, 13, by norm_num⟩
private theorem exists_10030 :
    (∃ a b c d : ℕ, 10030 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10030 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10030 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10030, rep2_10030, rep3_10030⟩
private theorem rep1_10031 : (∃ a b c d : ℕ, 10031 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 2, 4, by norm_num⟩
private theorem rep2_10031 : (∃ a b c d : ℕ, 10031 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 29, 7, 13, by norm_num⟩
private theorem rep3_10031 : (∃ a b c d : ℕ, 10031 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 29, 7, 13, by norm_num⟩
private theorem exists_10031 :
    (∃ a b c d : ℕ, 10031 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10031 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10031 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10031, rep2_10031, rep3_10031⟩
private theorem rep1_10032 : (∃ a b c d : ℕ, 10032 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 71, 2, 4, by norm_num⟩
private theorem rep2_10032 : (∃ a b c d : ℕ, 10032 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 30, 12, 12, by norm_num⟩
private theorem rep3_10032 : (∃ a b c d : ℕ, 10032 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 29, 7, 13, by norm_num⟩
private theorem exists_10032 :
    (∃ a b c d : ℕ, 10032 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10032 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10032 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10032, rep2_10032, rep3_10032⟩
private theorem rep1_10033 : (∃ a b c d : ℕ, 10033 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 71, 3, 3, by norm_num⟩
private theorem rep2_10033 : (∃ a b c d : ℕ, 10033 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 30, 3, 13, by norm_num⟩
private theorem rep3_10033 : (∃ a b c d : ℕ, 10033 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨6, 29, 6, 13, by norm_num⟩
private theorem exists_10033 :
    (∃ a b c d : ℕ, 10033 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10033 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10033 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10033, rep2_10033, rep3_10033⟩
private theorem rep1_10034 : (∃ a b c d : ℕ, 10034 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 71, 0, 4, by norm_num⟩
private theorem rep2_10034 : (∃ a b c d : ℕ, 10034 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 29, 7, 13, by norm_num⟩
private theorem rep3_10034 : (∃ a b c d : ℕ, 10034 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 70, 3, 7, by norm_num⟩
private theorem exists_10034 :
    (∃ a b c d : ℕ, 10034 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10034 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10034 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10034, rep2_10034, rep3_10034⟩
private theorem rep1_10035 : (∃ a b c d : ℕ, 10035 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 3, 4, by norm_num⟩
private theorem rep2_10035 : (∃ a b c d : ℕ, 10035 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 54, 5, 12, by norm_num⟩
private theorem rep3_10035 : (∃ a b c d : ℕ, 10035 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨5, 54, 3, 12, by norm_num⟩
private theorem exists_10035 :
    (∃ a b c d : ℕ, 10035 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10035 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10035 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10035, rep2_10035, rep3_10035⟩
private theorem rep1_10036 : (∃ a b c d : ℕ, 10036 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 71, 3, 4, by norm_num⟩
private theorem rep2_10036 : (∃ a b c d : ℕ, 10036 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 20, 10, 13, by norm_num⟩
private theorem rep3_10036 : (∃ a b c d : ℕ, 10036 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 20, 10, 13, by norm_num⟩
private theorem exists_10036 :
    (∃ a b c d : ℕ, 10036 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10036 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10036 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10036, rep2_10036, rep3_10036⟩
private theorem rep1_10037 : (∃ a b c d : ℕ, 10037 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 71, 2, 4, by norm_num⟩
private theorem rep2_10037 : (∃ a b c d : ℕ, 10037 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨5, 54, 11, 11, by norm_num⟩
private theorem rep3_10037 : (∃ a b c d : ℕ, 10037 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 20, 10, 13, by norm_num⟩
private theorem exists_10037 :
    (∃ a b c d : ℕ, 10037 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10037 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10037 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10037, rep2_10037, rep3_10037⟩
private theorem rep1_10038 : (∃ a b c d : ℕ, 10038 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 71, 2, 3, by norm_num⟩
private theorem rep2_10038 : (∃ a b c d : ℕ, 10038 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 30, 4, 13, by norm_num⟩
private theorem rep3_10038 : (∃ a b c d : ℕ, 10038 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 30, 4, 13, by norm_num⟩
private theorem exists_10038 :
    (∃ a b c d : ℕ, 10038 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10038 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10038 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10038, rep2_10038, rep3_10038⟩
private theorem rep1_10039 : (∃ a b c d : ℕ, 10039 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨5, 30, 5, 13, by norm_num⟩
private theorem rep2_10039 : (∃ a b c d : ℕ, 10039 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 20, 10, 13, by norm_num⟩
private theorem rep3_10039 : (∃ a b c d : ℕ, 10039 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 30, 4, 13, by norm_num⟩
private theorem exists_10039 :
    (∃ a b c d : ℕ, 10039 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10039 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10039 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10039, rep2_10039, rep3_10039⟩
private theorem rep1_10040 : (∃ a b c d : ℕ, 10040 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨12, 28, 5, 13, by norm_num⟩
private theorem rep2_10040 : (∃ a b c d : ℕ, 10040 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 30, 3, 13, by norm_num⟩
private theorem rep3_10040 : (∃ a b c d : ℕ, 10040 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨9, 70, 0, 4, by norm_num⟩
private theorem exists_10040 :
    (∃ a b c d : ℕ, 10040 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10040 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10040 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10040, rep2_10040, rep3_10040⟩
private theorem rep1_10041 : (∃ a b c d : ℕ, 10041 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 71, 3, 4, by norm_num⟩
private theorem rep2_10041 : (∃ a b c d : ℕ, 10041 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 30, 4, 13, by norm_num⟩
private theorem rep3_10041 : (∃ a b c d : ℕ, 10041 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 30, 2, 13, by norm_num⟩
private theorem exists_10041 :
    (∃ a b c d : ℕ, 10041 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10041 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10041 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10041, rep2_10041, rep3_10041⟩
private theorem rep1_10042 : (∃ a b c d : ℕ, 10042 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 71, 3, 3, by norm_num⟩
private theorem rep2_10042 : (∃ a b c d : ℕ, 10042 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 70, 3, 7, by norm_num⟩
private theorem rep3_10042 : (∃ a b c d : ℕ, 10042 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 20, 10, 13, by norm_num⟩
private theorem exists_10042 :
    (∃ a b c d : ℕ, 10042 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10042 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10042 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10042, rep2_10042, rep3_10042⟩
private theorem rep1_10043 : (∃ a b c d : ℕ, 10043 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 4, 4, by norm_num⟩
private theorem rep2_10043 : (∃ a b c d : ℕ, 10043 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 30, 12, 12, by norm_num⟩
private theorem rep3_10043 : (∃ a b c d : ℕ, 10043 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨5, 54, 4, 12, by norm_num⟩
private theorem exists_10043 :
    (∃ a b c d : ℕ, 10043 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10043 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10043 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10043, rep2_10043, rep3_10043⟩
private theorem rep1_10044 : (∃ a b c d : ℕ, 10044 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 0, 5, by norm_num⟩
private theorem rep2_10044 : (∃ a b c d : ℕ, 10044 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 28, 8, 13, by norm_num⟩
private theorem rep3_10044 : (∃ a b c d : ℕ, 10044 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 28, 8, 13, by norm_num⟩
private theorem exists_10044 :
    (∃ a b c d : ℕ, 10044 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10044 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10044 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10044, rep2_10044, rep3_10044⟩
private theorem rep1_10045 : (∃ a b c d : ℕ, 10045 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 1, 5, by norm_num⟩
private theorem rep2_10045 : (∃ a b c d : ℕ, 10045 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 30, 1, 13, by norm_num⟩
private theorem rep3_10045 : (∃ a b c d : ℕ, 10045 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 28, 8, 13, by norm_num⟩
private theorem exists_10045 :
    (∃ a b c d : ℕ, 10045 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10045 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10045 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10045, rep2_10045, rep3_10045⟩
private theorem rep1_10046 : (∃ a b c d : ℕ, 10046 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 71, 1, 5, by norm_num⟩
private theorem rep2_10046 : (∃ a b c d : ℕ, 10046 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 54, 6, 12, by norm_num⟩
private theorem rep3_10046 : (∃ a b c d : ℕ, 10046 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 54, 6, 12, by norm_num⟩
private theorem exists_10046 :
    (∃ a b c d : ℕ, 10046 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10046 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10046 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10046, rep2_10046, rep3_10046⟩
private theorem rep1_10047 : (∃ a b c d : ℕ, 10047 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 2, 5, by norm_num⟩
private theorem rep2_10047 : (∃ a b c d : ℕ, 10047 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 28, 8, 13, by norm_num⟩
private theorem rep3_10047 : (∃ a b c d : ℕ, 10047 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 54, 6, 12, by norm_num⟩
private theorem exists_10047 :
    (∃ a b c d : ℕ, 10047 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10047 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10047 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10047, rep2_10047, rep3_10047⟩
private theorem rep1_10048 : (∃ a b c d : ℕ, 10048 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 71, 2, 5, by norm_num⟩
private theorem rep2_10048 : (∃ a b c d : ℕ, 10048 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 30, 4, 13, by norm_num⟩
private theorem rep3_10048 : (∃ a b c d : ℕ, 10048 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨6, 54, 11, 11, by norm_num⟩
private theorem exists_10048 :
    (∃ a b c d : ℕ, 10048 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10048 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10048 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10048, rep2_10048, rep3_10048⟩
private theorem rep1_10049 : (∃ a b c d : ℕ, 10049 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 71, 4, 4, by norm_num⟩
private theorem rep2_10049 : (∃ a b c d : ℕ, 10049 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 63, 10, 10, by norm_num⟩
private theorem rep3_10049 : (∃ a b c d : ℕ, 10049 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 63, 10, 10, by norm_num⟩
private theorem exists_10049 :
    (∃ a b c d : ℕ, 10049 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10049 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10049 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10049, rep2_10049, rep3_10049⟩
private theorem rep1_10050 : (∃ a b c d : ℕ, 10050 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 70, 6, 8, by norm_num⟩
private theorem rep2_10050 : (∃ a b c d : ℕ, 10050 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 63, 0, 11, by norm_num⟩
private theorem rep3_10050 : (∃ a b c d : ℕ, 10050 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 63, 0, 11, by norm_num⟩
private theorem exists_10050 :
    (∃ a b c d : ℕ, 10050 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10050 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10050 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10050, rep2_10050, rep3_10050⟩
private theorem rep1_10051 : (∃ a b c d : ℕ, 10051 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 63, 7, 11, by norm_num⟩
private theorem rep2_10051 : (∃ a b c d : ℕ, 10051 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 63, 1, 11, by norm_num⟩
private theorem rep3_10051 : (∃ a b c d : ℕ, 10051 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 63, 1, 11, by norm_num⟩
private theorem exists_10051 :
    (∃ a b c d : ℕ, 10051 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10051 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10051 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10051, rep2_10051, rep3_10051⟩
private theorem rep1_10052 : (∃ a b c d : ℕ, 10052 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 63, 7, 11, by norm_num⟩
private theorem rep2_10052 : (∃ a b c d : ℕ, 10052 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 63, 10, 10, by norm_num⟩
private theorem rep3_10052 : (∃ a b c d : ℕ, 10052 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 63, 1, 11, by norm_num⟩
private theorem exists_10052 :
    (∃ a b c d : ℕ, 10052 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10052 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10052 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10052, rep2_10052, rep3_10052⟩
private theorem rep1_10053 : (∃ a b c d : ℕ, 10053 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 71, 2, 5, by norm_num⟩
private theorem rep2_10053 : (∃ a b c d : ℕ, 10053 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 63, 2, 11, by norm_num⟩
private theorem rep3_10053 : (∃ a b c d : ℕ, 10053 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 63, 2, 11, by norm_num⟩
private theorem exists_10053 :
    (∃ a b c d : ℕ, 10053 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10053 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10053 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10053, rep2_10053, rep3_10053⟩
private theorem rep1_10054 : (∃ a b c d : ℕ, 10054 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 30, 6, 13, by norm_num⟩
private theorem rep2_10054 : (∃ a b c d : ℕ, 10054 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 30, 5, 13, by norm_num⟩
private theorem rep3_10054 : (∃ a b c d : ℕ, 10054 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 30, 5, 13, by norm_num⟩
private theorem exists_10054 :
    (∃ a b c d : ℕ, 10054 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10054 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10054 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10054, rep2_10054, rep3_10054⟩
private theorem rep1_10055 : (∃ a b c d : ℕ, 10055 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 71, 3, 3, by norm_num⟩
private theorem rep2_10055 : (∃ a b c d : ℕ, 10055 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨5, 70, 1, 7, by norm_num⟩
private theorem rep3_10055 : (∃ a b c d : ℕ, 10055 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 30, 5, 13, by norm_num⟩
private theorem exists_10055 :
    (∃ a b c d : ℕ, 10055 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10055 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10055 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10055, rep2_10055, rep3_10055⟩
private theorem rep1_10056 : (∃ a b c d : ℕ, 10056 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 70, 6, 8, by norm_num⟩
private theorem rep2_10056 : (∃ a b c d : ℕ, 10056 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 63, 2, 11, by norm_num⟩
private theorem rep3_10056 : (∃ a b c d : ℕ, 10056 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 63, 0, 11, by norm_num⟩
private theorem exists_10056 :
    (∃ a b c d : ℕ, 10056 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10056 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10056 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10056, rep2_10056, rep3_10056⟩
private theorem rep1_10057 : (∃ a b c d : ℕ, 10057 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 63, 7, 11, by norm_num⟩
private theorem rep2_10057 : (∃ a b c d : ℕ, 10057 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 63, 3, 11, by norm_num⟩
private theorem rep3_10057 : (∃ a b c d : ℕ, 10057 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 63, 3, 11, by norm_num⟩
private theorem exists_10057 :
    (∃ a b c d : ℕ, 10057 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10057 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10057 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10057, rep2_10057, rep3_10057⟩
private theorem rep1_10058 : (∃ a b c d : ℕ, 10058 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 71, 4, 4, by norm_num⟩
private theorem rep2_10058 : (∃ a b c d : ℕ, 10058 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 66, 8, 10, by norm_num⟩
private theorem rep3_10058 : (∃ a b c d : ℕ, 10058 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 66, 8, 10, by norm_num⟩
private theorem exists_10058 :
    (∃ a b c d : ℕ, 10058 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10058 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10058 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10058, rep2_10058, rep3_10058⟩
private theorem rep1_10059 : (∃ a b c d : ℕ, 10059 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 4, 5, by norm_num⟩
private theorem rep2_10059 : (∃ a b c d : ℕ, 10059 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 63, 10, 10, by norm_num⟩
private theorem rep3_10059 : (∃ a b c d : ℕ, 10059 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 66, 8, 10, by norm_num⟩
private theorem exists_10059 :
    (∃ a b c d : ℕ, 10059 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10059 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10059 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10059, rep2_10059, rep3_10059⟩
private theorem rep1_10060 : (∃ a b c d : ℕ, 10060 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 71, 4, 5, by norm_num⟩
private theorem rep2_10060 : (∃ a b c d : ℕ, 10060 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 44, 11, 12, by norm_num⟩
private theorem rep3_10060 : (∃ a b c d : ℕ, 10060 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 44, 11, 12, by norm_num⟩
private theorem exists_10060 :
    (∃ a b c d : ℕ, 10060 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10060 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10060 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10060, rep2_10060, rep3_10060⟩
private theorem rep1_10061 : (∃ a b c d : ℕ, 10061 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨5, 71, 0, 2, by norm_num⟩
private theorem rep2_10061 : (∃ a b c d : ℕ, 10061 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 66, 8, 10, by norm_num⟩
private theorem rep3_10061 : (∃ a b c d : ℕ, 10061 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 44, 11, 12, by norm_num⟩
private theorem exists_10061 :
    (∃ a b c d : ℕ, 10061 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10061 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10061 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10061, rep2_10061, rep3_10061⟩
private theorem rep1_10062 : (∃ a b c d : ℕ, 10062 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 71, 2, 5, by norm_num⟩
private theorem rep2_10062 : (∃ a b c d : ℕ, 10062 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 70, 6, 7, by norm_num⟩
private theorem rep3_10062 : (∃ a b c d : ℕ, 10062 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 70, 6, 7, by norm_num⟩
private theorem exists_10062 :
    (∃ a b c d : ℕ, 10062 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10062 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10062 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10062, rep2_10062, rep3_10062⟩
private theorem rep1_10063 : (∃ a b c d : ℕ, 10063 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 67, 7, 10, by norm_num⟩
private theorem rep2_10063 : (∃ a b c d : ℕ, 10063 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 61, 9, 11, by norm_num⟩
private theorem rep3_10063 : (∃ a b c d : ℕ, 10063 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 61, 9, 11, by norm_num⟩
private theorem exists_10063 :
    (∃ a b c d : ℕ, 10063 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10063 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10063 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10063, rep2_10063, rep3_10063⟩
private theorem rep1_10064 : (∃ a b c d : ℕ, 10064 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 67, 7, 10, by norm_num⟩
private theorem rep2_10064 : (∃ a b c d : ℕ, 10064 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 30, 5, 13, by norm_num⟩
private theorem rep3_10064 : (∃ a b c d : ℕ, 10064 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 61, 9, 11, by norm_num⟩
private theorem exists_10064 :
    (∃ a b c d : ℕ, 10064 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10064 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10064 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10064, rep2_10064, rep3_10064⟩
private theorem rep1_10065 : (∃ a b c d : ℕ, 10065 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 71, 4, 5, by norm_num⟩
private theorem rep2_10065 : (∃ a b c d : ℕ, 10065 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 63, 4, 11, by norm_num⟩
private theorem rep3_10065 : (∃ a b c d : ℕ, 10065 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 63, 4, 11, by norm_num⟩
private theorem exists_10065 :
    (∃ a b c d : ℕ, 10065 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10065 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10065 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10065, rep2_10065, rep3_10065⟩
private theorem rep1_10066 : (∃ a b c d : ℕ, 10066 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 63, 7, 11, by norm_num⟩
private theorem rep2_10066 : (∃ a b c d : ℕ, 10066 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 61, 9, 11, by norm_num⟩
private theorem rep3_10066 : (∃ a b c d : ℕ, 10066 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 63, 4, 11, by norm_num⟩
private theorem exists_10066 :
    (∃ a b c d : ℕ, 10066 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10066 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10066 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10066, rep2_10066, rep3_10066⟩
private theorem rep1_10067 : (∃ a b c d : ℕ, 10067 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨10, 29, 5, 13, by norm_num⟩
private theorem rep2_10067 : (∃ a b c d : ℕ, 10067 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 63, 3, 11, by norm_num⟩
private theorem rep3_10067 : (∃ a b c d : ℕ, 10067 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨5, 30, 12, 12, by norm_num⟩
private theorem exists_10067 :
    (∃ a b c d : ℕ, 10067 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10067 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10067 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10067, rep2_10067, rep3_10067⟩
private theorem rep1_10068 : (∃ a b c d : ℕ, 10068 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨5, 71, 2, 3, by norm_num⟩
private theorem rep2_10068 : (∃ a b c d : ℕ, 10068 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 52, 9, 12, by norm_num⟩
private theorem rep3_10068 : (∃ a b c d : ℕ, 10068 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 52, 9, 12, by norm_num⟩
private theorem exists_10068 :
    (∃ a b c d : ℕ, 10068 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10068 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10068 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10068, rep2_10068, rep3_10068⟩
private theorem rep1_10069 : (∃ a b c d : ℕ, 10069 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 67, 7, 10, by norm_num⟩
private theorem rep2_10069 : (∃ a b c d : ℕ, 10069 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 67, 9, 9, by norm_num⟩
private theorem rep3_10069 : (∃ a b c d : ℕ, 10069 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 67, 9, 9, by norm_num⟩
private theorem exists_10069 :
    (∃ a b c d : ℕ, 10069 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10069 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10069 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10069, rep2_10069, rep3_10069⟩
private theorem rep1_10070 : (∃ a b c d : ℕ, 10070 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 50, 10, 12, by norm_num⟩
private theorem rep2_10070 : (∃ a b c d : ℕ, 10070 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 67, 0, 10, by norm_num⟩
private theorem rep3_10070 : (∃ a b c d : ℕ, 10070 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 67, 0, 10, by norm_num⟩
private theorem exists_10070 :
    (∃ a b c d : ℕ, 10070 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10070 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10070 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10070, rep2_10070, rep3_10070⟩
private theorem rep1_10071 : (∃ a b c d : ℕ, 10071 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 50, 10, 12, by norm_num⟩
private theorem rep2_10071 : (∃ a b c d : ℕ, 10071 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 67, 1, 10, by norm_num⟩
private theorem rep3_10071 : (∃ a b c d : ℕ, 10071 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 67, 1, 10, by norm_num⟩
private theorem exists_10071 :
    (∃ a b c d : ℕ, 10071 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10071 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10071 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10071, rep2_10071, rep3_10071⟩
private theorem rep1_10072 : (∃ a b c d : ℕ, 10072 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 71, 0, 5, by norm_num⟩
private theorem rep2_10072 : (∃ a b c d : ℕ, 10072 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 67, 9, 9, by norm_num⟩
private theorem rep3_10072 : (∃ a b c d : ℕ, 10072 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 67, 1, 10, by norm_num⟩
private theorem exists_10072 :
    (∃ a b c d : ℕ, 10072 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10072 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10072 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10072, rep2_10072, rep3_10072⟩
private theorem rep1_10073 : (∃ a b c d : ℕ, 10073 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 71, 1, 5, by norm_num⟩
private theorem rep2_10073 : (∃ a b c d : ℕ, 10073 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 67, 2, 10, by norm_num⟩
private theorem rep3_10073 : (∃ a b c d : ℕ, 10073 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 67, 2, 10, by norm_num⟩
private theorem exists_10073 :
    (∃ a b c d : ℕ, 10073 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10073 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10073 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10073, rep2_10073, rep3_10073⟩
private theorem rep1_10074 : (∃ a b c d : ℕ, 10074 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 71, 4, 5, by norm_num⟩
private theorem rep2_10074 : (∃ a b c d : ℕ, 10074 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 67, 1, 10, by norm_num⟩
private theorem rep3_10074 : (∃ a b c d : ℕ, 10074 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 67, 2, 10, by norm_num⟩
private theorem exists_10074 :
    (∃ a b c d : ℕ, 10074 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10074 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10074 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10074, rep2_10074, rep3_10074⟩
private theorem rep1_10075 : (∃ a b c d : ℕ, 10075 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 5, 5, by norm_num⟩
private theorem rep2_10075 : (∃ a b c d : ℕ, 10075 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 63, 4, 11, by norm_num⟩
private theorem rep3_10075 : (∃ a b c d : ℕ, 10075 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 67, 9, 9, by norm_num⟩
private theorem exists_10075 :
    (∃ a b c d : ℕ, 10075 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10075 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10075 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10075, rep2_10075, rep3_10075⟩
private theorem rep1_10076 : (∃ a b c d : ℕ, 10076 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 0, 6, by norm_num⟩
private theorem rep2_10076 : (∃ a b c d : ℕ, 10076 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 67, 2, 10, by norm_num⟩
private theorem rep3_10076 : (∃ a b c d : ℕ, 10076 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 67, 0, 10, by norm_num⟩
private theorem exists_10076 :
    (∃ a b c d : ℕ, 10076 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10076 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10076 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10076, rep2_10076, rep3_10076⟩
private theorem rep1_10077 : (∃ a b c d : ℕ, 10077 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 21, 10, 13, by norm_num⟩
private theorem rep2_10077 : (∃ a b c d : ℕ, 10077 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 67, 3, 10, by norm_num⟩
private theorem rep3_10077 : (∃ a b c d : ℕ, 10077 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 67, 3, 10, by norm_num⟩
private theorem exists_10077 :
    (∃ a b c d : ℕ, 10077 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10077 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10077 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10077, rep2_10077, rep3_10077⟩
private theorem rep1_10078 : (∃ a b c d : ℕ, 10078 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 21, 10, 13, by norm_num⟩
private theorem rep2_10078 : (∃ a b c d : ℕ, 10078 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 52, 9, 12, by norm_num⟩
private theorem rep3_10078 : (∃ a b c d : ℕ, 10078 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 67, 3, 10, by norm_num⟩
private theorem exists_10078 :
    (∃ a b c d : ℕ, 10078 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10078 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10078 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10078, rep2_10078, rep3_10078⟩
private theorem rep1_10079 : (∃ a b c d : ℕ, 10079 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 2, 6, by norm_num⟩
private theorem rep2_10079 : (∃ a b c d : ℕ, 10079 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 67, 9, 9, by norm_num⟩
private theorem rep3_10079 : (∃ a b c d : ℕ, 10079 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 67, 2, 10, by norm_num⟩
private theorem exists_10079 :
    (∃ a b c d : ℕ, 10079 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10079 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10079 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10079, rep2_10079, rep3_10079⟩
private theorem rep1_10080 : (∃ a b c d : ℕ, 10080 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 71, 2, 6, by norm_num⟩
private theorem rep2_10080 : (∃ a b c d : ℕ, 10080 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 67, 3, 10, by norm_num⟩
private theorem rep3_10080 : (∃ a b c d : ℕ, 10080 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 63, 4, 11, by norm_num⟩
private theorem exists_10080 :
    (∃ a b c d : ℕ, 10080 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10080 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10080 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10080, rep2_10080, rep3_10080⟩
private theorem rep1_10081 : (∃ a b c d : ℕ, 10081 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 71, 5, 5, by norm_num⟩
private theorem rep2_10081 : (∃ a b c d : ℕ, 10081 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 63, 5, 11, by norm_num⟩
private theorem rep3_10081 : (∃ a b c d : ℕ, 10081 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 63, 5, 11, by norm_num⟩
private theorem exists_10081 :
    (∃ a b c d : ℕ, 10081 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10081 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10081 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10081, rep2_10081, rep3_10081⟩
private theorem rep1_10082 : (∃ a b c d : ℕ, 10082 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 71, 0, 6, by norm_num⟩
private theorem rep2_10082 : (∃ a b c d : ℕ, 10082 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 26, 9, 13, by norm_num⟩
private theorem rep3_10082 : (∃ a b c d : ℕ, 10082 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 26, 9, 13, by norm_num⟩
private theorem exists_10082 :
    (∃ a b c d : ℕ, 10082 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10082 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10082 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10082, rep2_10082, rep3_10082⟩
private theorem rep1_10083 : (∃ a b c d : ℕ, 10083 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 31, 12, 12, by norm_num⟩
private theorem rep2_10083 : (∃ a b c d : ℕ, 10083 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 67, 2, 10, by norm_num⟩
private theorem rep3_10083 : (∃ a b c d : ℕ, 10083 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 26, 9, 13, by norm_num⟩
private theorem exists_10083 :
    (∃ a b c d : ℕ, 10083 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10083 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10083 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10083, rep2_10083, rep3_10083⟩
private theorem rep1_10084 : (∃ a b c d : ℕ, 10084 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 31, 0, 13, by norm_num⟩
private theorem rep2_10084 : (∃ a b c d : ℕ, 10084 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 68, 8, 9, by norm_num⟩
private theorem rep3_10084 : (∃ a b c d : ℕ, 10084 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 68, 8, 9, by norm_num⟩
private theorem exists_10084 :
    (∃ a b c d : ℕ, 10084 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10084 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10084 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10084, rep2_10084, rep3_10084⟩
private theorem rep1_10085 : (∃ a b c d : ℕ, 10085 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 31, 1, 13, by norm_num⟩
private theorem rep2_10085 : (∃ a b c d : ℕ, 10085 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 67, 4, 10, by norm_num⟩
private theorem rep3_10085 : (∃ a b c d : ℕ, 10085 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 67, 4, 10, by norm_num⟩
private theorem exists_10085 :
    (∃ a b c d : ℕ, 10085 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10085 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10085 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10085, rep2_10085, rep3_10085⟩
private theorem rep1_10086 : (∃ a b c d : ℕ, 10086 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 31, 1, 13, by norm_num⟩
private theorem rep2_10086 : (∃ a b c d : ℕ, 10086 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 30, 6, 13, by norm_num⟩
private theorem rep3_10086 : (∃ a b c d : ℕ, 10086 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 30, 6, 13, by norm_num⟩
private theorem exists_10086 :
    (∃ a b c d : ℕ, 10086 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10086 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10086 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10086, rep2_10086, rep3_10086⟩
private theorem rep1_10087 : (∃ a b c d : ℕ, 10087 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 31, 2, 13, by norm_num⟩
private theorem rep2_10087 : (∃ a b c d : ℕ, 10087 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 68, 8, 9, by norm_num⟩
private theorem rep3_10087 : (∃ a b c d : ℕ, 10087 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 30, 6, 13, by norm_num⟩
private theorem exists_10087 :
    (∃ a b c d : ℕ, 10087 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10087 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10087 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10087, rep2_10087, rep3_10087⟩
private theorem rep1_10088 : (∃ a b c d : ℕ, 10088 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 31, 2, 13, by norm_num⟩
private theorem rep2_10088 : (∃ a b c d : ℕ, 10088 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 67, 4, 10, by norm_num⟩
private theorem rep3_10088 : (∃ a b c d : ℕ, 10088 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 26, 9, 13, by norm_num⟩
private theorem exists_10088 :
    (∃ a b c d : ℕ, 10088 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10088 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10088 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10088, rep2_10088, rep3_10088⟩
private theorem rep1_10089 : (∃ a b c d : ℕ, 10089 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 31, 12, 12, by norm_num⟩
private theorem rep2_10089 : (∃ a b c d : ℕ, 10089 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 30, 6, 13, by norm_num⟩
private theorem rep3_10089 : (∃ a b c d : ℕ, 10089 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨5, 28, 8, 13, by norm_num⟩
private theorem exists_10089 :
    (∃ a b c d : ℕ, 10089 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10089 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10089 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10089, rep2_10089, rep3_10089⟩
private theorem rep1_10090 : (∃ a b c d : ℕ, 10090 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 30, 7, 13, by norm_num⟩
private theorem rep2_10090 : (∃ a b c d : ℕ, 10090 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 67, 9, 9, by norm_num⟩
private theorem rep3_10090 : (∃ a b c d : ℕ, 10090 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 68, 8, 9, by norm_num⟩
private theorem exists_10090 :
    (∃ a b c d : ℕ, 10090 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10090 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10090 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10090, rep2_10090, rep3_10090⟩
private theorem rep1_10091 : (∃ a b c d : ℕ, 10091 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 31, 3, 13, by norm_num⟩
private theorem rep2_10091 : (∃ a b c d : ℕ, 10091 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 63, 5, 11, by norm_num⟩
private theorem rep3_10091 : (∃ a b c d : ℕ, 10091 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 67, 4, 10, by norm_num⟩
private theorem exists_10091 :
    (∃ a b c d : ℕ, 10091 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10091 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10091 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10091, rep2_10091, rep3_10091⟩
private theorem rep1_10092 : (∃ a b c d : ℕ, 10092 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 55, 0, 12, by norm_num⟩
private theorem rep2_10092 : (∃ a b c d : ℕ, 10092 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 26, 9, 13, by norm_num⟩
private theorem rep3_10092 : (∃ a b c d : ℕ, 10092 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 30, 6, 13, by norm_num⟩
private theorem exists_10092 :
    (∃ a b c d : ℕ, 10092 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10092 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10092 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10092, rep2_10092, rep3_10092⟩
private theorem rep1_10093 : (∃ a b c d : ℕ, 10093 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 55, 1, 12, by norm_num⟩
private theorem rep2_10093 : (∃ a b c d : ℕ, 10093 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 59, 10, 11, by norm_num⟩
private theorem rep3_10093 : (∃ a b c d : ℕ, 10093 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 59, 10, 11, by norm_num⟩
private theorem exists_10093 :
    (∃ a b c d : ℕ, 10093 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10093 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10093 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10093, rep2_10093, rep3_10093⟩
private theorem rep1_10094 : (∃ a b c d : ℕ, 10094 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 55, 1, 12, by norm_num⟩
private theorem rep2_10094 : (∃ a b c d : ℕ, 10094 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 68, 8, 9, by norm_num⟩
private theorem rep3_10094 : (∃ a b c d : ℕ, 10094 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 59, 10, 11, by norm_num⟩
private theorem exists_10094 :
    (∃ a b c d : ℕ, 10094 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10094 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10094 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10094, rep2_10094, rep3_10094⟩
private theorem rep1_10095 : (∃ a b c d : ℕ, 10095 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 55, 2, 12, by norm_num⟩
private theorem rep2_10095 : (∃ a b c d : ℕ, 10095 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 67, 4, 10, by norm_num⟩
private theorem rep3_10095 : (∃ a b c d : ℕ, 10095 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨5, 63, 0, 11, by norm_num⟩
private theorem exists_10095 :
    (∃ a b c d : ℕ, 10095 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10095 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10095 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10095, rep2_10095, rep3_10095⟩
private theorem rep1_10096 : (∃ a b c d : ℕ, 10096 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 55, 2, 12, by norm_num⟩
private theorem rep2_10096 : (∃ a b c d : ℕ, 10096 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 59, 10, 11, by norm_num⟩
private theorem rep3_10096 : (∃ a b c d : ℕ, 10096 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 63, 5, 11, by norm_num⟩
private theorem exists_10096 :
    (∃ a b c d : ℕ, 10096 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10096 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10096 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10096, rep2_10096, rep3_10096⟩
private theorem rep1_10097 : (∃ a b c d : ℕ, 10097 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 31, 3, 13, by norm_num⟩
private theorem rep2_10097 : (∃ a b c d : ℕ, 10097 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨9, 62, 7, 11, by norm_num⟩
private theorem rep3_10097 : (∃ a b c d : ℕ, 10097 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 26, 9, 13, by norm_num⟩
private theorem exists_10097 :
    (∃ a b c d : ℕ, 10097 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10097 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10097 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10097, rep2_10097, rep3_10097⟩
private theorem rep1_10098 : (∃ a b c d : ℕ, 10098 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 55, 0, 12, by norm_num⟩
private theorem rep2_10098 : (∃ a b c d : ℕ, 10098 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 67, 3, 10, by norm_num⟩
private theorem rep3_10098 : (∃ a b c d : ℕ, 10098 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 67, 0, 10, by norm_num⟩
private theorem exists_10098 :
    (∃ a b c d : ℕ, 10098 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10098 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10098 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10098, rep2_10098, rep3_10098⟩
private theorem rep1_10099 : (∃ a b c d : ℕ, 10099 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 31, 4, 13, by norm_num⟩
private theorem rep2_10099 : (∃ a b c d : ℕ, 10099 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 61, 9, 11, by norm_num⟩
private theorem rep3_10099 : (∃ a b c d : ℕ, 10099 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 59, 10, 11, by norm_num⟩
private theorem exists_10099 :
    (∃ a b c d : ℕ, 10099 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10099 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10099 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10099, rep2_10099, rep3_10099⟩
private theorem rep1_10100 : (∃ a b c d : ℕ, 10100 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 31, 4, 13, by norm_num⟩
private theorem rep2_10100 : (∃ a b c d : ℕ, 10100 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨6, 30, 12, 12, by norm_num⟩
private theorem rep3_10100 : (∃ a b c d : ℕ, 10100 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 67, 4, 10, by norm_num⟩
private theorem exists_10100 :
    (∃ a b c d : ℕ, 10100 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10100 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10100 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10100, rep2_10100, rep3_10100⟩
private theorem rep1_10101 : (∃ a b c d : ℕ, 10101 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 29, 8, 13, by norm_num⟩
private theorem rep2_10101 : (∃ a b c d : ℕ, 10101 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 67, 5, 10, by norm_num⟩
private theorem rep3_10101 : (∃ a b c d : ℕ, 10101 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 67, 5, 10, by norm_num⟩
private theorem exists_10101 :
    (∃ a b c d : ℕ, 10101 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10101 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10101 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10101, rep2_10101, rep3_10101⟩
private theorem rep1_10102 : (∃ a b c d : ℕ, 10102 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 29, 8, 13, by norm_num⟩
private theorem rep2_10102 : (∃ a b c d : ℕ, 10102 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 63, 5, 11, by norm_num⟩
private theorem rep3_10102 : (∃ a b c d : ℕ, 10102 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 67, 5, 10, by norm_num⟩
private theorem exists_10102 :
    (∃ a b c d : ℕ, 10102 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10102 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10102 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10102, rep2_10102, rep3_10102⟩
private theorem rep1_10103 : (∃ a b c d : ℕ, 10103 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 71, 5, 5, by norm_num⟩
private theorem rep2_10103 : (∃ a b c d : ℕ, 10103 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 69, 8, 8, by norm_num⟩
private theorem rep3_10103 : (∃ a b c d : ℕ, 10103 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 69, 8, 8, by norm_num⟩
private theorem exists_10103 :
    (∃ a b c d : ℕ, 10103 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10103 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10103 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10103, rep2_10103, rep3_10103⟩
private theorem rep1_10104 : (∃ a b c d : ℕ, 10104 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 71, 0, 6, by norm_num⟩
private theorem rep2_10104 : (∃ a b c d : ℕ, 10104 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 69, 0, 9, by norm_num⟩
private theorem rep3_10104 : (∃ a b c d : ℕ, 10104 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 69, 0, 9, by norm_num⟩
private theorem exists_10104 :
    (∃ a b c d : ℕ, 10104 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10104 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10104 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10104, rep2_10104, rep3_10104⟩
private theorem rep1_10105 : (∃ a b c d : ℕ, 10105 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 31, 4, 13, by norm_num⟩
private theorem rep2_10105 : (∃ a b c d : ℕ, 10105 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 69, 1, 9, by norm_num⟩
private theorem rep3_10105 : (∃ a b c d : ℕ, 10105 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 69, 1, 9, by norm_num⟩
private theorem exists_10105 :
    (∃ a b c d : ℕ, 10105 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10105 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10105 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10105, rep2_10105, rep3_10105⟩
private theorem rep1_10106 : (∃ a b c d : ℕ, 10106 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 31, 3, 13, by norm_num⟩
private theorem rep2_10106 : (∃ a b c d : ℕ, 10106 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 69, 8, 8, by norm_num⟩
private theorem rep3_10106 : (∃ a b c d : ℕ, 10106 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 69, 1, 9, by norm_num⟩
private theorem exists_10106 :
    (∃ a b c d : ℕ, 10106 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10106 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10106 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10106, rep2_10106, rep3_10106⟩
private theorem rep1_10107 : (∃ a b c d : ℕ, 10107 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 55, 4, 12, by norm_num⟩
private theorem rep2_10107 : (∃ a b c d : ℕ, 10107 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 69, 2, 9, by norm_num⟩
private theorem rep3_10107 : (∃ a b c d : ℕ, 10107 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 69, 2, 9, by norm_num⟩
private theorem exists_10107 :
    (∃ a b c d : ℕ, 10107 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10107 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10107 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10107, rep2_10107, rep3_10107⟩
private theorem rep1_10108 : (∃ a b c d : ℕ, 10108 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 55, 4, 12, by norm_num⟩
private theorem rep2_10108 : (∃ a b c d : ℕ, 10108 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 69, 1, 9, by norm_num⟩
private theorem rep3_10108 : (∃ a b c d : ℕ, 10108 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 69, 2, 9, by norm_num⟩
private theorem exists_10108 :
    (∃ a b c d : ℕ, 10108 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10108 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10108 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10108, rep2_10108, rep3_10108⟩
private theorem rep1_10109 : (∃ a b c d : ℕ, 10109 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨6, 71, 4, 4, by norm_num⟩
private theorem rep2_10109 : (∃ a b c d : ℕ, 10109 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 67, 2, 10, by norm_num⟩
private theorem rep3_10109 : (∃ a b c d : ℕ, 10109 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 69, 8, 8, by norm_num⟩
private theorem exists_10109 :
    (∃ a b c d : ℕ, 10109 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10109 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10109 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10109, rep2_10109, rep3_10109⟩
private theorem rep1_10110 : (∃ a b c d : ℕ, 10110 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 55, 2, 12, by norm_num⟩
private theorem rep2_10110 : (∃ a b c d : ℕ, 10110 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 54, 7, 12, by norm_num⟩
private theorem rep3_10110 : (∃ a b c d : ℕ, 10110 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 54, 7, 12, by norm_num⟩
private theorem exists_10110 :
    (∃ a b c d : ℕ, 10110 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10110 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10110 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10110, rep2_10110, rep3_10110⟩
private theorem rep1_10111 : (∃ a b c d : ℕ, 10111 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 31, 12, 12, by norm_num⟩
private theorem rep2_10111 : (∃ a b c d : ℕ, 10111 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 69, 3, 9, by norm_num⟩
private theorem rep3_10111 : (∃ a b c d : ℕ, 10111 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 69, 3, 9, by norm_num⟩
private theorem exists_10111 :
    (∃ a b c d : ℕ, 10111 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10111 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10111 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10111, rep2_10111, rep3_10111⟩
private theorem rep1_10112 : (∃ a b c d : ℕ, 10112 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 31, 0, 13, by norm_num⟩
private theorem rep2_10112 : (∃ a b c d : ℕ, 10112 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨5, 63, 3, 11, by norm_num⟩
private theorem rep3_10112 : (∃ a b c d : ℕ, 10112 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 69, 3, 9, by norm_num⟩
private theorem exists_10112 :
    (∃ a b c d : ℕ, 10112 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10112 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10112 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10112, rep2_10112, rep3_10112⟩
private theorem rep1_10113 : (∃ a b c d : ℕ, 10113 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 55, 4, 12, by norm_num⟩
private theorem rep2_10113 : (∃ a b c d : ℕ, 10113 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 63, 6, 11, by norm_num⟩
private theorem rep3_10113 : (∃ a b c d : ℕ, 10113 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 63, 6, 11, by norm_num⟩
private theorem exists_10113 :
    (∃ a b c d : ℕ, 10113 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10113 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10113 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10113, rep2_10113, rep3_10113⟩
private theorem rep1_10114 : (∃ a b c d : ℕ, 10114 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 70, 7, 8, by norm_num⟩
private theorem rep2_10114 : (∃ a b c d : ℕ, 10114 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 69, 3, 9, by norm_num⟩
private theorem rep3_10114 : (∃ a b c d : ℕ, 10114 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 63, 6, 11, by norm_num⟩
private theorem exists_10114 :
    (∃ a b c d : ℕ, 10114 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10114 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10114 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10114, rep2_10114, rep3_10114⟩
private theorem rep1_10115 : (∃ a b c d : ℕ, 10115 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 31, 5, 13, by norm_num⟩
private theorem rep2_10115 : (∃ a b c d : ℕ, 10115 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 69, 1, 9, by norm_num⟩
private theorem rep3_10115 : (∃ a b c d : ℕ, 10115 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨5, 67, 0, 10, by norm_num⟩
private theorem exists_10115 :
    (∃ a b c d : ℕ, 10115 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10115 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10115 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10115, rep2_10115, rep3_10115⟩
private theorem rep1_10116 : (∃ a b c d : ℕ, 10116 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 31, 5, 13, by norm_num⟩
private theorem rep2_10116 : (∃ a b c d : ℕ, 10116 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 63, 6, 11, by norm_num⟩
private theorem rep3_10116 : (∃ a b c d : ℕ, 10116 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 54, 7, 12, by norm_num⟩
private theorem exists_10116 :
    (∃ a b c d : ℕ, 10116 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10116 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10116 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10116, rep2_10116, rep3_10116⟩
private theorem rep1_10117 : (∃ a b c d : ℕ, 10117 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨6, 63, 7, 11, by norm_num⟩
private theorem rep2_10117 : (∃ a b c d : ℕ, 10117 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 69, 2, 9, by norm_num⟩
private theorem rep3_10117 : (∃ a b c d : ℕ, 10117 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 69, 3, 9, by norm_num⟩
private theorem exists_10117 :
    (∃ a b c d : ℕ, 10117 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10117 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10117 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10117, rep2_10117, rep3_10117⟩
private theorem rep1_10118 : (∃ a b c d : ℕ, 10118 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 30, 7, 13, by norm_num⟩
private theorem rep2_10118 : (∃ a b c d : ℕ, 10118 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 26, 9, 13, by norm_num⟩
private theorem rep3_10118 : (∃ a b c d : ℕ, 10118 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 69, 8, 8, by norm_num⟩
private theorem exists_10118 :
    (∃ a b c d : ℕ, 10118 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10118 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10118 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10118, rep2_10118, rep3_10118⟩
private theorem rep1_10119 : (∃ a b c d : ℕ, 10119 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 31, 3, 13, by norm_num⟩
private theorem rep2_10119 : (∃ a b c d : ℕ, 10119 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 21, 10, 13, by norm_num⟩
private theorem rep3_10119 : (∃ a b c d : ℕ, 10119 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 21, 10, 13, by norm_num⟩
private theorem exists_10119 :
    (∃ a b c d : ℕ, 10119 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10119 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10119 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10119, rep2_10119, rep3_10119⟩
private theorem rep1_10120 : (∃ a b c d : ℕ, 10120 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 70, 7, 8, by norm_num⟩
private theorem rep2_10120 : (∃ a b c d : ℕ, 10120 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 54, 7, 12, by norm_num⟩
private theorem rep3_10120 : (∃ a b c d : ℕ, 10120 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 21, 10, 13, by norm_num⟩
private theorem exists_10120 :
    (∃ a b c d : ℕ, 10120 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10120 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10120 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10120, rep2_10120, rep3_10120⟩
private theorem rep1_10121 : (∃ a b c d : ℕ, 10121 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 31, 5, 13, by norm_num⟩
private theorem rep2_10121 : (∃ a b c d : ℕ, 10121 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 69, 3, 9, by norm_num⟩
private theorem rep3_10121 : (∃ a b c d : ℕ, 10121 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 59, 10, 11, by norm_num⟩
private theorem exists_10121 :
    (∃ a b c d : ℕ, 10121 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10121 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10121 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10121, rep2_10121, rep3_10121⟩
private theorem rep1_10122 : (∃ a b c d : ℕ, 10122 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 55, 4, 12, by norm_num⟩
private theorem rep2_10122 : (∃ a b c d : ℕ, 10122 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 21, 10, 13, by norm_num⟩
private theorem rep3_10122 : (∃ a b c d : ℕ, 10122 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 69, 2, 9, by norm_num⟩
private theorem exists_10122 :
    (∃ a b c d : ℕ, 10122 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10122 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10122 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10122, rep2_10122, rep3_10122⟩
private theorem rep1_10123 : (∃ a b c d : ℕ, 10123 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 55, 5, 12, by norm_num⟩
private theorem rep2_10123 : (∃ a b c d : ℕ, 10123 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 63, 6, 11, by norm_num⟩
private theorem rep3_10123 : (∃ a b c d : ℕ, 10123 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨6, 63, 3, 11, by norm_num⟩
private theorem exists_10123 :
    (∃ a b c d : ℕ, 10123 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10123 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10123 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10123, rep2_10123, rep3_10123⟩
private theorem rep1_10124 : (∃ a b c d : ℕ, 10124 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 55, 5, 12, by norm_num⟩
private theorem rep2_10124 : (∃ a b c d : ℕ, 10124 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 69, 8, 8, by norm_num⟩
private theorem rep3_10124 : (∃ a b c d : ℕ, 10124 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨6, 66, 8, 10, by norm_num⟩
private theorem exists_10124 :
    (∃ a b c d : ℕ, 10124 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10124 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10124 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10124, rep2_10124, rep3_10124⟩
private theorem rep1_10125 : (∃ a b c d : ℕ, 10125 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨6, 71, 4, 5, by norm_num⟩
private theorem rep2_10125 : (∃ a b c d : ℕ, 10125 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 69, 0, 9, by norm_num⟩
private theorem rep3_10125 : (∃ a b c d : ℕ, 10125 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 21, 10, 13, by norm_num⟩
private theorem exists_10125 :
    (∃ a b c d : ℕ, 10125 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10125 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10125 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10125, rep2_10125, rep3_10125⟩
private theorem rep1_10126 : (∃ a b c d : ℕ, 10126 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨7, 71, 3, 4, by norm_num⟩
private theorem rep2_10126 : (∃ a b c d : ℕ, 10126 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 70, 7, 7, by norm_num⟩
private theorem rep3_10126 : (∃ a b c d : ℕ, 10126 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 70, 7, 7, by norm_num⟩
private theorem exists_10126 :
    (∃ a b c d : ℕ, 10126 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10126 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10126 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10126, rep2_10126, rep3_10126⟩
private theorem rep1_10127 : (∃ a b c d : ℕ, 10127 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 31, 4, 13, by norm_num⟩
private theorem rep2_10127 : (∃ a b c d : ℕ, 10127 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 70, 0, 8, by norm_num⟩
private theorem rep3_10127 : (∃ a b c d : ℕ, 10127 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 70, 0, 8, by norm_num⟩
private theorem exists_10127 :
    (∃ a b c d : ℕ, 10127 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10127 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10127 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10127, rep2_10127, rep3_10127⟩
private theorem rep1_10128 : (∃ a b c d : ℕ, 10128 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨5, 31, 12, 12, by norm_num⟩
private theorem rep2_10128 : (∃ a b c d : ℕ, 10128 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 70, 1, 8, by norm_num⟩
private theorem rep3_10128 : (∃ a b c d : ℕ, 10128 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 70, 1, 8, by norm_num⟩
private theorem exists_10128 :
    (∃ a b c d : ℕ, 10128 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10128 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10128 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10128, rep2_10128, rep3_10128⟩
private theorem rep1_10129 : (∃ a b c d : ℕ, 10129 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 55, 5, 12, by norm_num⟩
private theorem rep2_10129 : (∃ a b c d : ℕ, 10129 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 70, 7, 7, by norm_num⟩
private theorem rep3_10129 : (∃ a b c d : ℕ, 10129 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 70, 1, 8, by norm_num⟩
private theorem exists_10129 :
    (∃ a b c d : ℕ, 10129 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10129 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10129 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10129, rep2_10129, rep3_10129⟩
private theorem rep1_10130 : (∃ a b c d : ℕ, 10130 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 54, 8, 12, by norm_num⟩
private theorem rep2_10130 : (∃ a b c d : ℕ, 10130 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 70, 2, 8, by norm_num⟩
private theorem rep3_10130 : (∃ a b c d : ℕ, 10130 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 70, 2, 8, by norm_num⟩
private theorem exists_10130 :
    (∃ a b c d : ℕ, 10130 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10130 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10130 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10130, rep2_10130, rep3_10130⟩
private theorem rep1_10131 : (∃ a b c d : ℕ, 10131 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 54, 8, 12, by norm_num⟩
private theorem rep2_10131 : (∃ a b c d : ℕ, 10131 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 70, 1, 8, by norm_num⟩
private theorem rep3_10131 : (∃ a b c d : ℕ, 10131 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 70, 2, 8, by norm_num⟩
private theorem exists_10131 :
    (∃ a b c d : ℕ, 10131 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10131 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10131 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10131, rep2_10131, rep3_10131⟩
private theorem rep1_10132 : (∃ a b c d : ℕ, 10132 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨5, 31, 2, 13, by norm_num⟩
private theorem rep2_10132 : (∃ a b c d : ℕ, 10132 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 69, 3, 9, by norm_num⟩
private theorem rep3_10132 : (∃ a b c d : ℕ, 10132 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 70, 7, 7, by norm_num⟩
private theorem exists_10132 :
    (∃ a b c d : ℕ, 10132 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10132 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10132 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10132, rep2_10132, rep3_10132⟩
private theorem rep1_10133 : (∃ a b c d : ℕ, 10133 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨8, 71, 0, 0, by norm_num⟩
private theorem rep2_10133 : (∃ a b c d : ℕ, 10133 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 67, 6, 10, by norm_num⟩
private theorem rep3_10133 : (∃ a b c d : ℕ, 10133 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 67, 6, 10, by norm_num⟩
private theorem exists_10133 :
    (∃ a b c d : ℕ, 10133 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10133 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10133 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10133, rep2_10133, rep3_10133⟩
private theorem rep1_10134 : (∃ a b c d : ℕ, 10134 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨7, 71, 4, 4, by norm_num⟩
private theorem rep2_10134 : (∃ a b c d : ℕ, 10134 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 70, 3, 8, by norm_num⟩
private theorem rep3_10134 : (∃ a b c d : ℕ, 10134 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 70, 3, 8, by norm_num⟩
private theorem exists_10134 :
    (∃ a b c d : ℕ, 10134 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10134 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10134 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10134, rep2_10134, rep3_10134⟩
private theorem rep1_10135 : (∃ a b c d : ℕ, 10135 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 27, 9, 13, by norm_num⟩
private theorem rep2_10135 : (∃ a b c d : ℕ, 10135 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 69, 5, 9, by norm_num⟩
private theorem rep3_10135 : (∃ a b c d : ℕ, 10135 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 69, 5, 9, by norm_num⟩
private theorem exists_10135 :
    (∃ a b c d : ℕ, 10135 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10135 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10135 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10135, rep2_10135, rep3_10135⟩
private theorem rep1_10136 : (∃ a b c d : ℕ, 10136 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 27, 9, 13, by norm_num⟩
private theorem rep2_10136 : (∃ a b c d : ℕ, 10136 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 67, 6, 10, by norm_num⟩
private theorem rep3_10136 : (∃ a b c d : ℕ, 10136 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 69, 5, 9, by norm_num⟩
private theorem exists_10136 :
    (∃ a b c d : ℕ, 10136 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10136 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10136 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10136, rep2_10136, rep3_10136⟩
private theorem rep1_10137 : (∃ a b c d : ℕ, 10137 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨5, 55, 0, 12, by norm_num⟩
private theorem rep2_10137 : (∃ a b c d : ℕ, 10137 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 70, 3, 8, by norm_num⟩
private theorem rep3_10137 : (∃ a b c d : ℕ, 10137 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨6, 67, 1, 10, by norm_num⟩
private theorem exists_10137 :
    (∃ a b c d : ℕ, 10137 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10137 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10137 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10137, rep2_10137, rep3_10137⟩
private theorem rep1_10138 : (∃ a b c d : ℕ, 10138 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨3, 55, 5, 12, by norm_num⟩
private theorem rep2_10138 : (∃ a b c d : ℕ, 10138 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 69, 5, 9, by norm_num⟩
private theorem rep3_10138 : (∃ a b c d : ℕ, 10138 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 54, 7, 12, by norm_num⟩
private theorem exists_10138 :
    (∃ a b c d : ℕ, 10138 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10138 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10138 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10138, rep2_10138, rep3_10138⟩
private theorem rep1_10139 : (∃ a b c d : ℕ, 10139 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 6, 6, by norm_num⟩
private theorem rep2_10139 : (∃ a b c d : ℕ, 10139 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 69, 8, 8, by norm_num⟩
private theorem rep3_10139 : (∃ a b c d : ℕ, 10139 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 67, 6, 10, by norm_num⟩
private theorem exists_10139 :
    (∃ a b c d : ℕ, 10139 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10139 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10139 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10139, rep2_10139, rep3_10139⟩
private theorem rep1_10140 : (∃ a b c d : ℕ, 10140 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 0, 7, by norm_num⟩
private theorem rep2_10140 : (∃ a b c d : ℕ, 10140 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 70, 2, 8, by norm_num⟩
private theorem rep3_10140 : (∃ a b c d : ℕ, 10140 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 70, 3, 8, by norm_num⟩
private theorem exists_10140 :
    (∃ a b c d : ℕ, 10140 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10140 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10140 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10140, rep2_10140, rep3_10140⟩
private theorem rep1_10141 : (∃ a b c d : ℕ, 10141 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 1, 7, by norm_num⟩
private theorem rep2_10141 : (∃ a b c d : ℕ, 10141 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨4, 69, 1, 9, by norm_num⟩
private theorem rep3_10141 : (∃ a b c d : ℕ, 10141 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 69, 5, 9, by norm_num⟩
private theorem exists_10141 :
    (∃ a b c d : ℕ, 10141 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10141 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10141 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10141, rep2_10141, rep3_10141⟩
private theorem rep1_10142 : (∃ a b c d : ℕ, 10142 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 71, 1, 7, by norm_num⟩
private theorem rep2_10142 : (∃ a b c d : ℕ, 10142 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 70, 4, 8, by norm_num⟩
private theorem rep3_10142 : (∃ a b c d : ℕ, 10142 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 70, 4, 8, by norm_num⟩
private theorem exists_10142 :
    (∃ a b c d : ℕ, 10142 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10142 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10142 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10142, rep2_10142, rep3_10142⟩
private theorem rep1_10143 : (∃ a b c d : ℕ, 10143 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 71, 2, 7, by norm_num⟩
private theorem rep2_10143 : (∃ a b c d : ℕ, 10143 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 67, 6, 10, by norm_num⟩
private theorem rep3_10143 : (∃ a b c d : ℕ, 10143 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 70, 4, 8, by norm_num⟩
private theorem exists_10143 :
    (∃ a b c d : ℕ, 10143 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10143 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10143 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10143, rep2_10143, rep3_10143⟩
private theorem rep1_10144 : (∃ a b c d : ℕ, 10144 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 71, 2, 7, by norm_num⟩
private theorem rep2_10144 : (∃ a b c d : ℕ, 10144 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 70, 3, 8, by norm_num⟩
private theorem rep3_10144 : (∃ a b c d : ℕ, 10144 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨7, 63, 2, 11, by norm_num⟩
private theorem exists_10144 :
    (∃ a b c d : ℕ, 10144 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10144 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10144 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10144, rep2_10144, rep3_10144⟩
private theorem rep1_10145 : (∃ a b c d : ℕ, 10145 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 71, 6, 6, by norm_num⟩
private theorem rep2_10145 : (∃ a b c d : ℕ, 10145 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 31, 12, 12, by norm_num⟩
private theorem rep3_10145 : (∃ a b c d : ℕ, 10145 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 31, 12, 12, by norm_num⟩
private theorem exists_10145 :
    (∃ a b c d : ℕ, 10145 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10145 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10145 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10145, rep2_10145, rep3_10145⟩
private theorem rep1_10146 : (∃ a b c d : ℕ, 10146 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨2, 71, 0, 7, by norm_num⟩
private theorem rep2_10146 : (∃ a b c d : ℕ, 10146 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 31, 0, 13, by norm_num⟩
private theorem rep3_10146 : (∃ a b c d : ℕ, 10146 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 31, 0, 13, by norm_num⟩
private theorem exists_10146 :
    (∃ a b c d : ℕ, 10146 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10146 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10146 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10146, rep2_10146, rep3_10146⟩
private theorem rep1_10147 : (∃ a b c d : ℕ, 10147 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 31, 6, 13, by norm_num⟩
private theorem rep2_10147 : (∃ a b c d : ℕ, 10147 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 31, 1, 13, by norm_num⟩
private theorem rep3_10147 : (∃ a b c d : ℕ, 10147 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 31, 1, 13, by norm_num⟩
private theorem exists_10147 :
    (∃ a b c d : ℕ, 10147 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10147 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10147 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10147, rep2_10147, rep3_10147⟩
private theorem rep1_10148 : (∃ a b c d : ℕ, 10148 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 31, 6, 13, by norm_num⟩
private theorem rep2_10148 : (∃ a b c d : ℕ, 10148 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 31, 12, 12, by norm_num⟩
private theorem rep3_10148 : (∃ a b c d : ℕ, 10148 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 31, 1, 13, by norm_num⟩
private theorem exists_10148 :
    (∃ a b c d : ℕ, 10148 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10148 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10148 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10148, rep2_10148, rep3_10148⟩
private theorem rep1_10149 : (∃ a b c d : ℕ, 10149 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 45, 11, 12, by norm_num⟩
private theorem rep2_10149 : (∃ a b c d : ℕ, 10149 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 31, 2, 13, by norm_num⟩
private theorem rep3_10149 : (∃ a b c d : ℕ, 10149 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 31, 2, 13, by norm_num⟩
private theorem exists_10149 :
    (∃ a b c d : ℕ, 10149 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10149 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10149 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10149, rep2_10149, rep3_10149⟩
private theorem rep1_10150 : (∃ a b c d : ℕ, 10150 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) :=
  ⟨1, 45, 11, 12, by norm_num⟩
private theorem rep2_10150 : (∃ a b c d : ℕ, 10150 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 30, 7, 13, by norm_num⟩
private theorem rep3_10150 : (∃ a b c d : ℕ, 10150 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  ⟨0, 30, 7, 13, by norm_num⟩
private theorem exists_10150 :
    (∃ a b c d : ℕ, 10150 = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10150 = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, 10150 = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) :=
  by exact ⟨rep1_10150, rep2_10150, rep3_10150⟩
private theorem exists_block_10001_10020 (n : ℕ) (hlo : 10001 ≤ n) (hhi : n ≤ 10020) :
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) := by
  interval_cases n
  · exact exists_10001
  · exact exists_10002
  · exact exists_10003
  · exact exists_10004
  · exact exists_10005
  · exact exists_10006
  · exact exists_10007
  · exact exists_10008
  · exact exists_10009
  · exact exists_10010
  · exact exists_10011
  · exact exists_10012
  · exact exists_10013
  · exact exists_10014
  · exact exists_10015
  · exact exists_10016
  · exact exists_10017
  · exact exists_10018
  · exact exists_10019
  · exact exists_10020
private theorem exists_block_10021_10040 (n : ℕ) (hlo : 10021 ≤ n) (hhi : n ≤ 10040) :
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) := by
  interval_cases n
  · exact exists_10021
  · exact exists_10022
  · exact exists_10023
  · exact exists_10024
  · exact exists_10025
  · exact exists_10026
  · exact exists_10027
  · exact exists_10028
  · exact exists_10029
  · exact exists_10030
  · exact exists_10031
  · exact exists_10032
  · exact exists_10033
  · exact exists_10034
  · exact exists_10035
  · exact exists_10036
  · exact exists_10037
  · exact exists_10038
  · exact exists_10039
  · exact exists_10040
private theorem exists_block_10041_10060 (n : ℕ) (hlo : 10041 ≤ n) (hhi : n ≤ 10060) :
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) := by
  interval_cases n
  · exact exists_10041
  · exact exists_10042
  · exact exists_10043
  · exact exists_10044
  · exact exists_10045
  · exact exists_10046
  · exact exists_10047
  · exact exists_10048
  · exact exists_10049
  · exact exists_10050
  · exact exists_10051
  · exact exists_10052
  · exact exists_10053
  · exact exists_10054
  · exact exists_10055
  · exact exists_10056
  · exact exists_10057
  · exact exists_10058
  · exact exists_10059
  · exact exists_10060
private theorem exists_block_10061_10080 (n : ℕ) (hlo : 10061 ≤ n) (hhi : n ≤ 10080) :
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) := by
  interval_cases n
  · exact exists_10061
  · exact exists_10062
  · exact exists_10063
  · exact exists_10064
  · exact exists_10065
  · exact exists_10066
  · exact exists_10067
  · exact exists_10068
  · exact exists_10069
  · exact exists_10070
  · exact exists_10071
  · exact exists_10072
  · exact exists_10073
  · exact exists_10074
  · exact exists_10075
  · exact exists_10076
  · exact exists_10077
  · exact exists_10078
  · exact exists_10079
  · exact exists_10080
private theorem exists_block_10081_10100 (n : ℕ) (hlo : 10081 ≤ n) (hhi : n ≤ 10100) :
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) := by
  interval_cases n
  · exact exists_10081
  · exact exists_10082
  · exact exists_10083
  · exact exists_10084
  · exact exists_10085
  · exact exists_10086
  · exact exists_10087
  · exact exists_10088
  · exact exists_10089
  · exact exists_10090
  · exact exists_10091
  · exact exists_10092
  · exact exists_10093
  · exact exists_10094
  · exact exists_10095
  · exact exists_10096
  · exact exists_10097
  · exact exists_10098
  · exact exists_10099
  · exact exists_10100
private theorem exists_block_10101_10120 (n : ℕ) (hlo : 10101 ≤ n) (hhi : n ≤ 10120) :
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) := by
  interval_cases n
  · exact exists_10101
  · exact exists_10102
  · exact exists_10103
  · exact exists_10104
  · exact exists_10105
  · exact exists_10106
  · exact exists_10107
  · exact exists_10108
  · exact exists_10109
  · exact exists_10110
  · exact exists_10111
  · exact exists_10112
  · exact exists_10113
  · exact exists_10114
  · exact exists_10115
  · exact exists_10116
  · exact exists_10117
  · exact exists_10118
  · exact exists_10119
  · exact exists_10120
private theorem exists_block_10121_10140 (n : ℕ) (hlo : 10121 ≤ n) (hhi : n ≤ 10140) :
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) := by
  interval_cases n
  · exact exists_10121
  · exact exists_10122
  · exact exists_10123
  · exact exists_10124
  · exact exists_10125
  · exact exists_10126
  · exact exists_10127
  · exact exists_10128
  · exact exists_10129
  · exact exists_10130
  · exact exists_10131
  · exact exists_10132
  · exact exists_10133
  · exact exists_10134
  · exact exists_10135
  · exact exists_10136
  · exact exists_10137
  · exact exists_10138
  · exact exists_10139
  · exact exists_10140
private theorem exists_block_10141_10150 (n : ℕ) (hlo : 10141 ≤ n) (hhi : n ≤ 10150) :
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) := by
  interval_cases n
  · exact exists_10141
  · exact exists_10142
  · exact exists_10143
  · exact exists_10144
  · exact exists_10145
  · exact exists_10146
  · exact exists_10147
  · exact exists_10148
  · exact exists_10149
  · exact exists_10150

private theorem exists_of_range (n : ℕ) (hn : 10000 < n) (hN : n ≤ 10150) :
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) := by
  rcases Nat.lt_or_ge n 10021 with h10021 | h10021
  · exact exists_block_10001_10020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h10021)
  rcases Nat.lt_or_ge n 10041 with h10041 | h10041
  · exact exists_block_10021_10040 n h10021 (Nat.lt_succ_iff.mp h10041)
  rcases Nat.lt_or_ge n 10061 with h10061 | h10061
  · exact exists_block_10041_10060 n h10041 (Nat.lt_succ_iff.mp h10061)
  rcases Nat.lt_or_ge n 10081 with h10081 | h10081
  · exact exists_block_10061_10080 n h10061 (Nat.lt_succ_iff.mp h10081)
  rcases Nat.lt_or_ge n 10101 with h10101 | h10101
  · exact exists_block_10081_10100 n h10081 (Nat.lt_succ_iff.mp h10101)
  rcases Nat.lt_or_ge n 10121 with h10121 | h10121
  · exact exists_block_10101_10120 n h10101 (Nat.lt_succ_iff.mp h10121)
  rcases Nat.lt_or_ge n 10141 with h10141 | h10141
  · exact exists_block_10121_10140 n h10121 (Nat.lt_succ_iff.mp h10141)
  exact exists_block_10141_10150 n h10141 hN

def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 10150 →
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d)

def H2 : Prop :=
  ∀ n : ℕ, 10150 < n →
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b - 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a + 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d) ∧
    (∃ a b c d : ℕ, n = a * (2 * a - 1) + b * (2 * b + 1) + 2 ^ c + 2 ^ d)

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a303432_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 10150 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a303432_R1_H2_R1
