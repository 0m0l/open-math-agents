import OMAReductions.R_OeisA229969_conjecture_5b_R3
import Mathlib

/-
  Every n with 20000 < n ≤ 20150 satisfies the leftover claim H2 of OeisA229969.conjecture_5b.R3, by explicit witnesses.
  The leftover is every n > 20150.
-/

namespace OMA.R_OeisA229969_conjecture_5b_R3_H2_R1

private theorem exists_20001 (h2 : 20001 > 2) (h16 : 20001 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20001 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 28, 19972, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20002 (h2 : 20002 > 2) (h16 : 20002 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20002 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 90, 19910, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20003 (h2 : 20003 > 2) (h16 : 20003 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20003 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 10, 19992, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20004 (h2 : 20004 > 2) (h16 : 20004 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20004 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 68, 19934, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20005 (h2 : 20005 > 2) (h16 : 20005 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20005 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 138, 19866, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20006 (h2 : 20006 > 2) (h16 : 20006 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20006 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 54, 19950, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20007 (h2 : 20007 > 2) (h16 : 20007 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20007 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 10, 19996, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20008 (h2 : 20008 > 2) (h16 : 20008 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20008 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 20004, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20009 (h2 : 20009 > 2) (h16 : 20009 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20009 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 30, 19978, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20010 (h2 : 20010 > 2) (h16 : 20010 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20010 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 20006, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20011 (h2 : 20011 > 2) (h16 : 20011 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20011 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 192, 19818, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20012 (h2 : 20012 > 2) (h16 : 20012 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20012 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 20010, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20013 (h2 : 20013 > 2) (h16 : 20013 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20013 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 16, 19996, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20014 (h2 : 20014 > 2) (h16 : 20014 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20014 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 8, 20004, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20015 (h2 : 20015 > 2) (h16 : 20015 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20015 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 18, 19996, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20016 (h2 : 20016 > 2) (h16 : 20016 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20016 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 8, 20006, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20017 (h2 : 20017 > 2) (h16 : 20017 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20017 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 150, 19866, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20018 (h2 : 20018 > 2) (h16 : 20018 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20018 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 600, 19416, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20019 (h2 : 20019 > 2) (h16 : 20019 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20019 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 82, 19936, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20020 (h2 : 20020 > 2) (h16 : 20020 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20020 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 644, 19374, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20021 (h2 : 20021 > 2) (h16 : 20021 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20021 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 28, 19992, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20022 (h2 : 20022 > 2) (h16 : 20022 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20022 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 20020, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20023 (h2 : 20023 > 2) (h16 : 20023 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20023 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 162, 19860, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20024 (h2 : 20024 > 2) (h16 : 20024 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20024 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 20022, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20025 (h2 : 20025 > 2) (h16 : 20025 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20025 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 46, 19978, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20026 (h2 : 20026 > 2) (h16 : 20026 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20026 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 48, 19976, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20027 (h2 : 20027 > 2) (h16 : 20027 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20027 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 6, 20020, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20028 (h2 : 20028 > 2) (h16 : 20028 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20028 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 380, 19646, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20029 (h2 : 20029 > 2) (h16 : 20029 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20029 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 18, 20010, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20030 (h2 : 20030 > 2) (h16 : 20030 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20030 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 20028, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20031 (h2 : 20031 > 2) (h16 : 20031 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20031 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 10, 20020, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20032 (h2 : 20032 > 2) (h16 : 20032 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20032 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 440, 19590, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20033 (h2 : 20033 > 2) (h16 : 20033 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20033 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 22, 20010, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20034 (h2 : 20034 > 2) (h16 : 20034 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20034 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 14, 20018, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20035 (h2 : 20035 > 2) (h16 : 20035 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20035 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 108, 19926, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20036 (h2 : 20036 > 2) (h16 : 20036 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20036 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 168, 19866, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20037 (h2 : 20037 > 2) (h16 : 20037 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20037 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 100, 19936, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20038 (h2 : 20038 > 2) (h16 : 20038 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20038 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 350, 19686, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20039 (h2 : 20039 > 2) (h16 : 20039 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20039 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 28, 20010, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20040 (h2 : 20040 > 2) (h16 : 20040 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20040 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 74, 19964, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20041 (h2 : 20041 > 2) (h16 : 20041 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20041 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 240, 19800, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20042 (h2 : 20042 > 2) (h16 : 20042 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20042 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 1110, 18930, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20043 (h2 : 20043 > 2) (h16 : 20043 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20043 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 22, 20020, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20044 (h2 : 20044 > 2) (h16 : 20044 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20044 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 158, 19884, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20045 (h2 : 20045 > 2) (h16 : 20045 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20045 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 16, 20028, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20046 (h2 : 20046 > 2) (h16 : 20046 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20046 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 68, 19976, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20047 (h2 : 20047 > 2) (h16 : 20047 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20047 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 36, 20010, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20048 (h2 : 20048 > 2) (h16 : 20048 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20048 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 20046, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20049 (h2 : 20049 > 2) (h16 : 20049 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20049 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 2, 20046, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20050 (h2 : 20050 > 2) (h16 : 20050 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20050 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 20046, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20051 (h2 : 20051 > 2) (h16 : 20051 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20051 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 28, 20022, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20052 (h2 : 20052 > 2) (h16 : 20052 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20052 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 20050, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20053 (h2 : 20053 > 2) (h16 : 20053 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20053 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 6, 20046, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20054 (h2 : 20054 > 2) (h16 : 20054 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20054 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 6, 20046, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20055 (h2 : 20055 > 2) (h16 : 20055 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20055 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 166, 19888, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20056 (h2 : 20056 > 2) (h16 : 20056 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20056 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 78, 19976, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20057 (h2 : 20057 > 2) (h16 : 20057 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20057 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 10, 20046, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20058 (h2 : 20058 > 2) (h16 : 20058 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20058 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 146, 19910, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20059 (h2 : 20059 > 2) (h16 : 20059 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20059 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 30, 20028, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20060 (h2 : 20060 > 2) (h16 : 20060 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20060 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 54, 20004, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20061 (h2 : 20061 > 2) (h16 : 20061 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20061 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 40, 20020, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20062 (h2 : 20062 > 2) (h16 : 20062 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20062 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 410, 19650, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20063 (h2 : 20063 > 2) (h16 : 20063 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20063 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 42, 20020, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20064 (h2 : 20064 > 2) (h16 : 20064 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20064 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 20062, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20065 (h2 : 20065 > 2) (h16 : 20065 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20065 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 198, 19866, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20066 (h2 : 20066 > 2) (h16 : 20066 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20066 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 198, 19866, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20067 (h2 : 20067 > 2) (h16 : 20067 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20067 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 46, 20020, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20068 (h2 : 20068 > 2) (h16 : 20068 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20068 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 20064, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20069 (h2 : 20069 > 2) (h16 : 20069 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20069 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 18, 20050, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20070 (h2 : 20070 > 2) (h16 : 20070 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20070 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 74, 19994, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20071 (h2 : 20071 > 2) (h16 : 20071 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20071 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 210, 19860, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20072 (h2 : 20072 > 2) (h16 : 20072 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20072 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 20070, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20073 (h2 : 20073 > 2) (h16 : 20073 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20073 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 22, 20050, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20074 (h2 : 20074 > 2) (h16 : 20074 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20074 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 54, 20018, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20075 (h2 : 20075 > 2) (h16 : 20075 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20075 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 78, 19996, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20076 (h2 : 20076 > 2) (h16 : 20076 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20076 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 68, 20006, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20077 (h2 : 20077 > 2) (h16 : 20077 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20077 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 150, 19926, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20078 (h2 : 20078 > 2) (h16 : 20078 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20078 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 660, 19416, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20079 (h2 : 20079 > 2) (h16 : 20079 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20079 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 226, 19852, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20080 (h2 : 20080 > 2) (h16 : 20080 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20080 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 20076, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20081 (h2 : 20081 > 2) (h16 : 20081 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20081 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 60, 20020, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20082 (h2 : 20082 > 2) (h16 : 20082 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20082 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 200, 19880, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20083 (h2 : 20083 > 2) (h16 : 20083 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20083 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 12, 20070, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20084 (h2 : 20084 > 2) (h16 : 20084 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20084 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 78, 20004, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20085 (h2 : 20085 > 2) (h16 : 20085 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20085 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 88, 19996, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20086 (h2 : 20086 > 2) (h16 : 20086 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20086 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 120, 19964, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20087 (h2 : 20087 > 2) (h16 : 20087 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20087 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 40, 20046, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20088 (h2 : 20088 > 2) (h16 : 20088 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20088 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 20084, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20089 (h2 : 20089 > 2) (h16 : 20089 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20089 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 42, 20046, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20090 (h2 : 20090 > 2) (h16 : 20090 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20090 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 20088, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20091 (h2 : 20091 > 2) (h16 : 20091 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20091 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 2, 20088, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20092 (h2 : 20092 > 2) (h16 : 20092 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20092 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 20088, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20093 (h2 : 20093 > 2) (h16 : 20093 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20093 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 240, 19852, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20094 (h2 : 20094 > 2) (h16 : 20094 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20094 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 86, 20006, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20095 (h2 : 20095 > 2) (h16 : 20095 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20095 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 228, 19866, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20096 (h2 : 20096 > 2) (h16 : 20096 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20096 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 90, 20004, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20097 (h2 : 20097 > 2) (h16 : 20097 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20097 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 640, 19456, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20098 (h2 : 20098 > 2) (h16 : 20098 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20098 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 20094, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20099 (h2 : 20099 > 2) (h16 : 20099 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20099 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 10, 20088, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20100 (h2 : 20100 > 2) (h16 : 20100 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20100 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 20096, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20101 (h2 : 20101 > 2) (h16 : 20101 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20101 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 72, 20028, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20102 (h2 : 20102 > 2) (h16 : 20102 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20102 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 20100, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20103 (h2 : 20103 > 2) (h16 : 20103 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20103 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 82, 20020, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20104 (h2 : 20104 > 2) (h16 : 20104 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20104 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 6, 20096, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20105 (h2 : 20105 > 2) (h16 : 20105 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20105 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 58, 20046, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20106 (h2 : 20106 > 2) (h16 : 20106 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20106 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 224, 19880, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20107 (h2 : 20107 > 2) (h16 : 20107 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20107 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 36, 20070, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20108 (h2 : 20108 > 2) (h16 : 20108 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20108 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 20106, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20109 (h2 : 20109 > 2) (h16 : 20109 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20109 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 2, 20106, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20110 (h2 : 20110 > 2) (h16 : 20110 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20110 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 20106, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20111 (h2 : 20111 > 2) (h16 : 20111 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20111 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 22, 20088, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20112 (h2 : 20112 > 2) (h16 : 20112 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20112 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 350, 19760, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20113 (h2 : 20113 > 2) (h16 : 20113 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20113 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 690, 19422, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20114 (h2 : 20114 > 2) (h16 : 20114 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20114 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 20112, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20115 (h2 : 20115 > 2) (h16 : 20115 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20115 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 196, 19918, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20116 (h2 : 20116 > 2) (h16 : 20116 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20116 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 26, 20088, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20117 (h2 : 20117 > 2) (h16 : 20117 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20117 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 4, 20112, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20118 (h2 : 20118 > 2) (h16 : 20118 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20118 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 20116, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20119 (h2 : 20119 > 2) (h16 : 20119 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20119 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 192, 19926, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20120 (h2 : 20120 > 2) (h16 : 20120 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20120 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 1344, 18774, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20121 (h2 : 20121 > 2) (h16 : 20121 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20121 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 100, 20020, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20122 (h2 : 20122 > 2) (h16 : 20122 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20122 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 20118, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20123 (h2 : 20123 > 2) (h16 : 20123 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20123 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 10, 20112, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20124 (h2 : 20124 > 2) (h16 : 20124 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20124 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 20122, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20125 (h2 : 20125 > 2) (h16 : 20125 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20125 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 18, 20106, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20126 (h2 : 20126 > 2) (h16 : 20126 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20126 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 6, 20118, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20127 (h2 : 20127 > 2) (h16 : 20127 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20127 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 4, 20122, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20128 (h2 : 20128 > 2) (h16 : 20128 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20128 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 6, 20120, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20129 (h2 : 20129 > 2) (h16 : 20129 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20129 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 12, 20116, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20130 (h2 : 20130 > 2) (h16 : 20130 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20130 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 20128, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20131 (h2 : 20131 > 2) (h16 : 20131 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20131 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 102, 20028, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20132 (h2 : 20132 > 2) (h16 : 20132 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20132 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 510, 19620, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20133 (h2 : 20133 > 2) (h16 : 20133 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20133 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 4, 20128, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20134 (h2 : 20134 > 2) (h16 : 20134 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20134 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 14, 20118, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20135 (h2 : 20135 > 2) (h16 : 20135 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20135 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 316, 19818, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20136 (h2 : 20136 > 2) (h16 : 20136 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20136 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 8, 20126, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20137 (h2 : 20137 > 2) (h16 : 20137 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20137 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 36, 20100, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20138 (h2 : 20138 > 2) (h16 : 20138 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20138 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 186, 19950, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20139 (h2 : 20139 > 2) (h16 : 20139 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20139 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 10, 20128, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20140 (h2 : 20140 > 2) (h16 : 20140 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20140 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 18, 20120, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20141 (h2 : 20141 > 2) (h16 : 20141 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20141 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 12, 20128, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20142 (h2 : 20142 > 2) (h16 : 20142 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20142 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 2, 20138, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20143 (h2 : 20143 > 2) (h16 : 20143 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20143 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 42, 20100, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20144 (h2 : 20144 > 2) (h16 : 20144 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20144 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 20142, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20145 (h2 : 20145 > 2) (h16 : 20145 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20145 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 28, 20116, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20146 (h2 : 20146 > 2) (h16 : 20146 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20146 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨2, 6, 20138, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20147 (h2 : 20147 > 2) (h16 : 20147 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20147 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 46, 20100, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20148 (h2 : 20148 > 2) (h16 : 20148 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20148 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 20146, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20149 (h2 : 20149 > 2) (h16 : 20149 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20149 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 42, 20106, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20150 (h2 : 20150 > 2) (h16 : 20150 ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = 20150 ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime :=
  ⟨1, 1, 20148, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_20001_20020 (n : ℕ) (hlo : 20001 ≤ n) (hhi : n ≤ 20020) (h2p : n > 2) (h16p : n ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime := by
  interval_cases n
  · exact exists_20001 h2p h16p
  · exact exists_20002 h2p h16p
  · exact exists_20003 h2p h16p
  · exact exists_20004 h2p h16p
  · exact exists_20005 h2p h16p
  · exact exists_20006 h2p h16p
  · exact exists_20007 h2p h16p
  · exact exists_20008 h2p h16p
  · exact exists_20009 h2p h16p
  · exact exists_20010 h2p h16p
  · exact exists_20011 h2p h16p
  · exact exists_20012 h2p h16p
  · exact exists_20013 h2p h16p
  · exact exists_20014 h2p h16p
  · exact exists_20015 h2p h16p
  · exact exists_20016 h2p h16p
  · exact exists_20017 h2p h16p
  · exact exists_20018 h2p h16p
  · exact exists_20019 h2p h16p
  · exact exists_20020 h2p h16p
private theorem exists_block_20021_20040 (n : ℕ) (hlo : 20021 ≤ n) (hhi : n ≤ 20040) (h2p : n > 2) (h16p : n ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime := by
  interval_cases n
  · exact exists_20021 h2p h16p
  · exact exists_20022 h2p h16p
  · exact exists_20023 h2p h16p
  · exact exists_20024 h2p h16p
  · exact exists_20025 h2p h16p
  · exact exists_20026 h2p h16p
  · exact exists_20027 h2p h16p
  · exact exists_20028 h2p h16p
  · exact exists_20029 h2p h16p
  · exact exists_20030 h2p h16p
  · exact exists_20031 h2p h16p
  · exact exists_20032 h2p h16p
  · exact exists_20033 h2p h16p
  · exact exists_20034 h2p h16p
  · exact exists_20035 h2p h16p
  · exact exists_20036 h2p h16p
  · exact exists_20037 h2p h16p
  · exact exists_20038 h2p h16p
  · exact exists_20039 h2p h16p
  · exact exists_20040 h2p h16p
private theorem exists_block_20041_20060 (n : ℕ) (hlo : 20041 ≤ n) (hhi : n ≤ 20060) (h2p : n > 2) (h16p : n ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime := by
  interval_cases n
  · exact exists_20041 h2p h16p
  · exact exists_20042 h2p h16p
  · exact exists_20043 h2p h16p
  · exact exists_20044 h2p h16p
  · exact exists_20045 h2p h16p
  · exact exists_20046 h2p h16p
  · exact exists_20047 h2p h16p
  · exact exists_20048 h2p h16p
  · exact exists_20049 h2p h16p
  · exact exists_20050 h2p h16p
  · exact exists_20051 h2p h16p
  · exact exists_20052 h2p h16p
  · exact exists_20053 h2p h16p
  · exact exists_20054 h2p h16p
  · exact exists_20055 h2p h16p
  · exact exists_20056 h2p h16p
  · exact exists_20057 h2p h16p
  · exact exists_20058 h2p h16p
  · exact exists_20059 h2p h16p
  · exact exists_20060 h2p h16p
private theorem exists_block_20061_20080 (n : ℕ) (hlo : 20061 ≤ n) (hhi : n ≤ 20080) (h2p : n > 2) (h16p : n ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime := by
  interval_cases n
  · exact exists_20061 h2p h16p
  · exact exists_20062 h2p h16p
  · exact exists_20063 h2p h16p
  · exact exists_20064 h2p h16p
  · exact exists_20065 h2p h16p
  · exact exists_20066 h2p h16p
  · exact exists_20067 h2p h16p
  · exact exists_20068 h2p h16p
  · exact exists_20069 h2p h16p
  · exact exists_20070 h2p h16p
  · exact exists_20071 h2p h16p
  · exact exists_20072 h2p h16p
  · exact exists_20073 h2p h16p
  · exact exists_20074 h2p h16p
  · exact exists_20075 h2p h16p
  · exact exists_20076 h2p h16p
  · exact exists_20077 h2p h16p
  · exact exists_20078 h2p h16p
  · exact exists_20079 h2p h16p
  · exact exists_20080 h2p h16p
private theorem exists_block_20081_20100 (n : ℕ) (hlo : 20081 ≤ n) (hhi : n ≤ 20100) (h2p : n > 2) (h16p : n ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime := by
  interval_cases n
  · exact exists_20081 h2p h16p
  · exact exists_20082 h2p h16p
  · exact exists_20083 h2p h16p
  · exact exists_20084 h2p h16p
  · exact exists_20085 h2p h16p
  · exact exists_20086 h2p h16p
  · exact exists_20087 h2p h16p
  · exact exists_20088 h2p h16p
  · exact exists_20089 h2p h16p
  · exact exists_20090 h2p h16p
  · exact exists_20091 h2p h16p
  · exact exists_20092 h2p h16p
  · exact exists_20093 h2p h16p
  · exact exists_20094 h2p h16p
  · exact exists_20095 h2p h16p
  · exact exists_20096 h2p h16p
  · exact exists_20097 h2p h16p
  · exact exists_20098 h2p h16p
  · exact exists_20099 h2p h16p
  · exact exists_20100 h2p h16p
private theorem exists_block_20101_20120 (n : ℕ) (hlo : 20101 ≤ n) (hhi : n ≤ 20120) (h2p : n > 2) (h16p : n ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime := by
  interval_cases n
  · exact exists_20101 h2p h16p
  · exact exists_20102 h2p h16p
  · exact exists_20103 h2p h16p
  · exact exists_20104 h2p h16p
  · exact exists_20105 h2p h16p
  · exact exists_20106 h2p h16p
  · exact exists_20107 h2p h16p
  · exact exists_20108 h2p h16p
  · exact exists_20109 h2p h16p
  · exact exists_20110 h2p h16p
  · exact exists_20111 h2p h16p
  · exact exists_20112 h2p h16p
  · exact exists_20113 h2p h16p
  · exact exists_20114 h2p h16p
  · exact exists_20115 h2p h16p
  · exact exists_20116 h2p h16p
  · exact exists_20117 h2p h16p
  · exact exists_20118 h2p h16p
  · exact exists_20119 h2p h16p
  · exact exists_20120 h2p h16p
private theorem exists_block_20121_20140 (n : ℕ) (hlo : 20121 ≤ n) (hhi : n ≤ 20140) (h2p : n > 2) (h16p : n ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime := by
  interval_cases n
  · exact exists_20121 h2p h16p
  · exact exists_20122 h2p h16p
  · exact exists_20123 h2p h16p
  · exact exists_20124 h2p h16p
  · exact exists_20125 h2p h16p
  · exact exists_20126 h2p h16p
  · exact exists_20127 h2p h16p
  · exact exists_20128 h2p h16p
  · exact exists_20129 h2p h16p
  · exact exists_20130 h2p h16p
  · exact exists_20131 h2p h16p
  · exact exists_20132 h2p h16p
  · exact exists_20133 h2p h16p
  · exact exists_20134 h2p h16p
  · exact exists_20135 h2p h16p
  · exact exists_20136 h2p h16p
  · exact exists_20137 h2p h16p
  · exact exists_20138 h2p h16p
  · exact exists_20139 h2p h16p
  · exact exists_20140 h2p h16p
private theorem exists_block_20141_20150 (n : ℕ) (hlo : 20141 ≤ n) (hhi : n ≤ 20150) (h2p : n > 2) (h16p : n ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime := by
  interval_cases n
  · exact exists_20141 h2p h16p
  · exact exists_20142 h2p h16p
  · exact exists_20143 h2p h16p
  · exact exists_20144 h2p h16p
  · exact exists_20145 h2p h16p
  · exact exists_20146 h2p h16p
  · exact exists_20147 h2p h16p
  · exact exists_20148 h2p h16p
  · exact exists_20149 h2p h16p
  · exact exists_20150 h2p h16p

private theorem exists_of_range (n : ℕ) (hn : 20000 < n) (hN : n ≤ 20150) (h2p : n > 2) (h16p : n ≠ 16) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime := by
  rcases Nat.lt_or_ge n 20021 with h20021 | h20021
  · exact exists_block_20001_20020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h20021) h2p h16p
  rcases Nat.lt_or_ge n 20041 with h20041 | h20041
  · exact exists_block_20021_20040 n h20021 (Nat.lt_succ_iff.mp h20041) h2p h16p
  rcases Nat.lt_or_ge n 20061 with h20061 | h20061
  · exact exists_block_20041_20060 n h20041 (Nat.lt_succ_iff.mp h20061) h2p h16p
  rcases Nat.lt_or_ge n 20081 with h20081 | h20081
  · exact exists_block_20061_20080 n h20061 (Nat.lt_succ_iff.mp h20081) h2p h16p
  rcases Nat.lt_or_ge n 20101 with h20101 | h20101
  · exact exists_block_20081_20100 n h20081 (Nat.lt_succ_iff.mp h20101) h2p h16p
  rcases Nat.lt_or_ge n 20121 with h20121 | h20121
  · exact exists_block_20101_20120 n h20101 (Nat.lt_succ_iff.mp h20121) h2p h16p
  rcases Nat.lt_or_ge n 20141 with h20141 | h20141
  · exact exists_block_20121_20140 n h20121 (Nat.lt_succ_iff.mp h20141) h2p h16p
  exact exists_block_20141_20150 n h20141 hN h2p h16p

def H1 : Prop :=
  ∀ n : ℕ, 20000 < n → n ≤ 20150 → n > 2 → n ≠ 16 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 20150 < n → n > 2 → n ≠ 16 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧ (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN h2p h16p
  exact exists_of_range n hn hN h2p h16p

theorem main : H1 → H2 → OMA.R_OeisA229969_conjecture_5b_R3.H2 := by
  intro h1 h2 n h2p h16p hn
  rcases Nat.lt_or_ge 20150 n with h | h
  · exact h2 n h h2p h16p
  · exact h1 n hn h h2p h16p

end OMA.R_OeisA229969_conjecture_5b_R3_H2_R1
