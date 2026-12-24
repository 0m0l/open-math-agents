import OMAReductions.R_oeis_a018890_R1
import Mathlib

/-
  Every n with 20000 < n ≤ 20150 satisfies the leftover claim H2 of oeis-a018890.R1, by explicit witnesses.
  The leftover is every n > 20150.
-/

namespace OMA.R_oeis_a018890_R1_H2_R1

open OMA.S_oeis_a018890
private theorem exists_20001 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20001 :=
  ⟨[1, 10, 15, 25], by decide, by decide, by decide⟩
private theorem exists_20002 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20002 :=
  ⟨[1, 1, 10, 15, 25], by decide, by decide, by decide⟩
private theorem exists_20003 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20003 :=
  ⟨[1, 1, 1, 10, 15, 25], by decide, by decide, by decide⟩
private theorem exists_20004 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20004 :=
  ⟨[14, 14, 14, 17, 19], by decide, by decide, by decide⟩
private theorem exists_20005 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20005 :=
  ⟨[14, 20, 21], by decide, by decide, by decide⟩
private theorem exists_20006 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20006 :=
  ⟨[17, 18, 21], by decide, by decide, by decide⟩
private theorem exists_20007 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20007 :=
  ⟨[1, 17, 18, 21], by decide, by decide, by decide⟩
private theorem exists_20008 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20008 :=
  ⟨[2, 10, 15, 25], by decide, by decide, by decide⟩
private theorem exists_20009 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20009 :=
  ⟨[1, 2, 10, 15, 25], by decide, by decide, by decide⟩
private theorem exists_20010 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20010 :=
  ⟨[4, 12, 13, 13, 24], by decide, by decide, by decide⟩
private theorem exists_20011 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20011 :=
  ⟨[13, 16, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20012 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20012 :=
  ⟨[1, 13, 16, 19, 19], by decide, by decide, by decide⟩
private theorem exists_20013 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20013 :=
  ⟨[2, 14, 20, 21], by decide, by decide, by decide⟩
private theorem exists_20014 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20014 :=
  ⟨[2, 17, 18, 21], by decide, by decide, by decide⟩
private theorem exists_20015 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20015 :=
  ⟨[11, 11, 12, 25], by decide, by decide, by decide⟩
private theorem exists_20016 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20016 :=
  ⟨[3, 6, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20017 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20017 :=
  ⟨[1, 3, 6, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20018 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20018 :=
  ⟨[3, 7, 10, 20, 22], by decide, by decide, by decide⟩
private theorem exists_20019 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20019 :=
  ⟨[13, 13, 25], by decide, by decide, by decide⟩
private theorem exists_20020 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20020 :=
  ⟨[1, 13, 13, 25], by decide, by decide, by decide⟩
private theorem exists_20021 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20021 :=
  ⟨[1, 1, 13, 13, 25], by decide, by decide, by decide⟩
private theorem exists_20022 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20022 :=
  ⟨[2, 2, 17, 18, 21], by decide, by decide, by decide⟩
private theorem exists_20023 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20023 :=
  ⟨[5, 5, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20024 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20024 :=
  ⟨[5, 6, 27], by decide, by decide, by decide⟩
private theorem exists_20025 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20025 :=
  ⟨[1, 5, 6, 27], by decide, by decide, by decide⟩
private theorem exists_20026 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20026 :=
  ⟨[7, 27], by decide, by decide, by decide⟩
private theorem exists_20027 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20027 :=
  ⟨[1, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20028 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20028 :=
  ⟨[1, 1, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20029 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20029 :=
  ⟨[1, 1, 1, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20030 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20030 :=
  ⟨[1, 1, 1, 1, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20031 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20031 :=
  ⟨[2, 5, 5, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20032 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20032 :=
  ⟨[2, 5, 6, 27], by decide, by decide, by decide⟩
private theorem exists_20033 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20033 :=
  ⟨[9, 12, 26], by decide, by decide, by decide⟩
private theorem exists_20034 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20034 :=
  ⟨[2, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20035 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20035 :=
  ⟨[1, 2, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20036 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20036 :=
  ⟨[1, 1, 2, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20037 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20037 :=
  ⟨[4, 4, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20038 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20038 :=
  ⟨[1, 4, 4, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20039 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20039 :=
  ⟨[1, 1, 4, 4, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20040 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20040 :=
  ⟨[6, 14, 17, 23], by decide, by decide, by decide⟩
private theorem exists_20041 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20041 :=
  ⟨[2, 9, 12, 26], by decide, by decide, by decide⟩
private theorem exists_20042 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20042 :=
  ⟨[2, 2, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20043 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20043 :=
  ⟨[4, 11, 20, 22], by decide, by decide, by decide⟩
private theorem exists_20044 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20044 :=
  ⟨[1, 4, 11, 20, 22], by decide, by decide, by decide⟩
private theorem exists_20045 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20045 :=
  ⟨[12, 13, 19, 21], by decide, by decide, by decide⟩
private theorem exists_20046 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20046 :=
  ⟨[3, 13, 13, 25], by decide, by decide, by decide⟩
private theorem exists_20047 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20047 :=
  ⟨[7, 13, 19, 22], by decide, by decide, by decide⟩
private theorem exists_20048 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20048 :=
  ⟨[1, 7, 13, 19, 22], by decide, by decide, by decide⟩
private theorem exists_20049 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20049 :=
  ⟨[2, 2, 9, 12, 26], by decide, by decide, by decide⟩
private theorem exists_20050 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20050 :=
  ⟨[8, 8, 19, 23], by decide, by decide, by decide⟩
private theorem exists_20051 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20051 :=
  ⟨[3, 5, 6, 27], by decide, by decide, by decide⟩
private theorem exists_20052 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20052 :=
  ⟨[1, 3, 5, 6, 27], by decide, by decide, by decide⟩
private theorem exists_20053 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20053 :=
  ⟨[3, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20054 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20054 :=
  ⟨[1, 3, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20055 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20055 :=
  ⟨[1, 1, 3, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20056 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20056 :=
  ⟨[5, 8, 8, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20057 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20057 :=
  ⟨[1, 5, 8, 8, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20058 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20058 :=
  ⟨[5, 5, 5, 27], by decide, by decide, by decide⟩
private theorem exists_20059 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20059 :=
  ⟨[9, 11, 18, 23], by decide, by decide, by decide⟩
private theorem exists_20060 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20060 :=
  ⟨[3, 9, 12, 26], by decide, by decide, by decide⟩
private theorem exists_20061 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20061 :=
  ⟨[2, 3, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20062 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20062 :=
  ⟨[5, 6, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20063 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20063 :=
  ⟨[4, 7, 18, 24], by decide, by decide, by decide⟩
private theorem exists_20064 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20064 :=
  ⟨[7, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20065 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20065 :=
  ⟨[1, 7, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20066 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20066 :=
  ⟨[1, 1, 7, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20067 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20067 :=
  ⟨[2, 9, 11, 18, 23], by decide, by decide, by decide⟩
private theorem exists_20068 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20068 :=
  ⟨[11, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20069 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20069 :=
  ⟨[1, 11, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20070 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20070 :=
  ⟨[4, 17, 18, 21], by decide, by decide, by decide⟩
private theorem exists_20071 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20071 :=
  ⟨[6, 15, 18, 22], by decide, by decide, by decide⟩
private theorem exists_20072 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20072 :=
  ⟨[2, 7, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20073 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20073 :=
  ⟨[1, 2, 7, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20074 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20074 :=
  ⟨[3, 7, 13, 19, 22], by decide, by decide, by decide⟩
private theorem exists_20075 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20075 :=
  ⟨[11, 14, 20, 20], by decide, by decide, by decide⟩
private theorem exists_20076 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20076 :=
  ⟨[2, 11, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20077 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20077 :=
  ⟨[1, 2, 11, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20078 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20078 :=
  ⟨[2, 4, 17, 18, 21], by decide, by decide, by decide⟩
private theorem exists_20079 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20079 :=
  ⟨[2, 6, 15, 18, 22], by decide, by decide, by decide⟩
private theorem exists_20080 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20080 :=
  ⟨[3, 3, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20081 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20081 :=
  ⟨[10, 12, 12, 25], by decide, by decide, by decide⟩
private theorem exists_20082 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20082 :=
  ⟨[1, 10, 12, 12, 25], by decide, by decide, by decide⟩
private theorem exists_20083 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20083 :=
  ⟨[4, 13, 13, 25], by decide, by decide, by decide⟩
private theorem exists_20084 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20084 :=
  ⟨[1, 4, 13, 13, 25], by decide, by decide, by decide⟩
private theorem exists_20085 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20085 :=
  ⟨[3, 5, 5, 5, 27], by decide, by decide, by decide⟩
private theorem exists_20086 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20086 :=
  ⟨[3, 9, 11, 18, 23], by decide, by decide, by decide⟩
private theorem exists_20087 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20087 :=
  ⟨[10, 17, 17, 21], by decide, by decide, by decide⟩
private theorem exists_20088 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20088 :=
  ⟨[4, 5, 6, 27], by decide, by decide, by decide⟩
private theorem exists_20089 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20089 :=
  ⟨[1, 4, 5, 6, 27], by decide, by decide, by decide⟩
private theorem exists_20090 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20090 :=
  ⟨[4, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20091 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20091 :=
  ⟨[1, 4, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20092 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20092 :=
  ⟨[1, 1, 4, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20093 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20093 :=
  ⟨[1, 1, 1, 4, 7, 27], by decide, by decide, by decide⟩
private theorem exists_20094 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20094 :=
  ⟨[2, 3, 9, 11, 18, 23], by decide, by decide, by decide⟩
private theorem exists_20095 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20095 :=
  ⟨[3, 11, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20096 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20096 :=
  ⟨[16, 20, 20], by decide, by decide, by decide⟩
private theorem exists_20097 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20097 :=
  ⟨[12, 14, 25], by decide, by decide, by decide⟩
private theorem exists_20098 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20098 :=
  ⟨[1, 12, 14, 25], by decide, by decide, by decide⟩
private theorem exists_20099 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20099 :=
  ⟨[1, 1, 12, 14, 25], by decide, by decide, by decide⟩
private theorem exists_20100 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20100 :=
  ⟨[1, 1, 1, 12, 14, 25], by decide, by decide, by decide⟩
private theorem exists_20101 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20101 :=
  ⟨[4, 4, 4, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20102 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20102 :=
  ⟨[3, 11, 14, 20, 20], by decide, by decide, by decide⟩
private theorem exists_20103 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20103 :=
  ⟨[2, 3, 11, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20104 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20104 :=
  ⟨[2, 16, 20, 20], by decide, by decide, by decide⟩
private theorem exists_20105 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20105 :=
  ⟨[2, 12, 14, 25], by decide, by decide, by decide⟩
private theorem exists_20106 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20106 :=
  ⟨[9, 9, 20, 22], by decide, by decide, by decide⟩
private theorem exists_20107 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20107 :=
  ⟨[15, 15, 16, 21], by decide, by decide, by decide⟩
private theorem exists_20108 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20108 :=
  ⟨[1, 15, 15, 16, 21], by decide, by decide, by decide⟩
private theorem exists_20109 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20109 :=
  ⟨[4, 12, 13, 19, 21], by decide, by decide, by decide⟩
private theorem exists_20110 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20110 :=
  ⟨[3, 4, 13, 13, 25], by decide, by decide, by decide⟩
private theorem exists_20111 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20111 :=
  ⟨[4, 7, 13, 19, 22], by decide, by decide, by decide⟩
private theorem exists_20112 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20112 :=
  ⟨[2, 2, 16, 20, 20], by decide, by decide, by decide⟩
private theorem exists_20113 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20113 :=
  ⟨[2, 2, 12, 14, 25], by decide, by decide, by decide⟩
private theorem exists_20114 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20114 :=
  ⟨[5, 6, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20115 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20115 :=
  ⟨[6, 6, 27], by decide, by decide, by decide⟩
private theorem exists_20116 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20116 :=
  ⟨[7, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20117 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20117 :=
  ⟨[13, 16, 24], by decide, by decide, by decide⟩
private theorem exists_20118 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20118 :=
  ⟨[1, 13, 16, 24], by decide, by decide, by decide⟩
private theorem exists_20119 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20119 :=
  ⟨[1, 1, 13, 16, 24], by decide, by decide, by decide⟩
private theorem exists_20120 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20120 :=
  ⟨[1, 1, 1, 13, 16, 24], by decide, by decide, by decide⟩
private theorem exists_20121 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20121 :=
  ⟨[2, 2, 2, 12, 14, 25], by decide, by decide, by decide⟩
private theorem exists_20122 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20122 :=
  ⟨[2, 5, 6, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20123 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20123 :=
  ⟨[2, 6, 6, 27], by decide, by decide, by decide⟩
private theorem exists_20124 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20124 :=
  ⟨[2, 7, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20125 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20125 :=
  ⟨[6, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20126 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20126 :=
  ⟨[1, 6, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20127 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20127 :=
  ⟨[1, 1, 6, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20128 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20128 :=
  ⟨[4, 7, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20129 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20129 :=
  ⟨[1, 4, 7, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20130 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20130 :=
  ⟨[5, 14, 20, 21], by decide, by decide, by decide⟩
private theorem exists_20131 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20131 :=
  ⟨[5, 17, 18, 21], by decide, by decide, by decide⟩
private theorem exists_20132 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20132 :=
  ⟨[4, 11, 17, 24], by decide, by decide, by decide⟩
private theorem exists_20133 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20133 :=
  ⟨[2, 6, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20134 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20134 :=
  ⟨[1, 2, 6, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20135 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20135 :=
  ⟨[4, 6, 15, 18, 22], by decide, by decide, by decide⟩
private theorem exists_20136 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20136 :=
  ⟨[2, 4, 7, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20137 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20137 :=
  ⟨[1, 2, 4, 7, 16, 25], by decide, by decide, by decide⟩
private theorem exists_20138 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20138 :=
  ⟨[2, 5, 14, 20, 21], by decide, by decide, by decide⟩
private theorem exists_20139 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20139 :=
  ⟨[11, 12, 17, 23], by decide, by decide, by decide⟩
private theorem exists_20140 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20140 :=
  ⟨[1, 11, 12, 17, 23], by decide, by decide, by decide⟩
private theorem exists_20141 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20141 :=
  ⟨[2, 2, 6, 21, 22], by decide, by decide, by decide⟩
private theorem exists_20142 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20142 :=
  ⟨[3, 6, 6, 27], by decide, by decide, by decide⟩
private theorem exists_20143 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20143 :=
  ⟨[3, 7, 13, 26], by decide, by decide, by decide⟩
private theorem exists_20144 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20144 :=
  ⟨[3, 13, 16, 24], by decide, by decide, by decide⟩
private theorem exists_20145 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20145 :=
  ⟨[1, 3, 13, 16, 24], by decide, by decide, by decide⟩
private theorem exists_20146 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20146 :=
  ⟨[1, 1, 3, 13, 16, 24], by decide, by decide, by decide⟩
private theorem exists_20147 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20147 :=
  ⟨[2, 11, 12, 17, 23], by decide, by decide, by decide⟩
private theorem exists_20148 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20148 :=
  ⟨[8, 9, 11, 26], by decide, by decide, by decide⟩
private theorem exists_20149 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20149 :=
  ⟨[5, 5, 6, 27], by decide, by decide, by decide⟩
private theorem exists_20150 :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = 20150 :=
  ⟨[8, 15, 16, 23], by decide, by decide, by decide⟩
private theorem exists_block_20001_20020 (n : ℕ) (hlo : 20001 ≤ n) (hhi : n ≤ 20020) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20001
  · exact exists_20002
  · exact exists_20003
  · exact exists_20004
  · exact exists_20005
  · exact exists_20006
  · exact exists_20007
  · exact exists_20008
  · exact exists_20009
  · exact exists_20010
  · exact exists_20011
  · exact exists_20012
  · exact exists_20013
  · exact exists_20014
  · exact exists_20015
  · exact exists_20016
  · exact exists_20017
  · exact exists_20018
  · exact exists_20019
  · exact exists_20020
private theorem exists_block_20021_20040 (n : ℕ) (hlo : 20021 ≤ n) (hhi : n ≤ 20040) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20021
  · exact exists_20022
  · exact exists_20023
  · exact exists_20024
  · exact exists_20025
  · exact exists_20026
  · exact exists_20027
  · exact exists_20028
  · exact exists_20029
  · exact exists_20030
  · exact exists_20031
  · exact exists_20032
  · exact exists_20033
  · exact exists_20034
  · exact exists_20035
  · exact exists_20036
  · exact exists_20037
  · exact exists_20038
  · exact exists_20039
  · exact exists_20040
private theorem exists_block_20041_20060 (n : ℕ) (hlo : 20041 ≤ n) (hhi : n ≤ 20060) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20041
  · exact exists_20042
  · exact exists_20043
  · exact exists_20044
  · exact exists_20045
  · exact exists_20046
  · exact exists_20047
  · exact exists_20048
  · exact exists_20049
  · exact exists_20050
  · exact exists_20051
  · exact exists_20052
  · exact exists_20053
  · exact exists_20054
  · exact exists_20055
  · exact exists_20056
  · exact exists_20057
  · exact exists_20058
  · exact exists_20059
  · exact exists_20060
private theorem exists_block_20061_20080 (n : ℕ) (hlo : 20061 ≤ n) (hhi : n ≤ 20080) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20061
  · exact exists_20062
  · exact exists_20063
  · exact exists_20064
  · exact exists_20065
  · exact exists_20066
  · exact exists_20067
  · exact exists_20068
  · exact exists_20069
  · exact exists_20070
  · exact exists_20071
  · exact exists_20072
  · exact exists_20073
  · exact exists_20074
  · exact exists_20075
  · exact exists_20076
  · exact exists_20077
  · exact exists_20078
  · exact exists_20079
  · exact exists_20080
private theorem exists_block_20081_20100 (n : ℕ) (hlo : 20081 ≤ n) (hhi : n ≤ 20100) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20081
  · exact exists_20082
  · exact exists_20083
  · exact exists_20084
  · exact exists_20085
  · exact exists_20086
  · exact exists_20087
  · exact exists_20088
  · exact exists_20089
  · exact exists_20090
  · exact exists_20091
  · exact exists_20092
  · exact exists_20093
  · exact exists_20094
  · exact exists_20095
  · exact exists_20096
  · exact exists_20097
  · exact exists_20098
  · exact exists_20099
  · exact exists_20100
private theorem exists_block_20101_20120 (n : ℕ) (hlo : 20101 ≤ n) (hhi : n ≤ 20120) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20101
  · exact exists_20102
  · exact exists_20103
  · exact exists_20104
  · exact exists_20105
  · exact exists_20106
  · exact exists_20107
  · exact exists_20108
  · exact exists_20109
  · exact exists_20110
  · exact exists_20111
  · exact exists_20112
  · exact exists_20113
  · exact exists_20114
  · exact exists_20115
  · exact exists_20116
  · exact exists_20117
  · exact exists_20118
  · exact exists_20119
  · exact exists_20120
private theorem exists_block_20121_20140 (n : ℕ) (hlo : 20121 ≤ n) (hhi : n ≤ 20140) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20121
  · exact exists_20122
  · exact exists_20123
  · exact exists_20124
  · exact exists_20125
  · exact exists_20126
  · exact exists_20127
  · exact exists_20128
  · exact exists_20129
  · exact exists_20130
  · exact exists_20131
  · exact exists_20132
  · exact exists_20133
  · exact exists_20134
  · exact exists_20135
  · exact exists_20136
  · exact exists_20137
  · exact exists_20138
  · exact exists_20139
  · exact exists_20140
private theorem exists_block_20141_20150 (n : ℕ) (hlo : 20141 ≤ n) (hhi : n ≤ 20150) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  interval_cases n
  · exact exists_20141
  · exact exists_20142
  · exact exists_20143
  · exact exists_20144
  · exact exists_20145
  · exact exists_20146
  · exact exists_20147
  · exact exists_20148
  · exact exists_20149
  · exact exists_20150

private theorem exists_of_range (n : ℕ) (hn : 20000 < n) (hN : n ≤ 20150) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  rcases Nat.lt_or_ge n 20021 with h20021 | h20021
  · exact exists_block_20001_20020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h20021)
  rcases Nat.lt_or_ge n 20041 with h20041 | h20041
  · exact exists_block_20021_20040 n h20021 (Nat.lt_succ_iff.mp h20041)
  rcases Nat.lt_or_ge n 20061 with h20061 | h20061
  · exact exists_block_20041_20060 n h20041 (Nat.lt_succ_iff.mp h20061)
  rcases Nat.lt_or_ge n 20081 with h20081 | h20081
  · exact exists_block_20061_20080 n h20061 (Nat.lt_succ_iff.mp h20081)
  rcases Nat.lt_or_ge n 20101 with h20101 | h20101
  · exact exists_block_20081_20100 n h20081 (Nat.lt_succ_iff.mp h20101)
  rcases Nat.lt_or_ge n 20121 with h20121 | h20121
  · exact exists_block_20101_20120 n h20101 (Nat.lt_succ_iff.mp h20121)
  rcases Nat.lt_or_ge n 20141 with h20141 | h20141
  · exact exists_block_20121_20140 n h20121 (Nat.lt_succ_iff.mp h20141)
  exact exists_block_20141_20150 n h20141 hN

def H1 : Prop :=
  ∀ n : ℕ, 20000 < n → n ≤ 20150 →
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n

def H2 : Prop :=
  ∀ n : ℕ, 20150 < n →
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a018890_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 20150 n with h | h
  · exact h2 n h
  · exact h1 n hn h

end OMA.R_oeis_a018890_R1_H2_R1
