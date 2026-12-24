import OMAReductions.R_oeis_a159704_R1_H2_R1
import Mathlib

/-
  Every admissible m with 20001 ≤ m ≤ 20200 satisfies A159704.
  The leftover is every admissible m > 20200.
-/

namespace OMA.R_oeis_a159704_R1_H2_R1_H2_R1

private theorem exists_20001 (h3 : 20001 % 3 = 1) (h5 : (2 * 20001) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20001 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20002 (h3 : 20002 % 3 = 1) (h5 : (2 * 20002) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20002 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20003 (h3 : 20003 % 3 = 1) (h5 : (2 * 20003) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20003 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20004 (h3 : 20004 % 3 = 1) (h5 : (2 * 20004) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20004 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20005 (_ : 20005 % 3 = 1) (_ : (2 * 20005) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20005 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨127, 39883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20006 (h3 : 20006 % 3 = 1) (h5 : (2 * 20006) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20006 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20007 (h3 : 20007 % 3 = 1) (h5 : (2 * 20007) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20007 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20008 (_ : 20008 % 3 = 1) (_ : (2 * 20008) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20008 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨37, 39979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20009 (h3 : 20009 % 3 = 1) (h5 : (2 * 20009) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20009 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20010 (h3 : 20010 % 3 = 1) (h5 : (2 * 20010) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20010 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20011 (_ : 20011 % 3 = 1) (_ : (2 * 20011) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20011 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨43, 39979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20012 (h3 : 20012 % 3 = 1) (h5 : (2 * 20012) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20012 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20013 (h3 : 20013 % 3 = 1) (h5 : (2 * 20013) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20013 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20014 (h3 : 20014 % 3 = 1) (h5 : (2 * 20014) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20014 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20015 (h3 : 20015 % 3 = 1) (h5 : (2 * 20015) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20015 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20016 (h3 : 20016 % 3 = 1) (h5 : (2 * 20016) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20016 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20017 (h3 : 20017 % 3 = 1) (h5 : (2 * 20017) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20017 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20018 (h3 : 20018 % 3 = 1) (h5 : (2 * 20018) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20018 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20019 (h3 : 20019 % 3 = 1) (h5 : (2 * 20019) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20019 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20020 (_ : 20020 % 3 = 1) (_ : (2 * 20020) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20020 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨673, 39367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20021 (h3 : 20021 % 3 = 1) (h5 : (2 * 20021) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20021 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20022 (h3 : 20022 % 3 = 1) (h5 : (2 * 20022) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20022 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20023 (_ : 20023 % 3 = 1) (_ : (2 * 20023) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20023 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨67, 39979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20024 (h3 : 20024 % 3 = 1) (h5 : (2 * 20024) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20024 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20025 (h3 : 20025 % 3 = 1) (h5 : (2 * 20025) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20025 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20026 (_ : 20026 % 3 = 1) (_ : (2 * 20026) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20026 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨613, 39439, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20027 (h3 : 20027 % 3 = 1) (h5 : (2 * 20027) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20027 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20028 (h3 : 20028 % 3 = 1) (h5 : (2 * 20028) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20028 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20029 (h3 : 20029 % 3 = 1) (h5 : (2 * 20029) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20029 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20030 (h3 : 20030 % 3 = 1) (h5 : (2 * 20030) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20030 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20031 (h3 : 20031 % 3 = 1) (h5 : (2 * 20031) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20031 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20032 (h3 : 20032 % 3 = 1) (h5 : (2 * 20032) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20032 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20033 (h3 : 20033 % 3 = 1) (h5 : (2 * 20033) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20033 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20034 (h3 : 20034 % 3 = 1) (h5 : (2 * 20034) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20034 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20035 (_ : 20035 % 3 = 1) (_ : (2 * 20035) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20035 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨757, 39313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20036 (h3 : 20036 % 3 = 1) (h5 : (2 * 20036) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20036 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20037 (h3 : 20037 % 3 = 1) (h5 : (2 * 20037) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20037 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20038 (_ : 20038 % 3 = 1) (_ : (2 * 20038) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20038 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨97, 39979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20039 (h3 : 20039 % 3 = 1) (h5 : (2 * 20039) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20039 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20040 (h3 : 20040 % 3 = 1) (h5 : (2 * 20040) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20040 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20041 (_ : 20041 % 3 = 1) (_ : (2 * 20041) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20041 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨103, 39979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20042 (h3 : 20042 % 3 = 1) (h5 : (2 * 20042) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20042 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20043 (h3 : 20043 % 3 = 1) (h5 : (2 * 20043) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20043 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20044 (h3 : 20044 % 3 = 1) (h5 : (2 * 20044) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20044 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20045 (h3 : 20045 % 3 = 1) (h5 : (2 * 20045) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20045 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20046 (h3 : 20046 % 3 = 1) (h5 : (2 * 20046) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20046 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20047 (h3 : 20047 % 3 = 1) (h5 : (2 * 20047) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20047 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20048 (h3 : 20048 % 3 = 1) (h5 : (2 * 20048) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20048 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20049 (h3 : 20049 % 3 = 1) (h5 : (2 * 20049) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20049 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20050 (_ : 20050 % 3 = 1) (_ : (2 * 20050) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20050 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨1783, 38317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20051 (h3 : 20051 % 3 = 1) (h5 : (2 * 20051) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20051 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20052 (h3 : 20052 % 3 = 1) (h5 : (2 * 20052) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20052 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20053 (_ : 20053 % 3 = 1) (_ : (2 * 20053) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20053 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨127, 39979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20054 (h3 : 20054 % 3 = 1) (h5 : (2 * 20054) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20054 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20055 (h3 : 20055 % 3 = 1) (h5 : (2 * 20055) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20055 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20056 (_ : 20056 % 3 = 1) (_ : (2 * 20056) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20056 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨229, 39883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20057 (h3 : 20057 % 3 = 1) (h5 : (2 * 20057) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20057 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20058 (h3 : 20058 % 3 = 1) (h5 : (2 * 20058) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20058 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20059 (h3 : 20059 % 3 = 1) (h5 : (2 * 20059) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20059 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20060 (h3 : 20060 % 3 = 1) (h5 : (2 * 20060) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20060 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20061 (h3 : 20061 % 3 = 1) (h5 : (2 * 20061) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20061 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20062 (h3 : 20062 % 3 = 1) (h5 : (2 * 20062) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20062 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20063 (h3 : 20063 % 3 = 1) (h5 : (2 * 20063) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20063 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20064 (h3 : 20064 % 3 = 1) (h5 : (2 * 20064) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20064 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20065 (_ : 20065 % 3 = 1) (_ : (2 * 20065) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20065 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨463, 39667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20066 (h3 : 20066 % 3 = 1) (h5 : (2 * 20066) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20066 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20067 (h3 : 20067 % 3 = 1) (h5 : (2 * 20067) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20067 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20068 (_ : 20068 % 3 = 1) (_ : (2 * 20068) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20068 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨769, 39367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20069 (h3 : 20069 % 3 = 1) (h5 : (2 * 20069) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20069 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20070 (h3 : 20070 % 3 = 1) (h5 : (2 * 20070) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20070 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20071 (_ : 20071 % 3 = 1) (_ : (2 * 20071) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20071 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨163, 39979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20072 (h3 : 20072 % 3 = 1) (h5 : (2 * 20072) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20072 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20073 (h3 : 20073 % 3 = 1) (h5 : (2 * 20073) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20073 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20074 (h3 : 20074 % 3 = 1) (h5 : (2 * 20074) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20074 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20075 (h3 : 20075 % 3 = 1) (h5 : (2 * 20075) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20075 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20076 (h3 : 20076 % 3 = 1) (h5 : (2 * 20076) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20076 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20077 (h3 : 20077 % 3 = 1) (h5 : (2 * 20077) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20077 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20078 (h3 : 20078 % 3 = 1) (h5 : (2 * 20078) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20078 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20079 (h3 : 20079 % 3 = 1) (h5 : (2 * 20079) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20079 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20080 (_ : 20080 % 3 = 1) (_ : (2 * 20080) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20080 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨277, 39883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20081 (h3 : 20081 % 3 = 1) (h5 : (2 * 20081) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20081 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20082 (h3 : 20082 % 3 = 1) (h5 : (2 * 20082) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20082 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20083 (_ : 20083 % 3 = 1) (_ : (2 * 20083) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20083 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨499, 39667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20084 (h3 : 20084 % 3 = 1) (h5 : (2 * 20084) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20084 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20085 (h3 : 20085 % 3 = 1) (h5 : (2 * 20085) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20085 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20086 (_ : 20086 % 3 = 1) (_ : (2 * 20086) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20086 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨193, 39979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20087 (h3 : 20087 % 3 = 1) (h5 : (2 * 20087) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20087 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20088 (h3 : 20088 % 3 = 1) (h5 : (2 * 20088) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20088 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20089 (h3 : 20089 % 3 = 1) (h5 : (2 * 20089) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20089 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20090 (h3 : 20090 % 3 = 1) (h5 : (2 * 20090) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20090 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20091 (h3 : 20091 % 3 = 1) (h5 : (2 * 20091) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20091 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20092 (h3 : 20092 % 3 = 1) (h5 : (2 * 20092) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20092 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20093 (h3 : 20093 % 3 = 1) (h5 : (2 * 20093) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20093 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20094 (h3 : 20094 % 3 = 1) (h5 : (2 * 20094) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20094 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20095 (_ : 20095 % 3 = 1) (_ : (2 * 20095) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20095 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨307, 39883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20096 (h3 : 20096 % 3 = 1) (h5 : (2 * 20096) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20096 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20097 (h3 : 20097 % 3 = 1) (h5 : (2 * 20097) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20097 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20098 (_ : 20098 % 3 = 1) (_ : (2 * 20098) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20098 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨757, 39439, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20099 (h3 : 20099 % 3 = 1) (h5 : (2 * 20099) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20099 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20100 (h3 : 20100 % 3 = 1) (h5 : (2 * 20100) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20100 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20101 (_ : 20101 % 3 = 1) (_ : (2 * 20101) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20101 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨223, 39979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20102 (h3 : 20102 % 3 = 1) (h5 : (2 * 20102) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20102 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20103 (h3 : 20103 % 3 = 1) (h5 : (2 * 20103) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20103 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20104 (h3 : 20104 % 3 = 1) (h5 : (2 * 20104) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20104 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20105 (h3 : 20105 % 3 = 1) (h5 : (2 * 20105) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20105 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20106 (h3 : 20106 % 3 = 1) (h5 : (2 * 20106) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20106 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20107 (h3 : 20107 % 3 = 1) (h5 : (2 * 20107) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20107 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20108 (h3 : 20108 % 3 = 1) (h5 : (2 * 20108) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20108 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20109 (h3 : 20109 % 3 = 1) (h5 : (2 * 20109) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20109 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20110 (_ : 20110 % 3 = 1) (_ : (2 * 20110) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20110 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨853, 39367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20111 (h3 : 20111 % 3 = 1) (h5 : (2 * 20111) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20111 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20112 (h3 : 20112 % 3 = 1) (h5 : (2 * 20112) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20112 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20113 (_ : 20113 % 3 = 1) (_ : (2 * 20113) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20113 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨859, 39367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20114 (h3 : 20114 % 3 = 1) (h5 : (2 * 20114) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20114 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20115 (h3 : 20115 % 3 = 1) (h5 : (2 * 20115) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20115 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20116 (_ : 20116 % 3 = 1) (_ : (2 * 20116) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20116 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨349, 39883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20117 (h3 : 20117 % 3 = 1) (h5 : (2 * 20117) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20117 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20118 (h3 : 20118 % 3 = 1) (h5 : (2 * 20118) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20118 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20119 (h3 : 20119 % 3 = 1) (h5 : (2 * 20119) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20119 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20120 (h3 : 20120 % 3 = 1) (h5 : (2 * 20120) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20120 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20121 (h3 : 20121 % 3 = 1) (h5 : (2 * 20121) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20121 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20122 (h3 : 20122 % 3 = 1) (h5 : (2 * 20122) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20122 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20123 (h3 : 20123 % 3 = 1) (h5 : (2 * 20123) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20123 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20124 (h3 : 20124 % 3 = 1) (h5 : (2 * 20124) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20124 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20125 (_ : 20125 % 3 = 1) (_ : (2 * 20125) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20125 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨883, 39367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20126 (h3 : 20126 % 3 = 1) (h5 : (2 * 20126) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20126 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20127 (h3 : 20127 % 3 = 1) (h5 : (2 * 20127) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20127 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20128 (_ : 20128 % 3 = 1) (_ : (2 * 20128) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20128 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨277, 39979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20129 (h3 : 20129 % 3 = 1) (h5 : (2 * 20129) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20129 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20130 (h3 : 20130 % 3 = 1) (h5 : (2 * 20130) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20130 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20131 (_ : 20131 % 3 = 1) (_ : (2 * 20131) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20131 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨379, 39883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20132 (h3 : 20132 % 3 = 1) (h5 : (2 * 20132) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20132 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20133 (h3 : 20133 % 3 = 1) (h5 : (2 * 20133) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20133 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20134 (h3 : 20134 % 3 = 1) (h5 : (2 * 20134) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20134 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20135 (h3 : 20135 % 3 = 1) (h5 : (2 * 20135) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20135 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20136 (h3 : 20136 % 3 = 1) (h5 : (2 * 20136) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20136 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20137 (h3 : 20137 % 3 = 1) (h5 : (2 * 20137) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20137 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20138 (h3 : 20138 % 3 = 1) (h5 : (2 * 20138) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20138 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20139 (h3 : 20139 % 3 = 1) (h5 : (2 * 20139) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20139 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20140 (_ : 20140 % 3 = 1) (_ : (2 * 20140) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20140 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨397, 39883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20141 (h3 : 20141 % 3 = 1) (h5 : (2 * 20141) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20141 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20142 (h3 : 20142 % 3 = 1) (h5 : (2 * 20142) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20142 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20143 (_ : 20143 % 3 = 1) (_ : (2 * 20143) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20143 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨307, 39979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20144 (h3 : 20144 % 3 = 1) (h5 : (2 * 20144) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20144 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20145 (h3 : 20145 % 3 = 1) (h5 : (2 * 20145) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20145 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20146 (_ : 20146 % 3 = 1) (_ : (2 * 20146) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20146 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨313, 39979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20147 (h3 : 20147 % 3 = 1) (h5 : (2 * 20147) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20147 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20148 (h3 : 20148 % 3 = 1) (h5 : (2 * 20148) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20148 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20149 (h3 : 20149 % 3 = 1) (h5 : (2 * 20149) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20149 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20150 (h3 : 20150 % 3 = 1) (h5 : (2 * 20150) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20150 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20151 (h3 : 20151 % 3 = 1) (h5 : (2 * 20151) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20151 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20152 (h3 : 20152 % 3 = 1) (h5 : (2 * 20152) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20152 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20153 (h3 : 20153 % 3 = 1) (h5 : (2 * 20153) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20153 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20154 (h3 : 20154 % 3 = 1) (h5 : (2 * 20154) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20154 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20155 (_ : 20155 % 3 = 1) (_ : (2 * 20155) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20155 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨643, 39667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20156 (h3 : 20156 % 3 = 1) (h5 : (2 * 20156) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20156 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20157 (h3 : 20157 % 3 = 1) (h5 : (2 * 20157) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20157 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20158 (_ : 20158 % 3 = 1) (_ : (2 * 20158) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20158 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨877, 39439, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20159 (h3 : 20159 % 3 = 1) (h5 : (2 * 20159) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20159 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20160 (h3 : 20160 % 3 = 1) (h5 : (2 * 20160) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20160 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20161 (_ : 20161 % 3 = 1) (_ : (2 * 20161) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20161 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨439, 39883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20162 (h3 : 20162 % 3 = 1) (h5 : (2 * 20162) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20162 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20163 (h3 : 20163 % 3 = 1) (h5 : (2 * 20163) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20163 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20164 (h3 : 20164 % 3 = 1) (h5 : (2 * 20164) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20164 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20165 (h3 : 20165 % 3 = 1) (h5 : (2 * 20165) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20165 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20166 (h3 : 20166 % 3 = 1) (h5 : (2 * 20166) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20166 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20167 (h3 : 20167 % 3 = 1) (h5 : (2 * 20167) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20167 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20168 (h3 : 20168 % 3 = 1) (h5 : (2 * 20168) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20168 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20169 (h3 : 20169 % 3 = 1) (h5 : (2 * 20169) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20169 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20170 (_ : 20170 % 3 = 1) (_ : (2 * 20170) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20170 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨457, 39883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20171 (h3 : 20171 % 3 = 1) (h5 : (2 * 20171) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20171 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20172 (h3 : 20172 % 3 = 1) (h5 : (2 * 20172) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20172 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20173 (_ : 20173 % 3 = 1) (_ : (2 * 20173) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20173 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨907, 39439, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20174 (h3 : 20174 % 3 = 1) (h5 : (2 * 20174) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20174 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20175 (h3 : 20175 % 3 = 1) (h5 : (2 * 20175) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20175 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20176 (_ : 20176 % 3 = 1) (_ : (2 * 20176) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20176 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨853, 39499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20177 (h3 : 20177 % 3 = 1) (h5 : (2 * 20177) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20177 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20178 (h3 : 20178 % 3 = 1) (h5 : (2 * 20178) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20178 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20179 (h3 : 20179 % 3 = 1) (h5 : (2 * 20179) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20179 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20180 (h3 : 20180 % 3 = 1) (h5 : (2 * 20180) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20180 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20181 (h3 : 20181 % 3 = 1) (h5 : (2 * 20181) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20181 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20182 (h3 : 20182 % 3 = 1) (h5 : (2 * 20182) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20182 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20183 (h3 : 20183 % 3 = 1) (h5 : (2 * 20183) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20183 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20184 (h3 : 20184 % 3 = 1) (h5 : (2 * 20184) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20184 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20185 (_ : 20185 % 3 = 1) (_ : (2 * 20185) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20185 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨487, 39883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20186 (h3 : 20186 % 3 = 1) (h5 : (2 * 20186) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20186 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20187 (h3 : 20187 % 3 = 1) (h5 : (2 * 20187) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20187 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20188 (_ : 20188 % 3 = 1) (_ : (2 * 20188) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20188 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨397, 39979, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20189 (h3 : 20189 % 3 = 1) (h5 : (2 * 20189) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20189 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20190 (h3 : 20190 % 3 = 1) (h5 : (2 * 20190) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20190 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20191 (_ : 20191 % 3 = 1) (_ : (2 * 20191) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20191 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨499, 39883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_20192 (h3 : 20192 % 3 = 1) (h5 : (2 * 20192) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20192 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20193 (h3 : 20193 % 3 = 1) (h5 : (2 * 20193) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20193 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20194 (h3 : 20194 % 3 = 1) (h5 : (2 * 20194) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20194 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20195 (h3 : 20195 % 3 = 1) (h5 : (2 * 20195) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20195 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20196 (h3 : 20196 % 3 = 1) (h5 : (2 * 20196) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20196 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20197 (h3 : 20197 % 3 = 1) (h5 : (2 * 20197) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20197 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20198 (h3 : 20198 % 3 = 1) (h5 : (2 * 20198) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20198 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20199 (h3 : 20199 % 3 = 1) (h5 : (2 * 20199) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20199 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  by omega
private theorem exists_20200 (_ : 20200 % 3 = 1) (_ : (2 * 20200) % 5 < 3) : ∃ p q : ℕ, p < q ∧ p + q = 2 * 20200 ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime :=
  ⟨1087, 39313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_20001_20020 (m : ℕ) (hlo : 20001 ≤ m) (hhi : m ≤ 20020) (h3 : m % 3 = 1) (h5 : (2 * m) % 5 < 3) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_20001 h3 h5
  · exact exists_20002 h3 h5
  · exact exists_20003 h3 h5
  · exact exists_20004 h3 h5
  · exact exists_20005 h3 h5
  · exact exists_20006 h3 h5
  · exact exists_20007 h3 h5
  · exact exists_20008 h3 h5
  · exact exists_20009 h3 h5
  · exact exists_20010 h3 h5
  · exact exists_20011 h3 h5
  · exact exists_20012 h3 h5
  · exact exists_20013 h3 h5
  · exact exists_20014 h3 h5
  · exact exists_20015 h3 h5
  · exact exists_20016 h3 h5
  · exact exists_20017 h3 h5
  · exact exists_20018 h3 h5
  · exact exists_20019 h3 h5
  · exact exists_20020 h3 h5
private theorem exists_block_20021_20040 (m : ℕ) (hlo : 20021 ≤ m) (hhi : m ≤ 20040) (h3 : m % 3 = 1) (h5 : (2 * m) % 5 < 3) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_20021 h3 h5
  · exact exists_20022 h3 h5
  · exact exists_20023 h3 h5
  · exact exists_20024 h3 h5
  · exact exists_20025 h3 h5
  · exact exists_20026 h3 h5
  · exact exists_20027 h3 h5
  · exact exists_20028 h3 h5
  · exact exists_20029 h3 h5
  · exact exists_20030 h3 h5
  · exact exists_20031 h3 h5
  · exact exists_20032 h3 h5
  · exact exists_20033 h3 h5
  · exact exists_20034 h3 h5
  · exact exists_20035 h3 h5
  · exact exists_20036 h3 h5
  · exact exists_20037 h3 h5
  · exact exists_20038 h3 h5
  · exact exists_20039 h3 h5
  · exact exists_20040 h3 h5
private theorem exists_block_20041_20060 (m : ℕ) (hlo : 20041 ≤ m) (hhi : m ≤ 20060) (h3 : m % 3 = 1) (h5 : (2 * m) % 5 < 3) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_20041 h3 h5
  · exact exists_20042 h3 h5
  · exact exists_20043 h3 h5
  · exact exists_20044 h3 h5
  · exact exists_20045 h3 h5
  · exact exists_20046 h3 h5
  · exact exists_20047 h3 h5
  · exact exists_20048 h3 h5
  · exact exists_20049 h3 h5
  · exact exists_20050 h3 h5
  · exact exists_20051 h3 h5
  · exact exists_20052 h3 h5
  · exact exists_20053 h3 h5
  · exact exists_20054 h3 h5
  · exact exists_20055 h3 h5
  · exact exists_20056 h3 h5
  · exact exists_20057 h3 h5
  · exact exists_20058 h3 h5
  · exact exists_20059 h3 h5
  · exact exists_20060 h3 h5
private theorem exists_block_20061_20080 (m : ℕ) (hlo : 20061 ≤ m) (hhi : m ≤ 20080) (h3 : m % 3 = 1) (h5 : (2 * m) % 5 < 3) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_20061 h3 h5
  · exact exists_20062 h3 h5
  · exact exists_20063 h3 h5
  · exact exists_20064 h3 h5
  · exact exists_20065 h3 h5
  · exact exists_20066 h3 h5
  · exact exists_20067 h3 h5
  · exact exists_20068 h3 h5
  · exact exists_20069 h3 h5
  · exact exists_20070 h3 h5
  · exact exists_20071 h3 h5
  · exact exists_20072 h3 h5
  · exact exists_20073 h3 h5
  · exact exists_20074 h3 h5
  · exact exists_20075 h3 h5
  · exact exists_20076 h3 h5
  · exact exists_20077 h3 h5
  · exact exists_20078 h3 h5
  · exact exists_20079 h3 h5
  · exact exists_20080 h3 h5
private theorem exists_block_20081_20100 (m : ℕ) (hlo : 20081 ≤ m) (hhi : m ≤ 20100) (h3 : m % 3 = 1) (h5 : (2 * m) % 5 < 3) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_20081 h3 h5
  · exact exists_20082 h3 h5
  · exact exists_20083 h3 h5
  · exact exists_20084 h3 h5
  · exact exists_20085 h3 h5
  · exact exists_20086 h3 h5
  · exact exists_20087 h3 h5
  · exact exists_20088 h3 h5
  · exact exists_20089 h3 h5
  · exact exists_20090 h3 h5
  · exact exists_20091 h3 h5
  · exact exists_20092 h3 h5
  · exact exists_20093 h3 h5
  · exact exists_20094 h3 h5
  · exact exists_20095 h3 h5
  · exact exists_20096 h3 h5
  · exact exists_20097 h3 h5
  · exact exists_20098 h3 h5
  · exact exists_20099 h3 h5
  · exact exists_20100 h3 h5
private theorem exists_block_20101_20120 (m : ℕ) (hlo : 20101 ≤ m) (hhi : m ≤ 20120) (h3 : m % 3 = 1) (h5 : (2 * m) % 5 < 3) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_20101 h3 h5
  · exact exists_20102 h3 h5
  · exact exists_20103 h3 h5
  · exact exists_20104 h3 h5
  · exact exists_20105 h3 h5
  · exact exists_20106 h3 h5
  · exact exists_20107 h3 h5
  · exact exists_20108 h3 h5
  · exact exists_20109 h3 h5
  · exact exists_20110 h3 h5
  · exact exists_20111 h3 h5
  · exact exists_20112 h3 h5
  · exact exists_20113 h3 h5
  · exact exists_20114 h3 h5
  · exact exists_20115 h3 h5
  · exact exists_20116 h3 h5
  · exact exists_20117 h3 h5
  · exact exists_20118 h3 h5
  · exact exists_20119 h3 h5
  · exact exists_20120 h3 h5
private theorem exists_block_20121_20140 (m : ℕ) (hlo : 20121 ≤ m) (hhi : m ≤ 20140) (h3 : m % 3 = 1) (h5 : (2 * m) % 5 < 3) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_20121 h3 h5
  · exact exists_20122 h3 h5
  · exact exists_20123 h3 h5
  · exact exists_20124 h3 h5
  · exact exists_20125 h3 h5
  · exact exists_20126 h3 h5
  · exact exists_20127 h3 h5
  · exact exists_20128 h3 h5
  · exact exists_20129 h3 h5
  · exact exists_20130 h3 h5
  · exact exists_20131 h3 h5
  · exact exists_20132 h3 h5
  · exact exists_20133 h3 h5
  · exact exists_20134 h3 h5
  · exact exists_20135 h3 h5
  · exact exists_20136 h3 h5
  · exact exists_20137 h3 h5
  · exact exists_20138 h3 h5
  · exact exists_20139 h3 h5
  · exact exists_20140 h3 h5
private theorem exists_block_20141_20160 (m : ℕ) (hlo : 20141 ≤ m) (hhi : m ≤ 20160) (h3 : m % 3 = 1) (h5 : (2 * m) % 5 < 3) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_20141 h3 h5
  · exact exists_20142 h3 h5
  · exact exists_20143 h3 h5
  · exact exists_20144 h3 h5
  · exact exists_20145 h3 h5
  · exact exists_20146 h3 h5
  · exact exists_20147 h3 h5
  · exact exists_20148 h3 h5
  · exact exists_20149 h3 h5
  · exact exists_20150 h3 h5
  · exact exists_20151 h3 h5
  · exact exists_20152 h3 h5
  · exact exists_20153 h3 h5
  · exact exists_20154 h3 h5
  · exact exists_20155 h3 h5
  · exact exists_20156 h3 h5
  · exact exists_20157 h3 h5
  · exact exists_20158 h3 h5
  · exact exists_20159 h3 h5
  · exact exists_20160 h3 h5
private theorem exists_block_20161_20180 (m : ℕ) (hlo : 20161 ≤ m) (hhi : m ≤ 20180) (h3 : m % 3 = 1) (h5 : (2 * m) % 5 < 3) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_20161 h3 h5
  · exact exists_20162 h3 h5
  · exact exists_20163 h3 h5
  · exact exists_20164 h3 h5
  · exact exists_20165 h3 h5
  · exact exists_20166 h3 h5
  · exact exists_20167 h3 h5
  · exact exists_20168 h3 h5
  · exact exists_20169 h3 h5
  · exact exists_20170 h3 h5
  · exact exists_20171 h3 h5
  · exact exists_20172 h3 h5
  · exact exists_20173 h3 h5
  · exact exists_20174 h3 h5
  · exact exists_20175 h3 h5
  · exact exists_20176 h3 h5
  · exact exists_20177 h3 h5
  · exact exists_20178 h3 h5
  · exact exists_20179 h3 h5
  · exact exists_20180 h3 h5
private theorem exists_block_20181_20200 (m : ℕ) (hlo : 20181 ≤ m) (hhi : m ≤ 20200) (h3 : m % 3 = 1) (h5 : (2 * m) % 5 < 3) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  interval_cases m
  · exact exists_20181 h3 h5
  · exact exists_20182 h3 h5
  · exact exists_20183 h3 h5
  · exact exists_20184 h3 h5
  · exact exists_20185 h3 h5
  · exact exists_20186 h3 h5
  · exact exists_20187 h3 h5
  · exact exists_20188 h3 h5
  · exact exists_20189 h3 h5
  · exact exists_20190 h3 h5
  · exact exists_20191 h3 h5
  · exact exists_20192 h3 h5
  · exact exists_20193 h3 h5
  · exact exists_20194 h3 h5
  · exact exists_20195 h3 h5
  · exact exists_20196 h3 h5
  · exact exists_20197 h3 h5
  · exact exists_20198 h3 h5
  · exact exists_20199 h3 h5
  · exact exists_20200 h3 h5

private theorem exists_of_range (m : ℕ) (hn : 20000 < m) (hN : m ≤ 20200) (h3 : m % 3 = 1) (h5 : (2 * m) % 5 < 3) :
    ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime := by
  rcases Nat.lt_or_ge m 20021 with h20021 | h20021
  · exact exists_block_20001_20020 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h20021) h3 h5
  rcases Nat.lt_or_ge m 20041 with h20041 | h20041
  · exact exists_block_20021_20040 m h20021 (Nat.lt_succ_iff.mp h20041) h3 h5
  rcases Nat.lt_or_ge m 20061 with h20061 | h20061
  · exact exists_block_20041_20060 m h20041 (Nat.lt_succ_iff.mp h20061) h3 h5
  rcases Nat.lt_or_ge m 20081 with h20081 | h20081
  · exact exists_block_20061_20080 m h20061 (Nat.lt_succ_iff.mp h20081) h3 h5
  rcases Nat.lt_or_ge m 20101 with h20101 | h20101
  · exact exists_block_20081_20100 m h20081 (Nat.lt_succ_iff.mp h20101) h3 h5
  rcases Nat.lt_or_ge m 20121 with h20121 | h20121
  · exact exists_block_20101_20120 m h20101 (Nat.lt_succ_iff.mp h20121) h3 h5
  rcases Nat.lt_or_ge m 20141 with h20141 | h20141
  · exact exists_block_20121_20140 m h20121 (Nat.lt_succ_iff.mp h20141) h3 h5
  rcases Nat.lt_or_ge m 20161 with h20161 | h20161
  · exact exists_block_20141_20160 m h20141 (Nat.lt_succ_iff.mp h20161) h3 h5
  rcases Nat.lt_or_ge m 20181 with h20181 | h20181
  · exact exists_block_20161_20180 m h20161 (Nat.lt_succ_iff.mp h20181) h3 h5
  exact exists_block_20181_20200 m h20181 hN h3 h5

def H1 : Prop :=
  ∀ m : ℕ, 20000 < m → m ≤ 20200 → m % 3 = 1 → (2 * m) % 5 < 3 → ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime

def H2 : Prop :=
  ∀ m : ℕ, 20200 < m → m % 3 = 1 → (2 * m) % 5 < 3 → ∃ p q : ℕ, p < q ∧ p + q = 2 * m ∧ (p % 30 = 7 ∨ p % 30 = 13 ∨ p % 30 = 19) ∧ (q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19) ∧ p % 30 ≠ q % 30 ∧ p.Prime ∧ (p + 4).Prime ∧ q.Prime ∧ (q + 4).Prime

theorem H1_holds : H1 := by
  intro m hm hN h3 h5
  exact exists_of_range m hm hN h3 h5

theorem main : H1 → H2 → OMA.R_oeis_a159704_R1_H2_R1.H2 := by
  intro h1 h2 m hm h3 h5
  rcases Nat.lt_or_ge 20200 m with h | h
  · exact h2 m h h3 h5
  · exact h1 m hm h h3 h5

end OMA.R_oeis_a159704_R1_H2_R1_H2_R1
