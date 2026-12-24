import OMAReductions.R_OeisA234809_conjecture_R1_H2_R1_H1_R1
import Mathlib

/-
  Every even n with 10001 ≤ n ≤ 10300 satisfies OeisA234809.conjecture.R1.H2.R1.H1.R1.H2.
  The leftover is every even n > 10300.
-/

namespace OMA.R_OeisA234809_conjecture_R1_H2_R1_H1_R1_H2_R1

private theorem exists_10001 (he : Even 10001) : (10001 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10001 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10002 (_ : Even 10002) : (10002 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10002 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨15, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10003 (he : Even 10003) : (10003 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10003 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10004 (_ : Even 10004) : (10004 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10004 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨32, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10005 (he : Even 10005) : (10005 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10005 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10006 (_ : Even 10006) : (10006 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10006 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨17, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10007 (he : Even 10007) : (10007 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10007 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10008 (_ : Even 10008) : (10008 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10008 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10009 (he : Even 10009) : (10009 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10009 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10010 (_ : Even 10010) : (10010 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10010 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10011 (he : Even 10011) : (10011 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10011 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10012 (_ : Even 10012) : (10012 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10012 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨20, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10013 (he : Even 10013) : (10013 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10013 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10014 (_ : Even 10014) : (10014 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10014 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨21, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10015 (he : Even 10015) : (10015 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10015 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10016 (_ : Even 10016) : (10016 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10016 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10017 (he : Even 10017) : (10017 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10017 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10018 (_ : Even 10018) : (10018 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10018 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10019 (he : Even 10019) : (10019 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10019 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10020 (_ : Even 10020) : (10020 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10020 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10021 (he : Even 10021) : (10021 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10021 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10022 (_ : Even 10022) : (10022 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10022 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨8, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10023 (he : Even 10023) : (10023 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10023 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10024 (_ : Even 10024) : (10024 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10024 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨8, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10025 (he : Even 10025) : (10025 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10025 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10026 (_ : Even 10026) : (10026 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10026 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨27, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10027 (he : Even 10027) : (10027 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10027 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10028 (_ : Even 10028) : (10028 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10028 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨11, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10029 (he : Even 10029) : (10029 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10029 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10030 (_ : Even 10030) : (10030 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10030 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨11, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10031 (he : Even 10031) : (10031 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10031 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10032 (_ : Even 10032) : (10032 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10032 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨12, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10033 (he : Even 10033) : (10033 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10033 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10034 (_ : Even 10034) : (10034 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10034 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨53, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10035 (he : Even 10035) : (10035 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10035 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10036 (_ : Even 10036) : (10036 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10036 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨15, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10037 (he : Even 10037) : (10037 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10037 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10038 (_ : Even 10038) : (10038 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10038 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10039 (he : Even 10039) : (10039 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10039 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10040 (_ : Even 10040) : (10040 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10040 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10041 (he : Even 10041) : (10041 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10041 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10042 (_ : Even 10042) : (10042 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10042 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨17, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10043 (he : Even 10043) : (10043 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10043 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10044 (_ : Even 10044) : (10044 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10044 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨18, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10045 (he : Even 10045) : (10045 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10045 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10046 (_ : Even 10046) : (10046 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10046 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10047 (he : Even 10047) : (10047 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10047 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10048 (_ : Even 10048) : (10048 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10048 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10049 (he : Even 10049) : (10049 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10049 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10050 (_ : Even 10050) : (10050 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10050 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10051 (he : Even 10051) : (10051 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10051 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10052 (_ : Even 10052) : (10052 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10052 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨8, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10053 (he : Even 10053) : (10053 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10053 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10054 (_ : Even 10054) : (10054 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10054 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨8, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10055 (he : Even 10055) : (10055 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10055 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10056 (_ : Even 10056) : (10056 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10056 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨42, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10057 (he : Even 10057) : (10057 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10057 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10058 (_ : Even 10058) : (10058 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10058 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨11, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10059 (he : Even 10059) : (10059 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10059 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10060 (_ : Even 10060) : (10060 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10060 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨11, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10061 (he : Even 10061) : (10061 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10061 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10062 (_ : Even 10062) : (10062 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10062 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10063 (he : Even 10063) : (10063 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10063 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10064 (_ : Even 10064) : (10064 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10064 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨68, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10065 (he : Even 10065) : (10065 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10065 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10066 (_ : Even 10066) : (10066 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10066 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨15, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10067 (he : Even 10067) : (10067 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10067 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10068 (_ : Even 10068) : (10068 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10068 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10069 (he : Even 10069) : (10069 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10069 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10070 (_ : Even 10070) : (10070 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10070 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10071 (he : Even 10071) : (10071 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10071 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10072 (_ : Even 10072) : (10072 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10072 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10073 (he : Even 10073) : (10073 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10073 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10074 (_ : Even 10074) : (10074 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10074 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨18, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10075 (he : Even 10075) : (10075 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10075 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10076 (_ : Even 10076) : (10076 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10076 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10077 (he : Even 10077) : (10077 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10077 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10078 (_ : Even 10078) : (10078 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10078 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10079 (he : Even 10079) : (10079 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10079 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10080 (_ : Even 10080) : (10080 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10080 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10081 (he : Even 10081) : (10081 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10081 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10082 (_ : Even 10082) : (10082 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10082 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨8, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10083 (he : Even 10083) : (10083 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10083 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10084 (_ : Even 10084) : (10084 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10084 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨8, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10085 (he : Even 10085) : (10085 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10085 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10086 (_ : Even 10086) : (10086 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10086 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨57, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10087 (he : Even 10087) : (10087 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10087 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10088 (_ : Even 10088) : (10088 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10088 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10089 (he : Even 10089) : (10089 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10089 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10090 (_ : Even 10090) : (10090 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10090 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10091 (he : Even 10091) : (10091 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10091 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10092 (_ : Even 10092) : (10092 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10092 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10093 (he : Even 10093) : (10093 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10093 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10094 (_ : Even 10094) : (10094 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10094 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10095 (he : Even 10095) : (10095 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10095 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10096 (_ : Even 10096) : (10096 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10096 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨15, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10097 (he : Even 10097) : (10097 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10097 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10098 (_ : Even 10098) : (10098 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10098 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨15, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10099 (he : Even 10099) : (10099 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10099 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10100 (_ : Even 10100) : (10100 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10100 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10101 (he : Even 10101) : (10101 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10101 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10102 (_ : Even 10102) : (10102 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10102 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10103 (he : Even 10103) : (10103 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10103 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10104 (_ : Even 10104) : (10104 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10104 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10105 (he : Even 10105) : (10105 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10105 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10106 (_ : Even 10106) : (10106 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10106 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨8, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10107 (he : Even 10107) : (10107 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10107 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10108 (_ : Even 10108) : (10108 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10108 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10109 (he : Even 10109) : (10109 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10109 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10110 (_ : Even 10110) : (10110 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10110 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10111 (he : Even 10111) : (10111 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10111 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10112 (_ : Even 10112) : (10112 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10112 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10113 (he : Even 10113) : (10113 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10113 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10114 (_ : Even 10114) : (10114 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10114 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10115 (he : Even 10115) : (10115 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10115 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10116 (_ : Even 10116) : (10116 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10116 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨12, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10117 (he : Even 10117) : (10117 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10117 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10118 (_ : Even 10118) : (10118 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10118 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨8, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10119 (he : Even 10119) : (10119 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10119 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10120 (_ : Even 10120) : (10120 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10120 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10121 (he : Even 10121) : (10121 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10121 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10122 (_ : Even 10122) : (10122 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10122 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10123 (he : Even 10123) : (10123 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10123 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10124 (_ : Even 10124) : (10124 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10124 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨11, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10125 (he : Even 10125) : (10125 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10125 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10126 (_ : Even 10126) : (10126 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10126 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨8, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10127 (he : Even 10127) : (10127 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10127 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10128 (_ : Even 10128) : (10128 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10128 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨15, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10129 (he : Even 10129) : (10129 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10129 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10130 (_ : Even 10130) : (10130 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10130 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨20, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10131 (he : Even 10131) : (10131 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10131 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10132 (_ : Even 10132) : (10132 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10132 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨11, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10133 (he : Even 10133) : (10133 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10133 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10134 (_ : Even 10134) : (10134 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10134 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10135 (he : Even 10135) : (10135 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10135 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10136 (_ : Even 10136) : (10136 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10136 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨17, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10137 (he : Even 10137) : (10137 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10137 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10138 (_ : Even 10138) : (10138 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10138 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨18, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10139 (he : Even 10139) : (10139 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10139 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10140 (_ : Even 10140) : (10140 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10140 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10141 (he : Even 10141) : (10141 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10141 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10142 (_ : Even 10142) : (10142 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10142 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10143 (he : Even 10143) : (10143 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10143 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10144 (_ : Even 10144) : (10144 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10144 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10145 (he : Even 10145) : (10145 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10145 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10146 (_ : Even 10146) : (10146 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10146 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨18, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10147 (he : Even 10147) : (10147 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10147 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10148 (_ : Even 10148) : (10148 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10148 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10149 (he : Even 10149) : (10149 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10149 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10150 (_ : Even 10150) : (10150 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10150 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10151 (he : Even 10151) : (10151 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10151 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10152 (_ : Even 10152) : (10152 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10152 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10153 (he : Even 10153) : (10153 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10153 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10154 (_ : Even 10154) : (10154 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10154 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨8, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10155 (he : Even 10155) : (10155 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10155 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10156 (_ : Even 10156) : (10156 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10156 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨8, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10157 (he : Even 10157) : (10157 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10157 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10158 (_ : Even 10158) : (10158 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10158 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨33, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10159 (he : Even 10159) : (10159 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10159 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10160 (_ : Even 10160) : (10160 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10160 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10161 (he : Even 10161) : (10161 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10161 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10162 (_ : Even 10162) : (10162 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10162 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10163 (he : Even 10163) : (10163 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10163 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10164 (_ : Even 10164) : (10164 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10164 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10165 (he : Even 10165) : (10165 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10165 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10166 (_ : Even 10166) : (10166 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10166 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨8, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10167 (he : Even 10167) : (10167 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10167 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10168 (_ : Even 10168) : (10168 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10168 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10169 (he : Even 10169) : (10169 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10169 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10170 (_ : Even 10170) : (10170 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10170 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10171 (he : Even 10171) : (10171 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10171 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10172 (_ : Even 10172) : (10172 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10172 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10173 (he : Even 10173) : (10173 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10173 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10174 (_ : Even 10174) : (10174 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10174 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10175 (he : Even 10175) : (10175 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10175 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10176 (_ : Even 10176) : (10176 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10176 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨18, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10177 (he : Even 10177) : (10177 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10177 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10178 (_ : Even 10178) : (10178 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10178 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10179 (he : Even 10179) : (10179 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10179 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10180 (_ : Even 10180) : (10180 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10180 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10181 (he : Even 10181) : (10181 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10181 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10182 (_ : Even 10182) : (10182 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10182 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10183 (he : Even 10183) : (10183 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10183 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10184 (_ : Even 10184) : (10184 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10184 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨8, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10185 (he : Even 10185) : (10185 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10185 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10186 (_ : Even 10186) : (10186 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10186 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10187 (he : Even 10187) : (10187 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10187 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10188 (_ : Even 10188) : (10188 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10188 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10189 (he : Even 10189) : (10189 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10189 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10190 (_ : Even 10190) : (10190 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10190 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10191 (he : Even 10191) : (10191 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10191 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10192 (_ : Even 10192) : (10192 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10192 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10193 (he : Even 10193) : (10193 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10193 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10194 (_ : Even 10194) : (10194 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10194 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10195 (he : Even 10195) : (10195 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10195 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10196 (_ : Even 10196) : (10196 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10196 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨8, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10197 (he : Even 10197) : (10197 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10197 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10198 (_ : Even 10198) : (10198 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10198 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨11, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10199 (he : Even 10199) : (10199 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10199 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10200 (_ : Even 10200) : (10200 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10200 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨12, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10201 (he : Even 10201) : (10201 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10201 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10202 (_ : Even 10202) : (10202 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10202 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10203 (he : Even 10203) : (10203 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10203 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10204 (_ : Even 10204) : (10204 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10204 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10205 (he : Even 10205) : (10205 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10205 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10206 (_ : Even 10206) : (10206 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10206 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨15, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10207 (he : Even 10207) : (10207 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10207 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10208 (_ : Even 10208) : (10208 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10208 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨8, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10209 (he : Even 10209) : (10209 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10209 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10210 (_ : Even 10210) : (10210 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10210 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨15, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10211 (he : Even 10211) : (10211 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10211 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10212 (_ : Even 10212) : (10212 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10212 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10213 (he : Even 10213) : (10213 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10213 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10214 (_ : Even 10214) : (10214 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10214 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨11, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10215 (he : Even 10215) : (10215 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10215 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10216 (_ : Even 10216) : (10216 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10216 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨12, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10217 (he : Even 10217) : (10217 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10217 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10218 (_ : Even 10218) : (10218 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10218 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨21, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10219 (he : Even 10219) : (10219 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10219 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10220 (_ : Even 10220) : (10220 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10220 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10221 (he : Even 10221) : (10221 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10221 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10222 (_ : Even 10222) : (10222 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10222 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10223 (he : Even 10223) : (10223 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10223 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10224 (_ : Even 10224) : (10224 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10224 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10225 (he : Even 10225) : (10225 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10225 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10226 (_ : Even 10226) : (10226 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10226 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨8, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10227 (he : Even 10227) : (10227 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10227 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10228 (_ : Even 10228) : (10228 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10228 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨18, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10229 (he : Even 10229) : (10229 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10229 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10230 (_ : Even 10230) : (10230 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10230 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨27, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10231 (he : Even 10231) : (10231 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10231 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10232 (_ : Even 10232) : (10232 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10232 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10233 (he : Even 10233) : (10233 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10233 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10234 (_ : Even 10234) : (10234 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10234 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10235 (he : Even 10235) : (10235 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10235 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10236 (_ : Even 10236) : (10236 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10236 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨48, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10237 (he : Even 10237) : (10237 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10237 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10238 (_ : Even 10238) : (10238 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10238 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨8, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10239 (he : Even 10239) : (10239 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10239 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10240 (_ : Even 10240) : (10240 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10240 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨15, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10241 (he : Even 10241) : (10241 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10241 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10242 (_ : Even 10242) : (10242 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10242 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨33, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10243 (he : Even 10243) : (10243 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10243 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10244 (_ : Even 10244) : (10244 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10244 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10245 (he : Even 10245) : (10245 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10245 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10246 (_ : Even 10246) : (10246 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10246 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨12, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10247 (he : Even 10247) : (10247 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10247 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10248 (_ : Even 10248) : (10248 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10248 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10249 (he : Even 10249) : (10249 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10249 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10250 (_ : Even 10250) : (10250 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10250 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨20, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10251 (he : Even 10251) : (10251 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10251 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10252 (_ : Even 10252) : (10252 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10252 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10253 (he : Even 10253) : (10253 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10253 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10254 (_ : Even 10254) : (10254 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10254 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10255 (he : Even 10255) : (10255 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10255 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10256 (_ : Even 10256) : (10256 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10256 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10257 (he : Even 10257) : (10257 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10257 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10258 (_ : Even 10258) : (10258 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10258 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10259 (he : Even 10259) : (10259 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10259 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10260 (_ : Even 10260) : (10260 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10260 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10261 (he : Even 10261) : (10261 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10261 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10262 (_ : Even 10262) : (10262 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10262 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10263 (he : Even 10263) : (10263 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10263 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10264 (_ : Even 10264) : (10264 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10264 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10265 (he : Even 10265) : (10265 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10265 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10266 (_ : Even 10266) : (10266 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10266 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨12, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10267 (he : Even 10267) : (10267 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10267 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10268 (_ : Even 10268) : (10268 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10268 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10269 (he : Even 10269) : (10269 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10269 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10270 (_ : Even 10270) : (10270 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10270 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10271 (he : Even 10271) : (10271 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10271 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10272 (_ : Even 10272) : (10272 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10272 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10273 (he : Even 10273) : (10273 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10273 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10274 (_ : Even 10274) : (10274 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10274 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10275 (he : Even 10275) : (10275 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10275 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10276 (_ : Even 10276) : (10276 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10276 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10277 (he : Even 10277) : (10277 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10277 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10278 (_ : Even 10278) : (10278 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10278 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10279 (he : Even 10279) : (10279 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10279 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10280 (_ : Even 10280) : (10280 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10280 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10281 (he : Even 10281) : (10281 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10281 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10282 (_ : Even 10282) : (10282 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10282 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10283 (he : Even 10283) : (10283 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10283 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10284 (_ : Even 10284) : (10284 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10284 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10285 (he : Even 10285) : (10285 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10285 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10286 (_ : Even 10286) : (10286 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10286 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨8, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10287 (he : Even 10287) : (10287 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10287 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10288 (_ : Even 10288) : (10288 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10288 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨8, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10289 (he : Even 10289) : (10289 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10289 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10290 (_ : Even 10290) : (10290 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10290 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inl (by norm_num)
private theorem exists_10291 (he : Even 10291) : (10291 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10291 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10292 (_ : Even 10292) : (10292 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10292 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨11, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10293 (he : Even 10293) : (10293 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10293 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10294 (_ : Even 10294) : (10294 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10294 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨11, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10295 (he : Even 10295) : (10295 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10295 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10296 (_ : Even 10296) : (10296 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10296 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨12, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10297 (he : Even 10297) : (10297 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10297 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10298 (_ : Even 10298) : (10298 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10298 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨5, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10299 (he : Even 10299) : (10299 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10299 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  absurd he (by decide)
private theorem exists_10300 (_ : Even 10300) : (10300 - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (10300 + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime :=
  Or.inr ⟨6, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_10001_10020 (n : ℕ) (hlo : 10001 ≤ n) (hhi : n ≤ 10020) (he : Even n) :
    (n - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (n + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime := by
  interval_cases n
  · exact exists_10001 he
  · exact exists_10002 he
  · exact exists_10003 he
  · exact exists_10004 he
  · exact exists_10005 he
  · exact exists_10006 he
  · exact exists_10007 he
  · exact exists_10008 he
  · exact exists_10009 he
  · exact exists_10010 he
  · exact exists_10011 he
  · exact exists_10012 he
  · exact exists_10013 he
  · exact exists_10014 he
  · exact exists_10015 he
  · exact exists_10016 he
  · exact exists_10017 he
  · exact exists_10018 he
  · exact exists_10019 he
  · exact exists_10020 he
private theorem exists_block_10021_10040 (n : ℕ) (hlo : 10021 ≤ n) (hhi : n ≤ 10040) (he : Even n) :
    (n - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (n + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime := by
  interval_cases n
  · exact exists_10021 he
  · exact exists_10022 he
  · exact exists_10023 he
  · exact exists_10024 he
  · exact exists_10025 he
  · exact exists_10026 he
  · exact exists_10027 he
  · exact exists_10028 he
  · exact exists_10029 he
  · exact exists_10030 he
  · exact exists_10031 he
  · exact exists_10032 he
  · exact exists_10033 he
  · exact exists_10034 he
  · exact exists_10035 he
  · exact exists_10036 he
  · exact exists_10037 he
  · exact exists_10038 he
  · exact exists_10039 he
  · exact exists_10040 he
private theorem exists_block_10041_10060 (n : ℕ) (hlo : 10041 ≤ n) (hhi : n ≤ 10060) (he : Even n) :
    (n - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (n + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime := by
  interval_cases n
  · exact exists_10041 he
  · exact exists_10042 he
  · exact exists_10043 he
  · exact exists_10044 he
  · exact exists_10045 he
  · exact exists_10046 he
  · exact exists_10047 he
  · exact exists_10048 he
  · exact exists_10049 he
  · exact exists_10050 he
  · exact exists_10051 he
  · exact exists_10052 he
  · exact exists_10053 he
  · exact exists_10054 he
  · exact exists_10055 he
  · exact exists_10056 he
  · exact exists_10057 he
  · exact exists_10058 he
  · exact exists_10059 he
  · exact exists_10060 he
private theorem exists_block_10061_10080 (n : ℕ) (hlo : 10061 ≤ n) (hhi : n ≤ 10080) (he : Even n) :
    (n - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (n + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime := by
  interval_cases n
  · exact exists_10061 he
  · exact exists_10062 he
  · exact exists_10063 he
  · exact exists_10064 he
  · exact exists_10065 he
  · exact exists_10066 he
  · exact exists_10067 he
  · exact exists_10068 he
  · exact exists_10069 he
  · exact exists_10070 he
  · exact exists_10071 he
  · exact exists_10072 he
  · exact exists_10073 he
  · exact exists_10074 he
  · exact exists_10075 he
  · exact exists_10076 he
  · exact exists_10077 he
  · exact exists_10078 he
  · exact exists_10079 he
  · exact exists_10080 he
private theorem exists_block_10081_10100 (n : ℕ) (hlo : 10081 ≤ n) (hhi : n ≤ 10100) (he : Even n) :
    (n - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (n + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime := by
  interval_cases n
  · exact exists_10081 he
  · exact exists_10082 he
  · exact exists_10083 he
  · exact exists_10084 he
  · exact exists_10085 he
  · exact exists_10086 he
  · exact exists_10087 he
  · exact exists_10088 he
  · exact exists_10089 he
  · exact exists_10090 he
  · exact exists_10091 he
  · exact exists_10092 he
  · exact exists_10093 he
  · exact exists_10094 he
  · exact exists_10095 he
  · exact exists_10096 he
  · exact exists_10097 he
  · exact exists_10098 he
  · exact exists_10099 he
  · exact exists_10100 he
private theorem exists_block_10101_10120 (n : ℕ) (hlo : 10101 ≤ n) (hhi : n ≤ 10120) (he : Even n) :
    (n - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (n + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime := by
  interval_cases n
  · exact exists_10101 he
  · exact exists_10102 he
  · exact exists_10103 he
  · exact exists_10104 he
  · exact exists_10105 he
  · exact exists_10106 he
  · exact exists_10107 he
  · exact exists_10108 he
  · exact exists_10109 he
  · exact exists_10110 he
  · exact exists_10111 he
  · exact exists_10112 he
  · exact exists_10113 he
  · exact exists_10114 he
  · exact exists_10115 he
  · exact exists_10116 he
  · exact exists_10117 he
  · exact exists_10118 he
  · exact exists_10119 he
  · exact exists_10120 he
private theorem exists_block_10121_10140 (n : ℕ) (hlo : 10121 ≤ n) (hhi : n ≤ 10140) (he : Even n) :
    (n - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (n + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime := by
  interval_cases n
  · exact exists_10121 he
  · exact exists_10122 he
  · exact exists_10123 he
  · exact exists_10124 he
  · exact exists_10125 he
  · exact exists_10126 he
  · exact exists_10127 he
  · exact exists_10128 he
  · exact exists_10129 he
  · exact exists_10130 he
  · exact exists_10131 he
  · exact exists_10132 he
  · exact exists_10133 he
  · exact exists_10134 he
  · exact exists_10135 he
  · exact exists_10136 he
  · exact exists_10137 he
  · exact exists_10138 he
  · exact exists_10139 he
  · exact exists_10140 he
private theorem exists_block_10141_10160 (n : ℕ) (hlo : 10141 ≤ n) (hhi : n ≤ 10160) (he : Even n) :
    (n - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (n + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime := by
  interval_cases n
  · exact exists_10141 he
  · exact exists_10142 he
  · exact exists_10143 he
  · exact exists_10144 he
  · exact exists_10145 he
  · exact exists_10146 he
  · exact exists_10147 he
  · exact exists_10148 he
  · exact exists_10149 he
  · exact exists_10150 he
  · exact exists_10151 he
  · exact exists_10152 he
  · exact exists_10153 he
  · exact exists_10154 he
  · exact exists_10155 he
  · exact exists_10156 he
  · exact exists_10157 he
  · exact exists_10158 he
  · exact exists_10159 he
  · exact exists_10160 he
private theorem exists_block_10161_10180 (n : ℕ) (hlo : 10161 ≤ n) (hhi : n ≤ 10180) (he : Even n) :
    (n - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (n + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime := by
  interval_cases n
  · exact exists_10161 he
  · exact exists_10162 he
  · exact exists_10163 he
  · exact exists_10164 he
  · exact exists_10165 he
  · exact exists_10166 he
  · exact exists_10167 he
  · exact exists_10168 he
  · exact exists_10169 he
  · exact exists_10170 he
  · exact exists_10171 he
  · exact exists_10172 he
  · exact exists_10173 he
  · exact exists_10174 he
  · exact exists_10175 he
  · exact exists_10176 he
  · exact exists_10177 he
  · exact exists_10178 he
  · exact exists_10179 he
  · exact exists_10180 he
private theorem exists_block_10181_10200 (n : ℕ) (hlo : 10181 ≤ n) (hhi : n ≤ 10200) (he : Even n) :
    (n - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (n + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime := by
  interval_cases n
  · exact exists_10181 he
  · exact exists_10182 he
  · exact exists_10183 he
  · exact exists_10184 he
  · exact exists_10185 he
  · exact exists_10186 he
  · exact exists_10187 he
  · exact exists_10188 he
  · exact exists_10189 he
  · exact exists_10190 he
  · exact exists_10191 he
  · exact exists_10192 he
  · exact exists_10193 he
  · exact exists_10194 he
  · exact exists_10195 he
  · exact exists_10196 he
  · exact exists_10197 he
  · exact exists_10198 he
  · exact exists_10199 he
  · exact exists_10200 he
private theorem exists_block_10201_10220 (n : ℕ) (hlo : 10201 ≤ n) (hhi : n ≤ 10220) (he : Even n) :
    (n - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (n + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime := by
  interval_cases n
  · exact exists_10201 he
  · exact exists_10202 he
  · exact exists_10203 he
  · exact exists_10204 he
  · exact exists_10205 he
  · exact exists_10206 he
  · exact exists_10207 he
  · exact exists_10208 he
  · exact exists_10209 he
  · exact exists_10210 he
  · exact exists_10211 he
  · exact exists_10212 he
  · exact exists_10213 he
  · exact exists_10214 he
  · exact exists_10215 he
  · exact exists_10216 he
  · exact exists_10217 he
  · exact exists_10218 he
  · exact exists_10219 he
  · exact exists_10220 he
private theorem exists_block_10221_10240 (n : ℕ) (hlo : 10221 ≤ n) (hhi : n ≤ 10240) (he : Even n) :
    (n - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (n + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime := by
  interval_cases n
  · exact exists_10221 he
  · exact exists_10222 he
  · exact exists_10223 he
  · exact exists_10224 he
  · exact exists_10225 he
  · exact exists_10226 he
  · exact exists_10227 he
  · exact exists_10228 he
  · exact exists_10229 he
  · exact exists_10230 he
  · exact exists_10231 he
  · exact exists_10232 he
  · exact exists_10233 he
  · exact exists_10234 he
  · exact exists_10235 he
  · exact exists_10236 he
  · exact exists_10237 he
  · exact exists_10238 he
  · exact exists_10239 he
  · exact exists_10240 he
private theorem exists_block_10241_10260 (n : ℕ) (hlo : 10241 ≤ n) (hhi : n ≤ 10260) (he : Even n) :
    (n - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (n + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime := by
  interval_cases n
  · exact exists_10241 he
  · exact exists_10242 he
  · exact exists_10243 he
  · exact exists_10244 he
  · exact exists_10245 he
  · exact exists_10246 he
  · exact exists_10247 he
  · exact exists_10248 he
  · exact exists_10249 he
  · exact exists_10250 he
  · exact exists_10251 he
  · exact exists_10252 he
  · exact exists_10253 he
  · exact exists_10254 he
  · exact exists_10255 he
  · exact exists_10256 he
  · exact exists_10257 he
  · exact exists_10258 he
  · exact exists_10259 he
  · exact exists_10260 he
private theorem exists_block_10261_10280 (n : ℕ) (hlo : 10261 ≤ n) (hhi : n ≤ 10280) (he : Even n) :
    (n - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (n + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime := by
  interval_cases n
  · exact exists_10261 he
  · exact exists_10262 he
  · exact exists_10263 he
  · exact exists_10264 he
  · exact exists_10265 he
  · exact exists_10266 he
  · exact exists_10267 he
  · exact exists_10268 he
  · exact exists_10269 he
  · exact exists_10270 he
  · exact exists_10271 he
  · exact exists_10272 he
  · exact exists_10273 he
  · exact exists_10274 he
  · exact exists_10275 he
  · exact exists_10276 he
  · exact exists_10277 he
  · exact exists_10278 he
  · exact exists_10279 he
  · exact exists_10280 he
private theorem exists_block_10281_10300 (n : ℕ) (hlo : 10281 ≤ n) (hhi : n ≤ 10300) (he : Even n) :
    (n - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (n + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime := by
  interval_cases n
  · exact exists_10281 he
  · exact exists_10282 he
  · exact exists_10283 he
  · exact exists_10284 he
  · exact exists_10285 he
  · exact exists_10286 he
  · exact exists_10287 he
  · exact exists_10288 he
  · exact exists_10289 he
  · exact exists_10290 he
  · exact exists_10291 he
  · exact exists_10292 he
  · exact exists_10293 he
  · exact exists_10294 he
  · exact exists_10295 he
  · exact exists_10296 he
  · exact exists_10297 he
  · exact exists_10298 he
  · exact exists_10299 he
  · exact exists_10300 he

private theorem exists_of_range (n : ℕ) (hn : 10000 < n) (hN : n ≤ 10300) (he : Even n) :
    (n - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (n + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime := by
  rcases Nat.lt_or_ge n 10021 with h10021 | h10021
  · exact exists_block_10001_10020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h10021) he
  rcases Nat.lt_or_ge n 10041 with h10041 | h10041
  · exact exists_block_10021_10040 n h10021 (Nat.lt_succ_iff.mp h10041) he
  rcases Nat.lt_or_ge n 10061 with h10061 | h10061
  · exact exists_block_10041_10060 n h10041 (Nat.lt_succ_iff.mp h10061) he
  rcases Nat.lt_or_ge n 10081 with h10081 | h10081
  · exact exists_block_10061_10080 n h10061 (Nat.lt_succ_iff.mp h10081) he
  rcases Nat.lt_or_ge n 10101 with h10101 | h10101
  · exact exists_block_10081_10100 n h10081 (Nat.lt_succ_iff.mp h10101) he
  rcases Nat.lt_or_ge n 10121 with h10121 | h10121
  · exact exists_block_10101_10120 n h10101 (Nat.lt_succ_iff.mp h10121) he
  rcases Nat.lt_or_ge n 10141 with h10141 | h10141
  · exact exists_block_10121_10140 n h10121 (Nat.lt_succ_iff.mp h10141) he
  rcases Nat.lt_or_ge n 10161 with h10161 | h10161
  · exact exists_block_10141_10160 n h10141 (Nat.lt_succ_iff.mp h10161) he
  rcases Nat.lt_or_ge n 10181 with h10181 | h10181
  · exact exists_block_10161_10180 n h10161 (Nat.lt_succ_iff.mp h10181) he
  rcases Nat.lt_or_ge n 10201 with h10201 | h10201
  · exact exists_block_10181_10200 n h10181 (Nat.lt_succ_iff.mp h10201) he
  rcases Nat.lt_or_ge n 10221 with h10221 | h10221
  · exact exists_block_10201_10220 n h10201 (Nat.lt_succ_iff.mp h10221) he
  rcases Nat.lt_or_ge n 10241 with h10241 | h10241
  · exact exists_block_10221_10240 n h10221 (Nat.lt_succ_iff.mp h10241) he
  rcases Nat.lt_or_ge n 10261 with h10261 | h10261
  · exact exists_block_10241_10260 n h10241 (Nat.lt_succ_iff.mp h10261) he
  rcases Nat.lt_or_ge n 10281 with h10281 | h10281
  · exact exists_block_10261_10280 n h10261 (Nat.lt_succ_iff.mp h10281) he
  exact exists_block_10281_10300 n h10281 hN he

def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 10300 → Even n → (n - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (n + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 10300 < n → Even n → (n - 1).Prime ∨ ∃ c u : ℕ, 0 < u ∧ 2 < c - u ∧ (c - u).Prime ∧ (c + u).Prime ∧ (n + 1 - 2 * c).Prime ∧ (4 * c - 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN he
  exact exists_of_range n hn hN he

theorem main : H1 → H2 → OMA.R_OeisA234809_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hn he
  rcases Nat.lt_or_ge 10300 n with h | h
  · exact h2 n h he
  · exact h1 n hn h he

end OMA.R_OeisA234809_conjecture_R1_H2_R1_H1_R1_H2_R1
