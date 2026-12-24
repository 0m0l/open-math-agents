import OMAReductions.R_OeisA34693_exists_k_stronger_R1_H2_R1
import Mathlib

/-
  Every m with 200001 ≤ m ≤ 200150: if m is odd some j has (2j + 1)^4 < m^3 and 2m(j + 1) + 1 prime.
  The leftover is every m > 200150.
-/

namespace OMA.R_OeisA34693_exists_k_stronger_R1_H2_R1_H1_R1

private theorem exists_200001 (ho : Odd 200001) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200001 ^ 3 ∧ (2 * 200001 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_200002 (ho : Odd 200002) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200002 ^ 3 ∧ (2 * 200002 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200003 (ho : Odd 200003) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200003 ^ 3 ∧ (2 * 200003 * (j + 1) + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_200004 (ho : Odd 200004) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200004 ^ 3 ∧ (2 * 200004 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200005 (ho : Odd 200005) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200005 ^ 3 ∧ (2 * 200005 * (j + 1) + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_200006 (ho : Odd 200006) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200006 ^ 3 ∧ (2 * 200006 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200007 (ho : Odd 200007) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200007 ^ 3 ∧ (2 * 200007 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_200008 (ho : Odd 200008) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200008 ^ 3 ∧ (2 * 200008 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200009 (ho : Odd 200009) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200009 ^ 3 ∧ (2 * 200009 * (j + 1) + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_200010 (ho : Odd 200010) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200010 ^ 3 ∧ (2 * 200010 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200011 (ho : Odd 200011) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200011 ^ 3 ∧ (2 * 200011 * (j + 1) + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_200012 (ho : Odd 200012) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200012 ^ 3 ∧ (2 * 200012 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200013 (ho : Odd 200013) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200013 ^ 3 ∧ (2 * 200013 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_200014 (ho : Odd 200014) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200014 ^ 3 ∧ (2 * 200014 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200015 (ho : Odd 200015) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200015 ^ 3 ∧ (2 * 200015 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_200016 (ho : Odd 200016) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200016 ^ 3 ∧ (2 * 200016 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200017 (ho : Odd 200017) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200017 ^ 3 ∧ (2 * 200017 * (j + 1) + 1).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_200018 (ho : Odd 200018) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200018 ^ 3 ∧ (2 * 200018 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200019 (ho : Odd 200019) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200019 ^ 3 ∧ (2 * 200019 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_200020 (ho : Odd 200020) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200020 ^ 3 ∧ (2 * 200020 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200021 (ho : Odd 200021) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200021 ^ 3 ∧ (2 * 200021 * (j + 1) + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_200022 (ho : Odd 200022) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200022 ^ 3 ∧ (2 * 200022 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200023 (ho : Odd 200023) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200023 ^ 3 ∧ (2 * 200023 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_200024 (ho : Odd 200024) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200024 ^ 3 ∧ (2 * 200024 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200025 (ho : Odd 200025) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200025 ^ 3 ∧ (2 * 200025 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_200026 (ho : Odd 200026) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200026 ^ 3 ∧ (2 * 200026 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200027 (ho : Odd 200027) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200027 ^ 3 ∧ (2 * 200027 * (j + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_200028 (ho : Odd 200028) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200028 ^ 3 ∧ (2 * 200028 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200029 (ho : Odd 200029) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200029 ^ 3 ∧ (2 * 200029 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_200030 (ho : Odd 200030) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200030 ^ 3 ∧ (2 * 200030 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200031 (ho : Odd 200031) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200031 ^ 3 ∧ (2 * 200031 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_200032 (ho : Odd 200032) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200032 ^ 3 ∧ (2 * 200032 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200033 (ho : Odd 200033) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200033 ^ 3 ∧ (2 * 200033 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_200034 (ho : Odd 200034) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200034 ^ 3 ∧ (2 * 200034 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200035 (ho : Odd 200035) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200035 ^ 3 ∧ (2 * 200035 * (j + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_200036 (ho : Odd 200036) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200036 ^ 3 ∧ (2 * 200036 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200037 (ho : Odd 200037) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200037 ^ 3 ∧ (2 * 200037 * (j + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_200038 (ho : Odd 200038) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200038 ^ 3 ∧ (2 * 200038 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200039 (ho : Odd 200039) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200039 ^ 3 ∧ (2 * 200039 * (j + 1) + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_200040 (ho : Odd 200040) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200040 ^ 3 ∧ (2 * 200040 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200041 (ho : Odd 200041) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200041 ^ 3 ∧ (2 * 200041 * (j + 1) + 1).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_200042 (ho : Odd 200042) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200042 ^ 3 ∧ (2 * 200042 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200043 (ho : Odd 200043) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200043 ^ 3 ∧ (2 * 200043 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_200044 (ho : Odd 200044) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200044 ^ 3 ∧ (2 * 200044 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200045 (ho : Odd 200045) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200045 ^ 3 ∧ (2 * 200045 * (j + 1) + 1).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_200046 (ho : Odd 200046) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200046 ^ 3 ∧ (2 * 200046 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200047 (ho : Odd 200047) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200047 ^ 3 ∧ (2 * 200047 * (j + 1) + 1).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_200048 (ho : Odd 200048) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200048 ^ 3 ∧ (2 * 200048 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200049 (ho : Odd 200049) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200049 ^ 3 ∧ (2 * 200049 * (j + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_200050 (ho : Odd 200050) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200050 ^ 3 ∧ (2 * 200050 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200051 (ho : Odd 200051) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200051 ^ 3 ∧ (2 * 200051 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_200052 (ho : Odd 200052) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200052 ^ 3 ∧ (2 * 200052 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200053 (ho : Odd 200053) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200053 ^ 3 ∧ (2 * 200053 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_200054 (ho : Odd 200054) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200054 ^ 3 ∧ (2 * 200054 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200055 (ho : Odd 200055) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200055 ^ 3 ∧ (2 * 200055 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_200056 (ho : Odd 200056) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200056 ^ 3 ∧ (2 * 200056 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200057 (ho : Odd 200057) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200057 ^ 3 ∧ (2 * 200057 * (j + 1) + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_200058 (ho : Odd 200058) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200058 ^ 3 ∧ (2 * 200058 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200059 (ho : Odd 200059) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200059 ^ 3 ∧ (2 * 200059 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_200060 (ho : Odd 200060) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200060 ^ 3 ∧ (2 * 200060 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200061 (ho : Odd 200061) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200061 ^ 3 ∧ (2 * 200061 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_200062 (ho : Odd 200062) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200062 ^ 3 ∧ (2 * 200062 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200063 (ho : Odd 200063) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200063 ^ 3 ∧ (2 * 200063 * (j + 1) + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_200064 (ho : Odd 200064) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200064 ^ 3 ∧ (2 * 200064 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200065 (ho : Odd 200065) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200065 ^ 3 ∧ (2 * 200065 * (j + 1) + 1).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_200066 (ho : Odd 200066) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200066 ^ 3 ∧ (2 * 200066 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200067 (ho : Odd 200067) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200067 ^ 3 ∧ (2 * 200067 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_200068 (ho : Odd 200068) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200068 ^ 3 ∧ (2 * 200068 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200069 (ho : Odd 200069) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200069 ^ 3 ∧ (2 * 200069 * (j + 1) + 1).Prime :=
  ⟨8, by norm_num, by norm_num⟩
private theorem exists_200070 (ho : Odd 200070) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200070 ^ 3 ∧ (2 * 200070 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200071 (ho : Odd 200071) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200071 ^ 3 ∧ (2 * 200071 * (j + 1) + 1).Prime :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_200072 (ho : Odd 200072) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200072 ^ 3 ∧ (2 * 200072 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200073 (ho : Odd 200073) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200073 ^ 3 ∧ (2 * 200073 * (j + 1) + 1).Prime :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_200074 (ho : Odd 200074) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200074 ^ 3 ∧ (2 * 200074 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200075 (ho : Odd 200075) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200075 ^ 3 ∧ (2 * 200075 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_200076 (ho : Odd 200076) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200076 ^ 3 ∧ (2 * 200076 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200077 (ho : Odd 200077) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200077 ^ 3 ∧ (2 * 200077 * (j + 1) + 1).Prime :=
  ⟨16, by norm_num, by norm_num⟩
private theorem exists_200078 (ho : Odd 200078) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200078 ^ 3 ∧ (2 * 200078 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200079 (ho : Odd 200079) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200079 ^ 3 ∧ (2 * 200079 * (j + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_200080 (ho : Odd 200080) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200080 ^ 3 ∧ (2 * 200080 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200081 (ho : Odd 200081) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200081 ^ 3 ∧ (2 * 200081 * (j + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_200082 (ho : Odd 200082) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200082 ^ 3 ∧ (2 * 200082 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200083 (ho : Odd 200083) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200083 ^ 3 ∧ (2 * 200083 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_200084 (ho : Odd 200084) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200084 ^ 3 ∧ (2 * 200084 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200085 (ho : Odd 200085) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200085 ^ 3 ∧ (2 * 200085 * (j + 1) + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_200086 (ho : Odd 200086) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200086 ^ 3 ∧ (2 * 200086 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200087 (ho : Odd 200087) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200087 ^ 3 ∧ (2 * 200087 * (j + 1) + 1).Prime :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_200088 (ho : Odd 200088) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200088 ^ 3 ∧ (2 * 200088 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200089 (ho : Odd 200089) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200089 ^ 3 ∧ (2 * 200089 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_200090 (ho : Odd 200090) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200090 ^ 3 ∧ (2 * 200090 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200091 (ho : Odd 200091) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200091 ^ 3 ∧ (2 * 200091 * (j + 1) + 1).Prime :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_200092 (ho : Odd 200092) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200092 ^ 3 ∧ (2 * 200092 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200093 (ho : Odd 200093) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200093 ^ 3 ∧ (2 * 200093 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_200094 (ho : Odd 200094) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200094 ^ 3 ∧ (2 * 200094 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200095 (ho : Odd 200095) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200095 ^ 3 ∧ (2 * 200095 * (j + 1) + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_200096 (ho : Odd 200096) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200096 ^ 3 ∧ (2 * 200096 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200097 (ho : Odd 200097) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200097 ^ 3 ∧ (2 * 200097 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_200098 (ho : Odd 200098) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200098 ^ 3 ∧ (2 * 200098 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200099 (ho : Odd 200099) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200099 ^ 3 ∧ (2 * 200099 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_200100 (ho : Odd 200100) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200100 ^ 3 ∧ (2 * 200100 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200101 (ho : Odd 200101) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200101 ^ 3 ∧ (2 * 200101 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_200102 (ho : Odd 200102) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200102 ^ 3 ∧ (2 * 200102 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200103 (ho : Odd 200103) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200103 ^ 3 ∧ (2 * 200103 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_200104 (ho : Odd 200104) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200104 ^ 3 ∧ (2 * 200104 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200105 (ho : Odd 200105) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200105 ^ 3 ∧ (2 * 200105 * (j + 1) + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_200106 (ho : Odd 200106) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200106 ^ 3 ∧ (2 * 200106 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200107 (ho : Odd 200107) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200107 ^ 3 ∧ (2 * 200107 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_200108 (ho : Odd 200108) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200108 ^ 3 ∧ (2 * 200108 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200109 (ho : Odd 200109) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200109 ^ 3 ∧ (2 * 200109 * (j + 1) + 1).Prime :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_200110 (ho : Odd 200110) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200110 ^ 3 ∧ (2 * 200110 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200111 (ho : Odd 200111) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200111 ^ 3 ∧ (2 * 200111 * (j + 1) + 1).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_200112 (ho : Odd 200112) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200112 ^ 3 ∧ (2 * 200112 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200113 (ho : Odd 200113) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200113 ^ 3 ∧ (2 * 200113 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_200114 (ho : Odd 200114) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200114 ^ 3 ∧ (2 * 200114 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200115 (ho : Odd 200115) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200115 ^ 3 ∧ (2 * 200115 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_200116 (ho : Odd 200116) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200116 ^ 3 ∧ (2 * 200116 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200117 (ho : Odd 200117) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200117 ^ 3 ∧ (2 * 200117 * (j + 1) + 1).Prime :=
  ⟨14, by norm_num, by norm_num⟩
private theorem exists_200118 (ho : Odd 200118) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200118 ^ 3 ∧ (2 * 200118 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200119 (ho : Odd 200119) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200119 ^ 3 ∧ (2 * 200119 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_200120 (ho : Odd 200120) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200120 ^ 3 ∧ (2 * 200120 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200121 (ho : Odd 200121) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200121 ^ 3 ∧ (2 * 200121 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_200122 (ho : Odd 200122) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200122 ^ 3 ∧ (2 * 200122 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200123 (ho : Odd 200123) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200123 ^ 3 ∧ (2 * 200123 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_200124 (ho : Odd 200124) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200124 ^ 3 ∧ (2 * 200124 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200125 (ho : Odd 200125) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200125 ^ 3 ∧ (2 * 200125 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_200126 (ho : Odd 200126) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200126 ^ 3 ∧ (2 * 200126 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200127 (ho : Odd 200127) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200127 ^ 3 ∧ (2 * 200127 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_200128 (ho : Odd 200128) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200128 ^ 3 ∧ (2 * 200128 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200129 (ho : Odd 200129) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200129 ^ 3 ∧ (2 * 200129 * (j + 1) + 1).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_200130 (ho : Odd 200130) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200130 ^ 3 ∧ (2 * 200130 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200131 (ho : Odd 200131) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200131 ^ 3 ∧ (2 * 200131 * (j + 1) + 1).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_200132 (ho : Odd 200132) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200132 ^ 3 ∧ (2 * 200132 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200133 (ho : Odd 200133) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200133 ^ 3 ∧ (2 * 200133 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_200134 (ho : Odd 200134) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200134 ^ 3 ∧ (2 * 200134 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200135 (ho : Odd 200135) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200135 ^ 3 ∧ (2 * 200135 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_200136 (ho : Odd 200136) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200136 ^ 3 ∧ (2 * 200136 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200137 (ho : Odd 200137) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200137 ^ 3 ∧ (2 * 200137 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_200138 (ho : Odd 200138) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200138 ^ 3 ∧ (2 * 200138 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200139 (ho : Odd 200139) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200139 ^ 3 ∧ (2 * 200139 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_200140 (ho : Odd 200140) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200140 ^ 3 ∧ (2 * 200140 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200141 (ho : Odd 200141) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200141 ^ 3 ∧ (2 * 200141 * (j + 1) + 1).Prime :=
  ⟨9, by norm_num, by norm_num⟩
private theorem exists_200142 (ho : Odd 200142) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200142 ^ 3 ∧ (2 * 200142 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200143 (ho : Odd 200143) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200143 ^ 3 ∧ (2 * 200143 * (j + 1) + 1).Prime :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_200144 (ho : Odd 200144) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200144 ^ 3 ∧ (2 * 200144 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200145 (ho : Odd 200145) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200145 ^ 3 ∧ (2 * 200145 * (j + 1) + 1).Prime :=
  ⟨0, by norm_num, by norm_num⟩
private theorem exists_200146 (ho : Odd 200146) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200146 ^ 3 ∧ (2 * 200146 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200147 (ho : Odd 200147) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200147 ^ 3 ∧ (2 * 200147 * (j + 1) + 1).Prime :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_200148 (ho : Odd 200148) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200148 ^ 3 ∧ (2 * 200148 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_200149 (ho : Odd 200149) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200149 ^ 3 ∧ (2 * 200149 * (j + 1) + 1).Prime :=
  ⟨10, by norm_num, by norm_num⟩
private theorem exists_200150 (ho : Odd 200150) : ∃ j : ℕ, (2 * j + 1) ^ 4 < 200150 ^ 3 ∧ (2 * 200150 * (j + 1) + 1).Prime :=
  absurd ho (by decide)
private theorem exists_block_200001_200020 (m : ℕ) (hlo : 200001 ≤ m) (hhi : m ≤ 200020) (ho : Odd m) :
    ∃ j : ℕ, (2 * j + 1) ^ 4 < m ^ 3 ∧ (2 * m * (j + 1) + 1).Prime := by
  interval_cases m
  · exact exists_200001 ho
  · exact exists_200002 ho
  · exact exists_200003 ho
  · exact exists_200004 ho
  · exact exists_200005 ho
  · exact exists_200006 ho
  · exact exists_200007 ho
  · exact exists_200008 ho
  · exact exists_200009 ho
  · exact exists_200010 ho
  · exact exists_200011 ho
  · exact exists_200012 ho
  · exact exists_200013 ho
  · exact exists_200014 ho
  · exact exists_200015 ho
  · exact exists_200016 ho
  · exact exists_200017 ho
  · exact exists_200018 ho
  · exact exists_200019 ho
  · exact exists_200020 ho
private theorem exists_block_200021_200040 (m : ℕ) (hlo : 200021 ≤ m) (hhi : m ≤ 200040) (ho : Odd m) :
    ∃ j : ℕ, (2 * j + 1) ^ 4 < m ^ 3 ∧ (2 * m * (j + 1) + 1).Prime := by
  interval_cases m
  · exact exists_200021 ho
  · exact exists_200022 ho
  · exact exists_200023 ho
  · exact exists_200024 ho
  · exact exists_200025 ho
  · exact exists_200026 ho
  · exact exists_200027 ho
  · exact exists_200028 ho
  · exact exists_200029 ho
  · exact exists_200030 ho
  · exact exists_200031 ho
  · exact exists_200032 ho
  · exact exists_200033 ho
  · exact exists_200034 ho
  · exact exists_200035 ho
  · exact exists_200036 ho
  · exact exists_200037 ho
  · exact exists_200038 ho
  · exact exists_200039 ho
  · exact exists_200040 ho
private theorem exists_block_200041_200060 (m : ℕ) (hlo : 200041 ≤ m) (hhi : m ≤ 200060) (ho : Odd m) :
    ∃ j : ℕ, (2 * j + 1) ^ 4 < m ^ 3 ∧ (2 * m * (j + 1) + 1).Prime := by
  interval_cases m
  · exact exists_200041 ho
  · exact exists_200042 ho
  · exact exists_200043 ho
  · exact exists_200044 ho
  · exact exists_200045 ho
  · exact exists_200046 ho
  · exact exists_200047 ho
  · exact exists_200048 ho
  · exact exists_200049 ho
  · exact exists_200050 ho
  · exact exists_200051 ho
  · exact exists_200052 ho
  · exact exists_200053 ho
  · exact exists_200054 ho
  · exact exists_200055 ho
  · exact exists_200056 ho
  · exact exists_200057 ho
  · exact exists_200058 ho
  · exact exists_200059 ho
  · exact exists_200060 ho
private theorem exists_block_200061_200080 (m : ℕ) (hlo : 200061 ≤ m) (hhi : m ≤ 200080) (ho : Odd m) :
    ∃ j : ℕ, (2 * j + 1) ^ 4 < m ^ 3 ∧ (2 * m * (j + 1) + 1).Prime := by
  interval_cases m
  · exact exists_200061 ho
  · exact exists_200062 ho
  · exact exists_200063 ho
  · exact exists_200064 ho
  · exact exists_200065 ho
  · exact exists_200066 ho
  · exact exists_200067 ho
  · exact exists_200068 ho
  · exact exists_200069 ho
  · exact exists_200070 ho
  · exact exists_200071 ho
  · exact exists_200072 ho
  · exact exists_200073 ho
  · exact exists_200074 ho
  · exact exists_200075 ho
  · exact exists_200076 ho
  · exact exists_200077 ho
  · exact exists_200078 ho
  · exact exists_200079 ho
  · exact exists_200080 ho
private theorem exists_block_200081_200100 (m : ℕ) (hlo : 200081 ≤ m) (hhi : m ≤ 200100) (ho : Odd m) :
    ∃ j : ℕ, (2 * j + 1) ^ 4 < m ^ 3 ∧ (2 * m * (j + 1) + 1).Prime := by
  interval_cases m
  · exact exists_200081 ho
  · exact exists_200082 ho
  · exact exists_200083 ho
  · exact exists_200084 ho
  · exact exists_200085 ho
  · exact exists_200086 ho
  · exact exists_200087 ho
  · exact exists_200088 ho
  · exact exists_200089 ho
  · exact exists_200090 ho
  · exact exists_200091 ho
  · exact exists_200092 ho
  · exact exists_200093 ho
  · exact exists_200094 ho
  · exact exists_200095 ho
  · exact exists_200096 ho
  · exact exists_200097 ho
  · exact exists_200098 ho
  · exact exists_200099 ho
  · exact exists_200100 ho
private theorem exists_block_200101_200120 (m : ℕ) (hlo : 200101 ≤ m) (hhi : m ≤ 200120) (ho : Odd m) :
    ∃ j : ℕ, (2 * j + 1) ^ 4 < m ^ 3 ∧ (2 * m * (j + 1) + 1).Prime := by
  interval_cases m
  · exact exists_200101 ho
  · exact exists_200102 ho
  · exact exists_200103 ho
  · exact exists_200104 ho
  · exact exists_200105 ho
  · exact exists_200106 ho
  · exact exists_200107 ho
  · exact exists_200108 ho
  · exact exists_200109 ho
  · exact exists_200110 ho
  · exact exists_200111 ho
  · exact exists_200112 ho
  · exact exists_200113 ho
  · exact exists_200114 ho
  · exact exists_200115 ho
  · exact exists_200116 ho
  · exact exists_200117 ho
  · exact exists_200118 ho
  · exact exists_200119 ho
  · exact exists_200120 ho
private theorem exists_block_200121_200140 (m : ℕ) (hlo : 200121 ≤ m) (hhi : m ≤ 200140) (ho : Odd m) :
    ∃ j : ℕ, (2 * j + 1) ^ 4 < m ^ 3 ∧ (2 * m * (j + 1) + 1).Prime := by
  interval_cases m
  · exact exists_200121 ho
  · exact exists_200122 ho
  · exact exists_200123 ho
  · exact exists_200124 ho
  · exact exists_200125 ho
  · exact exists_200126 ho
  · exact exists_200127 ho
  · exact exists_200128 ho
  · exact exists_200129 ho
  · exact exists_200130 ho
  · exact exists_200131 ho
  · exact exists_200132 ho
  · exact exists_200133 ho
  · exact exists_200134 ho
  · exact exists_200135 ho
  · exact exists_200136 ho
  · exact exists_200137 ho
  · exact exists_200138 ho
  · exact exists_200139 ho
  · exact exists_200140 ho
private theorem exists_block_200141_200150 (m : ℕ) (hlo : 200141 ≤ m) (hhi : m ≤ 200150) (ho : Odd m) :
    ∃ j : ℕ, (2 * j + 1) ^ 4 < m ^ 3 ∧ (2 * m * (j + 1) + 1).Prime := by
  interval_cases m
  · exact exists_200141 ho
  · exact exists_200142 ho
  · exact exists_200143 ho
  · exact exists_200144 ho
  · exact exists_200145 ho
  · exact exists_200146 ho
  · exact exists_200147 ho
  · exact exists_200148 ho
  · exact exists_200149 ho
  · exact exists_200150 ho

private theorem exists_of_range (m : ℕ) (hn : 200000 < m) (hN : m ≤ 200150) (ho : Odd m) :
    ∃ j : ℕ, (2 * j + 1) ^ 4 < m ^ 3 ∧ (2 * m * (j + 1) + 1).Prime := by
  rcases Nat.lt_or_ge m 200021 with h200021 | h200021
  · exact exists_block_200001_200020 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h200021) ho
  rcases Nat.lt_or_ge m 200041 with h200041 | h200041
  · exact exists_block_200021_200040 m h200021 (Nat.lt_succ_iff.mp h200041) ho
  rcases Nat.lt_or_ge m 200061 with h200061 | h200061
  · exact exists_block_200041_200060 m h200041 (Nat.lt_succ_iff.mp h200061) ho
  rcases Nat.lt_or_ge m 200081 with h200081 | h200081
  · exact exists_block_200061_200080 m h200061 (Nat.lt_succ_iff.mp h200081) ho
  rcases Nat.lt_or_ge m 200101 with h200101 | h200101
  · exact exists_block_200081_200100 m h200081 (Nat.lt_succ_iff.mp h200101) ho
  rcases Nat.lt_or_ge m 200121 with h200121 | h200121
  · exact exists_block_200101_200120 m h200101 (Nat.lt_succ_iff.mp h200121) ho
  rcases Nat.lt_or_ge m 200141 with h200141 | h200141
  · exact exists_block_200121_200140 m h200121 (Nat.lt_succ_iff.mp h200141) ho
  exact exists_block_200141_200150 m h200141 hN ho

def H1 : Prop :=
  ∀ m : ℕ, 200000 < m → m ≤ 200150 → Odd m → ∃ j : ℕ, (2 * j + 1) ^ 4 < m ^ 3 ∧ (2 * m * (j + 1) + 1).Prime

def H2 : Prop :=
  ∀ m : ℕ, 200150 < m → Odd m → ∃ j : ℕ, (2 * j + 1) ^ 4 < m ^ 3 ∧ (2 * m * (j + 1) + 1).Prime

theorem H1_holds : H1 := by
  intro m hn hN ho
  exact exists_of_range m hn hN ho

theorem main : H1 → H2 → OMA.R_OeisA34693_exists_k_stronger_R1_H2_R1.H1 := by
  intro h1 h2 m ho hl
  rcases Nat.lt_or_ge 200150 m with h | h
  · exact h2 m h ho
  · exact h1 m hl h ho

end OMA.R_OeisA34693_exists_k_stronger_R1_H2_R1_H1_R1
