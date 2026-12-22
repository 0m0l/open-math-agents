import OMAReductions.R_OeisA234809_conjecture_R1_H2_R2_H1_R1
import Mathlib

/-
  Every n with 22000 < n ≤ 22150: if n is even there is m > 0 with m^2/2 ≤ n, n - (2m - 1) and 4m - 1 prime.
  The leftover is every n > 22150.
-/

namespace OMA.R_OeisA234809_conjecture_R1_H2_R2_H1_R1_H4_R1

private theorem exists_22001 (hE : Even 22001) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22001 ∧ (22001 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22002 (hE : Even 22002) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22002 ∧ (22002 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22003 (hE : Even 22003) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22003 ∧ (22003 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22004 (hE : Even 22004) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22004 ∧ (22004 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22005 (hE : Even 22005) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22005 ∧ (22005 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22006 (hE : Even 22006) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22006 ∧ (22006 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22007 (hE : Even 22007) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22007 ∧ (22007 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22008 (hE : Even 22008) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22008 ∧ (22008 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22009 (hE : Even 22009) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22009 ∧ (22009 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22010 (hE : Even 22010) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22010 ∧ (22010 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22011 (hE : Even 22011) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22011 ∧ (22011 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22012 (hE : Even 22012) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22012 ∧ (22012 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22013 (hE : Even 22013) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22013 ∧ (22013 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22014 (hE : Even 22014) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22014 ∧ (22014 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22015 (hE : Even 22015) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22015 ∧ (22015 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22016 (hE : Even 22016) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22016 ∧ (22016 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22017 (hE : Even 22017) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22017 ∧ (22017 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22018 (hE : Even 22018) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22018 ∧ (22018 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22019 (hE : Even 22019) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22019 ∧ (22019 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22020 (hE : Even 22020) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22020 ∧ (22020 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22021 (hE : Even 22021) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22021 ∧ (22021 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22022 (hE : Even 22022) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22022 ∧ (22022 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22023 (hE : Even 22023) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22023 ∧ (22023 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22024 (hE : Even 22024) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22024 ∧ (22024 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22025 (hE : Even 22025) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22025 ∧ (22025 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22026 (hE : Even 22026) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22026 ∧ (22026 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22027 (hE : Even 22027) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22027 ∧ (22027 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22028 (hE : Even 22028) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22028 ∧ (22028 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22029 (hE : Even 22029) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22029 ∧ (22029 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22030 (hE : Even 22030) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22030 ∧ (22030 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22031 (hE : Even 22031) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22031 ∧ (22031 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22032 (hE : Even 22032) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22032 ∧ (22032 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22033 (hE : Even 22033) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22033 ∧ (22033 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22034 (hE : Even 22034) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22034 ∧ (22034 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22035 (hE : Even 22035) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22035 ∧ (22035 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22036 (hE : Even 22036) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22036 ∧ (22036 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22037 (hE : Even 22037) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22037 ∧ (22037 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22038 (hE : Even 22038) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22038 ∧ (22038 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22039 (hE : Even 22039) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22039 ∧ (22039 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22040 (hE : Even 22040) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22040 ∧ (22040 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22041 (hE : Even 22041) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22041 ∧ (22041 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22042 (hE : Even 22042) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22042 ∧ (22042 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22043 (hE : Even 22043) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22043 ∧ (22043 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22044 (hE : Even 22044) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22044 ∧ (22044 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22045 (hE : Even 22045) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22045 ∧ (22045 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22046 (hE : Even 22046) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22046 ∧ (22046 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22047 (hE : Even 22047) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22047 ∧ (22047 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22048 (hE : Even 22048) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22048 ∧ (22048 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22049 (hE : Even 22049) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22049 ∧ (22049 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22050 (hE : Even 22050) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22050 ∧ (22050 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22051 (hE : Even 22051) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22051 ∧ (22051 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22052 (hE : Even 22052) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22052 ∧ (22052 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22053 (hE : Even 22053) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22053 ∧ (22053 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22054 (hE : Even 22054) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22054 ∧ (22054 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22055 (hE : Even 22055) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22055 ∧ (22055 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22056 (hE : Even 22056) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22056 ∧ (22056 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22057 (hE : Even 22057) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22057 ∧ (22057 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22058 (hE : Even 22058) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22058 ∧ (22058 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22059 (hE : Even 22059) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22059 ∧ (22059 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22060 (hE : Even 22060) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22060 ∧ (22060 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22061 (hE : Even 22061) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22061 ∧ (22061 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22062 (hE : Even 22062) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22062 ∧ (22062 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22063 (hE : Even 22063) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22063 ∧ (22063 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22064 (hE : Even 22064) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22064 ∧ (22064 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22065 (hE : Even 22065) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22065 ∧ (22065 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22066 (hE : Even 22066) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22066 ∧ (22066 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22067 (hE : Even 22067) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22067 ∧ (22067 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22068 (hE : Even 22068) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22068 ∧ (22068 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22069 (hE : Even 22069) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22069 ∧ (22069 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22070 (hE : Even 22070) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22070 ∧ (22070 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22071 (hE : Even 22071) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22071 ∧ (22071 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22072 (hE : Even 22072) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22072 ∧ (22072 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22073 (hE : Even 22073) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22073 ∧ (22073 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22074 (hE : Even 22074) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22074 ∧ (22074 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22075 (hE : Even 22075) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22075 ∧ (22075 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22076 (hE : Even 22076) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22076 ∧ (22076 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22077 (hE : Even 22077) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22077 ∧ (22077 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22078 (hE : Even 22078) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22078 ∧ (22078 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22079 (hE : Even 22079) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22079 ∧ (22079 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22080 (hE : Even 22080) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22080 ∧ (22080 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22081 (hE : Even 22081) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22081 ∧ (22081 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22082 (hE : Even 22082) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22082 ∧ (22082 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22083 (hE : Even 22083) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22083 ∧ (22083 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22084 (hE : Even 22084) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22084 ∧ (22084 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22085 (hE : Even 22085) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22085 ∧ (22085 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22086 (hE : Even 22086) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22086 ∧ (22086 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22087 (hE : Even 22087) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22087 ∧ (22087 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22088 (hE : Even 22088) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22088 ∧ (22088 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22089 (hE : Even 22089) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22089 ∧ (22089 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22090 (hE : Even 22090) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22090 ∧ (22090 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22091 (hE : Even 22091) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22091 ∧ (22091 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22092 (hE : Even 22092) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22092 ∧ (22092 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22093 (hE : Even 22093) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22093 ∧ (22093 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22094 (hE : Even 22094) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22094 ∧ (22094 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22095 (hE : Even 22095) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22095 ∧ (22095 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22096 (hE : Even 22096) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22096 ∧ (22096 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22097 (hE : Even 22097) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22097 ∧ (22097 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22098 (hE : Even 22098) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22098 ∧ (22098 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22099 (hE : Even 22099) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22099 ∧ (22099 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22100 (hE : Even 22100) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22100 ∧ (22100 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22101 (hE : Even 22101) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22101 ∧ (22101 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22102 (hE : Even 22102) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22102 ∧ (22102 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22103 (hE : Even 22103) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22103 ∧ (22103 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22104 (hE : Even 22104) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22104 ∧ (22104 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22105 (hE : Even 22105) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22105 ∧ (22105 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22106 (hE : Even 22106) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22106 ∧ (22106 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22107 (hE : Even 22107) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22107 ∧ (22107 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22108 (hE : Even 22108) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22108 ∧ (22108 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22109 (hE : Even 22109) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22109 ∧ (22109 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22110 (hE : Even 22110) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22110 ∧ (22110 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22111 (hE : Even 22111) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22111 ∧ (22111 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22112 (hE : Even 22112) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22112 ∧ (22112 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22113 (hE : Even 22113) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22113 ∧ (22113 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22114 (hE : Even 22114) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22114 ∧ (22114 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22115 (hE : Even 22115) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22115 ∧ (22115 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22116 (hE : Even 22116) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22116 ∧ (22116 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22117 (hE : Even 22117) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22117 ∧ (22117 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22118 (hE : Even 22118) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22118 ∧ (22118 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22119 (hE : Even 22119) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22119 ∧ (22119 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22120 (hE : Even 22120) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22120 ∧ (22120 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22121 (hE : Even 22121) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22121 ∧ (22121 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22122 (hE : Even 22122) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22122 ∧ (22122 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22123 (hE : Even 22123) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22123 ∧ (22123 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22124 (hE : Even 22124) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22124 ∧ (22124 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22125 (hE : Even 22125) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22125 ∧ (22125 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22126 (hE : Even 22126) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22126 ∧ (22126 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22127 (hE : Even 22127) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22127 ∧ (22127 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22128 (hE : Even 22128) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22128 ∧ (22128 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22129 (hE : Even 22129) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22129 ∧ (22129 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22130 (hE : Even 22130) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22130 ∧ (22130 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22131 (hE : Even 22131) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22131 ∧ (22131 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22132 (hE : Even 22132) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22132 ∧ (22132 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22133 (hE : Even 22133) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22133 ∧ (22133 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22134 (hE : Even 22134) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22134 ∧ (22134 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22135 (hE : Even 22135) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22135 ∧ (22135 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22136 (hE : Even 22136) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22136 ∧ (22136 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22137 (hE : Even 22137) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22137 ∧ (22137 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22138 (hE : Even 22138) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22138 ∧ (22138 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22139 (hE : Even 22139) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22139 ∧ (22139 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22140 (hE : Even 22140) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22140 ∧ (22140 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22141 (hE : Even 22141) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22141 ∧ (22141 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22142 (hE : Even 22142) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22142 ∧ (22142 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22143 (hE : Even 22143) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22143 ∧ (22143 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22144 (hE : Even 22144) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22144 ∧ (22144 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22145 (hE : Even 22145) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22145 ∧ (22145 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22146 (hE : Even 22146) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22146 ∧ (22146 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22147 (hE : Even 22147) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22147 ∧ (22147 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22148 (hE : Even 22148) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22148 ∧ (22148 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_22149 (hE : Even 22149) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22149 ∧ (22149 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  absurd hE (by decide)
private theorem exists_22150 (hE : Even 22150) : ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ 22150 ∧ (22150 - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_22001_22020 (n : ℕ) (hlo : 22001 ≤ n) (hhi : n ≤ 22020) (hE : Even n) :
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  interval_cases n
  · exact exists_22001 hE
  · exact exists_22002 hE
  · exact exists_22003 hE
  · exact exists_22004 hE
  · exact exists_22005 hE
  · exact exists_22006 hE
  · exact exists_22007 hE
  · exact exists_22008 hE
  · exact exists_22009 hE
  · exact exists_22010 hE
  · exact exists_22011 hE
  · exact exists_22012 hE
  · exact exists_22013 hE
  · exact exists_22014 hE
  · exact exists_22015 hE
  · exact exists_22016 hE
  · exact exists_22017 hE
  · exact exists_22018 hE
  · exact exists_22019 hE
  · exact exists_22020 hE
private theorem exists_block_22021_22040 (n : ℕ) (hlo : 22021 ≤ n) (hhi : n ≤ 22040) (hE : Even n) :
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  interval_cases n
  · exact exists_22021 hE
  · exact exists_22022 hE
  · exact exists_22023 hE
  · exact exists_22024 hE
  · exact exists_22025 hE
  · exact exists_22026 hE
  · exact exists_22027 hE
  · exact exists_22028 hE
  · exact exists_22029 hE
  · exact exists_22030 hE
  · exact exists_22031 hE
  · exact exists_22032 hE
  · exact exists_22033 hE
  · exact exists_22034 hE
  · exact exists_22035 hE
  · exact exists_22036 hE
  · exact exists_22037 hE
  · exact exists_22038 hE
  · exact exists_22039 hE
  · exact exists_22040 hE
private theorem exists_block_22041_22060 (n : ℕ) (hlo : 22041 ≤ n) (hhi : n ≤ 22060) (hE : Even n) :
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  interval_cases n
  · exact exists_22041 hE
  · exact exists_22042 hE
  · exact exists_22043 hE
  · exact exists_22044 hE
  · exact exists_22045 hE
  · exact exists_22046 hE
  · exact exists_22047 hE
  · exact exists_22048 hE
  · exact exists_22049 hE
  · exact exists_22050 hE
  · exact exists_22051 hE
  · exact exists_22052 hE
  · exact exists_22053 hE
  · exact exists_22054 hE
  · exact exists_22055 hE
  · exact exists_22056 hE
  · exact exists_22057 hE
  · exact exists_22058 hE
  · exact exists_22059 hE
  · exact exists_22060 hE
private theorem exists_block_22061_22080 (n : ℕ) (hlo : 22061 ≤ n) (hhi : n ≤ 22080) (hE : Even n) :
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  interval_cases n
  · exact exists_22061 hE
  · exact exists_22062 hE
  · exact exists_22063 hE
  · exact exists_22064 hE
  · exact exists_22065 hE
  · exact exists_22066 hE
  · exact exists_22067 hE
  · exact exists_22068 hE
  · exact exists_22069 hE
  · exact exists_22070 hE
  · exact exists_22071 hE
  · exact exists_22072 hE
  · exact exists_22073 hE
  · exact exists_22074 hE
  · exact exists_22075 hE
  · exact exists_22076 hE
  · exact exists_22077 hE
  · exact exists_22078 hE
  · exact exists_22079 hE
  · exact exists_22080 hE
private theorem exists_block_22081_22100 (n : ℕ) (hlo : 22081 ≤ n) (hhi : n ≤ 22100) (hE : Even n) :
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  interval_cases n
  · exact exists_22081 hE
  · exact exists_22082 hE
  · exact exists_22083 hE
  · exact exists_22084 hE
  · exact exists_22085 hE
  · exact exists_22086 hE
  · exact exists_22087 hE
  · exact exists_22088 hE
  · exact exists_22089 hE
  · exact exists_22090 hE
  · exact exists_22091 hE
  · exact exists_22092 hE
  · exact exists_22093 hE
  · exact exists_22094 hE
  · exact exists_22095 hE
  · exact exists_22096 hE
  · exact exists_22097 hE
  · exact exists_22098 hE
  · exact exists_22099 hE
  · exact exists_22100 hE
private theorem exists_block_22101_22120 (n : ℕ) (hlo : 22101 ≤ n) (hhi : n ≤ 22120) (hE : Even n) :
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  interval_cases n
  · exact exists_22101 hE
  · exact exists_22102 hE
  · exact exists_22103 hE
  · exact exists_22104 hE
  · exact exists_22105 hE
  · exact exists_22106 hE
  · exact exists_22107 hE
  · exact exists_22108 hE
  · exact exists_22109 hE
  · exact exists_22110 hE
  · exact exists_22111 hE
  · exact exists_22112 hE
  · exact exists_22113 hE
  · exact exists_22114 hE
  · exact exists_22115 hE
  · exact exists_22116 hE
  · exact exists_22117 hE
  · exact exists_22118 hE
  · exact exists_22119 hE
  · exact exists_22120 hE
private theorem exists_block_22121_22140 (n : ℕ) (hlo : 22121 ≤ n) (hhi : n ≤ 22140) (hE : Even n) :
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  interval_cases n
  · exact exists_22121 hE
  · exact exists_22122 hE
  · exact exists_22123 hE
  · exact exists_22124 hE
  · exact exists_22125 hE
  · exact exists_22126 hE
  · exact exists_22127 hE
  · exact exists_22128 hE
  · exact exists_22129 hE
  · exact exists_22130 hE
  · exact exists_22131 hE
  · exact exists_22132 hE
  · exact exists_22133 hE
  · exact exists_22134 hE
  · exact exists_22135 hE
  · exact exists_22136 hE
  · exact exists_22137 hE
  · exact exists_22138 hE
  · exact exists_22139 hE
  · exact exists_22140 hE
private theorem exists_block_22141_22150 (n : ℕ) (hlo : 22141 ≤ n) (hhi : n ≤ 22150) (hE : Even n) :
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  interval_cases n
  · exact exists_22141 hE
  · exact exists_22142 hE
  · exact exists_22143 hE
  · exact exists_22144 hE
  · exact exists_22145 hE
  · exact exists_22146 hE
  · exact exists_22147 hE
  · exact exists_22148 hE
  · exact exists_22149 hE
  · exact exists_22150 hE

private theorem exists_of_range (n : ℕ) (hn : 22000 < n) (hN : n ≤ 22150) (hE : Even n) :
    ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime := by
  rcases Nat.lt_or_ge n 22021 with h22021 | h22021
  · exact exists_block_22001_22020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h22021) hE
  rcases Nat.lt_or_ge n 22041 with h22041 | h22041
  · exact exists_block_22021_22040 n h22021 (Nat.lt_succ_iff.mp h22041) hE
  rcases Nat.lt_or_ge n 22061 with h22061 | h22061
  · exact exists_block_22041_22060 n h22041 (Nat.lt_succ_iff.mp h22061) hE
  rcases Nat.lt_or_ge n 22081 with h22081 | h22081
  · exact exists_block_22061_22080 n h22061 (Nat.lt_succ_iff.mp h22081) hE
  rcases Nat.lt_or_ge n 22101 with h22101 | h22101
  · exact exists_block_22081_22100 n h22081 (Nat.lt_succ_iff.mp h22101) hE
  rcases Nat.lt_or_ge n 22121 with h22121 | h22121
  · exact exists_block_22101_22120 n h22101 (Nat.lt_succ_iff.mp h22121) hE
  rcases Nat.lt_or_ge n 22141 with h22141 | h22141
  · exact exists_block_22121_22140 n h22121 (Nat.lt_succ_iff.mp h22141) hE
  exact exists_block_22141_22150 n h22141 hN hE

def H1 : Prop :=
  ∀ n : ℕ, 22000 < n → n ≤ 22150 → Even n → ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 22150 < n → Even n → ∃ m : ℕ, 0 < m ∧ m ^ 2 / 2 ≤ n ∧ (n - (2 * m - 1)).Prime ∧ (4 * m - 1).Prime

theorem H1_holds : H1 := by
  intro n hn hN hE
  exact exists_of_range n hn hN hE

theorem main : H1 → H2 → OMA.R_OeisA234809_conjecture_R1_H2_R2_H1_R1.H4 := by
  intro h1 h2 n hl hE
  rcases Nat.lt_or_ge 22150 n with h | h
  · exact h2 n h hE
  · exact h1 n hl h hE

end OMA.R_OeisA234809_conjecture_R1_H2_R2_H1_R1_H4_R1
