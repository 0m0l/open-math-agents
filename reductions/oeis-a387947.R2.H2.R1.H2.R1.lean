import OMAReductions.R_oeis_a387947_R2_H2_R1
import Mathlib

/-
  Every n with 3000 < n ≤ 3150 satisfies the leftover claim H2 of oeis-a387947.R2.H2.R1, by explicit witnesses.
  The leftover is every n > 3150.
-/

namespace OMA.R_oeis_a387947_R2_H2_R1_H2_R1

private theorem exists_3001 (hc0 : 100 < 3001) (hc1 : Even 3001) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3001 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3001 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3001 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3002 (hc0 : 100 < 3002) (hc1 : Even 3002) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3002 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3002 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3002 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3001, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3003 (hc0 : 100 < 3003) (hc1 : Even 3003) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3003 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3003 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3003 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3004 (hc0 : 100 < 3004) (hc1 : Even 3004) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3004 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3004 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3004 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3001, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3005 (hc0 : 100 < 3005) (hc1 : Even 3005) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3005 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3005 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3005 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3006 (hc0 : 100 < 3006) (hc1 : Even 3006) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3006 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3006 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3006 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3001, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3007 (hc0 : 100 < 3007) (hc1 : Even 3007) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3007 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3007 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3007 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3008 (hc0 : 100 < 3008) (hc1 : Even 3008) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3008 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3008 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3008 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨2999, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3009 (hc0 : 100 < 3009) (hc1 : Even 3009) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3009 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3009 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3009 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3010 (hc0 : 100 < 3010) (hc1 : Even 3010) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3010 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3010 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3010 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3001, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3011 (hc0 : 100 < 3011) (hc1 : Even 3011) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3011 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3011 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3011 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3012 (hc0 : 100 < 3012) (hc1 : Even 3012) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3012 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3012 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3012 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3011, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3013 (hc0 : 100 < 3013) (hc1 : Even 3013) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3013 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3013 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3013 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3014 (hc0 : 100 < 3014) (hc1 : Even 3014) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3014 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3014 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3014 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3011, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3015 (hc0 : 100 < 3015) (hc1 : Even 3015) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3015 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3015 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3015 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3016 (hc0 : 100 < 3016) (hc1 : Even 3016) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3016 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3016 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3016 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3011, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3017 (hc0 : 100 < 3017) (hc1 : Even 3017) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3017 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3017 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3017 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3018 (hc0 : 100 < 3018) (hc1 : Even 3018) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3018 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3018 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3018 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3001, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3019 (hc0 : 100 < 3019) (hc1 : Even 3019) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3019 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3019 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3019 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3020 (hc0 : 100 < 3020) (hc1 : Even 3020) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3020 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3020 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3020 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3019, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3021 (hc0 : 100 < 3021) (hc1 : Even 3021) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3021 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3021 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3021 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3022 (hc0 : 100 < 3022) (hc1 : Even 3022) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3022 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3022 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3022 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3019, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3023 (hc0 : 100 < 3023) (hc1 : Even 3023) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3023 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3023 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3023 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3024 (hc0 : 100 < 3024) (hc1 : Even 3024) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3024 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3024 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3024 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3023, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3025 (hc0 : 100 < 3025) (hc1 : Even 3025) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3025 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3025 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3025 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3026 (hc0 : 100 < 3026) (hc1 : Even 3026) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3026 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3026 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3026 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3023, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3027 (hc0 : 100 < 3027) (hc1 : Even 3027) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3027 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3027 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3027 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3028 (hc0 : 100 < 3028) (hc1 : Even 3028) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3028 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3028 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3028 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3023, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3029 (hc0 : 100 < 3029) (hc1 : Even 3029) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3029 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3029 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3029 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3030 (hc0 : 100 < 3030) (hc1 : Even 3030) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3030 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3030 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3030 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3019, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3031 (hc0 : 100 < 3031) (hc1 : Even 3031) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3031 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3031 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3031 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3032 (hc0 : 100 < 3032) (hc1 : Even 3032) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3032 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3032 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3032 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3023, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3033 (hc0 : 100 < 3033) (hc1 : Even 3033) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3033 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3033 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3033 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3034 (hc0 : 100 < 3034) (hc1 : Even 3034) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3034 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3034 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3034 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3023, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3035 (hc0 : 100 < 3035) (hc1 : Even 3035) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3035 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3035 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3035 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3036 (hc0 : 100 < 3036) (hc1 : Even 3036) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3036 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3036 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3036 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3019, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3037 (hc0 : 100 < 3037) (hc1 : Even 3037) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3037 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3037 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3037 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3038 (hc0 : 100 < 3038) (hc1 : Even 3038) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3038 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3038 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3038 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3037, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3039 (hc0 : 100 < 3039) (hc1 : Even 3039) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3039 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3039 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3039 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3040 (hc0 : 100 < 3040) (hc1 : Even 3040) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3040 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3040 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3040 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3037, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3041 (hc0 : 100 < 3041) (hc1 : Even 3041) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3041 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3041 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3041 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3042 (hc0 : 100 < 3042) (hc1 : Even 3042) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3042 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3042 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3042 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3041, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3043 (hc0 : 100 < 3043) (hc1 : Even 3043) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3043 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3043 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3043 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3044 (hc0 : 100 < 3044) (hc1 : Even 3044) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3044 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3044 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3044 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3041, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3045 (hc0 : 100 < 3045) (hc1 : Even 3045) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3045 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3045 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3045 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3046 (hc0 : 100 < 3046) (hc1 : Even 3046) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3046 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3046 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3046 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3041, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3047 (hc0 : 100 < 3047) (hc1 : Even 3047) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3047 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3047 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3047 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3048 (hc0 : 100 < 3048) (hc1 : Even 3048) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3048 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3048 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3048 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3037, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3049 (hc0 : 100 < 3049) (hc1 : Even 3049) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3049 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3049 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3049 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3050 (hc0 : 100 < 3050) (hc1 : Even 3050) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3050 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3050 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3050 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3049, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3051 (hc0 : 100 < 3051) (hc1 : Even 3051) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3051 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3051 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3051 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3052 (hc0 : 100 < 3052) (hc1 : Even 3052) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3052 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3052 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3052 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3049, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3053 (hc0 : 100 < 3053) (hc1 : Even 3053) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3053 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3053 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3053 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3054 (hc0 : 100 < 3054) (hc1 : Even 3054) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3054 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3054 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3054 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3049, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3055 (hc0 : 100 < 3055) (hc1 : Even 3055) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3055 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3055 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3055 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3056 (hc0 : 100 < 3056) (hc1 : Even 3056) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3056 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3056 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3056 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3041, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3057 (hc0 : 100 < 3057) (hc1 : Even 3057) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3057 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3057 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3057 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3058 (hc0 : 100 < 3058) (hc1 : Even 3058) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3058 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3058 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3058 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3049, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3059 (hc0 : 100 < 3059) (hc1 : Even 3059) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3059 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3059 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3059 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3060 (hc0 : 100 < 3060) (hc1 : Even 3060) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3060 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3060 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3060 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3049, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3061 (hc0 : 100 < 3061) (hc1 : Even 3061) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3061 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3061 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3061 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3062 (hc0 : 100 < 3062) (hc1 : Even 3062) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3062 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3062 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3062 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3061, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3063 (hc0 : 100 < 3063) (hc1 : Even 3063) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3063 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3063 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3063 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3064 (hc0 : 100 < 3064) (hc1 : Even 3064) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3064 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3064 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3064 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3061, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3065 (hc0 : 100 < 3065) (hc1 : Even 3065) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3065 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3065 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3065 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3066 (hc0 : 100 < 3066) (hc1 : Even 3066) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3066 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3066 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3066 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3061, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3067 (hc0 : 100 < 3067) (hc1 : Even 3067) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3067 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3067 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3067 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3068 (hc0 : 100 < 3068) (hc1 : Even 3068) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3068 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3068 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3068 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3067, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3069 (hc0 : 100 < 3069) (hc1 : Even 3069) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3069 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3069 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3069 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3070 (hc0 : 100 < 3070) (hc1 : Even 3070) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3070 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3070 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3070 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3067, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3071 (hc0 : 100 < 3071) (hc1 : Even 3071) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3071 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3071 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3071 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3072 (hc0 : 100 < 3072) (hc1 : Even 3072) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3072 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3072 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3072 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3067, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3073 (hc0 : 100 < 3073) (hc1 : Even 3073) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3073 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3073 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3073 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3074 (hc0 : 100 < 3074) (hc1 : Even 3074) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3074 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3074 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3074 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3023, 53, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3075 (hc0 : 100 < 3075) (hc1 : Even 3075) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3075 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3075 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3075 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3076 (hc0 : 100 < 3076) (hc1 : Even 3076) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3076 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3076 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3076 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3067, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3077 (hc0 : 100 < 3077) (hc1 : Even 3077) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3077 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3077 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3077 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3078 (hc0 : 100 < 3078) (hc1 : Even 3078) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3078 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3078 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3078 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3067, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3079 (hc0 : 100 < 3079) (hc1 : Even 3079) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3079 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3079 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3079 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3080 (hc0 : 100 < 3080) (hc1 : Even 3080) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3080 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3080 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3080 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3079, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3081 (hc0 : 100 < 3081) (hc1 : Even 3081) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3081 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3081 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3081 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3082 (hc0 : 100 < 3082) (hc1 : Even 3082) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3082 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3082 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3082 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3079, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3083 (hc0 : 100 < 3083) (hc1 : Even 3083) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3083 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3083 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3083 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3084 (hc0 : 100 < 3084) (hc1 : Even 3084) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3084 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3084 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3084 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3083, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3085 (hc0 : 100 < 3085) (hc1 : Even 3085) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3085 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3085 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3085 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3086 (hc0 : 100 < 3086) (hc1 : Even 3086) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3086 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3086 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3086 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3083, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3087 (hc0 : 100 < 3087) (hc1 : Even 3087) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3087 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3087 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3087 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3088 (hc0 : 100 < 3088) (hc1 : Even 3088) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3088 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3088 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3088 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3083, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3089 (hc0 : 100 < 3089) (hc1 : Even 3089) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3089 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3089 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3089 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3090 (hc0 : 100 < 3090) (hc1 : Even 3090) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3090 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3090 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3090 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3089, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3091 (hc0 : 100 < 3091) (hc1 : Even 3091) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3091 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3091 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3091 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3092 (hc0 : 100 < 3092) (hc1 : Even 3092) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3092 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3092 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3092 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3089, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3093 (hc0 : 100 < 3093) (hc1 : Even 3093) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3093 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3093 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3093 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3094 (hc0 : 100 < 3094) (hc1 : Even 3094) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3094 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3094 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3094 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3089, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3095 (hc0 : 100 < 3095) (hc1 : Even 3095) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3095 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3095 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3095 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3096 (hc0 : 100 < 3096) (hc1 : Even 3096) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3096 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3096 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3096 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3079, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3097 (hc0 : 100 < 3097) (hc1 : Even 3097) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3097 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3097 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3097 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3098 (hc0 : 100 < 3098) (hc1 : Even 3098) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3098 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3098 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3098 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3089, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3099 (hc0 : 100 < 3099) (hc1 : Even 3099) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3099 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3099 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3099 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3100 (hc0 : 100 < 3100) (hc1 : Even 3100) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3100 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3100 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3100 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3089, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3101 (hc0 : 100 < 3101) (hc1 : Even 3101) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3101 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3101 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3101 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3102 (hc0 : 100 < 3102) (hc1 : Even 3102) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3102 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3102 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3102 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3067, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3103 (hc0 : 100 < 3103) (hc1 : Even 3103) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3103 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3103 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3103 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3104 (hc0 : 100 < 3104) (hc1 : Even 3104) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3104 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3104 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3104 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3089, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3105 (hc0 : 100 < 3105) (hc1 : Even 3105) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3105 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3105 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3105 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3106 (hc0 : 100 < 3106) (hc1 : Even 3106) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3106 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3106 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3106 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3089, 19, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3107 (hc0 : 100 < 3107) (hc1 : Even 3107) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3107 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3107 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3107 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3108 (hc0 : 100 < 3108) (hc1 : Even 3108) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3108 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3108 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3108 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3079, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3109 (hc0 : 100 < 3109) (hc1 : Even 3109) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3109 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3109 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3109 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3110 (hc0 : 100 < 3110) (hc1 : Even 3110) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3110 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3110 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3110 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3109, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3111 (hc0 : 100 < 3111) (hc1 : Even 3111) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3111 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3111 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3111 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3112 (hc0 : 100 < 3112) (hc1 : Even 3112) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3112 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3112 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3112 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3109, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3113 (hc0 : 100 < 3113) (hc1 : Even 3113) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3113 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3113 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3113 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3114 (hc0 : 100 < 3114) (hc1 : Even 3114) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3114 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3114 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3114 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3109, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3115 (hc0 : 100 < 3115) (hc1 : Even 3115) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3115 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3115 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3115 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3116 (hc0 : 100 < 3116) (hc1 : Even 3116) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3116 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3116 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3116 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3089, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3117 (hc0 : 100 < 3117) (hc1 : Even 3117) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3117 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3117 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3117 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3118 (hc0 : 100 < 3118) (hc1 : Even 3118) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3118 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3118 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3118 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3109, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3119 (hc0 : 100 < 3119) (hc1 : Even 3119) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3119 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3119 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3119 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3120 (hc0 : 100 < 3120) (hc1 : Even 3120) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3120 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3120 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3120 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3119, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3121 (hc0 : 100 < 3121) (hc1 : Even 3121) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3121 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3121 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3121 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3122 (hc0 : 100 < 3122) (hc1 : Even 3122) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3122 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3122 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3122 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3121, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3123 (hc0 : 100 < 3123) (hc1 : Even 3123) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3123 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3123 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3123 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3124 (hc0 : 100 < 3124) (hc1 : Even 3124) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3124 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3124 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3124 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3121, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3125 (hc0 : 100 < 3125) (hc1 : Even 3125) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3125 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3125 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3125 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3126 (hc0 : 100 < 3126) (hc1 : Even 3126) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3126 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3126 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3126 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3121, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3127 (hc0 : 100 < 3127) (hc1 : Even 3127) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3127 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3127 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3127 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3128 (hc0 : 100 < 3128) (hc1 : Even 3128) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3128 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3128 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3128 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3119, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3129 (hc0 : 100 < 3129) (hc1 : Even 3129) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3129 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3129 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3129 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3130 (hc0 : 100 < 3130) (hc1 : Even 3130) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3130 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3130 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3130 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3121, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3131 (hc0 : 100 < 3131) (hc1 : Even 3131) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3131 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3131 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3131 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3132 (hc0 : 100 < 3132) (hc1 : Even 3132) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3132 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3132 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3132 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3121, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3133 (hc0 : 100 < 3133) (hc1 : Even 3133) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3133 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3133 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3133 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3134 (hc0 : 100 < 3134) (hc1 : Even 3134) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3134 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3134 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3134 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3119, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3135 (hc0 : 100 < 3135) (hc1 : Even 3135) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3135 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3135 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3135 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3136 (hc0 : 100 < 3136) (hc1 : Even 3136) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3136 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3136 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3136 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3121, 17, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3137 (hc0 : 100 < 3137) (hc1 : Even 3137) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3137 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3137 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3137 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3138 (hc0 : 100 < 3138) (hc1 : Even 3138) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3138 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3138 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3138 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3137, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3139 (hc0 : 100 < 3139) (hc1 : Even 3139) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3139 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3139 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3139 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3140 (hc0 : 100 < 3140) (hc1 : Even 3140) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3140 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3140 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3140 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3137, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3141 (hc0 : 100 < 3141) (hc1 : Even 3141) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3141 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3141 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3141 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3142 (hc0 : 100 < 3142) (hc1 : Even 3142) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3142 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3142 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3142 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3137, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3143 (hc0 : 100 < 3143) (hc1 : Even 3143) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3143 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3143 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3143 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3144 (hc0 : 100 < 3144) (hc1 : Even 3144) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3144 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3144 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3144 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3109, 37, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3145 (hc0 : 100 < 3145) (hc1 : Even 3145) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3145 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3145 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3145 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3146 (hc0 : 100 < 3146) (hc1 : Even 3146) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3146 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3146 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3146 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3137, 11, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3147 (hc0 : 100 < 3147) (hc1 : Even 3147) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3147 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3147 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3147 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3148 (hc0 : 100 < 3148) (hc1 : Even 3148) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3148 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3148 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3148 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3137, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_3149 (hc0 : 100 < 3149) (hc1 : Even 3149) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3149 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3149 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3149 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_3150 (hc0 : 100 < 3150) (hc1 : Even 3150) (hc2 : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = 3150 + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ 3150 = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ 3150 ∧ d ∣ r - s ∧ e ∣ r + s - 2 :=
  by exact absurd ⟨3121, 31, by norm_num, by norm_num, by norm_num, by norm_num⟩ hc2
private theorem exists_block_3001_3020 (n : ℕ) (hlo : 3001 ≤ n) (hhi : n ≤ 3020) (hc0p : 100 < n) (hc1p : Even n) (hc2p : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2 := by
  interval_cases n
  · exact exists_3001 hc0p hc1p hc2p
  · exact exists_3002 hc0p hc1p hc2p
  · exact exists_3003 hc0p hc1p hc2p
  · exact exists_3004 hc0p hc1p hc2p
  · exact exists_3005 hc0p hc1p hc2p
  · exact exists_3006 hc0p hc1p hc2p
  · exact exists_3007 hc0p hc1p hc2p
  · exact exists_3008 hc0p hc1p hc2p
  · exact exists_3009 hc0p hc1p hc2p
  · exact exists_3010 hc0p hc1p hc2p
  · exact exists_3011 hc0p hc1p hc2p
  · exact exists_3012 hc0p hc1p hc2p
  · exact exists_3013 hc0p hc1p hc2p
  · exact exists_3014 hc0p hc1p hc2p
  · exact exists_3015 hc0p hc1p hc2p
  · exact exists_3016 hc0p hc1p hc2p
  · exact exists_3017 hc0p hc1p hc2p
  · exact exists_3018 hc0p hc1p hc2p
  · exact exists_3019 hc0p hc1p hc2p
  · exact exists_3020 hc0p hc1p hc2p
private theorem exists_block_3021_3040 (n : ℕ) (hlo : 3021 ≤ n) (hhi : n ≤ 3040) (hc0p : 100 < n) (hc1p : Even n) (hc2p : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2 := by
  interval_cases n
  · exact exists_3021 hc0p hc1p hc2p
  · exact exists_3022 hc0p hc1p hc2p
  · exact exists_3023 hc0p hc1p hc2p
  · exact exists_3024 hc0p hc1p hc2p
  · exact exists_3025 hc0p hc1p hc2p
  · exact exists_3026 hc0p hc1p hc2p
  · exact exists_3027 hc0p hc1p hc2p
  · exact exists_3028 hc0p hc1p hc2p
  · exact exists_3029 hc0p hc1p hc2p
  · exact exists_3030 hc0p hc1p hc2p
  · exact exists_3031 hc0p hc1p hc2p
  · exact exists_3032 hc0p hc1p hc2p
  · exact exists_3033 hc0p hc1p hc2p
  · exact exists_3034 hc0p hc1p hc2p
  · exact exists_3035 hc0p hc1p hc2p
  · exact exists_3036 hc0p hc1p hc2p
  · exact exists_3037 hc0p hc1p hc2p
  · exact exists_3038 hc0p hc1p hc2p
  · exact exists_3039 hc0p hc1p hc2p
  · exact exists_3040 hc0p hc1p hc2p
private theorem exists_block_3041_3060 (n : ℕ) (hlo : 3041 ≤ n) (hhi : n ≤ 3060) (hc0p : 100 < n) (hc1p : Even n) (hc2p : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2 := by
  interval_cases n
  · exact exists_3041 hc0p hc1p hc2p
  · exact exists_3042 hc0p hc1p hc2p
  · exact exists_3043 hc0p hc1p hc2p
  · exact exists_3044 hc0p hc1p hc2p
  · exact exists_3045 hc0p hc1p hc2p
  · exact exists_3046 hc0p hc1p hc2p
  · exact exists_3047 hc0p hc1p hc2p
  · exact exists_3048 hc0p hc1p hc2p
  · exact exists_3049 hc0p hc1p hc2p
  · exact exists_3050 hc0p hc1p hc2p
  · exact exists_3051 hc0p hc1p hc2p
  · exact exists_3052 hc0p hc1p hc2p
  · exact exists_3053 hc0p hc1p hc2p
  · exact exists_3054 hc0p hc1p hc2p
  · exact exists_3055 hc0p hc1p hc2p
  · exact exists_3056 hc0p hc1p hc2p
  · exact exists_3057 hc0p hc1p hc2p
  · exact exists_3058 hc0p hc1p hc2p
  · exact exists_3059 hc0p hc1p hc2p
  · exact exists_3060 hc0p hc1p hc2p
private theorem exists_block_3061_3080 (n : ℕ) (hlo : 3061 ≤ n) (hhi : n ≤ 3080) (hc0p : 100 < n) (hc1p : Even n) (hc2p : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2 := by
  interval_cases n
  · exact exists_3061 hc0p hc1p hc2p
  · exact exists_3062 hc0p hc1p hc2p
  · exact exists_3063 hc0p hc1p hc2p
  · exact exists_3064 hc0p hc1p hc2p
  · exact exists_3065 hc0p hc1p hc2p
  · exact exists_3066 hc0p hc1p hc2p
  · exact exists_3067 hc0p hc1p hc2p
  · exact exists_3068 hc0p hc1p hc2p
  · exact exists_3069 hc0p hc1p hc2p
  · exact exists_3070 hc0p hc1p hc2p
  · exact exists_3071 hc0p hc1p hc2p
  · exact exists_3072 hc0p hc1p hc2p
  · exact exists_3073 hc0p hc1p hc2p
  · exact exists_3074 hc0p hc1p hc2p
  · exact exists_3075 hc0p hc1p hc2p
  · exact exists_3076 hc0p hc1p hc2p
  · exact exists_3077 hc0p hc1p hc2p
  · exact exists_3078 hc0p hc1p hc2p
  · exact exists_3079 hc0p hc1p hc2p
  · exact exists_3080 hc0p hc1p hc2p
private theorem exists_block_3081_3100 (n : ℕ) (hlo : 3081 ≤ n) (hhi : n ≤ 3100) (hc0p : 100 < n) (hc1p : Even n) (hc2p : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2 := by
  interval_cases n
  · exact exists_3081 hc0p hc1p hc2p
  · exact exists_3082 hc0p hc1p hc2p
  · exact exists_3083 hc0p hc1p hc2p
  · exact exists_3084 hc0p hc1p hc2p
  · exact exists_3085 hc0p hc1p hc2p
  · exact exists_3086 hc0p hc1p hc2p
  · exact exists_3087 hc0p hc1p hc2p
  · exact exists_3088 hc0p hc1p hc2p
  · exact exists_3089 hc0p hc1p hc2p
  · exact exists_3090 hc0p hc1p hc2p
  · exact exists_3091 hc0p hc1p hc2p
  · exact exists_3092 hc0p hc1p hc2p
  · exact exists_3093 hc0p hc1p hc2p
  · exact exists_3094 hc0p hc1p hc2p
  · exact exists_3095 hc0p hc1p hc2p
  · exact exists_3096 hc0p hc1p hc2p
  · exact exists_3097 hc0p hc1p hc2p
  · exact exists_3098 hc0p hc1p hc2p
  · exact exists_3099 hc0p hc1p hc2p
  · exact exists_3100 hc0p hc1p hc2p
private theorem exists_block_3101_3120 (n : ℕ) (hlo : 3101 ≤ n) (hhi : n ≤ 3120) (hc0p : 100 < n) (hc1p : Even n) (hc2p : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2 := by
  interval_cases n
  · exact exists_3101 hc0p hc1p hc2p
  · exact exists_3102 hc0p hc1p hc2p
  · exact exists_3103 hc0p hc1p hc2p
  · exact exists_3104 hc0p hc1p hc2p
  · exact exists_3105 hc0p hc1p hc2p
  · exact exists_3106 hc0p hc1p hc2p
  · exact exists_3107 hc0p hc1p hc2p
  · exact exists_3108 hc0p hc1p hc2p
  · exact exists_3109 hc0p hc1p hc2p
  · exact exists_3110 hc0p hc1p hc2p
  · exact exists_3111 hc0p hc1p hc2p
  · exact exists_3112 hc0p hc1p hc2p
  · exact exists_3113 hc0p hc1p hc2p
  · exact exists_3114 hc0p hc1p hc2p
  · exact exists_3115 hc0p hc1p hc2p
  · exact exists_3116 hc0p hc1p hc2p
  · exact exists_3117 hc0p hc1p hc2p
  · exact exists_3118 hc0p hc1p hc2p
  · exact exists_3119 hc0p hc1p hc2p
  · exact exists_3120 hc0p hc1p hc2p
private theorem exists_block_3121_3140 (n : ℕ) (hlo : 3121 ≤ n) (hhi : n ≤ 3140) (hc0p : 100 < n) (hc1p : Even n) (hc2p : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2 := by
  interval_cases n
  · exact exists_3121 hc0p hc1p hc2p
  · exact exists_3122 hc0p hc1p hc2p
  · exact exists_3123 hc0p hc1p hc2p
  · exact exists_3124 hc0p hc1p hc2p
  · exact exists_3125 hc0p hc1p hc2p
  · exact exists_3126 hc0p hc1p hc2p
  · exact exists_3127 hc0p hc1p hc2p
  · exact exists_3128 hc0p hc1p hc2p
  · exact exists_3129 hc0p hc1p hc2p
  · exact exists_3130 hc0p hc1p hc2p
  · exact exists_3131 hc0p hc1p hc2p
  · exact exists_3132 hc0p hc1p hc2p
  · exact exists_3133 hc0p hc1p hc2p
  · exact exists_3134 hc0p hc1p hc2p
  · exact exists_3135 hc0p hc1p hc2p
  · exact exists_3136 hc0p hc1p hc2p
  · exact exists_3137 hc0p hc1p hc2p
  · exact exists_3138 hc0p hc1p hc2p
  · exact exists_3139 hc0p hc1p hc2p
  · exact exists_3140 hc0p hc1p hc2p
private theorem exists_block_3141_3150 (n : ℕ) (hlo : 3141 ≤ n) (hhi : n ≤ 3150) (hc0p : 100 < n) (hc1p : Even n) (hc2p : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2 := by
  interval_cases n
  · exact exists_3141 hc0p hc1p hc2p
  · exact exists_3142 hc0p hc1p hc2p
  · exact exists_3143 hc0p hc1p hc2p
  · exact exists_3144 hc0p hc1p hc2p
  · exact exists_3145 hc0p hc1p hc2p
  · exact exists_3146 hc0p hc1p hc2p
  · exact exists_3147 hc0p hc1p hc2p
  · exact exists_3148 hc0p hc1p hc2p
  · exact exists_3149 hc0p hc1p hc2p
  · exact exists_3150 hc0p hc1p hc2p

private theorem exists_of_range (n : ℕ) (hn : 3000 < n) (hN : n ≤ 3150) (hc0p : 100 < n) (hc1p : Even n) (hc2p : (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2)) :
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2 := by
  rcases Nat.lt_or_ge n 3021 with h3021 | h3021
  · exact exists_block_3001_3020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h3021) hc0p hc1p hc2p
  rcases Nat.lt_or_ge n 3041 with h3041 | h3041
  · exact exists_block_3021_3040 n h3021 (Nat.lt_succ_iff.mp h3041) hc0p hc1p hc2p
  rcases Nat.lt_or_ge n 3061 with h3061 | h3061
  · exact exists_block_3041_3060 n h3041 (Nat.lt_succ_iff.mp h3061) hc0p hc1p hc2p
  rcases Nat.lt_or_ge n 3081 with h3081 | h3081
  · exact exists_block_3061_3080 n h3061 (Nat.lt_succ_iff.mp h3081) hc0p hc1p hc2p
  rcases Nat.lt_or_ge n 3101 with h3101 | h3101
  · exact exists_block_3081_3100 n h3081 (Nat.lt_succ_iff.mp h3101) hc0p hc1p hc2p
  rcases Nat.lt_or_ge n 3121 with h3121 | h3121
  · exact exists_block_3101_3120 n h3101 (Nat.lt_succ_iff.mp h3121) hc0p hc1p hc2p
  rcases Nat.lt_or_ge n 3141 with h3141 | h3141
  · exact exists_block_3121_3140 n h3121 (Nat.lt_succ_iff.mp h3141) hc0p hc1p hc2p
  exact exists_block_3141_3150 n h3141 hN hc0p hc1p hc2p

def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 3150 → 100 < n → Even n → (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2) →
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2

def H2 : Prop :=
  ∀ n : ℕ, 3150 < n → 100 < n → Even n → (¬ ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ s < r ∧ r + s = n + 2) →
    ∃ d e r s : ℕ, 1 < d ∧ 1 < e ∧ n = d * e ∧ r.Prime ∧ s.Prime ∧
      2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2

theorem H1_holds : H1 := by
  intro n hn hN hc0p hc1p hc2p
  exact exists_of_range n hn hN hc0p hc1p hc2p

theorem main : H1 → H2 → OMA.R_oeis_a387947_R2_H2_R1.H2 := by
  intro h1 h2 n hc0p hc1p hc2p hn
  rcases Nat.lt_or_ge 3150 n with h | h
  · exact h2 n h hc0p hc1p hc2p
  · exact h1 n hn h hc0p hc1p hc2p

end OMA.R_oeis_a387947_R2_H2_R1_H2_R1
