import OMAReductions.R_oeis_a242442_R1_H2_R1
import Mathlib

/-
  Every n with 2000 < n ≤ 2150 satisfies the leftover claim H2 of oeis-a242442.R1.H2.R1, by explicit witnesses.
  The leftover is every n > 2150.
-/

namespace OMA.R_oeis_a242442_R1_H2_R1_H2_R1

private theorem exists_2001 (hc0 : 128 < 2001) (hc1 : 2001 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2001 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2002 (hc0 : 128 < 2002) (hc1 : 2002 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2002 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨121, 11, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2003 (hc0 : 128 < 2003) (hc1 : 2003 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2003 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2004 (hc0 : 128 < 2004) (hc1 : 2004 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2004 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨105, 25, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2005 (hc0 : 128 < 2005) (hc1 : 2005 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2005 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2006 (hc0 : 128 < 2006) (hc1 : 2006 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2006 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨79, 35, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2007 (hc0 : 128 < 2007) (hc1 : 2007 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2007 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2008 (hc0 : 128 < 2008) (hc1 : 2008 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2008 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨105, 25, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2009 (hc0 : 128 < 2009) (hc1 : 2009 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2009 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2010 (hc0 : 128 < 2010) (hc1 : 2010 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2010 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨79, 35, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2011 (hc0 : 128 < 2011) (hc1 : 2011 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2011 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2012 (hc0 : 128 < 2012) (hc1 : 2012 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2012 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨117, 17, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2013 (hc0 : 128 < 2013) (hc1 : 2013 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2013 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2014 (hc0 : 128 < 2014) (hc1 : 2014 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2014 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨125, 7, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2015 (hc0 : 128 < 2015) (hc1 : 2015 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2015 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2016 (hc0 : 128 < 2016) (hc1 : 2016 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2016 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨101, 27, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2017 (hc0 : 128 < 2017) (hc1 : 2017 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2017 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2018 (hc0 : 128 < 2018) (hc1 : 2018 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2018 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨127, 1, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2019 (hc0 : 128 < 2019) (hc1 : 2019 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2019 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2020 (hc0 : 128 < 2020) (hc1 : 2020 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2020 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨33, 43, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2021 (hc0 : 128 < 2021) (hc1 : 2021 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2021 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2022 (hc0 : 128 < 2022) (hc1 : 2022 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2022 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨127, 1, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2023 (hc0 : 128 < 2023) (hc1 : 2023 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2023 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2024 (hc0 : 128 < 2024) (hc1 : 2024 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2024 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨123, 11, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2025 (hc0 : 128 < 2025) (hc1 : 2025 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2025 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2026 (hc0 : 128 < 2026) (hc1 : 2026 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2026 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨127, 3, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2027 (hc0 : 128 < 2027) (hc1 : 2027 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2027 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2028 (hc0 : 128 < 2028) (hc1 : 2028 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2028 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨51, 41, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2029 (hc0 : 128 < 2029) (hc1 : 2029 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2029 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2030 (hc0 : 128 < 2030) (hc1 : 2030 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2030 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨127, 3, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2031 (hc0 : 128 < 2031) (hc1 : 2031 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2031 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2032 (hc0 : 128 < 2032) (hc1 : 2032 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2032 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨7, 45, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2033 (hc0 : 128 < 2033) (hc1 : 2033 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2033 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2034 (hc0 : 128 < 2034) (hc1 : 2034 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2034 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨123, 11, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2035 (hc0 : 128 < 2035) (hc1 : 2035 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2035 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2036 (hc0 : 128 < 2036) (hc1 : 2036 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2036 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨87, 33, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2037 (hc0 : 128 < 2037) (hc1 : 2037 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2037 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2038 (hc0 : 128 < 2038) (hc1 : 2038 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2038 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨113, 21, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2039 (hc0 : 128 < 2039) (hc1 : 2039 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2039 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2040 (hc0 : 128 < 2040) (hc1 : 2040 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2040 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨39, 43, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2041 (hc0 : 128 < 2041) (hc1 : 2041 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2041 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2042 (hc0 : 128 < 2042) (hc1 : 2042 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2042 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨127, 5, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2043 (hc0 : 128 < 2043) (hc1 : 2043 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2043 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2044 (hc0 : 128 < 2044) (hc1 : 2044 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2044 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨39, 43, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2045 (hc0 : 128 < 2045) (hc1 : 2045 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2045 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2046 (hc0 : 128 < 2046) (hc1 : 2046 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2046 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨81, 35, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2047 (hc0 : 128 < 2047) (hc1 : 2047 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2047 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2048 (hc0 : 128 < 2048) (hc1 : 2048 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2048 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨3, 45, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2049 (hc0 : 128 < 2049) (hc1 : 2049 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2049 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2050 (hc0 : 128 < 2050) (hc1 : 2050 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2050 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨65, 39, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2051 (hc0 : 128 < 2051) (hc1 : 2051 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2051 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2052 (hc0 : 128 < 2052) (hc1 : 2052 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2052 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨11, 45, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2053 (hc0 : 128 < 2053) (hc1 : 2053 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2053 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2054 (hc0 : 128 < 2054) (hc1 : 2054 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2054 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨15, 45, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2055 (hc0 : 128 < 2055) (hc1 : 2055 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2055 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2056 (hc0 : 128 < 2056) (hc1 : 2056 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2056 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨121, 15, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2057 (hc0 : 128 < 2057) (hc1 : 2057 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2057 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2058 (hc0 : 128 < 2058) (hc1 : 2058 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2058 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨15, 45, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2059 (hc0 : 128 < 2059) (hc1 : 2059 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2059 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2060 (hc0 : 128 < 2060) (hc1 : 2060 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2060 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨119, 17, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2061 (hc0 : 128 < 2061) (hc1 : 2061 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2061 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2062 (hc0 : 128 < 2062) (hc1 : 2062 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2062 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨17, 45, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2063 (hc0 : 128 < 2063) (hc1 : 2063 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2063 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2064 (hc0 : 128 < 2064) (hc1 : 2064 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2064 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨119, 17, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2065 (hc0 : 128 < 2065) (hc1 : 2065 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2065 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2066 (hc0 : 128 < 2066) (hc1 : 2066 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2066 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨127, 7, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2067 (hc0 : 128 < 2067) (hc1 : 2067 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2067 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2068 (hc0 : 128 < 2068) (hc1 : 2068 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2068 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨107, 25, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2069 (hc0 : 128 < 2069) (hc1 : 2069 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2069 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2070 (hc0 : 128 < 2070) (hc1 : 2070 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2070 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨111, 23, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2071 (hc0 : 128 < 2071) (hc1 : 2071 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2071 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2072 (hc0 : 128 < 2072) (hc1 : 2072 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2072 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨123, 13, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2073 (hc0 : 128 < 2073) (hc1 : 2073 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2073 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2074 (hc0 : 128 < 2074) (hc1 : 2074 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2074 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨111, 23, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2075 (hc0 : 128 < 2075) (hc1 : 2075 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2075 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2076 (hc0 : 128 < 2076) (hc1 : 2076 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2076 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨127, 5, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2077 (hc0 : 128 < 2077) (hc1 : 2077 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2077 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2078 (hc0 : 128 < 2078) (hc1 : 2078 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2078 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨99, 29, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2079 (hc0 : 128 < 2079) (hc1 : 2079 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2079 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2080 (hc0 : 128 < 2080) (hc1 : 2080 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2080 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨89, 33, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2081 (hc0 : 128 < 2081) (hc1 : 2081 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2081 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2082 (hc0 : 128 < 2082) (hc1 : 2082 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2082 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨129, 1, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2083 (hc0 : 128 < 2083) (hc1 : 2083 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2083 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2084 (hc0 : 128 < 2084) (hc1 : 2084 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2084 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨89, 33, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2085 (hc0 : 128 < 2085) (hc1 : 2085 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2085 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2086 (hc0 : 128 < 2086) (hc1 : 2086 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2086 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨129, 1, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2087 (hc0 : 128 < 2087) (hc1 : 2087 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2087 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2088 (hc0 : 128 < 2088) (hc1 : 2088 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2088 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨57, 41, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2089 (hc0 : 128 < 2089) (hc1 : 2089 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2089 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2090 (hc0 : 128 < 2090) (hc1 : 2090 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2090 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨129, 3, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2091 (hc0 : 128 < 2091) (hc1 : 2091 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2091 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2092 (hc0 : 128 < 2092) (hc1 : 2092 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2092 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨23, 45, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2093 (hc0 : 128 < 2093) (hc1 : 2093 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2093 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2094 (hc0 : 128 < 2094) (hc1 : 2094 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2094 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨129, 3, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2095 (hc0 : 128 < 2095) (hc1 : 2095 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2095 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2096 (hc0 : 128 < 2096) (hc1 : 2096 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2096 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨23, 45, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2097 (hc0 : 128 < 2097) (hc1 : 2097 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2097 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2098 (hc0 : 128 < 2098) (hc1 : 2098 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2098 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨127, 9, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2099 (hc0 : 128 < 2099) (hc1 : 2099 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2099 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2100 (hc0 : 128 < 2100) (hc1 : 2100 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2100 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨127, 7, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2101 (hc0 : 128 < 2101) (hc1 : 2101 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2101 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2102 (hc0 : 128 < 2102) (hc1 : 2102 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2102 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨127, 9, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2103 (hc0 : 128 < 2103) (hc1 : 2103 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2103 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2104 (hc0 : 128 < 2104) (hc1 : 2104 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2104 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨25, 45, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2105 (hc0 : 128 < 2105) (hc1 : 2105 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2105 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2106 (hc0 : 128 < 2106) (hc1 : 2106 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2106 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨129, 5, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2107 (hc0 : 128 < 2107) (hc1 : 2107 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2107 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2108 (hc0 : 128 < 2108) (hc1 : 2108 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2108 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨105, 27, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2109 (hc0 : 128 < 2109) (hc1 : 2109 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2109 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2110 (hc0 : 128 < 2110) (hc1 : 2110 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2110 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨129, 5, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2111 (hc0 : 128 < 2111) (hc1 : 2111 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2111 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2112 (hc0 : 128 < 2112) (hc1 : 2112 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2112 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨105, 27, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2113 (hc0 : 128 < 2113) (hc1 : 2113 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2113 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2114 (hc0 : 128 < 2114) (hc1 : 2114 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2114 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨45, 43, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2115 (hc0 : 128 < 2115) (hc1 : 2115 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2115 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2116 (hc0 : 128 < 2116) (hc1 : 2116 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2116 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨115, 21, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2117 (hc0 : 128 < 2117) (hc1 : 2117 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2117 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2118 (hc0 : 128 < 2118) (hc1 : 2118 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2118 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨3, 45, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2119 (hc0 : 128 < 2119) (hc1 : 2119 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2119 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2120 (hc0 : 128 < 2120) (hc1 : 2120 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2120 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨121, 17, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2121 (hc0 : 128 < 2121) (hc1 : 2121 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2121 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2122 (hc0 : 128 < 2122) (hc1 : 2122 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2122 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨109, 25, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2123 (hc0 : 128 < 2123) (hc1 : 2123 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2123 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2124 (hc0 : 128 < 2124) (hc1 : 2124 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2124 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨121, 17, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2125 (hc0 : 128 < 2125) (hc1 : 2125 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2125 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2126 (hc0 : 128 < 2126) (hc1 : 2126 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2126 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨113, 23, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2127 (hc0 : 128 < 2127) (hc1 : 2127 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2127 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2128 (hc0 : 128 < 2128) (hc1 : 2128 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2128 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨123, 15, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2129 (hc0 : 128 < 2129) (hc1 : 2129 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2129 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2130 (hc0 : 128 < 2130) (hc1 : 2130 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2130 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨129, 7, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2131 (hc0 : 128 < 2131) (hc1 : 2131 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2131 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2132 (hc0 : 128 < 2132) (hc1 : 2132 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2132 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨119, 19, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2133 (hc0 : 128 < 2133) (hc1 : 2133 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2133 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2134 (hc0 : 128 < 2134) (hc1 : 2134 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2134 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨129, 7, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2135 (hc0 : 128 < 2135) (hc1 : 2135 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2135 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2136 (hc0 : 128 < 2136) (hc1 : 2136 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2136 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨119, 19, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2137 (hc0 : 128 < 2137) (hc1 : 2137 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2137 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2138 (hc0 : 128 < 2138) (hc1 : 2138 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2138 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨127, 11, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2139 (hc0 : 128 < 2139) (hc1 : 2139 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2139 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2140 (hc0 : 128 < 2140) (hc1 : 2140 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2140 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨85, 35, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2141 (hc0 : 128 < 2141) (hc1 : 2141 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2141 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2142 (hc0 : 128 < 2142) (hc1 : 2142 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2142 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨127, 11, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2143 (hc0 : 128 < 2143) (hc1 : 2143 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2143 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2144 (hc0 : 128 < 2144) (hc1 : 2144 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2144 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨125, 13, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2145 (hc0 : 128 < 2145) (hc1 : 2145 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2145 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2146 (hc0 : 128 < 2146) (hc1 : 2146 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2146 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨31, 45, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2147 (hc0 : 128 < 2147) (hc1 : 2147 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2147 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2148 (hc0 : 128 < 2148) (hc1 : 2148 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2148 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨127, 9, 35, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_2149 (hc0 : 128 < 2149) (hc1 : 2149 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2149 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact absurd hc1 (by decide)
private theorem exists_2150 (hc0 : 128 < 2150) (hc1 : 2150 % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (2150 : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 :=
  by exact ⟨79, 37, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_2001_2020 (n : ℕ) (hlo : 2001 ≤ n) (hhi : n ≤ 2020) (hc0p : 128 < n) (hc1p : n % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (n : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 := by
  interval_cases n
  · exact exists_2001 hc0p hc1p
  · exact exists_2002 hc0p hc1p
  · exact exists_2003 hc0p hc1p
  · exact exists_2004 hc0p hc1p
  · exact exists_2005 hc0p hc1p
  · exact exists_2006 hc0p hc1p
  · exact exists_2007 hc0p hc1p
  · exact exists_2008 hc0p hc1p
  · exact exists_2009 hc0p hc1p
  · exact exists_2010 hc0p hc1p
  · exact exists_2011 hc0p hc1p
  · exact exists_2012 hc0p hc1p
  · exact exists_2013 hc0p hc1p
  · exact exists_2014 hc0p hc1p
  · exact exists_2015 hc0p hc1p
  · exact exists_2016 hc0p hc1p
  · exact exists_2017 hc0p hc1p
  · exact exists_2018 hc0p hc1p
  · exact exists_2019 hc0p hc1p
  · exact exists_2020 hc0p hc1p
private theorem exists_block_2021_2040 (n : ℕ) (hlo : 2021 ≤ n) (hhi : n ≤ 2040) (hc0p : 128 < n) (hc1p : n % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (n : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 := by
  interval_cases n
  · exact exists_2021 hc0p hc1p
  · exact exists_2022 hc0p hc1p
  · exact exists_2023 hc0p hc1p
  · exact exists_2024 hc0p hc1p
  · exact exists_2025 hc0p hc1p
  · exact exists_2026 hc0p hc1p
  · exact exists_2027 hc0p hc1p
  · exact exists_2028 hc0p hc1p
  · exact exists_2029 hc0p hc1p
  · exact exists_2030 hc0p hc1p
  · exact exists_2031 hc0p hc1p
  · exact exists_2032 hc0p hc1p
  · exact exists_2033 hc0p hc1p
  · exact exists_2034 hc0p hc1p
  · exact exists_2035 hc0p hc1p
  · exact exists_2036 hc0p hc1p
  · exact exists_2037 hc0p hc1p
  · exact exists_2038 hc0p hc1p
  · exact exists_2039 hc0p hc1p
  · exact exists_2040 hc0p hc1p
private theorem exists_block_2041_2060 (n : ℕ) (hlo : 2041 ≤ n) (hhi : n ≤ 2060) (hc0p : 128 < n) (hc1p : n % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (n : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 := by
  interval_cases n
  · exact exists_2041 hc0p hc1p
  · exact exists_2042 hc0p hc1p
  · exact exists_2043 hc0p hc1p
  · exact exists_2044 hc0p hc1p
  · exact exists_2045 hc0p hc1p
  · exact exists_2046 hc0p hc1p
  · exact exists_2047 hc0p hc1p
  · exact exists_2048 hc0p hc1p
  · exact exists_2049 hc0p hc1p
  · exact exists_2050 hc0p hc1p
  · exact exists_2051 hc0p hc1p
  · exact exists_2052 hc0p hc1p
  · exact exists_2053 hc0p hc1p
  · exact exists_2054 hc0p hc1p
  · exact exists_2055 hc0p hc1p
  · exact exists_2056 hc0p hc1p
  · exact exists_2057 hc0p hc1p
  · exact exists_2058 hc0p hc1p
  · exact exists_2059 hc0p hc1p
  · exact exists_2060 hc0p hc1p
private theorem exists_block_2061_2080 (n : ℕ) (hlo : 2061 ≤ n) (hhi : n ≤ 2080) (hc0p : 128 < n) (hc1p : n % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (n : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 := by
  interval_cases n
  · exact exists_2061 hc0p hc1p
  · exact exists_2062 hc0p hc1p
  · exact exists_2063 hc0p hc1p
  · exact exists_2064 hc0p hc1p
  · exact exists_2065 hc0p hc1p
  · exact exists_2066 hc0p hc1p
  · exact exists_2067 hc0p hc1p
  · exact exists_2068 hc0p hc1p
  · exact exists_2069 hc0p hc1p
  · exact exists_2070 hc0p hc1p
  · exact exists_2071 hc0p hc1p
  · exact exists_2072 hc0p hc1p
  · exact exists_2073 hc0p hc1p
  · exact exists_2074 hc0p hc1p
  · exact exists_2075 hc0p hc1p
  · exact exists_2076 hc0p hc1p
  · exact exists_2077 hc0p hc1p
  · exact exists_2078 hc0p hc1p
  · exact exists_2079 hc0p hc1p
  · exact exists_2080 hc0p hc1p
private theorem exists_block_2081_2100 (n : ℕ) (hlo : 2081 ≤ n) (hhi : n ≤ 2100) (hc0p : 128 < n) (hc1p : n % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (n : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 := by
  interval_cases n
  · exact exists_2081 hc0p hc1p
  · exact exists_2082 hc0p hc1p
  · exact exists_2083 hc0p hc1p
  · exact exists_2084 hc0p hc1p
  · exact exists_2085 hc0p hc1p
  · exact exists_2086 hc0p hc1p
  · exact exists_2087 hc0p hc1p
  · exact exists_2088 hc0p hc1p
  · exact exists_2089 hc0p hc1p
  · exact exists_2090 hc0p hc1p
  · exact exists_2091 hc0p hc1p
  · exact exists_2092 hc0p hc1p
  · exact exists_2093 hc0p hc1p
  · exact exists_2094 hc0p hc1p
  · exact exists_2095 hc0p hc1p
  · exact exists_2096 hc0p hc1p
  · exact exists_2097 hc0p hc1p
  · exact exists_2098 hc0p hc1p
  · exact exists_2099 hc0p hc1p
  · exact exists_2100 hc0p hc1p
private theorem exists_block_2101_2120 (n : ℕ) (hlo : 2101 ≤ n) (hhi : n ≤ 2120) (hc0p : 128 < n) (hc1p : n % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (n : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 := by
  interval_cases n
  · exact exists_2101 hc0p hc1p
  · exact exists_2102 hc0p hc1p
  · exact exists_2103 hc0p hc1p
  · exact exists_2104 hc0p hc1p
  · exact exists_2105 hc0p hc1p
  · exact exists_2106 hc0p hc1p
  · exact exists_2107 hc0p hc1p
  · exact exists_2108 hc0p hc1p
  · exact exists_2109 hc0p hc1p
  · exact exists_2110 hc0p hc1p
  · exact exists_2111 hc0p hc1p
  · exact exists_2112 hc0p hc1p
  · exact exists_2113 hc0p hc1p
  · exact exists_2114 hc0p hc1p
  · exact exists_2115 hc0p hc1p
  · exact exists_2116 hc0p hc1p
  · exact exists_2117 hc0p hc1p
  · exact exists_2118 hc0p hc1p
  · exact exists_2119 hc0p hc1p
  · exact exists_2120 hc0p hc1p
private theorem exists_block_2121_2140 (n : ℕ) (hlo : 2121 ≤ n) (hhi : n ≤ 2140) (hc0p : 128 < n) (hc1p : n % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (n : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 := by
  interval_cases n
  · exact exists_2121 hc0p hc1p
  · exact exists_2122 hc0p hc1p
  · exact exists_2123 hc0p hc1p
  · exact exists_2124 hc0p hc1p
  · exact exists_2125 hc0p hc1p
  · exact exists_2126 hc0p hc1p
  · exact exists_2127 hc0p hc1p
  · exact exists_2128 hc0p hc1p
  · exact exists_2129 hc0p hc1p
  · exact exists_2130 hc0p hc1p
  · exact exists_2131 hc0p hc1p
  · exact exists_2132 hc0p hc1p
  · exact exists_2133 hc0p hc1p
  · exact exists_2134 hc0p hc1p
  · exact exists_2135 hc0p hc1p
  · exact exists_2136 hc0p hc1p
  · exact exists_2137 hc0p hc1p
  · exact exists_2138 hc0p hc1p
  · exact exists_2139 hc0p hc1p
  · exact exists_2140 hc0p hc1p
private theorem exists_block_2141_2150 (n : ℕ) (hlo : 2141 ≤ n) (hhi : n ≤ 2150) (hc0p : 128 < n) (hc1p : n % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (n : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 := by
  interval_cases n
  · exact exists_2141 hc0p hc1p
  · exact exists_2142 hc0p hc1p
  · exact exists_2143 hc0p hc1p
  · exact exists_2144 hc0p hc1p
  · exact exists_2145 hc0p hc1p
  · exact exists_2146 hc0p hc1p
  · exact exists_2147 hc0p hc1p
  · exact exists_2148 hc0p hc1p
  · exact exists_2149 hc0p hc1p
  · exact exists_2150 hc0p hc1p

private theorem exists_of_range (n : ℕ) (hn : 2000 < n) (hN : n ≤ 2150) (hc0p : 128 < n) (hc1p : n % 2 = 0) :
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (n : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2 := by
  rcases Nat.lt_or_ge n 2021 with h2021 | h2021
  · exact exists_block_2001_2020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h2021) hc0p hc1p
  rcases Nat.lt_or_ge n 2041 with h2041 | h2041
  · exact exists_block_2021_2040 n h2021 (Nat.lt_succ_iff.mp h2041) hc0p hc1p
  rcases Nat.lt_or_ge n 2061 with h2061 | h2061
  · exact exists_block_2041_2060 n h2041 (Nat.lt_succ_iff.mp h2061) hc0p hc1p
  rcases Nat.lt_or_ge n 2081 with h2081 | h2081
  · exact exists_block_2061_2080 n h2061 (Nat.lt_succ_iff.mp h2081) hc0p hc1p
  rcases Nat.lt_or_ge n 2101 with h2101 | h2101
  · exact exists_block_2081_2100 n h2081 (Nat.lt_succ_iff.mp h2101) hc0p hc1p
  rcases Nat.lt_or_ge n 2121 with h2121 | h2121
  · exact exists_block_2101_2120 n h2101 (Nat.lt_succ_iff.mp h2121) hc0p hc1p
  rcases Nat.lt_or_ge n 2141 with h2141 | h2141
  · exact exists_block_2121_2140 n h2121 (Nat.lt_succ_iff.mp h2141) hc0p hc1p
  exact exists_block_2141_2150 n h2141 hN hc0p hc1p

def H1 : Prop :=
  ∀ n : ℕ, 2000 < n → n ≤ 2150 → 128 < n → n % 2 = 0 →
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (n : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 2150 < n → 128 < n → n % 2 = 0 →
    ∃ u v : ℕ, ∃ w : ℤ, Odd u ∧ Odd v ∧ -1 ≤ w ∧ w % 6 = 5 ∧
      24 * (n : ℤ) + 4 = 3 * (u : ℤ) ^ 2 + 24 * (v : ℤ) ^ 2 + w ^ 2

theorem H1_holds : H1 := by
  intro n hn hN hc0p hc1p
  exact exists_of_range n hn hN hc0p hc1p

theorem main : H1 → H2 → OMA.R_oeis_a242442_R1_H2_R1.H2 := by
  intro h1 h2 n hc0p hc1p hn
  rcases Nat.lt_or_ge 2150 n with h | h
  · exact h2 n h hc0p hc1p
  · exact h1 n hn h hc0p hc1p

end OMA.R_oeis_a242442_R1_H2_R1_H2_R1
