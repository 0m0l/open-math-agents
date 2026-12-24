import OMAReductions.R_oeis_a154723_R1
import Mathlib

/-
  Every n with 2001 < n ≤ 2151 satisfies the leftover claim H2 of oeis-a154723.R1, by explicit witnesses.
  The leftover is every n > 2151.
-/

namespace OMA.R_oeis_a154723_R1_H2_R1

open OMA.S_oeis_a154723
private theorem exists_2002 (h3 : 2002 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2002 ∧ 2002 < b ∧ a + b = 2 * 2002 :=
  ⟨1993, 2011, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2003 (h3 : 2003 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2003 ∧ 2003 < b ∧ a + b = 2 * 2003 :=
  ⟨1979, 2027, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2004 (h3 : 2004 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2004 ∧ 2004 < b ∧ a + b = 2 * 2004 :=
  ⟨1997, 2011, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2005 (h3 : 2005 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2005 ∧ 2005 < b ∧ a + b = 2 * 2005 :=
  ⟨1999, 2011, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2006 (h3 : 2006 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2006 ∧ 2006 < b ∧ a + b = 2 * 2006 :=
  ⟨1973, 2039, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2007 (h3 : 2007 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2007 ∧ 2007 < b ∧ a + b = 2 * 2007 :=
  ⟨2003, 2011, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2008 (h3 : 2008 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2008 ∧ 2008 < b ∧ a + b = 2 * 2008 :=
  ⟨1999, 2017, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2009 (h3 : 2009 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2009 ∧ 2009 < b ∧ a + b = 2 * 2009 :=
  ⟨1979, 2039, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2010 (h3 : 2010 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2010 ∧ 2010 < b ∧ a + b = 2 * 2010 :=
  ⟨2003, 2017, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2011 (h3 : 2011 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2011 ∧ 2011 < b ∧ a + b = 2 * 2011 :=
  ⟨1993, 2029, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2012 (h3 : 2012 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2012 ∧ 2012 < b ∧ a + b = 2 * 2012 :=
  ⟨1997, 2027, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2013 (h3 : 2013 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2013 ∧ 2013 < b ∧ a + b = 2 * 2013 :=
  ⟨1999, 2027, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2014 (h3 : 2014 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2014 ∧ 2014 < b ∧ a + b = 2 * 2014 :=
  ⟨2011, 2017, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2015 (h3 : 2015 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2015 ∧ 2015 < b ∧ a + b = 2 * 2015 :=
  ⟨2003, 2027, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2016 (h3 : 2016 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2016 ∧ 2016 < b ∧ a + b = 2 * 2016 :=
  ⟨2003, 2029, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2017 (h3 : 2017 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2017 ∧ 2017 < b ∧ a + b = 2 * 2017 :=
  ⟨1951, 2083, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2018 (h3 : 2018 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2018 ∧ 2018 < b ∧ a + b = 2 * 2018 :=
  ⟨1997, 2039, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2019 (h3 : 2019 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2019 ∧ 2019 < b ∧ a + b = 2 * 2019 :=
  ⟨2011, 2027, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2020 (h3 : 2020 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2020 ∧ 2020 < b ∧ a + b = 2 * 2020 :=
  ⟨2011, 2029, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2021 (h3 : 2021 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2021 ∧ 2021 < b ∧ a + b = 2 * 2021 :=
  ⟨2003, 2039, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2022 (h3 : 2022 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2022 ∧ 2022 < b ∧ a + b = 2 * 2022 :=
  ⟨2017, 2027, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2023 (h3 : 2023 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2023 ∧ 2023 < b ∧ a + b = 2 * 2023 :=
  ⟨2017, 2029, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2024 (h3 : 2024 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2024 ∧ 2024 < b ∧ a + b = 2 * 2024 :=
  ⟨1979, 2069, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2025 (h3 : 2025 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2025 ∧ 2025 < b ∧ a + b = 2 * 2025 :=
  ⟨2011, 2039, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2026 (h3 : 2026 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2026 ∧ 2026 < b ∧ a + b = 2 * 2026 :=
  ⟨1999, 2053, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2027 (h3 : 2027 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2027 ∧ 2027 < b ∧ a + b = 2 * 2027 :=
  ⟨1973, 2081, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2028 (h3 : 2028 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2028 ∧ 2028 < b ∧ a + b = 2 * 2028 :=
  ⟨2027, 2029, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2029 (h3 : 2029 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2029 ∧ 2029 < b ∧ a + b = 2 * 2029 :=
  ⟨1879, 2179, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2030 (h3 : 2030 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2030 ∧ 2030 < b ∧ a + b = 2 * 2030 :=
  ⟨1997, 2063, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2031 (h3 : 2031 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2031 ∧ 2031 < b ∧ a + b = 2 * 2031 :=
  ⟨1999, 2063, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2032 (h3 : 2032 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2032 ∧ 2032 < b ∧ a + b = 2 * 2032 :=
  ⟨2011, 2053, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2033 (h3 : 2033 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2033 ∧ 2033 < b ∧ a + b = 2 * 2033 :=
  ⟨2027, 2039, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2034 (h3 : 2034 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2034 ∧ 2034 < b ∧ a + b = 2 * 2034 :=
  ⟨2029, 2039, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2035 (h3 : 2035 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2035 ∧ 2035 < b ∧ a + b = 2 * 2035 :=
  ⟨2017, 2053, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2036 (h3 : 2036 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2036 ∧ 2036 < b ∧ a + b = 2 * 2036 :=
  ⟨2003, 2069, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2037 (h3 : 2037 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2037 ∧ 2037 < b ∧ a + b = 2 * 2037 :=
  ⟨2011, 2063, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2038 (h3 : 2038 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2038 ∧ 2038 < b ∧ a + b = 2 * 2038 :=
  ⟨1993, 2083, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2039 (h3 : 2039 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2039 ∧ 2039 < b ∧ a + b = 2 * 2039 :=
  ⟨1997, 2081, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2040 (h3 : 2040 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2040 ∧ 2040 < b ∧ a + b = 2 * 2040 :=
  ⟨2027, 2053, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2041 (h3 : 2041 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2041 ∧ 2041 < b ∧ a + b = 2 * 2041 :=
  ⟨2029, 2053, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2042 (h3 : 2042 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2042 ∧ 2042 < b ∧ a + b = 2 * 2042 :=
  ⟨2003, 2081, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2043 (h3 : 2043 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2043 ∧ 2043 < b ∧ a + b = 2 * 2043 :=
  ⟨2017, 2069, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2044 (h3 : 2044 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2044 ∧ 2044 < b ∧ a + b = 2 * 2044 :=
  ⟨1999, 2089, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2045 (h3 : 2045 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2045 ∧ 2045 < b ∧ a + b = 2 * 2045 :=
  ⟨2027, 2063, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2046 (h3 : 2046 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2046 ∧ 2046 < b ∧ a + b = 2 * 2046 :=
  ⟨2039, 2053, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2047 (h3 : 2047 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2047 ∧ 2047 < b ∧ a + b = 2 * 2047 :=
  ⟨2011, 2083, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2048 (h3 : 2048 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2048 ∧ 2048 < b ∧ a + b = 2 * 2048 :=
  ⟨2027, 2069, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2049 (h3 : 2049 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2049 ∧ 2049 < b ∧ a + b = 2 * 2049 :=
  ⟨2029, 2069, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2050 (h3 : 2050 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2050 ∧ 2050 < b ∧ a + b = 2 * 2050 :=
  ⟨2017, 2083, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2051 (h3 : 2051 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2051 ∧ 2051 < b ∧ a + b = 2 * 2051 :=
  ⟨2039, 2063, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2052 (h3 : 2052 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2052 ∧ 2052 < b ∧ a + b = 2 * 2052 :=
  ⟨2017, 2087, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2053 (h3 : 2053 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2053 ∧ 2053 < b ∧ a + b = 2 * 2053 :=
  ⟨2017, 2089, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2054 (h3 : 2054 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2054 ∧ 2054 < b ∧ a + b = 2 * 2054 :=
  ⟨2039, 2069, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2055 (h3 : 2055 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2055 ∧ 2055 < b ∧ a + b = 2 * 2055 :=
  ⟨2029, 2081, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2056 (h3 : 2056 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2056 ∧ 2056 < b ∧ a + b = 2 * 2056 :=
  ⟨2029, 2083, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2057 (h3 : 2057 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2057 ∧ 2057 < b ∧ a + b = 2 * 2057 :=
  ⟨2027, 2087, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2058 (h3 : 2058 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2058 ∧ 2058 < b ∧ a + b = 2 * 2058 :=
  ⟨2053, 2063, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2059 (h3 : 2059 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2059 ∧ 2059 < b ∧ a + b = 2 * 2059 :=
  ⟨2029, 2089, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2060 (h3 : 2060 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2060 ∧ 2060 < b ∧ a + b = 2 * 2060 :=
  ⟨2039, 2081, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2061 (h3 : 2061 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2061 ∧ 2061 < b ∧ a + b = 2 * 2061 :=
  ⟨2053, 2069, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2062 (h3 : 2062 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2062 ∧ 2062 < b ∧ a + b = 2 * 2062 :=
  ⟨2011, 2113, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2063 (h3 : 2063 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2063 ∧ 2063 < b ∧ a + b = 2 * 2063 :=
  ⟨2039, 2087, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2064 (h3 : 2064 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2064 ∧ 2064 < b ∧ a + b = 2 * 2064 :=
  ⟨2039, 2089, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2065 (h3 : 2065 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2065 ∧ 2065 < b ∧ a + b = 2 * 2065 :=
  ⟨2017, 2113, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2066 (h3 : 2066 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2066 ∧ 2066 < b ∧ a + b = 2 * 2066 :=
  ⟨2063, 2069, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2067 (h3 : 2067 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2067 ∧ 2067 < b ∧ a + b = 2 * 2067 :=
  ⟨2053, 2081, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2068 (h3 : 2068 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2068 ∧ 2068 < b ∧ a + b = 2 * 2068 :=
  ⟨2053, 2083, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2069 (h3 : 2069 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2069 ∧ 2069 < b ∧ a + b = 2 * 2069 :=
  ⟨2039, 2099, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2070 (h3 : 2070 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2070 ∧ 2070 < b ∧ a + b = 2 * 2070 :=
  ⟨2053, 2087, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2071 (h3 : 2071 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2071 ∧ 2071 < b ∧ a + b = 2 * 2071 :=
  ⟨2053, 2089, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2072 (h3 : 2072 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2072 ∧ 2072 < b ∧ a + b = 2 * 2072 :=
  ⟨2063, 2081, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2073 (h3 : 2073 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2073 ∧ 2073 < b ∧ a + b = 2 * 2073 :=
  ⟨2063, 2083, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2074 (h3 : 2074 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2074 ∧ 2074 < b ∧ a + b = 2 * 2074 :=
  ⟨2017, 2131, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2075 (h3 : 2075 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2075 ∧ 2075 < b ∧ a + b = 2 * 2075 :=
  ⟨2069, 2081, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2076 (h3 : 2076 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2076 ∧ 2076 < b ∧ a + b = 2 * 2076 :=
  ⟨2069, 2083, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2077 (h3 : 2077 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2077 ∧ 2077 < b ∧ a + b = 2 * 2077 :=
  ⟨2017, 2137, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2078 (h3 : 2078 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2078 ∧ 2078 < b ∧ a + b = 2 * 2078 :=
  ⟨2069, 2087, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2079 (h3 : 2079 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2079 ∧ 2079 < b ∧ a + b = 2 * 2079 :=
  ⟨2069, 2089, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2080 (h3 : 2080 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2080 ∧ 2080 < b ∧ a + b = 2 * 2080 :=
  ⟨2029, 2131, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2081 (h3 : 2081 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2081 ∧ 2081 < b ∧ a + b = 2 * 2081 :=
  ⟨2063, 2099, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2082 (h3 : 2082 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2082 ∧ 2082 < b ∧ a + b = 2 * 2082 :=
  ⟨2081, 2083, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2083 (h3 : 2083 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2083 ∧ 2083 < b ∧ a + b = 2 * 2083 :=
  ⟨2053, 2113, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2084 (h3 : 2084 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2084 ∧ 2084 < b ∧ a + b = 2 * 2084 :=
  ⟨2081, 2087, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2085 (h3 : 2085 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2085 ∧ 2085 < b ∧ a + b = 2 * 2085 :=
  ⟨2083, 2087, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2086 (h3 : 2086 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2086 ∧ 2086 < b ∧ a + b = 2 * 2086 :=
  ⟨2083, 2089, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2087 (h3 : 2087 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2087 ∧ 2087 < b ∧ a + b = 2 * 2087 :=
  ⟨2063, 2111, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2088 (h3 : 2088 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2088 ∧ 2088 < b ∧ a + b = 2 * 2088 :=
  ⟨2087, 2089, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2089 (h3 : 2089 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2089 ∧ 2089 < b ∧ a + b = 2 * 2089 :=
  ⟨2017, 2161, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2090 (h3 : 2090 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2090 ∧ 2090 < b ∧ a + b = 2 * 2090 :=
  ⟨2081, 2099, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2091 (h3 : 2091 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2091 ∧ 2091 < b ∧ a + b = 2 * 2091 :=
  ⟨2083, 2099, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2092 (h3 : 2092 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2092 ∧ 2092 < b ∧ a + b = 2 * 2092 :=
  ⟨2053, 2131, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2093 (h3 : 2093 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2093 ∧ 2093 < b ∧ a + b = 2 * 2093 :=
  ⟨2087, 2099, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2094 (h3 : 2094 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2094 ∧ 2094 < b ∧ a + b = 2 * 2094 :=
  ⟨2089, 2099, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2095 (h3 : 2095 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2095 ∧ 2095 < b ∧ a + b = 2 * 2095 :=
  ⟨2053, 2137, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2096 (h3 : 2096 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2096 ∧ 2096 < b ∧ a + b = 2 * 2096 :=
  ⟨2081, 2111, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2097 (h3 : 2097 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2097 ∧ 2097 < b ∧ a + b = 2 * 2097 :=
  ⟨2083, 2111, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2098 (h3 : 2098 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2098 ∧ 2098 < b ∧ a + b = 2 * 2098 :=
  ⟨2083, 2113, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2099 (h3 : 2099 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2099 ∧ 2099 < b ∧ a + b = 2 * 2099 :=
  ⟨2087, 2111, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2100 (h3 : 2100 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2100 ∧ 2100 < b ∧ a + b = 2 * 2100 :=
  ⟨2089, 2111, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2101 (h3 : 2101 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2101 ∧ 2101 < b ∧ a + b = 2 * 2101 :=
  ⟨2089, 2113, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2102 (h3 : 2102 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2102 ∧ 2102 < b ∧ a + b = 2 * 2102 :=
  ⟨2063, 2141, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2103 (h3 : 2103 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2103 ∧ 2103 < b ∧ a + b = 2 * 2103 :=
  ⟨2069, 2137, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2104 (h3 : 2104 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2104 ∧ 2104 < b ∧ a + b = 2 * 2104 :=
  ⟨2029, 2179, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2105 (h3 : 2105 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2105 ∧ 2105 < b ∧ a + b = 2 * 2105 :=
  ⟨2099, 2111, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2106 (h3 : 2106 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2106 ∧ 2106 < b ∧ a + b = 2 * 2106 :=
  ⟨2099, 2113, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2107 (h3 : 2107 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2107 ∧ 2107 < b ∧ a + b = 2 * 2107 :=
  ⟨2083, 2131, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2108 (h3 : 2108 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2108 ∧ 2108 < b ∧ a + b = 2 * 2108 :=
  ⟨2087, 2129, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2109 (h3 : 2109 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2109 ∧ 2109 < b ∧ a + b = 2 * 2109 :=
  ⟨2089, 2129, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2110 (h3 : 2110 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2110 ∧ 2110 < b ∧ a + b = 2 * 2110 :=
  ⟨2089, 2131, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2111 (h3 : 2111 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2111 ∧ 2111 < b ∧ a + b = 2 * 2111 :=
  ⟨2081, 2141, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2112 (h3 : 2112 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2112 ∧ 2112 < b ∧ a + b = 2 * 2112 :=
  ⟨2111, 2113, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2113 (h3 : 2113 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2113 ∧ 2113 < b ∧ a + b = 2 * 2113 :=
  ⟨2089, 2137, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2114 (h3 : 2114 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2114 ∧ 2114 < b ∧ a + b = 2 * 2114 :=
  ⟨2099, 2129, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2115 (h3 : 2115 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2115 ∧ 2115 < b ∧ a + b = 2 * 2115 :=
  ⟨2099, 2131, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2116 (h3 : 2116 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2116 ∧ 2116 < b ∧ a + b = 2 * 2116 :=
  ⟨2089, 2143, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2117 (h3 : 2117 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2117 ∧ 2117 < b ∧ a + b = 2 * 2117 :=
  ⟨2081, 2153, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2118 (h3 : 2118 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2118 ∧ 2118 < b ∧ a + b = 2 * 2118 :=
  ⟨2099, 2137, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2119 (h3 : 2119 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2119 ∧ 2119 < b ∧ a + b = 2 * 2119 :=
  ⟨2017, 2221, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2120 (h3 : 2120 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2120 ∧ 2120 < b ∧ a + b = 2 * 2120 :=
  ⟨2111, 2129, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2121 (h3 : 2121 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2121 ∧ 2121 < b ∧ a + b = 2 * 2121 :=
  ⟨2113, 2129, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2122 (h3 : 2122 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2122 ∧ 2122 < b ∧ a + b = 2 * 2122 :=
  ⟨2113, 2131, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2123 (h3 : 2123 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2123 ∧ 2123 < b ∧ a + b = 2 * 2123 :=
  ⟨2039, 2207, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2124 (h3 : 2124 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2124 ∧ 2124 < b ∧ a + b = 2 * 2124 :=
  ⟨2111, 2137, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2125 (h3 : 2125 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2125 ∧ 2125 < b ∧ a + b = 2 * 2125 :=
  ⟨2113, 2137, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2126 (h3 : 2126 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2126 ∧ 2126 < b ∧ a + b = 2 * 2126 :=
  ⟨2111, 2141, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2127 (h3 : 2127 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2127 ∧ 2127 < b ∧ a + b = 2 * 2127 :=
  ⟨2113, 2141, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2128 (h3 : 2128 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2128 ∧ 2128 < b ∧ a + b = 2 * 2128 :=
  ⟨2113, 2143, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2129 (h3 : 2129 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2129 ∧ 2129 < b ∧ a + b = 2 * 2129 :=
  ⟨1949, 2309, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2130 (h3 : 2130 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2130 ∧ 2130 < b ∧ a + b = 2 * 2130 :=
  ⟨2129, 2131, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2131 (h3 : 2131 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2131 ∧ 2131 < b ∧ a + b = 2 * 2131 :=
  ⟨2083, 2179, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2132 (h3 : 2132 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2132 ∧ 2132 < b ∧ a + b = 2 * 2132 :=
  ⟨2111, 2153, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2133 (h3 : 2133 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2133 ∧ 2133 < b ∧ a + b = 2 * 2133 :=
  ⟨2129, 2137, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2134 (h3 : 2134 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2134 ∧ 2134 < b ∧ a + b = 2 * 2134 :=
  ⟨2131, 2137, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2135 (h3 : 2135 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2135 ∧ 2135 < b ∧ a + b = 2 * 2135 :=
  ⟨2129, 2141, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2136 (h3 : 2136 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2136 ∧ 2136 < b ∧ a + b = 2 * 2136 :=
  ⟨2131, 2141, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2137 (h3 : 2137 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2137 ∧ 2137 < b ∧ a + b = 2 * 2137 :=
  ⟨2131, 2143, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2138 (h3 : 2138 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2138 ∧ 2138 < b ∧ a + b = 2 * 2138 :=
  ⟨2069, 2207, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2139 (h3 : 2139 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2139 ∧ 2139 < b ∧ a + b = 2 * 2139 :=
  ⟨2137, 2141, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2140 (h3 : 2140 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2140 ∧ 2140 < b ∧ a + b = 2 * 2140 :=
  ⟨2137, 2143, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2141 (h3 : 2141 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2141 ∧ 2141 < b ∧ a + b = 2 * 2141 :=
  ⟨2129, 2153, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2142 (h3 : 2142 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2142 ∧ 2142 < b ∧ a + b = 2 * 2142 :=
  ⟨2141, 2143, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2143 (h3 : 2143 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2143 ∧ 2143 < b ∧ a + b = 2 * 2143 :=
  ⟨2083, 2203, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2144 (h3 : 2144 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2144 ∧ 2144 < b ∧ a + b = 2 * 2144 :=
  ⟨2081, 2207, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2145 (h3 : 2145 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2145 ∧ 2145 < b ∧ a + b = 2 * 2145 :=
  ⟨2137, 2153, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2146 (h3 : 2146 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2146 ∧ 2146 < b ∧ a + b = 2 * 2146 :=
  ⟨2131, 2161, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2147 (h3 : 2147 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2147 ∧ 2147 < b ∧ a + b = 2 * 2147 :=
  ⟨2141, 2153, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2148 (h3 : 2148 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2148 ∧ 2148 < b ∧ a + b = 2 * 2148 :=
  ⟨2143, 2153, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2149 (h3 : 2149 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2149 ∧ 2149 < b ∧ a + b = 2 * 2149 :=
  ⟨2137, 2161, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2150 (h3 : 2150 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2150 ∧ 2150 < b ∧ a + b = 2 * 2150 :=
  ⟨2087, 2213, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_2151 (h3 : 2151 % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < 2151 ∧ 2151 < b ∧ a + b = 2 * 2151 :=
  ⟨2141, 2161, Or.inr (by norm_num), Or.inr (by norm_num), by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_2002_2021 (n : ℕ) (hlo : 2002 ≤ n) (hhi : n ≤ 2021) (h3 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2002 h3
  · exact exists_2003 h3
  · exact exists_2004 h3
  · exact exists_2005 h3
  · exact exists_2006 h3
  · exact exists_2007 h3
  · exact exists_2008 h3
  · exact exists_2009 h3
  · exact exists_2010 h3
  · exact exists_2011 h3
  · exact exists_2012 h3
  · exact exists_2013 h3
  · exact exists_2014 h3
  · exact exists_2015 h3
  · exact exists_2016 h3
  · exact exists_2017 h3
  · exact exists_2018 h3
  · exact exists_2019 h3
  · exact exists_2020 h3
  · exact exists_2021 h3
private theorem exists_block_2022_2041 (n : ℕ) (hlo : 2022 ≤ n) (hhi : n ≤ 2041) (h3 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2022 h3
  · exact exists_2023 h3
  · exact exists_2024 h3
  · exact exists_2025 h3
  · exact exists_2026 h3
  · exact exists_2027 h3
  · exact exists_2028 h3
  · exact exists_2029 h3
  · exact exists_2030 h3
  · exact exists_2031 h3
  · exact exists_2032 h3
  · exact exists_2033 h3
  · exact exists_2034 h3
  · exact exists_2035 h3
  · exact exists_2036 h3
  · exact exists_2037 h3
  · exact exists_2038 h3
  · exact exists_2039 h3
  · exact exists_2040 h3
  · exact exists_2041 h3
private theorem exists_block_2042_2061 (n : ℕ) (hlo : 2042 ≤ n) (hhi : n ≤ 2061) (h3 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2042 h3
  · exact exists_2043 h3
  · exact exists_2044 h3
  · exact exists_2045 h3
  · exact exists_2046 h3
  · exact exists_2047 h3
  · exact exists_2048 h3
  · exact exists_2049 h3
  · exact exists_2050 h3
  · exact exists_2051 h3
  · exact exists_2052 h3
  · exact exists_2053 h3
  · exact exists_2054 h3
  · exact exists_2055 h3
  · exact exists_2056 h3
  · exact exists_2057 h3
  · exact exists_2058 h3
  · exact exists_2059 h3
  · exact exists_2060 h3
  · exact exists_2061 h3
private theorem exists_block_2062_2081 (n : ℕ) (hlo : 2062 ≤ n) (hhi : n ≤ 2081) (h3 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2062 h3
  · exact exists_2063 h3
  · exact exists_2064 h3
  · exact exists_2065 h3
  · exact exists_2066 h3
  · exact exists_2067 h3
  · exact exists_2068 h3
  · exact exists_2069 h3
  · exact exists_2070 h3
  · exact exists_2071 h3
  · exact exists_2072 h3
  · exact exists_2073 h3
  · exact exists_2074 h3
  · exact exists_2075 h3
  · exact exists_2076 h3
  · exact exists_2077 h3
  · exact exists_2078 h3
  · exact exists_2079 h3
  · exact exists_2080 h3
  · exact exists_2081 h3
private theorem exists_block_2082_2101 (n : ℕ) (hlo : 2082 ≤ n) (hhi : n ≤ 2101) (h3 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2082 h3
  · exact exists_2083 h3
  · exact exists_2084 h3
  · exact exists_2085 h3
  · exact exists_2086 h3
  · exact exists_2087 h3
  · exact exists_2088 h3
  · exact exists_2089 h3
  · exact exists_2090 h3
  · exact exists_2091 h3
  · exact exists_2092 h3
  · exact exists_2093 h3
  · exact exists_2094 h3
  · exact exists_2095 h3
  · exact exists_2096 h3
  · exact exists_2097 h3
  · exact exists_2098 h3
  · exact exists_2099 h3
  · exact exists_2100 h3
  · exact exists_2101 h3
private theorem exists_block_2102_2121 (n : ℕ) (hlo : 2102 ≤ n) (hhi : n ≤ 2121) (h3 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2102 h3
  · exact exists_2103 h3
  · exact exists_2104 h3
  · exact exists_2105 h3
  · exact exists_2106 h3
  · exact exists_2107 h3
  · exact exists_2108 h3
  · exact exists_2109 h3
  · exact exists_2110 h3
  · exact exists_2111 h3
  · exact exists_2112 h3
  · exact exists_2113 h3
  · exact exists_2114 h3
  · exact exists_2115 h3
  · exact exists_2116 h3
  · exact exists_2117 h3
  · exact exists_2118 h3
  · exact exists_2119 h3
  · exact exists_2120 h3
  · exact exists_2121 h3
private theorem exists_block_2122_2141 (n : ℕ) (hlo : 2122 ≤ n) (hhi : n ≤ 2141) (h3 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2122 h3
  · exact exists_2123 h3
  · exact exists_2124 h3
  · exact exists_2125 h3
  · exact exists_2126 h3
  · exact exists_2127 h3
  · exact exists_2128 h3
  · exact exists_2129 h3
  · exact exists_2130 h3
  · exact exists_2131 h3
  · exact exists_2132 h3
  · exact exists_2133 h3
  · exact exists_2134 h3
  · exact exists_2135 h3
  · exact exists_2136 h3
  · exact exists_2137 h3
  · exact exists_2138 h3
  · exact exists_2139 h3
  · exact exists_2140 h3
  · exact exists_2141 h3
private theorem exists_block_2142_2151 (n : ℕ) (hlo : 2142 ≤ n) (hhi : n ≤ 2151) (h3 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  interval_cases n
  · exact exists_2142 h3
  · exact exists_2143 h3
  · exact exists_2144 h3
  · exact exists_2145 h3
  · exact exists_2146 h3
  · exact exists_2147 h3
  · exact exists_2148 h3
  · exact exists_2149 h3
  · exact exists_2150 h3
  · exact exists_2151 h3

private theorem exists_of_range (n : ℕ) (hn : 2001 < n) (hN : n ≤ 2151) (h3 : n % 3 ≠ 2) :
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n := by
  rcases Nat.lt_or_ge n 2022 with h2022 | h2022
  · exact exists_block_2002_2021 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h2022) h3
  rcases Nat.lt_or_ge n 2042 with h2042 | h2042
  · exact exists_block_2022_2041 n h2022 (Nat.lt_succ_iff.mp h2042) h3
  rcases Nat.lt_or_ge n 2062 with h2062 | h2062
  · exact exists_block_2042_2061 n h2042 (Nat.lt_succ_iff.mp h2062) h3
  rcases Nat.lt_or_ge n 2082 with h2082 | h2082
  · exact exists_block_2062_2081 n h2062 (Nat.lt_succ_iff.mp h2082) h3
  rcases Nat.lt_or_ge n 2102 with h2102 | h2102
  · exact exists_block_2082_2101 n h2082 (Nat.lt_succ_iff.mp h2102) h3
  rcases Nat.lt_or_ge n 2122 with h2122 | h2122
  · exact exists_block_2102_2121 n h2102 (Nat.lt_succ_iff.mp h2122) h3
  rcases Nat.lt_or_ge n 2142 with h2142 | h2142
  · exact exists_block_2122_2141 n h2122 (Nat.lt_succ_iff.mp h2142) h3
  exact exists_block_2142_2151 n h2142 hN h3

def H1 : Prop :=
  ∀ n : ℕ, 2001 < n → n ≤ 2151 → n % 3 ≠ 2 →
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 2151 < n → n % 3 ≠ 2 →
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n

theorem H1_holds : H1 := by
  intro n hn hN h3
  exact exists_of_range n hn hN h3

theorem main : H1 → H2 → OMA.R_oeis_a154723_R1.H2 := by
  intro h1 h2 n hn h3
  rcases Nat.lt_or_ge 2151 n with h | h
  · exact h2 n h h3
  · exact h1 n hn h h3

end OMA.R_oeis_a154723_R1_H2_R1
