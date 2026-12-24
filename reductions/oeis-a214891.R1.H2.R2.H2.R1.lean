import OMAReductions.R_oeis_a214891_R1_H2_R2
import Mathlib

/-
  Every m with 2000 < m ≤ 2300 satisfies the leftover claim H2 of oeis-a214891.R1.H2.R2, by explicit witnesses.
  The leftover is every m > 2300.
-/

namespace OMA.R_oeis_a214891_R1_H2_R2_H2_R1

private theorem exists_2001 (hc1 : 2001 % 4 = 0) (hc2 : 2001 % 16 ≠ 0) (hc3 : 2001 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2001 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2001 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2002 (hc1 : 2002 % 4 = 0) (hc2 : 2002 % 16 ≠ 0) (hc3 : 2002 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2002 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2002 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2003 (hc1 : 2003 % 4 = 0) (hc2 : 2003 % 16 ≠ 0) (hc3 : 2003 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2003 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2003 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2004 (hc1 : 2004 % 4 = 0) (hc2 : 2004 % 16 ≠ 0) (hc3 : 2004 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2004 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2004 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨6, 44, 2, 2, by norm_num⟩
private theorem exists_2005 (hc1 : 2005 % 4 = 0) (hc2 : 2005 % 16 ≠ 0) (hc3 : 2005 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2005 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2005 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2006 (hc1 : 2006 % 4 = 0) (hc2 : 2006 % 16 ≠ 0) (hc3 : 2006 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2006 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2006 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2007 (hc1 : 2007 % 4 = 0) (hc2 : 2007 % 16 ≠ 0) (hc3 : 2007 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2007 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2007 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2008 (hc1 : 2008 % 4 = 0) (hc2 : 2008 % 16 ≠ 0) (hc3 : 2008 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2008 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2008 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨6, 26, 6, 0, by norm_num⟩
private theorem exists_2009 (hc1 : 2009 % 4 = 0) (hc2 : 2009 % 16 ≠ 0) (hc3 : 2009 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2009 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2009 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2010 (hc1 : 2010 % 4 = 0) (hc2 : 2010 % 16 ≠ 0) (hc3 : 2010 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2010 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2010 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2011 (hc1 : 2011 % 4 = 0) (hc2 : 2011 % 16 ≠ 0) (hc3 : 2011 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2011 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2011 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2012 (hc1 : 2012 % 4 = 0) (hc2 : 2012 % 16 ≠ 0) (hc3 : 2012 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2012 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2012 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨9, 43, 3, 1, by norm_num⟩
private theorem exists_2013 (hc1 : 2013 % 4 = 0) (hc2 : 2013 % 16 ≠ 0) (hc3 : 2013 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2013 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2013 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2014 (hc1 : 2014 % 4 = 0) (hc2 : 2014 % 16 ≠ 0) (hc3 : 2014 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2014 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2014 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2015 (hc1 : 2015 % 4 = 0) (hc2 : 2015 % 16 ≠ 0) (hc3 : 2015 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2015 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2015 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2016 (hc1 : 2016 % 4 = 0) (hc2 : 2016 % 16 ≠ 0) (hc3 : 2016 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2016 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2016 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_2017 (hc1 : 2017 % 4 = 0) (hc2 : 2017 % 16 ≠ 0) (hc3 : 2017 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2017 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2017 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2018 (hc1 : 2018 % 4 = 0) (hc2 : 2018 % 16 ≠ 0) (hc3 : 2018 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2018 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2018 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2019 (hc1 : 2019 % 4 = 0) (hc2 : 2019 % 16 ≠ 0) (hc3 : 2019 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2019 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2019 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2020 (hc1 : 2020 % 4 = 0) (hc2 : 2020 % 16 ≠ 0) (hc3 : 2020 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2020 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2020 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd ⟨8, 21, by decide⟩ hc4
private theorem exists_2021 (hc1 : 2021 % 4 = 0) (hc2 : 2021 % 16 ≠ 0) (hc3 : 2021 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2021 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2021 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2022 (hc1 : 2022 % 4 = 0) (hc2 : 2022 % 16 ≠ 0) (hc3 : 2022 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2022 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2022 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2023 (hc1 : 2023 % 4 = 0) (hc2 : 2023 % 16 ≠ 0) (hc3 : 2023 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2023 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2023 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2024 (hc1 : 2024 % 4 = 0) (hc2 : 2024 % 16 ≠ 0) (hc3 : 2024 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2024 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2024 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨2, 42, 4, 0, by norm_num⟩
private theorem exists_2025 (hc1 : 2025 % 4 = 0) (hc2 : 2025 % 16 ≠ 0) (hc3 : 2025 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2025 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2025 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2026 (hc1 : 2026 % 4 = 0) (hc2 : 2026 % 16 ≠ 0) (hc3 : 2026 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2026 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2026 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2027 (hc1 : 2027 % 4 = 0) (hc2 : 2027 % 16 ≠ 0) (hc3 : 2027 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2027 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2027 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2028 (hc1 : 2028 % 4 = 0) (hc2 : 2028 % 16 ≠ 0) (hc3 : 2028 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2028 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2028 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨1, 45, 1, 1, by norm_num⟩
private theorem exists_2029 (hc1 : 2029 % 4 = 0) (hc2 : 2029 % 16 ≠ 0) (hc3 : 2029 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2029 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2029 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2030 (hc1 : 2030 % 4 = 0) (hc2 : 2030 % 16 ≠ 0) (hc3 : 2030 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2030 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2030 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2031 (hc1 : 2031 % 4 = 0) (hc2 : 2031 % 16 ≠ 0) (hc3 : 2031 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2031 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2031 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2032 (hc1 : 2032 % 4 = 0) (hc2 : 2032 % 16 ≠ 0) (hc3 : 2032 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2032 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2032 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_2033 (hc1 : 2033 % 4 = 0) (hc2 : 2033 % 16 ≠ 0) (hc3 : 2033 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2033 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2033 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2034 (hc1 : 2034 % 4 = 0) (hc2 : 2034 % 16 ≠ 0) (hc3 : 2034 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2034 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2034 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2035 (hc1 : 2035 % 4 = 0) (hc2 : 2035 % 16 ≠ 0) (hc3 : 2035 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2035 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2035 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2036 (hc1 : 2036 % 4 = 0) (hc2 : 2036 % 16 ≠ 0) (hc3 : 2036 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2036 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2036 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd ⟨5, 22, by decide⟩ hc4
private theorem exists_2037 (hc1 : 2037 % 4 = 0) (hc2 : 2037 % 16 ≠ 0) (hc3 : 2037 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2037 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2037 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2038 (hc1 : 2038 % 4 = 0) (hc2 : 2038 % 16 ≠ 0) (hc3 : 2038 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2038 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2038 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2039 (hc1 : 2039 % 4 = 0) (hc2 : 2039 % 16 ≠ 0) (hc3 : 2039 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2039 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2039 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2040 (hc1 : 2040 % 4 = 0) (hc2 : 2040 % 16 ≠ 0) (hc3 : 2040 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2040 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2040 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨2, 42, 4, 2, by norm_num⟩
private theorem exists_2041 (hc1 : 2041 % 4 = 0) (hc2 : 2041 % 16 ≠ 0) (hc3 : 2041 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2041 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2041 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2042 (hc1 : 2042 % 4 = 0) (hc2 : 2042 % 16 ≠ 0) (hc3 : 2042 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2042 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2042 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2043 (hc1 : 2043 % 4 = 0) (hc2 : 2043 % 16 ≠ 0) (hc3 : 2043 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2043 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2043 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2044 (hc1 : 2044 % 4 = 0) (hc2 : 2044 % 16 ≠ 0) (hc3 : 2044 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2044 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2044 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨19, 41, 1, 1, by norm_num⟩
private theorem exists_2045 (hc1 : 2045 % 4 = 0) (hc2 : 2045 % 16 ≠ 0) (hc3 : 2045 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2045 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2045 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2046 (hc1 : 2046 % 4 = 0) (hc2 : 2046 % 16 ≠ 0) (hc3 : 2046 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2046 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2046 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2047 (hc1 : 2047 % 4 = 0) (hc2 : 2047 % 16 ≠ 0) (hc3 : 2047 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2047 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2047 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2048 (hc1 : 2048 % 4 = 0) (hc2 : 2048 % 16 ≠ 0) (hc3 : 2048 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2048 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2048 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_2049 (hc1 : 2049 % 4 = 0) (hc2 : 2049 % 16 ≠ 0) (hc3 : 2049 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2049 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2049 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2050 (hc1 : 2050 % 4 = 0) (hc2 : 2050 % 16 ≠ 0) (hc3 : 2050 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2050 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2050 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2051 (hc1 : 2051 % 4 = 0) (hc2 : 2051 % 16 ≠ 0) (hc3 : 2051 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2051 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2051 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2052 (hc1 : 2052 % 4 = 0) (hc2 : 2052 % 16 ≠ 0) (hc3 : 2052 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2052 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2052 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨5, 45, 1, 1, by norm_num⟩
private theorem exists_2053 (hc1 : 2053 % 4 = 0) (hc2 : 2053 % 16 ≠ 0) (hc3 : 2053 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2053 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2053 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2054 (hc1 : 2054 % 4 = 0) (hc2 : 2054 % 16 ≠ 0) (hc3 : 2054 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2054 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2054 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2055 (hc1 : 2055 % 4 = 0) (hc2 : 2055 % 16 ≠ 0) (hc3 : 2055 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2055 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2055 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2056 (hc1 : 2056 % 4 = 0) (hc2 : 2056 % 16 ≠ 0) (hc3 : 2056 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2056 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2056 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd ⟨15, 17, by decide⟩ hc4
private theorem exists_2057 (hc1 : 2057 % 4 = 0) (hc2 : 2057 % 16 ≠ 0) (hc3 : 2057 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2057 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2057 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2058 (hc1 : 2058 % 4 = 0) (hc2 : 2058 % 16 ≠ 0) (hc3 : 2058 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2058 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2058 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2059 (hc1 : 2059 % 4 = 0) (hc2 : 2059 % 16 ≠ 0) (hc3 : 2059 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2059 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2059 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2060 (hc1 : 2060 % 4 = 0) (hc2 : 2060 % 16 ≠ 0) (hc3 : 2060 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2060 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2060 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨7, 43, 3, 3, by norm_num⟩
private theorem exists_2061 (hc1 : 2061 % 4 = 0) (hc2 : 2061 % 16 ≠ 0) (hc3 : 2061 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2061 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2061 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2062 (hc1 : 2062 % 4 = 0) (hc2 : 2062 % 16 ≠ 0) (hc3 : 2062 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2062 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2062 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2063 (hc1 : 2063 % 4 = 0) (hc2 : 2063 % 16 ≠ 0) (hc3 : 2063 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2063 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2063 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2064 (hc1 : 2064 % 4 = 0) (hc2 : 2064 % 16 ≠ 0) (hc3 : 2064 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2064 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2064 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_2065 (hc1 : 2065 % 4 = 0) (hc2 : 2065 % 16 ≠ 0) (hc3 : 2065 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2065 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2065 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2066 (hc1 : 2066 % 4 = 0) (hc2 : 2066 % 16 ≠ 0) (hc3 : 2066 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2066 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2066 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2067 (hc1 : 2067 % 4 = 0) (hc2 : 2067 % 16 ≠ 0) (hc3 : 2067 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2067 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2067 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2068 (hc1 : 2068 % 4 = 0) (hc2 : 2068 % 16 ≠ 0) (hc3 : 2068 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2068 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2068 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨29, 35, 1, 1, by norm_num⟩
private theorem exists_2069 (hc1 : 2069 % 4 = 0) (hc2 : 2069 % 16 ≠ 0) (hc3 : 2069 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2069 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2069 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2070 (hc1 : 2070 % 4 = 0) (hc2 : 2070 % 16 ≠ 0) (hc3 : 2070 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2070 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2070 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2071 (hc1 : 2071 % 4 = 0) (hc2 : 2071 % 16 ≠ 0) (hc3 : 2071 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2071 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2071 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2072 (hc1 : 2072 % 4 = 0) (hc2 : 2072 % 16 ≠ 0) (hc3 : 2072 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2072 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2072 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨30, 34, 2, 0, by norm_num⟩
private theorem exists_2073 (hc1 : 2073 % 4 = 0) (hc2 : 2073 % 16 ≠ 0) (hc3 : 2073 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2073 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2073 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2074 (hc1 : 2074 % 4 = 0) (hc2 : 2074 % 16 ≠ 0) (hc3 : 2074 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2074 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2074 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2075 (hc1 : 2075 % 4 = 0) (hc2 : 2075 % 16 ≠ 0) (hc3 : 2075 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2075 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2075 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2076 (hc1 : 2076 % 4 = 0) (hc2 : 2076 % 16 ≠ 0) (hc3 : 2076 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2076 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2076 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨7, 45, 1, 1, by norm_num⟩
private theorem exists_2077 (hc1 : 2077 % 4 = 0) (hc2 : 2077 % 16 ≠ 0) (hc3 : 2077 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2077 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2077 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2078 (hc1 : 2078 % 4 = 0) (hc2 : 2078 % 16 ≠ 0) (hc3 : 2078 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2078 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2078 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2079 (hc1 : 2079 % 4 = 0) (hc2 : 2079 % 16 ≠ 0) (hc3 : 2079 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2079 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2079 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2080 (hc1 : 2080 % 4 = 0) (hc2 : 2080 % 16 ≠ 0) (hc3 : 2080 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2080 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2080 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_2081 (hc1 : 2081 % 4 = 0) (hc2 : 2081 % 16 ≠ 0) (hc3 : 2081 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2081 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2081 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2082 (hc1 : 2082 % 4 = 0) (hc2 : 2082 % 16 ≠ 0) (hc3 : 2082 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2082 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2082 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2083 (hc1 : 2083 % 4 = 0) (hc2 : 2083 % 16 ≠ 0) (hc3 : 2083 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2083 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2083 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2084 (hc1 : 2084 % 4 = 0) (hc2 : 2084 % 16 ≠ 0) (hc3 : 2084 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2084 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2084 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd ⟨11, 20, by decide⟩ hc4
private theorem exists_2085 (hc1 : 2085 % 4 = 0) (hc2 : 2085 % 16 ≠ 0) (hc3 : 2085 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2085 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2085 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2086 (hc1 : 2086 % 4 = 0) (hc2 : 2086 % 16 ≠ 0) (hc3 : 2086 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2086 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2086 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2087 (hc1 : 2087 % 4 = 0) (hc2 : 2087 % 16 ≠ 0) (hc3 : 2087 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2087 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2087 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2088 (hc1 : 2088 % 4 = 0) (hc2 : 2088 % 16 ≠ 0) (hc3 : 2088 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2088 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2088 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd ⟨9, 21, by decide⟩ hc4
private theorem exists_2089 (hc1 : 2089 % 4 = 0) (hc2 : 2089 % 16 ≠ 0) (hc3 : 2089 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2089 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2089 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2090 (hc1 : 2090 % 4 = 0) (hc2 : 2090 % 16 ≠ 0) (hc3 : 2090 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2090 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2090 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2091 (hc1 : 2091 % 4 = 0) (hc2 : 2091 % 16 ≠ 0) (hc3 : 2091 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2091 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2091 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2092 (hc1 : 2092 % 4 = 0) (hc2 : 2092 % 16 ≠ 0) (hc3 : 2092 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2092 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2092 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨9, 43, 3, 3, by norm_num⟩
private theorem exists_2093 (hc1 : 2093 % 4 = 0) (hc2 : 2093 % 16 ≠ 0) (hc3 : 2093 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2093 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2093 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2094 (hc1 : 2094 % 4 = 0) (hc2 : 2094 % 16 ≠ 0) (hc3 : 2094 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2094 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2094 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2095 (hc1 : 2095 % 4 = 0) (hc2 : 2095 % 16 ≠ 0) (hc3 : 2095 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2095 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2095 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2096 (hc1 : 2096 % 4 = 0) (hc2 : 2096 % 16 ≠ 0) (hc3 : 2096 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2096 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2096 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_2097 (hc1 : 2097 % 4 = 0) (hc2 : 2097 % 16 ≠ 0) (hc3 : 2097 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2097 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2097 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2098 (hc1 : 2098 % 4 = 0) (hc2 : 2098 % 16 ≠ 0) (hc3 : 2098 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2098 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2098 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2099 (hc1 : 2099 % 4 = 0) (hc2 : 2099 % 16 ≠ 0) (hc3 : 2099 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2099 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2099 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2100 (hc1 : 2100 % 4 = 0) (hc2 : 2100 % 16 ≠ 0) (hc3 : 2100 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2100 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2100 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨27, 37, 1, 1, by norm_num⟩
private theorem exists_2101 (hc1 : 2101 % 4 = 0) (hc2 : 2101 % 16 ≠ 0) (hc3 : 2101 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2101 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2101 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2102 (hc1 : 2102 % 4 = 0) (hc2 : 2102 % 16 ≠ 0) (hc3 : 2102 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2102 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2102 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2103 (hc1 : 2103 % 4 = 0) (hc2 : 2103 % 16 ≠ 0) (hc3 : 2103 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2103 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2103 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2104 (hc1 : 2104 % 4 = 0) (hc2 : 2104 % 16 ≠ 0) (hc3 : 2104 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2104 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2104 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨18, 42, 2, 0, by norm_num⟩
private theorem exists_2105 (hc1 : 2105 % 4 = 0) (hc2 : 2105 % 16 ≠ 0) (hc3 : 2105 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2105 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2105 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2106 (hc1 : 2106 % 4 = 0) (hc2 : 2106 % 16 ≠ 0) (hc3 : 2106 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2106 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2106 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2107 (hc1 : 2107 % 4 = 0) (hc2 : 2107 % 16 ≠ 0) (hc3 : 2107 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2107 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2107 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2108 (hc1 : 2108 % 4 = 0) (hc2 : 2108 % 16 ≠ 0) (hc3 : 2108 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2108 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2108 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨9, 45, 1, 1, by norm_num⟩
private theorem exists_2109 (hc1 : 2109 % 4 = 0) (hc2 : 2109 % 16 ≠ 0) (hc3 : 2109 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2109 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2109 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2110 (hc1 : 2110 % 4 = 0) (hc2 : 2110 % 16 ≠ 0) (hc3 : 2110 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2110 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2110 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2111 (hc1 : 2111 % 4 = 0) (hc2 : 2111 % 16 ≠ 0) (hc3 : 2111 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2111 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2111 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2112 (hc1 : 2112 % 4 = 0) (hc2 : 2112 % 16 ≠ 0) (hc3 : 2112 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2112 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2112 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_2113 (hc1 : 2113 % 4 = 0) (hc2 : 2113 % 16 ≠ 0) (hc3 : 2113 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2113 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2113 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2114 (hc1 : 2114 % 4 = 0) (hc2 : 2114 % 16 ≠ 0) (hc3 : 2114 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2114 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2114 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2115 (hc1 : 2115 % 4 = 0) (hc2 : 2115 % 16 ≠ 0) (hc3 : 2115 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2115 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2115 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2116 (hc1 : 2116 % 4 = 0) (hc2 : 2116 % 16 ≠ 0) (hc3 : 2116 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2116 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2116 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd ⟨0, 23, by decide⟩ hc4
private theorem exists_2117 (hc1 : 2117 % 4 = 0) (hc2 : 2117 % 16 ≠ 0) (hc3 : 2117 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2117 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2117 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2118 (hc1 : 2118 % 4 = 0) (hc2 : 2118 % 16 ≠ 0) (hc3 : 2118 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2118 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2118 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2119 (hc1 : 2119 % 4 = 0) (hc2 : 2119 % 16 ≠ 0) (hc3 : 2119 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2119 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2119 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2120 (hc1 : 2120 % 4 = 0) (hc2 : 2120 % 16 ≠ 0) (hc3 : 2120 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2120 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2120 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd ⟨1, 23, by decide⟩ hc4
private theorem exists_2121 (hc1 : 2121 % 4 = 0) (hc2 : 2121 % 16 ≠ 0) (hc3 : 2121 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2121 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2121 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2122 (hc1 : 2122 % 4 = 0) (hc2 : 2122 % 16 ≠ 0) (hc3 : 2122 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2122 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2122 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2123 (hc1 : 2123 % 4 = 0) (hc2 : 2123 % 16 ≠ 0) (hc3 : 2123 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2123 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2123 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2124 (hc1 : 2124 % 4 = 0) (hc2 : 2124 % 16 ≠ 0) (hc3 : 2124 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2124 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2124 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨21, 41, 1, 1, by norm_num⟩
private theorem exists_2125 (hc1 : 2125 % 4 = 0) (hc2 : 2125 % 16 ≠ 0) (hc3 : 2125 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2125 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2125 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2126 (hc1 : 2126 % 4 = 0) (hc2 : 2126 % 16 ≠ 0) (hc3 : 2126 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2126 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2126 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2127 (hc1 : 2127 % 4 = 0) (hc2 : 2127 % 16 ≠ 0) (hc3 : 2127 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2127 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2127 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2128 (hc1 : 2128 % 4 = 0) (hc2 : 2128 % 16 ≠ 0) (hc3 : 2128 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2128 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2128 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_2129 (hc1 : 2129 % 4 = 0) (hc2 : 2129 % 16 ≠ 0) (hc3 : 2129 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2129 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2129 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2130 (hc1 : 2130 % 4 = 0) (hc2 : 2130 % 16 ≠ 0) (hc3 : 2130 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2130 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2130 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2131 (hc1 : 2131 % 4 = 0) (hc2 : 2131 % 16 ≠ 0) (hc3 : 2131 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2131 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2131 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2132 (hc1 : 2132 % 4 = 0) (hc2 : 2132 % 16 ≠ 0) (hc3 : 2132 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2132 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2132 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd ⟨2, 23, by decide⟩ hc4
private theorem exists_2133 (hc1 : 2133 % 4 = 0) (hc2 : 2133 % 16 ≠ 0) (hc3 : 2133 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2133 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2133 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2134 (hc1 : 2134 % 4 = 0) (hc2 : 2134 % 16 ≠ 0) (hc3 : 2134 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2134 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2134 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2135 (hc1 : 2135 % 4 = 0) (hc2 : 2135 % 16 ≠ 0) (hc3 : 2135 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2135 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2135 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2136 (hc1 : 2136 % 4 = 0) (hc2 : 2136 % 16 ≠ 0) (hc3 : 2136 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2136 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2136 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨2, 46, 2, 0, by norm_num⟩
private theorem exists_2137 (hc1 : 2137 % 4 = 0) (hc2 : 2137 % 16 ≠ 0) (hc3 : 2137 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2137 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2137 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2138 (hc1 : 2138 % 4 = 0) (hc2 : 2138 % 16 ≠ 0) (hc3 : 2138 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2138 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2138 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2139 (hc1 : 2139 % 4 = 0) (hc2 : 2139 % 16 ≠ 0) (hc3 : 2139 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2139 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2139 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2140 (hc1 : 2140 % 4 = 0) (hc2 : 2140 % 16 ≠ 0) (hc3 : 2140 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2140 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2140 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨17, 43, 1, 1, by norm_num⟩
private theorem exists_2141 (hc1 : 2141 % 4 = 0) (hc2 : 2141 % 16 ≠ 0) (hc3 : 2141 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2141 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2141 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2142 (hc1 : 2142 % 4 = 0) (hc2 : 2142 % 16 ≠ 0) (hc3 : 2142 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2142 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2142 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2143 (hc1 : 2143 % 4 = 0) (hc2 : 2143 % 16 ≠ 0) (hc3 : 2143 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2143 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2143 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2144 (hc1 : 2144 % 4 = 0) (hc2 : 2144 % 16 ≠ 0) (hc3 : 2144 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2144 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2144 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_2145 (hc1 : 2145 % 4 = 0) (hc2 : 2145 % 16 ≠ 0) (hc3 : 2145 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2145 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2145 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2146 (hc1 : 2146 % 4 = 0) (hc2 : 2146 % 16 ≠ 0) (hc3 : 2146 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2146 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2146 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2147 (hc1 : 2147 % 4 = 0) (hc2 : 2147 % 16 ≠ 0) (hc3 : 2147 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2147 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2147 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2148 (hc1 : 2148 % 4 = 0) (hc2 : 2148 % 16 ≠ 0) (hc3 : 2148 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2148 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2148 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨11, 45, 1, 1, by norm_num⟩
private theorem exists_2149 (hc1 : 2149 % 4 = 0) (hc2 : 2149 % 16 ≠ 0) (hc3 : 2149 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2149 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2149 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2150 (hc1 : 2150 % 4 = 0) (hc2 : 2150 % 16 ≠ 0) (hc3 : 2150 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2150 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2150 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2151 (hc1 : 2151 % 4 = 0) (hc2 : 2151 % 16 ≠ 0) (hc3 : 2151 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2151 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2151 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2152 (hc1 : 2152 % 4 = 0) (hc2 : 2152 % 16 ≠ 0) (hc3 : 2152 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2152 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2152 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd ⟨3, 23, by decide⟩ hc4
private theorem exists_2153 (hc1 : 2153 % 4 = 0) (hc2 : 2153 % 16 ≠ 0) (hc3 : 2153 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2153 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2153 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2154 (hc1 : 2154 % 4 = 0) (hc2 : 2154 % 16 ≠ 0) (hc3 : 2154 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2154 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2154 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2155 (hc1 : 2155 % 4 = 0) (hc2 : 2155 % 16 ≠ 0) (hc3 : 2155 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2155 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2155 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2156 (hc1 : 2156 % 4 = 0) (hc2 : 2156 % 16 ≠ 0) (hc3 : 2156 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2156 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2156 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨7, 45, 3, 1, by norm_num⟩
private theorem exists_2157 (hc1 : 2157 % 4 = 0) (hc2 : 2157 % 16 ≠ 0) (hc3 : 2157 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2157 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2157 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2158 (hc1 : 2158 % 4 = 0) (hc2 : 2158 % 16 ≠ 0) (hc3 : 2158 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2158 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2158 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2159 (hc1 : 2159 % 4 = 0) (hc2 : 2159 % 16 ≠ 0) (hc3 : 2159 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2159 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2159 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2160 (hc1 : 2160 % 4 = 0) (hc2 : 2160 % 16 ≠ 0) (hc3 : 2160 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2160 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2160 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_2161 (hc1 : 2161 % 4 = 0) (hc2 : 2161 % 16 ≠ 0) (hc3 : 2161 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2161 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2161 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2162 (hc1 : 2162 % 4 = 0) (hc2 : 2162 % 16 ≠ 0) (hc3 : 2162 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2162 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2162 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2163 (hc1 : 2163 % 4 = 0) (hc2 : 2163 % 16 ≠ 0) (hc3 : 2163 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2163 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2163 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2164 (hc1 : 2164 % 4 = 0) (hc2 : 2164 % 16 ≠ 0) (hc3 : 2164 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2164 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2164 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd ⟨10, 21, by decide⟩ hc4
private theorem exists_2165 (hc1 : 2165 % 4 = 0) (hc2 : 2165 % 16 ≠ 0) (hc3 : 2165 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2165 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2165 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2166 (hc1 : 2166 % 4 = 0) (hc2 : 2166 % 16 ≠ 0) (hc3 : 2166 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2166 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2166 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2167 (hc1 : 2167 % 4 = 0) (hc2 : 2167 % 16 ≠ 0) (hc3 : 2167 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2167 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2167 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2168 (hc1 : 2168 % 4 = 0) (hc2 : 2168 % 16 ≠ 0) (hc3 : 2168 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2168 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2168 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨6, 46, 2, 0, by norm_num⟩
private theorem exists_2169 (hc1 : 2169 % 4 = 0) (hc2 : 2169 % 16 ≠ 0) (hc3 : 2169 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2169 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2169 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2170 (hc1 : 2170 % 4 = 0) (hc2 : 2170 % 16 ≠ 0) (hc3 : 2170 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2170 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2170 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2171 (hc1 : 2171 % 4 = 0) (hc2 : 2171 % 16 ≠ 0) (hc3 : 2171 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2171 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2171 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2172 (hc1 : 2172 % 4 = 0) (hc2 : 2172 % 16 ≠ 0) (hc3 : 2172 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2172 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2172 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨5, 39, 5, 1, by norm_num⟩
private theorem exists_2173 (hc1 : 2173 % 4 = 0) (hc2 : 2173 % 16 ≠ 0) (hc3 : 2173 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2173 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2173 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2174 (hc1 : 2174 % 4 = 0) (hc2 : 2174 % 16 ≠ 0) (hc3 : 2174 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2174 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2174 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2175 (hc1 : 2175 % 4 = 0) (hc2 : 2175 % 16 ≠ 0) (hc3 : 2175 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2175 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2175 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2176 (hc1 : 2176 % 4 = 0) (hc2 : 2176 % 16 ≠ 0) (hc3 : 2176 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2176 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2176 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_2177 (hc1 : 2177 % 4 = 0) (hc2 : 2177 % 16 ≠ 0) (hc3 : 2177 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2177 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2177 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2178 (hc1 : 2178 % 4 = 0) (hc2 : 2178 % 16 ≠ 0) (hc3 : 2178 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2178 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2178 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2179 (hc1 : 2179 % 4 = 0) (hc2 : 2179 % 16 ≠ 0) (hc3 : 2179 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2179 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2179 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2180 (hc1 : 2180 % 4 = 0) (hc2 : 2180 % 16 ≠ 0) (hc3 : 2180 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2180 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2180 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd ⟨4, 23, by decide⟩ hc4
private theorem exists_2181 (hc1 : 2181 % 4 = 0) (hc2 : 2181 % 16 ≠ 0) (hc3 : 2181 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2181 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2181 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2182 (hc1 : 2182 % 4 = 0) (hc2 : 2182 % 16 ≠ 0) (hc3 : 2182 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2182 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2182 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2183 (hc1 : 2183 % 4 = 0) (hc2 : 2183 % 16 ≠ 0) (hc3 : 2183 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2183 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2183 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2184 (hc1 : 2184 % 4 = 0) (hc2 : 2184 % 16 ≠ 0) (hc3 : 2184 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2184 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2184 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨6, 46, 2, 2, by norm_num⟩
private theorem exists_2185 (hc1 : 2185 % 4 = 0) (hc2 : 2185 % 16 ≠ 0) (hc3 : 2185 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2185 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2185 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2186 (hc1 : 2186 % 4 = 0) (hc2 : 2186 % 16 ≠ 0) (hc3 : 2186 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2186 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2186 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2187 (hc1 : 2187 % 4 = 0) (hc2 : 2187 % 16 ≠ 0) (hc3 : 2187 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2187 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2187 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2188 (hc1 : 2188 % 4 = 0) (hc2 : 2188 % 16 ≠ 0) (hc3 : 2188 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2188 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2188 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨31, 35, 1, 1, by norm_num⟩
private theorem exists_2189 (hc1 : 2189 % 4 = 0) (hc2 : 2189 % 16 ≠ 0) (hc3 : 2189 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2189 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2189 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2190 (hc1 : 2190 % 4 = 0) (hc2 : 2190 % 16 ≠ 0) (hc3 : 2190 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2190 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2190 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2191 (hc1 : 2191 % 4 = 0) (hc2 : 2191 % 16 ≠ 0) (hc3 : 2191 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2191 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2191 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2192 (hc1 : 2192 % 4 = 0) (hc2 : 2192 % 16 ≠ 0) (hc3 : 2192 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2192 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2192 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_2193 (hc1 : 2193 % 4 = 0) (hc2 : 2193 % 16 ≠ 0) (hc3 : 2193 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2193 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2193 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2194 (hc1 : 2194 % 4 = 0) (hc2 : 2194 % 16 ≠ 0) (hc3 : 2194 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2194 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2194 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2195 (hc1 : 2195 % 4 = 0) (hc2 : 2195 % 16 ≠ 0) (hc3 : 2195 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2195 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2195 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2196 (hc1 : 2196 % 4 = 0) (hc2 : 2196 % 16 ≠ 0) (hc3 : 2196 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2196 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2196 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd ⟨15, 18, by decide⟩ hc4
private theorem exists_2197 (hc1 : 2197 % 4 = 0) (hc2 : 2197 % 16 ≠ 0) (hc3 : 2197 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2197 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2197 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2198 (hc1 : 2198 % 4 = 0) (hc2 : 2198 % 16 ≠ 0) (hc3 : 2198 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2198 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2198 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2199 (hc1 : 2199 % 4 = 0) (hc2 : 2199 % 16 ≠ 0) (hc3 : 2199 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2199 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2199 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2200 (hc1 : 2200 % 4 = 0) (hc2 : 2200 % 16 ≠ 0) (hc3 : 2200 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2200 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2200 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨22, 38, 4, 2, by norm_num⟩
private theorem exists_2201 (hc1 : 2201 % 4 = 0) (hc2 : 2201 % 16 ≠ 0) (hc3 : 2201 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2201 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2201 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2202 (hc1 : 2202 % 4 = 0) (hc2 : 2202 % 16 ≠ 0) (hc3 : 2202 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2202 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2202 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2203 (hc1 : 2203 % 4 = 0) (hc2 : 2203 % 16 ≠ 0) (hc3 : 2203 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2203 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2203 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2204 (hc1 : 2204 % 4 = 0) (hc2 : 2204 % 16 ≠ 0) (hc3 : 2204 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2204 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2204 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨21, 41, 3, 1, by norm_num⟩
private theorem exists_2205 (hc1 : 2205 % 4 = 0) (hc2 : 2205 % 16 ≠ 0) (hc3 : 2205 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2205 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2205 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2206 (hc1 : 2206 % 4 = 0) (hc2 : 2206 % 16 ≠ 0) (hc3 : 2206 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2206 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2206 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2207 (hc1 : 2207 % 4 = 0) (hc2 : 2207 % 16 ≠ 0) (hc3 : 2207 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2207 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2207 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2208 (hc1 : 2208 % 4 = 0) (hc2 : 2208 % 16 ≠ 0) (hc3 : 2208 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2208 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2208 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_2209 (hc1 : 2209 % 4 = 0) (hc2 : 2209 % 16 ≠ 0) (hc3 : 2209 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2209 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2209 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2210 (hc1 : 2210 % 4 = 0) (hc2 : 2210 % 16 ≠ 0) (hc3 : 2210 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2210 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2210 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2211 (hc1 : 2211 % 4 = 0) (hc2 : 2211 % 16 ≠ 0) (hc3 : 2211 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2211 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2211 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2212 (hc1 : 2212 % 4 = 0) (hc2 : 2212 % 16 ≠ 0) (hc3 : 2212 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2212 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2212 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨1, 47, 1, 1, by norm_num⟩
private theorem exists_2213 (hc1 : 2213 % 4 = 0) (hc2 : 2213 % 16 ≠ 0) (hc3 : 2213 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2213 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2213 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2214 (hc1 : 2214 % 4 = 0) (hc2 : 2214 % 16 ≠ 0) (hc3 : 2214 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2214 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2214 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2215 (hc1 : 2215 % 4 = 0) (hc2 : 2215 % 16 ≠ 0) (hc3 : 2215 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2215 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2215 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2216 (hc1 : 2216 % 4 = 0) (hc2 : 2216 % 16 ≠ 0) (hc3 : 2216 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2216 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2216 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd ⟨5, 23, by decide⟩ hc4
private theorem exists_2217 (hc1 : 2217 % 4 = 0) (hc2 : 2217 % 16 ≠ 0) (hc3 : 2217 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2217 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2217 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2218 (hc1 : 2218 % 4 = 0) (hc2 : 2218 % 16 ≠ 0) (hc3 : 2218 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2218 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2218 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2219 (hc1 : 2219 % 4 = 0) (hc2 : 2219 % 16 ≠ 0) (hc3 : 2219 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2219 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2219 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2220 (hc1 : 2220 % 4 = 0) (hc2 : 2220 % 16 ≠ 0) (hc3 : 2220 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2220 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2220 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨3, 47, 1, 1, by norm_num⟩
private theorem exists_2221 (hc1 : 2221 % 4 = 0) (hc2 : 2221 % 16 ≠ 0) (hc3 : 2221 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2221 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2221 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2222 (hc1 : 2222 % 4 = 0) (hc2 : 2222 % 16 ≠ 0) (hc3 : 2222 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2222 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2222 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2223 (hc1 : 2223 % 4 = 0) (hc2 : 2223 % 16 ≠ 0) (hc3 : 2223 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2223 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2223 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2224 (hc1 : 2224 % 4 = 0) (hc2 : 2224 % 16 ≠ 0) (hc3 : 2224 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2224 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2224 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_2225 (hc1 : 2225 % 4 = 0) (hc2 : 2225 % 16 ≠ 0) (hc3 : 2225 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2225 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2225 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2226 (hc1 : 2226 % 4 = 0) (hc2 : 2226 % 16 ≠ 0) (hc3 : 2226 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2226 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2226 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2227 (hc1 : 2227 % 4 = 0) (hc2 : 2227 % 16 ≠ 0) (hc3 : 2227 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2227 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2227 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2228 (hc1 : 2228 % 4 = 0) (hc2 : 2228 % 16 ≠ 0) (hc3 : 2228 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2228 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2228 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd ⟨14, 19, by decide⟩ hc4
private theorem exists_2229 (hc1 : 2229 % 4 = 0) (hc2 : 2229 % 16 ≠ 0) (hc3 : 2229 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2229 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2229 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2230 (hc1 : 2230 % 4 = 0) (hc2 : 2230 % 16 ≠ 0) (hc3 : 2230 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2230 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2230 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2231 (hc1 : 2231 % 4 = 0) (hc2 : 2231 % 16 ≠ 0) (hc3 : 2231 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2231 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2231 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2232 (hc1 : 2232 % 4 = 0) (hc2 : 2232 % 16 ≠ 0) (hc3 : 2232 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2232 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2232 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨10, 46, 2, 0, by norm_num⟩
private theorem exists_2233 (hc1 : 2233 % 4 = 0) (hc2 : 2233 % 16 ≠ 0) (hc3 : 2233 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2233 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2233 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2234 (hc1 : 2234 % 4 = 0) (hc2 : 2234 % 16 ≠ 0) (hc3 : 2234 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2234 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2234 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2235 (hc1 : 2235 % 4 = 0) (hc2 : 2235 % 16 ≠ 0) (hc3 : 2235 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2235 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2235 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2236 (hc1 : 2236 % 4 = 0) (hc2 : 2236 % 16 ≠ 0) (hc3 : 2236 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2236 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2236 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨5, 47, 1, 1, by norm_num⟩
private theorem exists_2237 (hc1 : 2237 % 4 = 0) (hc2 : 2237 % 16 ≠ 0) (hc3 : 2237 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2237 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2237 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2238 (hc1 : 2238 % 4 = 0) (hc2 : 2238 % 16 ≠ 0) (hc3 : 2238 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2238 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2238 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2239 (hc1 : 2239 % 4 = 0) (hc2 : 2239 % 16 ≠ 0) (hc3 : 2239 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2239 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2239 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2240 (hc1 : 2240 % 4 = 0) (hc2 : 2240 % 16 ≠ 0) (hc3 : 2240 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2240 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2240 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_2241 (hc1 : 2241 % 4 = 0) (hc2 : 2241 % 16 ≠ 0) (hc3 : 2241 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2241 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2241 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2242 (hc1 : 2242 % 4 = 0) (hc2 : 2242 % 16 ≠ 0) (hc3 : 2242 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2242 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2242 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2243 (hc1 : 2243 % 4 = 0) (hc2 : 2243 % 16 ≠ 0) (hc3 : 2243 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2243 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2243 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2244 (hc1 : 2244 % 4 = 0) (hc2 : 2244 % 16 ≠ 0) (hc3 : 2244 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2244 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2244 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨28, 38, 2, 0, by norm_num⟩
private theorem exists_2245 (hc1 : 2245 % 4 = 0) (hc2 : 2245 % 16 ≠ 0) (hc3 : 2245 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2245 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2245 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2246 (hc1 : 2246 % 4 = 0) (hc2 : 2246 % 16 ≠ 0) (hc3 : 2246 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2246 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2246 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2247 (hc1 : 2247 % 4 = 0) (hc2 : 2247 % 16 ≠ 0) (hc3 : 2247 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2247 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2247 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2248 (hc1 : 2248 % 4 = 0) (hc2 : 2248 % 16 ≠ 0) (hc3 : 2248 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2248 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2248 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd ⟨11, 21, by decide⟩ hc4
private theorem exists_2249 (hc1 : 2249 % 4 = 0) (hc2 : 2249 % 16 ≠ 0) (hc3 : 2249 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2249 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2249 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2250 (hc1 : 2250 % 4 = 0) (hc2 : 2250 % 16 ≠ 0) (hc3 : 2250 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2250 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2250 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2251 (hc1 : 2251 % 4 = 0) (hc2 : 2251 % 16 ≠ 0) (hc3 : 2251 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2251 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2251 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2252 (hc1 : 2252 % 4 = 0) (hc2 : 2252 % 16 ≠ 0) (hc3 : 2252 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2252 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2252 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨15, 45, 1, 1, by norm_num⟩
private theorem exists_2253 (hc1 : 2253 % 4 = 0) (hc2 : 2253 % 16 ≠ 0) (hc3 : 2253 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2253 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2253 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2254 (hc1 : 2254 % 4 = 0) (hc2 : 2254 % 16 ≠ 0) (hc3 : 2254 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2254 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2254 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2255 (hc1 : 2255 % 4 = 0) (hc2 : 2255 % 16 ≠ 0) (hc3 : 2255 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2255 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2255 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2256 (hc1 : 2256 % 4 = 0) (hc2 : 2256 % 16 ≠ 0) (hc3 : 2256 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2256 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2256 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_2257 (hc1 : 2257 % 4 = 0) (hc2 : 2257 % 16 ≠ 0) (hc3 : 2257 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2257 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2257 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2258 (hc1 : 2258 % 4 = 0) (hc2 : 2258 % 16 ≠ 0) (hc3 : 2258 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2258 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2258 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2259 (hc1 : 2259 % 4 = 0) (hc2 : 2259 % 16 ≠ 0) (hc3 : 2259 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2259 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2259 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2260 (hc1 : 2260 % 4 = 0) (hc2 : 2260 % 16 ≠ 0) (hc3 : 2260 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2260 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2260 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd ⟨6, 23, by decide⟩ hc4
private theorem exists_2261 (hc1 : 2261 % 4 = 0) (hc2 : 2261 % 16 ≠ 0) (hc3 : 2261 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2261 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2261 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2262 (hc1 : 2262 % 4 = 0) (hc2 : 2262 % 16 ≠ 0) (hc3 : 2262 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2262 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2262 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2263 (hc1 : 2263 % 4 = 0) (hc2 : 2263 % 16 ≠ 0) (hc3 : 2263 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2263 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2263 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2264 (hc1 : 2264 % 4 = 0) (hc2 : 2264 % 16 ≠ 0) (hc3 : 2264 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2264 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2264 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨22, 42, 2, 0, by norm_num⟩
private theorem exists_2265 (hc1 : 2265 % 4 = 0) (hc2 : 2265 % 16 ≠ 0) (hc3 : 2265 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2265 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2265 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2266 (hc1 : 2266 % 4 = 0) (hc2 : 2266 % 16 ≠ 0) (hc3 : 2266 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2266 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2266 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2267 (hc1 : 2267 % 4 = 0) (hc2 : 2267 % 16 ≠ 0) (hc3 : 2267 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2267 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2267 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2268 (hc1 : 2268 % 4 = 0) (hc2 : 2268 % 16 ≠ 0) (hc3 : 2268 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2268 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2268 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨31, 35, 3, 1, by norm_num⟩
private theorem exists_2269 (hc1 : 2269 % 4 = 0) (hc2 : 2269 % 16 ≠ 0) (hc3 : 2269 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2269 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2269 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2270 (hc1 : 2270 % 4 = 0) (hc2 : 2270 % 16 ≠ 0) (hc3 : 2270 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2270 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2270 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2271 (hc1 : 2271 % 4 = 0) (hc2 : 2271 % 16 ≠ 0) (hc3 : 2271 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2271 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2271 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2272 (hc1 : 2272 % 4 = 0) (hc2 : 2272 % 16 ≠ 0) (hc3 : 2272 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2272 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2272 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_2273 (hc1 : 2273 % 4 = 0) (hc2 : 2273 % 16 ≠ 0) (hc3 : 2273 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2273 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2273 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2274 (hc1 : 2274 % 4 = 0) (hc2 : 2274 % 16 ≠ 0) (hc3 : 2274 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2274 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2274 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2275 (hc1 : 2275 % 4 = 0) (hc2 : 2275 % 16 ≠ 0) (hc3 : 2275 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2275 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2275 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2276 (hc1 : 2276 % 4 = 0) (hc2 : 2276 % 16 ≠ 0) (hc3 : 2276 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2276 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2276 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd ⟨13, 20, by decide⟩ hc4
private theorem exists_2277 (hc1 : 2277 % 4 = 0) (hc2 : 2277 % 16 ≠ 0) (hc3 : 2277 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2277 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2277 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2278 (hc1 : 2278 % 4 = 0) (hc2 : 2278 % 16 ≠ 0) (hc3 : 2278 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2278 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2278 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2279 (hc1 : 2279 % 4 = 0) (hc2 : 2279 % 16 ≠ 0) (hc3 : 2279 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2279 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2279 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2280 (hc1 : 2280 % 4 = 0) (hc2 : 2280 % 16 ≠ 0) (hc3 : 2280 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2280 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2280 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨22, 42, 2, 2, by norm_num⟩
private theorem exists_2281 (hc1 : 2281 % 4 = 0) (hc2 : 2281 % 16 ≠ 0) (hc3 : 2281 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2281 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2281 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2282 (hc1 : 2282 % 4 = 0) (hc2 : 2282 % 16 ≠ 0) (hc3 : 2282 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2282 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2282 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2283 (hc1 : 2283 % 4 = 0) (hc2 : 2283 % 16 ≠ 0) (hc3 : 2283 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2283 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2283 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2284 (hc1 : 2284 % 4 = 0) (hc2 : 2284 % 16 ≠ 0) (hc3 : 2284 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2284 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2284 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨21, 41, 3, 3, by norm_num⟩
private theorem exists_2285 (hc1 : 2285 % 4 = 0) (hc2 : 2285 % 16 ≠ 0) (hc3 : 2285 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2285 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2285 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2286 (hc1 : 2286 % 4 = 0) (hc2 : 2286 % 16 ≠ 0) (hc3 : 2286 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2286 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2286 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2287 (hc1 : 2287 % 4 = 0) (hc2 : 2287 % 16 ≠ 0) (hc3 : 2287 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2287 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2287 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2288 (hc1 : 2288 % 4 = 0) (hc2 : 2288 % 16 ≠ 0) (hc3 : 2288 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2288 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2288 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd rfl hc2
private theorem exists_2289 (hc1 : 2289 % 4 = 0) (hc2 : 2289 % 16 ≠ 0) (hc3 : 2289 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2289 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2289 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2290 (hc1 : 2290 % 4 = 0) (hc2 : 2290 % 16 ≠ 0) (hc3 : 2290 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2290 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2290 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2291 (hc1 : 2291 % 4 = 0) (hc2 : 2291 % 16 ≠ 0) (hc3 : 2291 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2291 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2291 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2292 (hc1 : 2292 % 4 = 0) (hc2 : 2292 % 16 ≠ 0) (hc3 : 2292 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2292 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2292 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨9, 47, 1, 1, by norm_num⟩
private theorem exists_2293 (hc1 : 2293 % 4 = 0) (hc2 : 2293 % 16 ≠ 0) (hc3 : 2293 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2293 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2293 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2294 (hc1 : 2294 % 4 = 0) (hc2 : 2294 % 16 ≠ 0) (hc3 : 2294 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2294 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2294 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2295 (hc1 : 2295 % 4 = 0) (hc2 : 2295 % 16 ≠ 0) (hc3 : 2295 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2295 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2295 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2296 (hc1 : 2296 % 4 = 0) (hc2 : 2296 % 16 ≠ 0) (hc3 : 2296 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2296 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2296 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨10, 30, 6, 0, by norm_num⟩
private theorem exists_2297 (hc1 : 2297 % 4 = 0) (hc2 : 2297 % 16 ≠ 0) (hc3 : 2297 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2297 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2297 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2298 (hc1 : 2298 % 4 = 0) (hc2 : 2298 % 16 ≠ 0) (hc3 : 2298 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2298 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2298 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2299 (hc1 : 2299 % 4 = 0) (hc2 : 2299 % 16 ≠ 0) (hc3 : 2299 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2299 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2299 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact absurd hc1 (by decide)
private theorem exists_2300 (hc1 : 2300 % 4 = 0) (hc2 : 2300 % 16 ≠ 0) (hc3 : 2300 ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, 2300 / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, 2300 = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 :=
  by exact ⟨3, 47, 3, 1, by norm_num⟩
private theorem exists_block_2001_2020 (m : ℕ) (hlo : 2001 ≤ m) (hhi : m ≤ 2020) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, m / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_2001 hc1 hc2 hc3 hc4
  · exact exists_2002 hc1 hc2 hc3 hc4
  · exact exists_2003 hc1 hc2 hc3 hc4
  · exact exists_2004 hc1 hc2 hc3 hc4
  · exact exists_2005 hc1 hc2 hc3 hc4
  · exact exists_2006 hc1 hc2 hc3 hc4
  · exact exists_2007 hc1 hc2 hc3 hc4
  · exact exists_2008 hc1 hc2 hc3 hc4
  · exact exists_2009 hc1 hc2 hc3 hc4
  · exact exists_2010 hc1 hc2 hc3 hc4
  · exact exists_2011 hc1 hc2 hc3 hc4
  · exact exists_2012 hc1 hc2 hc3 hc4
  · exact exists_2013 hc1 hc2 hc3 hc4
  · exact exists_2014 hc1 hc2 hc3 hc4
  · exact exists_2015 hc1 hc2 hc3 hc4
  · exact exists_2016 hc1 hc2 hc3 hc4
  · exact exists_2017 hc1 hc2 hc3 hc4
  · exact exists_2018 hc1 hc2 hc3 hc4
  · exact exists_2019 hc1 hc2 hc3 hc4
  · exact exists_2020 hc1 hc2 hc3 hc4
private theorem exists_block_2021_2040 (m : ℕ) (hlo : 2021 ≤ m) (hhi : m ≤ 2040) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, m / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_2021 hc1 hc2 hc3 hc4
  · exact exists_2022 hc1 hc2 hc3 hc4
  · exact exists_2023 hc1 hc2 hc3 hc4
  · exact exists_2024 hc1 hc2 hc3 hc4
  · exact exists_2025 hc1 hc2 hc3 hc4
  · exact exists_2026 hc1 hc2 hc3 hc4
  · exact exists_2027 hc1 hc2 hc3 hc4
  · exact exists_2028 hc1 hc2 hc3 hc4
  · exact exists_2029 hc1 hc2 hc3 hc4
  · exact exists_2030 hc1 hc2 hc3 hc4
  · exact exists_2031 hc1 hc2 hc3 hc4
  · exact exists_2032 hc1 hc2 hc3 hc4
  · exact exists_2033 hc1 hc2 hc3 hc4
  · exact exists_2034 hc1 hc2 hc3 hc4
  · exact exists_2035 hc1 hc2 hc3 hc4
  · exact exists_2036 hc1 hc2 hc3 hc4
  · exact exists_2037 hc1 hc2 hc3 hc4
  · exact exists_2038 hc1 hc2 hc3 hc4
  · exact exists_2039 hc1 hc2 hc3 hc4
  · exact exists_2040 hc1 hc2 hc3 hc4
private theorem exists_block_2041_2060 (m : ℕ) (hlo : 2041 ≤ m) (hhi : m ≤ 2060) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, m / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_2041 hc1 hc2 hc3 hc4
  · exact exists_2042 hc1 hc2 hc3 hc4
  · exact exists_2043 hc1 hc2 hc3 hc4
  · exact exists_2044 hc1 hc2 hc3 hc4
  · exact exists_2045 hc1 hc2 hc3 hc4
  · exact exists_2046 hc1 hc2 hc3 hc4
  · exact exists_2047 hc1 hc2 hc3 hc4
  · exact exists_2048 hc1 hc2 hc3 hc4
  · exact exists_2049 hc1 hc2 hc3 hc4
  · exact exists_2050 hc1 hc2 hc3 hc4
  · exact exists_2051 hc1 hc2 hc3 hc4
  · exact exists_2052 hc1 hc2 hc3 hc4
  · exact exists_2053 hc1 hc2 hc3 hc4
  · exact exists_2054 hc1 hc2 hc3 hc4
  · exact exists_2055 hc1 hc2 hc3 hc4
  · exact exists_2056 hc1 hc2 hc3 hc4
  · exact exists_2057 hc1 hc2 hc3 hc4
  · exact exists_2058 hc1 hc2 hc3 hc4
  · exact exists_2059 hc1 hc2 hc3 hc4
  · exact exists_2060 hc1 hc2 hc3 hc4
private theorem exists_block_2061_2080 (m : ℕ) (hlo : 2061 ≤ m) (hhi : m ≤ 2080) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, m / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_2061 hc1 hc2 hc3 hc4
  · exact exists_2062 hc1 hc2 hc3 hc4
  · exact exists_2063 hc1 hc2 hc3 hc4
  · exact exists_2064 hc1 hc2 hc3 hc4
  · exact exists_2065 hc1 hc2 hc3 hc4
  · exact exists_2066 hc1 hc2 hc3 hc4
  · exact exists_2067 hc1 hc2 hc3 hc4
  · exact exists_2068 hc1 hc2 hc3 hc4
  · exact exists_2069 hc1 hc2 hc3 hc4
  · exact exists_2070 hc1 hc2 hc3 hc4
  · exact exists_2071 hc1 hc2 hc3 hc4
  · exact exists_2072 hc1 hc2 hc3 hc4
  · exact exists_2073 hc1 hc2 hc3 hc4
  · exact exists_2074 hc1 hc2 hc3 hc4
  · exact exists_2075 hc1 hc2 hc3 hc4
  · exact exists_2076 hc1 hc2 hc3 hc4
  · exact exists_2077 hc1 hc2 hc3 hc4
  · exact exists_2078 hc1 hc2 hc3 hc4
  · exact exists_2079 hc1 hc2 hc3 hc4
  · exact exists_2080 hc1 hc2 hc3 hc4
private theorem exists_block_2081_2100 (m : ℕ) (hlo : 2081 ≤ m) (hhi : m ≤ 2100) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, m / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_2081 hc1 hc2 hc3 hc4
  · exact exists_2082 hc1 hc2 hc3 hc4
  · exact exists_2083 hc1 hc2 hc3 hc4
  · exact exists_2084 hc1 hc2 hc3 hc4
  · exact exists_2085 hc1 hc2 hc3 hc4
  · exact exists_2086 hc1 hc2 hc3 hc4
  · exact exists_2087 hc1 hc2 hc3 hc4
  · exact exists_2088 hc1 hc2 hc3 hc4
  · exact exists_2089 hc1 hc2 hc3 hc4
  · exact exists_2090 hc1 hc2 hc3 hc4
  · exact exists_2091 hc1 hc2 hc3 hc4
  · exact exists_2092 hc1 hc2 hc3 hc4
  · exact exists_2093 hc1 hc2 hc3 hc4
  · exact exists_2094 hc1 hc2 hc3 hc4
  · exact exists_2095 hc1 hc2 hc3 hc4
  · exact exists_2096 hc1 hc2 hc3 hc4
  · exact exists_2097 hc1 hc2 hc3 hc4
  · exact exists_2098 hc1 hc2 hc3 hc4
  · exact exists_2099 hc1 hc2 hc3 hc4
  · exact exists_2100 hc1 hc2 hc3 hc4
private theorem exists_block_2101_2120 (m : ℕ) (hlo : 2101 ≤ m) (hhi : m ≤ 2120) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, m / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_2101 hc1 hc2 hc3 hc4
  · exact exists_2102 hc1 hc2 hc3 hc4
  · exact exists_2103 hc1 hc2 hc3 hc4
  · exact exists_2104 hc1 hc2 hc3 hc4
  · exact exists_2105 hc1 hc2 hc3 hc4
  · exact exists_2106 hc1 hc2 hc3 hc4
  · exact exists_2107 hc1 hc2 hc3 hc4
  · exact exists_2108 hc1 hc2 hc3 hc4
  · exact exists_2109 hc1 hc2 hc3 hc4
  · exact exists_2110 hc1 hc2 hc3 hc4
  · exact exists_2111 hc1 hc2 hc3 hc4
  · exact exists_2112 hc1 hc2 hc3 hc4
  · exact exists_2113 hc1 hc2 hc3 hc4
  · exact exists_2114 hc1 hc2 hc3 hc4
  · exact exists_2115 hc1 hc2 hc3 hc4
  · exact exists_2116 hc1 hc2 hc3 hc4
  · exact exists_2117 hc1 hc2 hc3 hc4
  · exact exists_2118 hc1 hc2 hc3 hc4
  · exact exists_2119 hc1 hc2 hc3 hc4
  · exact exists_2120 hc1 hc2 hc3 hc4
private theorem exists_block_2121_2140 (m : ℕ) (hlo : 2121 ≤ m) (hhi : m ≤ 2140) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, m / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_2121 hc1 hc2 hc3 hc4
  · exact exists_2122 hc1 hc2 hc3 hc4
  · exact exists_2123 hc1 hc2 hc3 hc4
  · exact exists_2124 hc1 hc2 hc3 hc4
  · exact exists_2125 hc1 hc2 hc3 hc4
  · exact exists_2126 hc1 hc2 hc3 hc4
  · exact exists_2127 hc1 hc2 hc3 hc4
  · exact exists_2128 hc1 hc2 hc3 hc4
  · exact exists_2129 hc1 hc2 hc3 hc4
  · exact exists_2130 hc1 hc2 hc3 hc4
  · exact exists_2131 hc1 hc2 hc3 hc4
  · exact exists_2132 hc1 hc2 hc3 hc4
  · exact exists_2133 hc1 hc2 hc3 hc4
  · exact exists_2134 hc1 hc2 hc3 hc4
  · exact exists_2135 hc1 hc2 hc3 hc4
  · exact exists_2136 hc1 hc2 hc3 hc4
  · exact exists_2137 hc1 hc2 hc3 hc4
  · exact exists_2138 hc1 hc2 hc3 hc4
  · exact exists_2139 hc1 hc2 hc3 hc4
  · exact exists_2140 hc1 hc2 hc3 hc4
private theorem exists_block_2141_2160 (m : ℕ) (hlo : 2141 ≤ m) (hhi : m ≤ 2160) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, m / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_2141 hc1 hc2 hc3 hc4
  · exact exists_2142 hc1 hc2 hc3 hc4
  · exact exists_2143 hc1 hc2 hc3 hc4
  · exact exists_2144 hc1 hc2 hc3 hc4
  · exact exists_2145 hc1 hc2 hc3 hc4
  · exact exists_2146 hc1 hc2 hc3 hc4
  · exact exists_2147 hc1 hc2 hc3 hc4
  · exact exists_2148 hc1 hc2 hc3 hc4
  · exact exists_2149 hc1 hc2 hc3 hc4
  · exact exists_2150 hc1 hc2 hc3 hc4
  · exact exists_2151 hc1 hc2 hc3 hc4
  · exact exists_2152 hc1 hc2 hc3 hc4
  · exact exists_2153 hc1 hc2 hc3 hc4
  · exact exists_2154 hc1 hc2 hc3 hc4
  · exact exists_2155 hc1 hc2 hc3 hc4
  · exact exists_2156 hc1 hc2 hc3 hc4
  · exact exists_2157 hc1 hc2 hc3 hc4
  · exact exists_2158 hc1 hc2 hc3 hc4
  · exact exists_2159 hc1 hc2 hc3 hc4
  · exact exists_2160 hc1 hc2 hc3 hc4
private theorem exists_block_2161_2180 (m : ℕ) (hlo : 2161 ≤ m) (hhi : m ≤ 2180) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, m / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_2161 hc1 hc2 hc3 hc4
  · exact exists_2162 hc1 hc2 hc3 hc4
  · exact exists_2163 hc1 hc2 hc3 hc4
  · exact exists_2164 hc1 hc2 hc3 hc4
  · exact exists_2165 hc1 hc2 hc3 hc4
  · exact exists_2166 hc1 hc2 hc3 hc4
  · exact exists_2167 hc1 hc2 hc3 hc4
  · exact exists_2168 hc1 hc2 hc3 hc4
  · exact exists_2169 hc1 hc2 hc3 hc4
  · exact exists_2170 hc1 hc2 hc3 hc4
  · exact exists_2171 hc1 hc2 hc3 hc4
  · exact exists_2172 hc1 hc2 hc3 hc4
  · exact exists_2173 hc1 hc2 hc3 hc4
  · exact exists_2174 hc1 hc2 hc3 hc4
  · exact exists_2175 hc1 hc2 hc3 hc4
  · exact exists_2176 hc1 hc2 hc3 hc4
  · exact exists_2177 hc1 hc2 hc3 hc4
  · exact exists_2178 hc1 hc2 hc3 hc4
  · exact exists_2179 hc1 hc2 hc3 hc4
  · exact exists_2180 hc1 hc2 hc3 hc4
private theorem exists_block_2181_2200 (m : ℕ) (hlo : 2181 ≤ m) (hhi : m ≤ 2200) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, m / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_2181 hc1 hc2 hc3 hc4
  · exact exists_2182 hc1 hc2 hc3 hc4
  · exact exists_2183 hc1 hc2 hc3 hc4
  · exact exists_2184 hc1 hc2 hc3 hc4
  · exact exists_2185 hc1 hc2 hc3 hc4
  · exact exists_2186 hc1 hc2 hc3 hc4
  · exact exists_2187 hc1 hc2 hc3 hc4
  · exact exists_2188 hc1 hc2 hc3 hc4
  · exact exists_2189 hc1 hc2 hc3 hc4
  · exact exists_2190 hc1 hc2 hc3 hc4
  · exact exists_2191 hc1 hc2 hc3 hc4
  · exact exists_2192 hc1 hc2 hc3 hc4
  · exact exists_2193 hc1 hc2 hc3 hc4
  · exact exists_2194 hc1 hc2 hc3 hc4
  · exact exists_2195 hc1 hc2 hc3 hc4
  · exact exists_2196 hc1 hc2 hc3 hc4
  · exact exists_2197 hc1 hc2 hc3 hc4
  · exact exists_2198 hc1 hc2 hc3 hc4
  · exact exists_2199 hc1 hc2 hc3 hc4
  · exact exists_2200 hc1 hc2 hc3 hc4
private theorem exists_block_2201_2220 (m : ℕ) (hlo : 2201 ≤ m) (hhi : m ≤ 2220) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, m / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_2201 hc1 hc2 hc3 hc4
  · exact exists_2202 hc1 hc2 hc3 hc4
  · exact exists_2203 hc1 hc2 hc3 hc4
  · exact exists_2204 hc1 hc2 hc3 hc4
  · exact exists_2205 hc1 hc2 hc3 hc4
  · exact exists_2206 hc1 hc2 hc3 hc4
  · exact exists_2207 hc1 hc2 hc3 hc4
  · exact exists_2208 hc1 hc2 hc3 hc4
  · exact exists_2209 hc1 hc2 hc3 hc4
  · exact exists_2210 hc1 hc2 hc3 hc4
  · exact exists_2211 hc1 hc2 hc3 hc4
  · exact exists_2212 hc1 hc2 hc3 hc4
  · exact exists_2213 hc1 hc2 hc3 hc4
  · exact exists_2214 hc1 hc2 hc3 hc4
  · exact exists_2215 hc1 hc2 hc3 hc4
  · exact exists_2216 hc1 hc2 hc3 hc4
  · exact exists_2217 hc1 hc2 hc3 hc4
  · exact exists_2218 hc1 hc2 hc3 hc4
  · exact exists_2219 hc1 hc2 hc3 hc4
  · exact exists_2220 hc1 hc2 hc3 hc4
private theorem exists_block_2221_2240 (m : ℕ) (hlo : 2221 ≤ m) (hhi : m ≤ 2240) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, m / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_2221 hc1 hc2 hc3 hc4
  · exact exists_2222 hc1 hc2 hc3 hc4
  · exact exists_2223 hc1 hc2 hc3 hc4
  · exact exists_2224 hc1 hc2 hc3 hc4
  · exact exists_2225 hc1 hc2 hc3 hc4
  · exact exists_2226 hc1 hc2 hc3 hc4
  · exact exists_2227 hc1 hc2 hc3 hc4
  · exact exists_2228 hc1 hc2 hc3 hc4
  · exact exists_2229 hc1 hc2 hc3 hc4
  · exact exists_2230 hc1 hc2 hc3 hc4
  · exact exists_2231 hc1 hc2 hc3 hc4
  · exact exists_2232 hc1 hc2 hc3 hc4
  · exact exists_2233 hc1 hc2 hc3 hc4
  · exact exists_2234 hc1 hc2 hc3 hc4
  · exact exists_2235 hc1 hc2 hc3 hc4
  · exact exists_2236 hc1 hc2 hc3 hc4
  · exact exists_2237 hc1 hc2 hc3 hc4
  · exact exists_2238 hc1 hc2 hc3 hc4
  · exact exists_2239 hc1 hc2 hc3 hc4
  · exact exists_2240 hc1 hc2 hc3 hc4
private theorem exists_block_2241_2260 (m : ℕ) (hlo : 2241 ≤ m) (hhi : m ≤ 2260) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, m / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_2241 hc1 hc2 hc3 hc4
  · exact exists_2242 hc1 hc2 hc3 hc4
  · exact exists_2243 hc1 hc2 hc3 hc4
  · exact exists_2244 hc1 hc2 hc3 hc4
  · exact exists_2245 hc1 hc2 hc3 hc4
  · exact exists_2246 hc1 hc2 hc3 hc4
  · exact exists_2247 hc1 hc2 hc3 hc4
  · exact exists_2248 hc1 hc2 hc3 hc4
  · exact exists_2249 hc1 hc2 hc3 hc4
  · exact exists_2250 hc1 hc2 hc3 hc4
  · exact exists_2251 hc1 hc2 hc3 hc4
  · exact exists_2252 hc1 hc2 hc3 hc4
  · exact exists_2253 hc1 hc2 hc3 hc4
  · exact exists_2254 hc1 hc2 hc3 hc4
  · exact exists_2255 hc1 hc2 hc3 hc4
  · exact exists_2256 hc1 hc2 hc3 hc4
  · exact exists_2257 hc1 hc2 hc3 hc4
  · exact exists_2258 hc1 hc2 hc3 hc4
  · exact exists_2259 hc1 hc2 hc3 hc4
  · exact exists_2260 hc1 hc2 hc3 hc4
private theorem exists_block_2261_2280 (m : ℕ) (hlo : 2261 ≤ m) (hhi : m ≤ 2280) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, m / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_2261 hc1 hc2 hc3 hc4
  · exact exists_2262 hc1 hc2 hc3 hc4
  · exact exists_2263 hc1 hc2 hc3 hc4
  · exact exists_2264 hc1 hc2 hc3 hc4
  · exact exists_2265 hc1 hc2 hc3 hc4
  · exact exists_2266 hc1 hc2 hc3 hc4
  · exact exists_2267 hc1 hc2 hc3 hc4
  · exact exists_2268 hc1 hc2 hc3 hc4
  · exact exists_2269 hc1 hc2 hc3 hc4
  · exact exists_2270 hc1 hc2 hc3 hc4
  · exact exists_2271 hc1 hc2 hc3 hc4
  · exact exists_2272 hc1 hc2 hc3 hc4
  · exact exists_2273 hc1 hc2 hc3 hc4
  · exact exists_2274 hc1 hc2 hc3 hc4
  · exact exists_2275 hc1 hc2 hc3 hc4
  · exact exists_2276 hc1 hc2 hc3 hc4
  · exact exists_2277 hc1 hc2 hc3 hc4
  · exact exists_2278 hc1 hc2 hc3 hc4
  · exact exists_2279 hc1 hc2 hc3 hc4
  · exact exists_2280 hc1 hc2 hc3 hc4
private theorem exists_block_2281_2300 (m : ℕ) (hlo : 2281 ≤ m) (hhi : m ≤ 2300) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, m / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  interval_cases m
  · exact exists_2281 hc1 hc2 hc3 hc4
  · exact exists_2282 hc1 hc2 hc3 hc4
  · exact exists_2283 hc1 hc2 hc3 hc4
  · exact exists_2284 hc1 hc2 hc3 hc4
  · exact exists_2285 hc1 hc2 hc3 hc4
  · exact exists_2286 hc1 hc2 hc3 hc4
  · exact exists_2287 hc1 hc2 hc3 hc4
  · exact exists_2288 hc1 hc2 hc3 hc4
  · exact exists_2289 hc1 hc2 hc3 hc4
  · exact exists_2290 hc1 hc2 hc3 hc4
  · exact exists_2291 hc1 hc2 hc3 hc4
  · exact exists_2292 hc1 hc2 hc3 hc4
  · exact exists_2293 hc1 hc2 hc3 hc4
  · exact exists_2294 hc1 hc2 hc3 hc4
  · exact exists_2295 hc1 hc2 hc3 hc4
  · exact exists_2296 hc1 hc2 hc3 hc4
  · exact exists_2297 hc1 hc2 hc3 hc4
  · exact exists_2298 hc1 hc2 hc3 hc4
  · exact exists_2299 hc1 hc2 hc3 hc4
  · exact exists_2300 hc1 hc2 hc3 hc4

private theorem exists_of_range (m : ℕ) (hn : 2000 < m) (hN : m ≤ 2300) (hc1 : m % 4 = 0) (hc2 : m % 16 ≠ 0) (hc3 : m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ)) (hc4 : (¬ ∃ a b : ℕ, m / 4 = a ^ 2 + b ^ 2)) :
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4 := by
  rcases Nat.lt_or_ge m 2021 with h2021 | h2021
  · exact exists_block_2001_2020 m (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h2021) hc1 hc2 hc3 hc4
  rcases Nat.lt_or_ge m 2041 with h2041 | h2041
  · exact exists_block_2021_2040 m h2021 (Nat.lt_succ_iff.mp h2041) hc1 hc2 hc3 hc4
  rcases Nat.lt_or_ge m 2061 with h2061 | h2061
  · exact exists_block_2041_2060 m h2041 (Nat.lt_succ_iff.mp h2061) hc1 hc2 hc3 hc4
  rcases Nat.lt_or_ge m 2081 with h2081 | h2081
  · exact exists_block_2061_2080 m h2061 (Nat.lt_succ_iff.mp h2081) hc1 hc2 hc3 hc4
  rcases Nat.lt_or_ge m 2101 with h2101 | h2101
  · exact exists_block_2081_2100 m h2081 (Nat.lt_succ_iff.mp h2101) hc1 hc2 hc3 hc4
  rcases Nat.lt_or_ge m 2121 with h2121 | h2121
  · exact exists_block_2101_2120 m h2101 (Nat.lt_succ_iff.mp h2121) hc1 hc2 hc3 hc4
  rcases Nat.lt_or_ge m 2141 with h2141 | h2141
  · exact exists_block_2121_2140 m h2121 (Nat.lt_succ_iff.mp h2141) hc1 hc2 hc3 hc4
  rcases Nat.lt_or_ge m 2161 with h2161 | h2161
  · exact exists_block_2141_2160 m h2141 (Nat.lt_succ_iff.mp h2161) hc1 hc2 hc3 hc4
  rcases Nat.lt_or_ge m 2181 with h2181 | h2181
  · exact exists_block_2161_2180 m h2161 (Nat.lt_succ_iff.mp h2181) hc1 hc2 hc3 hc4
  rcases Nat.lt_or_ge m 2201 with h2201 | h2201
  · exact exists_block_2181_2200 m h2181 (Nat.lt_succ_iff.mp h2201) hc1 hc2 hc3 hc4
  rcases Nat.lt_or_ge m 2221 with h2221 | h2221
  · exact exists_block_2201_2220 m h2201 (Nat.lt_succ_iff.mp h2221) hc1 hc2 hc3 hc4
  rcases Nat.lt_or_ge m 2241 with h2241 | h2241
  · exact exists_block_2221_2240 m h2221 (Nat.lt_succ_iff.mp h2241) hc1 hc2 hc3 hc4
  rcases Nat.lt_or_ge m 2261 with h2261 | h2261
  · exact exists_block_2241_2260 m h2241 (Nat.lt_succ_iff.mp h2261) hc1 hc2 hc3 hc4
  rcases Nat.lt_or_ge m 2281 with h2281 | h2281
  · exact exists_block_2261_2280 m h2261 (Nat.lt_succ_iff.mp h2281) hc1 hc2 hc3 hc4
  exact exists_block_2281_2300 m h2281 hN hc1 hc2 hc3 hc4

def H1 : Prop :=
  ∀ m : ℕ, 2000 < m → m ≤ 2300 → m % 4 = 0 → m % 16 ≠ 0 → m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ) → (¬ ∃ a b : ℕ, m / 4 = a ^ 2 + b ^ 2) →
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4

def H2 : Prop :=
  ∀ m : ℕ, 2300 < m → m % 4 = 0 → m % 16 ≠ 0 → m ∉ ({23, 44, 71, 79, 184, 519, 599, 4024} : Finset ℕ) → (¬ ∃ a b : ℕ, m / 4 = a ^ 2 + b ^ 2) →
    ∃ a b c d : ℕ, m = a ^ 2 + b ^ 2 + c ^ 4 + d ^ 4

theorem H1_holds : H1 := by
  intro m hn hN hc1 hc2 hc3 hc4
  exact exists_of_range m hn hN hc1 hc2 hc3 hc4

theorem main : H1 → H2 → OMA.R_oeis_a214891_R1_H2_R2.H2 := by
  intro h1 h2 m hn hc1 hc2 hc3 hc4
  rcases Nat.lt_or_ge 2300 m with h | h
  · exact h2 m h hc1 hc2 hc3 hc4
  · exact h1 m hn h hc1 hc2 hc3 hc4

end OMA.R_oeis_a214891_R1_H2_R2_H2_R1
