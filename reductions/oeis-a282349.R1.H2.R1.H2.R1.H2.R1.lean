import OMAReductions.R_oeis_a282349_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n with 2000 < n ≤ 2150 satisfies the claim H2 of oeis-a282349.R1.H2.R1.H2.R1, by explicit witnesses.
  The leftover is every n > 2150.
-/

namespace OMA.R_oeis_a282349_R1_H2_R1_H2_R1_H2_R1
open OMA.S_oeis_a282349

private theorem exists_2001 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2001 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2001 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 1, 1, 3, 6, 14], ?_⟩
  decide
private theorem exists_2002 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2002 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2002 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 6 10 19 (by decide) (by decide) (by decide))
private theorem exists_2003 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2003 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2003 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 5 19 (by decide) (by decide) (by decide))
private theorem exists_2004 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2004 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2004 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 0, 5, 5, 14], ?_⟩
  decide
private theorem exists_2005 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2005 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2005 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 1, 5, 5, 14], ?_⟩
  decide
private theorem exists_2006 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2006 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2006 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 5 12 17 (by decide) (by decide) (by decide))
private theorem exists_2007 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2007 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2007 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 6 11 10 (by decide) (by decide) (by decide))
private theorem exists_2008 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2008 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2008 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 3 14 5 (by decide) (by decide) (by decide))
private theorem exists_2009 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2009 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2009 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 7 14 (by decide) (by decide) (by decide))
private theorem exists_2010 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2010 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2010 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 8 10 (by decide) (by decide) (by decide))
private theorem exists_2011 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2011 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2011 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 1, 10, 10, 10], ?_⟩
  decide
private theorem exists_2012 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2012 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2012 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 6 8 33 (by decide) (by decide) (by decide))
private theorem exists_2013 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2013 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2013 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 6 9 27 (by decide) (by decide) (by decide))
private theorem exists_2014 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2014 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2014 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 1, 7, 11, 11], ?_⟩
  decide
private theorem exists_2015 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2015 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2015 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 9 5 (by decide) (by decide) (by decide))
private theorem exists_2016 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2016 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2016 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 2, 10, 10, 10], ?_⟩
  decide
private theorem exists_2017 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2017 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2017 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 1, 2, 10, 10, 10], ?_⟩
  decide
private theorem exists_2018 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2018 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2018 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 4 21 (by decide) (by decide) (by decide))
private theorem exists_2019 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2019 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2019 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 5 13 2 (by decide) (by decide) (by decide))
private theorem exists_2020 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2020 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2020 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 3 14 6 (by decide) (by decide) (by decide))
private theorem exists_2021 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2021 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2021 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 3 22 (by decide) (by decide) (by decide))
private theorem exists_2022 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2022 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2022 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 6, 7, 9, 12], ?_⟩
  decide
private theorem exists_2023 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2023 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2023 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 3, 5, 5, 14], ?_⟩
  decide
private theorem exists_2024 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2024 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2024 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 0, 4, 6, 14], ?_⟩
  decide
private theorem exists_2025 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2025 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2025 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 1, 4, 6, 14], ?_⟩
  decide
private theorem exists_2026 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2026 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2026 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 5 12 18 (by decide) (by decide) (by decide))
private theorem exists_2027 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2027 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2027 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 2, 3, 4, 9, 13], ?_⟩
  decide
private theorem exists_2028 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2028 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2028 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 8, 8, 10, 10], ?_⟩
  decide
private theorem exists_2029 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2029 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2029 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 3, 10, 10, 10], ?_⟩
  decide
private theorem exists_2030 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2030 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2030 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 2, 4, 6, 14], ?_⟩
  decide
private theorem exists_2031 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2031 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2031 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 6 11 11 (by decide) (by decide) (by decide))
private theorem exists_2032 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2032 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2032 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 3, 7, 11, 11], ?_⟩
  decide
private theorem exists_2033 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2033 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2033 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 4, 8, 9, 12], ?_⟩
  decide
private theorem exists_2034 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2034 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2034 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 1, 4, 8, 9, 12], ?_⟩
  decide
private theorem exists_2035 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2035 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2035 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 2, 3, 10, 10, 10], ?_⟩
  decide
private theorem exists_2036 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2036 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2036 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 6 8 34 (by decide) (by decide) (by decide))
private theorem exists_2037 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2037 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2037 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 3, 3, 3, 6, 14], ?_⟩
  decide
private theorem exists_2038 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2038 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2038 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 8 11 (by decide) (by decide) (by decide))
private theorem exists_2039 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2039 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2039 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 5 13 3 (by decide) (by decide) (by decide))
private theorem exists_2040 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2040 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2040 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 3, 3, 4, 9, 13], ?_⟩
  decide
private theorem exists_2041 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2041 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2041 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 3, 6, 7, 9, 12], ?_⟩
  decide
private theorem exists_2042 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2042 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2042 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 3, 3, 5, 5, 14], ?_⟩
  decide
private theorem exists_2043 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2043 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2043 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 9 6 (by decide) (by decide) (by decide))
private theorem exists_2044 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2044 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2044 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 0, 7, 8, 13], ?_⟩
  decide
private theorem exists_2045 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2045 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2045 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 1, 7, 8, 13], ?_⟩
  decide
private theorem exists_2046 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2046 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2046 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 5 12 19 (by decide) (by decide) (by decide))
private theorem exists_2047 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2047 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2047 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 0, 0, 11, 12], ?_⟩
  decide
private theorem exists_2048 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2048 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2048 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 0, 1, 11, 12], ?_⟩
  decide
private theorem exists_2049 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2049 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2049 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 1, 1, 11, 12], ?_⟩
  decide
private theorem exists_2050 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2050 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2050 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 6 10 21 (by decide) (by decide) (by decide))
private theorem exists_2051 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2051 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2051 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 1, 9, 10, 11], ?_⟩
  decide
private theorem exists_2052 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2052 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2052 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 1, 1, 9, 10, 11], ?_⟩
  decide
private theorem exists_2053 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2053 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2053 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 0, 2, 11, 12], ?_⟩
  decide
private theorem exists_2054 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2054 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2054 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 1, 2, 11, 12], ?_⟩
  decide
private theorem exists_2055 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2055 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2055 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 1, 1, 2, 11, 12], ?_⟩
  decide
private theorem exists_2056 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2056 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2056 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 3 14 9 (by decide) (by decide) (by decide))
private theorem exists_2057 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2057 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2057 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 0, 7, 10, 12], ?_⟩
  decide
private theorem exists_2058 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2058 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2058 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 1, 7, 10, 12], ?_⟩
  decide
private theorem exists_2059 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2059 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2059 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 5 21 (by decide) (by decide) (by decide))
private theorem exists_2060 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2060 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2060 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 6 8 35 (by decide) (by decide) (by decide))
private theorem exists_2061 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2061 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2061 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 6 9 29 (by decide) (by decide) (by decide))
private theorem exists_2062 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2062 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2062 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 3, 5, 9, 13], ?_⟩
  decide
private theorem exists_2063 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2063 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2063 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 2, 7, 10, 12], ?_⟩
  decide
private theorem exists_2064 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2064 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2064 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 6 19 (by decide) (by decide) (by decide))
private theorem exists_2065 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2065 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2065 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 0, 0, 7, 14], ?_⟩
  decide
private theorem exists_2066 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2066 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2066 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 0, 1, 7, 14], ?_⟩
  decide
private theorem exists_2067 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2067 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2067 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 1, 1, 7, 14], ?_⟩
  decide
private theorem exists_2068 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2068 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2068 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 4, 4, 6, 14], ?_⟩
  decide
private theorem exists_2069 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2069 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2069 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 3, 9, 10, 11], ?_⟩
  decide
private theorem exists_2070 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2070 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2070 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 1, 3, 9, 10, 11], ?_⟩
  decide
private theorem exists_2071 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2071 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2071 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 0, 2, 7, 14], ?_⟩
  decide
private theorem exists_2072 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2072 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2072 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 1, 2, 7, 14], ?_⟩
  decide
private theorem exists_2073 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2073 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2073 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 1, 1, 2, 7, 14], ?_⟩
  decide
private theorem exists_2074 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2074 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2074 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 6 10 22 (by decide) (by decide) (by decide))
private theorem exists_2075 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2075 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2075 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 7, 8, 8, 12], ?_⟩
  decide
private theorem exists_2076 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2076 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2076 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 3, 7, 10, 12], ?_⟩
  decide
private theorem exists_2077 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2077 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2077 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 2, 2, 7, 14], ?_⟩
  decide
private theorem exists_2078 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2078 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2078 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 1, 2, 2, 7, 14], ?_⟩
  decide
private theorem exists_2079 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2079 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2079 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 5 13 5 (by decide) (by decide) (by decide))
private theorem exists_2080 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2080 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2080 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 6 12 2 (by decide) (by decide) (by decide))
private theorem exists_2081 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2081 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2081 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 2, 7, 8, 8, 12], ?_⟩
  decide
private theorem exists_2082 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2082 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2082 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 2, 3, 7, 10, 12], ?_⟩
  decide
private theorem exists_2083 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2083 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2083 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 2, 2, 2, 7, 14], ?_⟩
  decide
private theorem exists_2084 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2084 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2084 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 10 1 (by decide) (by decide) (by decide))
private theorem exists_2085 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2085 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2085 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 6 9 30 (by decide) (by decide) (by decide))
private theorem exists_2086 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2086 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2086 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 5 12 21 (by decide) (by decide) (by decide))
private theorem exists_2087 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2087 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2087 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 5 22 (by decide) (by decide) (by decide))
private theorem exists_2088 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2088 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2088 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 4, 7, 8, 13], ?_⟩
  decide
private theorem exists_2089 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2089 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2089 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 5, 5, 5, 14], ?_⟩
  decide
private theorem exists_2090 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2090 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2090 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 2, 3, 7, 14], ?_⟩
  decide
private theorem exists_2091 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2091 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2091 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 0, 4, 11, 12], ?_⟩
  decide
private theorem exists_2092 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2092 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2092 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 2 25 (by decide) (by decide) (by decide))
private theorem exists_2093 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2093 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2093 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 7 17 (by decide) (by decide) (by decide))
private theorem exists_2094 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2094 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2094 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 8 13 (by decide) (by decide) (by decide))
private theorem exists_2095 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2095 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2095 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 5, 10, 10, 10], ?_⟩
  decide
private theorem exists_2096 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2096 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2096 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 8 0 1 (by decide) (by decide) (by decide))
private theorem exists_2097 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2097 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2097 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 8 1 1 (by decide) (by decide) (by decide))
private theorem exists_2098 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2098 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2098 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 5, 7, 11, 11], ?_⟩
  decide
private theorem exists_2099 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2099 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2099 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 5 13 6 (by decide) (by decide) (by decide))
private theorem exists_2100 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2100 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2100 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 7, 9, 9, 11], ?_⟩
  decide
private theorem exists_2101 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2101 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2101 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 4, 7, 10, 12], ?_⟩
  decide
private theorem exists_2102 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2102 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2102 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 8 2 1 (by decide) (by decide) (by decide))
private theorem exists_2103 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2103 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2103 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 6 11 14 (by decide) (by decide) (by decide))
private theorem exists_2104 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2104 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2104 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 6 12 3 (by decide) (by decide) (by decide))
private theorem exists_2105 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2105 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2105 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 3 25 (by decide) (by decide) (by decide))
private theorem exists_2106 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2106 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2106 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 5 12 22 (by decide) (by decide) (by decide))
private theorem exists_2107 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2107 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2107 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 7, 7, 9, 12], ?_⟩
  decide
private theorem exists_2108 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2108 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2108 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 1, 7, 7, 9, 12], ?_⟩
  decide
private theorem exists_2109 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2109 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2109 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 0, 4, 7, 14], ?_⟩
  decide
private theorem exists_2110 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2110 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2110 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 1, 4, 7, 14], ?_⟩
  decide
private theorem exists_2111 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2111 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2111 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 1, 1, 4, 7, 14], ?_⟩
  decide
private theorem exists_2112 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2112 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2112 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 10 2 (by decide) (by decide) (by decide))
private theorem exists_2113 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2113 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2113 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 2, 7, 7, 9, 12], ?_⟩
  decide
private theorem exists_2114 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2114 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2114 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 4 14 1 (by decide) (by decide) (by decide))
private theorem exists_2115 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2115 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2115 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 1 26 (by decide) (by decide) (by decide))
private theorem exists_2116 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2116 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2116 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 1, 2, 4, 7, 14], ?_⟩
  decide
private theorem exists_2117 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2117 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2117 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 3, 5, 7, 11, 11], ?_⟩
  decide
private theorem exists_2118 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2118 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2118 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 6, 6, 10, 12], ?_⟩
  decide
private theorem exists_2119 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2119 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2119 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 1, 6, 6, 10, 12], ?_⟩
  decide
private theorem exists_2120 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2120 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2120 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 6 21 (by decide) (by decide) (by decide))
private theorem exists_2121 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2121 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2121 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 7 18 (by decide) (by decide) (by decide))
private theorem exists_2122 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2122 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2122 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 8 14 (by decide) (by decide) (by decide))
private theorem exists_2123 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2123 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2123 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 3, 6, 9, 13], ?_⟩
  decide
private theorem exists_2124 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2124 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2124 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 1, 3, 6, 9, 13], ?_⟩
  decide
private theorem exists_2125 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2125 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2125 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 1, 1, 3, 6, 9, 13], ?_⟩
  decide
private theorem exists_2126 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2126 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2126 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 0, 6, 6, 14], ?_⟩
  decide
private theorem exists_2127 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2127 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2127 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 9 9 (by decide) (by decide) (by decide))
private theorem exists_2128 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2128 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2128 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 8 0 2 (by decide) (by decide) (by decide))
private theorem exists_2129 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2129 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2129 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 8 1 2 (by decide) (by decide) (by decide))
private theorem exists_2130 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2130 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2130 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 4 14 2 (by decide) (by decide) (by decide))
private theorem exists_2131 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2131 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2131 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 4, 4, 5, 9, 13], ?_⟩
  decide
private theorem exists_2132 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2132 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2132 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 0, 5, 11, 12], ?_⟩
  decide
private theorem exists_2133 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2133 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2133 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 3 26 (by decide) (by decide) (by decide))
private theorem exists_2134 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2134 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2134 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 8 2 2 (by decide) (by decide) (by decide))
private theorem exists_2135 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2135 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2135 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 1, 9, 9, 12], ?_⟩
  decide
private theorem exists_2136 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2136 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2136 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 7, 8, 10, 11], ?_⟩
  decide
private theorem exists_2137 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2137 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2137 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 9, 9, 9, 10], ?_⟩
  decide
private theorem exists_2138 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2138 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2138 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 2, 5, 11, 12], ?_⟩
  decide
private theorem exists_2139 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2139 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2139 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 0, 0, 10, 13], ?_⟩
  decide
private theorem exists_2140 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2140 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2140 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 10 3 (by decide) (by decide) (by decide))
private theorem exists_2141 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2141 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2141 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 1, 1, 10, 13], ?_⟩
  decide
private theorem exists_2142 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2142 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2142 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 0 27 (by decide) (by decide) (by decide))
private theorem exists_2143 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2143 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2143 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 1 27 (by decide) (by decide) (by decide))
private theorem exists_2144 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2144 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2144 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 2, 2, 5, 11, 12], ?_⟩
  decide
private theorem exists_2145 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2145 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2145 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 0, 2, 10, 13], ?_⟩
  decide
private theorem exists_2146 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2146 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2146 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 4 14 3 (by decide) (by decide) (by decide))
private theorem exists_2147 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2147 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2147 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 8 3 2 (by decide) (by decide) (by decide))
private theorem exists_2148 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2148 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2148 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 6 22 (by decide) (by decide) (by decide))
private theorem exists_2149 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2149 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2149 = ∑ i, octahedral (k i) := by
  exact absurd rfl (hc 7 7 19 (by decide) (by decide) (by decide))
private theorem exists_2150 (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      2150 ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, 2150 = ∑ i, octahedral (k i) := by
  refine ⟨![0, 0, 0, 0, 5, 7, 14], ?_⟩
  decide
private theorem exists_block_2001_2020 (n : ℕ) (hlo : 2001 ≤ n) (hhi : n ≤ 2020) (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      n ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact exists_2001 hc
  · exact exists_2002 hc
  · exact exists_2003 hc
  · exact exists_2004 hc
  · exact exists_2005 hc
  · exact exists_2006 hc
  · exact exists_2007 hc
  · exact exists_2008 hc
  · exact exists_2009 hc
  · exact exists_2010 hc
  · exact exists_2011 hc
  · exact exists_2012 hc
  · exact exists_2013 hc
  · exact exists_2014 hc
  · exact exists_2015 hc
  · exact exists_2016 hc
  · exact exists_2017 hc
  · exact exists_2018 hc
  · exact exists_2019 hc
  · exact exists_2020 hc
private theorem exists_block_2021_2040 (n : ℕ) (hlo : 2021 ≤ n) (hhi : n ≤ 2040) (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      n ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact exists_2021 hc
  · exact exists_2022 hc
  · exact exists_2023 hc
  · exact exists_2024 hc
  · exact exists_2025 hc
  · exact exists_2026 hc
  · exact exists_2027 hc
  · exact exists_2028 hc
  · exact exists_2029 hc
  · exact exists_2030 hc
  · exact exists_2031 hc
  · exact exists_2032 hc
  · exact exists_2033 hc
  · exact exists_2034 hc
  · exact exists_2035 hc
  · exact exists_2036 hc
  · exact exists_2037 hc
  · exact exists_2038 hc
  · exact exists_2039 hc
  · exact exists_2040 hc
private theorem exists_block_2041_2060 (n : ℕ) (hlo : 2041 ≤ n) (hhi : n ≤ 2060) (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      n ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact exists_2041 hc
  · exact exists_2042 hc
  · exact exists_2043 hc
  · exact exists_2044 hc
  · exact exists_2045 hc
  · exact exists_2046 hc
  · exact exists_2047 hc
  · exact exists_2048 hc
  · exact exists_2049 hc
  · exact exists_2050 hc
  · exact exists_2051 hc
  · exact exists_2052 hc
  · exact exists_2053 hc
  · exact exists_2054 hc
  · exact exists_2055 hc
  · exact exists_2056 hc
  · exact exists_2057 hc
  · exact exists_2058 hc
  · exact exists_2059 hc
  · exact exists_2060 hc
private theorem exists_block_2061_2080 (n : ℕ) (hlo : 2061 ≤ n) (hhi : n ≤ 2080) (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      n ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact exists_2061 hc
  · exact exists_2062 hc
  · exact exists_2063 hc
  · exact exists_2064 hc
  · exact exists_2065 hc
  · exact exists_2066 hc
  · exact exists_2067 hc
  · exact exists_2068 hc
  · exact exists_2069 hc
  · exact exists_2070 hc
  · exact exists_2071 hc
  · exact exists_2072 hc
  · exact exists_2073 hc
  · exact exists_2074 hc
  · exact exists_2075 hc
  · exact exists_2076 hc
  · exact exists_2077 hc
  · exact exists_2078 hc
  · exact exists_2079 hc
  · exact exists_2080 hc
private theorem exists_block_2081_2100 (n : ℕ) (hlo : 2081 ≤ n) (hhi : n ≤ 2100) (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      n ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact exists_2081 hc
  · exact exists_2082 hc
  · exact exists_2083 hc
  · exact exists_2084 hc
  · exact exists_2085 hc
  · exact exists_2086 hc
  · exact exists_2087 hc
  · exact exists_2088 hc
  · exact exists_2089 hc
  · exact exists_2090 hc
  · exact exists_2091 hc
  · exact exists_2092 hc
  · exact exists_2093 hc
  · exact exists_2094 hc
  · exact exists_2095 hc
  · exact exists_2096 hc
  · exact exists_2097 hc
  · exact exists_2098 hc
  · exact exists_2099 hc
  · exact exists_2100 hc
private theorem exists_block_2101_2120 (n : ℕ) (hlo : 2101 ≤ n) (hhi : n ≤ 2120) (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      n ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact exists_2101 hc
  · exact exists_2102 hc
  · exact exists_2103 hc
  · exact exists_2104 hc
  · exact exists_2105 hc
  · exact exists_2106 hc
  · exact exists_2107 hc
  · exact exists_2108 hc
  · exact exists_2109 hc
  · exact exists_2110 hc
  · exact exists_2111 hc
  · exact exists_2112 hc
  · exact exists_2113 hc
  · exact exists_2114 hc
  · exact exists_2115 hc
  · exact exists_2116 hc
  · exact exists_2117 hc
  · exact exists_2118 hc
  · exact exists_2119 hc
  · exact exists_2120 hc
private theorem exists_block_2121_2140 (n : ℕ) (hlo : 2121 ≤ n) (hhi : n ≤ 2140) (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      n ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact exists_2121 hc
  · exact exists_2122 hc
  · exact exists_2123 hc
  · exact exists_2124 hc
  · exact exists_2125 hc
  · exact exists_2126 hc
  · exact exists_2127 hc
  · exact exists_2128 hc
  · exact exists_2129 hc
  · exact exists_2130 hc
  · exact exists_2131 hc
  · exact exists_2132 hc
  · exact exists_2133 hc
  · exact exists_2134 hc
  · exact exists_2135 hc
  · exact exists_2136 hc
  · exact exists_2137 hc
  · exact exists_2138 hc
  · exact exists_2139 hc
  · exact exists_2140 hc
private theorem exists_block_2141_2150 (n : ℕ) (hlo : 2141 ≤ n) (hhi : n ≤ 2150) (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      n ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  interval_cases n
  · exact exists_2141 hc
  · exact exists_2142 hc
  · exact exists_2143 hc
  · exact exists_2144 hc
  · exact exists_2145 hc
  · exact exists_2146 hc
  · exact exists_2147 hc
  · exact exists_2148 hc
  · exact exists_2149 hc
  · exact exists_2150 hc

private theorem exists_of_range (n : ℕ) (hn : 2000 < n) (hN : n ≤ 2150) (hc : (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      n ≠ 6*octahedral a + octahedral t + 4*a*r)) :
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i) := by
  rcases Nat.lt_or_ge n 2021 with h2021 | h2021
  · exact exists_block_2001_2020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h2021) hc
  rcases Nat.lt_or_ge n 2041 with h2041 | h2041
  · exact exists_block_2021_2040 n h2021 (Nat.lt_succ_iff.mp h2041) hc
  rcases Nat.lt_or_ge n 2061 with h2061 | h2061
  · exact exists_block_2041_2060 n h2041 (Nat.lt_succ_iff.mp h2061) hc
  rcases Nat.lt_or_ge n 2081 with h2081 | h2081
  · exact exists_block_2061_2080 n h2061 (Nat.lt_succ_iff.mp h2081) hc
  rcases Nat.lt_or_ge n 2101 with h2101 | h2101
  · exact exists_block_2081_2100 n h2081 (Nat.lt_succ_iff.mp h2101) hc
  rcases Nat.lt_or_ge n 2121 with h2121 | h2121
  · exact exists_block_2101_2120 n h2101 (Nat.lt_succ_iff.mp h2121) hc
  rcases Nat.lt_or_ge n 2141 with h2141 | h2141
  · exact exists_block_2121_2140 n h2121 (Nat.lt_succ_iff.mp h2141) hc
  exact exists_block_2141_2150 n h2141 hN hc

def H1 : Prop :=
  ∀ n : ℕ, 2000 < n → n ≤ 2150 →
    (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      n ≠ 6*octahedral a + octahedral t + 4*a*r) →
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i)

def H2 : Prop :=
  ∀ n : ℕ, 2150 < n →
    (∀ a t r : ℕ, r ≤ a^2 → r % 4 ≠ 0 → r % 8 ≠ 7 →
      n ≠ 6*octahedral a + octahedral t + 4*a*r) →
    ∃ k : Fin 7 → ℕ, n = ∑ i, octahedral (k i)

theorem H1_holds : H1 := by
  intro n hn hN hc
  exact exists_of_range n hn hN hc

theorem main : H1 → H2 → OMA.R_oeis_a282349_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hc
  rcases Nat.lt_or_ge 2150 n with h | h
  · exact h2 n h hc
  · exact h1 n hn h hc

end OMA.R_oeis_a282349_R1_H2_R1_H2_R1_H2_R1
