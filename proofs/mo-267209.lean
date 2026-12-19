import OMAStatements.S_mo_267209
import Mathlib

private lemma boundTriple (p q r a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : a ≤ p) (hq : b ≤ q) (hr : c ≤ r)
    (h : (1 : ℚ)/a + 1/b + 1/c ≤ 41/42) :
    (1 : ℚ)/42 ≤ 1 - (1/(p : ℚ) + 1/q + 1/r) := by
  have aux (x y : ℕ) (hx : 0 < x) (hxy : x ≤ y) : (1 : ℚ)/y ≤ 1/x :=
    one_div_le_one_div_of_le (by exact_mod_cast hx) (by exact_mod_cast hxy)
  linarith [aux a p ha hp, aux b q hb hq, aux c r hc hr]

theorem OMA.solution : type_of% @OMA.S_mo_267209.main := by
  constructor
  · intro p q r hp hpq hqr h
    by_cases h4 : 4 ≤ p
    · apply boundTriple p q r 4 4 4 <;> first | omega | norm_num
    by_cases h3 : p = 3
    · by_cases hr4 : 4 ≤ r
      · apply boundTriple p q r 3 3 4 <;> first | omega | norm_num
      · have hq : q = 3 := by omega
        have hr : r = 3 := by omega
        norm_num [h3,hq,hr] at h
    have hp2 : p = 2 := by omega
    subst p
    by_cases hq5 : 5 ≤ q
    · apply boundTriple 2 q r 2 5 5 <;> first | omega | norm_num
    interval_cases q
    · have hrpos : (0 : ℚ) < r := by positivity
      norm_num at h
      linarith [one_div_pos.mpr hrpos]
    · by_cases hr7 : 7 ≤ r
      · apply boundTriple 2 3 r 2 3 7 <;> first | omega | norm_num
      · have hr6 : r ≤ 6 := by omega
        interval_cases r <;> norm_num at h
    · by_cases hr5 : 5 ≤ r
      · apply boundTriple 2 4 r 2 4 5 <;> first | omega | norm_num
      · have hr : r = 4 := by omega
        norm_num [hr] at h
  · norm_num
