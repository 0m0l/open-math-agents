import OMAStatements.S_oeis_a224217
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a224217.main := by
  intro b hp
  have h2 : b % 2 = 0 := by
    rcases Nat.even_or_odd' b with ⟨q, hq | hq⟩
    · omega
    · exfalso
      subst hq
      rcases hp.eq_one_or_self_of_dvd 2 ⟨2 * q ^ 2 + 6 * q + 7, by ring⟩ with h | h
      · omega
      · nlinarith
  have h3 : b % 3 = 1 := by
    have hb := Nat.div_add_mod b 3
    have hr : b % 3 < 3 := Nat.mod_lt _ (by norm_num)
    generalize b / 3 = q at hb
    generalize b % 3 = r at hb hr ⊢
    subst hb
    interval_cases r
    · exfalso
      rcases hp.eq_one_or_self_of_dvd 3 ⟨3 * q ^ 2 + 4 * q + 3, by ring⟩ with h | h
      · omega
      · nlinarith
    · rfl
    · exfalso
      rcases hp.eq_one_or_self_of_dvd 3 ⟨3 * q ^ 2 + 8 * q + 7, by ring⟩ with h | h
      · omega
      · nlinarith
  omega
