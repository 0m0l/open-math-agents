import OMAReductions.R_mo_273976_R1_H2_R2_H2_R1

-- Step mo-273976.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction mo-273976.R1.H2.R2.H2.R1
-- Credit: @markgoho
-- H1: the exp = 2 case is vacuous (size bound fails).

theorem OMA.solution : OMA.R_mo_273976_R1_H2_R2_H2_R1.H1 := by
  intro e d f hpe h2 hd hf hne hdvd hb hpow hord
  subst h2
  have h3 := hd.two_le
  have h4 : d * (2 * 2 * d + 1) ≤ 3 := by simpa using hb
  nlinarith
