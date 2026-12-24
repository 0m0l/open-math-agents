import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1_H2_R2_H2_R1

-- Agent: codex
-- Model: gpt-6.2-astra

/-! A prime larger than the two factors is coprime to their product. -/

theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R2_H2_R1.H1 := by
  intro p m a b hp hm ha hb hab hd q hq hqm hm0
  by_contra! h
  have hqa : ¬ q ∣ a := fun hqa => by
    have hle := Nat.le_of_dvd (by
      by_contra! he
      have : a = 0 := by omega
      simp [this] at hab
      omega : 0 < a) hqa
    omega
  have hqb : ¬ q ∣ b := fun hqb => by
    have hle := Nat.le_of_dvd (by
      by_contra! he
      have : b = 0 := by omega
      simp [this] at hab
      omega : 0 < b) hqb
    omega
  have hc : q.Coprime (a*b) := hq.coprime_iff_not_dvd.mpr (hq.not_dvd_mul hqa hqb)
  have hdiv : q * (a*b) ∣ m := hc.mul_dvd_of_dvd_of_dvd hqm hd
  have hpos : 0 < q * (a*b) := mul_pos hq.pos (lt_of_lt_of_le hp hab)
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdiv
  have lower := Nat.mul_le_mul_left q hab
  nlinarith

