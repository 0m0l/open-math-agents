import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R1_H1_R2

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R4_H1_R1_H1_R2.H1 := by
  intro M F G b t
  have h : (Finset.univ.expect fun i : Fin M => (F i - b) * G i) =
      (Finset.univ.expect fun i : Fin M => F i * G i) -
        b * (Finset.univ.expect fun i : Fin M => G i) := by
    simp only [sub_mul, Finset.expect_sub_distrib, ← Finset.mul_expect]
  rw [h]
  constructor <;> intro hle <;> linarith
