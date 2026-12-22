import OMAReductions.R_Erdos1003_erdos_1003_R2

/-!
# Step `Erdos1003.erdos_1003.R2.H1`

We witness `φ n = φ (n + 1)` with `n = 1`, since `φ 1 = 1 = φ 2`.
-/

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R2.H1 :=
  ⟨1, by decide⟩
