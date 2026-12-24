import OMAReductions.R_mse_5038841_R1_H2_R1_H2_R1_H2_R1

/-!
Proof of `mse-5038841.R1.H2.R1.H2.R1.H2.R1.H1`:
Vacuously true since `Even n` implies `(n % 640) % 2 = 0`, whereas all 24 listed residues modulo `640` are odd.
-/

theorem OMA.solution : OMA.R_mse_5038841_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n heven _ hmem
  exfalso
  obtain ⟨k, rfl⟩ := heven
  have hpar : ((k + k) % 640) % 2 = 0 := by omega
  have hodd : ∀ r ∈ ([27, 31, 39, 47, 71, 79, 127, 159, 191, 231, 239, 287, 319, 347, 359, 367, 379, 447, 479, 511, 539, 591, 607, 639] : List ℕ), r % 2 = 1 := by
    decide
  have := hodd ((k + k) % 640) hmem
  omega
