import OMAReductions.R_Erdos10_erdos_10_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos10_erdos_10_R1_H2_R1.H1 := by
  rintro ⟨k, M, h⟩
  refine ⟨k, 2 * M + 1, fun n hn hodd => ?_⟩
  obtain ⟨m, rfl⟩ := hodd
  obtain ⟨p, hp, -, S, -, hS, heq⟩ := h m (by omega)
  refine ⟨p, hp, S.image (· + 1), (Finset.card_image_le).trans hS, ?_⟩
  rw [Finset.sum_image (fun a _ b _ hab => by simpa using hab), Finset.mul_sum] at *
  rw [heq]
  congr 1
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [pow_succ]; ring
