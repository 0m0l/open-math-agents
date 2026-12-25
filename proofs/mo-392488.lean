import OMAStatements.S_mo_392488
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_392488.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X Y _ _ _ f g D hf hg hD heq
    exact Continuous.ext_on hD hf hg heq
  · intro G Y _ _ _ _ f g S hf hg hfc hgc hD heq
    refine Continuous.ext_on hD hf hg fun y hy ↦ ?_
    obtain ⟨h, x, hx, rfl⟩ := Set.mem_iUnion.mp hy
    rw [hfc h x, hgc h x, heq x hx]
  · intro K _ n g A B
    have hmul1 : (↑g⁻¹ : Matrix (Fin n) (Fin n) K) * (g : Matrix (Fin n) (Fin n) K) = 1 := by
      simpa using congrArg Units.val (inv_mul_cancel g)
    have hmul2 : (g : Matrix (Fin n) (Fin n) K) * (↑g⁻¹ : Matrix (Fin n) (Fin n) K) = 1 := by
      simpa using congrArg Units.val (mul_inv_cancel g)
    have htr : B.trace = A.trace := by
      dsimp only [B]; rw [Matrix.trace_mul_cycle, hmul1, Matrix.one_mul]
    have hdet : B.det = A.det := by
      dsimp only [B]; rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hmul2,
        Matrix.det_one, one_mul]
    have hchar : B.charpoly = A.charpoly := by
      dsimp only [B]
      have hgu : IsUnit (g : Matrix (Fin n) (Fin n) K) := g.isUnit
      let u : (Matrix (Fin n) (Fin n) K)ˣ := g
      rw [show (↑g⁻¹ : Matrix (Fin n) (Fin n) K) = ↑u⁻¹ from rfl]
      have h1 := Matrix.charpoly_mul_comm ((u : Matrix (Fin n) (Fin n) K) * A) (↑u⁻¹ : Matrix (Fin n) (Fin n) K)
      rw [h1, ← Matrix.mul_assoc, hmul1, Matrix.one_mul]
    exact ⟨htr, hdet, hchar⟩
  · intro G _ _ S hS
    refine hS.mono fun x hx ↦ Set.mem_iUnion.mpr ⟨1, x, hx, by simp⟩
