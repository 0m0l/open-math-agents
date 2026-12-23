import OMAStatements.S_mo_125454
import Mathlib

open MvPolynomial OMA.S_mo_125454 TrivSqZeroExt

theorem OMA.solution : type_of% @OMA.S_mo_125454.main := by
  intro h
  obtain ⟨r, ⟨h0, h1⟩, hr⟩ := intermediate_value_Ioo (a := (0 : ℝ)) (b := 1) (by norm_num)
    (by fun_prop : ContinuousOn (fun r : ℝ => 3 * r ^ 2 - 1 - r ^ 3) (Set.Icc 0 1)) (show (0 : ℝ) ∈ Set.Ioo _ _ by norm_num)
  let v : Fin 3 → TrivSqZeroExt ℝ ℝ := ![inl 0 + inr (1 - r), inl 1 + inr r, inl r + inr (-1)]
  let T : Subalgebra ℚ (MvPolynomial (Fin 3) ℚ) :=
    { carrier := {f | (aeval v f).snd = 0}
      mul_mem' := fun hf hg => by change (aeval v _).snd = 0 at *; simp [map_mul, snd_mul, hf, hg]
      add_mem' := fun hf hg => by change (aeval v _).snd = 0 at *; simp [map_add, snd_add, hf, hg]
      algebraMap_mem' := fun _ => by change (aeval v _).snd = 0; simp [AlgHom.commutes]; rfl }
  have hle : Algebra.adjoin ℚ ({g₁, g₂, g₃} : Set _) ≤ T := Algebra.adjoin_le fun g hg => by
    rcases Set.mem_insert_iff.1 hg with rfl | hg
    · simp [T, g₁, v]
    · rcases Set.mem_insert_iff.1 hg with rfl | hg
      · simp [T, g₂, v, snd_mul]; ring
      · rw [Set.mem_singleton_iff.1 hg]; simp [T, g₃, v, snd_mul]; linear_combination hr
  have hc : IsCyclicallySymmetric (X 0 * X 1 * X 2) := by
    unfold IsCyclicallySymmetric
    simp only [map_mul, rename_X, show finRotate 3 0 = 1 from rfl, show finRotate 3 1 = 2 from rfl, show finRotate 3 2 = 0 from rfl]; ring
  have hm : (aeval v (X 0 * X 1 * X 2)).snd = 0 := hle (h _ hc)
  simp [v, snd_mul] at hm; rcases hm with hm | hm <;> linarith
