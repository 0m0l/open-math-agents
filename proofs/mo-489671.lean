import OMAStatements.S_mo_489671
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Tactic

namespace OMA.PoisWitness

private abbrev V := Fin 3 → ℚ
private abbrev A := TrivSqZeroExt ℚ (V × V)

private def bracket (a b : A) : A :=
  ⟨0, (0, fun i =>
    a.snd.1 (i + 1) * b.snd.1 (i + 2) -
    a.snd.1 (i + 2) * b.snd.1 (i + 1))⟩

private theorem bracket_skew (a b : A) : bracket a b = -bracket b a := by
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_neg]
    simp [bracket]
  · rw [TrivSqZeroExt.snd_neg]
    apply Prod.ext
    · simp [bracket]
    · funext i
      simp [bracket]
      ring

private theorem bracket_mul (a b c : A) :
    bracket a (b * c) = b * bracket a c + c * bracket a b := by
  apply TrivSqZeroExt.ext
  · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul]
    simp [bracket]
  · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, op_smul_eq_smul]
    apply Prod.ext
    · simp [bracket]
    · funext i
      simp only [bracket, TrivSqZeroExt.snd_mul, op_smul_eq_smul]
      simp [smul_eq_mul]
      ring

private theorem bracket_nested (a b c : A) : bracket a (bracket b c) = 0 := by
  apply TrivSqZeroExt.ext
  · rfl
  · apply Prod.ext
    · rfl
    · funext i
      simp [bracket]

private def basis (j : Fin 3) : A := ⟨1, (fun i => if i = j then 1 else 0, 0)⟩

private theorem outside_span (p q r : ℚ) :
    bracket (basis 0) (basis 1) * basis 2 ≠
      p • bracket (basis 0 * basis 1) (basis 2) +
      q • bracket (basis 0 * basis 2) (basis 1) +
      r • bracket (basis 1 * basis 2) (basis 0) := by
  intro h
  have h₀ := congrArg (fun a : A => a.snd.2 0) h
  have h₁ := congrArg (fun a : A => a.snd.2 1) h
  have h₂ := congrArg (fun a : A => a.snd.2 2) h
  simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_mul,
    op_smul_eq_smul] at h₀ h₁ h₂
  simp only [bracket, TrivSqZeroExt.snd_mul, op_smul_eq_smul] at h₀ h₁ h₂
  norm_num [basis, smul_eq_mul] at h₀ h₁ h₂
  norm_num [Fin.ext_iff, Fin.val_add] at h₀ h₁ h₂
  linarith

end OMA.PoisWitness

theorem OMA.solution : type_of% @OMA.S_mo_489671.main := by
  constructor
  · intro A _ _ br hs hd
    have hl (a b c : A) : br (a * b) c = a * br b c + b * br a c := by
      rw [hs (a * b) c, hd, hs c b, hs c a]
    constructor
    · intro x y z
      have hh : algebraMap ℚ A (1 / 2) + algebraMap ℚ A (1 / 2) = 1 := by
        rw [← map_add]
        norm_num
      simp only [hl, hs z y, hs z x, hs y x, Algebra.smul_def, map_neg]
      linear_combination -(z * br x y) * hh
    · intro x₁ x₂ x₃ x₄
      simp only [hl, hd, hs x₂ x₁, hs x₃ x₁, hs x₄ x₁, hs x₃ x₂, hs x₄ x₂, hs x₄ x₃]
      ring
  · open OMA.PoisWitness in
    refine ⟨A, inferInstance, inferInstance, bracket, bracket_skew, bracket_mul, ?_,
      basis 0, basis 1, basis 2, outside_span⟩
    intro a b c
    simp only [bracket_nested, add_zero]
