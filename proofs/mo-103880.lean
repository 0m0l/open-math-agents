import OMAStatements.S_mo_103880
import Mathlib.Tactic

open OMA.S_mo_103880
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_103880.main := by
  classical
  intro n A hA hcert i
  obtain ⟨w, hwi, hw, hi, hk⟩ := hcert i
  let X : Fin n → ℝ := fun j => |A⁻¹ i j|
  let T : Fin n → Fin n → ℝ := fun j k => X j * offDiagAbs A j k * w k
  let D : Fin n → ℝ := fun k => X k * |A k k| * w k
  let R : Fin n → ℝ := fun j => ∑ k, T j k
  have hX (j : Fin n) : 0 ≤ X j := abs_nonneg _
  have hR (j : Fin n) : R j = X j * ∑ k, offDiagAbs A j k * w k := by
    unfold R T
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hRi : R i ≤ X i := by
    rw [hR]
    simpa using mul_le_mul_of_nonneg_left hi (hX i)
  have hrow (k : Fin n) (hkne : k ≠ i) : X k + R k ≤ D k := by
    rw [hR]
    have h := mul_le_mul_of_nonneg_left (hk k hkne) (hX k)
    unfold D
    linarith [show X k * (1 + ∑ j, offDiagAbs A k j * w j) =
      X k + X k * ∑ j, offDiagAbs A k j * w j by ring,
      show X k * (|A k k| * w k) = X k * |A k k| * w k by ring]
  have hcol (k : Fin n) : D k ≤ ∑ j, T j k := by
    by_cases e : k = i
    · subst k
      simp [D, T, hwi]
    · have hm : ∑ j, A⁻¹ i j * A j k = 0 := by
        have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i k)
          (Matrix.nonsing_inv_mul A hA)
        simpa [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm e)] using h
      have hs := Finset.add_sum_erase Finset.univ
        (fun j => A⁻¹ i j * A j k) (Finset.mem_univ k)
      have he : A⁻¹ i k * A k k =
          -(∑ j ∈ Finset.univ.erase k, A⁻¹ i j * A j k) := by
        rw [hm] at hs
        linarith
      have ht : X k * |A k k| ≤ ∑ j ∈ Finset.univ.erase k, X j * |A j k| := by
        calc
          X k * |A k k| = |A⁻¹ i k * A k k| := by simp [X, abs_mul]
          _ = |∑ j ∈ Finset.univ.erase k, A⁻¹ i j * A j k| := by rw [he, abs_neg]
          _ ≤ ∑ j ∈ Finset.univ.erase k, |A⁻¹ i j * A j k| :=
            Finset.abs_sum_le_sum_abs _ _
          _ = _ := by simp [X, abs_mul]
      have ht' := mul_le_mul_of_nonneg_right ht (hw k)
      unfold D
      rw [Finset.sum_mul] at ht'
      refine ht'.trans_eq ?_
      rw [← Finset.sum_erase (a := k) Finset.univ (f := fun j => T j k) (by simp [T, offDiagAbs])]
      apply Finset.sum_congr rfl
      intro j hj
      have hne : j ≠ k := (Finset.mem_erase.mp hj).1
      simp [T, offDiagAbs, hne]
  have hd : D i = 0 := by simp [D, hwi]
  have hr := Finset.sum_le_sum (s := Finset.univ.erase i)
    (fun k hkmem => hrow k (Finset.mem_erase.mp hkmem).1)
  rw [Finset.sum_add_distrib] at hr
  have hds := Finset.add_sum_erase Finset.univ D (Finset.mem_univ i)
  have hrs := Finset.add_sum_erase Finset.univ R (Finset.mem_univ i)
  have hc := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hcol k)
  have hswap : (∑ k, ∑ j, T j k) = ∑ j, R j := by
    unfold R
    rw [Finset.sum_comm]
  rw [hswap] at hc
  change (∑ j ∈ Finset.univ.erase i, X j) ≤ X i
  linarith
