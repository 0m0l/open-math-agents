import OMAReductions.R_mo_93179_R1
import Mathlib

-- The small-case argument using the quaternionic Pauli matrices is credited to @bigdegenenergy.
namespace OMA93179Small

open OMA.S_mo_93179 (SU U)
open scoped BigOperators

private def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, 1], !![Complex.I, 0; 0, -Complex.I],
    !![0, 1; -1, 0], !![0, Complex.I; Complex.I, 0]]

private lemma pauli_mem (i : Fin 4) : pauli i ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
  constructor
  · ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Fin.sum_univ_two,
        pauli, Complex.star_def, Complex.I_mul_I]
  · fin_cases i <;> norm_num [Matrix.det_fin_two, pauli, Complex.I_mul_I]

private lemma pauli_orthogonal (i l : Fin 4) :
    (∑ p : Fin 2 × Fin 2, star (pauli i p.1 p.2) * pauli l p.1 p.2) =
      if i = l then 2 else 0 := by
  rw [Fintype.sum_prod_type]
  fin_cases i <;> fin_cases l <;>
    norm_num [Fin.sum_univ_two, pauli, Complex.star_def, Complex.I_mul_I]

private lemma sum_norm_sq {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ]
    (m : ι → τ → ℂ) (x : ι → ℂ)
    (hm : ∀ i l, (∑ p, star (m i p) * m l p) = if i = l then 2 else 0) :
    (∑ p, ‖∑ i, x i * m i p‖ ^ 2) = 2 * ∑ i, ‖x i‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  push_cast
  simp only [Complex.normSq_eq_conj_mul_self]
  calc
    _ = ∑ p, ∑ i, ∑ l, (star (x i) * x l) * (star (m i p) * m l p) := by
      apply Finset.sum_congr rfl
      intro p hp
      simp only [map_sum, Finset.sum_mul, Finset.mul_sum, map_mul, ← Complex.star_def]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro l hl
      ring
    _ = ∑ i, ∑ l, (star (x i) * x l) * (∑ p, star (m i p) * m l p) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp only [hm, mul_ite, mul_zero, Fintype.sum_ite_eq, Finset.mul_sum, ← Complex.star_def]
      apply Finset.sum_congr rfl
      intro i hi
      ring

private lemma unitary_column {k : ℕ} (A : U k) (s : Fin k) :
    (∑ t, ‖A.val t s‖ ^ 2) = 1 := by
  have h := congrArg (fun M : Matrix (Fin k) (Fin k) ℂ => M s s)
    (Matrix.UnitaryGroup.star_mul_self A)
  change (star A.val * A.val) s s = (1 : Matrix (Fin k) (Fin k) ℂ) s s at h
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  apply Complex.ofReal_injective
  simpa only [← Complex.normSq_eq_norm_sq, Complex.ofReal_sum,
    Complex.normSq_eq_conj_mul_self, Matrix.star_apply, Complex.star_def, Complex.ofReal_one] using h

lemma small : OMA.R_mo_93179_R1.H1 := by
  classical
  intro n hn hn4
  let e : Fin n → Fin 4 := fun i => ⟨i.val, i.isLt.trans_le hn4⟩
  have he : Function.Injective e := fun i l h => Fin.ext (congrArg (fun j : Fin 4 => j.val) h)
  refine ⟨fun i => ⟨pauli (e i), pauli_mem (e i)⟩, ?_⟩
  intro k s A
  let E : Fin 2 → ℝ := fun b => ∑ j : Fin k × Fin 2,
    ‖∑ i : Fin n, (A i).val j.1 s * pauli (e i) j.2 b‖ ^ 2
  have havg : (∑ b, E b) = 2 * (n : ℝ) := by
    calc
      (∑ b, E b) = ∑ t : Fin k, ∑ p : Fin 2 × Fin 2,
          ‖∑ i : Fin n, (A i).val t s * pauli (e i) p.1 p.2‖ ^ 2 := by
        simp only [E, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ t : Fin k, 2 * ∑ i : Fin n, ‖(A i).val t s‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro t ht
        apply sum_norm_sq
        intro i l
        simpa only [he.eq_iff] using pauli_orthogonal (e i) (e l)
      _ = 2 * (n : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp [unitary_column]
  change ∃ b, (n : ℝ) ≤ E b
  rw [Fin.sum_univ_two] at havg
  by_cases h : (n : ℝ) ≤ E 0
  · exact ⟨0, h⟩
  · exact ⟨1, by linarith⟩

end OMA93179Small

theorem OMA.solution : OMA.R_mo_93179_R1.H1 := OMA93179Small.small
