import OMAStatements.S_mo_105711
import Mathlib

open Matrix in
theorem OMA.mo105711_left {K : Type*} [Field K] {n : ℕ} (F : Matrix (Fin n) (Fin n) K → K)
    (hF : ∀ (t : TransvectionStruct (Fin n) K) (A : Matrix (Fin n) (Fin n) K),
      F (t.toMatrix * A) = F A ∧ F (A * t.toMatrix) = F A)
    (L : List (TransvectionStruct (Fin n) K)) (A : Matrix (Fin n) (Fin n) K) :
    F ((L.map TransvectionStruct.toMatrix).prod * A) = F A ∧
      F (A * (L.map TransvectionStruct.toMatrix).prod) = F A := by
  induction L generalizing A with
  | nil => simp
  | cons t L ih =>
    simp only [List.map_cons, List.prod_cons]
    constructor
    · rw [mul_assoc, (hF t _).1, (ih A).1]
    · rw [← mul_assoc, (ih _).2, (hF t A).2]

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_105711.main := by
  intro K _ n
  have hdet : ∀ (t : TransvectionStruct (Fin n) K) (A : Matrix (Fin n) (Fin n) K),
      det (t.toMatrix * A) = det A ∧ det (A * t.toMatrix) = det A := by
    intro t A
    simp [det_mul, t.det]
  refine ⟨det, ⟨fun d => det_diagonal, hdet⟩, ?_⟩
  rintro G ⟨hG1, hG2⟩
  funext A
  obtain ⟨L, L', D, rfl⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  rw [(OMA.mo105711_left G hG2 L' _).2, (OMA.mo105711_left G hG2 L _).1,
    (OMA.mo105711_left det hdet L' _).2, (OMA.mo105711_left det hdet L _).1, hG1, det_diagonal]
