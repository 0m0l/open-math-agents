import OMAStatements.S_mo_408788
import Mathlib

open OMA.S_mo_408788

theorem OMA.fc1 {T : Type} (x y : T) : (Fin.cases x (fun _ => y) : Fin 2 → T) 1 = y := rfl

theorem OMA.sat_iff {M : Type} [Monoid M] (i : M → M) :
    groupPresentation.Satisfies (groupAction i) ↔ ∀ x, i x * x = 1 ∧ x * i x = 1 := by
  constructor
  · intro h x
    have h1 := h 1 GEqn.leftInv ![x]
    have h2 := h 1 GEqn.rightInv ![x]
    simp [groupPresentation, gMul, gInv, gOne, Term.eval, groupAction, OMA.fc1] at h1 h2
    exact ⟨h1, h2⟩
  · intro h n e x
    cases e <;> simp [groupPresentation, gMul, gInv, gOne, Term.eval, groupAction, mul_assoc, h, OMA.fc1]

theorem OMA.solution : type_of% @OMA.S_mo_408788.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro P b u _
    refine ⟨fun n _ x => ∑ i, x i, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; simp
    · intro n σ o x; exact (Equiv.sum_comp σ x).symm
    · intro n k m e o p x
      simp only
      rw [← Fintype.sum_sigma (fun s => x (e s))]
      exact (Equiv.sum_comp e x).symm
    · intro x; simp [Fin.sum_univ_two]
    · intro x; simp
  · rintro ⟨i, h⟩; have := h 1; omega
  · intro Op V W A t s a x
    induction t with
    | var v => rfl
    | app n o t ih => simp only [Term.subst, Term.eval, ih]
  · intro M _
    simp only [OMA.sat_iff]
    constructor
    · intro h
      refine ⟨fun x => ↑((h x).unit⁻¹),
        fun x => ⟨IsUnit.val_inv_mul (h x), IsUnit.mul_val_inv (h x)⟩, ?_⟩
      intro j hj
      funext x
      calc j x = j x * (x * ↑((h x).unit⁻¹)) := by rw [IsUnit.mul_val_inv, mul_one]
        _ = (j x * x) * ↑((h x).unit⁻¹) := by rw [mul_assoc]
        _ = ↑((h x).unit⁻¹) := by rw [(hj x).1, one_mul]
    · rintro ⟨i, hi, -⟩ x
      exact ⟨⟨x, i x, (hi x).2, (hi x).1⟩, rfl⟩
  · intro M N _ _ f i j hi hj x
    rw [OMA.sat_iff] at hi hj
    calc f (i x) = f (i x) * (f x * j (f x)) := by rw [(hj (f x)).2, mul_one]
      _ = f (i x * x) * j (f x) := by rw [map_mul, mul_assoc]
      _ = j (f x) := by rw [(hi x).1, map_one, one_mul]
