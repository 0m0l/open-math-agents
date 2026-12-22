import OMAStatements.S_mo_477343
import Mathlib

-- Problem: mo-477343
-- Upstream: https://mathoverflow.net/questions/477343
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux477343
open OMA.S_mo_477343

theorem part1 (n m : ℕ) (u : Fin (n + 2) → Fin m → ℝ) (c : Fin (n + 1) → ℝ)
    (h : ∀ i : Fin (n + 1), (u (Fin.last (n + 1)) - ∑ j, c j • u j.castSucc) ⬝ᵥ u i.castSucc = 0) :
    Ym u * (Xm u).transpose = (C c).transpose * (Xm u * (Xm u).transpose) := by
  ext i j
  have hj := h j
  rw [sub_dotProduct, sum_dotProduct, sub_eq_zero] at hj
  simp only [Matrix.mul_apply, Matrix.transpose_apply, C, Xm, Ym, Matrix.of_apply]
  by_cases hi : i = Fin.last n
  · aesop
  · simp only [if_neg hi]
    have hlt : (i : ℕ) < n := by grind
    let k0 : Fin (n + 1) := ⟨i + 1, by omega⟩
    rw [Finset.sum_eq_single k0]
    · aesop
    · grind
    · simp

end OMA.Aux477343

theorem OMA.solution : type_of% @OMA.S_mo_477343.main := by
  intro n m u c h
  have h1 := OMA.Aux477343.part1 n m u c h
  refine ⟨h1, fun hu => ?_⟩
  rw [h1, ← Matrix.mul_assoc]
  have := Matrix.charpoly_units_conj' (Matrix.nonsingInvUnit _ hu) (OMA.S_mo_477343.C c).transpose
  rw [Matrix.charpoly_transpose] at this
  exact this
