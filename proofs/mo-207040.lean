import OMAStatements.S_mo_207040
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_207040.main := by
  intro n r Q B e A hr
  have diag x : B x x = Q x := QuadraticMap.associated_eq_self_apply ℂ Q x
  have sym x y : B x y = B y x := QuadraticMap.associated_isSymm ℂ Q x y
  have expand x v : Q (x + v) = Q x + (B x v + B v x + B v v) := by
    rw [← diag, ← diag]
    simp only [map_add, LinearMap.add_apply]
    ring
  refine ⟨by ext i j; simpa [A, LinearMap.toMatrix_apply] using sym (e i) (e j), by rw [Matrix.rank_eq_finrank_range_toLin A e.dualBasis e, Matrix.toLin_toMatrix, hr], fun v => ⟨fun hv x => ?_, fun h => ?_⟩, by rw [← hr, LinearMap.finrank_range_add_finrank_ker]; simp⟩
  · rw [expand, sym x v, show B v = 0 from hv]
    simp
  have hz : B v v = 0 := by simpa [diag] using h 0
  refine LinearMap.ext fun x => show B v x = 0 from ?_
  have he := h x
  rw [expand, sym x v, hz] at he
  linear_combination (1 / 2 : ℂ) * he
