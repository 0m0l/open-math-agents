import OMAStatements.S_mo_268475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_268475.main := by
  intro k _ _ _
  refine ⟨LinearMap.proj 1, ?_, ?_⟩
  · intro h
    have h1 := LinearMap.congr_fun h (fun _ => (1 : k))
    simp at h1
  · intro g f f' hq
    have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
    have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
      have h := g.det_coe
      rwa [Matrix.det_fin_two] at h
    have h10 := hq ![1, 0]
    have h01 := hq ![0, 1]
    have h11 := hq ![1, 1]
    simp [OMA.S_mo_268475.quad, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.transpose_apply] at h10 h01 h11
    simp only [LinearMap.proj_apply]
    linear_combination h11 - h10 - h01
      + (g.1 0 0 * g.1 1 0 * f 0 + g.1 0 1 * g.1 1 1 * f 2 + g.1 0 1 * g.1 1 0 * f 1) * h2
      + f 1 * hdet
