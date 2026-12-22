import OMAStatements.S_mo_159999
import Mathlib

/-!
The statement is false. Take `F = (X 0 + X 1, X 0 + X 1)`: each coordinate depends on both variables,
but every iterate coordinate has total degree at most `1`, so both logarithms vanish and the ratio is
constantly `0`, which does not tend to `1`.
-/

open MvPolynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159999.main) := by
  intro hmain
  have hnr : OMA.S_mo_159999.Nonreducible (fun _ => X 0 + X 1) := by
    intro i
    fin_cases i
    · exact ⟨![0, 0], ![0, 1], by simp, by simp⟩
    · exact ⟨![0, 0], ![1, 0], by simp, by simp⟩
  have h := hmain _ hnr
  have hdeg : ∀ k i, totalDegree
      (OMA.S_mo_159999.coordinates (fun _ => (X 0 + X 1 : MvPolynomial (Fin 2) ℂ)) k i) ≤ 1 := by
    intro k
    induction k with
    | zero =>
      intro i
      rw [show OMA.S_mo_159999.coordinates (fun _ => (X 0 + X 1 : MvPolynomial (Fin 2) ℂ)) 0 i
        = X i from rfl, totalDegree_X]
    | succ k ih =>
      intro i
      simp only [OMA.S_mo_159999.coordinates, map_add, eval₂Hom_X']
      exact (totalDegree_add _ _).trans (max_le (ih 0) (ih 1))
  have hlog : ∀ d : ℕ, d ≤ 1 → Real.log (d : ℝ) = 0 := by
    intro d hd
    interval_cases d <;> simp
  have h2 : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 1) :=
    h.congr fun k => by
      rw [hlog _ (hdeg k 0), zero_div]
  rw [tendsto_const_nhds_iff] at h2
  norm_num at h2
