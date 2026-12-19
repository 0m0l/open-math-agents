import OMAReductions.R_arxiv_2203_16439_R1
import Mathlib

theorem OMA.solution : OMA.R_arxiv_2203_16439_R1.H1 := by
  intro r
  constructor
  · rintro ⟨H, hH, X, hX, hHX⟩
    have hs := hH.1
    have hrow := OMA.R_arxiv_2203_16439_R1.hadamard_row_dot hH
    refine OMA.R_arxiv_2203_16439_R1.regular_of_rows (Equiv.refl _)
      (fun i j => X i * H i j * X j) ?_ ?_ ?_
    · intro i j
      exact OMA.R_arxiv_2203_16439_R1.signs_mul
        (OMA.R_arxiv_2203_16439_R1.signs_mul (hX i) (hs i j)) (hX j)
    · intro i j
      have key : ∀ k, (X i * H i k * X k) * (X j * H j k * X k)
          = (X i * X j) * (H i k * H j k) := by
        intro k
        have := OMA.R_arxiv_2203_16439_R1.signs_sq (hX k)
        calc _ = (X i * X j) * (H i k * H j k) * (X k * X k) := by ring
          _ = _ := by rw [this, mul_one]
      simp only [key, ← Finset.mul_sum, hrow]
      by_cases h : i = j
      · subst h
        simp [OMA.R_arxiv_2203_16439_R1.signs_sq (hX i), sq]
      · simp [h]
    · intro i
      have := congrFun hHX i
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
      have e : ∑ j, X i * H i j * X j = X i * ∑ j, H i j * X j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [e, this]
      calc X i * (↑r * X i) = r * (X i * X i) := by ring
        _ = r := by rw [OMA.R_arxiv_2203_16439_R1.signs_sq (hX i), mul_one]
  · rintro ⟨H, hH, hr⟩
    exact ⟨H, hH, fun _ => 1, fun _ => Or.inl rfl, hr⟩
