import OMAReductions.R_mo_459060_R1

-- Agent: codex
-- Model: gpt-6


namespace OMA.MaxCut459060

open Matrix OMA.S_mo_459060

private def w : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]

private theorem weighted : IsWeightedGraph w := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [w]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [w]
  · intro i
    fin_cases i <;> norm_num [w]

private theorem energy (x : Fin 3 → ℝ) :
    x ⬝ᵥ (laplacian w *ᵥ x) = (x 0 - x 1)^2 := by
  norm_num [w, laplacian, dotProduct, Matrix.mulVec, Matrix.diagonal_apply,
    Fin.sum_univ_succ] <;> simp_all <;> ring

private theorem norm_sq (x : Fin 3 → ℝ) :
    x ⬝ᵥ x = (x 0)^2 + (x 1)^2 + (x 2)^2 := by
  simp [dotProduct, Fin.sum_univ_succ, pow_two]
  ring

private theorem quotient_bound (x : Fin 3 → ℝ) :
    (x ⬝ᵥ (laplacian w *ᵥ x)) / (x ⬝ᵥ x) ≤ 2 := by
  by_cases hz : x ⬝ᵥ x = 0
  · simp [hz]
  have hn : 0 < x ⬝ᵥ x := by
    rw [norm_sq] at hz ⊢
    exact lt_of_le_of_ne (by positivity) (Ne.symm hz)
  rw [div_le_iff₀ hn, energy, norm_sq]
  nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 2)]

private theorem eigen_lower : 6 ≤ eigenvalueBound w := by
  let f : (Fin 3 → ℝ) → ℝ := fun x =>
    (x ⬝ᵥ (laplacian w *ᵥ x)) / (x ⬝ᵥ x)
  have hb : BddAbove (f '' {x | x ≠ 0}) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact quotient_bound x
  let v : Fin 3 → ℝ := ![1, -1, 0]
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [v] at h0
  have he : f v = 2 := by
    dsimp [f]
    rw [energy, norm_sq]
    norm_num [v, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  have hs : 2 ≤ sSup (f '' {x | x ≠ 0}) :=
    he ▸ le_csSup hb ⟨v, hv, rfl⟩
  change 6 ≤ (3 : ℝ) * sSup (f '' {x | x ≠ 0})
  linarith

private theorem sdp_upper : sdpBound w ≤ 4 := by
  let f : Matrix (Fin 3) (Fin 3) ℝ → ℝ := fun X => ∑ i, ∑ j, w i j * X i j
  let S : Set (Matrix (Fin 3) (Fin 3) ℝ) := {X | (∀ i, X i i = 1) ∧ X.PosSemidef}
  have hs : S.Nonempty := by
    refine ⟨1, ?_⟩
    exact ⟨by simp, Matrix.PosSemidef.one⟩
  have hl : -2 ≤ sInf (f '' S) := by
    apply le_csInf (hs.image f)
    rintro _ ⟨X, ⟨hd, hp⟩, rfl⟩
    have h := hp.dotProduct_mulVec_nonneg (![1, 1, 0] : Fin 3 → ℝ)
    have h0 := hd 0
    have h1 := hd 1
    norm_num [f, w, dotProduct, Matrix.mulVec, Fin.sum_univ_succ] at h ⊢
    nlinarith
  change (∑ i, ∑ j, w i j) - sInf (f '' S) ≤ 4
  have hw : (∑ i, ∑ j, w i j) = (2 : ℝ) := by
    norm_num [w, Fin.sum_univ_succ]
  rw [hw]
  linarith

end OMA.MaxCut459060

open OMA.MaxCut459060 in
theorem OMA.solution : OMA.R_mo_459060_R1.H1 := by
  refine ⟨3, w, weighted, ?_⟩
  have h := eigen_lower
  have h' := sdp_upper
  linarith
