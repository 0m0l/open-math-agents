import OMAReductions.R_mo_499945_R1

open MvPolynomial
open OMA.R_mo_499945_R1

private theorem simultaneous_nonzero {σ ι : Type*} [Fintype ι]
    (f : ι → MvPolynomial σ ℝ) (hf : ∀ i, f i ≠ 0) :
    ∃ x : σ → ℝ, ∀ i, eval x (f i) ≠ 0 := by
  classical
  have hp : (∏ i, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hf i)
  by_contra! h
  apply hp
  apply MvPolynomial.funext
  intro x
  obtain ⟨i, hi⟩ := h x
  simpa only [map_prod, map_zero] using Finset.prod_eq_zero (s := Finset.univ)
    (f := fun j => eval x (f j)) (Finset.mem_univ i) hi

private theorem eval_line {d : ℕ} (x : Fin d → ℝ) (p : MvPolynomial (Fin d) ℝ) (t : ℝ) :
    Polynomial.eval t (aeval (fun j => Polynomial.C (x j) * Polynomial.X) p) =
      eval (fun j => x j * t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

theorem OMA.solution : OMA.R_mo_499945_R1.H2 := by
  classical
  intro k d p hinj hdeg
  let f (ij : Fin k × Fin k) : MvPolynomial (Fin d) ℝ :=
    if ij.1 = ij.2 then p ij.1 - C (eval 0 (p ij.1)) else p ij.1 - p ij.2
  have hf (ij : Fin k × Fin k) : f ij ≠ 0 := by
    rcases ij with ⟨i,j⟩
    by_cases h : i = j
    · subst j
      simp only [f, if_pos rfl, sub_ne_zero]
      intro hconst
      exact hdeg i (hconst ▸ totalDegree_C _)
    · simpa [f, h, sub_ne_zero] using hinj.ne h
  obtain ⟨x, hx⟩ := simultaneous_nonzero f hf
  let φ : MvPolynomial (Fin d) ℝ →ₐ[ℝ] Polynomial ℝ := aeval (fun j => Polynomial.C (x j) * Polynomial.X)
  refine ⟨φ, ?_, ?_⟩
  · intro i j heq
    by_contra hij
    have := hx (i,j)
    simp [f, hij, sub_ne_zero] at this
    apply this
    simpa [φ, eval_line] using heq
  · intro i
    have := hx (i,i)
    simpa [f, φ, eval_line, sub_ne_zero] using this
