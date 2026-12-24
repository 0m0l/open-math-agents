import OMAStatements.S_mo_376678

open MvPolynomial
open scoped Function

theorem OMA.solution : type_of% @OMA.S_mo_376678.main := by
  intro A _ D δ hδ
  have onX (S : MvPolynomial ℕ A →+* A)
      (hS : ∀ p, S (δ p) = D (S p)) (n : ℕ) :
      S (X n) = D^[n] (S (X 0)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← hδ n, hS, ih, Function.iterate_succ_apply']
  refine ⟨?_, ?_, ?_⟩
  · intro S hC hS
    refine ⟨onX S hS, ?_⟩
    have hEval :
        S = eval₂Hom (RingHom.id A) (fun n => D^[n] (S (X 0))) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simpa only [eval₂Hom_C, RingHom.id_apply] using hC a
      · intro n
        simpa only [eval₂Hom_X'] using onX S hS n
    intro p
    exact congrArg (fun T : MvPolynomial ℕ A →+* A => T p) hEval
  · intro S₁ S₂ hC₁ hS₁ hC₂ hS₂ h₀
    exact MvPolynomial.ringHom_ext (fun a => (hC₁ a).trans (hC₂ a).symm)
      (fun n => by rw [onX S₁ hS₁, onX S₂ hS₂, h₀])
  · intro hD S P hS hP k
    induction k with
    | zero => exact hP
    | succ k ih => rw [Function.iterate_succ_apply', hS, ih, hD]
