import OMAStatements.S_mo_237222

theorem OMA.solution : type_of% @OMA.S_mo_237222.main := by
  intro n k f
  refine ⟨?_, ?_⟩
  · have hV : {x : Fin n → ℝ | ∀ i : Fin k, 0 ≤ MvPolynomial.eval x (f i)} =
        ⋂ i : Fin k, (fun x => MvPolynomial.eval x (f i)) ⁻¹' Set.Ici 0 := by
      ext x
      simp
    rw [hV]
    exact isClosed_iInter fun i => isClosed_Ici.preimage (MvPolynomial.continuous_eval _)
  · intro haff x hx y hy a b ha hb hab i
    rcases haff i with ⟨c, w, hfi⟩
    have heval : ∀ z : Fin n → ℝ,
        MvPolynomial.eval z (f i) = c + ∑ j : Fin n, w j * z j := by
      intro z
      rw [hfi]
      simp
    have hscale (t : ℝ) (z : Fin n → ℝ) :
        ∑ j : Fin n, w j * (t * z j) = t * ∑ j : Fin n, w j * z j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    have hid : MvPolynomial.eval (a • x + b • y) (f i) =
        a * MvPolynomial.eval x (f i) + b * MvPolynomial.eval y (f i) := by
      simp only [heval, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
        Finset.sum_add_distrib]
      rw [hscale a x, hscale b y, add_add_add_comm (a * c) _ (b * c) _,
        ← add_mul, hab, one_mul]
    rw [hid]
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
