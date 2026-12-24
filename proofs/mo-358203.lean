import OMAStatements.S_mo_358203
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_358203.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d c₁ c₁α c₂ c₁α₂ c₂α c₁c₂ H1 H2 H3
    simp only [H1, H2, H3]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring
  · intro n d Q hd hQ P
    have hc : (0:ℚ) < d / (n.factorial : ℚ) := div_pos hd (by exact_mod_cast n.factorial_pos)
    have h1 : (Polynomial.C (d / (n.factorial : ℚ)) * Polynomial.X ^ n).degree = (n : WithBot ℕ) :=
      Polynomial.degree_C_mul_X_pow n hc.ne'
    have h2 : Q.degree < (Polynomial.C (d / (n.factorial : ℚ)) * Polynomial.X ^ n).degree := by
      rw [h1]; exact hQ
    have h3 : P.degree = (n : WithBot ℕ) := by
      simp only [P]
      rw [Polynomial.degree_add_eq_left_of_degree_lt h2, h1]
    have h4 : P.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some h3
    have h5 : P.leadingCoeff = d / (n.factorial : ℚ) := by
      simp only [P]
      rw [Polynomial.leadingCoeff_add_of_degree_lt' h2, Polynomial.leadingCoeff_C_mul_X_pow]
    exact ⟨h4, h5, h5 ▸ hc⟩
  · intro Y D _ _ φ hφ
    have : Set.range φ ⊆ Set.range (fun c : ConnectedComponents Y => φ (Quotient.out c)) := by
      rintro _ ⟨y, rfl⟩
      refine ⟨ConnectedComponents.mk y, ?_⟩
      have h : ConnectedComponents.mk (Quotient.out (ConnectedComponents.mk y)) = ConnectedComponents.mk y :=
        Quotient.out_eq _
      rw [ConnectedComponents.coe_eq_coe] at h
      exact hφ.apply_eq_of_isPreconnected isPreconnected_connectedComponent
        (h ▸ mem_connectedComponent) mem_connectedComponent
    exact (Set.finite_range _).subset this
  · intro a n h
    simp [h]
