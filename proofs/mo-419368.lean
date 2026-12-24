import OMAStatements.S_mo_419368

open OMA.S_mo_419368

namespace OMA.P_mo_419368

noncomputable def n (d : ℕ) (A : Finset (Fin d)) : ℝ :=
  ((Fintype.equivFin (Finset (Fin d)) A : ℕ) : ℝ)

noncomputable def g (d : ℕ) (A : Finset (Fin d)) : Fin d → ℝ :=
  fun x => (if x ∈ A then (1 : ℝ) else (-1 : ℝ)) * (1 + n d A)

lemma n_nonneg (d : ℕ) (A : Finset (Fin d)) : 0 ≤ n d A := by
  unfold n; positivity

lemma abs_g (d : ℕ) (A : Finset (Fin d)) (x : Fin d) : |g d A x| = 1 + n d A := by
  have h := n_nonneg d A
  unfold g
  rw [abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 + n d A)]
  split_ifs <;> simp

lemma g_inj (d : ℕ) (A B : Finset (Fin d)) (x : Fin d) (h : g d B x = g d A x) : B = A := by
  have h1 := abs_g d A x
  have h2 := abs_g d B x
  rw [h] at h2
  have h3 : n d B = n d A := by linarith
  unfold n at h3
  have h4 : (Fintype.equivFin (Finset (Fin d)) B : ℕ) = (Fintype.equivFin (Finset (Fin d)) A : ℕ) := by
    exact_mod_cast h3
  exact (Fintype.equivFin (Finset (Fin d))).injective (Fin.ext h4)

end OMA.P_mo_419368

open OMA.P_mo_419368 in
theorem OMA.solution : type_of% @OMA.S_mo_419368.main := by
  intro d
  refine ⟨Set.range (g d),
    fun p => g d (Classical.epsilon (fun A => g d A p.1 = p.2)), ?_, ?_⟩
  · intro A _
    refine ⟨g d A, ⟨A, rfl⟩, ?_⟩
    intro x _
    have h := n_nonneg d A
    constructor
    · intro hx
      simp only [g, hx, if_true]
      linarith
    · intro hx
      simp only [g, hx, if_false]
      linarith
  · rintro _ ⟨A, rfl⟩ x
    have hs : g d (Classical.epsilon (fun B => g d B x = g d A x)) x = g d A x :=
      Classical.epsilon_spec (p := fun B => g d B x = g d A x) ⟨A, rfl⟩
    simp only
    rw [g_inj d A _ x hs]
