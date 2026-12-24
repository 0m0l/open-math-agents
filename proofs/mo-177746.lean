import OMAStatements.S_mo_177746

open OMA.S_mo_177746

namespace OMA.P_mo_177746

lemma col_kills {k n r : ℕ} {l : Fin r → ℕ}
    (hl : ∀ i, 0 < l i) (hn : n < r) (t : Cell l ≃ Fin (k*n))
    (s : Setoid (Fin (k*n))) (hs : IsUniform k n s) :
    colSum t (Finsupp.single s 1) = 0 := by
  classical
  let first : Fin r → Fin (k*n) := fun i => t ⟨i, ⟨0, hl i⟩⟩
  let q : Fin r → Quotient s := fun i => Quotient.mk s (first i)
  have hni : ¬ Function.Injective q := by
    intro hi
    have h := Nat.card_le_card_of_injective q hi
    rw [hs.1] at h
    simp at h
    omega
  simp only [Function.Injective] at hni
  push_neg at hni
  obtain ⟨i,j,hij,hne⟩ := hni
  let a := first i
  let b := first j
  have hab : a ≠ b := by
    intro h
    apply hne
    exact congrArg Sigma.fst (t.injective h)
  have habs : s a b := Quotient.exact hij
  have hcol : ((t.symm a).2 : ℕ) = (t.symm b).2 := by
    dsimp [a,b,first]
    rw [t.symm_apply_apply, t.symm_apply_apply]
  let τ := Equiv.swap a b
  have hc (x : Fin (k*n)) : ((t.symm (τ x)).2 : ℕ) = (t.symm x).2 := by
    by_cases hx : x = a
    · subst x
      rw [show τ a = b from Equiv.swap_apply_left a b]
      exact hcol.symm
    by_cases hy : x = b
    · subst x
      rw [show τ b = a from Equiv.swap_apply_right a b]
      exact hcol
    rw [show τ x = x from Equiv.swap_apply_of_ne_of_ne hx hy]
  have hr (x : Fin (k*n)) : s (τ x) x := by
    by_cases hx : x = a
    · subst x
      simpa [τ] using s.symm habs
    by_cases hy : x = b
    · subst x
      simpa [τ] using habs
    rw [show τ x = x from Equiv.swap_apply_of_ne_of_ne hx hy]
  have hfix (σ : Equiv.Perm (Fin (k*n))) :
      act (σ * τ) (Finsupp.single s 1) = act σ (Finsupp.single s 1) := by
    simp only [act, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1
    refine Setoid.ext fun x y => ?_
    change s ((σ * τ)⁻¹ x) ((σ * τ)⁻¹ y) ↔ s (σ⁻¹ x) (σ⁻¹ y)
    rw [mul_inv_rev, show τ⁻¹ = τ from Equiv.swap_inv a b]
    simp only [Equiv.Perm.mul_apply]
    exact ⟨fun h => s.trans (s.symm (hr _)) (s.trans h (hr _)),
      fun h => s.trans (hr _) (s.trans h (s.symm (hr _)))⟩
  have hsign (σ : Equiv.Perm (Fin (k*n))) :
      ((Equiv.Perm.sign (σ * τ) : ℤˣ) : ℤ) =
      -((Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
    simp [τ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
  simp only [colSum, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_involution (fun σ _ => σ * τ) ?_ ?_ ?_ ?_
  · intro σ hσ
    rw [hsign, hfix, neg_zsmul, add_neg_cancel]
  · intro σ hσ _
    intro h
    have ht : τ = 1 := mul_left_cancel (h.trans (mul_one σ).symm)
    apply hab
    have hh := congrArg (fun p : Equiv.Perm (Fin (k*n)) => p a) ht
    simpa [τ] using hh.symm
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    intro x
    rw [Equiv.Perm.mul_apply, hσ, hc]
  · intro σ hσ
    exact Equiv.mul_swap_mul_self a b σ

end OMA.P_mo_177746

theorem OMA.solution : type_of% @OMA.S_mo_177746.main := by
  intro k n r l hl ha hsum hn t
  classical
  rw [Finsupp.supported_eq_span_single, Submodule.map_span]
  suffices h : Submodule.span ℂ
      ((rowSum t ∘ₗ colSum t) '' ((fun i => Finsupp.single i 1) ''
        {s : Setoid (Fin (k*n)) | IsUniform k n s})) = ⊥ by
    rw [h, finrank_bot]
  apply le_antisymm _ bot_le
  rw [Submodule.span_le]
  rintro m ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  simp [OMA.P_mo_177746.col_kills hl hn t s hs]
