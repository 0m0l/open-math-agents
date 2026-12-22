import OMAStatements.S_mo_267776

-- Problem: G-invariant ideals and the Reynolds operator (MathOverflow 267776)
-- Upstream: statements/mo-267776.lean (declaration OMA.S_mo_267776.main)
-- Credit: @yhay81

open OMA.S_mo_267776 in
theorem OMA.solution : type_of% @OMA.S_mo_267776.main := by
  intro G R _ _ _ _ ρ F hF
  have hideal : ∀ (g : G), ∀ p ∈ Ideal.span F, ρ g p ∈ Ideal.span F := by
    intro g p hp
    refine Submodule.span_induction (p := fun x _ => ρ g x ∈ Ideal.span F)
      (fun f hf => Ideal.subset_span (hF g f hf))
      (by simp)
      (fun x y _ _ hx hy => by rw [map_add]; exact (Ideal.span F).add_mem hx hy)
      (fun r x _ hx => by
        rw [smul_eq_mul, map_mul]
        exact (Ideal.span F).mul_mem_left (ρ g r) hx)
      hp
  have hinv : ∀ (p : R) (g : G), ρ g (reynolds ρ p) = reynolds ρ p := by
    intro p g
    unfold reynolds
    rw [map_smul, map_sum]
    congr 1
    let e : G ≃ G :=
      { toFun := fun h => g * h
        invFun := fun h => g⁻¹ * h
        left_inv := fun h => by simp
        right_inv := fun h => by simp }
    refine Fintype.sum_equiv e _ _ fun h => ?_
    change ρ g (ρ h p) = ρ (g * h) p
    rw [map_mul]
    rfl
  have hfix : ∀ p : R, (∀ g : G, ρ g p = p) → reynolds ρ p = p := by
    intro p hp
    unfold reynolds
    have hsum : (∑ g : G, ρ g p) = (Fintype.card G : ℂ) • p := by
      simp [hp, Algebra.smul_def]
    have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [hsum, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  refine ⟨hideal, hinv, hfix, fun p => hfix (reynolds ρ p) (hinv p), ?_⟩
  intro p hp
  unfold reynolds
  rw [Algebra.smul_def]
  exact (Ideal.span F).mul_mem_left _ ((Ideal.span F).sum_mem fun g _ => hideal g p hp)
