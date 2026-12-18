import OMAStatements.S_mo_496110

open OMA.S_mo_496110

theorem OMA.solution : type_of% @OMA.S_mo_496110.main := by
  intro K W Φ X _ _ _ _ _ l S N c T hl0 hlS hl_step hN1 hN_mul hc hT1 hT_mul hT_inter
  have hnorm_mul : ∀ w₁ w₂ : W, l (w₁ * w₂) = l w₁ + l w₂ →
      ∀ f : X → K, normOp N c T (w₁ * w₂) f = normOp N c T w₁ (normOp N c T w₂ f) := by
    intro w₁ w₂ hlen f
    unfold normOp
    rw [hT_mul w₁ w₂ hlen]
    congr 1
    funext χ
    rw [hT_inter w₂ (fun ψ => ∏ α ∈ N w₁, c α ψ) (fun ψ => (∏ α ∈ N w₂, c α ψ) * f ψ) χ]
    congr 1
    funext ψ
    rw [← mul_assoc]
    congr 1
    obtain ⟨hdisj, hunion⟩ := hN_mul w₁ w₂ hlen
    rw [hunion, Finset.prod_union hdisj, mul_comm]
    congr 1
    have hinj : Set.InjOn (fun α : Φ => w₂⁻¹ • α) (N w₁ : Set Φ) :=
      fun _ _ _ _ h => by
        have h' := congrArg (fun x : Φ => w₂ • x) h
        simpa [smul_inv_smul] using h'
    rw [Finset.prod_image hinj]
    apply Finset.prod_congr rfl
    intro α _
    have h1 := hc w₂ (w₂⁻¹ • α) ψ
    rw [smul_inv_smul] at h1
    exact h1.symm
  refine ⟨hnorm_mul, ?_⟩
  intro F hF1 hF_mul hFS w
  have haux : ∀ n : ℕ, ∀ w : W, l w = n → ∀ f : X → K, F w f = normOp N c T w f := by
    intro n
    induction n with
    | zero =>
      intro w hw f
      have hw1 : w = 1 := hl0 w hw
      subst hw1
      rw [hF1 f, normOp, hN1]
      simp [hT1]
    | succ n ih =>
      intro w hw f
      obtain ⟨s, hsS, w', hw_eq, hlen⟩ := hl_step w (by omega)
      have hw' : l w' = n := by omega
      have hlen_add : l (s * w') = l s + l w' := by
        rw [← hw_eq, hlS s hsS, hlen]
      rw [hw_eq, hF_mul s w' hlen_add, hnorm_mul s w' hlen_add,
        ih w' hw' f, hFS s hsS]
  exact haux (l w) w rfl
