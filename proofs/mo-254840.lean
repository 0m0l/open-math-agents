import OMAStatements.S_mo_254840

open scoped InnerProductSpace

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254840.main) := by
  rintro ⟨n, hn, S, hpm, horth, hcard⟩
  let v : S → EuclideanSpace ℝ (Fin n) := fun a => WithLp.toLp 2 (fun i => (a.val i : ℝ))
  have hi (a b : S) : ⟪v a, v b⟫_ℝ = ((∑ i, a.val i * b.val i : ℤ) : ℝ) := by
    simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    push_cast
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hz (a : S) : v a ≠ 0 := by
    intro e
    let i : Fin n := ⟨0, hn⟩
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin n) => WithLp.ofLp z i) e
    rcases hpm a a.property i with hp | hp <;> norm_num [v, hp] at h
  have ho : Pairwise fun a b : S => ⟪v a, v b⟫_ℝ = 0 := by
    intro a b hab
    simp [hi, horth a a.property b b.property (fun e => hab (Subtype.ext e))]
  have := (linearIndependent_of_ne_zero_of_inner_eq_zero hz ho).fintype_card_le_finrank
  rw [finrank_euclideanSpace_fin, Fintype.card_coe] at this
  omega
