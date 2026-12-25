import OMAStatements.S_mo_120916

open OMA.S_mo_120916

private theorem rank_strict (k : ℕ) : 2 * (k + 3) < 2 ^ (k + 3) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ]
    omega

private theorem rank_bound (r : ℕ) :
    2 * r ≤ 2 ^ r ∧ (2 * r = 2 ^ r ↔ r = 1 ∨ r = 2) := by
  rcases r with _ | _ | _ | k
  · decide
  · decide
  · decide
  · have h := rank_strict k
    change 2 * (k + 3) < 2 ^ (k + 3) at h
    change 2 * (k + 3) ≤ 2 ^ (k + 3) ∧
      (2 * (k + 3) = 2 ^ (k + 3) ↔ k + 3 = 1 ∨ k + 3 = 2)
    omega

theorem OMA.solution : type_of% @OMA.S_mo_120916.main := by
  refine ⟨rank_bound, ?_, ?_, ?_, ?_⟩
  · intro n r s B hn hrs hav
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hp (i : Fin n) : 2 * (r i : ℝ) ≤ (s i : ℝ) := by
      exact_mod_cast (rank_bound (r i)).1.trans (hrs i)
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hp i)
    rw [← Finset.mul_sum] at hs
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    rw [div_mul_eq_mul_div, mul_comm]
    exact (div_le_div_of_nonneg_right hs hn'.le).trans hav
  · intro r T _ S _ h
    obtain ⟨ι, hι⟩ := h
    let H := (nsmulAddMonoidHom (α := (Fin r → ℤ) × T) 2).range
    let f (x : Fin r → ZMod 2) : ((Fin r → ℤ) × T) ⧸ H :=
      QuotientAddGroup.mk ((fun i => (x i).val), 0)
    have hf : Function.Injective f := by
      intro x y hxy
      have hm := QuotientAddGroup.eq_iff_sub_mem.mp hxy
      change _ ∈ (nsmulAddMonoidHom (α := (Fin r → ℤ) × T) 2).range at hm
      obtain ⟨z, hz⟩ := hm
      funext i
      have hz' := congrArg (fun p : (Fin r → ℤ) × T => p.1 i) hz
      change 2 * z.1 i = ((x i).val : ℤ) - ((y i).val : ℤ) at hz'
      have hx : (x i).val < 2 := (x i).val_lt
      have hy : (y i).val < 2 := (y i).val_lt
      apply ZMod.val_injective 2
      omega
    have hc := Fintype.card_le_of_injective (ι ∘ f) (hι.comp hf)
    simpa [Fintype.card_fun, ZMod.card] using hc
  · intro K V _ _ _ _ _ _ _ _
    exact ⟨Module.finrank K V, (Module.finrank_mul_finrank ℚ K V).symm⟩
  · norm_num
