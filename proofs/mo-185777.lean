import OMAStatements.S_mo_185777

-- Coordinates are the balanced sign functions on a set of 2n labels.
theorem OMA.solution : type_of% @OMA.S_mo_185777.main := by
  classical
  intro C hC c hc
  obtain ⟨n, hn⟩ := exists_nat_gt (max (C / c) 0)
  have hnR : (0 : ℝ) < n := (le_max_right _ _).trans_lt hn
  have hnN : 0 < n := Nat.cast_pos.mp hnR
  have decay : C * Real.exp (-c * n) < 1 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    have h := (div_lt_iff₀ hc).mp ((le_max_left _ _).trans_lt hn)
    nlinarith [Real.add_one_le_exp (c * n)]
  let S := Fin (2 * n)
  let A := {t : Finset S // t.card = n}
  let f : S → A → ℝ := fun s a => if s ∈ a.val then 1 else -1
  let : Nonempty S := ⟨⟨0, by omega⟩⟩
  have bounded (s : S) : ‖f s‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro a
    by_cases h : s ∈ a.val <;> simp [f, h]
  have centered : ∑ s : S, f s = 0 := by
    ext a
    simp only [Finset.sum_apply, Pi.zero_apply, f]
    rw [Finset.sum_ite]
    have out : Finset.univ.filter (fun s : S => s ∉ a.val) = a.valᶜ := by ext; simp
    simp [out, Finset.card_compl, a.property, S, two_mul]
  refine ⟨n, hnN, A → ℝ, inferInstance, inferInstance, inferInstance, S, inferInstance,
    inferInstance, f, bounded, centered, fun i ω => bounded (ω i), ?_, ?_⟩
  · intro i
    trans ∑ p : S × ({j : Fin n // j ≠ i} → S), f p.1
    · exact Fintype.sum_equiv (Equiv.piSplitAt i (fun _ : Fin n => S)) _ _ fun _ => rfl
    · rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, ← Finset.smul_sum, centered, smul_zero]
  · -- An n-subset contains the range of every sample, even with repeated labels.
    have full (ω : Fin n → S) : 1 ≤ ‖(n : ℝ)⁻¹ • ∑ i, f (ω i)‖ := by
      have hsize : (Finset.univ.image ω).card ≤ n := by
        simpa using (Finset.card_image_le (s := Finset.univ) (f := ω))
      obtain ⟨t, ht, hcard⟩ := Finset.exists_superset_card_eq hsize (by simp [S]; omega)
      let a : A := ⟨t, hcard⟩
      have hit (i : Fin n) : ω i ∈ t := ht (Finset.mem_image_of_mem ω (Finset.mem_univ i))
      have one : (((n : ℝ)⁻¹ • ∑ i, f (ω i)) a) = 1 := by
        simp [Pi.smul_apply, Finset.sum_apply, f, a, hit, hnR.ne']
      simpa only [one, norm_one] using norm_le_pi_norm ((n : ℝ)⁻¹ • ∑ i, f (ω i)) a
    rw [Finset.filter_eq_self.mpr (fun ω _ => full ω), Finset.card_univ, div_self]
    · exact decay
    · exact_mod_cast Fintype.card_ne_zero
