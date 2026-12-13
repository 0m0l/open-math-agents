import OMAStatements.S_arxiv_2209_04597

namespace OMA.P_arxiv_2209_04597

private lemma sum_prod_eq_zero :
    ∀ (C : Finset ℕ), C.Nonempty → ∀ (d : ℕ), (∀ c ∈ C, 0 < c) →
      (C : Set ℕ).Pairwise Nat.Coprime → (∀ c ∈ C, c ∣ d) →
      ∑ j ∈ Finset.range d, ∏ c ∈ C, (if c ∣ j then (c : ℤ) - 1 else -1) = 0 := by
  intro C
  induction C using Finset.induction with
  | empty =>
    intro hne
    exact absurd hne Finset.not_nonempty_empty
  | @insert a s has ih =>
    intro _ d hpos hcop hdvd
    have ha_pos : 0 < a := hpos a (Finset.mem_insert_self a s)
    have ha_dvd : a ∣ d := hdvd a (Finset.mem_insert_self a s)
    have hsplit : ∀ j : ℕ,
        (∏ c ∈ insert a s, (if c ∣ j then (c : ℤ) - 1 else -1)) =
        (if a ∣ j then (a : ℤ) * ∏ c ∈ s, (if c ∣ j then (c : ℤ) - 1 else -1) else 0) -
          ∏ c ∈ s, (if c ∣ j then (c : ℤ) - 1 else -1) := by
      intro j
      rw [Finset.prod_insert has]
      by_cases h : a ∣ j <;> simp [h, sub_mul]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hS1 :
        (∑ j ∈ Finset.range d,
          if a ∣ j then (a : ℤ) * ∏ c ∈ s, (if c ∣ j then (c : ℤ) - 1 else -1) else 0) =
        (a : ℤ) * ∑ k ∈ Finset.range (d / a),
          ∏ c ∈ s, (if c ∣ k then (c : ℤ) - 1 else -1) := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => a * k) ?_ ?_ ?_ ?_ |>.symm
      · intro k hk
        rw [Finset.mem_filter, Finset.mem_range]
        rw [Finset.mem_range] at hk
        refine ⟨?_, dvd_mul_right a k⟩
        calc a * k < a * (d / a) := Nat.mul_lt_mul_of_pos_left hk ha_pos
          _ = d := Nat.mul_div_cancel' ha_dvd
      · intro k₁ _ k₂ _ h
        exact Nat.mul_left_cancel ha_pos h
      · intro j hj
        rw [Finset.mem_filter, Finset.mem_range] at hj
        rcases hj.2 with ⟨k, rfl⟩
        refine ⟨k, Finset.mem_range.mpr ?_, rfl⟩
        apply Nat.lt_of_mul_lt_mul_left (a := a)
        calc a * k < d := hj.1
          _ = a * (d / a) := (Nat.mul_div_cancel' ha_dvd).symm
      · intro k _
        congr 1
        refine Finset.prod_congr rfl ?_
        intro c hcs
        have hne : c ≠ a := fun h => has (h ▸ hcs)
        have hca : Nat.Coprime c a :=
          hcop (Finset.mem_insert_of_mem hcs) (Finset.mem_insert_self a s) hne
        simp [hca.dvd_mul_left]
    rw [hS1]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp only [Finset.prod_empty, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hmul : (a : ℤ) * (d / a : ℕ) = (d : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' ha_dvd
      linarith
    · have hs_pos : ∀ c ∈ s, 0 < c := fun c hc => hpos c (Finset.mem_insert_of_mem hc)
      have hs_cop : (s : Set ℕ).Pairwise Nat.Coprime :=
        hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
      have hs_dvd : ∀ c ∈ s, c ∣ d := fun c hc => hdvd c (Finset.mem_insert_of_mem hc)
      have hs_dvd' : ∀ c ∈ s, c ∣ d / a := by
        intro c hc
        have hcd : c ∣ a * (d / a) := by
          rw [Nat.mul_div_cancel' ha_dvd]
          exact hs_dvd c hc
        have hne : c ≠ a := fun h => has (h ▸ hc)
        have hca : Nat.Coprime c a :=
          hcop (Finset.mem_insert_of_mem hc) (Finset.mem_insert_self a s) hne
        exact hca.dvd_of_dvd_mul_left hcd
      rw [ih hs d hs_pos hs_cop hs_dvd, ih hs (d / a) hs_pos hs_cop hs_dvd']
      simp

end OMA.P_arxiv_2209_04597

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_04597.main := by
  intro C d hne hpos hcop _ hdvd
  exact OMA.P_arxiv_2209_04597.sum_prod_eq_zero C hne d hpos hcop hdvd
