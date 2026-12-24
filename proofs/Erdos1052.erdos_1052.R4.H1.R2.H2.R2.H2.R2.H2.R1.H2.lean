import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R2_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/Erdos1052.erdos_1052.R2.H2.R6.H2.R2.lean#L63-L85 (via LTS Wiki)
private lemma finite_product_level (n : ℕ) (t : ℚ) :
    {x : Fin n → ℕ | (∀ i, 0 < x i) ∧ (∏ i, (1 + 1 / (x i : ℚ))) = t}.Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro x hx y hy hne hle
  obtain ⟨hxpos, hxprod⟩ := hx
  obtain ⟨_, hyprod⟩ := hy
  have hstrict : ∃ i, x i < y i := by
    by_contra! h
    exact hne (le_antisymm hle h)
  obtain ⟨j, hj⟩ := hstrict
  have hlt : (∏ i, (1 + 1 / (y i : ℚ))) < ∏ i, (1 + 1 / (x i : ℚ)) := by
    apply Finset.prod_lt_prod
    · intro i hi
      positivity
    · intro i hi
      have hpos : 0 < (x i : ℚ) := by exact_mod_cast hxpos i
      have hxy : (x i : ℚ) ≤ (y i : ℚ) := by exact_mod_cast hle i
      linarith [one_div_le_one_div_of_le hpos hxy]
    · have hpos : 0 < (x j : ℚ) := by exact_mod_cast hxpos j
      have hxy : (x j : ℚ) < (y j : ℚ) := by exact_mod_cast hj
      exact ⟨j, Finset.mem_univ _, by linarith [one_div_lt_one_div_of_lt hpos hxy]⟩
  rw [hxprod, hyprod] at hlt
  exact lt_irrefl _ hlt
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R2_H2_R2_H2_R1.H2 := by
  classical
  intro K
  have bounds (k : ℕ) := ((finite_product_level k 2).image
    (fun y => Finset.univ.sup y)).bddAbove
  choose B hB using bounds
  refine ⟨(Finset.range (K + 1)).sup B, ?_⟩
  intro S q hk hq he p hp
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (by simp)).symm
  let y : Fin S.card → ℕ := fun j => q (e j).val
  have hy (j) : 0 < y j := hq _ (e j).property
  have transport (f : ℕ → ℕ) : (∏ j, f (y j)) = ∏ i ∈ S, f (q i) := by
    unfold y
    rw [e.prod_comp (fun i => f (q i.val))]
    exact Finset.prod_coe_sort S (fun i => f (q i))
  have he' : (∏ j, (1 + y j)) = 2 * ∏ j, y j := by
    rw [transport (fun a => 1 + a), show (∏ j, y j) = ∏ i ∈ S, q i from transport id]
    exact he
  obtain ⟨j, hj⟩ := e.surjective ⟨p, hp⟩
  have hj' : y j = q p := by simp [y, hj]
  rw [← hj']
  apply le_trans (Finset.le_sup (f := y) (Finset.mem_univ j))
  apply le_trans _ (Finset.le_sup (f := B) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  apply hB S.card
  refine ⟨y, ⟨hy, ?_⟩, rfl⟩
  calc
    _ = ∏ i, ((1 + (y i : ℚ)) / y i) := by
      apply Finset.prod_congr rfl
      intro i _
      have h : (y i : ℚ) ≠ 0 := by exact_mod_cast (hy i).ne'
      field_simp
      ring
    _ = 2 := by
      rw [Finset.prod_div_distrib, div_eq_iff]
      · exact_mod_cast he'
      · exact_mod_cast (Finset.prod_pos (s := Finset.univ) (f := y) (fun i _ => hy i)).ne'
