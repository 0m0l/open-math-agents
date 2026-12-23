import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R2_H2_R2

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

-- Adapted from the fixed-support argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/proofs/Erdos1052.erdos_1052.R2.H1.R4.H2.R2.H1.R2.H3.lean#L6-L57 (via LTS Wiki)
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H3_R2_H2_R2.H1 := by
  classical
  intro K
  have bounds (k : ℕ) := ((finite_product_level (k + 1) 2).image
    (fun y => ∏ j : Fin k, y j.succ)).bddAbove
  choose B hB using bounds
  refine ⟨(Finset.range (K + 1)).sup B, ?_⟩
  intro s x t hk he
  let e : Fin s.card ≃ ↥s := (Fintype.equivFinOfCardEq (by simp)).symm
  let y : Fin (s.card + 1) → ℕ := Fin.cons t (fun j => x (e j).val)
  have transport (f : ℕ → ℕ) : (∏ j : Fin s.card, f (y j.succ)) = ∏ i ∈ s, f (x i) := by
    simp only [y, Fin.cons_succ]
    rw [e.prod_comp (fun p => f (x p.val))]
    exact Finset.prod_coe_sort s (fun i => f (x i))
  have hprod : (∏ j, (1 + y j)) = 2 * ∏ j, y j := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ (f := y), transport (fun a => 1 + a),
      show (∏ j : Fin s.card, y j.succ) = ∏ i ∈ s, x i from transport id]
    change (1 + t) * _ = 2 * (t * _)
    rw [mul_comm (1 + t), he]
    ac_rfl
  have hp : 0 < ∏ j, y j := by
    have h : 0 < ∏ j, (1 + y j) := Finset.prod_pos (fun _ _ => by omega)
    rw [hprod] at h
    omega
  have hpos (j) : 0 < y j := by
    by_contra! h
    exact hp.ne' (Finset.prod_eq_zero (Finset.mem_univ j) (by omega))
  apply le_trans _ (Finset.le_sup (f := B) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  apply hB s.card
  refine ⟨y, ⟨hpos, ?_⟩, transport id⟩
  calc
    _ = ∏ j, ((1 + (y j : ℚ)) / y j) := by
      apply Finset.prod_congr rfl
      intro j _
      have h : (y j : ℚ) ≠ 0 := by exact_mod_cast (hpos j).ne'
      field_simp
      ring
    _ = 2 := by
      rw [Finset.prod_div_distrib, div_eq_iff]
      · exact_mod_cast hprod
      · exact_mod_cast hp.ne'
