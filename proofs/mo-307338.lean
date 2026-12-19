import OMAStatements.S_mo_307338

open OMA.S_mo_307338

theorem OMA.solution : type_of% @OMA.S_mo_307338.main := by
  intro n a ha r hr hr1 hp
  have htop : 1 ≤ 1 / a (Fin.last (n + 2)) := by
    apply (le_div_iff₀ (ha _).1).2
    linarith [(ha (Fin.last (n + 2))).2]
  have hbzero : base n 0 := by
    simp [base]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [clipped]
  · intro x
    constructor
    · intro h
      exact h.1
    · intro h
      have hs : 0 ≤ ∑ i, x i / a i.castSucc :=
        Finset.sum_nonneg fun i _ => div_nonneg (h.1 i).1 (ha _).1.le
      exact ⟨h, by norm_num, le_rfl, by linarith⟩
  · simp [clipped]
  · exact ⟨hbzero, by norm_num, le_rfl, by simpa using htop⟩
  all_goals
    let z : Fin (n + 3) → ℝ := fun i => (r / a i)^2
    let c : ℝ := (r ^ (n + 2))^2
    have hz (i : Fin (n + 3)) : 0 < z i := pow_pos (div_pos hr (ha i).1) _
    have hc : 0 < c := pow_pos (pow_pos hr _) _
    have hprod : ∏ i, z i = 1 := by
      dsimp [z]
      rw [Finset.prod_pow, Finset.prod_div_distrib, hp]
      simp [hr.ne']
    have hlog : ∑ i, Real.log (z i) = 0 := by
      rw [← Real.log_prod (fun i _ => (hz i).ne'), hprod, Real.log_one]
    have hnonneg (i : Fin (n + 3)) : 0 ≤ z i - 1 - Real.log (z i) := by
      linarith [Real.log_le_sub_one_of_pos (hz i)]
    have hsum : (∑ i : Fin (n + 3), (1 : ℝ)) ≤ ∑ i, z i := by
      have h := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hnonneg i)
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hlog] at h
      linarith
    have harea : areaSq a = c * ∑ i, z i := by
      unfold areaSq
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have he := Finset.prod_erase_mul Finset.univ a hi
      rw [hp] at he
      have hv : (∏ j ∈ Finset.univ.erase i, a j) = r ^ (n + 2) * (r / a i) := by
        calc
          (∏ j ∈ Finset.univ.erase i, a j) = r ^ (n + 3) / a i :=
            (eq_div_iff (ha i).1.ne').2 he
          _ = _ := by rw [show n + 3 = (n + 2) + 1 by omega, pow_succ]; ring
      rw [hv]
      dsimp [c, z]
      ring
    have hconst : areaSq (fun _ : Fin (n + 3) => r) =
        c * ∑ _ : Fin (n + 3), (1 : ℝ) := by
      unfold areaSq
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp [c, Finset.card_erase_of_mem hi]
  · rw [hconst, harea]
    exact mul_le_mul_of_nonneg_left hsum hc.le
  · rw [hconst, harea]
    constructor
    · intro h
      have hs := (mul_left_cancel₀ hc.ne' h)
      have hzero : ∑ i, (z i - 1 - Real.log (z i)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hlog, ← hs]
        ring
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp hzero i (Finset.mem_univ i)
      have he : z i = 1 := by
        by_contra hne
        linarith [Real.log_lt_sub_one_of_pos (hz i) hne]
      have hpos : 0 < r / a i := div_pos hr (ha i).1
      have hrat : r / a i = 1 := by
        change (r / a i)^2 = 1 at he
        nlinarith [mul_pos hpos (show 0 < r / a i + 1 by positivity)]
      have hh := (div_eq_iff (ha i).1.ne').1 hrat
      linarith
    · intro h
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      simp [z, h i, hr.ne']
