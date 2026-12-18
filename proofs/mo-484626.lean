import OMAStatements.S_mo_484626
open OMA.S_mo_484626 Set

theorem OMA.solution : type_of% @OMA.S_mo_484626.main := by
  intro x hx _ α hα ⟨C,hC,hinf⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (2*C)
  let I := Set.Icc (0:ℤ) (N:ℤ)
  let J := Set.Icc (0:ℕ) N
  apply hinf
  apply (((Set.finite_Icc (0:ℤ) N).prod (Set.finite_Icc (0:ℕ) N)).image
    (fun p : ℤ × ℕ => (p.1:ℚ)/p.2)).subset
  rintro q ⟨hq,hbound⟩
  have hs : sSup {n | common x q n} ≤ q.den := by
    apply csSup_le'
    rintro n ⟨_,a,ha,b,hb,hgap,_,hqmem⟩
    by_contra! h
    exact (hgap q ⟨hq.1.le,hq.2.le,h.le⟩) hqmem
  have hd : (1:ℝ) ≤ q.den := by exact_mod_cast q.pos
  have hdpos : (0:ℝ) < q.den := by linarith
  have hslow : (1:ℝ)/((q.den:ℝ)+1) ≤ fareyDist x q := by
    unfold fareyDist
    gcongr
  have hpow : (q.den:ℝ)^2 ≤ (q.den:ℝ)^α := by
    rw [← Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_le hd; norm_num; linarith
  have hsq : (q.den:ℝ)^2 ≤ C*((q.den:ℝ)+1) := by
    have h' := (div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hdpos α)).mp (hslow.trans hbound)
    nlinarith
  have hdN : q.den ≤ N := by
    have h' : (q.den:ℝ) ≤ 2*C := by
      by_contra! h
      nlinarith [mul_pos hdpos (sub_pos.mpr h),mul_nonneg hC.le (sub_nonneg.mpr hd)]
    exact_mod_cast (h'.trans hN.le)
  have hden : (0:ℚ) < q.den := by exact_mod_cast q.pos
  have hnum : q.num ≤ (q.den:ℤ) := by
    have h' := hq.2
    rw [← q.num_div_den] at h'
    have hlt := (div_lt_iff₀ hden).mp h'
    exact_mod_cast (show (q.num:ℚ) ≤ q.den by linarith)
  exact ⟨(q.num,q.den),⟨⟨(Rat.num_pos.mpr hq.1).le,by exact hnum.trans (by exact_mod_cast hdN)⟩,
    ⟨Nat.zero_le _,hdN⟩⟩,q.num_div_den⟩

