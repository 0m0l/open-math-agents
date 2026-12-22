import OMAStatements.S_mo_149945

open Polynomial OMA.S_mo_149945

theorem OMA.solution : type_of% @OMA.S_mo_149945.main := by
  intro R _ _ _ _ π hπ hπ₂ q f
  let := Fintype.ofFinite (IsLocalRing.ResidueField R)
  have hq : 1 < q := by
    dsimp [q]
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hqpos : 0 < q := Nat.zero_lt_of_lt hq
  have hqsub : 0 < q - 1 := Nat.sub_pos_of_lt hq
  have hqsucc : q - 1 + 1 = q := Nat.sub_add_cancel hq.le
  have hπbar : IsLocalRing.residue R π = 0 := (IsLocalRing.residue_eq_zero_iff π).2 hπ
  have hfmap : f.map (IsLocalRing.residue R) = X ^ q := by
    simp [f, Polynomial.map_pow, hπbar]
  have hdegree_lt : (C π * X).natDegree < (X ^ q : R[X]).natDegree := by
    rw [natDegree_X_pow]
    simpa only [pow_one] using (natDegree_C_mul_X_pow_le π 1).trans_lt hq
  have hfmonic : f.Monic := (monic_X.pow q).add_of_right (degree_lt_degree hdegree_lt)
  have hfdegree : f.natDegree = q := by
    dsimp only [f]
    rw [natDegree_add_eq_right_of_natDegree_lt hdegree_lt, natDegree_X_pow]
  have hiter (n : ℕ) : (iterate f n).Monic ∧ (iterate f n).natDegree = q ^ n ∧
      (iterate f n).map (IsLocalRing.residue R) = X ^ (q ^ n) := by
    induction n with
    | zero => simp [iterate]
    | succ n ih =>
      obtain ⟨hmonic, hdegree, hmap⟩ := ih
      have hdegree_ne : (iterate f n).natDegree ≠ 0 := hdegree ▸ pow_ne_zero n hqpos.ne'
      change (f.comp (iterate f n)).Monic ∧
        (f.comp (iterate f n)).natDegree = q ^ (n + 1) ∧
        (f.comp (iterate f n)).map (IsLocalRing.residue R) = X ^ (q ^ (n + 1))
      refine ⟨hfmonic.comp hmonic hdegree_ne, ?_, ?_⟩
      · rw [natDegree_comp, hfdegree, hdegree, pow_succ']
      · rw [map_comp, hfmap, hmap, pow_comp, X_comp, ← pow_mul, pow_succ]
  have hfzero : f.eval 0 = 0 := by
    simp [f, eval_pow, zero_pow hqpos.ne']
  have hzero (n : ℕ) : (iterate f n).eval 0 = 0 := by
    induction n with
    | zero => simp [iterate]
    | succ n ih => rw [iterate, eval_comp, ih, hfzero]
  refine ⟨?_, hfmap, hiter, ?_⟩
  · dsimp only [f]
    rw [add_sub_cancel_left]
    exact pow_dvd_pow X (by omega)
  intro n
  obtain ⟨hmonic, hdegree, hmap⟩ := hiter n
  let g : R[X] := (iterate f n) ^ (q - 1) + C π
  have hfactor : iterate f (n + 1) = iterate f n * g := by
    change (C π * X + X ^ q).comp (iterate f n) = iterate f n * g
    dsimp only [g]
    rw [add_comp, mul_comp, C_comp, pow_comp, X_comp, mul_add, ← pow_succ', hqsucc]
    rw [mul_comm (iterate f n) (C π), add_comm]
  have hgmonic : g.Monic := hmonic.of_mul_monic_left (hfactor ▸ (hiter (n + 1)).1)
  have hgdegree : g.natDegree = q ^ n * (q - 1) := by
    dsimp only [g]
    rw [natDegree_add_C, natDegree_pow, hdegree, Nat.mul_comm]
  have hgmap : g.map (IsLocalRing.residue R) = X ^ (q ^ n * (q - 1)) := by
    simp [g, Polynomial.map_pow, hmap, hπbar, ← pow_mul]
  have hgeisenstein : g.IsEisensteinAt (IsLocalRing.maximalIdeal R) := by
    constructor
    · rw [hgmonic.leadingCoeff]
      exact Ideal.one_notMem _
    · intro k hk
      apply (IsLocalRing.residue_eq_zero_iff _).1
      rw [← coeff_map, hgmap, coeff_X_pow, if_neg (ne_of_lt (hgdegree ▸ hk))]
    · rw [coeff_zero_eq_eval_zero]
      simpa [g, eval_pow, hzero n, zero_pow hqsub.ne'] using hπ₂
  refine ⟨g, hfactor, hgmonic, hgdegree, hgeisenstein,
    hgeisenstein.irreducible inferInstance hgmonic.isPrimitive ?_⟩
  rw [hgdegree]
  exact Nat.mul_pos (pow_pos hqpos n) hqsub
