import OMAStatements.S_mo_286703

open OMA.S_mo_286703

private abbrev H : Type := lp (fun _ : ℕ => ℝ) 2

private noncomputable def qSurj : ℕ → ℚ :=
  Classical.choose (exists_surjective_nat ℚ)

private lemma qSurj_surj : Function.Surjective qSurj :=
  Classical.choose_spec (exists_surjective_nat ℚ)

private noncomputable def qInIoc (n : ℕ) : ℝ :=
  if (1 : ℚ) < qSurj n ∧ qSurj n ≤ 2 then (qSurj n : ℝ) else 2

private lemma qInIoc_mem (n : ℕ) : qInIoc n ∈ Set.Ioc 1 2 := by
  unfold qInIoc
  split_ifs with h
  · exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · exact ⟨by norm_num, le_rfl⟩

private lemma qInIoc_ne_sqrt_two (n : ℕ) : qInIoc n ≠ Real.sqrt 2 := by
  unfold qInIoc
  split_ifs with h
  · exact (irrational_sqrt_two.ne_rat (qSurj n)).symm
  · intro heq
    have hsq : (2 : ℝ) ^ 2 = (Real.sqrt 2) ^ 2 := congrArg (· ^ 2) heq
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    norm_num at hsq

private lemma qInIoc_dense : ∀ a ∈ Set.Ioc (1 : ℝ) 2, a ∈ closure (Set.range qInIoc) := by
  intro a ha
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hl : max (1 : ℝ) (a - ε) < a := max_lt ha.1 (by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hl
  obtain ⟨k, hk⟩ := qSurj_surj q
  have h1 : (1 : ℚ) < q := by
    have : (1 : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq1
    exact_mod_cast this
  have h2 : q ≤ (2 : ℚ) := by
    have : (q : ℝ) ≤ 2 := le_trans hq2.le ha.2
    exact_mod_cast this
  refine ⟨qInIoc k, ⟨k, rfl⟩, ?_⟩
  have hval : qInIoc k = (q : ℝ) := by
    simp [qInIoc, hk, h1, h2]
  rw [hval, Real.dist_eq, abs_of_pos (sub_pos.mpr hq2)]
  have h3 : a - ε < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
  linarith

private noncomputable def pX (n : ℕ) : ℝ :=
  if n % 2 = 0 then 2 else qInIoc (n / 2)

private noncomputable def pY : ℕ → ℝ
  | 0 => Real.sqrt 2
  | 1 => Real.sqrt 2
  | 2 => Real.sqrt 2
  | m + 3 => pX m

private lemma pX_mem (n : ℕ) : pX n ∈ Set.Ioc 1 2 := by
  unfold pX
  split_ifs
  · exact ⟨by norm_num, le_rfl⟩
  · exact qInIoc_mem (n / 2)

private lemma pY_mem (n : ℕ) : pY n ∈ Set.Ioc 1 2 := by
  match n with
  | 0 | 1 | 2 =>
    change Real.sqrt 2 ∈ Set.Ioc 1 2
    refine ⟨?_, ?_⟩
    · rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    · rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_le_sqrt (by norm_num)
  | m + 3 => exact pX_mem m

private lemma pX_ne_sqrt_two (n : ℕ) : pX n ≠ Real.sqrt 2 := by
  unfold pX
  split_ifs
  · intro heq
    have hsq : (2 : ℝ) ^ 2 = (Real.sqrt 2) ^ 2 := congrArg (· ^ 2) heq
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    norm_num at hsq
  · exact qInIoc_ne_sqrt_two (n / 2)

private lemma pX_dense : ∀ a ∈ Set.Ioc (1 : ℝ) 2, a ∈ closure (Set.range pX) := by
  intro a ha
  apply closure_mono _ (qInIoc_dense a ha)
  rintro _ ⟨k, rfl⟩
  refine ⟨2 * k + 1, ?_⟩
  simp only [pX, show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte]
  congr 1
  omega

private lemma pY_dense : ∀ a ∈ Set.Ioc (1 : ℝ) 2, a ∈ closure (Set.range pY) := by
  intro a ha
  apply closure_mono _ (pX_dense a ha)
  rintro _ ⟨k, rfl⟩
  exact ⟨k + 3, rfl⟩

private noncomputable def coordAux (offset : ℕ) : H →ₗ[ℝ] (ℕ → Fin 2 → ℝ) where
  toFun x n i :=
    if offset ≤ n ∧ (n - offset) % 2 = 0 ∧ i = 0 then x ((n - offset) / 2) else 0
  map_add' x y := by
    funext n i
    simp only [Pi.add_apply, lp.coeFn_add]
    split_ifs <;> simp
  map_smul' r x := by
    funext n i
    simp only [Pi.smul_apply, lp.coeFn_smul, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

private lemma coordAux_injective (offset : ℕ) : Function.Injective (coordAux offset) := by
  intro x y hxy
  ext k
  have h := congrFun (congrFun hxy (2 * k + offset)) 0
  simp [coordAux] at h
  exact h

private lemma compNorm_zero (a : ℝ) (ha : 0 < a) : (compNorm a (fun _ : Fin 2 => (0 : ℝ))) ^ 2 = 0 := by
  unfold compNorm
  simp [Real.zero_rpow (ne_of_gt ha), Real.zero_rpow (inv_ne_zero (ne_of_gt ha))]

private lemma compNorm_two_e0 (t : ℝ) :
    (compNorm 2 (fun i : Fin 2 => if i = 0 then t else 0)) ^ 2 = t ^ 2 := by
  unfold compNorm
  rw [Fin.sum_univ_two]
  simp only [↓reduceIte, Fin.isValue, one_ne_zero, abs_zero]
  rw [Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), add_zero]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

private lemma lp_norm_sq (x : H) : ‖x‖ ^ 2 = ∑' k, (x k) ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) x
  simp only [ENNReal.toReal_ofNat] at h
  have hl : ‖x‖ ^ (2 : ℝ) = ‖x‖ ^ 2 := by
    simpa using Real.rpow_natCast ‖x‖ 2
  rw [← hl, h]
  congr 1
  ext k
  have hr : ‖x k‖ ^ (2 : ℝ) = ‖x k‖ ^ 2 := by
    simpa using Real.rpow_natCast ‖x k‖ 2
  rw [hr, Real.norm_eq_abs, sq_abs]

private lemma norm_formula_aux (offset : ℕ) (p : ℕ → ℝ)
    (hp_pos : ∀ n, 0 < p n)
    (hp_even : ∀ k, p (2 * k + offset) = 2)
    (x : H) :
    ‖x‖ ^ 2 = ∑' n, (compNorm (p n) (coordAux offset x n)) ^ 2 := by
  rw [lp_norm_sq x]
  let f : ℕ → ℕ := fun k => 2 * k + offset
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp [f] at hab
    omega
  have hsupp : Function.support (fun n => (compNorm (p n) (coordAux offset x n)) ^ 2) ⊆
      Set.range f := by
    intro n hn
    by_contra hnot
    apply hn
    have hzero : coordAux offset x n = fun _ : Fin 2 => (0 : ℝ) := by
      funext i
      unfold coordAux
      dsimp
      split_ifs with hcond
      · exfalso
        apply hnot
        refine ⟨(n - offset) / 2, ?_⟩
        dsimp [f]
        omega
      · rfl
    dsimp only
    rw [hzero, compNorm_zero (p n) (hp_pos n)]
  have htsum := hf_inj.tsum_eq hsupp
  rw [← htsum]
  congr 1
  ext k
  have hval : coordAux offset x (f k) = fun i : Fin 2 => if i = 0 then x k else 0 := by
    funext i
    simp [coordAux, f]
  rw [hval, hp_even k, compNorm_two_e0 (x k)]

private noncomputable def Xs : LpSumData H where
  p := pX
  coord := coordAux 0
  coord_injective := coordAux_injective 0
  p_mem := pX_mem
  p_dense := pX_dense
  norm_formula := norm_formula_aux 0 pX (fun n => lt_trans zero_lt_one (pX_mem n).1) (by
    intro k
    simp [pX])

private noncomputable def Ys : LpSumData H where
  p := pY
  coord := coordAux 3
  coord_injective := coordAux_injective 3
  p_mem := pY_mem
  p_dense := pY_dense
  norm_formula := norm_formula_aux 3 pY (fun n => lt_trans zero_lt_one (pY_mem n).1) (by
    intro k
    change pX (2 * k) = 2
    simp [pX])

private lemma not_finiteDimensional_H : ¬ FiniteDimensional ℝ H := by
  intro hfin
  let v : ℕ → H := fun n => lp.single 2 n (1 : ℝ)
  have hli : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro s g hg m hm
    have heval := congrArg (fun f : H => f m) hg
    simp only [lp.coeFn_zero, Pi.zero_apply, lp.coeFn_sum, Finset.sum_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, v] at heval
    have : ∑ n ∈ s, g n * lp.single (E := fun _ : ℕ => ℝ) 2 n (1 : ℝ) m = g m := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro n _ hnm
        simp [lp.single_apply, hnm]
      · intro hnm
        exact (hnm hm).elim
    rwa [this] at heval
  have hli' : LinearIndependent ℝ (fun i : Fin (Module.finrank ℝ H + 1) => v i.val) :=
    hli.comp Fin.val Fin.val_injective
  have hle := hli'.fintype_card_le_finrank
  simp at hle

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286703.main) := by
  intro hmain
  let D : BMAlgData H H :=
    { infiniteX := not_finiteDimensional_H
      infiniteY := not_finiteDimensional_H
      Xs := Xs
      Ys := Ys
      mult := ⟨Real.sqrt 2, pY_mem 0,
        ⟨0, 1, 2, by decide, by decide, by decide, rfl, rfl, rfl⟩,
        fun i _ _ hi _ _ => (pX_ne_sqrt_two i hi).elim⟩ }
  exact (hmain D).2 ⟨LinearIsometryEquiv.refl ℝ H⟩
