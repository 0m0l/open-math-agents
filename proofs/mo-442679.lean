import OMAStatements.S_mo_442679

namespace Counter442679

open Matrix OMA.S_mo_442679
open scoped Matrix.Norms.L2Operator Kronecker BigOperators BoundedContinuousFunction

private abbrev X := ℕ →ᵇ ℂ
private abbrev Y := X →L[ℂ] ℂ

private noncomputable def pairing (k : ℕ) :
    X →L[ℂ] Y →L[ℂ] ContinuousMultilinearMap ℂ (fun _ : Fin k => ℂ) ℂ :=
  ((ContinuousLinearMap.compL ℂ Y ℂ _)
    (ContinuousMultilinearMap.piFieldEquiv ℂ (Fin k) ℂ).toContinuousLinearMap).comp
    (ContinuousLinearMap.apply ℂ ℂ)

private lemma pairing_apply (k : ℕ) (x : X) (y : Y) (z : Fin k → ℂ) :
    pairing k x y z = (∏ j, z j) * y x := by
  rfl

private lemma had2 : (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℂ).IsHadamard := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [Unitary.mem_iff]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private lemma largeHad (k : ℕ) : ∃ H : Matrix (Fin (2^(k+1))) (Fin (2^(k+1))) ℂ,
    H.IsHadamard := by
  induction k with
  | zero => exact ⟨_, had2⟩
  | succ k ih =>
    obtain ⟨H, hH⟩ := ih
    let e : Fin (2^(k+1)) × Fin 2 ≃ Fin (2^(k+1+1)) :=
      finProdFinEquiv.trans (finCongr (pow_succ _ _).symm)
    exact ⟨_, (hH.kronecker had2).reindex e e⟩

private lemma rightDiagonal {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : OperatorNorms E) {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (a : Matrix I I ℂ) (y : I → E) (hy : ∀ j, ‖y j‖ ≤ 1) :
    v.size (of fun i j => a i j • y j) ≤ ‖a‖ := by
  have h := v.sandwich a (diagonal y) (1 : Matrix I I ℂ)
  have e : (of fun i j => ∑ u, ∑ t, (a i u * (1 : Matrix I I ℂ) t j) • diagonal y u t)
      = of fun i j => a i j • y j := by
    ext i j
    simp [Matrix.one_apply, diagonal_apply, mul_ite, ite_smul, smul_ite]
  rw [e, norm_one, mul_one] at h
  exact h.trans (by simpa using mul_le_mul_of_nonneg_left (v.diagonalBound y 1 zero_le_one hy) (norm_nonneg a))

private lemma ones_norm {n : ℕ} [NeZero n] :
    ‖(of fun _ _ : Fin n => (1 : ℂ))‖ = n := by
  let a : Matrix (Fin n) (Fin n) ℂ := of fun _ _ => 1
  have hm : aᴴ * a = (n : ℂ) • a := by
    ext i j
    simp [a, Matrix.mul_apply]
  have h := Matrix.l2_opNorm_conjTranspose_mul_self a
  rw [hm, norm_smul] at h
  have hn : ‖a‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro hz
    have he := congrFun (congrFun hz (0 : Fin n)) (0 : Fin n)
    simp [a] at he
  simp only [Complex.norm_natCast] at h
  exact (mul_right_cancel₀ hn h).symm

private lemma had_norm {n : ℕ} [NeZero n] {a : Matrix (Fin n) (Fin n) ℂ} (h : a.IsHadamard) :
    ‖a‖ * ‖a‖ = n := by
  rw [← Matrix.l2_opNorm_conjTranspose_mul_self, h.conjTranspose_mul, norm_smul, norm_one, mul_one]
  simp

private lemma conj_norm_one {z : ℂ} (hz : z ∈ unitary ℂ) : ‖star z‖ = 1 := by
  have h := congrArg norm (Unitary.mem_iff.mp hz).1
  simp only [norm_mul, norm_star, norm_one] at h
  rw [norm_star]
  nlinarith [norm_nonneg z]

private noncomputable def row {n : ℕ} (a : Matrix (Fin n) (Fin n) ℂ) (ha : a.IsHadamard)
    (i : Fin n) : X :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun j => if h : j < n then star (a i ⟨j,h⟩) else 0) 1
    (fun j => by split <;> first | exact (conj_norm_one (ha.apply_mem _ _)).le | simp)

private lemma row_le {n : ℕ} (a : Matrix (Fin n) (Fin n) ℂ) (ha : a.IsHadamard) (i : Fin n) :
    ‖row a ha i‖ ≤ 1 := by
  apply (BoundedContinuousFunction.norm_le zero_le_one).mpr
  intro j
  simp only [row, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
  split <;> first | exact (conj_norm_one (ha.apply_mem _ _)).le | simp

private noncomputable def col (j : ℕ) : Y := BoundedContinuousFunction.evalCLM ℂ j

private lemma col_le (j : ℕ) : ‖col j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa [col] using f.norm_coe_le_norm j

private lemma const_path {I : Type} {k : ℕ} {h : Fin (k+1) → I} {r : I}
    (h0 : h 0 = r) (hs : ∀ j : Fin k, h j.castSucc = h j.succ) : h = fun _ => r := by
  funext j
  induction j using Fin.induction with
  | zero => exact h0
  | succ i ih => exact (hs i).symm.trans ih

private lemma amp_entry {k n : ℕ} (a : Matrix (Fin n) (Fin n) ℂ) (ha : a.IsHadamard)
    (r c : Fin n) :
    (∑ h : Fin (k+1) → Fin n, pairing k (diagonal (row a ha) r (h 0))
      (a (h (Fin.last k)) c • col c) (fun j => (1 : Matrix (Fin n) (Fin n) ℂ) (h j.castSucc) (h j.succ))) = 1 := by
  classical
  rw [Finset.sum_eq_single (fun _ => r)]
  · simp only [diagonal_apply_eq, pairing_apply, Matrix.one_apply_eq, Finset.prod_const_one, one_mul,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    have hu := (Unitary.mem_iff.mp (ha.apply_mem r c)).2
    simpa [col, row] using hu
  · intro h _ hne
    by_cases h0 : h 0 = r
    · have hh : ∃ j : Fin k, h j.castSucc ≠ h j.succ := by
        by_contra! hn
        exact hne (const_path h0 hn)
      obtain ⟨j,hj⟩ := hh
      rw [pairing_apply, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Matrix.one_apply, hj]), zero_mul]
    · simp [diagonal_apply, Ne.symm h0, h0, pairing_apply]
  · simp

private lemma fails (k : ℕ) (mode : Bool) : ¬ Automatic k mode := by
  intro ht
  obtain ⟨u,v,w,q,_,_,_,_,C,hC,hbound⟩ := ht X Y ℂ (fun _ => ℂ) (pairing k)
  obtain ⟨m, hm⟩ := exists_nat_gt (C^2)
  let n := 2^(m+1)
  have hn : 0 < n := pow_pos (by decide) _
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨a, ha⟩ := largeHad m
  change Matrix (Fin n) (Fin n) ℂ at a
  let A := diagonal (row a ha)
  let B := of fun i j => a i j • col j
  let D (_ : Fin k) := (1 : Matrix (Fin n) (Fin n) ℂ)
  have hA : u.size A ≤ 1 := u.diagonalBound _ 1 zero_le_one (row_le a ha)
  have hB : v.size B ≤ ‖a‖ := rightDiagonal v a (fun j => col j) (fun j => col_le j)
  have hD (j : Fin k) : (q j).size (D j) ≤ 1 := by
    change (q j).size (diagonal (fun _ => (1:ℂ))) ≤ 1
    exact (q j).diagonalBound _ 1 zero_le_one (by simp)
  have h1 := hbound (Fin n) A B D
  have he : (of fun r c => ∑ h : Fin (k+1) → Fin n,
      pairing k (A r (h 0)) (B (h (Fin.last k)) c) (fun j => D j (h j.castSucc) (h j.succ))) =
      of (fun _ _ : Fin n => (1 : ℂ)) := by
    ext r c
    exact amp_entry a ha r c
  rw [he] at h1
  have hsize : w.size (of fun _ _ : Fin n => (1 : ℂ)) = n := by
    simpa [ones_norm] using w.scalarTensor (of fun _ _ : Fin n => (1:ℂ)) 1
  rw [hsize] at h1
  have hprod : (∏ j, (q j).size (D j)) ≤ 1 := Finset.prod_le_one (fun j _ => (q j).nonneg _) (fun j _ => hD j)
  have hp0 : 0 ≤ ∏ j, (q j).size (D j) := Finset.prod_nonneg (fun j _ => (q j).nonneg _)
  have hb0 := v.nonneg B
  have h2 : (n : ℝ) ≤ C * ‖a‖ := by
    calc (n : ℝ) ≤ _ := h1
         _ ≤ C * 1 * ‖a‖ * 1 := by gcongr
         _ = C * ‖a‖ := by ring
  have h3 := had_norm ha
  have h4 : C^2 < n := hm.trans_le (by exact_mod_cast (show m ≤ n from
    (Nat.le_of_lt (Nat.lt_two_pow_self)).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ m))))
  have h5 : 0 < ‖a‖ := by
    have : (0:ℝ) < n := by exact_mod_cast hn
    nlinarith [norm_nonneg a]
  have h6 : ‖a‖ ≤ C := (le_of_mul_le_mul_right (by linarith [h3] : ‖a‖ * ‖a‖ ≤ C * ‖a‖) h5)
  nlinarith [mul_nonneg (sub_nonneg.mpr h6) (add_nonneg hC (norm_nonneg a))]

end Counter442679

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_442679.main) := by
  rintro ⟨k, h | h⟩
  · exact Counter442679.fails k false h
  · exact Counter442679.fails k true h

