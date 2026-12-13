import OMAStatements.S_mo_347877

open OMA.S_mo_347877 Matrix
open scoped Kronecker

private def hadamardFour : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1, 1, 1, 1; 1, -1, 1, 1; 1, 1, -1, 1; 1, 1, 1, -1]

private theorem hadamardFour_ok : hadamardFour.IsHadamard := by
  have hs : hadamardFourᵀ = hadamardFour := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hsum (f : Fin 4 → ℝ) : (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := by
    simp [Fin.sum_univ_succ]
    abel
  have hp : hadamardFour * hadamardFour = (4 : ℝ) • 1 := by
    ext i j
    rw [Matrix.mul_apply, hsum]
    fin_cases i <;> fin_cases j <;>
      norm_num [hadamardFour, Matrix.one_apply, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      norm_num [hadamardFour, Unitary.mem_iff, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
  · simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hs] using hp
  · simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hs] using hp

private theorem hadamardPower (k : ℕ) :
    ∃ H : Matrix (Fin (4 ^ k)) (Fin (4 ^ k)) ℝ, H.IsHadamard := by
  induction k with
  | zero =>
    refine ⟨1, ⟨fun i j => ?_, by simp, by simp⟩⟩
    change Fin 1 at i j
    rw [Subsingleton.elim j i]
    simp
  | succ k ih =>
    obtain ⟨H, hH⟩ := ih
    let e : (Fin (4 ^ k) × Fin 4) ≃ Fin (4 ^ (k + 1)) :=
      finProdFinEquiv.trans (finCongr (pow_succ 4 k).symm)
    exact ⟨Matrix.reindex e e (H ⊗ₖ hadamardFour), (hH.kronecker hadamardFour_ok).reindex e e⟩

private theorem sumMask {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (f : ι → ℝ) :
    (∑ i, if i ∈ S then f i else 0) = ∑ i ∈ S, f i := by
  rw [← Finset.sum_filter, Finset.filter_univ_mem]

private theorem cutEstimate {m : ℕ} {z : ℝ} (hz : 0 ≤ z) (hm : (m : ℝ) = z ^ 2)
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ)
    (hA : Aᵀ * A = (m : ℝ) • 1) (S T : Finset (Fin (2 * m))) :
    |∑ i ∈ S, ∑ j ∈ T, A i j| ≤ 2 * (m : ℝ) * z := by
  let v (U : Finset (Fin (2 * m))) (i : Fin (2 * m)) : ℝ := if i ∈ U then 1 else 0
  have hn (U : Finset (Fin (2 * m))) : ∑ i, v U i ^ 2 ≤ 2 * (m : ℝ) := by
    calc
      _ ≤ ∑ _ : Fin (2 * m), (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        by_cases hi : i ∈ U <;> simp [v, hi]
      _ = _ := by simp
  have hcut : (∑ i, v S i * (A *ᵥ v T) i) = ∑ i ∈ S, ∑ j ∈ T, A i j := by
    simp only [Matrix.mulVec, dotProduct, v, mul_ite, ite_mul, mul_one, one_mul,
      mul_zero, zero_mul, sumMask]
  have hnorm : ∑ i, (A *ᵥ v T) i ^ 2 = (m : ℝ) * ∑ i, v T i ^ 2 := by
    calc
      _ = (A *ᵥ v T) ⬝ᵥ (A *ᵥ v T) := by simp [pow_two, dotProduct]
      _ = v T ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ v T)) := (Matrix.dotProduct_transpose_mulVec A _ _).symm
      _ = _ := by
        rw [Matrix.mulVec_mulVec, hA, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
        simp [dotProduct, pow_two, smul_eq_mul]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (v S) (A *ᵥ v T)
  rw [hcut, hnorm] at hc
  apply abs_le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ _ := hc
    _ ≤ (2 * (m : ℝ)) * ((m : ℝ) * (2 * (m : ℝ))) :=
      mul_le_mul (hn S) (mul_le_mul_of_nonneg_left (hn T) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by rw [hm]; ring

private def cutValues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Set ℝ :=
  {r | ∃ S T : Finset (Fin n), Disjoint S T ∧ r = |∑ i ∈ S, ∑ j ∈ T, A i j|}

private theorem cutValues_finite {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (cutValues A).Finite := by
  refine (Set.finite_range (fun P : Finset (Fin n) × Finset (Fin n) =>
    |∑ i ∈ P.1, ∑ j ∈ P.2, A i j|)).subset ?_
  rintro r ⟨S, T, _, hr⟩
  exact ⟨(S, T), hr.symm⟩

/-- A skew block matrix built from a Hadamard matrix has a large entrywise norm. -/
theorem OMA.solution : type_of% @OMA.S_mo_347877.main := by
  intro k
  let m := 4 ^ k
  let z : ℝ := 2 ^ k
  have hz : 0 < z := by dsimp [z]; positivity
  have hm : (m : ℝ) = z ^ 2 := by
    dsimp [m, z]
    rw [Nat.cast_pow, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  obtain ⟨H, hH⟩ := hadamardPower k
  have hAbs (i j : Fin m) : |H i j| = 1 := by
    have h := (Unitary.mem_iff.mp (hH.apply_mem i j)).1
    have hs : H i j ^ 2 = (1 : ℝ) ^ 2 := by simpa [star_trivial, pow_two] using h
    simpa using (sq_eq_sq_iff_abs_eq_abs _ _).mp hs
  have hleft : H * Hᵀ = (m : ℝ) • 1 := by
    simpa [m, Matrix.conjTranspose_eq_transpose_of_trivial] using hH.mul_conjTranspose
  have hright : Hᵀ * H = (m : ℝ) • 1 := by
    simpa [m, Matrix.conjTranspose_eq_transpose_of_trivial] using hH.conjTranspose_mul
  let B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ := Matrix.fromBlocks 0 H (-Hᵀ) 0
  let e : (Fin m ⊕ Fin m) ≃ Fin (2 * m) := finSumFinEquiv.trans (finCongr (two_mul m).symm)
  let R := Matrix.reindexAlgEquiv ℝ ℝ e
  let A := R B
  have hA (i j : Fin (2 * m)) : A i j = B (e.symm i) (e.symm j) := rfl
  have hd (i : Fin (2 * m)) : A i i = 0 := by
    rw [hA]
    cases e.symm i <;> simp [B]
  have hskew (i j : Fin (2 * m)) : A i j = -A j i := by
    simp only [hA]
    cases e.symm i <;> cases e.symm j <;> simp [B]
  have hsum : ∑ i, ∑ j, A i j = 0 := by
    have heq : (∑ i, ∑ j, A i j) = -(∑ i, ∑ j, A i j) := by
      calc
        _ = ∑ i, ∑ j, -A j i := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          exact hskew i j
        _ = _ := by
          simp only [Finset.sum_neg_distrib]
          rw [Finset.sum_comm]
    linarith
  have hl1 : ∑ i, ∑ j, |A i j| = 2 * (m : ℝ) ^ 2 := by
    have hcomp (f : (Fin m ⊕ Fin m) → ℝ) : (∑ i, f (e.symm i)) = ∑ j, f j :=
      e.symm.sum_comp f
    calc
      _ = ∑ i : Fin (2 * m), ∑ j : Fin m ⊕ Fin m, |B (e.symm i) j| := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [hA]
        exact hcomp (fun j => |B (e.symm i) j|)
      _ = ∑ i : Fin m ⊕ Fin m, ∑ j : Fin m ⊕ Fin m, |B i j| :=
        hcomp (fun i => ∑ j, |B i j|)
      _ = _ := by
        simp [B, Fintype.sum_sum_type, hAbs, nsmul_eq_mul]
        ring
  have hBgram : Bᵀ * B = (m : ℝ) • 1 := by
    simp only [B, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_zero,
      Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.zero_mul, Matrix.mul_zero,
      add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hleft, hright]
    ext i j
    cases i <;> cases j <;> simp [Matrix.one_apply]
  have hAgram : Aᵀ * A = (m : ℝ) • 1 := by
    have htr : Aᵀ = R Bᵀ := Matrix.transpose_reindex e e B
    rw [htr]
    change R Bᵀ * R B = _
    rw [← map_mul, hBgram]
    simp [R]
  let c := cutNorm A
  have hcLe : c ≤ 2 * (m : ℝ) * z := by
    apply csSup_le
    · exact ⟨0, ∅, ∅, by simp, by simp⟩
    · rintro r ⟨S, T, _, rfl⟩
      exact cutEstimate hz.le hm A hAgram S T
  have hcPos : 0 < c := by
    let i : Fin (2 * m) := e (Sum.inl 0)
    let j : Fin (2 * m) := e (Sum.inr 0)
    have hij : i ≠ j := by
      intro hij
      have heq : (Sum.inl (0 : Fin m) : Fin m ⊕ Fin m) = Sum.inr 0 := e.injective hij
      cases heq
    have hone : (1 : ℝ) ∈ cutValues A := by
      refine ⟨{i}, {j}, by simpa using hij, ?_⟩
      simp [hA, i, j, B, hAbs]
    exact zero_lt_one.trans_le (le_csSup (cutValues_finite A).bddAbove hone)
  have hmax : IsGreatest (cutValues A) c := by
    have hne : (cutValues A).Nonempty := ⟨0, ∅, ∅, by simp, by simp⟩
    exact ⟨hne.csSup_mem (cutValues_finite A), fun _ hr => le_csSup (cutValues_finite A).bddAbove hr⟩
  let M := c⁻¹ • A
  have hmul (S T : Finset (Fin (2 * m))) :
      |∑ i ∈ S, ∑ j ∈ T, M i j| = c⁻¹ * |∑ i ∈ S, ∑ j ∈ T, A i j| := by
    simp [M, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, abs_mul,
      abs_of_pos (inv_pos.mpr hcPos)]
  refine ⟨M, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    simp [M, Matrix.smul_apply, hd]
  · calc
      _ = c⁻¹ * (∑ i, ∑ j, A i j) := by
        simp only [M, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        rfl
      _ = 0 := by rw [hsum, mul_zero]
  · have hM : IsGreatest (cutValues M) (1 : ℝ) := by
      constructor
      · obtain ⟨S, T, hST, hval⟩ := hmax.1
        exact ⟨S, T, hST, by rw [hmul, ← hval, inv_mul_cancel₀ hcPos.ne']⟩
      · rintro r ⟨S, T, hST, rfl⟩
        rw [hmul]
        calc
          _ ≤ c⁻¹ * c := mul_le_mul_of_nonneg_left (hmax.2 ⟨S, T, hST, rfl⟩) (by positivity)
          _ = 1 := inv_mul_cancel₀ hcPos.ne'
    exact hM.csSup_eq
  · change z ≤ _
    have hnorm : ∑ i, ∑ j, |M i j| = c⁻¹ * (2 * (m : ℝ) ^ 2) := by
      simp [M, Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum, hl1,
        abs_of_pos (inv_pos.mpr hcPos)]
    rw [hnorm, inv_mul_eq_div]
    apply (le_div_iff₀ hcPos).mpr
    calc
      _ ≤ z * (2 * (m : ℝ) * z) := mul_le_mul_of_nonneg_left hcLe hz.le
      _ = _ := by rw [hm]; ring
