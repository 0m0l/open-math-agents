import OMAStatements.S_mo_32164

open Matrix OMA.S_mo_32164

/-- The reflection with normal vector `v` preserves the form with diagonal `d`. -/
private theorem reflection_preserves_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d v : ι → ℝ) (hq : (fun k => d k * v k) ⬝ᵥ v ≠ 0) :
    let w := fun k => d k * v k
    let c := 2 / (w ⬝ᵥ v)
    let B : Matrix ι ι ℝ := 1 - c • vecMulVec v w
    Bᵀ * diagonal d * B = diagonal d := by
  intro w c B
  let P := c • vecMulVec v w
  have hP : Pᵀ * diagonal d = diagonal d * P := by
    ext i j
    simp only [P, transpose_smul, transpose_vecMulVec, mul_diagonal, diagonal_mul,
      Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, w]
    ring
  have hc : c * (w ⬝ᵥ v) = 2 := div_mul_cancel₀ _ hq
  have hPP : P * P = P + P := by
    calc
      P * P = (c * (c * (w ⬝ᵥ v))) • vecMulVec v w := by
        simp only [P, smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec,
          vecMulVec_smul, smul_smul]
      _ = P + P := by
        rw [hc, mul_comm c, mul_smul, two_smul]
  have hBB : B * B = 1 := by
    change (1 - P) * (1 - P) = 1
    rw [sub_mul, one_mul, mul_sub, mul_one, hPP]
    abel
  calc
    Bᵀ * diagonal d * B = (diagonal d * B) * B := by
      congr 1
      change (1 - P)ᵀ * diagonal d = diagonal d * (1 - P)
      rw [transpose_sub, transpose_one, sub_mul, one_mul, hP, mul_sub, mul_one]
    _ = diagonal d := by rw [Matrix.mul_assoc, hBB, Matrix.mul_one]

/-- The reflection with normal vector `eᵢ + 2eⱼ` mixes coordinates `i` and `j`. -/
private theorem exists_isometry_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hd : ∀ i, d i = 1 ∨ d i = -1) {i j : ι} (hij : i ≠ j) :
    ∃ B, Bᵀ * diagonal d * B = diagonal d ∧ B i j ≠ 0 := by
  let v : ι → ℝ := Pi.single i 1 + Pi.single j 2
  have hvi : v i = 1 := by simp [v, Pi.single_eq_of_ne hij]
  have hvj : v j = 2 := by simp [v, Pi.single_eq_of_ne hij.symm]
  let w := fun k => d k * v k
  have hq : (w ⬝ᵥ v) ≠ 0 := by
    have hqeq : (w ⬝ᵥ v) = d i + 4 * d j := by
      change w ⬝ᵥ (Pi.single i (1 : ℝ) + Pi.single j (2 : ℝ)) = _
      rw [dotProduct_add, dotProduct_single, dotProduct_single]
      simp only [w, hvi, hvj]
      ring
    rw [hqeq]
    rcases hd i with hi | hi <;> rcases hd j with hj | hj <;> norm_num [hi, hj]
  refine ⟨1 - (2 / (w ⬝ᵥ v)) • vecMulVec v w, reflection_preserves_diagonal d v hq, ?_⟩
  have hdj : d j ≠ 0 := by rcases hd j with hj | hj <;> norm_num [hj]
  simp only [Matrix.sub_apply, one_apply_ne hij, Matrix.smul_apply, vecMulVec_apply,
    smul_eq_mul, w, hvi, hvj, one_mul, zero_sub, neg_ne_zero]
  exact mul_ne_zero (div_ne_zero (by norm_num) hq) (mul_ne_zero hdj (by norm_num))

theorem OMA.solution : type_of% @OMA.S_mo_32164.main := by
  intro m n hmn
  let d : Fin m ⊕ Fin n → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
  have hd (i : Fin m ⊕ Fin n) : d i = 1 ∨ d i = -1 := by
    cases i <;> simp [d]
  have hcard : 0 < Fintype.card (Fin m ⊕ Fin n) := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using Nat.succ_le_iff.mp hmn
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hcard
  constructor
  · ext A
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hA, hcentral⟩
      -- Commuting with the reflection in each coordinate forces diagonality.
      have hzero (i j : Fin m ⊕ Fin n) (hij : i ≠ j) : A i j = 0 := by
        let s : Fin m ⊕ Fin n → ℝ := fun k => if k = i then -1 else 1
        have hsign : IsOrth m n (diagonal s) := by
          change (diagonal s)ᵀ * diagonal d * diagonal s = diagonal d
          rw [diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
          congr 1
          funext k
          by_cases hk : k = i <;> simp [s, hk]
        have h := congrArg (fun M : Matrix _ _ ℝ => M i j) (hcentral _ hsign)
        simp only [mul_diagonal, diagonal_mul, s, if_neg hij.symm, if_true, mul_one,
          neg_one_mul] at h
        linarith
      let a : Fin m ⊕ Fin n → ℝ := fun i => A i i
      have hdiag : A = diagonal a := by
        ext i j
        by_cases hij : i = j
        · subst j
          simp [a]
        · rw [diagonal_apply_ne _ hij, hzero i j hij]
      rw [hdiag] at hA hcentral ⊢
      -- A reflection mixing two coordinates forces their diagonal entries to agree.
      have hall (i : Fin m ⊕ Fin n) : a i = a i₀ := by
        by_cases hi : i = i₀
        · rw [hi]
        · obtain ⟨B, hB, hentry⟩ := exists_isometry_entry d hd hi
          have h := congrArg (fun M : Matrix _ _ ℝ => M i i₀) (hcentral B hB)
          simp only [diagonal_mul, mul_diagonal] at h
          exact mul_right_cancel₀ hentry (h.trans (mul_comm _ _))
      have ha : a i₀ ^ 2 = 1 := by
        change (diagonal a)ᵀ * diagonal d * diagonal a = diagonal d at hA
        have h := congrArg (fun M : Matrix _ _ ℝ => M i₀ i₀) hA
        simp only [diagonal_transpose, diagonal_mul_diagonal, diagonal_apply_eq] at h
        rcases hd i₀ with h₀ | h₀ <;> rw [h₀] at h <;> nlinarith
      rcases sq_eq_one_iff.mp ha with h | h
      · left
        rw [← diagonal_one]
        exact congrArg diagonal (funext fun i => (hall i).trans h)
      · right
        rw [← diagonal_one, diagonal_neg]
        exact congrArg diagonal (funext fun i => (hall i).trans h)
    · rintro (rfl | rfl) <;> simp [IsOrth]
  · intro h
    have hentry := congrArg (fun M : Matrix _ _ ℝ => M i₀ i₀) h
    norm_num at hentry
