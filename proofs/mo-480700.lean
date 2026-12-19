import OMAStatements.S_mo_480700

open Matrix
open LieAlgebra.SpecialLinear
open OMA.S_mo_480700

namespace OMA.RootNormCounterexample

noncomputable section

@[simp] private theorem unit_val (i j : Index) (h : i ≠ j) :
    (matrixUnit i j h).val = Matrix.single i j (1 : ℂ) := rfl

private theorem unit_ne_zero (i j : Index) (h : i ≠ j) : matrixUnit i j h ≠ 0 := by
  intro he
  have := congrArg (fun A : G => A.val i j) he
  simp at this

private theorem diag_rep (H : G) (hH : diagonal H) :
    Matrix.diagonal (Matrix.diag H.val) = H.val := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp
  · simp [h, hH i j h]

private theorem diag_bracket (H : G) (hH : diagonal H) (i j : Index) (h : i ≠ j) :
    ⁅H, matrixUnit i j h⁆ = (H.val i i - H.val j j) • matrixUnit i j h := by
  apply Subtype.ext
  rw [sl_bracket, unit_val]
  change H.val * Matrix.single i j 1 - Matrix.single i j 1 * H.val =
    (H.val i i - H.val j j) • Matrix.single i j 1
  conv_lhs => rw [← diag_rep H hH]
  apply Matrix.ext
  intro a b
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
    smul_eq_mul, Matrix.diag_apply]
  by_cases ha : i = a <;> by_cases hb : j = b <;>
    simp [Matrix.single, ha, hb]

private theorem single_prod_zero (i j k l : Index) (h : j ≠ k) :
    Matrix.single i j (1 : ℂ) * Matrix.single k l 1 = 0 := by
  apply Matrix.ext
  intro a b
  by_cases ha : a = i
  · subst a
    rw [Matrix.single_mul_apply_same, one_mul, Matrix.zero_apply]
    simp [Ne.symm h]
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ ha, Matrix.zero_apply]

private theorem recover_root (I : LieIdeal ℂ G) {A : G} (hA : A ∈ I)
    (hA0 : A ≠ 0) : ∃ (i j : Index) (h : i ≠ j), matrixUnit i j h ∈ I := by
  classical
  by_cases hoff : ∃ i j : Index, i ≠ j ∧ A.val j i ≠ 0
  · obtain ⟨i, j, hij, ha⟩ := hoff
    let E := matrixUnit i j hij
    have hE : E.val * E.val = 0 := by
      simpa [E] using single_prod_zero i j i j hij.symm
    have hh : ⁅E, ⁅E, A⁆⁆ = (-(2 : ℂ) * A.val j i) • E := by
      apply Subtype.ext
      simp only [sl_bracket]
      change E.val * (E.val * A.val - A.val * E.val) -
          (E.val * A.val - A.val * E.val) * E.val = (-(2 : ℂ) * A.val j i) • E.val
      calc
        _ = (E.val * E.val) * A.val - (E.val * A.val) * E.val -
            (E.val * A.val) * E.val + A.val * (E.val * E.val) := by noncomm_ring
        _ = _ := by
          rw [hE]
          simp only [E, unit_val, Matrix.single_mul_mul_single, one_mul, mul_one, zero_mul,
            mul_zero, zero_sub, add_zero]
          apply Matrix.ext
          intro k l
          by_cases hk : i = k <;> by_cases hl : j = l <;>
            simp [Matrix.single, hk, hl] <;> ring
    have hm := lie_mem_right ℂ G I E _ (lie_mem_right ℂ G I E A hA)
    rw [hh] at hm
    have hn : -(2 : ℂ) * A.val j i ≠ 0 := mul_ne_zero (by norm_num) ha
    have hunit := I.smul_mem (-(2 : ℂ) * A.val j i)⁻¹ hm
    rw [smul_smul, inv_mul_cancel₀ hn, one_smul] at hunit
    exact ⟨i, j, hij, hunit⟩
  · have hd : diagonal A := fun i j hij =>
      not_ne_iff.mp (fun h => hoff ⟨j, i, hij.symm, h⟩)
    have hdiff : ∃ i j : Index, A.val i i ≠ A.val j j := by
      by_contra! h
      have htr : A.val 0 0 + A.val 1 1 + A.val 2 2 = 0 := by
        have hz : Matrix.trace A.val = 0 := A.property
        simpa [Matrix.trace, Fin.sum_univ_three] using hz
      have hzero : A.val 0 0 = 0 := by
        rw [← h 0 1, ← h 0 2] at htr
        linear_combination (1 / 3 : ℂ) * htr
      apply hA0
      apply Subtype.ext
      apply Matrix.ext
      intro i j
      by_cases h' : i = j
      · subst j
        simpa [hzero] using (h i 0).trans hzero
      · simpa using hd i j h'
    obtain ⟨i, j, hj⟩ := hdiff
    have hij : i ≠ j := fun h => hj (congrArg (fun k => A.val k k) h)
    let E := matrixUnit i j hij
    have hm := lie_mem_left ℂ G I A E hA
    rw [show ⁅A, E⁆ = (A.val i i - A.val j j) • E from diag_bracket A hd i j hij] at hm
    have hn := sub_ne_zero.mpr hj
    exact ⟨i, j, hij, by
      simpa [smul_smul, inv_mul_cancel₀ hn] using I.smul_mem (A.val i i - A.val j j)⁻¹ hm⟩

private theorem two_units (i j : Index) (h : i ≠ j) :
    ⁅matrixUnit j i h.symm, matrixUnit i j h⁆.val =
      Matrix.single j j 1 - Matrix.single i i 1 := by
  rw [sl_bracket, unit_val, unit_val, Matrix.single_mul_single_same, Matrix.single_mul_single_same,
    one_mul]

private theorem all_units (I : LieIdeal ℂ G) (i j : Index) (h : i ≠ j)
    (hm : matrixUnit i j h ∈ I) (k l : Index) (hkl : k ≠ l) :
    matrixUnit k l hkl ∈ I := by
  let D := ⁅matrixUnit j i h.symm, matrixUnit i j h⁆
  have hD : D ∈ I := lie_mem_right ℂ G I _ _ hm
  have hDf : D.val = Matrix.single j j 1 - Matrix.single i i 1 := two_units i j h
  have hd : diagonal D := by
    intro a b hab
    rw [hDf]
    by_cases ha : j = a <;> by_cases hb : i = a <;>
      simp [Matrix.single, ha, hb, hab]
  have hn : D.val k k - D.val l l ≠ 0 := by
    rw [hDf]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      first | contradiction | norm_num [Matrix.single]
  have hE := lie_mem_left ℂ G I D (matrixUnit k l hkl) hD
  rw [diag_bracket D hd k l hkl] at hE
  simpa [smul_smul, inv_mul_cancel₀ hn] using I.smul_mem (D.val k k - D.val l l)⁻¹ hE

private theorem every_matrix (I : LieIdeal ℂ G)
    (hu : ∀ (i j : Index) (h : i ≠ j), matrixUnit i j h ∈ I) (A : G) : A ∈ I := by
  let d0 := ⁅matrixUnit 0 2 (by decide), matrixUnit 2 0 (by decide)⁆
  let d1 := ⁅matrixUnit 1 2 (by decide), matrixUnit 2 1 (by decide)⁆
  have hd0 : d0 ∈ I := lie_mem_right ℂ G I _ _ (hu 2 0 (by decide))
  have hd1 : d1 ∈ I := lie_mem_right ℂ G I _ _ (hu 2 1 (by decide))
  have htr : A.val 0 0 + A.val 1 1 + A.val 2 2 = 0 := by
    have ht : Matrix.trace A.val = 0 := A.property
    simpa [Matrix.trace, Fin.sum_univ_three] using ht
  have hrep : A =
      A.val 0 1 • matrixUnit 0 1 (by decide) +
      A.val 0 2 • matrixUnit 0 2 (by decide) +
      A.val 1 0 • matrixUnit 1 0 (by decide) +
      A.val 1 2 • matrixUnit 1 2 (by decide) +
      A.val 2 0 • matrixUnit 2 0 (by decide) +
      A.val 2 1 • matrixUnit 2 1 (by decide) +
      A.val 0 0 • d0 + A.val 1 1 • d1 := by
    apply Subtype.ext
    have hd0' : d0.val = Matrix.single 0 0 1 - Matrix.single 2 2 1 :=
      two_units 2 0 (by decide)
    have hd1' : d1.val = Matrix.single 1 1 1 - Matrix.single 2 2 1 :=
      two_units 2 1 (by decide)
    apply Matrix.ext
    intro k l
    fin_cases k <;> fin_cases l <;>
      simp [hd0', hd1', Matrix.single] <;> linear_combination htr
  rw [hrep]
  repeat' first | apply I.add_mem | apply I.smul_mem
  all_goals first | exact hd0 | exact hd1 | exact hu _ _ (by decide)

private theorem simpleSL3 : LieAlgebra.IsSimple ℂ G where
  eq_bot_or_eq_top I := by
    classical
    by_cases hI : I = ⊥
    · exact Or.inl hI
    right
    have hn : ∃ A : G, A ∈ I ∧ A ≠ 0 := by
      by_contra! h
      apply hI
      exact le_antisymm (fun A hA => (LieSubmodule.mem_bot A).2 (h A hA)) bot_le
    obtain ⟨A, hA, hA0⟩ := hn
    obtain ⟨i, j, h, hm⟩ := recover_root I hA hA0
    exact top_unique (fun B _ => every_matrix I (all_units I i j h hm) B)
  non_abelian := sl_non_abelian (n := Index) (R := ℂ) (by decide)

private theorem compact_involutive : Function.Involutive compactConjugation := by
  intro X
  apply Subtype.ext
  change -(-X.valᴴ)ᴴ = X.val
  rw [Matrix.conjTranspose_neg, Matrix.conjTranspose_conjTranspose, neg_neg]

private theorem compact_add (X Y : G) :
    compactConjugation (X + Y) = compactConjugation X + compactConjugation Y := by
  apply Subtype.ext
  change -(X.val + Y.val)ᴴ = -X.valᴴ + -Y.valᴴ
  rw [Matrix.conjTranspose_add, neg_add]

private theorem compact_smul (a : ℂ) (X : G) :
    compactConjugation (a • X) = star a • compactConjugation X := by
  apply Subtype.ext
  change -(a • X.val)ᴴ = star a • (-X.valᴴ)
  rw [Matrix.conjTranspose_smul, smul_neg]

private theorem compact_lie (X Y : G) :
    compactConjugation ⁅X, Y⁆ = ⁅compactConjugation X, compactConjugation Y⁆ := by
  apply Subtype.ext
  change -(X.val * Y.val - Y.val * X.val)ᴴ =
    (-X.valᴴ) * (-Y.valᴴ) - (-Y.valᴴ) * (-X.valᴴ)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    neg_sub, neg_mul_neg, neg_mul_neg]

private theorem hermitian_linear (a : ℂ) (U V W : G) :
    hermitian (a • U + V) W = a * hermitian U W + hermitian V W := by
  change trace ((a • U.val + V.val) * W.valᴴ) =
    a * trace (U.val * W.valᴴ) + trace (V.val * W.valᴴ)
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul]
  rfl

private theorem hermitian_symm (V W : G) :
    star (hermitian V W) = hermitian W V := by
  simp only [hermitian, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

private theorem norm_formula (V : G) :
    squaredNorm V = ∑ i : Index, ∑ j : Index, Complex.normSq (V.val i j) := by
  have h : hermitian V V = ∑ i : Index, ∑ j : Index, (Complex.normSq (V.val i j) : ℂ) := by
    simp only [hermitian, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    simp_rw [show ∀ z : ℂ, z * star z = (Complex.normSq z : ℂ) from Complex.mul_conj]
  rw [squaredNorm, h]
  simp [Fin.sum_univ_three, Complex.add_re]

private theorem positive (V : G) (hv : V ≠ 0) : 0 < squaredNorm V := by
  classical
  have he : ∃ i j : Index, V.val i j ≠ 0 := by
    by_contra! h
    exact hv (Subtype.ext (Matrix.ext fun i j => by simpa using h i j))
  obtain ⟨i, j, hij⟩ := he
  rw [norm_formula]
  apply Finset.sum_pos' (fun k _ => Finset.sum_nonneg fun l _ => Complex.normSq_nonneg _)
  refine ⟨i, Finset.mem_univ _, ?_⟩
  exact Finset.sum_pos' (fun l _ => Complex.normSq_nonneg _) ⟨j, Finset.mem_univ _, Complex.normSq_pos.mpr hij⟩

private theorem contravariant (X V W : G) :
    hermitian ⁅X, V⁆ W = hermitian V ⁅compactAdjoint X, W⁆ := by
  simp only [hermitian, sl_bracket, compactAdjoint, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.trace_sub]
  have hc : trace (X.val * V.val * W.valᴴ) = trace (V.val * (W.valᴴ * X.val)) := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm (W.valᴴ * X.val)]
  rw [hc, Matrix.mul_assoc V.val X.val W.valᴴ]

private theorem compact_skew_adjoint (X V W : G) (hX : compactConjugation X = X) :
    hermitian ⁅X, V⁆ W = -hermitian V ⁅X, W⁆ := by
  have hAdj : compactAdjoint X = -X := by
    simpa [compactConjugation] using congrArg Neg.neg hX
  rw [contravariant, hAdj, neg_lie]
  apply (star_injective : Function.Injective (star : ℂ → ℂ))
  rw [hermitian_symm, star_neg, hermitian_symm]
  simpa [hermitian] using hermitian_linear (-1) ⁅X, W⁆ 0 V

private theorem highest : highestWeight (matrixUnit 0 2 (by decide)) := by
  let e := matrixUnit 0 2 (by decide)
  have hn : e ≠ 0 := unit_ne_zero 0 2 (by decide)
  refine ⟨hn, ?_, ?_, fun H hd => diag_bracket H hd 0 2 (by decide)⟩
  · rcases simpleSL3.eq_bot_or_eq_top (LieSubmodule.lieSpan ℂ G ({e} : Set G)) with hh | hh
    · have hm : e ∈ LieSubmodule.lieSpan ℂ G ({e} : Set G) :=
        LieSubmodule.subset_lieSpan (Set.mem_singleton e)
      rw [hh] at hm
      exact False.elim (hn ((LieSubmodule.mem_bot e).1 hm))
    · exact hh
  · intro i j hij
    apply Subtype.ext
    rw [sl_bracket, unit_val, unit_val]
    have hj : j ≠ 0 := by
      intro h
      subst j
      exact (not_lt_of_ge (Fin.zero_le i)) hij
    have hi : (2 : Index) ≠ i := by
      intro h
      subst i
      have hjv : j.val < 3 := j.isLt
      have hlt : 2 < j.val := hij
      omega
    rw [single_prod_zero i j 0 2 hj, single_prod_zero 0 2 i j hi, sub_zero]
    rfl

private def witnessEntries (i : Index) : ℂ :=
  if i = 0 then 2 else if i = 1 then -3 else 1

private theorem fin20 : (2 : Index) ≠ 0 := by decide
private theorem fin21 : (2 : Index) ≠ 1 := by decide

private def witness : G :=
  ⟨Matrix.diagonal witnessEntries, by
    change Matrix.trace (Matrix.diagonal witnessEntries) = 0
    norm_num [Matrix.trace, Fin.sum_univ_three, witnessEntries, fin20, fin21]⟩

private theorem witness_diag : diagonal witness := by
  intro i j h
  simp [witness, h]

private theorem diagonal_isCartan : diagonalCartan.IsCartanSubalgebra := by
  letI : IsLieAbelian diagonalCartan := ⟨fun A B => by
    apply Subtype.ext
    apply Subtype.ext
    change A.val.val * B.val.val - B.val.val * A.val.val = 0
    rw [sub_eq_zero, ← diag_rep A.val A.property, ← diag_rep B.val B.property,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _⟩
  refine ⟨inferInstance, le_antisymm ?_ diagonalCartan.le_normalizer⟩
  intro A hA
  have hn := (diagonalCartan.mem_normalizer_iff' A).mp hA witness witness_diag
  change diagonal ⁅witness, A⁆ at hn
  intro i j hij
  have hzero := hn i j hij
  change (witness.val * A.val - A.val * witness.val) i j = 0 at hzero
  rw [Matrix.sub_apply, ← diag_rep witness witness_diag, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.diag_apply, Matrix.diag_apply, mul_comm (A.val i j),
    ← sub_mul] at hzero
  have hne : witness.val i i - witness.val j j ≠ 0 := by
    fin_cases i <;> fin_cases j <;>
      first | contradiction | norm_num [witness, witnessEntries, fin20, fin21]
  exact (mul_eq_zero.mp hzero).resolve_left hne

private theorem norm_unit (i j : Index) (h : i ≠ j) :
    squaredNorm (matrixUnit i j h) = 1 := by
  simp only [norm_formula, unit_val]
  calc
    _ = ∑ l : Index, Complex.normSq (Matrix.single i j (1 : ℂ) i l) := by
      apply Finset.sum_eq_single i
      · intro k _ hk
        simp [Ne.symm hk]
      · intro h'
        exact (h' (by simp)).elim
    _ = Complex.normSq (Matrix.single i j (1 : ℂ) i j) := by
      apply Finset.sum_eq_single j
      · intro k _ hk
        simp [Ne.symm hk]
      · intro h'
        exact (h' (by simp)).elim
    _ = 1 := by simp

private theorem scaled_norm (a : ℂ) (B : G) :
    squaredNorm (a • B) = Complex.normSq a * squaredNorm B := by
  rw [norm_formula, norm_formula]
  change (∑ i : Index, ∑ j : Index, Complex.normSq (a * B.val i j)) = _
  simp only [map_mul, Finset.mul_sum]

private def differenceEntries (a b : ℂ) (i : Index) : ℂ :=
  if i = 0 then -(a + b) else if i = 1 then 2 * a - b else 2 * b - a

private def differenceMatrix (a b : ℂ) : G :=
  ⟨Matrix.diagonal (differenceEntries a b), by
    change Matrix.trace (Matrix.diagonal (differenceEntries a b)) = 0
    simp [Matrix.trace, Fin.sum_univ_three, differenceEntries, fin20, fin21]
    ring⟩

private theorem arbitrary_normalization (X Y : G)
    (hX : rootVector ⟨(0, 1), by decide⟩ X)
    (hY : rootVector ⟨(0, 2), by decide⟩ Y) :
    ∃ v : G, reversesOrder X Y v := by
  let a : ℝ := 2 * Real.sqrt (squaredNorm Y)
  let b : ℝ := Real.sqrt (squaredNorm X)
  let v := differenceMatrix (a : ℂ) (b : ℂ)
  have hd : diagonal v := by
    intro i j hij
    simp [v, differenceMatrix, hij]
  have hx : ⁅X, v⁆ = ((3 * a : ℝ) : ℂ) • X := by
    rw [← lie_skew X v, hX.2 v hd, ← neg_smul]
    congr 1
    simp [rootValue, v, differenceMatrix, differenceEntries]
    ring
  have hy : ⁅Y, v⁆ = ((3 * b : ℝ) : ℂ) • Y := by
    rw [← lie_skew Y v, hY.2 v hd, ← neg_smul]
    congr 1
    simp [rootValue, v, differenceMatrix, differenceEntries, fin20, fin21]
    ring
  have px := positive X hX.1
  have py := positive Y hY.1
  have ha : (3 * a) ^ 2 = 36 * squaredNorm Y := by
    dsimp [a]
    calc
      _ = 36 * (Real.sqrt (squaredNorm Y)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt py.le]
  have hb : (3 * b) ^ 2 = 9 * squaredNorm X := by
    dsimp [b]
    calc
      _ = 9 * (Real.sqrt (squaredNorm X)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt px.le]
  have nx : squaredNorm ⁅X, v⁆ = 36 * squaredNorm Y * squaredNorm X := by
    rw [hx, scaled_norm, Complex.normSq_ofReal, ← pow_two, ha]
  have ny : squaredNorm ⁅Y, v⁆ = 9 * squaredNorm X * squaredNorm Y := by
    rw [hy, scaled_norm, Complex.normSq_ofReal, ← pow_two, hb]
  refine ⟨v, hd, ?_, ?_⟩
  · rw [ny]
    positivity
  · rw [ny, nx]
    nlinarith [mul_pos px py]

theorem main_proof : type_of% @OMA.S_mo_480700.main := by
  refine ⟨simpleSL3, diagonal_isCartan, compact_involutive, compact_add, compact_smul, compact_lie, hermitian_linear,
    hermitian_symm, positive, contravariant, compact_skew_adjoint,
    ⟨matrixUnit 0 2 (by decide), highest⟩, ?_⟩
  let α : PositiveRoot := ⟨(0, 1), by decide⟩
  let β : PositiveRoot := ⟨(0, 2), by decide⟩
  let X := matrixUnit 0 1 (by decide)
  let Y := matrixUnit 0 2 (by decide)
  have hx : ⁅X, witness⁆ = (-5 : ℂ) • X := by
    rw [← lie_skew X witness, diag_bracket witness witness_diag]
    norm_num [witness, witnessEntries, X, fin20, fin21, ← neg_smul]
  have hy : ⁅Y, witness⁆ = (-1 : ℂ) • Y := by
    rw [← lie_skew Y witness, diag_bracket witness witness_diag]
    norm_num [witness, witnessEntries, Y, fin20, fin21, neg_one_smul]
  have nx : squaredNorm X = 1 := norm_unit 0 1 (by decide)
  have ny : squaredNorm Y = 1 := norm_unit 0 2 (by decide)
  refine ⟨α, β, X, Y, witness, by unfold rootLe; decide, by unfold rootLe; decide,
    ⟨unit_ne_zero 0 1 (by decide), fun H hd => diag_bracket H hd 0 1 (by decide)⟩,
    ⟨unit_ne_zero 0 2 (by decide), fun H hd => diag_bracket H hd 0 2 (by decide)⟩,
    ?_, nx, ny, ⟨witness_diag, ?_, ?_⟩, arbitrary_normalization⟩
  · refine ⟨⟨(1, 2), by decide⟩, matrixUnit 1 2 (by decide),
      ⟨unit_ne_zero 1 2 (by decide), fun H hd => diag_bracket H hd 1 2 (by decide)⟩, ?_⟩
    intro H
    change H.val 0 0 - H.val 2 2 = (H.val 0 0 - H.val 1 1) + (H.val 1 1 - H.val 2 2)
    ring
  · rw [hy, scaled_norm, ny]
    norm_num [Complex.normSq]
  · rw [hx, hy, scaled_norm, scaled_norm, nx, ny]
    norm_num [Complex.normSq]

end

end OMA.RootNormCounterexample

theorem OMA.solution : type_of% @OMA.S_mo_480700.main :=
  OMA.RootNormCounterexample.main_proof
