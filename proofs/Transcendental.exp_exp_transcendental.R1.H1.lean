import OMAReductions.R_Transcendental_exp_exp_transcendental_R1

-- Credit: @Oceanswave

/-!
Proves `Transcendental.exp_exp_transcendental.R1.H1`: proves `15 < Real.exp (Real.exp 1) < 16`
using `Real.exp_one_gt_d9`, `Real.exp_one_lt_d9`, `Real.sum_le_exp_of_nonneg`, and
`Real.exp_bound'` on `u = Real.exp 1 / 3` (hence `e ^ e ∉ ℤ`), then clears denominators of
`minpoly ℚ (Real.exp (Real.exp 1))` via `IsLocalization.integerNormalization` and `primPart`
and invokes Gauss's lemma (`Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast`).
-/

private lemma q1 : (15 : ℝ) < Real.exp (Real.exp 1) ∧ Real.exp (Real.exp 1) < 16 := by
  set u : ℝ := Real.exp 1 / 3
  have z4 : (906 / 1000 : ℝ) < u := by dsimp only [u]; linarith [Real.exp_one_gt_d9]
  have z5 : u < (907 / 1000 : ℝ) := by dsimp only [u]; linarith [Real.exp_one_lt_d9]
  have z0 : Real.exp (Real.exp 1) = (Real.exp u) ^ 3 := by
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [u]
    push_cast
    ring
  rw [z0]
  constructor
  · have z3 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 906 / 1000 by norm_num) 5
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at z3
    have z2 : (2468 / 1000 : ℝ) < Real.exp u :=
      lt_of_le_of_lt (by linarith) (Real.exp_lt_exp.mpr z4)
    have z8 : (2468 / 1000 : ℝ) ^ 3 < (Real.exp u) ^ 3 :=
      pow_lt_pow_left₀ z2 (by norm_num) (by decide)
    linarith [show (15 : ℝ) < (2468 / 1000 : ℝ) ^ 3 by norm_num]
  · have z7 := Real.exp_bound' (show (0 : ℝ) ≤ 907 / 1000 by norm_num)
      (show (907 / 1000 : ℝ) ≤ 1 by norm_num) (show 0 < 5 by decide)
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at z7
    have z1 : Real.exp u < (248 / 100 : ℝ) :=
      lt_of_lt_of_le (Real.exp_lt_exp.mpr z5) (by linarith)
    have z8 : (Real.exp u) ^ 3 < (248 / 100 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ z1 (Real.exp_pos u).le (by decide)
    linarith [show (248 / 100 : ℝ) ^ 3 < (16 : ℝ) by norm_num]

private lemma q2 (m : ℤ) : Real.exp (Real.exp 1) ≠ (m : ℝ) := by
  intro hm
  obtain ⟨z6, h16⟩ := q1
  rw [hm] at z6 h16
  have z9 : (15 : ℤ) < m := by exact_mod_cast z6
  have z10 : m < (16 : ℤ) := by exact_mod_cast h16
  omega

theorem OMA.solution : OMA.R_Transcendental_exp_exp_transcendental_R1.H1 := by
  intro h2 z31
  set α : ℝ := Real.exp (Real.exp 1)
  have z21 : IsIntegral ℚ α := isAlgebraic_iff_isIntegral.mp z31
  set q : Polynomial ℚ := minpoly ℚ α
  have z13 : Irreducible q := minpoly.irreducible z21
  have z28 : q ≠ 0 := minpoly.ne_zero z21
  have z12 : Polynomial.aeval α q = 0 := minpoly.aeval ℚ α
  set P₀ : Polynomial ℤ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) q
  obtain ⟨b, hb_nzd, hspec⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) q
  have z26 : b ≠ 0 := nonZeroDivisors.ne_zero hb_nzd
  have z17 : P₀ ≠ 0 :=
    (IsFractionRing.integerNormalization_eq_zero_iff (A := ℤ) (K := ℚ)).not.mpr z28
  have z4 : Polynomial.aeval α P₀ = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors ℤ) q z12
  set P₁ : Polynomial ℤ := P₀.primPart
  have z11 : P₁.IsPrimitive := P₀.isPrimitive_primPart
  have z7 : P₀.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr z17
  have z9 : P₀ = Polynomial.C P₀.content * P₁ := P₀.eq_C_content_mul_primPart
  have z5 : Polynomial.aeval α P₁ = 0 := by
    rw [z9, map_mul, Polynomial.aeval_C] at z4
    have z14 : (algebraMap ℤ ℝ) P₀.content ≠ 0 := by
      simp [z7]
    exact (mul_eq_zero.mp z4).resolve_left z14
  have z1 : Irreducible P₁ := by
    have z15 : P₀.map (Int.castRingHom ℚ) =
        Polynomial.C (P₀.content : ℚ) * P₁.map (Int.castRingHom ℚ) := by
      have hm := congrArg (Polynomial.map (Int.castRingHom ℚ)) z9
      rwa [Polynomial.map_mul, Polynomial.map_C] at hm
    have z33 : b • q = Polynomial.C (b : ℚ) * q := by
      rw [zsmul_eq_mul, ← map_intCast (Polynomial.C : ℚ →+* Polynomial ℚ) b]
    have z27 : Polynomial.C (P₀.content : ℚ) * P₁.map (Int.castRingHom ℚ) =
        Polynomial.C (b : ℚ) * q := by
      rw [← z15, ← z33]
      exact hspec
    have z3 : (P₀.content : ℚ) ≠ 0 := Int.cast_ne_zero.mpr z7
    have z22 := congrArg (fun f : Polynomial ℚ => Polynomial.C ((P₀.content : ℚ)⁻¹) * f) z27
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ z3, map_one, one_mul,
      ← mul_assoc, ← map_mul] at z22
    have z30 : (P₀.content : ℚ)⁻¹ * (b : ℚ) ≠ 0 :=
      mul_ne_zero (inv_ne_zero z3) (Int.cast_ne_zero.mpr z26)
    obtain ⟨u, hu⟩ := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr z30)
    have z6 : Associated q (P₁.map (Int.castRingHom ℚ)) :=
      ⟨u, by rw [hu, mul_comm, ← z22]⟩
    exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast z11).mpr
      (z6.irreducible z13)
  have z18 : P₁ ≠ 0 := z1.ne_zero
  have z36 : P₁.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr z18
  set P : Polynomial ℤ := if 0 < P₁.leadingCoeff then P₁ else -P₁
  have z2 : Irreducible P := by
    by_cases hpos : 0 < P₁.leadingCoeff
    · simp only [P, if_pos hpos]
      exact z1
    · simp only [P, if_neg hpos]
      have z6 : Associated P₁ (-P₁) := ⟨-1, by simp⟩
      exact z6.irreducible z1
  have z25 : 0 < P.leadingCoeff := by
    by_cases hpos : 0 < P₁.leadingCoeff
    · simp only [P, if_pos hpos]
      exact hpos
    · simp only [P, if_neg hpos, Polynomial.leadingCoeff_neg]
      omega
  have z0 : Polynomial.aeval α P = 0 := by
    by_cases hpos : 0 < P₁.leadingCoeff
    · simp only [P, if_pos hpos]
      exact z5
    · simp only [P, if_neg hpos, map_neg, z5, neg_zero]
  have z16 : 1 ≤ P.natDegree := by
    by_contra hlt
    have z20 : P.natDegree = 0 := by omega
    have z10 : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero z20
    have z34 : P.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at z10
      exact z2.ne_zero z10
    rw [z10, Polynomial.aeval_C] at z0
    have z35 : (algebraMap ℤ ℝ) (P.coeff 0) ≠ 0 := by
      simp [z34]
    exact z35 z0
  have z8 : ∀ m : ℤ, P.eval m ≠ 0 := by
    intro m hm
    have z32 : Polynomial.X - Polynomial.C m ∣ P := Polynomial.dvd_iff_isRoot.mpr hm
    obtain ⟨R, hPR⟩ := z32
    rcases z2.isUnit_or_isUnit hPR with z24 | z23
    · have z20 := Polynomial.natDegree_eq_zero_of_isUnit z24
      rw [Polynomial.natDegree_X_sub_C] at z20
      omega
    · have z19 : Polynomial.aeval α R ≠ 0 :=
        (z23.map (Polynomial.aeval α)).ne_zero
      rw [hPR, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C] at z0
      have z29 : α - (algebraMap ℤ ℝ) m = 0 := (mul_eq_zero.mp z0).resolve_right z19
      have z37 : α = (m : ℝ) := by
        have h1 : α = (algebraMap ℤ ℝ) m := sub_eq_zero.mp z29
        simpa using h1
      exact q2 m z37
  exact h2 P z2 z16 z25 z8 z0
