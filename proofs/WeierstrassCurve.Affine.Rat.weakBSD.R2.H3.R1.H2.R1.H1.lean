import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H3_R1_H2_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R2.H3.R1.H2.R1.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R2.H3.R1.H2.R1
-- Credit: @granaria
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H1.lean (via LTS Wiki)
-- Adapted from the naive height approximate parallelogram law by Michael Stoll and Mathlib contributors (Apache-2.0).

namespace OMA_NaiveHeightParallelogram

open WeierstrassCurve WeierstrassCurve.Affine Height

section Formulas

variable {R : Type*} {F : Type*} [CommRing R] [Field F] {W' : Affine R} {W : Affine F} [DecidableEq F]

private lemma addX_of_X_ne {x₁ y₁ x₂ y₂ : F} (hn : x₁ ≠ x₂) :
    W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
      ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) /
        (x₁ - x₂) ^ 2 := by
  grind only [Affine.addX, Affine.slope]

private lemma den_duplication_eq {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq

private lemma den_duplication_eq_zero_iff [IsReduced R] {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = 0 ↔ y = W'.negY x y := by
  rw [den_duplication_eq h, sq_eq_zero_iff, Affine.negY]
  grind only

private lemma den_duplication_ne_zero_or_num_duplication_ne_zero {x y : F} (h : W.Nonsingular x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 ∨
      x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ ≠ 0 := by
  have ⟨h₁, h₂⟩ := (W.nonsingular_iff x y).mp h
  rw [Affine.equation_iff x y] at h₁
  by_cases H : 2 * y + W.a₁ * x + W.a₃ = 0
  · right
    replace h₂ : W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by grind
    contrapose h₂
    rw [b₄, b₆, b₈] at h₂
    grobner
  · left
    clear h₂
    contrapose H
    rw [b₂, b₄, b₆] at H
    grobner

private lemma addX_self_of_Y_ne {x y : F} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have aux {a b c : F} (h : a ≠ 0) : a ^ 2 * (b * (c / a)) = a * b * c := by field
  have hn' := (den_duplication_eq_zero_iff h).not.mpr hn
  refine mul_left_cancel₀ hn' ?_
  have hn'' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [den_duplication_eq h] at hn'
    grind
  rw [mul_div_cancel₀ _ hn', Affine.addX, sub_sub, sub_sub, mul_sub, mul_add]
  simp only [Affine.slope, ↓reduceIte, hn]
  rw [Affine.negY, show y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ by ring, div_pow]
  nth_rewrite 1 2 [den_duplication_eq h]
  rw [mul_div_cancel₀ _ <| pow_ne_zero 2 hn'', aux hn'', b₂, b₄, b₆, b₈]
  linear_combination -W.a₁ ^ 2 * (W.equation_iff x y).mp h

private lemma xRep_add_self_of_Y_ne {x y : F} (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    (Point.some x y h + Point.some x y h).xRep =
      ![(x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆), 1] := by
  simp only [Point.add_self_of_Y_ne hn, ← addX_self_of_Y_ne h.1 hn, Point.xRep_some]

private lemma xRep_add_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (Point.some xP yP hP + Point.some xQ yQ hQ).xRep =
      ![((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) - (W.a₂ + xP + xQ) * (xP - xQ) ^ 2) /
         (xP - xQ) ^ 2, 1] := by
  simp only [Point.add_of_X_ne (h₁ := hP) (h₂ := hQ) hn, Point.xRep_some, addX_of_X_ne hn]

private lemma xRep_sub_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (Point.some xP yP hP - Point.some xQ yQ hQ).xRep =
      ![((yP + yQ + W.a₁ * xQ + W.a₃) ^ 2 + W.a₁ * (yP + yQ + W.a₁ * xQ + W.a₃) * (xP - xQ)
           - (W.a₂ + xP + xQ) * (xP - xQ) ^ 2) / (xP - xQ) ^ 2, 1] := by
  simp only [sub_eq_add_neg (Point.some ..), Point.neg_some hQ,
    Point.add_of_X_ne (h₁ := hP) (h₂ := (Affine.nonsingular_neg ..).mpr hQ) hn, Point.xRep_some,
    addX_of_X_ne hn]
  grind only [Affine.negY]

end Formulas

section Sym2x

variable {R : Type*} [CommRing R] {W' : Affine R}

private lemma sym2x_eq {P Q : W'.Point} :
    P.sym2x Q =
      ![P.xRep 0 * Q.xRep 0, P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0, P.xRep 1 * Q.xRep 1] :=
  rfl

private lemma sym2x_self_eq_addSubMap (P : W'.Point) :
    P.sym2x P = (addSubMap W' · |>.eval <| P.sym2x 0) := by
  match P with
  | 0 => ext i : 1; fin_cases i <;> simp [addSubMap]
  | .some .. => ext i : 1; fin_cases i <;> simp [pow_two, two_mul, addSubMap]

variable {F : Type*} [Field F] {W : Affine F}

private lemma addSubMap_sym2x_some_some {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) :
    (addSubMap W · |>.eval <| Point.sym2x (Point.some xP yP hP) (Point.some xQ yQ hQ)) =
      ![(xP * xQ) ^ 2 - W.b₄ * (xP * xQ) - W.b₆ * (xP + xQ) - W.b₈,
        2 * (xP + xQ) * (xP * xQ) + W.b₂ * (xP * xQ) + W.b₄ * (xP + xQ) + W.b₆, (xP - xQ) ^ 2] := by
  ext i : 1
  fin_cases i <;> simp [addSubMap]
  ring

private lemma addSubMap_sym2x_some_self {x y : F} (h : W.Nonsingular x y) :
    (addSubMap W · |>.eval <| Point.sym2x (Point.some x y h) (Point.some x y h)) =
      ![x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈,
        4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆, 0] := by
  rw [addSubMap_sym2x_some_some]
  ext i : 1
  fin_cases i <;> dsimp <;> ring

variable [DecidableEq F]

private lemma sym2x_add_self_zero (P : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • (P + P).sym2x 0 = (addSubMap W · |>.eval <| P.sym2x P) := by
  match P with
  | 0 => exact ⟨1, one_ne_zero, by ext i : 1; fin_cases i <;> simp [addSubMap]⟩
  | .some x y h =>
    rw [addSubMap_sym2x_some_self]
    by_cases H : y = W.negY x y
    · have H' := (den_duplication_eq_zero_iff h.1).mpr H
      rw [H', Point.add_self_of_Y_eq H, Point.sym2x_zero_zero]
      refine ⟨_, den_duplication_ne_zero_or_num_duplication_ne_zero h |>.neg_resolve_left H', ?_⟩
      simp
    · have H' := (den_duplication_eq_zero_iff h.1).not.mpr H
      exact ⟨_, H', by simp [Point.sym2x, xRep_add_self_of_Y_ne h H, mul_div_cancel₀ _ H']⟩

private lemma sym2x_add_sub_eq_addSubMap_sym2x (P Q : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • (P + Q).sym2x (P - Q) = (addSubMap W · |>.eval <| P.sym2x Q) := by
  rcases eq_or_ne P Q with rfl | hPQ
  · simpa using sym2x_add_self_zero P
  rcases eq_or_ne Q (-P) with rfl | hPQ'
  · simpa [Point.sym2x_comm, Point.sym2x_neg_right] using sym2x_add_self_zero P
  match P, Q with
  | P, 0 => exact ⟨1, one_ne_zero, by simpa using sym2x_self_eq_addSubMap P⟩
  | 0, Q =>
    refine ⟨1, one_ne_zero, ?_⟩
    simpa [Point.sym2x_comm, Point.sym2x_neg_right, Point.sym2x_neg_left] using
      sym2x_self_eq_addSubMap Q
  | .some xP yP hP, .some xQ yQ hQ =>
    have hxPQ : xP ≠ xQ := fun Heq ↦ by grind only [Point.X_eq_iff.mp Heq]
    refine ⟨(xP - xQ) ^ 2, pow_ne_zero 2 (sub_ne_zero_of_ne hxPQ), ?_⟩
    rw [addSubMap_sym2x_some_some, Point.sym2x, xRep_add_of_X_ne hP hQ hxPQ,
      xRep_sub_of_X_ne hP hQ hxPQ, b₂, b₄, b₆, b₈]
    ext i : 1
    have HeqP := (W.equation_iff xP yP).mp hP.1
    have HeqQ := (W.equation_iff xQ yQ).mp hQ.1
    fin_cases i <;> simp [field] <;> grobner

end Sym2x

section Parallelogram

variable {F : Type*} [DecidableEq F] [Field F] [AdmissibleAbsValues F] {W : Affine F}

private lemma naiveHeight_eq_logHeight (P : W.Point) :
    P.naiveHeight = logHeight P.xRep := by
  cases P with
  | zero => simp [Point.naiveHeight, Point.xRep]
  | some x y h => simpa [Point.naiveHeight, Point.xRep] using logHeight₁_eq_logHeight x

private lemma naiveHeight_nonneg (P : W.Point) : 0 ≤ P.naiveHeight := by
  cases P with
  | zero => simp [Point.naiveHeight]
  | some x y h => exact zero_le_logHeight₁ x

private lemma abs_logHeight_sym2x_sub_le (W : Affine F) :
    ∃ C, ∀ P Q : W.Point, |logHeight (P.sym2x Q) - (P.naiveHeight + Q.naiveHeight)| ≤ C := by
  obtain ⟨C, hC⟩ := abs_logHeight_sym2_sub_le F
  refine ⟨C, fun P Q ↦ ?_⟩
  rw [naiveHeight_eq_logHeight P, naiveHeight_eq_logHeight Q, sym2x_eq]
  have H (v : Fin 2 → F) : ![v 0, v 1] = v := by ext i : 1; fin_cases i <;> simp
  have h₀ (P : W.Point) : ![P.xRep 0, P.xRep 1] ≠ 0 := H P.xRep ▸ P.xRep_ne_zero
  specialize hC (h₀ P) (h₀ Q)
  rw [H P.xRep, H Q.xRep] at *
  grind only [= abs.eq_1, = max_def]

private theorem approx_parallelogram_law (W : Affine F) [W.IsElliptic] :
    ∃ C, ∀ P Q : W.Point,
      |(P + Q).naiveHeight + (P - Q).naiveHeight - 2 * (P.naiveHeight + Q.naiveHeight)| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := abs_logHeight_sym2x_sub_le W
  obtain ⟨C₂, hC₂⟩ := abs_logHeight_addSubMap_sub_two_mul_logHeight_le W
  refine ⟨3 * C₁ + C₂, fun P Q ↦ ?_⟩
  obtain ⟨t, ht₀, ht⟩ := sym2x_add_sub_eq_addSubMap_sym2x P Q
  replace ht := congrArg logHeight ht
  rw [Height.logHeight_smul_eq_logHeight _ ht₀] at ht
  have hPQ := hC₁ P Q
  have haddsub := hC₁ (P + Q) (P - Q)
  have hC := ht ▸ hC₂ (P.sym2x Q)
  grind only [= abs.eq_1, = max_def]

end Parallelogram

end OMA_NaiveHeightParallelogram

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H3_R1_H2_R1.H1 := by
  intro E _
  obtain ⟨C, hC⟩ := OMA_NaiveHeightParallelogram.approx_parallelogram_law E
  refine ⟨max C 0, le_max_right C 0, fun P Q ↦ ?_⟩
  simp only [abs_of_nonneg (OMA_NaiveHeightParallelogram.naiveHeight_nonneg _)]
  have h := hC P Q
  have hle : (P + Q).naiveHeight + (P - Q).naiveHeight - 2 * (P.naiveHeight + Q.naiveHeight) ≤ C :=
    (le_abs_self _).trans h
  linarith [le_max_left C 0]
