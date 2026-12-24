import OMAStatements.S_mo_403657

/- Credit: @bigdegenenergy -/

namespace OMA.R_mo_403657_R1

open OMA.S_mo_403657

/-- The representation predicate restricted to the encoding of `x² - y² + z²`. -/
def H1 : Prop :=
  ComputablePred fun input : EncodedQuadraticInput =>
    (input.1, input.2.1) = (3, [1, 0, 0, 0, -1, 0, 0, 0, 1]) ∧
      IsEncodedHyperbolicInput input ∧ EncodedRepresentsTarget input

/-- The complementary branch, rejecting all inputs for the fixed ternary form. -/
def H2 : Prop :=
  ComputablePred fun input : EncodedQuadraticInput =>
    (input.1, input.2.1) ≠ (3, [1, 0, 0, 0, -1, 0, 0, 0, 1]) ∧
      IsEncodedHyperbolicInput input ∧ EncodedRepresentsTarget input

section FixedForm

private theorem fixed_gate :
    ComputablePred fun input : EncodedQuadraticInput =>
      (input.1, input.2.1) = (3, [1, 0, 0, 0, -1, 0, 0, 0, 1]) :=
  (Primrec.eq.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))
    (Primrec.const (3, [1, 0, 0, 0, -1, 0, 0, 0, 1]))).computablePred

private theorem fixed_entry (t : ℤ) (i j : Fin 3) :
    encodedEntry (3, [1, 0, 0, 0, -1, 0, 0, 0, 1], t) i j =
      if i = j then (if i = 1 then -1 else 1) else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem fixed_bilinear (t : ℤ) (x y : Fin 3 → ℝ) :
    encodedRealBilinearForm (3, [1, 0, 0, 0, -1, 0, 0, 0, 1], t) x y =
      x 0 * y 0 - x 1 * y 1 + x 2 * y 2 := by
  change (∑ i : Fin 3, ∑ j : Fin 3,
    (encodedEntry (3, [1, 0, 0, 0, -1, 0, 0, 0, 1], t) i j : ℝ) * x i * y j) = _
  norm_num [Fin.sum_univ_three, fixed_entry, show (2 : Fin 3) ≠ 1 by decide] <;> ring

private theorem fixed_quadratic (t : ℤ) (x : Fin 3 → ℤ) :
    encodedIntegerQuadraticForm (3, [1, 0, 0, 0, -1, 0, 0, 0, 1], t) x =
      x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 := by
  change (∑ i : Fin 3, ∑ j : Fin 3,
    encodedEntry (3, [1, 0, 0, 0, -1, 0, 0, 0, 1], t) i j * x i * x j) = _
  norm_num [Fin.sum_univ_three, fixed_entry, show (2 : Fin 3) ≠ 1 by decide] <;> ring

private theorem fixed_signature (t : ℤ) :
    IsEncodedHyperbolicInput (3, [1, 0, 0, 0, -1, 0, 0, 0, 1], t) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro x hx
    have h0 := hx ![1, 0, 0]
    have h1 := hx ![0, 1, 0]
    have h2 := hx ![0, 0, 1]
    simp [fixed_bilinear, Matrix.cons_val_two] at h0 h1 h2
    funext i
    fin_cases i <;> assumption
  · refine ⟨![0, 1, 0], ?_, ?_⟩
    · norm_num [encodedRealQuadraticForm, fixed_bilinear, Matrix.cons_val_two]
    · intro x hx hv
      simp [fixed_bilinear, Matrix.cons_val_two] at hv
      rw [encodedRealQuadraticForm, fixed_bilinear, hv]
      have h : x 0 ≠ 0 ∨ x 2 ≠ 0 := by
        by_contra h
        push Not at h
        apply hx
        funext i
        fin_cases i
        · exact h.1
        · exact hv
        · exact h.2
      rcases h with h | h
      · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (x 2)]
      · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h]

private theorem fixed_represents (t : ℤ) :
    EncodedRepresentsTarget (3, [1, 0, 0, 0, -1, 0, 0, 0, 1], t) := by
  let m : ℤ := t / 2
  by_cases h : t % 2 = 0
  · have ht : t = 2 * m := by dsimp [m]; omega
    refine ⟨![m, m - 1, 1], ?_⟩
    rw [fixed_quadratic]
    change m ^ 2 - (m - 1) ^ 2 + 1 ^ 2 = t
    rw [ht]
    ring
  · have ht : t = 2 * m + 1 := by dsimp [m]; omega
    refine ⟨![m + 1, m, 0], ?_⟩
    rw [fixed_quadratic]
    change (m + 1) ^ 2 - m ^ 2 + 0 ^ 2 = t
    rw [ht]
    ring

/-- On the fixed form, accepting precisely when the matrix matches is sufficient. -/
theorem fixed_case : H1 := by
  unfold H1
  apply fixed_gate.of_eq
  rintro ⟨n, entries, t⟩
  constructor
  · intro h
    refine ⟨h, ?_⟩
    change (n, entries) = (3, [1, 0, 0, 0, -1, 0, 0, 0, 1]) at h
    cases h
    exact ⟨fixed_signature t, fixed_represents t⟩
  · exact And.left

end FixedForm

/-- The two restricted machines can be run in parallel or joined by Boolean disjunction. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_403657.main := by
  intro h₁ h₂
  unfold H1 at h₁
  unfold H2 at h₂
  rcases ComputablePred.computable_iff.mp h₁ with ⟨f, hf, hfe⟩
  rcases ComputablePred.computable_iff.mp h₂ with ⟨g, hg, hge⟩
  change ComputablePred (fun input : EncodedQuadraticInput =>
    IsEncodedHyperbolicInput input ∧ EncodedRepresentsTarget input)
  apply ComputablePred.computable_iff.mpr
  refine ⟨fun input => f input || g input, Primrec.or.to_comp.comp hf hg, ?_⟩
  funext input
  have hf' := congrFun hfe input
  have hg' := congrFun hge input
  simp only [Bool.or_eq_true, ← hf', ← hg']
  apply propext
  constructor
  · intro h
    by_cases he : (input.1, input.2.1) = (3, [1, 0, 0, 0, -1, 0, 0, 0, 1])
    · exact Or.inl ⟨he, h⟩
    · exact Or.inr ⟨he, h⟩
  · rintro (h | h) <;> exact h.2

end OMA.R_mo_403657_R1
