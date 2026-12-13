import OMAStatements.S_mo_421838

/-! The mixed terms of the alternating tensors occur in opposite orders. Both
surviving contractions are equal, canceling the factor 1/2. -/
open OMA.S_mo_421838
private theorem pairFormula {n : ℕ} (H A B : Matrix (Fin n) (Fin n) ℂ) :
    exteriorPair H (form A) (form B) = ∑ i, ∑ j, ∑ d, ∑ k, H i d * H k j * A i j * B k d := by
  have pieces (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
      form M (.inl i) (.inl j) = 0 ∧ form M (.inr i) (.inr j) = 0 ∧
      form M (.inl i) (.inr j) = Complex.I * M i j ∧
      form M (.inr j) (.inl i) = -(Complex.I * M i j) := by
    simp [form, wedge, dz, dbar, mul_ite, Finset.sum_neg_distrib]
  have p₁ := fun M i j => (pieces M i j).1
  have p₂ := fun M i j => (pieces M i j).2.1
  have p₃ := fun M i j => (pieces M i j).2.2.1
  have p₄ := fun M i j => (pieces M i j).2.2.2
  rw [exteriorPair]
  simp only [Fintype.sum_sum_type, cometric, p₁, p₂, p₃, p₄, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add]
  let F := fun i j d k => H i d * H k j * A i j * B k d
  have first (i j d k : Fin n) :
      H i d * H k j * (Complex.I * A i j) * -(Complex.I * B k d) = F i j d k := by
    dsimp [F]; linear_combination -(H i d * H k j * A i j * B k d) * Complex.I_sq
  have second (i j k d : Fin n) :
      H k j * H i d * -(Complex.I * A i j) * (Complex.I * B k d) = F i j d k := by
    rw [← first]; ring
  simp only [first, second]
  have swap : (∑ j, ∑ i, ∑ k, ∑ d, F i j d k) = ∑ i, ∑ j, ∑ d, ∑ k, F i j d k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [swap]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_421838.main := by
  intro n H A B _
  exact pairFormula H A B

