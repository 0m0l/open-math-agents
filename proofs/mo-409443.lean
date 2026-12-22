import OMAStatements.S_mo_409443
import Mathlib
-- Credit: @pankajarm

open intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_409443.main := by
  intro r R lam Lam a c u u' η η' hr hrR hlam hLam ha hη hη' hca hcc hcu hcu' hcη hcη' hint
  set f : ℝ → ℝ := fun x => a x * u' x * (2 * η x * η' x * u x + (η x) ^ 2 * u' x) +
          c x * u x * ((η x) ^ 2 * u x) with hf
  set K : ℝ := Lam / (R - r) ^ 2 with hK
  have hRr : 0 < R - r := by linarith
  have hfc : ContinuousOn f (Set.Icc (-R) R) := by
    simp only [hf]; fun_prop
  have hsub : ∀ p q : ℝ, -R ≤ p → p ≤ q → q ≤ R → Set.uIcc p q ⊆ Set.Icc (-R) R := by
    intro p q h1 h2 h3
    rw [Set.uIcc_of_le h2]; exact Set.Icc_subset_Icc h1 h3
  have hfi : ∀ p q : ℝ, -R ≤ p → p ≤ q → q ≤ R → IntervalIntegrable f MeasureTheory.volume p q :=
    fun p q h1 h2 h3 => (hfc.mono (hsub p q h1 h2 h3)).intervalIntegrable
  have hu2 : ContinuousOn (fun x => (u x) ^ 2) (Set.Icc (-R) R) := by fun_prop
  have hu'2 : ContinuousOn (fun x => (u' x) ^ 2) (Set.Icc (-R) R) := by fun_prop
  have hui : ∀ p q : ℝ, -R ≤ p → p ≤ q → q ≤ R →
      IntervalIntegrable (fun x => (u x) ^ 2) MeasureTheory.volume p q :=
    fun p q h1 h2 h3 => (hu2.mono (hsub p q h1 h2 h3)).intervalIntegrable
  have hu'i : ∀ p q : ℝ, -R ≤ p → p ≤ q → q ≤ R →
      IntervalIntegrable (fun x => (u' x) ^ 2) MeasureTheory.volume p q :=
    fun p q h1 h2 h3 => (hu'2.mono (hsub p q h1 h2 h3)).intervalIntegrable
  -- pointwise bounds
  have hout : ∀ x ∈ Set.Icc (-R) R, -K * (u x) ^ 2 ≤ f x := by
    intro x hx
    obtain ⟨ha1, ha2, hc0⟩ := ha x hx
    have hb := hη' x hx
    have hb2 : (η' x) ^ 2 ≤ (1 / (R - r)) ^ 2 := by
      have := abs_le.1 hb
      nlinarith [abs_nonneg (η' x)]
    have hK2 : K = Lam * (1 / (R - r)) ^ 2 := by rw [hK]; field_simp
    have e1 : 0 ≤ a x * (η x * u' x + η' x * u x) ^ 2 := by
      have := sq_nonneg (η x * u' x + η' x * u x); nlinarith
    have e2 : 0 ≤ c x * (η x * u x) ^ 2 := mul_nonneg hc0 (sq_nonneg _)
    have e3 : a x * (η' x) ^ 2 * (u x) ^ 2 ≤ K * (u x) ^ 2 := by
      rw [hK2]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul ha2 hb2 (sq_nonneg _) (by linarith)
    simp only [hf]
    nlinarith
  have hin : ∀ x ∈ Set.Icc (-r) r, lam * (u' x) ^ 2 ≤ f x := by
    intro x hx
    have hx' : x ∈ Set.Icc (-R) R := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨ha1, ha2, hc0⟩ := ha x hx'
    obtain ⟨h1, h2⟩ := hη x hx
    simp only [hf, h1, h2]
    have : 0 ≤ c x * u x * (1 ^ 2 * u x) := by nlinarith [mul_nonneg hc0 (sq_nonneg (u x))]
    nlinarith [sq_nonneg (u' x)]
  have hsplit : ∫ x in (-R)..R, f x =
      (∫ x in (-R)..(-r), f x) + (∫ x in (-r)..r, f x) + (∫ x in r..R, f x) := by
    rw [integral_add_adjacent_intervals (hfi _ _ le_rfl (by linarith) (by linarith))
        (hfi _ _ (by linarith) (by linarith) (by linarith)),
      integral_add_adjacent_intervals (hfi _ _ le_rfl (by linarith) (by linarith))
        (hfi _ _ (by linarith) (by linarith) le_rfl)]
  have I1 : ∫ x in (-R)..(-r), -K * (u x) ^ 2 ≤ ∫ x in (-R)..(-r), f x := by
    apply integral_mono_on (by linarith) ((hui _ _ le_rfl (by linarith) (by linarith)).const_mul _)
      (hfi _ _ le_rfl (by linarith) (by linarith))
    intro x hx
    exact hout x ⟨hx.1, by linarith [hx.2]⟩
  have I3 : ∫ x in r..R, -K * (u x) ^ 2 ≤ ∫ x in r..R, f x := by
    apply integral_mono_on (by linarith) ((hui _ _ (by linarith) (by linarith) le_rfl).const_mul _)
      (hfi _ _ (by linarith) (by linarith) le_rfl)
    intro x hx
    exact hout x ⟨by linarith [hx.1], hx.2⟩
  have I2 : ∫ x in (-r)..r, lam * (u' x) ^ 2 ≤ ∫ x in (-r)..r, f x := by
    apply integral_mono_on (by linarith) ((hu'i _ _ (by linarith) (by linarith) (by linarith)).const_mul _)
      (hfi _ _ (by linarith) (by linarith) (by linarith))
    exact hin
  rw [integral_const_mul] at I1 I2 I3
  set A := ∫ x in (-R)..(-r), (u x) ^ 2
  set B := ∫ x in r..R, (u x) ^ 2
  set J := ∫ x in (-r)..r, (u' x) ^ 2
  have hA : 0 ≤ A := integral_nonneg (by linarith) (fun x _ => sq_nonneg _)
  have hB : 0 ≤ B := integral_nonneg (by linarith) (fun x _ => sq_nonneg _)
  have hJ : lam * J ≤ K * (A + B) := by
    have := hsplit.symm.trans hint
    linarith
  have hK0 : 0 ≤ K := by rw [hK]; exact div_nonneg (by linarith) (sq_nonneg _)
  have hfin : K / lam ≤ 4 * Lam ^ 2 / (lam ^ 2 * (R - r) ^ 2) := by
    rw [hK, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h0 : 0 < (R - r) ^ 2 := by positivity
    have : Lam * (lam ^ 2 * (R - r) ^ 2) ≤ 4 * Lam ^ 2 * ((R - r) ^ 2 * lam) := by
      have h3 : 0 < lam * (R - r) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hLam (le_of_lt h3), mul_pos hlam h3]
    linarith
  calc J ≤ K / lam * (A + B) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlam]; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hfin (by linarith)
