import OMAStatements.S_mo_193713

/-! An exchangeable switch inside the simple table space. H1 supplies its
linear regression, H2 bounds the two variance-block graph Laplacians, and H3
passes to a trace exponential via the matrix Stein-pair inequality. -/
namespace OMA.R_mo_193713_R1
open OMA.S_mo_193713
open scoped Matrix.Norms.L2Operator

/-- The normalized kernel divides both sides by n² min(d,n-d). -/
def H1 : Prop := ∀ (n d : ℕ), 0 < n → ∀ A ∈ tables n d, ∀ x j,
  scaledDrift A x j = 2 * n * centered d A x j

/-- A positive weighted graph Laplacian is dominated by twice its
maximum degree. The double sum counts each unordered edge twice. -/
def H2 : Prop := ∀ (n : ℕ) (L : Fin n → Fin n → ℝ) (D : ℝ) (v : Fin n → ℝ),
  (∀ i j, 0 ≤ L i j) → (∀ i j, L i j = L j i) → (∀ i, ∑ j, L i j ≤ D) →
  (∑ i, ∑ j, L i j * (v i - v j)^2) ≤ 4 * D * ∑ i, (v i)^2

/-- The outstanding trace-moment estimate. Couple uniform tables by the
single checkerboard switch, bound the two diagonal blocks of its conditional
square, and apply Mackey et al., Lemma 4.3, to the self-adjoint dilation. -/
def H3 : Prop := ∀ (n d : ℕ), 0 < n → d ≤ n →
  (∀ A ∈ tables n d, ∀ x j, scaledDrift A x j = 2 * n * centered d A x j) →
  (∀ (L : Fin n → Fin n → ℝ) (D : ℝ) (v : Fin n → ℝ),
    (∀ i j, 0 ≤ L i j) → (∀ i j, L i j = L j i) → (∀ i, ∑ j, L i j ≤ D) →
    (∑ i, ∑ j, L i j * (v i - v j)^2) ≤ 4 * D * ∑ i, (v i)^2) →
  ∀ θ : ℝ, 0 < θ → (∑ A ∈ tables n d, Real.exp (θ * ‖centered d A‖)) ≤
    ((tables n d).card : ℝ) * (2 * n) * Real.exp (θ^2 * (d * (1 - (d : ℝ) / n)))

lemma finite_markov {α : Type*} (s : Finset α) (f : α → ℝ) (t θ : ℝ) (hθ : 0 < θ) :
    (∑ x ∈ s, (if t ≤ f x then Real.exp (θ * t) else 0)) ≤
      ∑ x ∈ s, Real.exp (θ * f x) := by
  apply Finset.sum_le_sum
  intro x _
  split_ifs with h
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hθ.le)
  · exact (Real.exp_pos _).le

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_193713.main := by
  classical
  intro regression laplace moment n d hn hd t θ _ hθ
  have upper := moment n d hn hd (regression n d hn) (laplace n) θ hθ
  have bound := (finite_markov (tables n d) (fun A => ‖centered d A‖) t θ hθ).trans upper
  rw [← Finset.sum_filter] at bound
  simp only [Finset.sum_const,nsmul_eq_mul] at bound
  unfold tailCount
  rw [Real.exp_sub,← mul_div_assoc]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr bound

end OMA.R_mo_193713_R1
