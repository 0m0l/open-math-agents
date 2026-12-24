import OMAReductions.R_Erdos241_erdos_241_variants_generalization_R1

namespace OMA.R_Erdos241_erdos_241_variants_generalization_R1_H2_R2

open Filter Asymptotics Finset

/-!
Slide a window of length L over the interval. Each point contributes to L
windows, so Cauchy–Schwarz on the N + L window counts gives H1.

H2 asks for a maximizing set and a scale L = o(N) with controlled local
pair counts. Each ordered pair contributes max (L - |a-b|) 0 to the sum
of squares. For Sidon sets the positive differences have multiplicity at
most one, so the off-diagonal contribution is at most L(L-1), and one
can take L much larger than the set size. The open issue for higher orders
is to control repeated short differences at some scale.
-/

def H1 : Prop := ∀ (N L : ℕ) (A : Finset ℕ), 0 < N → 0 < L → A ⊆ Icc 1 N →
  (A.card : ℝ)^2 ≤ (1 + (L : ℝ) / N) *
    ((N : ℝ) / (L : ℝ)^2 * ∑ j ∈ Icc 1 (N + L),
      (((A.filter fun a => a ≤ j ∧ j < a + L).card : ℝ)^2))

def H2 : Prop := ∀ r : ℕ, 2 ≤ r → ∃ ε : ℕ → ℝ, ε =o[atTop] (fun _ ↦ (1 : ℝ)) ∧
  ∀ᶠ N in atTop, ∃ (A : Finset ℕ) (L : ℕ), A ⊆ Icc 1 N ∧
    (∀ m₁ m₂ : Multiset ℕ, m₁.card = r → m₂.card = r →
      (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) → m₁.sum = m₂.sum → m₁ = m₂) ∧
    A.card = Erdos241.f N r ∧ 0 < L ∧ (L : ℝ) / N ≤ ε N ∧
    (N : ℝ) / (L : ℝ)^2 * (∑ j ∈ Icc 1 (N + L),
      (((A.filter fun a => a ≤ j ∧ j < a + L).card : ℝ)^2)) ≤
      (1 + ε N) * ((N : ℝ) ^ ((1 : ℝ) / r))^2

theorem main : H1 → H2 → OMA.R_Erdos241_erdos_241_variants_generalization_R1.H2 := by
  intro lower upper r hr
  obtain ⟨ε, hε, hw⟩ := upper r hr
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hw, eventually_gt_atTop 0] with N h hN
  obtain ⟨A, L, hA, _, hcard, hL, hs, he⟩ := h
  rw [← hcard]
  have hp : 0 ≤ ε N := le_trans (by positivity) hs
  apply le_of_sq_le_sq _ (by positivity)
  refine (lower N L A hN hL hA).trans ?_
  refine (mul_le_mul (add_le_add_right hs 1) he (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end OMA.R_Erdos241_erdos_241_variants_generalization_R1_H2_R2
