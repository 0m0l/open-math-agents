import OMAReductions.R_OeisA234642_conjecture_R2_H1_R1

-- Reduction OeisA234642.conjecture.R2.H1.R1.H2.R1 of step OeisA234642.conjecture.R2.H1.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA234642_conjecture_R2_H1_R1_H2_R1

open scoped BigOperators

private def primeIndicator (n : ℕ) : ℚ :=
  if 5 ≤ n ∧ n.Prime then 1 else 0

private def residue (t r : ℕ) : Finset ℕ :=
  (Finset.range (2 * t + 1)).filter (fun n => n % 6 = r)

private def average (s : Finset ℕ) (f : ℕ → ℚ) : ℚ :=
  (∑ n ∈ s, f n) / (s.card : ℚ)

private def densityScale (t : ℕ) : ℚ :=
  (∑ n ∈ Finset.range (2 * t + 1), primeIndicator n) ^ 2 / (2 * (t : ℚ) + 1)

private def densityContribution (t : ℕ) : ℚ :=
  ∑ r ∈ Finset.range 6,
    ((residue t r).card : ℚ) * average (residue t r) primeIndicator *
      average (residue t r) (fun n => primeIndicator (2 * t - n))

private def centeredContribution (t : ℕ) : ℚ :=
  ∑ r ∈ Finset.range 6, ∑ n ∈ residue t r,
    (primeIndicator n - average (residue t r) primeIndicator) *
      (primeIndicator (2 * t - n) -
        average (residue t r) (fun m => primeIndicator (2 * t - m)))

/-- The class averages contribute at least the prediction from the global prime density. -/
def H1 : Prop :=
  ∀ t : ℕ, ¬ t.Prime → 2000 < t → densityScale t ≤ densityContribution t

/-- The centered correlations cannot cancel an entire global density prediction. -/
def H2 : Prop :=
  ∀ t : ℕ, ¬ t.Prime → 2000 < t → -densityScale t < centeredContribution t

private theorem card_mul_average (s : Finset ℕ) (f : ℕ → ℚ) :
    (s.card : ℚ) * average s f = ∑ n ∈ s, f n := by
  by_cases hs : s.Nonempty
  · have hc : (s.card : ℚ) ≠ 0 := by
      exact_mod_cast Finset.card_ne_zero.mpr hs
    unfold average
    field_simp
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs, average]

private theorem sum_mul_decomposition (s : Finset ℕ) (f g : ℕ → ℚ) :
    (∑ n ∈ s, f n * g n) =
      (s.card : ℚ) * average s f * average s g +
        ∑ n ∈ s, (f n - average s f) * (g n - average s g) := by
  have expanded :
      (∑ n ∈ s, (f n - average s f) * (g n - average s g)) =
        ∑ n ∈ s, (f n * g n - f n * average s g -
          average s f * g n + average s f * average s g) := by
    apply Finset.sum_congr rfl
    intro n _
    ring
  rw [expanded]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  rw [← card_mul_average s f, ← card_mul_average s g]
  ring

theorem main : H1 → H2 → OMA.R_OeisA234642_conjecture_R2_H1_R1.H2 := by
  intro h1 h2 t _ hnotPrime ht
  have hsplit :
      (∑ r ∈ Finset.range 6, ∑ p ∈ residue t r,
        primeIndicator p * primeIndicator (2 * t - p)) =
        densityContribution t + centeredContribution t := by
    unfold densityContribution centeredContribution
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    exact sum_mul_decomposition (residue t r) primeIndicator
      (fun p => primeIndicator (2 * t - p))
  have hpos : 0 < densityContribution t + centeredContribution t := by
    have hDensity := h1 t hnotPrime ht
    have hCentered := h2 t hnotPrime ht
    linarith
  have hne :
      (∑ r ∈ Finset.range 6, ∑ p ∈ residue t r,
        primeIndicator p * primeIndicator (2 * t - p)) ≠ 0 :=
    ne_of_gt (hsplit.symm ▸ hpos)
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨p, hp, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
  have hpBound : p ≤ 2 * t :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
  have hpPrime : 5 ≤ p ∧ p.Prime := by
    by_contra hn
    exact hprod (by simp [primeIndicator, hn])
  have hqPrime : 5 ≤ 2 * t - p ∧ (2 * t - p).Prime := by
    by_contra hn
    exact hprod (by simp [primeIndicator, hn])
  by_cases hpq : p ≤ 2 * t - p
  · exact ⟨p, 2 * t - p, hpPrime.1, hpq, hpPrime.2, hqPrime.2, by omega⟩
  · exact ⟨2 * t - p, p, hqPrime.1, by omega, hqPrime.2, hpPrime.2, by omega⟩

end OMA.R_OeisA234642_conjecture_R2_H1_R1_H2_R1
