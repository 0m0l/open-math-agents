import OMAReductions.R_oeis_a259504_R1

open ArithmeticFunction

private theorem combine (m a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : cardFactors a = m) (hv : cardFactors b = 3-m) (hm : m ≤ 3) :
    cardFactors (a*b) = 3 := by
  rw [cardFactors_mul ha hb,hu,hv]
  omega

theorem OMA.solution : OMA.R_oeis_a259504_R1.H1 := by
  intro B S w good hits
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at hits
  obtain ⟨n,hn,excess⟩ := Finset.exists_lt_of_sum_lt hits
  obtain ⟨large,nonneg⟩ := good n hn
  have two : cardFactors 2 = 1 := cardFactors_apply_prime Nat.prime_two
  have three : cardFactors 3 = 1 := cardFactors_apply_prime Nat.prime_three
  have five : cardFactors 5 = 1 := cardFactors_apply_prime (by decide)
  have four : cardFactors 4 = 2 := by
    change cardFactors (2*2) = 2
    rw [cardFactors_mul (by decide) (by decide),two]
  have ten : cardFactors 10 = 2 := by
    change cardFactors (2*5) = 2
    rw [cardFactors_mul (by decide) (by decide),two,five]
  by_cases a : (3*n+1).Prime
  · have one := cardFactors_apply_prime a
    by_cases b : cardFactors (10*n+3) = 2
    · refine ⟨3*(10*n+3),by omega,combine 1 _ _ (by decide) (by omega) three b (by decide),?_⟩
      rw [show 3*(10*n+3)+1 = 10*(3*n+1) by ring]
      exact combine 2 _ _ (by decide) (by omega) ten one (by decide)
    have c : cardFactors (4*n+1) = 2 := by
      by_contra no
      simp [a,b,no] at excess
    refine ⟨3*(4*n+1),by omega,combine 1 _ _ (by decide) (by omega) three c (by decide),?_⟩
    rw [show 3*(4*n+1)+1 = 4*(3*n+1) by ring]
    exact combine 2 _ _ (by decide) (by omega) four one (by decide)
  have b : cardFactors (10*n+3) = 2 := by
    by_contra no
    rw [if_neg a, if_neg no] at excess
    split at excess <;> linarith
  have c : cardFactors (4*n+1) = 2 := by
    by_contra no
    simp [a,b,no] at excess
  refine ⟨5*(4*n+1),by omega,combine 1 _ _ (by decide) (by omega) five c (by decide),?_⟩
  rw [show 5*(4*n+1)+1 = 2*(10*n+3) by ring]
  exact combine 1 _ _ (by decide) (by omega) two b (by decide)
