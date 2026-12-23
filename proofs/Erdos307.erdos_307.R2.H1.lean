import OMAReductions.R_Erdos307_erdos_307_R2

/-!
For the arithmetic step in perturbedmuffin's reduction of Erdős 307,
the difference b(c − b) = a(a − d) is divisible by the entire modulus lab.
Both bc and b² lie between zero and lab, so that difference vanishes.
This gives a direct modulus proof of the rigidity lemma proved by ehsanmok.
-/

private theorem fullModulus {a b x y l : ℤ} (hab : IsCoprime a b)
    (he : a*x = b*y) (ha : l ∣ a) (hx : l ∣ x) : l*(a*b) ∣ a*x := by
  have h := (hab.mul_left (hab.of_isCoprime_of_dvd_left ha)).mul_dvd
    (mul_dvd_mul_left a hx) (show b ∣ a*x from he ▸ dvd_mul_right b y)
  simpa [mul_assoc, mul_comm, mul_left_comm] using h

theorem OMA.solution : OMA.R_Erdos307_erdos_307_R2.H1 := by
  intro a b c d l cop hb hba _ cap eq div
  have hab := Nat.isCoprime_iff_coprime.mpr cop
  zify at hb hba cap eq div ⊢
  have key : (b : ℤ)*(c-b) = a*(a-d) := by linear_combination eq
  have hdiv : (l : ℤ)*(a*b) ∣ b*(c-b) := by
    rcases div with ⟨ha, hd⟩ | ⟨hb, hc⟩
    · rw [key]
      exact fullModulus hab key.symm ha (dvd_sub ha hd)
    · simpa [mul_comm (a : ℤ) b] using fullModulus hab.symm key hb (dvd_sub hc hb)
  have zero := Int.eq_zero_of_abs_lt_dvd hdiv (abs_lt.mpr ⟨by
    nlinarith [show (0 : ℤ) ≤ b*c by positivity, sq_nonneg (a : ℤ)], by
    nlinarith [show (0 : ℤ) ≤ a*d by positivity, sq_nonneg (b : ℤ)]⟩)
  have hc := (mul_eq_zero.mp zero).resolve_left (by omega)
  rw [key] at zero
  have hd := (mul_eq_zero.mp zero).resolve_left (by omega)
  omega
