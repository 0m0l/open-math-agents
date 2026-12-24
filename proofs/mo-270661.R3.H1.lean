import OMAReductions.R_mo_270661_R3

-- Credit: @longvvy

open OMA.S_mo_270661 OMA.R_mo_270661_R3

private lemma sfp_mul_sq (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    sfp (a * b ^ 2) = sfp a := by
  unfold sfp
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hfac : (a * b ^ 2).factorization = a.factorization + 2 • b.factorization := by
    rw [Nat.factorization_mul ha hb2, Nat.factorization_pow]
  have hsub : a.factorization.support ⊆ (a * b ^ 2).factorization.support := by
    intro p hp
    rw [hfac, Finsupp.mem_support_iff, Finsupp.add_apply]
    have hpos : 0 < a.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    omega
  rw [Finsupp.prod_of_support_subset a.factorization hsub (fun p e => p ^ (e % 2)) (fun _ _ => by simp)]
  refine Finset.prod_congr rfl fun p _ => ?_
  dsimp only
  rw [hfac, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.add_mul_mod_self_left]

private lemma sfp_dvd_self (a : ℕ) (ha : a ≠ 0) : sfp a ∣ a := by
  unfold sfp
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self ha]
  unfold Finsupp.prod
  exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ => Nat.pow_dvd_pow p (Nat.mod_le _ 2)

theorem OMA.solution : OMA.R_mo_270661_R3.H1 := by
  intro a b ha hb
  rw [sfp_mul_sq a b ha.ne' hb.ne']
  exact sfp_dvd_self a ha.ne'
