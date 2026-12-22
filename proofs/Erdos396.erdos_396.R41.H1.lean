import OMAReductions.R_Erdos396_erdos_396_R41

open Finset

private theorem val_add_block (p L q u : ℕ) (hp : p.Prime) (hu : 0 < u) (hlt : u < p^L) :
    u.factorization p < L ∧ (p^L*q+u).factorization p = u.factorization p := by
  have hU (a : ℕ) := hp.pow_dvd_iff_le_factorization (k := a) hu.ne'
  have hA (a : ℕ) := hp.pow_dvd_iff_le_factorization (k := a) (show p^L*q+u ≠ 0 by omega)
  have hdiv : ∀ a ≤ L, p^a ∣ p^L*q+u ↔ p^a ∣ u := by
    intro a ha
    exact Nat.dvd_add_right ((pow_dvd_pow p ha).trans (dvd_mul_right _ _))
  have hlt' : u.factorization p < L := by
    by_contra! h
    exact (not_le_of_gt hlt) (Nat.le_of_dvd hu ((hU _).mpr h))
  refine ⟨hlt', le_antisymm ?_ ?_⟩
  · by_contra! h
    exact (Nat.not_succ_le_self _) ((hU _).mp ((hdiv _ hlt').mp ((hA _).mpr h)))
  · exact (hA _).mp ((hdiv _ hlt'.le).mpr ((hU _).mpr le_rfl))

private theorem desc_block (p k L q m : ℕ) (hp : p.Prime) (hk : k < m) (hm : m < p^L) :
    ((p^L*q+m).descFactorial (k+1)).factorization p = (m.descFactorial (k+1)).factorization p := by
  simp only [Nat.descFactorial_eq_prod_range]
  rw [Nat.factorization_prod_apply (fun i hi => by have := mem_range.mp hi; omega),
    Nat.factorization_prod_apply (fun i hi => by have := mem_range.mp hi; omega)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  rw [show p^L*q+m-i=p^L*q+(m-i) by omega]
  exact (val_add_block p L q (m-i) hp (by omega) (by omega)).2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R41.H1 := by
  refine ⟨val_add_block, desc_block, ?_⟩
  intro k n hk
  have hn := (Nat.descFactorial_pos.mpr (Nat.succ_le_of_lt hk)).ne'
  have val (p L : ℕ) (hp : p.Prime) (hL : k+1 < p^L) (hmod : n % p^L = k+1) :
      (n.descFactorial (k+1)).factorization p = (k+1).factorial.factorization p := by
    have he := Nat.div_add_mod n (p^L)
    rw [hmod] at he
    rw [← he, desc_block p k L _ (k+1) hp (by omega) hL]
    rw [Nat.descFactorial_self]
  refine ⟨fun p => Nat.factorization_le_factorization_of_dvd_right (Nat.factorial_dvd_descFactorial n (k+1))
    (Nat.factorial_ne_zero _) hn, val, ?_⟩
  intro h
  apply (Nat.factorization_prime_le_iff_dvd hn (Nat.centralBinom_ne_zero _)).mp
  intro p hp
  by_cases hd : p ∣ n.descFactorial (k+1)
  · rcases h p hp hd with ⟨L, hL, hmod, hv⟩ | hv
    · rwa [val p L hp hL hmod]
    · exact hv
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact Nat.zero_le _
