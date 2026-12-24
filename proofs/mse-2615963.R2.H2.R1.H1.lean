import OMAReductions.R_mse_2615963_R2_H2_R1

open Finset

-- Both progressions force a squarefree candidate. After removing the largest
-- prime p, the product of two or fewer remaining factors is at most (p-1)^2.
-- Even this coarse bound falls short of the first allowed composite cofactor.
theorem OMA.solution : OMA.R_mse_2615963_R2_H2_R1.H1 := by
  intro n hn _ nc few witness localCond
  exfalso
  have sf : Squarefree n := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q hq hd
    have dq : q ∣ n := (dvd_mul_right q q).trans hd
    have dm : (q : ℤ) ∣ ((n/q : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr ((Nat.dvd_div_iff_mul_dvd dq).mpr hd)
    have one : (q : ℤ) ∣ 1 := by
      rcases localCond q hq dq with plus | minus
      · exact (dvd_sub_right dm).mp ((dvd_mul_right _ _).trans plus)
      · exact (dvd_add_right dm).mp ((dvd_mul_right _ _).trans minus)
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) one
    have := hq.two_le
    omega
  obtain ⟨r, hr, dr, _⟩ := witness
  have nonempty : n.primeFactors.Nonempty :=
    ⟨r, Nat.mem_primeFactors.mpr ⟨hr, dr, by omega⟩⟩
  let p := n.primeFactors.max' nonempty
  have mem : p ∈ n.primeFactors := max'_mem _ _
  obtain ⟨hp, dp, _⟩ := Nat.mem_primeFactors.mp mem
  have p2 := hp.two_le
  have cofactor : n/p = ∏ q ∈ n.primeFactors.erase p, q := by
    have e := (prod_erase_mul n.primeFactors (fun q => q) mem).trans
      (Nat.prod_primeFactors_of_squarefree sf)
    exact Nat.div_eq_of_eq_mul_left hp.pos e.symm
  have upper : n/p ≤ (p-1)^2 := by
    rw [cofactor]
    apply (prod_le_pow_card _ _ (p-1) ?_).trans
    · apply Nat.pow_le_pow_right (by omega)
      rw [card_erase_of_mem mem]
      omega
    · intro q hq
      obtain ⟨ne, h⟩ := mem_erase.mp hq
      have le : q ≤ p := le_max' _ _ h
      omega
  have large : 1 < n/p := by
    have pos := Nat.div_pos (Nat.le_of_dvd (by omega) dp) hp.pos
    by_contra! small
    have e := Nat.div_mul_cancel dp
    rw [show n/p=1 by omega, one_mul] at e
    exact nc (e ▸ hp)
  have bound : ((n/p : ℕ) : ℤ) ≤ ((p : ℤ)-1)^2 := by
    have h := Int.ofNat_le.mpr upper
    rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at h
    exact h
  rcases localCond p hp dp with plus | minus
  · have := Int.le_of_dvd (by omega) plus
    nlinarith
  · have := Int.le_of_dvd (by omega) minus
    nlinarith
