import OMAReductions.R_ABC_abc_R2_H2_R1

/-!
The reduction and first proof are due to Oceanswave in PR #176240.
The three factors are pairwise coprime by subtraction. Apply the
multiplicative and power laws for the radical directly.
-/

open UniqueFactorizationMonoid

theorem OMA.solution : OMA.R_ABC_abc_R2_H2_R1.H1 := by
  intro u v _ huv h
  have hle : u ^ 4 ≤ v ^ 4 := Nat.pow_le_pow_left huv.le 4
  have hc := (h.pow_left 4).pow_right 4
  have first := (Nat.coprime_sub_self_right hle).2 hc
  have last := hc.mul_left ((Nat.coprime_self_sub_left hle).2 hc)
  have bridge (n : ℕ) : ABC.radical n = radical n := Nat.radical_eq_prod_primeFactors.symm
  simp only [bridge, radical_mul (Nat.coprime_iff_isRelPrime.mp last),
    radical_mul (Nat.coprime_iff_isRelPrime.mp first), radical_pow _ (by decide : 4 ≠ 0)]
