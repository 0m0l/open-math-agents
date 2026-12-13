import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1_H2_R1

-- Credit: @zy32tang
/-
Multiplication by a unit permutes the residue classes. The forward
injection on the exceptional sets suffices, including for modulus one.
-/

open Finset

private lemma cancel_residue {n r : ℕ} (hn : 0 < n) (hr : r.Coprime n) :
    r * (r.gcdA n % (n : ℤ)).toNat ≡ 1 [MOD n] := by
  have nonneg := Int.emod_nonneg (r.gcdA n) (show (n : ℤ) ≠ 0 by omega)
  have cast : (((r.gcdA n % (n : ℤ)).toNat : ℕ) : ZMod n) = (r.gcdA n : ZMod n) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg nonneg, ZMod.intCast_mod]
  have bez := congrArg (fun z : ℤ => (z : ZMod n)) (Nat.gcd_eq_gcd_ab r n)
  simp only [hr.gcd_eq_one, Int.cast_natCast, Int.cast_add, Int.cast_mul,
    Int.cast_one, Nat.cast_one, ZMod.natCast_self, zero_mul, add_zero] at bez
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, cast, Nat.cast_one]
  exact bez.symm

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R1_H2_R1.H2 := by
  intro n x e f g hn hx cop rule
  apply Finset.card_le_card_of_injOn (fun r => x * r % n)
  · intro r hr
    obtain ⟨h, unit, bad⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    intro good
    apply bad
    have powers : (x * r % n) ^ e % n = (x ^ e % n * (r ^ e % n)) % n := by
      rw [← Nat.pow_mod (x * r) e n, mul_pow, Nat.mul_mod]
    rw [powers] at good
    rw [rule r (mem_range.mp h) unit, good, Nat.mod_mul_mod, mul_assoc]
    have eq := (cancel_residue hn unit).mul_left x
    rw [mul_one] at eq
    exact Eq.trans eq (Nat.mod_eq_of_lt hx)
  · intro r hr s hs eq
    have h : x * r ≡ x * s [MOD n] := eq
    have e := h.cancel_left_of_coprime cop.symm.gcd_eq_one
    exact (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hr).1)).symm.trans
      (Eq.trans e (Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hs).1)))
