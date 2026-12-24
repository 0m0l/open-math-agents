import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R2
import Mathlib.Algebra.Polynomial.Monic

/-!
# The even case with `n < r`

Credit: @bigdegenenergy
-/

open Polynomial

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_variants_popovych_R2.H1 := by
  intro n r hn heven hnr
  dsimp only
  intro h
  have : Fact (1 < n) := ⟨hn⟩
  let x : Polynomial (ZMod n) := X
  let I : Ideal (Polynomial (ZMod n)) := Ideal.span {x ^ r - 1}
  change Ideal.Quotient.mk I ((x - 1) ^ n) = Ideal.Quotient.mk I (x ^ n - 1) at h
  let d := (x - 1) ^ n - (x ^ n - 1)
  have hdvd : x ^ r - 1 ∣ d := by
    apply (Ideal.Quotient.eq_zero_iff_dvd (x ^ r - 1) d).mp
    change Ideal.Quotient.mk I ((x - 1) ^ n - (x ^ n - 1)) = 0
    rw [map_sub, h, sub_self]
  have hmonic : (x ^ r - 1).Monic := by
    simpa [x] using monic_X_pow_sub_C (1 : ZMod n) (show r ≠ 0 by omega)
  have hpow (k : ℕ) : (x ^ k - 1).natDegree = k := by
    simpa [x] using (natDegree_X_pow_sub_C (n := k) (r := (1 : ZMod n)))
  have hbase : ((x - 1) ^ n).natDegree = n := by
    simpa [x, sub_eq_add_neg] using natDegree_pow_X_add_C n (-1 : ZMod n)
  have hdeg : d.natDegree < (x ^ r - 1).natDegree := by
    rw [hpow]
    have hle : d.natDegree ≤ n := by
      simpa only [max_self] using natDegree_sub_le_of_le hbase.le (hpow n).le
    exact hle.trans_lt hnr
  -- A nonzero multiple of the monic modulus cannot have degree below `r`.
  have hd : d = 0 := by
    by_contra hne
    exact hmonic.not_dvd_of_natDegree_lt hne hdeg hdvd
  have heq : (x - 1) ^ n = x ^ n - 1 := sub_eq_zero.mp hd
  -- Evaluation at zero now takes place in the polynomial ring, not the quotient.
  have heval := congrArg (Polynomial.eval (0 : ZMod n)) heq
  simp only [x, eval_pow, eval_sub, eval_X, eval_one, zero_sub,
    heven.neg_one_pow, zero_pow (show n ≠ 0 by omega)] at heval
  have htwo : (2 : ZMod n) = 0 := by
    calc
      (2 : ZMod n) = 1 + 1 := by norm_num
      _ = 1 + (-1) := congrArg (fun t : ZMod n => 1 + t) heval
      _ = 0 := add_neg_cancel 1
  have hnle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 n).mp htwo)
  omega
