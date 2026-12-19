import OMAStatements.S_oeis_a361036

/-!
Peter Bala's A361036 congruence (https://oeis.org/A361036). The OEIS entry
credits Nikoloz Turazashvili for a proof of the general generating-function
conjecture. First project proof in #34866, shorter Vandermonde argument in
#129547. The exchange of a factorial between binomial factors also occurs
in the proof of A082579.

Write (x)ᵢ for the falling factorial. Since (x)ᵢ = i! choose(x,i),
choose(x,i) (y)ᵢ = (x)ᵢ choose(y,i). The falling factorial is a polynomial
over every residue ring. Moving i! across therefore lets us change either
upper argument to any congruent value, even for composite moduli.
-/

namespace A361036

private theorem falling {k x y : ℕ} (i : ℕ) (h : (x : ZMod k) = y) :
    (x.descFactorial i : ZMod k) = y.descFactorial i := by
  simpa only [descPochhammer_eval_eq_descFactorial] using
    congrArg (fun z : ZMod k => (descPochhammer (ZMod k) i).eval z) h

private theorem exchange (k i x y : ℕ) :
    (x.choose i : ZMod k) * y.descFactorial i = x.descFactorial i * (y.choose i : ZMod k) := by
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  ring

open Finset OMA.S_oeis_a361036 in
theorem periodic (n k : ℕ) : a (n + k) ≡ a n [MOD k] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  let term (x i : ℕ) : ZMod k :=
    (x.choose i : ZMod k) * (x * (x + 1 - i)).descFactorial i
  have expand (x : ℕ) : (a x : ZMod k) = ∑ i ∈ range (x + 1), term x i := by
    simp [a, term]
  rw [expand, expand]
  calc
    _ = ∑ i ∈ range (n + k + 1), term n i := by
      apply sum_congr rfl
      intro i _
      dsimp only [term]
      rw [exchange, falling i (show ((n + k : ℕ) : ZMod k) = n by simp), ← exchange]
      by_cases hi : i ≤ n
      · congr 1
        apply falling
        simp [Nat.cast_sub (show i ≤ n + k + 1 by omega), Nat.cast_sub (show i ≤ n + 1 by omega)]
      · simp [Nat.choose_eq_zero_of_lt (by omega : n < i)]
    _ = _ := by
      symm
      apply sum_subset (range_mono (by omega))
      intro i _ hi
      simp only [mem_range] at hi
      simp [term, Nat.choose_eq_zero_of_lt (by omega : n < i)]

end A361036

theorem OMA.solution : type_of% @OMA.S_oeis_a361036.main :=
  fun n k _ => A361036.periodic n k
