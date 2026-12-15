import OMAReductions.R_oeis_a279141_R1

/-!
At fixed depth behind the front, an entire vertical column eventually repeats
with an explicit power-of-two period. The four inputs from shallower columns
drive a unary Boolean recurrence at each height. Hypothesis H1 states the
resulting uniform time bound. H2 checks the dark-residue condition in the
finite prefix at each eligible depth. Their combination covers every time.
The moving-coordinate approach builds on @braklouis's note #559082.
-/

namespace OMA.R_oeis_a279141_R1_H1_R3
open OMA.S_oeis_a279141
-- uses note #559082

/-- The whole vertical column at depth u repeats after a specified number of steps. -/
def H1 : Prop := ∀ (u t : ℕ) (y : ℤ), 2^(u+2) ≤ t+2 →
  cell 137 (t+2^(u+2)) (((t+2^(u+2):ℕ):ℤ)-u) y = cell 137 t ((t:ℤ)-u) y

/-- For each depth, its finite prefix passes the prescribed row-one test. -/
def H2 : Prop := ∀ (u t : ℕ), 15 ≤ u → 24 ≤ t → u+3 ≤ t → t < 2^(u+3) →
  (9*(t:ℤ)-u+1)%24=0 → cell 137 t ((t:ℤ)-u) 1 = false

private theorem period_lower (u : ℕ) : 2*(u+2) ≤ 2^(u+2) := by
  induction u with
  | zero => decide
  | succ u ih => rw [show u+1+2=u+2+1 by omega,pow_succ]; omega

theorem main : H1 → H2 → OMA.R_oeis_a279141_R1.H1 := by
  intro periodic finite t x ht hx htx hm
  let u := ((t:ℤ)-x).toNat
  have hu' : (u:ℤ) = (t:ℤ)-x := Int.toNat_of_nonneg (by omega)
  have hu : 15≤u := by omega
  let p : ℕ := 2^(u+2)
  have hp : 2*(u+2)≤p := period_lower u
  have hpp : 2^(u+3)=p+p := by change 2^(u+2+1)=p+p; rw [pow_succ,Nat.mul_two]
  have h8 : p=8*2^(u-1) := by
    change 2^(u+2)=_
    rw [show u+2=3+(u-1) by omega,pow_add]
    rfl
  have hi8 : (p:ℤ)=8*((2^(u-1):ℕ):ℤ) := by exact_mod_cast h8
  have allTimes (n : ℕ) (hn : 24≤n) (hu3 : u+3≤n) (hr : (9*(n:ℤ)-u+1)%24=0) :
      cell 137 n ((n:ℤ)-u) 1 = false := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases short : n<2^(u+3)
      · exact finite u n hu hn hu3 short hr
      · have big : p+p≤n := by omega
        let j := n-p
        have hsum : j+p=n := by dsimp [j]; omega
        have hpj : p≤j := by omega
        have cut := periodic u j 1 (by change p≤j+2; omega)
        change cell 137 (j+p) (((j+p:ℕ):ℤ)-u) 1 = _ at cut
        rw [hsum] at cut
        apply cut.trans
        exact ih j (by omega) (by omega) (by omega) (by omega)
  simpa only [hu', sub_sub_cancel] using allTimes t ht (by omega) (by omega)

end OMA.R_oeis_a279141_R1_H1_R3
