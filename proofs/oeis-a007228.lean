import OMAStatements.S_oeis_a007228
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic

/- Peter Bala's A007228 conjecture, first proved in #24855 and shortened in #125902.
The identity C(4n,n) = 4 C(4n−1,n−1) forces the low two bits of n+1
to vanish whenever the adjacent coefficient is odd. -/

open OMA.S_oeis_a007228 in
theorem OMA.solution : type_of% @OMA.S_oeis_a007228.main := by
  intro n hn
  let c := (4*n).choose n
  let d := (4*n).choose (n+1)
  have h : d * (n+1) = c * (3*n) := by
    simpa [c, d, show 4*n-n = 3*n by omega] using Nat.choose_succ_right_eq (4*n) n
  have hc : c = 4 * (4*n-1).choose (n-1) := Nat.choose_mul_right (by omega)
  have sum : a n + d = 3*c := by
    have t : 3*c + d*(n+1) = (3*c)*(n+1) := by rw [h]; ring
    simpa only [a, c, Nat.add_mul_div_right _ _ (Nat.succ_pos n),
      Nat.mul_div_cancel _ (Nat.succ_pos n)] using congrArg (fun x : ℕ => x/(n+1)) t
  rw [show a n % 2 = d % 2 by omega]
  have shape (hd : d % 2 = 1) : 4 ∣ n+1 := by
    have cop := (Nat.odd_iff.mpr hd).coprime_two_left.pow_left 2
    apply cop.dvd_of_dvd_mul_left
    rw [h, hc, mul_assoc]
    exact dvd_mul_right _ _
  have step (m : ℕ) (hm : n = 4*m+3) : d % 2 = (4*m+3).choose m % 2 := by
    have lucas := Choose.choose_pow_mul_pow_mul_modEq_choose_nat
      (p := 2) (a := n) (b := m+1) (k := 2)
    have adj : (4*m+3).choose (m+1) = 3*(4*m+3).choose m := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < m+1 by omega)
      rw [Nat.choose_succ_right_eq, show 4*m+3-m = 3*(m+1) by omega]
      ring
    change (4*n).choose (n+1) % 2 = _
    rw [show n+1 = 4*(m+1) by omega]
    change (4*n).choose (4*(m+1)) % 2 = n.choose (m+1) % 2 at lucas
    exact lucas.trans (by rw [hm, adj]; omega)
  constructor
  · intro hd
    have := shape hd
    exact ⟨n/4, by omega, (step _ (by omega)).symm.trans hd⟩
  · rintro ⟨m, hm, hodd⟩
    exact (step m hm).trans hodd
