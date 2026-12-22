import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Write d = j² + 5k² and t = (5ku - jw)/d. The reflection in the plane
5ku = jw takes (u,w) to (u - 2kt,w + 2jt). In particular there is only
one division to check. The inverse, scaled by d, is integral, so a common
factor of the new triple has to divide d as well as v. Modulo five the
identity j(w + jt) = 5k(u - kt) forces the desired change of sign.

For example, (j,k) = (1,2) works for all 21 ∣ 10u - w with v coprime
to 21. This includes (32D+1, 30D+1, 28D+1) with D a positive power of 36.

Uses the rank comparison and gcd transport of the earlier A287616
reduction, based on the potential of Cao, Guo, Qiu, Feng and Gao.
-/

open private OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.prim_of from OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1
open OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1

/- The j = 1, k = 2 example. The quotient is integral because every
positive power of 36 is 15 modulo 21. -/
private theorem diagonal_parameters (m : ℕ) :
    let D : ℕ := 36 ^ (m+1)
    let u := 32*D + 1
    let v := 30*D + 1
    let w := 28*D + 1
    u%2 = 1 ∧ v%6 = 1 ∧ w%10 = 9 ∧
    v.Coprime 21 ∧ ((21 : ℤ) ∣ 10*(u : ℤ) - w) ∧ w < 20*w + 20*u := by
  have h : (36 : ℕ) ^ (m+1) % 105 = 36 := by
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ, Nat.mul_mod, ih]
  dsimp only
  generalize (36 : ℕ) ^ (m+1) = D at *
  refine ⟨by omega, by omega, by omega, ?_, ?_, by omega⟩
  · rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec,
      show (30 * D + 1) % 21 = 10 by omega]
    decide
  · push_cast
    omega

private theorem change_residue {u w j k : ℕ} {t : ℤ}
    (hj : ¬ 5 ∣ j) (hw : w % 10 = 9)
    (ht : 5*(k : ℤ)*u - j*w = ((j : ℤ)^2 + 5*(k : ℤ)^2)*t) :
    ((w : ℤ) + 2*(j : ℤ)*t) % 10 = 1 := by
  have hj' : ¬ (5 : ℤ) ∣ (j : ℤ) := by exact_mod_cast hj
  have hp : Prime (5 : ℤ) := by norm_num
  have hdiv : (5 : ℤ) ∣ (j : ℤ)*(w + (j : ℤ)*t) := by
    refine ⟨(k : ℤ)*u - (k : ℤ)^2*t, ?_⟩
    linear_combination -ht
  obtain ⟨z,hz⟩ := (hp.dvd_or_dvd hdiv).resolve_left hj'
  rw [mul_assoc]
  omega

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n u v w hQ hg hu hv hw hr
  obtain ⟨j,k,hj,hcop,⟨t,ht⟩,hwin⟩ := hr
  push_cast at ht
  let A := (u : ℤ) - 2*(k : ℤ)*t
  let C := (w : ℤ) + 2*(j : ℤ)*t
  let a := A.natAbs
  let c := C.toNat
  have hpos : 0 < C := by
    have hh : (j : ℤ)^2*w < 5*(k : ℤ)^2*w + 10*(j : ℤ)*k*u := by
      exact_mod_cast hwin
    have heq : ((j : ℤ)^2 + 5*(k : ℤ)^2)*C =
        5*(k : ℤ)^2*w + 10*(j : ℤ)*k*u - (j : ℤ)^2*w := by
      dsimp [C]
      linear_combination -2*(j : ℤ)*ht
    exact pos_of_mul_pos_right (heq.symm ▸ sub_pos.mpr hh) (by positivity)
  have hc : (c : ℤ) = C := Int.toNat_of_nonneg hpos.le
  have ha : (a : ℤ) = A ∨ (a : ℤ) = -A := by dsimp [a]; omega
  have hodd : a % 2 = 1 := by
    dsimp [A] at ha
    rw [mul_assoc] at ha
    omega
  have hlast : c % 10 = 1 := by
    have hr : C % 10 = 1 := change_residue hj hw ht
    omega
  have hnew : 15*a^2 + 5*v^2 + 3*c^2 = 120*n + 23 := by
    rw [← hQ]
    have hs : (a : ℤ)^2 = A^2 := by
      rcases ha with e | e
      · rw [e]
      · rw [e, neg_sq]
    zify
    rw [hs, hc]
    dsimp [A,C]
    linear_combination -12*t*ht
  have hprim : a.gcd (v.gcd c) = 1 := by
    apply OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.prim_of (k := j^2 + 5*k^2) hg
    · intro r ra rv rc
      have hA : (r : ℤ) ∣ A := by
        have h := Int.natCast_dvd_natCast.mpr ra
        rcases ha with e | e <;> rw [e] at h
        · exact h
        · exact dvd_neg.mp h
      have hC : (r : ℤ) ∣ C := hc ▸ Int.natCast_dvd_natCast.mpr rc
      refine ⟨?_, dvd_mul_of_dvd_right rv _, ?_⟩
      · rw [← Int.natCast_dvd_natCast]
        push_cast
        have eq : ((j : ℤ)^2 + 5*(k : ℤ)^2)*u =
            ((j : ℤ)^2 - 5*(k : ℤ)^2)*A + 2*(k : ℤ)*j*C := by
          dsimp [A,C]
          linear_combination 2*(k : ℤ)*ht
        rw [eq]
        exact dvd_add (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_right hC _)
      · rw [← Int.natCast_dvd_natCast]
        push_cast
        have eq : ((j : ℤ)^2 + 5*(k : ℤ)^2)*w =
            10*(j : ℤ)*k*A + (5*(k : ℤ)^2 - (j : ℤ)^2)*C := by
          dsimp [A,C]
          linear_combination -2*(j : ℤ)*ht
        rw [eq]
        exact dvd_add (dvd_mul_of_dvd_right hA _) (dvd_mul_of_dvd_right hC _)
    · intro r _ rv _ rd
      exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd rv rd)
  refine ⟨a,c,hnew,hprim,hodd,hlast,OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.rank_lt hnew ?_⟩
  rw [OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hodd hv (by omega), OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H2_R1.wt_odd hu hv (by omega)]
  simp only [hlast, hw]
  split_ifs <;> omega
