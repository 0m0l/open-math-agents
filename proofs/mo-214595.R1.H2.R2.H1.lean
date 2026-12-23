import OMAReductions.R_mo_214595_R1_H2_R2

-- Step mo-214595.R1.H2.R2.H1: hypothesis H1 of reduction mo-214595.R1.H2.R2
-- Credit: @vadimloginov
-- The squaring iteration lemma is adapted from the reduction file.

namespace OMA.Sol_mo_214595_R1_H2_R2_H1

theorem squaring (p x j : ℕ) :
    ((fun y : ℕ => y^2%p)^[j]) (x%p)=x^(2^j)%p := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ 2 j,pow_mul]
    exact (Nat.mod_modEq _ _).pow 2

theorem obstruction (p k s m r : ℕ) (hp : 1<p) (size : p<10^(2^r)+k)
    (hs : s≤r) (res : r%m=s%m)
    (cycle : ((fun y : ℕ => y^2%p)^[s+m]) (10%p)=((fun y : ℕ => y^2%p)^[s]) (10%p))
    (hit : (((fun y : ℕ => y^2%p)^[s]) (10%p)+k)%p=0) : ¬(10^(2^r)+k).Prime := by
  let f := fun y : ℕ => y^2%p
  obtain ⟨j,h⟩ := (Nat.modEq_iff_dvd' hs).mp (show s ≡ r [MOD m] from res.symm)
  have rr : r=s+m*j := by omega
  have fixed : f^[m] (f^[s] (10%p))=f^[s] (10%p) := by
    rw [←Function.iterate_add_apply,Nat.add_comm]; exact cycle
  have e : f^[r] (10%p)=f^[s] (10%p) := by
    rw [rr,Nat.add_comm,Function.iterate_add_apply,Function.iterate_mul]
    exact Function.iterate_fixed fixed j
  have bad : p∣10^(2^r)+k := by
    apply Nat.dvd_of_mod_eq_zero
    rw [←Nat.mod_add_mod,←squaring,e,hit]
  exact Nat.not_prime_of_dvd_of_lt bad hp size

end OMA.Sol_mo_214595_R1_H2_R2_H1

open OMA.Sol_mo_214595_R1_H2_R2_H1 in
theorem OMA.solution : OMA.R_mo_214595_R1_H2_R2.H1 := by
  intro r hr h6 cls
  have a : 2^3≤2^r := Nat.pow_le_pow_right (by decide) (by omega)
  have large : 1000000≤10^2^r :=
    (by decide : 1000000 ≤ 10^6).trans (Nat.pow_le_pow_right (by decide) (by omega))
  rcases cls with h|h|h|h|h|h|h|h
  · exact ⟨7, by decide, obstruction 1229 7 63 102 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨3, by decide, obstruction 283 3 111 138 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨3, by decide, obstruction 56197 3 165 222 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨9, by decide, obstruction 29881 9 63 246 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨3, by decide, obstruction 643 3 3 318 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨7, by decide, obstruction 1499 7 135 318 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨9, by decide, obstruction 7013 9 285 438 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
  · exact ⟨7, by decide, obstruction 86923 7 243 438 r (by decide) (by omega) (by omega) (by omega) (by decide +kernel) (by decide +kernel)⟩
