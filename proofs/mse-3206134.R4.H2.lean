import OMAReductions.R_mse_3206134_R4
import Mathlib

open OMA.S_mse_3206134 Finset

private lemma shifted (a d T Q m : ℕ) (h : Q ∣ T) :
    (∏ i ∈ range (T+m), (a+i*d)) ≡
      (∏ i ∈ range T, (a+i*d)) * (∏ i ∈ range m, (a+i*d)) [MOD Q] := by
  rw [prod_range_add]
  apply Nat.ModEq.mul_left
  apply Nat.ModEq.prod
  intro i _
  have eq := (Nat.modEq_zero_iff_dvd.mpr h).add_right i
  rw [zero_add] at eq
  exact (eq.mul_right d).add_left a

theorem OMA.solution : OMA.R_mse_3206134_R4.H2 := by
  intro n a d k T B idem m
  let Q := 10^k
  let F := fun l => ∏ i ∈ range l, (a+i*d)
  have dvd : Q ∣ T := dvd_mul_left _ _
  have shift (j) : F (T+j) ≡ B*F j [MOD Q] := shifted a d T Q j dvd
  have cycle (u r : ℕ) : F (T*(u+1)+r) ≡ B*F r [MOD Q] := by
    induction u with
    | zero => simpa using shift r
    | succ u ih =>
      rw [show T*(u+1+1)+r = T+(T*(u+1)+r) by ring]
      apply (shift _).trans
      apply (ih.mul_left B).trans
      rw [← mul_assoc]
      exact idem.mul_right _
  have pos : 0 < T := by unfold T; positivity
  have lt := Nat.mod_lt n pos
  have bound : m < 2*T := by unfold m; split <;> omega
  have red : F n ≡ F m [MOD Q] := by
    unfold m
    split
    · exact Nat.ModEq.refl _
    · rename_i h
      have hq : 0 < n / T := Nat.div_pos (by omega) pos
      obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
      have c := cycle u (n%T)
      rw [← Nat.succ_eq_add_one, ← hu, Nat.div_add_mod] at c
      exact c.trans (shift _).symm
  refine ⟨bound,red.trans ?_⟩
  apply Nat.ModEq.prod
  intro i _
  exact (Nat.mod_modEq a Q).symm.add ((Nat.mod_modEq d Q).symm.mul_left i)
