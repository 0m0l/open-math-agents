import OMAReductions.R_mse_3206134_R4
import Mathlib

open OMA.S_mse_3206134 Finset

private lemma raiseIdem {x M : ℕ} (hm : 10 ∣ M) (h : x*x ≡ x [MOD M]) :
    x^10*x^10 ≡ x^10 [MOD 10*M] := by
  have le : x ≤ x*x := by nlinarith
  have hm' := h.of_dvd hm
  have coeff : (∑ i ∈ range 10, (x*x)^i * x^(10-1-i)) ≡
      (∑ _ ∈ range 10, x^9) [MOD 10] := by
    apply Nat.ModEq.sum
    intro i hi
    have := mem_range.mp hi
    have hi' := (hm'.pow i).mul_right (x^(10-1-i))
    rw [← pow_add,show i+(10-1-i)=9 by omega] at hi'
    exact hi'
  rw [sum_const,card_range,smul_eq_mul] at coeff
  have dc := Nat.modEq_zero_iff_dvd.mp (coeff.trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  rw [← mul_pow]
  symm
  rw [Nat.modEq_iff_dvd' (Nat.pow_le_pow_left le 10),← geom_sum₂_mul_of_ge le]
  exact Nat.mul_dvd_mul dc ((Nat.modEq_iff_dvd' le).mp h.symm)

private lemma blocks (a d L M j : ℕ) (h : M ∣ L) :
    (∏ i ∈ range (L*j), (a+i*d)) ≡ (∏ i ∈ range L, (a+i*d))^j [MOD M] := by
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    rw [Nat.mul_succ,prod_range_add,pow_succ]
    apply ih.mul
    apply Nat.ModEq.prod
    intro i _
    have c := (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left h j)).add_right i
    rw [zero_add] at c
    exact (c.mul_right d).add_left a

private lemma firstBlock (x : ℕ) : x^40*x^40 ≡ x^40 [MOD 10] := by
  have test : ∀ a : Fin 10, a.val^40*a.val^40 ≡ a.val^40 [MOD 10] := by
    unfold Nat.ModEq
    decide
  have e := (Nat.mod_modEq x 10).pow 40
  exact (e.mul e).symm.trans ((test ⟨x%10,Nat.mod_lt _ (by decide)⟩).trans e)

private lemma advance (a d k : ℕ) :
    let B := ∏ i ∈ range (40*10^(k+1)), (a+i*d)
    B*B ≡ B [MOD 10^(k+1)] := by
  induction k with
  | zero =>
    have e := blocks a d 10 10 40 (dvd_refl _)
    exact (e.mul e).trans ((firstBlock _).trans e.symm)
  | succ k ih =>
    have h : 10^(k+2) ∣ 40*10^(k+1) := by
      exact ⟨4,by rw [show k+2=k+1+1 by omega,pow_succ 10 (k+1)]; ring⟩
    have e := blocks a d (40*10^(k+1)) (10^(k+2)) 10 h
    rw [mul_assoc, ← pow_succ] at e
    have ht := raiseIdem (show 10 ∣ 10^(k+1) from dvd_pow_self _ (by omega)) ih
    rw [← pow_succ'] at ht
    exact (e.mul e).trans (ht.trans e.symm)

theorem OMA.solution : OMA.R_mse_3206134_R4.H1 := by
  intro a d k
  cases k with
  | zero => exact Nat.modEq_one
  | succ k => exact advance a d k
