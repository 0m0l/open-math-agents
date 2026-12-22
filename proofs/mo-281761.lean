import OMAStatements.S_mo_281761
import Mathlib

/-!
Convert recursive sums to finite sums and test each coordinate against
its partner in a symplectic pair. Evaluate the torus examples and use
additivity of the tests to detect the nonzero pullback.
-/

open OMA.S_mo_281761 in
theorem OMA.solution : type_of% @OMA.S_mo_281761.main := by
  have sums (n : ℕ) (f : Fin n → ℤ) : finSum f = ∑ i, f i := by
    induction n with
    | zero => simp [finSum]
    | succ n ih =>
      rw [finSum, Fin.sum_univ_castSucc, ih]
      rfl
  have test (T : Torus4) (P : TorusPullback T) (u v : Fin 8) :
      P.test u v (pullOmega P) = pairingOmega2FormT8 u v T := by
    simp only [pullOmega, P.test_add, P.on_basis, pairingOmega2FormT8, finSum, zero_add]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide, by decide, test, ?_⟩
  · intro n u v
    rw [sympForm, sympForm, sums, sums, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  · intro n u h j
    let a : Fin n := ⟨j.val / 2, by omega⟩
    let b : ℕ := if j.val = 2*a.val then 2*a.val+1 else 2*a.val
    have H := h (fun t => if t.val = b then 1 else 0)
    rw [sympForm, sums, Finset.sum_eq_single a] at H
    · dsimp only at H
      by_cases hj : j.val = 2*a.val
      · have he : (⟨2*a.val, by omega⟩ : Fin (2*n)) = j := Fin.ext hj.symm
        simp [b, hj] at H
        rw [he] at H
        exact H
      · have hj' : j.val = 2*a.val+1 := by dsimp [a] at hj ⊢; omega
        have he : (⟨2*a.val+1, by omega⟩ : Fin (2*n)) = j := Fin.ext hj'.symm
        simp [b, hj] at H
        rw [he] at H
        exact H
    · intro i _ hi
      have ne : i.val ≠ a.val := fun e => hi (Fin.ext e)
      dsimp only
      have e : 2*i.val ≠ b := by unfold b; split <;> omega
      have e' : 2*i.val+1 ≠ b := by unfold b; split <;> omega
      simp [e, e']
    · simp
  · intro n a b
    rw [sympForm, sums]
    apply Finset.sum_eq_zero
    intro i _
    have ha : 2*i.val+1 ≠ 2*a.val := by omega
    have hb : 2*i.val+1 ≠ 2*b.val := by omega
    simp [stdLagFrame, ha, hb]
  · intro R S CR CS f ω β p h
    have e : f.pull (ringPowSucc CR ω p) = CS.zero := by
      cases p with
      | zero => exact h
      | succ p => rw [ringPowSucc, f.map_mul, h, CS.zero_mul]
    rw [f.map_mul, e, CS.zero_mul]
  · intro β
    rw [pairingT6, sums]
    apply Finset.sum_eq_zero
    intro a _
    rw [sums]
    apply Finset.sum_eq_zero
    intro c _
    rw [show pairSymp1On3 a c lagTorusT6 = 0 from
      (by decide : ∀ i j, pairSymp1On3 i j lagTorusT6 = 0) a c, mul_zero]
  · intro P h
    have e := test _ P 2 4
    rw [h, P.test_zero] at e
    exact (by decide : (0 : ℤ) ≠ pairingOmega2FormT8 2 4 counterexampleTorusT8) e
