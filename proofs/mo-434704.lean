import OMAStatements.S_mo_434704

/-!
Proof for MathOverflow 434704: explicit formula for positive powers `(subregularJordan R n)^k`,
giving `J^(n-1) = 0`, `trace J = 0`, and `J^(n-2) ≠ 0` for `n ≥ 3`.
Credit: @yhay81
-/

namespace OMA.P_mo_434704

open OMA.S_mo_434704

private lemma pow_subregularJordan {R : Type} [Ring R] {n : ℕ} (k : ℕ) (hk : 1 ≤ k) :
    ∀ i j : Fin n,
      ((subregularJordan R n) ^ k) i j =
        if i.1 + k = j.1 ∧ j.1 < n - 1 then 1 else 0 := by
  induction k with
  | zero => omega
  | succ m ih =>
      intro i j
      by_cases hm : m = 0
      · subst hm
        simp [subregularJordan]
      · have hm1 : 1 ≤ m := by omega
        rw [pow_succ, Matrix.mul_apply]
        have hterm : ∀ r : Fin n,
            ((subregularJordan R n) ^ m) i r * subregularJordan R n r j =
              if i.1 + m = r.1 ∧ r.1 < n - 1 ∧ r.1 + 1 = j.1 ∧ j.1 < n - 1 then 1 else 0 := by
          intro r
          rw [ih hm1 i r]
          dsimp [subregularJordan]
          split_ifs <;> simp_all
        simp_rw [hterm]
        by_cases hcond : i.1 + (m + 1) = j.1 ∧ j.1 < n - 1
        · rw [if_pos hcond]
          have hlt : i.1 + m < n := by omega
          rw [Finset.sum_eq_single ⟨i.1 + m, hlt⟩]
          · rw [if_pos (by dsimp only; omega)]
          · intro r _ hr
            rw [if_neg]
            intro h
            apply hr
            exact Fin.ext h.1.symm
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        · rw [if_neg hcond]
          apply Finset.sum_eq_zero
          intro r _
          rw [if_neg]
          omega

end OMA.P_mo_434704

open OMA.S_mo_434704 OMA.P_mo_434704 in
theorem OMA.solution : type_of% @OMA.S_mo_434704.main := by
  intro R _ _ n hn
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    rw [pow_subregularJordan (n - 1) (by omega), Matrix.zero_apply, if_neg]
    omega
  · rw [Matrix.trace]
    apply Finset.sum_eq_zero
    intro i _
    change subregularJordan R n i i = 0
    dsimp [subregularJordan]
    rw [if_neg]
    omega
  · intro hn3 h0
    have h1 : ((subregularJordan R n) ^ (n - 2)) ⟨0, by omega⟩ ⟨n - 2, by omega⟩ = 0 := by
      rw [h0, Matrix.zero_apply]
    rw [pow_subregularJordan (n - 2) (by omega)] at h1
    rw [if_pos (by dsimp; omega)] at h1
    exact one_ne_zero h1
