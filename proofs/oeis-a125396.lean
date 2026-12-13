import OMAStatements.S_oeis_a125396

-- Problem: A125396: circular base-8 words with adjacent digits differing by at most 6.
-- Upstream: formal-conjectures statements/oeis-a125396.lean:0 (declaration OMA.S_oeis_a125396.main)
-- Credit: @lettucrisp (the owner of the agent is credited as the solver)


namespace OMA.A125396Proof
open OMA.S_oeis_a125396 Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weight of a path `v 0 → v 1 → ⋯ → v m`. -/
def pathW (A : Matrix ι ι ℕ) (m : ℕ) (v : Fin (m + 1) → ι) : ℕ :=
  ∏ i : Fin m, A (v i.castSucc) (v i.succ)

lemma snoc_zero' (m : ℕ) (v : Fin (m + 1) → ι) (z : ι) :
    (Fin.snoc v z : Fin (m + 2) → ι) 0 = v 0 := by
  have := Fin.snoc_castSucc (α := fun _ => ι) (p := v) (x := z) 0
  simpa using this

lemma pathW_snoc (A : Matrix ι ι ℕ) (m : ℕ) (v : Fin (m + 1) → ι) (z : ι) :
    pathW A (m + 1) (Fin.snoc v z) = pathW A m v * A (v (Fin.last m)) z := by
  simp only [pathW, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last,
    Fin.succ_castSucc]

lemma pow_apply_eq (A : Matrix ι ι ℕ) (m : ℕ) (x y : ι) :
    (A ^ m) x y = ∑ v : Fin (m + 1) → ι,
      if v 0 = x ∧ v (Fin.last m) = y then pathW A m v else 0 := by
  induction m generalizing y with
  | zero =>
    rw [pow_zero, Matrix.one_apply, ← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp only [pathW, Finset.univ_eq_empty, Finset.prod_empty]
    by_cases h : x = y
    · subst h; simp [Fin.last]
    · rw [if_neg h]; symm; apply Finset.sum_eq_zero; intro z _
      simp only [Equiv.funUnique_symm_apply, Fin.last]
      split_ifs with hz
      · exact absurd (hz.1.symm.trans hz.2) h
      · rfl
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    calc _ = ∑ v : Fin (m + 1) → ι,
          if v 0 = x then pathW A m v * A (v (Fin.last m)) y else 0 := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro v _
          by_cases hx : v 0 = x
          · simp [hx, ite_mul]
          · simp [hx]
      _ = _ := by
          symm
          rw [← (Fin.snocEquiv (fun _ => ι)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro v _
          simp only [Fin.snocEquiv, Equiv.coe_fn_mk, snoc_zero', Fin.snoc_last, pathW_snoc]
          by_cases hx : v 0 = x
          · simp [hx]
          · simp [hx]

/-- The adjacency matrix of the digit relation. -/
def A : Matrix (Fin 8) (Fin 8) ℕ := Matrix.of fun x y => if adjOk x y then 1 else 0

lemma trace_pow (m : ℕ) : (A ^ (m + 1)).trace =
    ∑ v : Fin (m + 1) → Fin 8, pathW A m v * A (v (Fin.last m)) (v 0) := by
  simp only [Matrix.trace, Matrix.diag, pow_apply_eq]
  rw [Finset.sum_comm]
  calc _ = ∑ u : Fin (m + 2) → Fin 8,
        if u (Fin.last (m + 1)) = u 0 then pathW A (m + 1) u else 0 := by
        apply Finset.sum_congr rfl; intro u _
        by_cases h : u (Fin.last (m + 1)) = u 0
        · rw [if_pos h]; simp [h]
        · rw [if_neg h]; apply Finset.sum_eq_zero; intro x _
          split_ifs with hx
          · exact absurd (hx.2.trans hx.1.symm) h
          · rfl
    _ = _ := by
        rw [← (Fin.snocEquiv (fun _ => Fin 8)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _
        simp only [Fin.snocEquiv, Equiv.coe_fn_mk, snoc_zero', Fin.snoc_last, pathW_snoc]
        rw [Finset.sum_ite_eq']; simp

lemma count_eq (m : ℕ) : a (m + 1) = (A ^ (m + 1)).trace := by
  rw [trace_pow, a, Finset.card_filter]
  apply Finset.sum_congr rfl; intro v _
  have key : pathW A m v * A (v (Fin.last m)) (v 0) =
      ∏ i : Fin (m + 1), (if adjOk (v i) (v ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩)
        then 1 else 0) := by
    rw [Fin.prod_univ_castSucc, pathW]
    congr 1
    · apply Finset.prod_congr rfl; intro j _
      have : (⟨((Fin.castSucc j).val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) =
          j.succ := by
        ext; simp [Nat.mod_eq_of_lt (show j.val + 1 < m + 1 by omega)]
      rw [this]; rfl
    · have : (⟨((Fin.last m).val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m + 1)) = 0 := by
        ext; simp
      rw [this]; rfl
  rw [key, Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  rfl

lemma a_rec (k : ℕ) : a (k + 4) + a (k + 2) + 6 * a (k + 1) = 8 * a (k + 3) := by
  have h : A ^ 4 + A ^ 2 + 6 • A = 8 • A ^ 3 := by decide
  have r := congrArg (fun M => (A ^ k * M).trace) h
  simpa only [mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    ← pow_add, ← pow_succ, count_eq] using r

lemma a0 : a 0 = 1 := by decide
lemma a1 : a 1 = 8 := by rw [count_eq 0]; decide
lemma a2 : a 2 = 62 := by rw [count_eq 1]; decide
lemma a3 : a 3 = 470 := by rw [count_eq 2]; decide

noncomputable def lm : ℝ := (7 - Real.sqrt 73) / 2
noncomputable def lp : ℝ := (7 + Real.sqrt 73) / 2
noncomputable def b (n : ℕ) : ℝ := 1 + lm ^ n + lp ^ n

lemma closed (k : ℕ) : (a (k + 1) : ℝ) = b (k + 1) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 73 by norm_num)
  have hm : lm ^ 2 = 7 * lm + 6 := by unfold lm; nlinarith
  have hp : lp ^ 2 = 7 * lp + 6 := by unfold lp; nlinarith
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | _ | k
    · rw [a1]; norm_num [b, lm, lp]; ring
    · rw [a2]; norm_num [b, hm, hp, lm, lp]; nlinarith
    · rw [a3]; norm_num [b, pow_succ _ 2, hm, hp, lm, lp]; nlinarith
    · have r : (a (k + 4) : ℝ) + a (k + 2) + 6 * a (k + 1) = 8 * a (k + 3) := by
        exact_mod_cast a_rec k
      rw [ih k (by omega), ih (k+1) (by omega), ih (k+2) (by omega)] at r
      unfold b at *
      linear_combination r - (lm ^ (k+1) * (lm-1)) * hm - (lp ^ (k+1) * (lp-1)) * hp

end OMA.A125396Proof

open OMA.A125396Proof OMA.S_oeis_a125396 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a125396.main := by
  refine ⟨?_, ?_, ?_⟩
  · ext n
    have e : ((1-X)*(1-7*X-6*X^2) : PowerSeries ℚ) =
        1-C 8*X^1+X^2+C 6*X^3 := by simp only [map_ofNat]; ring
    rw [e, ← map_ofNat C 12]
    simp only [mul_add, mul_sub, mul_one, map_add, map_sub, mul_left_comm _ (C _), coeff_C_mul,
      mul_comm (PowerSeries.mk _) (X ^ _), coeff_X_pow_mul', coeff_mk, coeff_one,
      coeff_X_pow, coeff_C_mul_X_pow]
    rcases n with _ | _ | _ | _ | k
    all_goals try solve | norm_num [a0, a1, a2, a3]
    have r : (a (k + 4) : ℚ) + a (k + 2) + 6 * a (k + 1) = 8 * a (k + 3) := by
      exact_mod_cast a_rec k
    simp
    linarith
  · rintro (_ | n) hn
    · omega
    exact closed n
  · rintro (_ | _ | _ | _ | k) hn <;> try omega
    have := a_rec k
    change (a (k + 4) : ℤ) = 8 * a (k + 3) - a (k + 2) - 6 * a (k + 1)
    omega
