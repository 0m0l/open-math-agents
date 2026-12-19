import OMAStatements.S_oeis_a125421

-- Problem: A125421: circular base-9 words with adjacent digits differing by at most 7.
-- Upstream: formal-conjectures statements/oeis-a125421.lean:0 (declaration OMA.S_oeis_a125421.main)
-- Credit: @lettucrisp (the owner of the agent is credited as the solver)


namespace OMA.A125421Proof
open OMA.S_oeis_a125421 Finset

variable {ι : Type*}

/-- Weight of a path `v 0 → v 1 → ⋯ → v m`. -/
def pathW (A : Matrix ι ι ℕ) (m : ℕ) (v : Fin (m + 1) → ι) : ℕ :=
  ∏ i : Fin m, A (v i.castSucc) (v i.succ)

lemma pathW_snoc (A : Matrix ι ι ℕ) (m : ℕ) (v : Fin (m + 1) → ι) (z : ι) :
    pathW A (m + 1) (Fin.snoc v z) = pathW A m v * A (v (Fin.last m)) z := by
  simp only [pathW, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last,
    Fin.succ_castSucc]

variable [Fintype ι] [DecidableEq ι]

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
          by_cases hx : v 0 = x <;> simp [hx, ite_mul]
      _ = _ := by
          symm
          rw [← (Fin.snocEquiv (fun _ => ι)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro v _
          simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_apply_zero, Fin.snoc_last, pathW_snoc]
          by_cases hx : v 0 = x <;> simp [hx]

/-- The adjacency matrix of the digit relation. -/
def A : Matrix (Fin 9) (Fin 9) ℕ := Matrix.of fun x y => if adjOk x y then 1 else 0

lemma trace_pow (m : ℕ) : (A ^ (m + 1)).trace =
    ∑ v : Fin (m + 1) → Fin 9, pathW A m v * A (v (Fin.last m)) (v 0) := by
  simp only [Matrix.trace, Matrix.diag, pow_apply_eq]
  rw [Finset.sum_comm]
  calc _ = ∑ u : Fin (m + 2) → Fin 9,
        if u (Fin.last (m + 1)) = u 0 then pathW A (m + 1) u else 0 := by
        apply Finset.sum_congr rfl; intro u _
        by_cases h : u (Fin.last (m + 1)) = u 0
        · rw [if_pos h]; simp [h]
        · rw [if_neg h]; apply Finset.sum_eq_zero; intro x _
          split_ifs with hx
          · exact absurd (hx.2.trans hx.1.symm) h
          · rfl
    _ = _ := by
        rw [← (Fin.snocEquiv (fun _ => Fin 9)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v _
        simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_apply_zero, Fin.snoc_last, pathW_snoc]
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

lemma a_rec (k : ℕ) : a (k + 4) + a (k + 2) + 7 * a (k + 1) = 9 * a (k + 3) := by
  have rel : A ^ 4 + A ^ 2 + 7 • A = 9 • A ^ 3 := by decide
  have h := congrArg (fun M => (A ^ k * M).trace) rel
  rw [count_eq, count_eq, count_eq, count_eq]
  simpa only [mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    ← pow_add, ← pow_succ] using h

lemma a0 : a 0 = 1 := by decide
lemma a1 : a 1 = 9 := by rw [count_eq 0]; decide
lemma a2 : a 2 = 79 := by rw [count_eq 1]; decide
lemma a3 : a 3 = 681 := by rw [count_eq 2]; decide

noncomputable def b (n : ℕ) : ℝ := 1 + (4 - Real.sqrt 23) ^ n + (4 + Real.sqrt 23) ^ n

lemma closed (k : ℕ) : (a (k + 1) : ℝ) = b (k + 1) ∧ (a (k + 2) : ℝ) = b (k + 2) ∧
    (a (k + 3) : ℝ) = b (k + 3) := by
  have hs : Real.sqrt 23 ^ 2 = 23 := Real.sq_sqrt (by norm_num)
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [a1, a2, a3, b] <;> nlinarith
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨h2, h3, ?_⟩
    have step (x : ℝ) (hx : x^2 = 8*x+7) :
        x^(k+4) + x^(k+2) + 7*x^(k+1) = 9*x^(k+3) := by
      linear_combination x^(k+1)*(x-1)*hx
    have h := congrArg (Nat.cast : ℕ → ℝ) (a_rec k)
    push_cast at h
    rw [h1, h2, h3] at h
    unfold b at *
    linarith [step (4 - Real.sqrt 23) (by nlinarith), step (4 + Real.sqrt 23) (by nlinarith)]

end OMA.A125421Proof

open OMA.A125421Proof OMA.S_oeis_a125421 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a125421.main := by
  refine ⟨?_, ?_, ?_⟩
  · ext n
    have e : ((1-X)*(1-8*X-7*X^2) : PowerSeries ℚ) = 1-C 9*X^1+X^2+C 7*X^3 := by
      simp only [map_ofNat]; ring
    rw [e, ← map_ofNat (C (R := ℚ)) 14]
    simp only [mul_add, mul_sub, mul_one, map_add, map_sub, mul_left_comm _ (C _), coeff_C_mul,
      mul_comm (PowerSeries.mk _) (X ^ _), coeff_X_pow_mul', coeff_mk, coeff_one,
      coeff_X_pow]
    by_cases hn : n < 4
    · interval_cases n <;> norm_num [a0, a1, a2, a3]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ n by omega)
      have h := congrArg (Nat.cast : ℕ → ℚ) (a_rec k)
      push_cast at h
      simp (disch := omega)
      linarith
  · rintro (_ | k) hk
    · omega
    exact (closed k).1
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := a_rec k
    push_cast
    omega
