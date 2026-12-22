import OMAStatements.S_mo_481790

namespace Proof_S_mo_481790

open OMA.S_mo_481790
open scoped BigOperators Matrix

private theorem degree_bounds {n : ℕ} (i : Fin n) :
    0 < degree n i ∧ degree n i ≤ 2 := by
  unfold degree
  split_ifs <;> norm_num

private theorem degree_eq {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    degree n i = (if i.val + 1 < n then 1 else 0) + (if i.val = 0 then 0 else 1) := by
  have hi := i.isLt
  unfold degree
  split_ifs <;> norm_num <;> omega

private theorem sum_val_indicator {n : ℕ} (k : ℕ) :
    (∑ i : Fin n, if i.val = k then (1 : ℝ) else 0) = if k < n then 1 else 0 := by
  by_cases hk : k < n
  · let a : Fin n := ⟨k, hk⟩
    have ha (i : Fin n) : i.val = k ↔ i = a :=
      ⟨fun h => Fin.ext h, congrArg Fin.val⟩
    simp [ha, hk]
  · have hne (i : Fin n) : i.val ≠ k := by
      have hi := i.isLt
      omega
    simp [hne, hk]

private theorem transition_nonneg {n : ℕ} (i j : Fin n) : 0 ≤ transition n i j := by
  unfold transition
  split_ifs
  · exact inv_nonneg.mpr (degree_bounds i).1.le
  · exact le_rfl

private theorem transition_row_sum {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ∑ j, transition n i j = 1 := by
  have hleft : (∑ j : Fin n, if j.val + 1 = i.val then (1 : ℝ) else 0) =
      if i.val = 0 then 0 else 1 := by
    by_cases hi : i.val = 0
    · simp [hi]
    · have heq (j : Fin n) : j.val + 1 = i.val ↔ j.val = i.val - 1 := by omega
      have hib := i.isLt
      simp only [heq, sum_val_indicator, if_pos (show i.val - 1 < n by omega), if_neg hi]
  calc
    ∑ j, transition n i j =
        (∑ j : Fin n, ((if j.val = i.val + 1 then (1 : ℝ) else 0) +
          (if j.val + 1 = i.val then 1 else 0))) * (degree n i)⁻¹ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      unfold transition
      by_cases h₁ : j.val = i.val + 1 <;> by_cases h₂ : j.val + 1 = i.val
      · omega
      · rw [if_pos (Or.inl h₁.symm), if_pos h₁, if_neg h₂, add_zero, one_mul]
      · rw [if_pos (Or.inr h₂), if_neg h₁, if_pos h₂, zero_add, one_mul]
      · rw [if_neg (not_or.mpr ⟨Ne.symm h₁, h₂⟩), if_neg h₁, if_neg h₂, add_zero, zero_mul]
    _ = degree n i * (degree n i)⁻¹ := by
      rw [Finset.sum_add_distrib, sum_val_indicator, hleft, ← degree_eq hn i]
    _ = 1 := mul_inv_cancel₀ (degree_bounds i).1.ne'

/-- The degree-weighted sum counts one contribution from each endpoint of each edge. -/
private theorem sum_mul_degree {m : ℕ} (hm : 1 ≤ m) (f : Fin (m + 1) → ℝ) :
    (∑ i, f i * degree (m + 1) i) = ∑ i : Fin m, (f i.castSucc + f i.succ) := by
  simp_rw [degree_eq (n := m + 1) (by omega), mul_add, Finset.sum_add_distrib]
  rw [Fin.sum_univ_castSucc (fun i => f i * (if i.val + 1 < m + 1 then 1 else 0)),
    Fin.sum_univ_succ (fun i => f i * (if i.val = 0 then 0 else 1))]
  simp

private noncomputable def paritySign (k : ℕ) : ℝ := (-1) ^ k

private theorem paritySign_succ (k : ℕ) : paritySign (k + 1) = -paritySign k := by
  simp [paritySign, pow_succ]

private theorem paritySign_abs (k : ℕ) : |paritySign k| = 1 := by
  simp [paritySign, abs_pow]

private theorem stationary_sum {n : ℕ} (hn : 2 ≤ n) : ∑ i, stationary n i = 1 := by
  cases n with
  | zero => omega
  | succ m =>
    have hm : 1 ≤ m := by omega
    have hdeg : (∑ i, degree (m + 1) i) = 2 * (m : ℝ) := by
      simpa [two_mul] using (sum_mul_degree hm (fun _ => (1 : ℝ)))
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    simp [stationary, ← Finset.sum_div, hdeg, hm0]

private theorem stationary_signed_sum {n : ℕ} (hn : 2 ≤ n) :
    ∑ i, stationary n i * paritySign i.val = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    have hm : 1 ≤ m := by omega
    calc
      ∑ i, stationary (m + 1) i * paritySign i.val =
          (∑ i : Fin (m + 1), paritySign i.val * degree (m + 1) i) /
            (2 * ((m + 1 - 1 : ℕ) : ℝ)) := by
        simp only [stationary, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_comm, mul_div_assoc]
      _ = 0 := by
        rw [sum_mul_degree hm]
        simp [paritySign_succ]

private theorem paritySign_flip {n : ℕ} {i j : Fin n}
    (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) : paritySign j.val = -paritySign i.val := by
  rcases h with h | h
  · rw [← h, paritySign_succ]
  · rw [← h, paritySign_succ, neg_neg]

private theorem transition_signed_sum {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ∑ j, transition n i j * paritySign j.val = -paritySign i.val := by
  calc
    ∑ j, transition n i j * paritySign j.val =
        ∑ j, transition n i j * (-paritySign i.val) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold transition
      split_ifs with h
      · rw [paritySign_flip h]
      · simp
    _ = -paritySign i.val := by rw [← Finset.sum_mul, transition_row_sum hn, one_mul]

/-- Each step reverses the sign of the alternating vector. -/
private theorem transition_pow_sign {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    (transition n ^ t) *ᵥ (fun i => paritySign i.val) =
      fun i => paritySign t * paritySign i.val := by
  induction t with
  | zero => simp [paritySign]
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    funext i
    change (∑ j, transition n i j * (paritySign t * paritySign j.val)) =
      paritySign (t + 1) * paritySign i.val
    calc
      ∑ j, transition n i j * (paritySign t * paritySign j.val) =
          paritySign t * (∑ j, transition n i j * paritySign j.val) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = paritySign (t + 1) * paritySign i.val := by
        rw [transition_signed_sum hn, paritySign_succ, mul_neg, neg_mul]

private theorem endpoint_distance {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    1 ≤ ∑ j, |(transition n ^ t) ⟨0, by omega⟩ j - stationary n j| := by
  let i : Fin n := ⟨0, by omega⟩
  have hs : (∑ j, ((transition n ^ t) i j - stationary n j) * paritySign j.val) =
      paritySign t := by
    simp only [sub_mul, Finset.sum_sub_distrib, stationary_signed_sum hn, sub_zero]
    have he := congrFun (transition_pow_sign hn t) i
    change (∑ j, (transition n ^ t) i j * paritySign j.val) =
      paritySign t * paritySign 0 at he
    simpa [paritySign] using he
  calc
    1 = |∑ j, ((transition n ^ t) i j - stationary n j) * paritySign j.val| := by
      rw [hs, paritySign_abs]
    _ ≤ ∑ j, |((transition n ^ t) i j - stationary n j) * paritySign j.val| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |(transition n ^ t) i j - stationary n j| := by
      simp only [abs_mul, paritySign_abs, mul_one]

private theorem transition_sq_nonneg {n : ℕ} (i j : Fin n) :
    0 ≤ (transition n ^ 2) i j := by
  rw [pow_two, Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (transition_nonneg i k) (transition_nonneg k j)

/-- Each target has at most one endpoint neighbor, reached with probability at most one half. -/
private theorem transition_sq_le {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) :
    (transition n ^ 2) i j ≤ 3 / 4 := by
  let exceptional (k : Fin n) :=
    (k.val = 0 ∨ k.val + 1 = n) ∧ (k.val + 1 = j.val ∨ j.val + 1 = k.val)
  have huniq {a b : Fin n} (ha : exceptional a) (hb : exceptional b) : a = b := by
    have hj := j.isLt
    obtain ⟨ha₁, ha₂⟩ := ha
    obtain ⟨hb₁, hb₂⟩ := hb
    apply Fin.ext
    omega
  have hentry (k : Fin n) : transition n k j ≤ 1 / 2 + (if exceptional k then 1 / 2 else 0) := by
    by_cases h₁ : k.val = 0 ∨ k.val + 1 = n <;>
      by_cases h₂ : k.val + 1 = j.val ∨ j.val + 1 = k.val <;>
      norm_num [transition, degree, exceptional, h₁, h₂]
  have hterm (k : Fin n) (hk : exceptional k) : transition n i k ≤ 1 / 2 := by
    obtain ⟨hk₁, _⟩ := hk
    have hi := i.isLt
    unfold transition
    split_ifs with h
    · have hnot : ¬ (i.val = 0 ∨ i.val + 1 = n) := by omega
      norm_num [degree, hnot]
    · norm_num
  have hsum : (∑ k, transition n i k * (if exceptional k then 1 / 2 else 0)) ≤ 1 / 4 := by
    by_cases hex : ∃ k, exceptional k
    · obtain ⟨k, hk⟩ := hex
      rw [Finset.sum_eq_single k]
      · simp only [if_pos hk]
        linarith [hterm k hk]
      · intro a _ ha
        simp [show ¬ exceptional a from fun he => ha (huniq he hk)]
      · simp
    · have hnone (k : Fin n) : ¬ exceptional k := fun hk => hex ⟨k, hk⟩
      norm_num [hnone]
  calc
    (transition n ^ 2) i j = ∑ k, transition n i k * transition n k j := by
      rw [pow_two, Matrix.mul_apply]
    _ ≤ ∑ k, transition n i k * (1 / 2 + (if exceptional k then 1 / 2 else 0)) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hentry k) (transition_nonneg i k)
    _ ≤ 3 / 4 := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        transition_row_sum (show 2 ≤ n by omega)]
      linarith

private theorem transition_sq_row_sum {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ∑ j, (transition n ^ 2) i j = 1 := by
  simp only [pow_two, Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, transition_row_sum hn, mul_one]

private theorem two_step_distance {n : ℕ} (hn : 21 ≤ n) (μ : Fin n → ℝ) (hμ : probVec μ) :
    ∑ j, ((μ ᵥ* (transition n)^2) j - stationary n j)^2 < (9 / 10 : ℝ)^2 := by
  let q := μ ᵥ* (transition n)^2
  have hq (j : Fin n) : 0 ≤ q j := by
    change 0 ≤ ∑ i, μ i * (transition n ^ 2) i j
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ.1 i) (transition_sq_nonneg i j)
  have hq_sum : ∑ j, q j = 1 := by
    change (∑ j, ∑ i, μ i * (transition n ^ 2) i j) = 1
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, transition_sq_row_sum (show 2 ≤ n by omega), mul_one, hμ.2]
  have hq_le (j : Fin n) : q j ≤ 3 / 4 := calc
    q j = ∑ i, μ i * (transition n ^ 2) i j := rfl
    _ ≤ ∑ i, μ i * (3 / 4) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (transition_sq_le (show 4 ≤ n by omega) i j) (hμ.1 i)
    _ = 3 / 4 := by rw [← Finset.sum_mul, hμ.2, one_mul]
  have hn' : (20 : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast (show 20 ≤ n - 1 by omega)
  have hden : 0 < (2 : ℝ) * (n - 1 : ℕ) := by linarith
  have hstat (j : Fin n) : 0 ≤ stationary n j := div_nonneg (degree_bounds j).1.le hden.le
  have hstat_le (j : Fin n) : stationary n j ≤ 1 / 20 := by
    apply (div_le_iff₀ hden).2
    linarith [(degree_bounds j).2]
  calc
    ∑ j, (q j - stationary n j)^2 ≤
        ∑ j, ((3 / 4 : ℝ) * q j + (1 / 20 : ℝ) * stationary n j) := by
      apply Finset.sum_le_sum
      intro j _
      nlinarith [mul_nonneg (hq j) (hstat j),
        mul_nonneg (hq j) (sub_nonneg.mpr (hq_le j)),
        mul_nonneg (hstat j) (sub_nonneg.mpr (hstat_le j))]
    _ = (4 / 5 : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq_sum,
        stationary_sum (show 2 ≤ n by omega)]
      norm_num
    _ < (9 / 10 : ℝ)^2 := by norm_num

end Proof_S_mo_481790

theorem OMA.solution : type_of% @OMA.S_mo_481790.main := by
  exact ⟨fun _ => Proof_S_mo_481790.endpoint_distance,
    fun _ => Proof_S_mo_481790.two_step_distance⟩
