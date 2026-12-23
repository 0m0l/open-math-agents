import OMAStatements.S_oeis_a208556
import Mathlib
-- Credit: @ptc-prover-bot

/-!
Proof idea. The vertical rule (no 0?1 in a column) says: in each column, a 0 in row `i`
forces a 0 in row `i + 2`. The horizontal rule (no 000, no 001) says: in each row, positions
`j, j + 1` are not both 0 whenever `j + 2 < n`. Both rules only couple row 0 with row 2 and
row 1 with row 3, so the count is `T n ^ 2`, where `T n` counts length-`n` words over the
three column states `(0,0), (1,0), (1,1)` of a pair of rows. A first-letter recursion gives
`T (k+1) = 3 J (k+2)` with `J` the Jacobsthal numbers, and `3 J m = 2^m - (-1)^m`.
-/

namespace A208556Proof

open OMA.S_oeis_a208556 PowerSeries Finset

open scoped Classical

abbrev St := Fin 2 × Fin 2

/-- Column state of a pair of rows `(i, i+2)`: a top 0 forces a bottom 0. -/
def Sok (s : St) : Prop := s.1.val = 0 → s.2.val = 0

/-- Consecutive column states: neither row has two consecutive zeros. -/
def ok (s t : St) : Prop := ¬ (s.1.val = 0 ∧ t.1.val = 0) ∧ ¬ (s.2.val = 0 ∧ t.2.val = 0)

/-- A word of column states; the adjacency rule is only imposed when `j + 2 < k`. -/
def Valid {k : ℕ} (v : Fin k → St) : Prop :=
  (∀ j, Sok (v j)) ∧ ∀ j : ℕ, ∀ h : j + 2 < k, ok (v ⟨j, by omega⟩) (v ⟨j + 1, by omega⟩)

lemma valid_cons {k : ℕ} (s : St) (v : Fin (k + 1) → St) :
    Valid (Fin.cons s v : Fin (k + 2) → St) ↔ Sok s ∧ (1 ≤ k → ok s (v 0)) ∧ Valid v := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1 0, fun hk => ?_, fun j => by simpa using h1 j.succ,
      fun j hj => ?_⟩
    · exact h2 0 (by omega)
    · exact h2 (j + 1) (by omega)
  · rintro ⟨hs, h0, hv1, hv2⟩
    refine ⟨fun j => ?_, fun j hj => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) j
      · simpa using hs
      · simpa using hv1 i
    · rcases j with _ | j
      · exact h0 (by omega)
      · exact hv2 j (by omega)

/-- Number of valid words of length `k`. -/
noncomputable def T (k : ℕ) : ℕ := (univ.filter (fun v : Fin k → St => Valid v)).card

/-- Number of valid words of length `k + 1` with first letter `s`. -/
noncomputable def E (k : ℕ) (s : St) : ℕ :=
  (univ.filter (fun v : Fin k → St => Valid (Fin.cons s v : Fin (k + 1) → St))).card

/-- Split the sum over words according to their first letter. -/
lemma sum_cons {k : ℕ} (f : (Fin (k + 1) → St) → ℕ) :
    (∑ v, f v) = ∑ s, ∑ w, f (Fin.cons s w) := by
  rw [← (Fin.consEquiv (fun _ => St)).sum_comp f, Fintype.sum_prod_type]
  rfl

lemma T_succ (k : ℕ) : T (k + 1) = ∑ s, E k s := by
  simp only [T, E, card_filter]
  exact sum_cons _

lemma E_zero (s : St) : E 0 s = if Sok s then 1 else 0 := by
  by_cases hs : Sok s <;> simp [E, Valid, Fin.forall_fin_one, hs]

lemma E_succ (k : ℕ) (s : St) :
    E (k + 1) s = ∑ t, if Sok s ∧ (1 ≤ k → ok s t) then E k t else 0 := by
  simp only [E, card_filter]
  rw [sum_cons]
  refine sum_congr rfl fun t _ => ?_
  simp only [valid_cons, Fin.cons_zero, ← and_assoc]
  simp only [ite_and, sum_ite_irrel, sum_const_zero]

/-- Jacobsthal numbers. -/
def jac : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => jac (n + 1) + 2 * jac n

def jw (k : ℕ) (s : St) : ℕ := if s = (1, 1) then jac (k + 1) else jac k

lemma E_closed (k : ℕ) (s : St) : E (k + 1) s = if Sok s then 3 * jw (k + 1) s else 0 := by
  induction k generalizing s with
  | zero =>
    rw [E_succ]
    simp only [E_zero, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases s <;> simp [Sok, jw, jac]
  | succ k ih =>
    rw [E_succ]
    simp only [ih]
    fin_cases s <;> simp [Fintype.sum_prod_type, Fin.sum_univ_two, Sok, ok, jw, jac]
    all_goals ring

lemma T_closed (k : ℕ) : T (k + 1) = 3 * jac (k + 2) := by
  rw [T_succ]
  rcases k with _ | k
  · simp only [E_zero, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp [Sok, jac]
  · simp only [E_closed, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp [Sok, jw, jac]
    ring

/-! Splitting an array into the two row pairs. -/

section split

variable {n : ℕ}

def pr (x : Fin 4 → Fin n → Fin 2) (a b : Fin 4) : Fin n → St := fun j => (x a j, x b j)

lemma get_le (x : Fin 4 → Fin n → Fin 2) (i j : ℕ) : OMA.S_oeis_a208556.get x i j ≤ 1 := by
  unfold OMA.S_oeis_a208556.get
  split
  · rename_i h
    have := (x ⟨i, h.1⟩ ⟨j, h.2⟩).isLt
    omega
  · omega

/-- The last bit does not affect whether a horizontal pattern is forbidden. -/
private lemma horizontal (a b c : ℕ) (hc : c ≤ 1) :
    ((a, b, c) ≠ (0, 0, 0) ∧ (a, b, c) ≠ (0, 0, 1)) ↔ ¬ (a = 0 ∧ b = 0) := by
  simp only [ne_eq, Prod.mk.injEq]
  omega

/-- The middle bit does not affect whether a vertical pattern is forbidden. -/
private lemma vertical (a b c : ℕ) (hb : b ≤ 1) (hc : c ≤ 1) :
    ((a, b, c) ≠ (0, 0, 1) ∧ (a, b, c) ≠ (0, 1, 1)) ↔ (a = 0 → c = 0) := by
  simp only [ne_eq, Prod.mk.injEq]
  omega

lemma key (x : Fin 4 → Fin n → Fin 2) :
    avoids x = true ↔ Valid (pr x 0 2) ∧ Valid (pr x 1 3) := by
  simp (disch := apply get_le) only [avoids, decide_eq_true_eq, horizontal, vertical]
  have entry (i : Fin 4) (j : Fin n) :
      (x i j).val = OMA.S_oeis_a208556.get x i.val j.val := by
    simp [OMA.S_oeis_a208556.get, i.isLt, j.isLt]
  -- Expand the four row indices and express both sides with the same array access.
  simp only [Valid, Sok, ok, pr, entry, Fin.forall_iff, forall_and,
    Nat.reduceSub, Nat.lt_sub_iff_add_lt, Nat.forall_lt_succ_right, Nat.not_lt_zero,
    IsEmpty.forall_iff, forall_const, true_and]
  tauto

def splitEquiv (n : ℕ) : (Fin 4 → Fin n → Fin 2) ≃ (Fin n → St) × (Fin n → St) where
  toFun x := (pr x 0 2, pr x 1 3)
  invFun p := ![fun j => (p.1 j).1, fun j => (p.2 j).1, fun j => (p.1 j).2, fun j => (p.2 j).2]
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv p := rfl

lemma card_split (n : ℕ) :
    ((univ : Finset (Fin 4 → Fin n → Fin 2)).filter (fun x => avoids x)).card = T n ^ 2 := by
  rw [card_equiv (splitEquiv n)
    (t := (univ.filter fun v : Fin n → St => Valid v) ×ˢ (univ.filter fun v : Fin n → St => Valid v))]
  · rw [card_product, T, sq]
  · intro x
    simp only [mem_filter, mem_univ, true_and, mem_product, key]
    exact Iff.rfl

end split

lemma jac_closed : ∀ m : ℕ, 3 * (jac m : ℚ) = 2 ^ m - (-1) ^ m
  | 0 => by simp [jac]
  | 1 => by norm_num [jac]
  | m + 2 => by
    have h1 := jac_closed (m + 1)
    have h0 := jac_closed m
    rw [jac]
    push_cast
    linear_combination h1 + 2 * h0

lemma a_val (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = (2 ^ (n + 1) - (-1) ^ (n + 1)) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [a, card_split, T_closed]
  push_cast
  rw [jac_closed]

lemma a_val' (m : ℕ) : (a (m + 1) : ℚ) = 4 * 4 ^ (m + 1) + 4 * (-2) ^ (m + 1) + 1 := by
  rw [a_val (m + 1) (by omega), neg_pow (2 : ℚ) (m + 1),
    show (4 : ℚ) ^ (m + 1) = (2 ^ (m + 1)) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  have h1 : ((-1 : ℚ) ^ (m + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  linear_combination h1

lemma geom (r : ℚ) : mk (fun n => r ^ n) * (1 - C r * X) = 1 := by
  ext n
  rw [mul_sub, mul_one, ← mul_assoc, map_sub]
  rcases n with _ | n
  · simp
  · rw [coeff_succ_mul_X, mul_comm, coeff_C_mul]
    simp [pow_succ, coeff_one]
    ring

lemma gf : PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) *
    ((1 - X) * (1 + 2 * X) * (1 - 4 * X) : PowerSeries ℚ) = 9 * X * (1 + 6 * X - 8 * X ^ 2) := by
  have hA : mk (fun n => (4 : ℚ) ^ n) * (1 - 4 * X) = 1 := by
    have := geom 4
    rwa [show (C (4 : ℚ) : PowerSeries ℚ) = 4 from map_ofNat C 4] at this
  have hB : mk (fun n => (-2 : ℚ) ^ n) * (1 + 2 * X) = 1 := by
    have := geom (-2)
    rwa [map_neg, show (C (2 : ℚ) : PowerSeries ℚ) = 2 from map_ofNat C 2, neg_mul,
      sub_neg_eq_add] at this
  have hG : mk (fun n => (1 : ℚ) ^ n) * (1 - X) = 1 := by
    have := geom 1
    rwa [map_one, one_mul] at this
  have hF : PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) =
      4 * mk (fun n => (4 : ℚ) ^ n) + 4 * mk (fun n => (-2 : ℚ) ^ n) +
        mk (fun n => (1 : ℚ) ^ n) - 9 := by
    rw [show (4 : PowerSeries ℚ) = C 4 from (map_ofNat C 4).symm,
      show (9 : PowerSeries ℚ) = C 9 from (map_ofNat C 9).symm]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mk, coeff_C]
    rcases n with _ | m
    · norm_num
    · simp only [show ¬ (m + 1 < 1) by omega, if_false, a_val', one_pow, Nat.add_one_ne_zero]
      ring
  rw [hF]
  linear_combination (4 * (1 - X) * (1 + 2 * X)) * hA + (4 * (1 - X) * (1 - 4 * X)) * hB +
    ((1 + 2 * X) * (1 - 4 * X)) * hG

end A208556Proof

open A208556Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a208556.main := by
  refine ⟨gf, fun n hn he => ?_, fun n hn ho => ?_⟩
  · rw [a_val n hn, Odd.neg_one_pow he.add_one]
    ring
  · rw [a_val n hn, Even.neg_one_pow ho.add_one]
