import OMAStatements.S_oeis_a278758

namespace OMA.S_oeis_a278758

def W : ℕ := 6

def decode (s : Bool × List ℕ) (p : ℤ × ℤ) : Bool :=
  if -(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W then
    (s.2.getD (p.2 + W).toNat 0).testBit (p.1 + W).toNat
  else s.1

lemma dout (s : Bool × List ℕ) (x y : ℤ) (h : x < -W ∨ W < x ∨ y < -W ∨ W < y) :
    decode s (x, y) = s.1 := if_neg (by dsimp only; omega)

def ok (s s' : Bool × List ℕ) : Bool :=
  (s'.1 == rule s.1 (cond s.1 4 0)) && (List.range (2 * W + 3)).all fun i => (List.range (2 * W + 3)).all fun j =>
    let p : ℤ × ℤ := (i - W - 1, j - W - 1)
    decode s' p == rule (decode s p) ((nbrs p).countP (decode s))

lemma stp {s s' : Bool × List ℕ} (h : ok s s' = true) (x y : ℤ) :
    rule (decode s (x, y)) ((nbrs (x, y)).countP (decode s)) = decode s' (x, y) := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  by_cases hw : -(W : ℤ) - 1 ≤ x ∧ x ≤ W + 1 ∧ -(W : ℤ) - 1 ≤ y ∧ y ≤ W + 1
  · have := h.2 (x + W + 1).toNat (by omega) (y + W + 1).toNat (by omega)
    rwa [show ((x + W + 1).toNat : ℤ) - W - 1 = x by omega,
      show ((y + W + 1).toNat : ℤ) - W - 1 = y by omega, eq_comm] at this
  · simp only [nbrs, List.countP_cons, List.countP_nil, dout s x y (by omega), dout s' x y (by omega),
      dout s (x + 1) y (by omega), dout s (x - 1) y (by omega), dout s x (y + 1) (by omega),
      dout s x (y - 1) (by omega), h.1]
    cases s.1 <;> rfl

def stages : List (Bool × List ℕ) :=
  [(false, [0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 0, 0, 0]),
    (true, [8191, 8191, 8191, 8191, 8191, 8127, 7967, 8127, 8191, 8191, 8191, 8191, 8191]),
    (false, [0, 0, 0, 0, 0, 64, 224, 64, 0, 0, 0, 0, 0]),
    (true, [8191, 8191, 8191, 8191, 8127, 8031, 7855, 8031, 8127, 8191, 8191, 8191, 8191]),
    (false, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
    (true, [8191, 8191, 8191, 8191, 8191, 8191, 8191, 8191, 8191, 8191, 8191, 8191, 8191])]

def ix (t : ℕ) : ℕ := if t < 4 then t else 4 + (t - 4) % 2

lemma hok : ((List.range (2 * W + 1)).all fun i => (List.range (2 * W + 1)).all fun j =>
    decode (stages.getD 0 default) (i - W, j - W) == decide (((i : ℤ) - W, (j : ℤ) - W) = (0, 0))) ∧
    ∀ i < 6, ok (stages.getD i default) (stages.getD (ix (i + 1)) default) := by
  decide +kernel

lemma key (t : ℕ) : state t = decode (stages.getD (ix t) default) := by
  induction t with
  | zero =>
    funext ⟨x, y⟩
    have h := hok.1
    simp only [beq_iff_eq, List.all_eq_true, List.mem_range] at h
    by_cases hw : -(W : ℤ) ≤ x ∧ x ≤ W ∧ -(W : ℤ) ≤ y ∧ y ≤ W
    · have := h (x + W).toNat (by omega) (y + W).toNat (by omega)
      rwa [show ((x + W).toNat : ℤ) - W = x by omega, show ((y + W).toNat : ℤ) - W = y by omega, eq_comm] at this
    · rw [dout _ _ _ (by omega)]
      simp [state, ix, stages]
      omega
  | succ t ih =>
    funext ⟨x, y⟩
    have := stp (hok.2 (ix t) (by unfold ix; split_ifs <;> omega)) x y
    rwa [show ix (ix t + 1) = ix (t + 1) by unfold ix; split_ifs <;> omega, ← ih] at this

lemma period (t : ℕ) (ht : 4 ≤ t) : state (t + 2) = state t := by
  rw [key, key, show ix (t + 2) = ix t by unfold ix; split_ifs <;> omega]

def bgOf (t : ℕ) : Bool := (stages.getD (4 + (t - 4) % 2) default).1

lemma outside (t : ℕ) (ht : 4 ≤ t) (p : ℤ × ℤ)
    (hp : ¬ (-(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W)) : state t p = bgOf t := by
  rw [key, decode, if_neg hp, ix, if_neg (by omega)]
  rfl

lemma vals : ∀ n ≤ 23, a n = ([1, 0, 110, 101, 0, 111111, 0, 11111111, 0, 1111111111, 0, 111111111111, 0, 11111111111111, 0, 1111111111111111, 0, 111111111111111111, 0, 11111111111111111111, 0, 1111111111111111111111, 0, 111111111111111111111111] : List ℕ).getD n 0 := by
  intro n hn
  simp only [a, key]
  revert n
  decide +kernel

lemma v0 : a 0 = 1 := vals 0 (by norm_num)
lemma v1 : a 1 = 0 := vals 1 (by norm_num)
lemma v2 : a 2 = 110 := vals 2 (by norm_num)
lemma v3 : a 3 = 101 := vals 3 (by norm_num)
lemma v4 : a 4 = 0 := vals 4 (by norm_num)
lemma v5 : a 5 = 111111 := vals 5 (by norm_num)
lemma v6 : a 6 = 0 := vals 6 (by norm_num)
lemma v7 : a 7 = 11111111 := vals 7 (by norm_num)
lemma v8 : a 8 = 0 := vals 8 (by norm_num)
lemma v9 : a 9 = 1111111111 := vals 9 (by norm_num)
lemma v10 : a 10 = 0 := vals 10 (by norm_num)

lemma rel (n : ℕ) (hn : 6 ≤ n) :
    a (n + 2) = 10 ^ 2 * a n + (if bgOf n then ∑ j ∈ Finset.range 2, 10 ^ (2 - 1 - j) else 0) := by
  unfold a
  rw [show n + 2 + 1 = (n + 1) + 2 by ring, Finset.sum_range_add, period n (by omega),
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hd' : d < n + 1 := Finset.mem_range.mp hd
    split_ifs
    · rw [← pow_add]; congr 1; omega
    · simp
  · have h : ∀ j ∈ Finset.range 2,
        (if state n (((n + 1 + j : ℕ) : ℤ), 0) then 10 ^ (n + 2 - (n + 1 + j)) else 0) =
        if bgOf n then 10 ^ (2 - 1 - j) else 0 := by
      intro j _
      rw [outside n (by omega) _ (by unfold W; push_cast; omega),
        show n + 2 - (n + 1 + j) = 2 - 1 - j by omega]
    rw [Finset.sum_congr rfl h]
    cases bgOf n <;> simp

lemma cf0 (m : ℕ) : ((10 : ℚ) - 1) * (a (6 + 2 * m) : ℚ) + 0 = (0 : ℚ) * (10 : ℚ) ^ (2 * m) := by
  have hb : ∀ m, bgOf (6 + 2 * m) = false := by
    intro m
    unfold bgOf
    rw [show (6 + 2 * m - 4) % 2 = 0 by omega]
    rfl
  induction m with
  | zero =>
    rw [show 6 + 2 * 0 = 6 by ring, v6]
    norm_num
  | succ m ih =>
    rw [show 6 + 2 * (m + 1) = (6 + 2 * m) + 2 by ring, rel _ (by omega), hb m, if_neg (by decide)]
    push_cast
    try simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination (10 : ℚ) ^ 2 * ih

lemma cfn0 (n : ℕ) (h1 : 6 ≤ n) (h2 : n % 2 = 0) : (10 : ℚ) ^ 6 * (((10 : ℚ) - 1) * (a n : ℚ) + 0) = (0 : ℚ) * (10 : ℚ) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 6 + 2 * m := ⟨(n - 6) / 2, by omega⟩
  have h := cf0 m
  rw [pow_add]
  linear_combination (10 : ℚ) ^ 6 * h

lemma cf1 (m : ℕ) : ((10 : ℚ) - 1) * (a (7 + 2 * m) : ℚ) + 1 = (100000000 : ℚ) * (10 : ℚ) ^ (2 * m) := by
  have hb : ∀ m, bgOf (7 + 2 * m) = true := by
    intro m
    unfold bgOf
    rw [show (7 + 2 * m - 4) % 2 = 1 by omega]
    rfl
  induction m with
  | zero =>
    rw [show 7 + 2 * 0 = 7 by ring, v7]
    norm_num
  | succ m ih =>
    rw [show 7 + 2 * (m + 1) = (7 + 2 * m) + 2 by ring, rel _ (by omega), hb m, if_pos rfl]
    push_cast
    try simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination (10 : ℚ) ^ 2 * ih

lemma cfn1 (n : ℕ) (h1 : 6 ≤ n) (h2 : n % 2 = 1) : (10 : ℚ) ^ 7 * (((10 : ℚ) - 1) * (a n : ℚ) + 1) = (100000000 : ℚ) * (10 : ℚ) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 7 + 2 * m := ⟨(n - 7) / 2, by omega⟩
  have h := cf1 m
  rw [pow_add]
  linear_combination (10 : ℚ) ^ 7 * h

/-- a(n) = 101*a(n-2) - 100*a(n-4) for n > 7 -/
theorem recurrence0 (n : ℕ) (hn : 8 ≤ n) : (a n : ℤ) = (((101 : ℤ) * (a (n - 2) : ℤ)) - ((100 : ℤ) * (a (n - 4) : ℤ))) := by
  rcases Nat.lt_or_ge n 10 with hlt | hge
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10] at *
  · qify
    obtain ⟨q, rfl⟩ : ∃ q, n = q + 4 := ⟨n - 4, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.reduceSubDiff]
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · linear_combination (1 / ((10 : ℚ) ^ 6 * ((10 : ℚ) - 1))) * cfn0 (q + 4) (by omega) (by omega) + (-((101 : ℚ)) / ((10 : ℚ) ^ 6 * ((10 : ℚ) - 1))) * cfn0 (q + 2) (by omega) (by omega) + (-((-100 : ℚ)) / ((10 : ℚ) ^ 6 * ((10 : ℚ) - 1))) * cfn0 q (by omega) (by omega)
    · linear_combination (1 / ((10 : ℚ) ^ 7 * ((10 : ℚ) - 1))) * cfn1 (q + 4) (by omega) (by omega) + (-((101 : ℚ)) / ((10 : ℚ) ^ 7 * ((10 : ℚ) - 1))) * cfn1 (q + 2) (by omega) (by omega) + (-((-100 : ℚ)) / ((10 : ℚ) ^ 7 * ((10 : ℚ) - 1))) * cfn1 q (by omega) (by omega)

open PowerSeries in
/-- G.f.: (-101000*x^7 + 11000*x^6 + 100910*x^5 - 11010*x^4 + 101*x^3 + 9*x^2 + 1)/(100*x^4 - 101*x^2 + 1) -/
theorem gf1 : PowerSeries.mk (fun n => (a n : ℚ)) = ((-101000*X ^ 7 + 11000*X ^ 6 + 100910*X ^ 5 - 11010*X ^ 4 + 101*X ^ 3 + 9*X ^ 2 + 1)) * ((100*X ^ 4 - 101*X ^ 2 + 1))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq (by simp), show ((100*X ^ 4 - 101*X ^ 2 + 1) : ℚ⟦X⟧) = 1 - 101 * X ^ 2 + 100 * X ^ 4 by ring]
  ext n
  simp only [mul_sub, mul_add, mul_one, ← map_ofNat (C (R := ℚ)), map_add, map_sub, coeff_C_mul,
    mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_C, coeff_one, coeff_mk]
  rcases Nat.lt_or_ge n 8 with hn | hn
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have hr := recurrence0 _ hn
    qify at hr
    simp at hr ⊢
    linear_combination hr

/-! ## The statement's definitions and the bridge -/

open PowerSeries

/-- The site's problem, as stated in `main`. -/
theorem conj : type_of% @main := by
  rw [show A = PowerSeries.mk (fun n => (a n : ℚ)) from rfl]
  exact ⟨fun n hn => (recurrence0 n (by omega)).trans (by ring),
    gf1⟩

end OMA.S_oeis_a278758

theorem OMA.solution : type_of% @OMA.S_oeis_a278758.main :=
  OMA.S_oeis_a278758.conj
