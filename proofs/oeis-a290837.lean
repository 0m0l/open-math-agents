import OMAStatements.S_oeis_a290837

namespace OMA.S_oeis_a290837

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
    (true, [8191, 8191, 8191, 8191, 8191, 8031, 8191, 8031, 8191, 8191, 8191, 8191, 8191]),
    (true, [8191, 8191, 8191, 8191, 8191, 8127, 8031, 8127, 8191, 8191, 8191, 8191, 8191]),
    (true, [8191, 8191, 8191, 8191, 8191, 8031, 8127, 8031, 8191, 8191, 8191, 8191, 8191]),
    (true, [8191, 8191, 8191, 8191, 8191, 8191, 8191, 8191, 8191, 8191, 8191, 8191, 8191])]

def ix (t : ℕ) : ℕ := if t < 5 then t else 5 + (t - 5) % 1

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

lemma period (t : ℕ) (ht : 5 ≤ t) : state (t + 1) = state t := by
  rw [key, key, show ix (t + 1) = ix t by unfold ix; split_ifs <;> omega]

def bgOf (t : ℕ) : Bool := (stages.getD (5 + (t - 5) % 1) default).1

lemma outside (t : ℕ) (ht : 5 ≤ t) (p : ℤ × ℤ)
    (hp : ¬ (-(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W)) : state t p = bgOf t := by
  rw [key, decode, if_neg hp, ix, if_neg (by omega)]
  rfl

lemma vals : ∀ n ≤ 20, a n = ([1, 1, 5, 15, 7, 63, 127, 255, 511, 1023, 2047, 4095, 8191, 16383, 32767, 65535, 131071, 262143, 524287, 1048575, 2097151] : List ℕ).getD n 0 := by
  intro n hn
  simp only [a, key]
  revert n
  decide +kernel

lemma v0 : a 0 = 1 := vals 0 (by norm_num)
lemma v1 : a 1 = 1 := vals 1 (by norm_num)
lemma v2 : a 2 = 5 := vals 2 (by norm_num)
lemma v3 : a 3 = 15 := vals 3 (by norm_num)
lemma v4 : a 4 = 7 := vals 4 (by norm_num)
lemma v5 : a 5 = 63 := vals 5 (by norm_num)
lemma v6 : a 6 = 127 := vals 6 (by norm_num)
lemma v7 : a 7 = 255 := vals 7 (by norm_num)
lemma v8 : a 8 = 511 := vals 8 (by norm_num)
lemma rel (n : ℕ) (hn : 6 ≤ n) :
    a (n + 1) = 2 ^ 1 * a n + (if bgOf n then ∑ j ∈ Finset.range 1, 2 ^ (1 - 1 - j) else 0) := by
  unfold a
  rw [show n + 1 + 1 = (n + 1) + 1 by ring, Finset.sum_range_add, period n (by omega),
    Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hd' : d < n + 1 := Finset.mem_range.mp hd
    split_ifs
    · rw [← pow_add]; congr 1; omega
    · simp
  · have h : ∀ j ∈ Finset.range 1,
        (if state n (((n + 1 + j : ℕ) : ℤ), ((n + 1 + j : ℕ) : ℤ)) then 2 ^ (n + 1 - (n + 1 + j)) else 0) =
        if bgOf n then 2 ^ (1 - 1 - j) else 0 := by
      intro j _
      rw [outside n (by omega) _ (by unfold W; push_cast; omega),
        show n + 1 - (n + 1 + j) = 1 - 1 - j by omega]
    rw [Finset.sum_congr rfl h]
    cases bgOf n <;> simp

lemma cf0 (m : ℕ) : ((2 : ℚ) - 1) * (a (6 + 1 * m) : ℚ) + 1 = (128 : ℚ) * (2 : ℚ) ^ (1 * m) := by
  have hb : ∀ m, bgOf (6 + 1 * m) = true := by
    intro m
    unfold bgOf
    rw [show (6 + 1 * m - 5) % 1 = 0 by omega]
    rfl
  induction m with
  | zero =>
    rw [show 6 + 1 * 0 = 6 by ring, v6]
    norm_num
  | succ m ih =>
    rw [show 6 + 1 * (m + 1) = (6 + 1 * m) + 1 by ring, rel _ (by omega), hb m, if_pos rfl]
    push_cast
    try simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination (2 : ℚ) ^ 1 * ih

lemma cfn0 (n : ℕ) (h1 : 6 ≤ n) (h2 : n % 1 = 0) : (2 : ℚ) ^ 6 * (((2 : ℚ) - 1) * (a n : ℚ) + 1) = (128 : ℚ) * (2 : ℚ) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 6 + 1 * m := ⟨(n - 6) / 1, by omega⟩
  have h := cf0 m
  rw [pow_add]
  linear_combination (2 : ℚ) ^ 6 * h

lemma gfrec0 (n : ℕ) (hn : 7 ≤ n) : (a n : ℚ) = ((3 : ℚ)) * (a (n - 1) : ℚ) + ((-2 : ℚ)) * (a (n - 2) : ℚ) := by
  rcases Nat.lt_or_ge n 8 with hlt | hge
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8] at *
  · obtain ⟨q, rfl⟩ : ∃ q, n = 8 + q := ⟨n - 8, by omega⟩
    have c0 := cfn0 (8 + q) (by omega) (by omega)
    rw [show 8 + q - 1 = 7 + q by omega]
    have c1 := cfn0 (7 + q) (by omega) (by omega)
    rw [show 8 + q - 2 = 6 + q by omega]
    have c2 := cfn0 (6 + q) (by omega) (by omega)
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, one_mul] at c0 c1 c2 ⊢
    push_cast at c0 c1 c2 ⊢
    linear_combination (1 / ((2 : ℚ) ^ 6 * ((2 : ℚ) - 1))) * c0 + (-((3 : ℚ)) / ((2 : ℚ) ^ 6 * ((2 : ℚ) - 1))) * c1 + (-((-2 : ℚ)) / ((2 : ℚ) ^ 6 * ((2 : ℚ) - 1))) * c2

open PowerSeries in
/-- G.f.: (1 - 2*x + 4*x^2 + 2*x^3 - 28*x^4 + 72*x^5 - 48*x^6) / ((1 - x)*(1 - 2*x)) -/
theorem gf0 : PowerSeries.mk (fun n => (a n : ℚ)) = ((1 - 2*X + 4*X ^ 2 + 2*X ^ 3 - 28*X ^ 4 + 72*X ^ 5 - 48*X ^ 6)) * (((1 - X)*(1 - 2*X)))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq (by simp), show (((1 - X)*(1 - 2*X)) : ℚ⟦X⟧) = 1 - 3 * X ^ 1 + 2 * X ^ 2 by ring]
  ext n
  simp only [mul_sub, mul_add, mul_one, ← map_ofNat (C (R := ℚ)), map_add, map_sub, coeff_C_mul,
    mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_C, coeff_one, coeff_mk]
  rcases Nat.lt_or_ge n 7 with hn | hn
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have hr := gfrec0 _ hn
    simp at hr ⊢
    linear_combination hr

/-- a(n) = 2^(1+n) - 1 for n>4 -/
theorem closed1 (n : ℕ) (hn : 5 ≤ n) : (a n : ℚ) = (((2 : ℚ) ^ (1 + n)) - (1 : ℚ)) := by
  rcases Nat.lt_or_ge n 6 with hlt | hge
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6] at *
  · linear_combination (1 / ((2 : ℚ) ^ 6 * ((2 : ℚ) - 1))) * cfn0 n (by omega) (by omega)

/-- a(n) = 3*a(n-1) - 2*a(n-2) for n>6 -/
theorem recurrence2 (n : ℕ) (hn : 7 ≤ n) : (a n : ℤ) = (((3 : ℤ) * (a (n - 1) : ℤ)) - ((2 : ℤ) * (a (n - 2) : ℤ))) := by
  rcases Nat.lt_or_ge n 8 with hlt | hge
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8] at *
  · qify
    obtain ⟨q, rfl⟩ : ∃ q, n = q + 2 := ⟨n - 2, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.reduceSubDiff]
    linear_combination (1 / ((2 : ℚ) ^ 6 * ((2 : ℚ) - 1))) * cfn0 (q + 2) (by omega) (by omega) + (-((3 : ℚ)) / ((2 : ℚ) ^ 6 * ((2 : ℚ) - 1))) * cfn0 (q + 1) (by omega) (by omega) + (-((-2 : ℚ)) / ((2 : ℚ) ^ 6 * ((2 : ℚ) - 1))) * cfn0 q (by omega) (by omega)

/-! ## The statement's definitions and the bridge -/

open PowerSeries

/-- The site's problem, as stated in `main`. -/
theorem conj : type_of% @main := by
  rw [show A = PowerSeries.mk (fun n => (a n : ℚ)) from rfl]
  exact ⟨gf0,
    fun n hn => (closed1 n (by omega)).trans (by ring),
    fun n hn => (recurrence2 n (by omega)).trans (by ring)⟩

end OMA.S_oeis_a290837

theorem OMA.solution : type_of% @OMA.S_oeis_a290837.main :=
  OMA.S_oeis_a290837.conj
