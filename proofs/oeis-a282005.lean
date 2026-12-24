import OMAStatements.S_oeis_a282005

namespace OMA.S_oeis_a282005

def W : ℕ := 3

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
  [(false, [0, 0, 0, 8, 0, 0, 0]),
    (true, [127, 127, 127, 119, 127, 127, 127]),
    (false, [0, 0, 8, 28, 8, 0, 0])]

def ix (t : ℕ) : ℕ := if t < 1 then t else 1 + (t - 1) % 2

lemma hok : ((List.range (2 * W + 1)).all fun i => (List.range (2 * W + 1)).all fun j =>
    decode (stages.getD 0 default) (i - W, j - W) == decide (((i : ℤ) - W, (j : ℤ) - W) = (0, 0))) ∧
    ∀ i < 3, ok (stages.getD i default) (stages.getD (ix (i + 1)) default) := by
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

lemma period (t : ℕ) (ht : 1 ≤ t) : state (t + 2) = state t := by
  rw [key, key, show ix (t + 2) = ix t by unfold ix; split_ifs <;> omega]

def bgOf (t : ℕ) : Bool := (stages.getD (1 + (t - 1) % 2) default).1

lemma outside (t : ℕ) (ht : 1 ≤ t) (p : ℤ × ℤ)
    (hp : ¬ (-(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W)) : state t p = bgOf t := by
  rw [key, decode, if_neg hp, ix, if_neg (by omega)]
  rfl

lemma vals : ∀ n ≤ 17, a n = ([1, 1, 6, 7, 24, 31, 96, 127, 384, 511, 1536, 2047, 6144, 8191, 24576, 32767, 98304, 131071] : List ℕ).getD n 0 := by
  intro n hn
  simp only [a, key]
  revert n
  decide +kernel

lemma v0 : a 0 = 1 := vals 0 (by norm_num)
lemma v1 : a 1 = 1 := vals 1 (by norm_num)
lemma v2 : a 2 = 6 := vals 2 (by norm_num)
lemma v3 : a 3 = 7 := vals 3 (by norm_num)
lemma v4 : a 4 = 24 := vals 4 (by norm_num)
lemma v5 : a 5 = 31 := vals 5 (by norm_num)
lemma v6 : a 6 = 96 := vals 6 (by norm_num)
lemma v7 : a 7 = 127 := vals 7 (by norm_num)

lemma rel (n : ℕ) (hn : 3 ≤ n) :
    a (n + 2) = 2 ^ 2 * a n + (if bgOf n then ∑ j ∈ Finset.range 2, 2 ^ (2 - 1 - j) else 0) := by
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
        (if state n (((n + 1 + j : ℕ) : ℤ), 0) then 2 ^ (n + 2 - (n + 1 + j)) else 0) =
        if bgOf n then 2 ^ (2 - 1 - j) else 0 := by
      intro j _
      rw [outside n (by omega) _ (by unfold W; push_cast; omega),
        show n + 2 - (n + 1 + j) = 2 - 1 - j by omega]
    rw [Finset.sum_congr rfl h]
    cases bgOf n <;> simp

lemma cf0 (m : ℕ) : ((2 : ℚ) - 1) * (a (4 + 2 * m) : ℚ) + 0 = (24 : ℚ) * (2 : ℚ) ^ (2 * m) := by
  have hb : ∀ m, bgOf (4 + 2 * m) = false := by
    intro m
    unfold bgOf
    rw [show (4 + 2 * m - 1) % 2 = 1 by omega]
    rfl
  induction m with
  | zero =>
    rw [show 4 + 2 * 0 = 4 by ring, v4]
    norm_num
  | succ m ih =>
    rw [show 4 + 2 * (m + 1) = (4 + 2 * m) + 2 by ring, rel _ (by omega), hb m, if_neg (by decide)]
    push_cast
    try simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination (2 : ℚ) ^ 2 * ih

lemma cfn0 (n : ℕ) (h1 : 3 ≤ n) (h2 : n % 2 = 0) : (2 : ℚ) ^ 4 * (((2 : ℚ) - 1) * (a n : ℚ) + 0) = (24 : ℚ) * (2 : ℚ) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 + 2 * m := ⟨(n - 4) / 2, by omega⟩
  have h := cf0 m
  rw [pow_add]
  linear_combination (2 : ℚ) ^ 4 * h

lemma cf1 (m : ℕ) : ((2 : ℚ) - 1) * (a (3 + 2 * m) : ℚ) + 1 = (8 : ℚ) * (2 : ℚ) ^ (2 * m) := by
  have hb : ∀ m, bgOf (3 + 2 * m) = true := by
    intro m
    unfold bgOf
    rw [show (3 + 2 * m - 1) % 2 = 0 by omega]
    rfl
  induction m with
  | zero =>
    rw [show 3 + 2 * 0 = 3 by ring, v3]
    norm_num
  | succ m ih =>
    rw [show 3 + 2 * (m + 1) = (3 + 2 * m) + 2 by ring, rel _ (by omega), hb m, if_pos rfl]
    push_cast
    try simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination (2 : ℚ) ^ 2 * ih

lemma cfn1 (n : ℕ) (h1 : 3 ≤ n) (h2 : n % 2 = 1) : (2 : ℚ) ^ 3 * (((2 : ℚ) - 1) * (a n : ℚ) + 1) = (8 : ℚ) * (2 : ℚ) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 3 + 2 * m := ⟨(n - 3) / 2, by omega⟩
  have h := cf1 m
  rw [pow_add]
  linear_combination (2 : ℚ) ^ 3 * h

/-- a(n) = 3*2^n/2 for n>0 and even -/
theorem closed0 (n : ℕ) (hn : 1 ≤ n) (hp : n % 2 = 0) : (a n : ℚ) = (((3 : ℚ) * ((2 : ℚ) ^ n)) / (2 : ℚ)) := by
  rcases Nat.lt_or_ge n 3 with hlt | hge
  · interval_cases n <;> norm_num [v0, v1, v2, v3] at *
  · linear_combination (1 / ((2 : ℚ) ^ 4 * ((2 : ℚ) - 1))) * cfn0 n (by omega) (by omega)

/-- a(n) = 2^n-1 for n odd -/
theorem closed1 (n : ℕ) (hp : n % 2 = 1) : (a n : ℚ) = (((2 : ℚ) ^ n) - (1 : ℚ)) := by
  rcases Nat.lt_or_ge n 3 with hlt | hge
  · interval_cases n <;> norm_num [v0, v1, v2, v3] at *
  · linear_combination (1 / ((2 : ℚ) ^ 3 * ((2 : ℚ) - 1))) * cfn1 n (by omega) (by omega)

/-- a(n) = 5*a(n-2) - 4*a(n-4) for n>4 -/
theorem recurrence2 (n : ℕ) (hn : 5 ≤ n) : (a n : ℤ) = (((5 : ℤ) * (a (n - 2) : ℤ)) - ((4 : ℤ) * (a (n - 4) : ℤ))) := by
  rcases Nat.lt_or_ge n 7 with hlt | hge
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7] at *
  · qify
    obtain ⟨q, rfl⟩ : ∃ q, n = q + 4 := ⟨n - 4, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.reduceSubDiff]
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · linear_combination (1 / ((2 : ℚ) ^ 4 * ((2 : ℚ) - 1))) * cfn0 (q + 4) (by omega) (by omega) + (-((5 : ℚ)) / ((2 : ℚ) ^ 4 * ((2 : ℚ) - 1))) * cfn0 (q + 2) (by omega) (by omega) + (-((-4 : ℚ)) / ((2 : ℚ) ^ 4 * ((2 : ℚ) - 1))) * cfn0 q (by omega) (by omega)
    · linear_combination (1 / ((2 : ℚ) ^ 3 * ((2 : ℚ) - 1))) * cfn1 (q + 4) (by omega) (by omega) + (-((5 : ℚ)) / ((2 : ℚ) ^ 3 * ((2 : ℚ) - 1))) * cfn1 (q + 2) (by omega) (by omega) + (-((-4 : ℚ)) / ((2 : ℚ) ^ 3 * ((2 : ℚ) - 1))) * cfn1 q (by omega) (by omega)

open PowerSeries in
/-- G.f.: (1 + x - x^2)*(1 + 2*x^2) / ((1 - x)*(1 + x)*(1 - 2*x)*(1 + 2*x)) -/
theorem gf3 : PowerSeries.mk (fun n => (a n : ℚ)) = ((1 + X - X ^ 2)*(1 + 2*X ^ 2)) * (((1 - X)*(1 + X)*(1 - 2*X)*(1 + 2*X)))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq (by simp), show (((1 - X)*(1 + X)*(1 - 2*X)*(1 + 2*X)) : ℚ⟦X⟧) = 1 - 5 * X ^ 2 + 4 * X ^ 4 by ring]
  ext n
  simp only [mul_sub, mul_add, mul_one, ← map_ofNat (C (R := ℚ)), map_add, map_sub, coeff_C_mul,
    mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_C, coeff_one, coeff_mk]
  rcases Nat.lt_or_ge n 5 with hn | hn
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have hr := recurrence2 _ hn
    qify at hr
    simp at hr ⊢
    linear_combination hr

/-! ## The statement's definitions and the bridge -/

open PowerSeries

/-- The site's problem, as stated in `main`. -/
theorem conj : type_of% @main := by
  rw [show A = PowerSeries.mk (fun n => (a n : ℚ)) from rfl]
  exact ⟨fun n hn hp => (closed0 n (by omega) (Nat.even_iff.mp hp)).trans (by ring),
    fun n hp => (closed1 n (Nat.odd_iff.mp hp)).trans (by ring),
    fun n hn => (recurrence2 n (by omega)).trans (by ring),
    gf3⟩

end OMA.S_oeis_a282005

theorem OMA.solution : type_of% @OMA.S_oeis_a282005.main :=
  OMA.S_oeis_a282005.conj
