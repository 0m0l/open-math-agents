import OMAStatements.S_oeis_a279959
-- oeis-a279959: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

namespace OMA.S_oeis_a279959

def W : ℕ := 5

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
  [(false, [0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0]),
    (true, [2047, 2047, 2047, 2047, 2047, 2015, 2047, 2047, 2047, 2047, 2047]),
    (false, [0, 0, 0, 0, 32, 80, 32, 0, 0, 0, 0]),
    (true, [2047, 2047, 2047, 2047, 2015, 1935, 2015, 2047, 2047, 2047, 2047]),
    (false, [0, 0, 0, 32, 32, 248, 32, 32, 0, 0, 0])]

def ix (t : ℕ) : ℕ := if t < 3 then t else 3 + (t - 3) % 2

lemma hok : ((List.range (2 * W + 1)).all fun i => (List.range (2 * W + 1)).all fun j =>
    decode (stages.getD 0 default) (i - W, j - W) == decide (((i : ℤ) - W, (j : ℤ) - W) = (0, 0))) ∧
    ∀ i < 5, ok (stages.getD i default) (stages.getD (ix (i + 1)) default) := by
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

lemma period (t : ℕ) (ht : 3 ≤ t) : state (t + 2) = state t := by
  rw [key, key, show ix (t + 2) = ix t by unfold ix; split_ifs <;> omega]

def bgOf (t : ℕ) : Bool := (stages.getD (3 + (t - 3) % 2) default).1

lemma outside (t : ℕ) (ht : 3 ≤ t) (p : ℤ × ℤ)
    (hp : ¬ (-(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W)) : state t p = bgOf t := by
  rw [key, decode, if_neg hp, ix, if_neg (by omega)]
  rfl

lemma vals : ∀ n ≤ 21, a n = ([1, 10, 10, 1100, 111, 111100, 111, 11111100, 111, 1111111100, 111, 111111111100, 111, 11111111111100, 111, 1111111111111100, 111, 111111111111111100, 111, 11111111111111111100, 111, 1111111111111111111100] : List ℕ).getD n 0 := by
  intro n hn
  simp only [a, key]
  revert n
  decide +kernel

lemma v0 : a 0 = 1 := vals 0 (by norm_num)
lemma v1 : a 1 = 10 := vals 1 (by norm_num)
lemma v2 : a 2 = 10 := vals 2 (by norm_num)
lemma v3 : a 3 = 1100 := vals 3 (by norm_num)
lemma v4 : a 4 = 111 := vals 4 (by norm_num)
lemma v5 : a 5 = 111100 := vals 5 (by norm_num)
lemma v6 : a 6 = 111 := vals 6 (by norm_num)
lemma v7 : a 7 = 11111100 := vals 7 (by norm_num)
lemma v8 : a 8 = 111 := vals 8 (by norm_num)
lemma v9 : a 9 = 1111111100 := vals 9 (by norm_num)
lemma low_form (n : ℕ) :
    a n = ∑ d ∈ Finset.range (n + 1), if state n (-(d : ℤ), 0) then 10 ^ d else 0 := by
  unfold a
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : d < n + 1 := Finset.mem_range.mp hd
  rw [show n + 1 - 1 - d = n - d by omega, show n - (n - d) = d by omega]
  congr 2
  push_cast [show d ≤ n by omega]
  ring

lemma rel (n : ℕ) (hn : 5 ≤ n) :
    a (n + 2) = a n + (if bgOf n then ∑ j ∈ Finset.range 2, 10 ^ (n + 1 + j) else 0) := by
  rw [low_form, low_form, show n + 2 + 1 = (n + 1) + 2 by ring, Finset.sum_range_add,
    period n (by omega)]
  congr 1
  have h : ∀ j ∈ Finset.range 2,
      (if state n (-((n + 1 + j : ℕ) : ℤ), 0) then 10 ^ (n + 1 + j) else 0) =
      if bgOf n then 10 ^ (n + 1 + j) else 0 := by
    intro j _
    rw [outside n (by omega) _ (by unfold W; push_cast; omega)]
  rw [Finset.sum_congr rfl h]
  cases bgOf n <;> simp

lemma cf0 (m : ℕ) : ((10 : ℚ) - 1) * (a (6 + 2 * m) : ℚ) = 0 * (10 : ℚ) ^ (6 + 2 * m + 1) + (999 : ℚ) := by
  have hb : ∀ m, bgOf (6 + 2 * m) = false := by
    intro m
    unfold bgOf
    rw [show (6 + 2 * m - 3) % 2 = 1 by omega]
    rfl
  induction m with
  | zero =>
    rw [show 6 + 2 * 0 = 6 by ring, v6]
    norm_num
  | succ m ih =>
    rw [show 6 + 2 * (m + 1) = (6 + 2 * m) + 2 by ring, rel _ (by omega), hb m, if_neg (by decide)]
    push_cast
    try simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination ih

lemma cfn0 (n : ℕ) (h1 : 5 ≤ n) (h2 : n % 2 = 0) : ((10 : ℚ) - 1) * (a n : ℚ) = 0 * (10 : ℚ) ^ (n + 1) + (999 : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 6 + 2 * m := ⟨(n - 6) / 2, by omega⟩
  exact cf0 m

lemma cf1 (m : ℕ) : ((10 : ℚ) - 1) * (a (5 + 2 * m) : ℚ) = 1 * (10 : ℚ) ^ (5 + 2 * m + 1) + (-100 : ℚ) := by
  have hb : ∀ m, bgOf (5 + 2 * m) = true := by
    intro m
    unfold bgOf
    rw [show (5 + 2 * m - 3) % 2 = 0 by omega]
    rfl
  induction m with
  | zero =>
    rw [show 5 + 2 * 0 = 5 by ring, v5]
    norm_num
  | succ m ih =>
    rw [show 5 + 2 * (m + 1) = (5 + 2 * m) + 2 by ring, rel _ (by omega), hb m, if_pos rfl]
    push_cast
    try simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination ih

lemma cfn1 (n : ℕ) (h1 : 5 ≤ n) (h2 : n % 2 = 1) : ((10 : ℚ) - 1) * (a n : ℚ) = 1 * (10 : ℚ) ^ (n + 1) + (-100 : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 5 + 2 * m := ⟨(n - 5) / 2, by omega⟩
  exact cf1 m

/-- a(n) = 111 for n>2 and even -/
theorem closed0 (n : ℕ) (hn : 3 ≤ n) (hp : n % 2 = 0) : (a n : ℚ) = (111 : ℚ) := by
  rcases Nat.lt_or_ge n 5 with hlt | hge
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5] at *
  · linear_combination (1 / ((10 : ℚ) - 1)) * cfn0 n (by omega) (by omega)

/-- a(n) = 10*(10^n - 10)/9 for n>2 and odd -/
theorem closed1 (n : ℕ) (hn : 3 ≤ n) (hp : n % 2 = 1) : (a n : ℚ) = (((10 : ℚ) * (((10 : ℚ) ^ n) - (10 : ℚ))) / (9 : ℚ)) := by
  rcases Nat.lt_or_ge n 5 with hlt | hge
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5] at *
  · linear_combination (1 / ((10 : ℚ) - 1)) * cfn1 n (by omega) (by omega)

/-- a(n) = 101*a(n-2) - 100*a(n-4) for n>6 -/
theorem recurrence2 (n : ℕ) (hn : 7 ≤ n) : (a n : ℤ) = (((101 : ℤ) * (a (n - 2) : ℤ)) - ((100 : ℤ) * (a (n - 4) : ℤ))) := by
  rcases Nat.lt_or_ge n 9 with hlt | hge
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] at *
  · qify
    obtain ⟨q, rfl⟩ : ∃ q, n = q + 4 := ⟨n - 4, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.reduceSubDiff]
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · linear_combination (1 / ((10 : ℚ) - 1)) * cfn0 (q + 4) (by omega) (by omega) + (-((101 : ℚ)) / ((10 : ℚ) - 1)) * cfn0 (q + 2) (by omega) (by omega) + (-((-100 : ℚ)) / ((10 : ℚ) - 1)) * cfn0 q (by omega) (by omega)
    · linear_combination (1 / ((10 : ℚ) - 1)) * cfn1 (q + 4) (by omega) (by omega) + (-((101 : ℚ)) / ((10 : ℚ) - 1)) * cfn1 (q + 2) (by omega) (by omega) + (-((-100 : ℚ)) / ((10 : ℚ) - 1)) * cfn1 q (by omega) (by omega)

lemma gfrec3 (n : ℕ) (hn : 7 ≤ n) : (a n : ℚ) = ((101 : ℚ)) * (a (n - 2) : ℚ) + ((-100 : ℚ)) * (a (n - 4) : ℚ) := by
  rcases Nat.lt_or_ge n 9 with hlt | hge
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] at *
  · rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
    · obtain ⟨q, rfl⟩ : ∃ q, n = 10 + 2 * q := ⟨(n - 10) / 2, by omega⟩
      have c0 := cfn0 (10 + 2 * q) (by omega) (by omega)
      rw [show 10 + 2 * q - 2 = 8 + 2 * q by omega]
      have c2 := cfn0 (8 + 2 * q) (by omega) (by omega)
      rw [show 10 + 2 * q - 4 = 6 + 2 * q by omega]
      have c4 := cfn0 (6 + 2 * q) (by omega) (by omega)
      simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, one_mul] at c0 c2 c4 ⊢
      push_cast at c0 c2 c4 ⊢
      linear_combination (1 / ((10 : ℚ) - 1)) * c0 + (-((101 : ℚ)) / ((10 : ℚ) - 1)) * c2 + (-((-100 : ℚ)) / ((10 : ℚ) - 1)) * c4
    · obtain ⟨q, rfl⟩ : ∃ q, n = 9 + 2 * q := ⟨(n - 9) / 2, by omega⟩
      have c0 := cfn1 (9 + 2 * q) (by omega) (by omega)
      rw [show 9 + 2 * q - 2 = 7 + 2 * q by omega]
      have c2 := cfn1 (7 + 2 * q) (by omega) (by omega)
      rw [show 9 + 2 * q - 4 = 5 + 2 * q by omega]
      have c4 := cfn1 (5 + 2 * q) (by omega) (by omega)
      simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, one_mul] at c0 c2 c4 ⊢
      push_cast at c0 c2 c4 ⊢
      linear_combination (1 / ((10 : ℚ) - 1)) * c0 + (-((101 : ℚ)) / ((10 : ℚ) - 1)) * c2 + (-((-100 : ℚ)) / ((10 : ℚ) - 1)) * c4

open PowerSeries in
/-- G.f.: (1 + 10*x - 91*x^2 + 90*x^3 - 799*x^4 + 1000*x^5 - 10100*x^6) / ((1 - x)*(1 + x)*(1 - 10*x)*(1 + 10*x)) -/
theorem gf3 : PowerSeries.mk (fun n => (a n : ℚ)) = ((1 + 10*X - 91*X ^ 2 + 90*X ^ 3 - 799*X ^ 4 + 1000*X ^ 5 - 10100*X ^ 6)) * (((1 - X)*(1 + X)*(1 - 10*X)*(1 + 10*X)))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq (by simp), show (((1 - X)*(1 + X)*(1 - 10*X)*(1 + 10*X)) : ℚ⟦X⟧) = 1 - 101 * X ^ 2 + 100 * X ^ 4 by ring]
  ext n
  simp only [mul_sub, mul_add, mul_one, ← map_ofNat (C (R := ℚ)), map_add, map_sub, coeff_C_mul,
    mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_C, coeff_one, coeff_mk]
  rcases Nat.lt_or_ge n 7 with hn | hn
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have hr := gfrec3 _ hn
    simp at hr ⊢
    linear_combination hr

open PowerSeries in
/-! ## The statement's definitions and the bridge -/

open PowerSeries

/-- The site's problem, as stated in `main`. -/
theorem conj : type_of% @main := by
  rw [show A = PowerSeries.mk (fun n => (a n : ℚ)) from rfl]
  exact ⟨fun n hn hp => (closed0 n (by omega) (Nat.even_iff.mp hp)).trans (by ring),
    fun n hn hp => (closed1 n (by omega) (Nat.odd_iff.mp hp)).trans (by ring),
    fun n hn => (recurrence2 n (by omega)).trans (by ring),
    gf3⟩

end OMA.S_oeis_a279959

theorem OMA.solution : type_of% @OMA.S_oeis_a279959.main :=
  OMA.S_oeis_a279959.conj
