import OMAStatements.S_oeis_a283505

namespace OMA.S_oeis_a283505

def W : ℕ := 4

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
  [(false, [0, 0, 0, 0, 16, 0, 0, 0, 0]),
    (true, [511, 511, 511, 495, 455, 495, 511, 511, 511]),
    (true, [511, 511, 511, 455, 471, 455, 511, 511, 511]),
    (true, [511, 511, 511, 455, 455, 455, 511, 511, 511])]

def ix (t : ℕ) : ℕ := if t < 2 then t else 2 + (t - 2) % 2

lemma hok : ((List.range (2 * W + 1)).all fun i => (List.range (2 * W + 1)).all fun j =>
    decode (stages.getD 0 default) (i - W, j - W) == decide (((i : ℤ) - W, (j : ℤ) - W) = (0, 0))) ∧
    ∀ i < 4, ok (stages.getD i default) (stages.getD (ix (i + 1)) default) := by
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

lemma period (t : ℕ) (ht : 2 ≤ t) : state (t + 2) = state t := by
  rw [key, key, show ix (t + 2) = ix t by unfold ix; split_ifs <;> omega]

def bgOf (t : ℕ) : Bool := (stages.getD (2 + (t - 2) % 2) default).1

lemma outside (t : ℕ) (ht : 2 ≤ t) (p : ℤ × ℤ)
    (hp : ¬ (-(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W)) : state t p = bgOf t := by
  rw [key, decode, if_neg hp, ix, if_neg (by omega)]
  rfl

lemma vals : ∀ n ≤ 16, a n = ([1, 0, 101, 11, 10111, 1111, 1011111, 111111, 101111111, 11111111, 10111111111, 1111111111, 1011111111111, 111111111111, 101111111111111, 11111111111111, 10111111111111111] : List ℕ).getD n 0 := by
  intro n hn
  simp only [a, key]
  revert n
  decide +kernel

lemma v0 : a 0 = 1 := vals 0 (by norm_num)
lemma v1 : a 1 = 0 := vals 1 (by norm_num)
lemma v2 : a 2 = 101 := vals 2 (by norm_num)
lemma v3 : a 3 = 11 := vals 3 (by norm_num)
lemma v4 : a 4 = 10111 := vals 4 (by norm_num)
lemma v5 : a 5 = 1111 := vals 5 (by norm_num)
lemma v6 : a 6 = 1011111 := vals 6 (by norm_num)
lemma v7 : a 7 = 111111 := vals 7 (by norm_num)

lemma rel (n : ℕ) (hn : 4 ≤ n) :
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

lemma cf0 (m : ℕ) : ((10 : ℚ) - 1) * (a (4 + 2 * m) : ℚ) + 1 = (91000 : ℚ) * (10 : ℚ) ^ (2 * m) := by
  have hb : ∀ m, bgOf (4 + 2 * m) = true := by
    intro m
    unfold bgOf
    rw [show (4 + 2 * m - 2) % 2 = 0 by omega]
    rfl
  induction m with
  | zero =>
    rw [show 4 + 2 * 0 = 4 by ring, v4]
    norm_num
  | succ m ih =>
    rw [show 4 + 2 * (m + 1) = (4 + 2 * m) + 2 by ring, rel _ (by omega), hb m, if_pos rfl]
    push_cast
    try simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination (10 : ℚ) ^ 2 * ih

lemma cfn0 (n : ℕ) (h1 : 4 ≤ n) (h2 : n % 2 = 0) : (10 : ℚ) ^ 4 * (((10 : ℚ) - 1) * (a n : ℚ) + 1) = (91000 : ℚ) * (10 : ℚ) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 + 2 * m := ⟨(n - 4) / 2, by omega⟩
  have h := cf0 m
  rw [pow_add]
  linear_combination (10 : ℚ) ^ 4 * h

lemma cf1 (m : ℕ) : ((10 : ℚ) - 1) * (a (5 + 2 * m) : ℚ) + 1 = (10000 : ℚ) * (10 : ℚ) ^ (2 * m) := by
  have hb : ∀ m, bgOf (5 + 2 * m) = true := by
    intro m
    unfold bgOf
    rw [show (5 + 2 * m - 2) % 2 = 1 by omega]
    rfl
  induction m with
  | zero =>
    rw [show 5 + 2 * 0 = 5 by ring, v5]
    norm_num
  | succ m ih =>
    rw [show 5 + 2 * (m + 1) = (5 + 2 * m) + 2 by ring, rel _ (by omega), hb m, if_pos rfl]
    push_cast
    try simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination (10 : ℚ) ^ 2 * ih

lemma cfn1 (n : ℕ) (h1 : 4 ≤ n) (h2 : n % 2 = 1) : (10 : ℚ) ^ 5 * (((10 : ℚ) - 1) * (a n : ℚ) + 1) = (10000 : ℚ) * (10 : ℚ) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 5 + 2 * m := ⟨(n - 5) / 2, by omega⟩
  have h := cf1 m
  rw [pow_add]
  linear_combination (10 : ℚ) ^ 5 * h

lemma gfrec0 (n : ℕ) (hn : 4 ≤ n) : (a n : ℚ) = ((1 : ℚ)) * (a (n - 1) : ℚ) + ((100 : ℚ)) * (a (n - 2) : ℚ) + ((-100 : ℚ)) * (a (n - 3) : ℚ) := by
  rcases Nat.lt_or_ge n 7 with hlt | hge
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7] at *
  · rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
    · obtain ⟨q, rfl⟩ : ∃ q, n = 8 + 2 * q := ⟨(n - 8) / 2, by omega⟩
      have c0 := cfn0 (8 + 2 * q) (by omega) (by omega)
      rw [show 8 + 2 * q - 1 = 7 + 2 * q by omega]
      have c1 := cfn1 (7 + 2 * q) (by omega) (by omega)
      rw [show 8 + 2 * q - 2 = 6 + 2 * q by omega]
      have c2 := cfn0 (6 + 2 * q) (by omega) (by omega)
      rw [show 8 + 2 * q - 3 = 5 + 2 * q by omega]
      have c3 := cfn1 (5 + 2 * q) (by omega) (by omega)
      try simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, one_mul] at c0 c1 c2 c3 ⊢
      push_cast at c0 c1 c2 c3 ⊢
      linear_combination (1 / ((10 : ℚ) ^ 4 * ((10 : ℚ) - 1))) * c0 + (-((1 : ℚ)) / ((10 : ℚ) ^ 5 * ((10 : ℚ) - 1))) * c1 + (-((100 : ℚ)) / ((10 : ℚ) ^ 4 * ((10 : ℚ) - 1))) * c2 + (-((-100 : ℚ)) / ((10 : ℚ) ^ 5 * ((10 : ℚ) - 1))) * c3
    · obtain ⟨q, rfl⟩ : ∃ q, n = 7 + 2 * q := ⟨(n - 7) / 2, by omega⟩
      have c0 := cfn1 (7 + 2 * q) (by omega) (by omega)
      rw [show 7 + 2 * q - 1 = 6 + 2 * q by omega]
      have c1 := cfn0 (6 + 2 * q) (by omega) (by omega)
      rw [show 7 + 2 * q - 2 = 5 + 2 * q by omega]
      have c2 := cfn1 (5 + 2 * q) (by omega) (by omega)
      rw [show 7 + 2 * q - 3 = 4 + 2 * q by omega]
      have c3 := cfn0 (4 + 2 * q) (by omega) (by omega)
      try simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, one_mul] at c0 c1 c2 c3 ⊢
      push_cast at c0 c1 c2 c3 ⊢
      linear_combination (1 / ((10 : ℚ) ^ 5 * ((10 : ℚ) - 1))) * c0 + (-((1 : ℚ)) / ((10 : ℚ) ^ 4 * ((10 : ℚ) - 1))) * c1 + (-((100 : ℚ)) / ((10 : ℚ) ^ 5 * ((10 : ℚ) - 1))) * c2 + (-((-100 : ℚ)) / ((10 : ℚ) ^ 4 * ((10 : ℚ) - 1))) * c3

open PowerSeries in
/-- G.f.: (1 - x + x^2 + 10*x^3) / ((1 - x)*(1 - 10*x)*(1 + 10*x)) -/
theorem gf0 : PowerSeries.mk (fun n => (a n : ℚ)) = ((1 - X + X ^ 2 + 10*X ^ 3)) * (((1 - X)*(1 - 10*X)*(1 + 10*X)))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq (by simp), show (((1 - X)*(1 - 10*X)*(1 + 10*X)) : ℚ⟦X⟧) = 1 - X ^ 1 - 100 * X ^ 2 + 100 * X ^ 3 by ring]
  ext n
  simp only [mul_sub, mul_add, mul_one, ← map_ofNat (C (R := ℚ)), map_add, map_sub, coeff_C_mul,
    mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_C, coeff_one, coeff_mk]
  rcases Nat.lt_or_ge n 4 with hn | hn
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    have hr := gfrec0 _ hn
    simp at hr ⊢
    linear_combination hr

/-- a(n) = -1/9 + (-5)^n*2^(n-1) + 23*2^n*5^(n-1)/9 for n>1 -/
theorem closed1 (n : ℕ) (hn : 2 ≤ n) : (a n : ℚ) = ((((-(1 : ℚ)) / (9 : ℚ)) + (((-(5 : ℚ)) ^ n) * ((2 : ℚ) ^ (n - 1)))) + ((((23 : ℚ) * ((2 : ℚ) ^ n)) * ((5 : ℚ) ^ (n - 1))) / (9 : ℚ))) := by
  rcases Nat.lt_or_ge n 5 with hlt | hge
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5] at *
  · rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
    · obtain ⟨q, rfl⟩ : ∃ q, n = 6 + 2 * q := ⟨(n - 6) / 2, by omega⟩
      have c0 := cfn0 (6 + 2 * q) (by omega) (by omega)
      try rw [show 6 + 2 * q - 1 = 5 + 2 * q by omega]
      try simp only [neg_pow (5 : ℚ)] at c0 ⊢
      try simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, one_mul] at c0 ⊢
      try rw [show (10 : ℚ) = 2 * 5 by norm_num] at c0
      try rw [show (10 : ℚ) = 2 * 5 by norm_num]
      try simp only [mul_pow] at c0 ⊢
      push_cast at c0 ⊢
      linear_combination (1 / ((10 : ℚ) ^ 4 * ((10 : ℚ) - 1))) * c0
    · obtain ⟨q, rfl⟩ : ∃ q, n = 5 + 2 * q := ⟨(n - 5) / 2, by omega⟩
      have c0 := cfn1 (5 + 2 * q) (by omega) (by omega)
      try rw [show 5 + 2 * q - 1 = 4 + 2 * q by omega]
      try simp only [neg_pow (5 : ℚ)] at c0 ⊢
      try simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, one_mul] at c0 ⊢
      try rw [show (10 : ℚ) = 2 * 5 by norm_num] at c0
      try rw [show (10 : ℚ) = 2 * 5 by norm_num]
      try simp only [mul_pow] at c0 ⊢
      push_cast at c0 ⊢
      linear_combination (1 / ((10 : ℚ) ^ 5 * ((10 : ℚ) - 1))) * c0

/-- a(n) = a(n-1) + 100*a(n-2) - 100*a(n-3) for n>3 -/
theorem recurrence2 (n : ℕ) (hn : 4 ≤ n) : (a n : ℤ) = (((a (n - 1) : ℤ) + ((100 : ℤ) * (a (n - 2) : ℤ))) - ((100 : ℤ) * (a (n - 3) : ℤ))) := by
  qify
  linarith [gfrec0 n hn]

open PowerSeries

/-- The site's problem, as stated in `main`. -/
theorem conj : type_of% @main := by
  rw [show A = PowerSeries.mk (fun n => (a n : ℚ)) from rfl]
  exact ⟨gf0,
    fun n hn => (closed1 n (by omega)).trans (by ring),
    fun n hn => (recurrence2 n (by omega)).trans (by ring)⟩

end OMA.S_oeis_a283505

theorem OMA.solution : type_of% @OMA.S_oeis_a283505.main :=
  OMA.S_oeis_a283505.conj
