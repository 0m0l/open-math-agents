import OMAStatements.S_oeis_a283589

namespace OMA.S_oeis_a283589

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
    (true, [511, 511, 511, 511, 495, 511, 511, 511, 511])]

def ix (t : ℕ) : ℕ := if t < 3 then t else 3 + (t - 3) % 1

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

lemma period (t : ℕ) (ht : 3 ≤ t) : state (t + 1) = state t := by
  rw [key, key, show ix (t + 1) = ix t by unfold ix; split_ifs <;> omega]

def bgOf (t : ℕ) : Bool := (stages.getD (3 + (t - 3) % 1) default).1

lemma outside (t : ℕ) (ht : 3 ≤ t) (p : ℤ × ℤ)
    (hp : ¬ (-(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W)) : state t p = bgOf t := by
  rw [key, decode, if_neg hp, ix, if_neg (by omega)]
  rfl

lemma vals : ∀ n ≤ 16, a n = ([1, 0, 101, 1110, 11110, 111110, 1111110, 11111110, 111111110, 1111111110, 11111111110, 111111111110, 1111111111110, 11111111111110, 111111111111110, 1111111111111110, 11111111111111110] : List ℕ).getD n 0 := by
  intro n hn
  simp only [a, key]
  revert n
  decide +kernel

lemma v0 : a 0 = 1 := vals 0 (by norm_num)
lemma v1 : a 1 = 0 := vals 1 (by norm_num)
lemma v2 : a 2 = 101 := vals 2 (by norm_num)
lemma v3 : a 3 = 1110 := vals 3 (by norm_num)
lemma v4 : a 4 = 11110 := vals 4 (by norm_num)
lemma v5 : a 5 = 111110 := vals 5 (by norm_num)
lemma v6 : a 6 = 1111110 := vals 6 (by norm_num)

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

lemma rel (n : ℕ) (hn : 4 ≤ n) :
    a (n + 1) = a n + (if bgOf n then ∑ j ∈ Finset.range 1, 10 ^ (n + 1 + j) else 0) := by
  rw [low_form, low_form, show n + 1 + 1 = (n + 1) + 1 by ring, Finset.sum_range_add,
    period n (by omega)]
  congr 1
  have h : ∀ j ∈ Finset.range 1,
      (if state n (-((n + 1 + j : ℕ) : ℤ), 0) then 10 ^ (n + 1 + j) else 0) =
      if bgOf n then 10 ^ (n + 1 + j) else 0 := by
    intro j _
    rw [outside n (by omega) _ (by unfold W; push_cast; omega)]
  rw [Finset.sum_congr rfl h]
  cases bgOf n <;> simp

lemma cf0 (m : ℕ) : ((10 : ℚ) - 1) * (a (4 + 1 * m) : ℚ) = 1 * (10 : ℚ) ^ (4 + 1 * m + 1) + (-10 : ℚ) := by
  have hb : ∀ m, bgOf (4 + 1 * m) = true := by
    intro m
    unfold bgOf
    rw [show (4 + 1 * m - 3) % 1 = 0 by omega]
    rfl
  induction m with
  | zero =>
    rw [show 4 + 1 * 0 = 4 by ring, v4]
    norm_num
  | succ m ih =>
    rw [show 4 + 1 * (m + 1) = (4 + 1 * m) + 1 by ring, rel _ (by omega), hb m, if_pos rfl]
    push_cast
    try simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.reduceAdd]
    linear_combination ih

lemma cfn0 (n : ℕ) (h1 : 4 ≤ n) (h2 : n % 1 = 0) : ((10 : ℚ) - 1) * (a n : ℚ) = 1 * (10 : ℚ) ^ (n + 1) + (-10 : ℚ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 + 1 * m := ⟨(n - 4) / 1, by omega⟩
  exact cf0 m

lemma gfrec0 (n : ℕ) (hn : 5 ≤ n) : (a n : ℚ) = ((11 : ℚ)) * (a (n - 1) : ℚ) + ((-10 : ℚ)) * (a (n - 2) : ℚ) := by
  rcases Nat.lt_or_ge n 6 with hlt | hge
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6] at *
  · obtain ⟨q, rfl⟩ : ∃ q, n = 6 + q := ⟨n - 6, by omega⟩
    have c0 := cfn0 (6 + q) (by omega) (by omega)
    rw [show 6 + q - 1 = 5 + q by omega]
    have c1 := cfn0 (5 + q) (by omega) (by omega)
    rw [show 6 + q - 2 = 4 + q by omega]
    have c2 := cfn0 (4 + q) (by omega) (by omega)
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, one_mul] at c0 c1 c2 ⊢
    push_cast at c0 c1 c2 ⊢
    linear_combination (1 / ((10 : ℚ) - 1)) * c0 + (-((11 : ℚ)) / ((10 : ℚ) - 1)) * c1 + (-((-10 : ℚ)) / ((10 : ℚ) - 1)) * c2

open PowerSeries in
/-- G.f.: (1 - 11*x + 111*x^2 - x^3 - 90*x^4) / ((1 - x)*(1 - 10*x)) -/
theorem gf0 : PowerSeries.mk (fun n => (a n : ℚ)) = ((1 - 11*X + 111*X ^ 2 - X ^ 3 - 90*X ^ 4)) * (((1 - X)*(1 - 10*X)))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq (by simp), show (((1 - X)*(1 - 10*X)) : ℚ⟦X⟧) = 1 - 11 * X ^ 1 + 10 * X ^ 2 by ring]
  ext n
  simp only [mul_sub, mul_add, mul_one, ← map_ofNat (C (R := ℚ)), map_add, map_sub, coeff_C_mul,
    mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_C, coeff_one, coeff_mk]
  rcases Nat.lt_or_ge n 5 with hn | hn
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have hr := gfrec0 _ hn
    simp at hr ⊢
    linear_combination hr

/-- a(n) = 10*(10^n - 1)/9 for n>2 -/
theorem closed1 (n : ℕ) (hn : 3 ≤ n) : (a n : ℚ) = (((10 : ℚ) * (((10 : ℚ) ^ n) - (1 : ℚ))) / (9 : ℚ)) := by
  rcases Nat.lt_or_ge n 4 with hlt | hge
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4] at *
  · linear_combination (1 / ((10 : ℚ) - 1)) * cfn0 n (by omega) (by omega)

/-- a(n) = 11*a(n-1) - 10*a(n-2) for n>4 -/
theorem recurrence2 (n : ℕ) (hn : 5 ≤ n) : (a n : ℤ) = (((11 : ℤ) * (a (n - 1) : ℤ)) - ((10 : ℤ) * (a (n - 2) : ℤ))) := by
  rcases Nat.lt_or_ge n 6 with hlt | hge
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6] at *
  · suffices hq : (a n : ℚ) = (((11 : ℚ) * (a (n - 1) : ℚ)) - ((10 : ℚ) * (a (n - 2) : ℚ))) by exact_mod_cast hq
    obtain ⟨q, rfl⟩ : ∃ q, n = 6 + q := ⟨n - 6, by omega⟩
    have c0 := cfn0 (6 + q) (by omega) (by omega)
    rw [show 6 + q - 1 = 5 + q by omega]
    have c1 := cfn0 (5 + q) (by omega) (by omega)
    rw [show 6 + q - 2 = 4 + q by omega]
    have c2 := cfn0 (4 + q) (by omega) (by omega)
    simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, one_mul] at c0 c1 c2 ⊢
    push_cast at c0 c1 c2 ⊢
    linear_combination (1 / ((10 : ℚ) - 1)) * c0 + (-((11 : ℚ)) / ((10 : ℚ) - 1)) * c1 + (-((-10 : ℚ)) / ((10 : ℚ) - 1)) * c2

/-! ## The statement's definitions and the bridge -/

open PowerSeries

/-- The site's problem, as stated in `main`. -/
theorem conj : type_of% @main := by
  rw [show A = PowerSeries.mk (fun n => (a n : ℚ)) from rfl]
  exact ⟨gf0,
    fun n hn => (closed1 n (by omega)).trans (by ring),
    fun n hn => (recurrence2 n (by omega)).trans (by ring)⟩

end OMA.S_oeis_a283589

theorem OMA.solution : type_of% @OMA.S_oeis_a283589.main :=
  OMA.S_oeis_a283589.conj
