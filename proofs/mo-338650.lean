import OMAStatements.S_mo_338650

-- Lower bound: by induction on the expression, `value³ ≤ 3^ones`. Products are immediate;
-- for sums `a + b` with `a, b ≥ 2` use `a + b ≤ ab`, and a summand `1` is handled by
-- `(1 + b)³ ≤ 3 · 3^l`. Upper bound: write `n = 2m` as `m · (1 + 1)` and `n = 2m + 1` as
-- `m · (1 + 1) + 1`, so that `2^ones ≤ n³` by strong induction.

namespace OMA.P_mo_338650

open OMA.S_mo_338650

lemma pos : ∀ e : Expr, 1 ≤ e.eval ∧ 1 ≤ e.ones := by
  intro e
  induction e with
  | one => exact ⟨le_refl _, le_refl _⟩
  | add a b ha hb =>
    simp only [Expr.eval, Expr.ones]
    constructor <;> omega
  | mul a b ha hb =>
    simp only [Expr.eval, Expr.ones]
    exact ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), by omega⟩

lemma key1 (b l : ℕ) (hb : b ^ 3 ≤ 3 ^ l) (hb1 : 1 ≤ b) (hl : 1 ≤ l) :
    (1 + b) ^ 3 ≤ 3 * 3 ^ l := by
  have h3l : 3 ≤ 3 ^ l := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ l := Nat.pow_le_pow_right (by norm_num) hl
  rcases Nat.lt_or_ge b 3 with h | h
  · interval_cases b
    · omega
    · have hl2 : 2 ≤ l := by
        by_contra hc
        have : l = 1 := by omega
        subst this
        norm_num at hb
      have : 9 ≤ 3 ^ l := by
        calc 9 = 3 ^ 2 := by norm_num
          _ ≤ 3 ^ l := Nat.pow_le_pow_right (by norm_num) hl2
      omega
  · have : (1 + b) ^ 3 ≤ 3 * b ^ 3 := by nlinarith [sq_nonneg (b : ℕ)]
    omega

lemma cube : ∀ e : Expr, e.eval ^ 3 ≤ 3 ^ e.ones := by
  intro e
  induction e with
  | one => simp [Expr.eval, Expr.ones]
  | add a b ha hb =>
    simp only [Expr.eval, Expr.ones]
    obtain ⟨ha1, hk⟩ := pos a
    obtain ⟨hb1, hl⟩ := pos b
    have h3k : 3 ≤ 3 ^ a.ones := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ a.ones := Nat.pow_le_pow_right (by norm_num) hk
    have h3l : 3 ≤ 3 ^ b.ones := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ b.ones := Nat.pow_le_pow_right (by norm_num) hl
    rw [pow_add]
    rcases Nat.lt_or_ge a.eval 2 with h | h
    · have e1 : a.eval = 1 := by omega
      rw [e1]
      calc (1 + b.eval) ^ 3 ≤ 3 * 3 ^ b.ones := key1 _ _ hb hb1 hl
        _ ≤ 3 ^ a.ones * 3 ^ b.ones := Nat.mul_le_mul_right _ h3k
    rcases Nat.lt_or_ge b.eval 2 with h' | h'
    · have e1 : b.eval = 1 := by omega
      rw [e1, add_comm]
      calc (1 + a.eval) ^ 3 ≤ 3 * 3 ^ a.ones := key1 _ _ ha ha1 hk
        _ ≤ 3 ^ b.ones * 3 ^ a.ones := Nat.mul_le_mul_right _ h3l
        _ = 3 ^ a.ones * 3 ^ b.ones := mul_comm _ _
    · have hle : a.eval + b.eval ≤ a.eval * b.eval := by nlinarith
      calc (a.eval + b.eval) ^ 3 ≤ (a.eval * b.eval) ^ 3 := Nat.pow_le_pow_left hle 3
        _ = a.eval ^ 3 * b.eval ^ 3 := mul_pow _ _ _
        _ ≤ 3 ^ a.ones * 3 ^ b.ones := Nat.mul_le_mul ha hb
  | mul a b ha hb =>
    simp only [Expr.eval, Expr.ones]
    rw [mul_pow, pow_add]
    exact Nat.mul_le_mul ha hb

lemma upper : ∀ n : ℕ, 2 ≤ n → ∃ e : Expr, e.eval = n ∧ 2 ^ e.ones ≤ n ^ 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    let two : Expr := Expr.add Expr.one Expr.one
    have htwo : two.eval = 2 ∧ two.ones = 2 := ⟨rfl, rfl⟩
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · rcases Nat.lt_or_ge m 2 with h | h
      · have : m = 1 := by omega
        subst this
        exact ⟨two, rfl, by norm_num [two, Expr.ones]⟩
      · obtain ⟨e, he, hk⟩ := ih m (by omega) h
        refine ⟨Expr.mul e two, ?_, ?_⟩
        · simp only [Expr.eval, he, two]; ring
        · simp only [Expr.ones, two, pow_add]
          have : m ^ 3 * 8 = (2 * m) ^ 3 := by ring
          rw [← this, pow_one]
          omega
    · rcases Nat.lt_or_ge m 2 with h | h
      · have : m = 1 := by omega
        subst this
        exact ⟨Expr.add two Expr.one, rfl, by norm_num [two, Expr.ones]⟩
      · obtain ⟨e, he, hk⟩ := ih m (by omega) h
        refine ⟨Expr.add (Expr.mul e two) Expr.one, ?_, ?_⟩
        · simp only [Expr.eval, he, two]; ring
        · simp only [Expr.ones, two, pow_add, pow_one]
          have : m ^ 3 * 8 ≤ (2 * m + 1) ^ 3 := by nlinarith
          nlinarith

end OMA.P_mo_338650

open OMA.P_mo_338650 in
theorem OMA.solution : type_of% @OMA.S_mo_338650.main := by
  refine ⟨fun e => ?_, fun n hn => ?_⟩
  · obtain ⟨hv, -⟩ := pos e
    have hc := cube e
    have hvpos : (0 : ℝ) < (e.eval : ℝ) := by exact_mod_cast hv
    have hcR : ((e.eval : ℝ)) ^ 3 ≤ (3 : ℝ) ^ e.ones := by exact_mod_cast hc
    have := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 3) (by positivity) (by positivity)).2 hcR
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
    push_cast at this
    linarith
  · obtain ⟨e, he, hk⟩ := upper n hn
    refine ⟨e, he, ?_⟩
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hkR : (2 : ℝ) ^ e.ones ≤ (n : ℝ) ^ 3 := by exact_mod_cast hk
    have := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity)).2 hkR
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
    push_cast at this
    linarith
