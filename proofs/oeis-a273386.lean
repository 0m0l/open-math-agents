import OMAStatements.S_oeis_a273386
-- oeis-a273386: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

namespace OMA.S_oeis_a273386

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
    (true, [511, 511, 511, 495, 471, 495, 511, 511, 511]),
    (true, [511, 511, 511, 455, 471, 455, 511, 511, 511]),
    (true, [511, 511, 511, 511, 511, 511, 511, 511, 511])]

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

def stageOf (t : ℕ) : Bool × List ℕ :=
  if t < 3 then stages.getD t default else stages.getD (3 + (t - 3) % 1) default

def sim (t : ℕ) : ℤ × ℤ → Bool := decode (stageOf t)

lemma state_eq (t : ℕ) : state t = sim t := by
  rw [key, sim, stageOf, ix]
  split_ifs <;> rfl

def bgOf (t : ℕ) : Bool := (stages.getD (3 + (t - 3) % 1) default).1

lemma outside (t : ℕ) (ht : 3 ≤ t) (p : ℤ × ℤ)
    (hp : ¬ (-(W : ℤ) ≤ p.1 ∧ p.1 ≤ W ∧ -(W : ℤ) ≤ p.2 ∧ p.2 ≤ W)) : state t p = bgOf t := by
  rw [key, decode, if_neg hp, ix, if_neg (by omega)]
  rfl

lemma vals : ∀ n ≤ 19, a n = ([1, 6, 23, 72, 153, 274, 443, 668, 957, 1318, 1759, 2288, 2913, 3642, 4483, 5444, 6533, 7758, 9127, 10648] : List ℕ).getD n 0 := by
  intro n hn
  simp only [a, key]
  revert n
  decide +kernel

lemma v0 : a 0 = 1 := vals 0 (by norm_num)
lemma v1 : a 1 = 6 := vals 1 (by norm_num)
lemma v2 : a 2 = 23 := vals 2 (by norm_num)
lemma v3 : a 3 = 72 := vals 3 (by norm_num)
lemma v4 : a 4 = 153 := vals 4 (by norm_num)
lemma v5 : a 5 = 274 := vals 5 (by norm_num)
lemma v6 : a 6 = 443 := vals 6 (by norm_num)
lemma v7 : a 7 = 668 := vals 7 (by norm_num)
lemma v8 : a 8 = 957 := vals 8 (by norm_num)
/-! ## Counting ON cells: outside the window every cell shows the background -/

/-- The number of ON cells of stage `n` in the square `[-n, n]²`. -/
def cnt (n : ℕ) : ℕ :=
  ∑ x ∈ Finset.range (2 * n + 1), ∑ y ∈ Finset.range (2 * n + 1),
    if state n ((x : ℤ) - n, (y : ℤ) - n) then 1 else 0

lemma sum_window (g : ℤ → ℤ) (hg : ∀ z : ℤ, (W : ℤ) < z ∨ z < -(W : ℤ) → g z = 0) (n : ℕ)
    (hn : W ≤ n) :
    ∑ x ∈ Finset.range (2 * n + 1), g ((x : ℤ) - n) =
      ∑ i ∈ Finset.range (2 * W + 1), g ((i : ℤ) - W) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ', hg _ (by push_cast; omega), hg _ (by push_cast; omega), add_zero,
      add_zero, ← ih]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    push_cast
    ring

lemma sum_window2 (g : ℤ → ℤ → ℤ)
    (hg : ∀ x y : ℤ, (W : ℤ) < x ∨ x < -(W : ℤ) ∨ (W : ℤ) < y ∨ y < -(W : ℤ) → g x y = 0) (n : ℕ)
    (hn : W ≤ n) :
    ∑ x ∈ Finset.range (2 * n + 1), ∑ y ∈ Finset.range (2 * n + 1), g ((x : ℤ) - n) ((y : ℤ) - n) =
      ∑ i ∈ Finset.range (2 * W + 1), ∑ j ∈ Finset.range (2 * W + 1), g ((i : ℤ) - W) ((j : ℤ) - W) := by
  have h1 : ∀ x ∈ Finset.range (2 * n + 1),
      ∑ y ∈ Finset.range (2 * n + 1), g ((x : ℤ) - n) ((y : ℤ) - n) =
        ∑ j ∈ Finset.range (2 * W + 1), g ((x : ℤ) - n) ((j : ℤ) - W) :=
    fun x _ => sum_window (g ((x : ℤ) - n)) (fun z hz => hg _ _ (by omega)) n hn
  rw [Finset.sum_congr rfl h1]
  exact sum_window (fun z => ∑ j ∈ Finset.range (2 * W + 1), g z ((j : ℤ) - W))
    (fun z hz => Finset.sum_eq_zero fun j _ => hg _ _ (by omega)) n hn

/-- A cell minus the background, as an integer. -/
def dl (n : ℕ) (x y : ℤ) : ℤ := (if state n (x, y) then 1 else 0) - (if bgOf n then 1 else 0)

lemma dl_out (n : ℕ) (hn : 3 ≤ n) (x y : ℤ)
    (h : (W : ℤ) < x ∨ x < -(W : ℤ) ∨ (W : ℤ) < y ∨ y < -(W : ℤ)) : dl n x y = 0 := by
  unfold dl
  rw [outside n hn (x, y) (by simp only; omega)]
  simp

lemma cnt_eq (n : ℕ) (hn : 4 ≤ n) :
    (cnt n : ℤ) = (if bgOf n then 1 else 0) * (2 * (n : ℤ) + 1) ^ 2 +
      ∑ i ∈ Finset.range (2 * W + 1), ∑ j ∈ Finset.range (2 * W + 1),
        dl n ((i : ℤ) - W) ((j : ℤ) - W) := by
  have e : ∀ x y : ℤ, (if state n (x, y) then (1 : ℤ) else 0) = (if bgOf n then 1 else 0) + dl n x y := by
    intro x y; unfold dl; ring
  have hW : W ≤ n := by unfold W; omega
  unfold cnt
  push_cast
  simp only [e]
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_add_distrib), Finset.sum_add_distrib,
    sum_window2 (dl n) (fun x y h => dl_out n (by omega) x y h) n hW]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

lemma cntn0 (n : ℕ) (h1 : 4 ≤ n) (h2 : n % 1 = 0) :
    (cnt n : ℚ) = 1 * (2 * (n : ℚ) + 1) ^ 2 + (0 : ℚ) := by
  have hk : 3 + (n - 3) % 1 = 3 := by omega
  have hb : bgOf n = true := by unfold bgOf; rw [hk]; rfl
  have hd : ∑ i ∈ Finset.range (2 * W + 1), ∑ j ∈ Finset.range (2 * W + 1),
      dl n ((i : ℤ) - W) ((j : ℤ) - W) = 0 := by
    unfold dl
    rw [state_eq n, hb]
    unfold sim stageOf
    rw [if_neg (by omega), hk]
    decide +kernel
  have h := cnt_eq n h1
  rw [hb, hd, if_pos rfl] at h
  have hc : (cnt n : ℚ) = ((cnt n : ℤ) : ℚ) := by norm_cast
  rw [hc, h]
  push_cast
  ring

lemma ps_step (n : ℕ) : (a (n + 1) : ℚ) = (a n : ℚ) + ∑ j ∈ Finset.range 1, (cnt (n + 1 + j) : ℚ) := by
  show ((∑ s ∈ Finset.range (n + 1 + 1), cnt s : ℕ) : ℚ) = ((∑ s ∈ Finset.range (n + 1), cnt s : ℕ) : ℚ) + _
  rw [show n + 1 + 1 = (n + 1) + 1 by ring, Finset.sum_range_add]
  push_cast
  rfl

lemma cf0 (m : ℕ) : (a (4 + 1 * m) : ℚ) = (-11 : ℚ) * ((4 + 1 * m : ℕ) : ℚ) ^ 0 + ((11 : ℚ) / 3) * ((4 + 1 * m : ℕ) : ℚ) ^ 1 + (4 : ℚ) * ((4 + 1 * m : ℕ) : ℚ) ^ 2 + ((4 : ℚ) / 3) * ((4 + 1 * m : ℕ) : ℚ) ^ 3 := by
  induction m with
  | zero =>
    rw [show 4 + 1 * 0 = 4 by ring, v4]
    norm_num
  | succ m ih =>
    rw [show 4 + 1 * (m + 1) = (4 + 1 * m) + 1 by ring, ps_step]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have e1 := cntn0 (4 + 1 * m + 1 + 0) (by omega) (by omega)
    rw [ih, e1]
    push_cast
    ring

lemma cfn0 (n : ℕ) (h1 : 4 ≤ n) (h2 : n % 1 = 0) : (a n : ℚ) = (-11 : ℚ) * (n : ℚ) ^ 0 + ((11 : ℚ) / 3) * (n : ℚ) ^ 1 + (4 : ℚ) * (n : ℚ) ^ 2 + ((4 : ℚ) / 3) * (n : ℚ) ^ 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 4 + 1 * m := ⟨(n - 4) / 1, by omega⟩
  exact cf0 m

/-- a(n) = (11*n)/3+4*n^2+(4*n^3)/3-11 for n>1 -/
theorem closed0 (n : ℕ) (hn : 2 ≤ n) : (a n : ℚ) = ((((((11 : ℚ) * (n : ℚ)) / (3 : ℚ)) + ((4 : ℚ) * ((n : ℚ) ^ 2))) + (((4 : ℚ) * ((n : ℚ) ^ 3)) / (3 : ℚ))) - (11 : ℚ)) := by
  rcases Nat.lt_or_ge n 4 with hlt | hge
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4] at *
  · linear_combination (1 / (1 : ℚ)) * cfn0 n (by omega) (by omega)

/-- a(n) = 4*a(n-1)-6*a(n-2)+4*a(n-3)-a(n-4) for n>5 -/
theorem recurrence1 (n : ℕ) (hn : 6 ≤ n) : (a n : ℤ) = (((((4 : ℤ) * (a (n - 1) : ℤ)) - ((6 : ℤ) * (a (n - 2) : ℤ))) + ((4 : ℤ) * (a (n - 3) : ℤ))) - (a (n - 4) : ℤ)) := by
  rcases Nat.lt_or_ge n 8 with hlt | hge
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8] at *
  · suffices hq : (a n : ℚ) = (((((4 : ℚ) * (a (n - 1) : ℚ)) - ((6 : ℚ) * (a (n - 2) : ℚ))) + ((4 : ℚ) * (a (n - 3) : ℚ))) - (a (n - 4) : ℚ)) by exact_mod_cast hq
    obtain ⟨q, rfl⟩ : ∃ q, n = 8 + q := ⟨n - 8, by omega⟩
    have c0 := cfn0 (8 + q) (by omega) (by omega)
    rw [show 8 + q - 1 = 7 + q by omega]
    have c1 := cfn0 (7 + q) (by omega) (by omega)
    rw [show 8 + q - 2 = 6 + q by omega]
    have c2 := cfn0 (6 + q) (by omega) (by omega)
    rw [show 8 + q - 3 = 5 + q by omega]
    have c3 := cfn0 (5 + q) (by omega) (by omega)
    rw [show 8 + q - 4 = 4 + q by omega]
    have c4 := cfn0 (4 + q) (by omega) (by omega)
    try simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, one_mul] at c0 c1 c2 c3 c4 ⊢
    push_cast at c0 c1 c2 c3 c4 ⊢
    linear_combination (1 / (1 : ℚ)) * c0 + (-((4 : ℚ)) / (1 : ℚ)) * c1 + (-((-6 : ℚ)) / (1 : ℚ)) * c2 + (-((4 : ℚ)) / (1 : ℚ)) * c3 + (-((-1 : ℚ)) / (1 : ℚ)) * c4

lemma gfrec2 (n : ℕ) (hn : 6 ≤ n) : (a n : ℚ) = ((4 : ℚ)) * (a (n - 1) : ℚ) + ((-6 : ℚ)) * (a (n - 2) : ℚ) + ((4 : ℚ)) * (a (n - 3) : ℚ) + ((-1 : ℚ)) * (a (n - 4) : ℚ) := by
  rcases Nat.lt_or_ge n 8 with hlt | hge
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8] at *
  · obtain ⟨q, rfl⟩ : ∃ q, n = 8 + q := ⟨n - 8, by omega⟩
    have c0 := cfn0 (8 + q) (by omega) (by omega)
    rw [show 8 + q - 1 = 7 + q by omega]
    have c1 := cfn0 (7 + q) (by omega) (by omega)
    rw [show 8 + q - 2 = 6 + q by omega]
    have c2 := cfn0 (6 + q) (by omega) (by omega)
    rw [show 8 + q - 3 = 5 + q by omega]
    have c3 := cfn0 (5 + q) (by omega) (by omega)
    rw [show 8 + q - 4 = 4 + q by omega]
    have c4 := cfn0 (4 + q) (by omega) (by omega)
    try simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one, one_mul] at c0 c1 c2 c3 c4 ⊢
    push_cast at c0 c1 c2 c3 c4 ⊢
    linear_combination (1 / (1 : ℚ)) * c0 + (-((4 : ℚ)) / (1 : ℚ)) * c1 + (-((-6 : ℚ)) / (1 : ℚ)) * c2 + (-((4 : ℚ)) / (1 : ℚ)) * c3 + (-((-1 : ℚ)) / (1 : ℚ)) * c4

open PowerSeries in
/-- G.f.: (1+2*x+5*x^2+12*x^3-20*x^4+8*x^5) / (1-x)^4 -/
theorem gf2 : PowerSeries.mk (fun n => (a n : ℚ)) = ((1+2*X+5*X ^ 2+12*X ^ 3-20*X ^ 4+8*X ^ 5)) * ((1-X) ^ 4)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq (by simp), show ((1-X) ^ 4 : ℚ⟦X⟧) = 1 - 4 * X ^ 1 + 6 * X ^ 2 - 4 * X ^ 3 + X ^ 4 by ring]
  ext n
  simp only [mul_sub, mul_add, mul_one, ← map_ofNat (C (R := ℚ)), map_add, map_sub, coeff_C_mul,
    mul_left_comm _ (C _), coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_C, coeff_one, coeff_mk]
  rcases Nat.lt_or_ge n 6 with hn | hn
  · interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have hr := gfrec2 _ hn
    simp at hr ⊢
    linear_combination hr

open PowerSeries in
/-! ## The statement's definitions and the bridge -/

open PowerSeries

/-- The site's problem, as stated in `main`. -/
theorem conj : type_of% @main := by
  rw [show A = PowerSeries.mk (fun n => (a n : ℚ)) from rfl]
  exact ⟨fun n hn => (closed0 n (by omega)).trans (by ring),
    fun n hn => (recurrence1 n (by omega)).trans (by ring),
    gf2⟩

end OMA.S_oeis_a273386

theorem OMA.solution : type_of% @OMA.S_oeis_a273386.main :=
  OMA.S_oeis_a273386.conj
