import OMAStatements.S_oeis_a283405

/-!
The verified grid evaluator, stable axis strip, and moving edge triangle for
Rule 637 are adapted from @longling12's proof of A283407 (ed529779c).
A283405 assigns decimal place values to the same cells. From stage 31
the interior consists of ones, so subtracting ten times the previous
value leaves a constant and a correction from the four edge digits.
-/

namespace Rule637

open PowerSeries


def step (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 637 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))


def state : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => step (state n)


def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n (i : ℤ) 0).toNat * 10 ^ (n - i)


section StripProof_S_oeis_a283405
open Rule637
open PowerSeries

-- 1. Basic symmetries and light-cone bound
lemma state_neg_x (t : ℕ) : ∀ x y : ℤ, state t (-x) y = state t x y := by
  induction t with
  | zero => intro x y; simp only [state, neg_eq_zero]
  | succ t ih =>
    intro x y
    change step (state t) (-x) y = step (state t) x y
    unfold step
    have h1 : -x - 1 = -(x + 1) := by omega
    have h2 : -x + 1 = -(x - 1) := by omega
    rw [h1, h2, ih x y, ih (x + 1) y, ih (x - 1) y, ih x (y - 1), ih x (y + 1)]
    congr 1; omega

lemma state_neg_y (t : ℕ) : ∀ x y : ℤ, state t x (-y) = state t x y := by
  induction t with
  | zero => intro x y; simp only [state, neg_eq_zero]
  | succ t ih =>
    intro x y
    change step (state t) x (-y) = step (state t) x y
    unfold step
    have h1 : -y - 1 = -(y + 1) := by omega
    have h2 : -y + 1 = -(y - 1) := by omega
    rw [h1, h2, ih x y, ih (x - 1) y, ih (x + 1) y, ih x (y + 1), ih x (y - 1)]
    congr 1; omega

lemma abs_step_lb (z : ℤ) : |z| - 1 ≤ |z - 1| ∧ |z| - 1 ≤ |z + 1| := by
  cases abs_cases z <;> cases abs_cases (z - 1) <;> cases abs_cases (z + 1) <;> omega

lemma state_out_zero (x y : ℤ) (h : (0 : ℤ) < |x| + |y|) : state 0 x y = false := by
  have hne : ¬(x = 0 ∧ y = 0) := by rintro ⟨rfl, rfl⟩; simp at h
  simp [state, hne]

lemma state_out_cone (t : ℕ) (ht : 1 ≤ t) :
    ∀ x y : ℤ, (t : ℤ) < |x| + |y| → state t x y = true := by
  induction t with
  | zero => omega
  | succ t ih =>
    intro x y h
    change step (state t) x y = true
    unfold step
    have hx := abs_step_lb x
    have hy := abs_step_lb y
    cases t with
    | zero =>
      rw [state_out_zero x y (by omega), state_out_zero (x - 1) y (by omega),
          state_out_zero (x + 1) y (by omega), state_out_zero x (y - 1) (by omega),
          state_out_zero x (y + 1) (by omega)]
      decide
    | succ k =>
      have hk : 1 ≤ k + 1 := by omega
      rw [ih hk x y (by omega), ih hk (x - 1) y (by omega), ih hk (x + 1) y (by omega),
          ih hk x (y - 1) (by omega), ih hk x (y + 1) (by omega)]
      decide

-- 2. Grid evaluator
def ev (r : List (List Bool)) (t : ℕ) (b : Bool) (x y : ℤ) : Bool :=
  if -↑t ≤ x ∧ x ≤ ↑t ∧ -↑t ≤ y ∧ y ≤ ↑t then (r.getD (y + t).toNat []).getD (x + t).toNat b
  else b

def cfg : ℕ → Bool × List (List Bool)
  | 0 => (false, [[true]])
  | t + 1 => (step (fun _ _ => (cfg t).1) 0 0, (List.range (2 * t + 3)).map fun j : ℕ =>
      (List.range (2 * t + 3)).map fun i : ℕ =>
        step (ev (cfg t).2 t (cfg t).1) ((i : ℤ) - (t + 1)) ((j : ℤ) - (t + 1)))

lemma state_eq_cfg (t : ℕ) : state t = ev (cfg t).2 t (cfg t).1 := by
  induction t with
  | zero =>
    funext x y
    simp only [state, ev]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := by omega
      rfl
    · simp [cfg]; omega
  | succ t ih =>
    funext x y
    simp only [state, ih, ev]
    split_ifs with h
    · simp [cfg, List.getD_eq_getElem?_getD, show (y + (t + 1)).toNat < 2 * t + 3 by omega,
        show (x + (t + 1)).toNat < 2 * t + 3 by omega]
      congr 1 <;> omega
    · simp (disch := omega) only [step, ev, if_neg, cfg]

def initList : List ℕ :=
  [1, 1, 1,
   1101, 10001, 11101,
   110001, 1111101, 1110001,
   1101111101, 10001110001, 11111111101,
   111111110001, 1111111111101, 11111111110001,
   111111111111101, 1111111111110001, 11111111111111101,
   111111111111110001, 1111111111111111101, 11111111111111110001,
   111111111111111111101, 1111111111111111110001, 11111111111111111111101,
   111111111111111111110001, 1111111111111111111111101, 11111111111111111111110001,
   111111111111111111111111101, 1111111111111111111111110001, 11111111111111111111111111101,
   11111111111111111111111110001, 11111111111111111111111111111101, 111111111111111111111111111110001,
   1111111111111111111111111111111101]

lemma initial_value : ∀ n ≤ 33, a n = initList.getD n 0 := by
  simp only [a, state_eq_cfg]
  decide +kernel

-- 3. Moving right-front triangle T_5
def evalTri (tr : List (List Bool)) (dx y : ℤ) : Bool :=
  if 0 ≤ dx ∧ dx ≤ 5 ∧ -dx ≤ y ∧ y ≤ dx then
    (tr.getD dx.toNat []).getD (y + dx).toNat true
  else true

def TriMatch (t : ℕ) (tr : List (List Bool)) : Prop :=
  ∀ dx y : ℤ, 0 ≤ dx ∧ dx ≤ 5 ∧ -dx ≤ y ∧ y ≤ dx →
    state t ((t : ℤ) - dx) y = evalTri tr dx y

lemma triMatch_eval (t : ℕ) (ht : 5 ≤ t) (tr : List (List Bool)) (hm : TriMatch t tr)
    (dx' y' : ℤ) (hdx : dx' ≤ 5) :
    state t ((t : ℤ) - dx') y' = evalTri tr dx' y' := by
  by_cases hin : 0 ≤ dx' ∧ dx' ≤ 5 ∧ -dx' ≤ y' ∧ y' ≤ dx'
  · exact hm dx' y' hin
  · unfold evalTri
    rw [if_neg hin]
    apply state_out_cone t (by omega)
    cases abs_cases ((t : ℤ) - dx') <;> cases abs_cases y' <;> omega

def nextTri (tr : List (List Bool)) : List (List Bool) :=
  (List.range (5 + 1)).map fun idx : ℕ =>
    let dx : ℤ := idx
    (List.range (2 * idx + 1)).map fun iy : ℕ =>
      let y : ℤ := (iy : ℤ) - dx
      let c := evalTri tr (dx - 1) y
      let l := evalTri tr dx y
      let r := evalTri tr (dx - 2) y
      let d := evalTri tr (dx - 1) (y - 1)
      let u := evalTri tr (dx - 1) (y + 1)
      Nat.testBit 637 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

lemma triMatch_step (t : ℕ) (ht : 5 ≤ t) (tr : List (List Bool)) (hm : TriMatch t tr) :
    TriMatch (t + 1) (nextTri tr) := by
  intro dx y h
  change step (state t) (((t + 1 : ℕ) : ℤ) - dx) y = evalTri (nextTri tr) dx y
  rw [evalTri, if_pos h]
  simp only [nextTri, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show dx.toNat < 5 + 1 by omega), Option.map_some, Option.getD_some,
    List.getElem?_range (show (y + dx).toNat < 2 * dx.toNat + 1 by omega)]
  have hdx : ((dx.toNat : ℕ) : ℤ) = dx := by omega
  have hy : (((y + dx).toNat : ℕ) : ℤ) - dx = y := by omega
  simp only [hdx, hy]
  unfold step
  have el : ((t + 1 : ℕ) : ℤ) - dx - 1 = (t : ℤ) - dx := by omega
  have er : ((t + 1 : ℕ) : ℤ) - dx + 1 = (t : ℤ) - (dx - 2) := by omega
  have ec : ((t + 1 : ℕ) : ℤ) - dx = (t : ℤ) - (dx - 1) := by omega
  rw [el, er, ec,
      triMatch_eval t ht tr hm (dx - 1) y (by omega),
      triMatch_eval t ht tr hm dx y (by omega),
      triMatch_eval t ht tr hm (dx - 2) y (by omega),
      triMatch_eval t ht tr hm (dx - 1) (y - 1) (by omega),
      triMatch_eval t ht tr hm (dx - 1) (y + 1) (by omega)]

def tri0 : List (List Bool) := [[true], [true, false, true], [true, true, true, true, true], [true, false, true, true, true, false, true], [true, true, true, true, true, true, true, true, true], [true, false, true, true, true, true, true, true, true, false, true]]

def triSeq : ℕ → List (List Bool)
  | 0 => tri0
  | k + 1 => nextTri (triSeq k)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
lemma triSeq_period_base : triSeq 8 = tri0 := by decide

lemma triSeq_add_period (k : ℕ) : triSeq (k + 8) = triSeq k := by
  induction k with
  | zero => simpa [triSeq] using triSeq_period_base
  | succ k ih =>
    have heq : k + 1 + 8 = (k + 8) + 1 := by omega
    rw [heq, triSeq, ih, ← triSeq]

lemma triSeq_mod (k : ℕ) : triSeq k = triSeq (k % 8) := by
  have hdiv : k = 8 * (k / 8) + k % 8 := (Nat.div_add_mod k 8).symm
  conv_lhs => rw [hdiv]
  generalize k / 8 = q
  induction q with
  | zero => simp
  | succ q ih =>
    have heq : 8 * (q + 1) + k % 8 = (8 * q + k % 8) + 8 := by ring
    rw [heq, triSeq_add_period, ih]

-- 4. Self-preserving interior strip
def checkT0 : Bool :=
  let c := cfg 31
  (List.range (5 + 1)).all (fun idx =>
    (List.range (2 * idx + 1)).all (fun iy =>
      ev c.2 31 c.1 ((31 : ℤ) - idx) ((iy : ℤ) - idx) ==
        evalTri tri0 idx ((iy : ℤ) - idx))) &&
  (List.range (55)).all (fun ix =>
    ev c.2 31 c.1 ((ix : ℤ) - 27) 0 == true)

lemma checkT0_true : checkT0 = true := by decide +kernel

lemma triMatch_t0 : TriMatch 31 tri0 := by
  have hc := checkT0_true
  unfold checkT0 at hc
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
  intro dx y h
  rw [state_eq_cfg 31]
  have h1 := hc.1 dx.toNat (by omega) (y + dx).toNat (by omega)
  have edx : ((dx.toNat : ℕ) : ℤ) = dx := by omega
  have ey : (((y + dx).toNat : ℕ) : ℤ) - dx = y := by omega
  rw [edx, ey] at h1
  exact h1

lemma triMatch_seq (k : ℕ) : TriMatch (31 + k) (triSeq k) := by
  induction k with
  | zero => simpa [triSeq] using triMatch_t0
  | succ k ih =>
    have heq : 31 + (k + 1) = (31 + k) + 1 := by omega
    rw [heq]
    exact triMatch_step (31 + k) (by omega) (triSeq k) ih

lemma xaxis_triple_stay (t : ℕ) (x : ℤ)
    (hl : state t (x - 1) 0 = true) (hc : state t x 0 = true) (hr : state t (x + 1) 0 = true) :
    state (t + 1) x 0 = true := by
  change step (state t) x 0 = true
  unfold step
  have hd : state t x (0 - 1) = state t x 1 := by
    have : (0 : ℤ) - 1 = -(1 : ℤ) := by omega
    rw [this, state_neg_y]
  have hu : (0 : ℤ) + 1 = 1 := by omega
  rw [hc, hl, hr, hd, hu]
  cases state t x 1 <;> decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
lemma tri_feed_y0 : ∀ r ∈ List.range 8,
    evalTri (triSeq r) 4 0 = true ∧ evalTri (triSeq r) 5 0 = true := by decide

lemma strip_hold (t : ℕ) (ht : 31 ≤ t) :
    ∀ x : ℤ, |x| ≤ (t : ℤ) - 4 → state t x 0 = true := by
  obtain ⟨k, rfl⟩ : ∃ k, t = 31 + k := ⟨t - 31, by omega⟩
  induction k with
  | zero =>
    have hc := checkT0_true
    unfold checkT0 at hc
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
    intro x hx
    rw [Nat.add_zero, state_eq_cfg 31]
    have hix : (x + 27).toNat < 55 := by
      cases abs_cases x <;> omega
    have h2 := hc.2 (x + 27).toNat hix
    have ex : (((x + 27).toNat : ℕ) : ℤ) - 27 = x := by
      cases abs_cases x <;> omega
    rw [ex] at h2
    exact h2
  | succ k ih =>
    intro x hx
    have ihk := ih (by omega)
    by_cases hin : |x| ≤ ((31 + k : ℕ) : ℤ) - 4 - 1
    · have heq : 31 + (k + 1) = (31 + k) + 1 := by omega
      rw [heq]
      apply xaxis_triple_stay (31 + k) x
      · exact ihk (x - 1) (by cases abs_cases x <;> cases abs_cases (x - 1) <;> omega)
      · exact ihk x (by omega)
      · exact ihk (x + 1) (by cases abs_cases x <;> cases abs_cases (x + 1) <;> omega)
    · have hwlog : ∀ u : ℤ, 0 ≤ u →
          (u = ((31 + (k + 1) : ℕ) : ℤ) - 5 ∨ u = ((31 + (k + 1) : ℕ) : ℤ) - 4) →
          state (31 + (k + 1)) u 0 = true := by
        intro u _ hcases
        have hm := triMatch_seq (k + 1)
        rw [triSeq_mod] at hm
        have hf := tri_feed_y0 ((k + 1) % 8) (by rw [List.mem_range]; exact Nat.mod_lt _ (by decide))
        rcases hcases with rfl | rfl
        · rw [hm 5 0 (by omega)]; exact hf.2
        · rw [hm 4 0 (by omega)]; exact hf.1
      by_cases hnn : 0 ≤ x
      · exact hwlog x hnn (by rw [abs_of_nonneg hnn] at hx hin; omega)
      · rw [← state_neg_x (31 + (k + 1)) x 0]
        exact hwlog (-x) (by omega) (by cases abs_cases x <;> omega)

-- 5. Telescopic difference, recurrence, and generating function
def tailVal (r : ℕ) : ℤ :=
  ∑ j ∈ Finset.range 4,
    ((evalTri (triSeq r) ((4 - 1 - j : ℕ) : ℤ) 0).toNat : ℤ) * 10 ^ (4 - 1 - j)

lemma a_decomp (n : ℕ) (hn : 31 ≤ n) :
    (a n : ℤ) = (∑ i ∈ Finset.range (n + 1 - 4), (10 : ℤ) ^ (n - i)) +
      tailVal ((n - 31) % 8) := by
  unfold a tailVal
  rw [Nat.cast_sum]
  have hsplit : n + 1 = (n + 1 - 4) + 4 := by omega
  conv_lhs => rw [hsplit, Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hs : state n (i : ℤ) 0 = true :=
      strip_hold n hn (i : ℤ) (by rw [abs_of_nonneg (Nat.cast_nonneg i)]; omega)
    simp [hs]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hsub : n - (n + 1 - 4 + j) = 4 - 1 - j := by omega
    have hx : ((n + 1 - 4 + j : ℕ) : ℤ) = (n : ℤ) - ((4 - 1 - j : ℕ) : ℤ) := by omega
    have hm := triMatch_seq (n - 31)
    have htn : 31 + (n - 31) = n := by omega
    rw [htn, triSeq_mod] at hm
    have htri := hm ((4 - 1 - j : ℕ) : ℤ) 0 (by omega)
    rw [hsub, hx, htri]
    push_cast
    rfl

def vDiff (n : ℕ) : ℤ := (a n : ℤ) - 10 * a (n - 1)

lemma vDiff_formula (n : ℕ) (hn : 32 ≤ n) :
    vDiff n = (10 : ℤ) ^ 4 + tailVal ((n - 31) % 8) -
      10 * tailVal ((n - 1 - 31) % 8) := by
  unfold vDiff
  rw [a_decomp n (by omega), a_decomp (n - 1) (by omega)]
  have hlen1 : n + 1 - 4 = (n - 4) + 1 := by omega
  have hlen2 : n - 1 + 1 - 4 = n - 4 := by omega
  rw [hlen1, hlen2, Finset.sum_range_succ]
  have hlast : n - (n - 4) = 4 := by omega
  have hgeom : (10 : ℤ) * (∑ i ∈ Finset.range (n - 4), (10 : ℤ) ^ (n - 1 - i)) =
      ∑ i ∈ Finset.range (n - 4), (10 : ℤ) ^ (n - i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hp : (10 : ℤ) ^ (n - i) = (10 : ℤ) ^ 1 * (10 : ℤ) ^ (n - 1 - i) := by
      rw [← pow_add]; congr 1; omega
    rw [hp, pow_one]
  rw [hlast]
  linarith

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
lemma tail_periodic : ∀ r0 ∈ List.range 8,
    tailVal ((r0 + 3) % 8) - 10 * tailVal ((r0 + 2) % 8) =
    tailVal ((r0 + 1) % 8) - 10 * tailVal r0 := by decide

lemma vDiff_periodic (n : ℕ) (hn : 34 ≤ n) : vDiff n = vDiff (n - 2) := by
  rw [vDiff_formula n (by omega), vDiff_formula (n - 2) (by omega)]
  have e1 : (n - 31) % 8 = ((n - 2 - 1 - 31) % 8 + 3) % 8 := by omega
  have e2 : (n - 1 - 31) % 8 = ((n - 2 - 1 - 31) % 8 + 2) % 8 := by omega
  have e3 : (n - 2 - 31) % 8 = ((n - 2 - 1 - 31) % 8 + 1) % 8 := by omega
  have hr_lt : (n - 2 - 1 - 31) % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize (n - 2 - 1 - 31) % 8 = r at e1 e2 e3 hr_lt ⊢
  rw [e1, e2, e3]
  have hp := tail_periodic r (by rw [List.mem_range]; exact hr_lt)
  generalize tailVal = tv at hp ⊢
  linarith

lemma rec_claim (n : ℕ) (hn : 33 < n) :
    (a n : ℤ) = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3) := by
  have h := vDiff_periodic n hn
  unfold vDiff at h
  rw [show n - 2 - 1 = n - 3 by omega] at h
  linarith

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1600000 in
lemma gf_claim :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) * (X + 1) * (10 * X - 1)) =
      C (-11000000000000000000000000000000 : ℚ) * X ^ 33
      + C (100000000000000000000000000000 : ℚ) * X ^ 32
      + C (11000000000000000000000000000000 : ℚ) * X ^ 31
      + C (-100000000000000000000000000000 : ℚ) * X ^ 30
      + C (88900000000 : ℚ) * X ^ 13
      + C (1010000000 : ℚ) * X ^ 12
      + C (-89990000000 : ℚ) * X ^ 11
      + C (-1000000000 : ℚ) * X ^ 10
      + C (1090000000 : ℚ) * X ^ 9
      + C (-10000000 : ℚ) * X ^ 8
      + C (100000 : ℚ) * X ^ 7
      + C (-90000 : ℚ) * X ^ 5
      + C (-1000 : ℚ) * X ^ 4
      + C (1100 : ℚ) * X ^ 3
      + C (-10 : ℚ) * X ^ 2
      + C (-9 : ℚ) * X ^ 1 + 1 := by
  let s := PowerSeries.mk (fun n => (a n : ℚ))
  have hring : s * ((X - 1) * (X + 1) * (10 * X - 1)) =
      C (1 : ℚ) * (s * X ^ 0) + C (-10 : ℚ) * (s * X ^ 1) + C (-1 : ℚ) * (s * X ^ 2) + C (10 : ℚ) * (s * X ^ 3) := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hring]
  ext n
  simp only [map_add, coeff_C_mul]
  simp only [coeff_mul_X_pow', coeff_X_pow, coeff_one, s, coeff_mk]
  by_cases hn : n ≤ 33
  · simp only [initial_value _ hn, initial_value (n-0) (by omega : n-0≤33),
      initial_value (n-1) (by omega : n-1≤33), initial_value (n-2) (by omega : n-2≤33),
      initial_value (n-3) (by omega : n-3≤33)]
    interval_cases n <;> decide +kernel
  · have hrec : (a n : ℚ) = 10 * a (n-1) + a (n-2) - 10 * a (n-3) := by
      exact_mod_cast rec_claim n (by omega)
    simp only [if_neg (show n ≠ 33 by omega), if_neg (show n ≠ 32 by omega), if_neg (show n ≠ 31 by omega), if_neg (show n ≠ 30 by omega), if_neg (show n ≠ 13 by omega), if_neg (show n ≠ 12 by omega), if_neg (show n ≠ 11 by omega), if_neg (show n ≠ 10 by omega), if_neg (show n ≠ 9 by omega), if_neg (show n ≠ 8 by omega), if_neg (show n ≠ 7 by omega), if_neg (show n ≠ 5 by omega), if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 0 by omega), if_pos (show 0 ≤ n by omega), if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega), Nat.sub_zero, mul_zero, add_zero]
    linarith

end StripProof_S_oeis_a283405
lemma cell_bridge (n : ℕ) (x y : ℤ) : OMA.S_oeis_a283405.cell 637 n x y = state n x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [OMA.S_oeis_a283405.cell, state, step, ih]
    congr 1
    omega

lemma value_bridge (n : ℕ) : OMA.S_oeis_a283405.a n = (a n : ℤ) := by
  unfold OMA.S_oeis_a283405.a a
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [cell_bridge]
  split <;> rename_i h
  · simp [h]
  · simp [Bool.eq_false_iff.mpr h]


end Rule637

open Rule637

theorem OMA.solution : type_of% @OMA.S_oeis_a283405.main := by
  simp only [value_bridge, Int.cast_natCast]
  refine ⟨?_, ?_⟩
  · intro n hn
    exact_mod_cast rec_claim n hn
  · rw [gf_claim]
    simp only [map_neg, map_ofNat, pow_one]
    ring
