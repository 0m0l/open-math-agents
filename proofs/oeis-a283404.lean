import OMAStatements.S_oeis_a283404

-- Sections 1-4 (the symmetries, the light cone, the verified grid evaluator, the periodic moving
-- front triangle and the stable axis strip of Rule 637) are taken from @longling12's proof of
-- A283407 (same automaton, other half of the axis), pull request #24203. Section 5 and the bridge
-- are new: here the axis is read from the left edge to the origin.

namespace Adapt283404

open PowerSeries


def step (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 637 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))


def state : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => step (state n)


def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n ((i : ℤ) - n) 0).toNat * 10 ^ (n - i)


section StripProof_S_oeis_a283404
open Adapt283404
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

def initList : List ℕ := [1, 10, 100, 1011, 10001, 101110, 1000110, 10111110, 100011100, 1011111011, 10001110001, 101111111110, 1000111111110, 10111111111110, 100011111111110, 1011111111111110, 10001111111111110, 101111111111111110, 1000111111111111110, 10111111111111111110, 100011111111111111110, 1011111111111111111110, 10001111111111111111110, 101111111111111111111110, 1000111111111111111111110, 10111111111111111111111110, 100011111111111111111111110, 1011111111111111111111111110, 10001111111111111111111111110, 101111111111111111111111111110, 1000111111111111111111111111100, 10111111111111111111111111111111, 100011111111111111111111111111111, 1011111111111111111111111111111111]

lemma a_vals : ∀ i < 34, a i = initList.getD i 0 := by
  simp only [a, state_eq_cfg]
  decide +kernel

lemma a_val_0 : a 0 = 1 := a_vals _ (by decide)
lemma a_val_1 : a 1 = 10 := a_vals _ (by decide)
lemma a_val_2 : a 2 = 100 := a_vals _ (by decide)
lemma a_val_3 : a 3 = 1011 := a_vals _ (by decide)
lemma a_val_4 : a 4 = 10001 := a_vals _ (by decide)
lemma a_val_5 : a 5 = 101110 := a_vals _ (by decide)
lemma a_val_6 : a 6 = 1000110 := a_vals _ (by decide)
lemma a_val_7 : a 7 = 10111110 := a_vals _ (by decide)
lemma a_val_8 : a 8 = 100011100 := a_vals _ (by decide)
lemma a_val_9 : a 9 = 1011111011 := a_vals _ (by decide)
lemma a_val_10 : a 10 = 10001110001 := a_vals _ (by decide)
lemma a_val_11 : a 11 = 101111111110 := a_vals _ (by decide)
lemma a_val_12 : a 12 = 1000111111110 := a_vals _ (by decide)
lemma a_val_13 : a 13 = 10111111111110 := a_vals _ (by decide)
lemma a_val_14 : a 14 = 100011111111110 := a_vals _ (by decide)
lemma a_val_15 : a 15 = 1011111111111110 := a_vals _ (by decide)
lemma a_val_16 : a 16 = 10001111111111110 := a_vals _ (by decide)
lemma a_val_17 : a 17 = 101111111111111110 := a_vals _ (by decide)
lemma a_val_18 : a 18 = 1000111111111111110 := a_vals _ (by decide)
lemma a_val_19 : a 19 = 10111111111111111110 := a_vals _ (by decide)
lemma a_val_20 : a 20 = 100011111111111111110 := a_vals _ (by decide)
lemma a_val_21 : a 21 = 1011111111111111111110 := a_vals _ (by decide)
lemma a_val_22 : a 22 = 10001111111111111111110 := a_vals _ (by decide)
lemma a_val_23 : a 23 = 101111111111111111111110 := a_vals _ (by decide)
lemma a_val_24 : a 24 = 1000111111111111111111110 := a_vals _ (by decide)
lemma a_val_25 : a 25 = 10111111111111111111111110 := a_vals _ (by decide)
lemma a_val_26 : a 26 = 100011111111111111111111110 := a_vals _ (by decide)
lemma a_val_27 : a 27 = 1011111111111111111111111110 := a_vals _ (by decide)
lemma a_val_28 : a 28 = 10001111111111111111111111110 := a_vals _ (by decide)
lemma a_val_29 : a 29 = 101111111111111111111111111110 := a_vals _ (by decide)
lemma a_val_30 : a 30 = 1000111111111111111111111111100 := a_vals _ (by decide)
lemma a_val_31 : a 31 = 10111111111111111111111111111111 := a_vals _ (by decide)
lemma a_val_32 : a 32 = 100011111111111111111111111111111 := a_vals _ (by decide)
lemma a_val_33 : a 33 = 1011111111111111111111111111111111 := a_vals _ (by decide)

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

-- 5. Left-to-origin reading: decomposition, recurrence, and generating function
def tailVal (r : ℕ) : ℤ :=
  ∑ i ∈ Finset.range 4, ((evalTri (triSeq r) (i : ℤ) 0).toNat : ℤ) * 10 ^ (3 - i)

def G (m : ℕ) : ℤ := ∑ x ∈ Finset.range m, (10 : ℤ) ^ (m - 1 - x)

lemma G_succ (m : ℕ) : G (m + 1) = 10 * G m + 1 := by
  unfold G
  rw [Finset.sum_range_succ, Finset.mul_sum]
  have h0 : (10 : ℤ) ^ (m + 1 - 1 - m) = 1 := by
    rw [show m + 1 - 1 - m = 0 by omega]; norm_num
  have hs : ∑ x ∈ Finset.range m, (10 : ℤ) ^ (m + 1 - 1 - x) = ∑ x ∈ Finset.range m, 10 * (10 : ℤ) ^ (m - 1 - x) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    rw [show m + 1 - 1 - x = (m - 1 - x) + 1 by omega, pow_succ]; ring
  rw [hs, h0]

lemma a_decomp (n : ℕ) (hn : 31 ≤ n) :
    (a n : ℤ) = 10 ^ (n - 3) * tailVal ((n - 31) % 8) + G (n - 3) := by
  unfold a G
  push_cast
  have hsplit : n + 1 = 4 + (n - 3) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hm := triMatch_seq (n - 31)
  have htn : 31 + (n - 31) = n := by omega
  rw [htn, triSeq_mod] at hm
  congr 1
  · unfold tailVal
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    have hx : ((i : ℕ) : ℤ) - (n : ℤ) = -((n : ℤ) - (i : ℤ)) := by ring
    rw [hx, state_neg_x, hm (i : ℤ) 0 (by omega)]
    have hp : (10 : ℤ) ^ (n - i) = 10 ^ (n - 3) * 10 ^ (3 - i) := by
      rw [← pow_add]; congr 1; omega
    rw [hp]; ring
  · apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_range] at hx
    have hs : state n (((4 + x : ℕ) : ℤ) - (n : ℤ)) 0 = true := by
      apply strip_hold n hn
      rw [abs_of_nonpos (by omega)]
      omega
    rw [hs]
    have he : n - (4 + x) = n - 3 - 1 - x := by omega
    rw [he]
    simp

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
lemma tail_periodic : ∀ r0 ∈ List.range 8,
    10 * tailVal ((r0 + 3) % 8) - tailVal ((r0 + 2) % 8) -
      10 * tailVal ((r0 + 1) % 8) + tailVal r0 = 0 := by decide

lemma rec_claim (n : ℕ) (hn : 33 < n) :
    (a n : ℤ) = a (n - 1) + 100 * a (n - 2) - 100 * a (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 34 := ⟨n - 34, by omega⟩
  rw [a_decomp (m + 34) (by omega), a_decomp (m + 34 - 1) (by omega),
    a_decomp (m + 34 - 2) (by omega), a_decomp (m + 34 - 3) (by omega)]
  have e0 : (m + 34 - 31) % 8 = (m % 8 + 3) % 8 := by omega
  have e1 : (m + 34 - 1 - 31) % 8 = (m % 8 + 2) % 8 := by omega
  have e2 : (m + 34 - 2 - 31) % 8 = (m % 8 + 1) % 8 := by omega
  have e3 : (m + 34 - 3 - 31) % 8 = m % 8 := by omega
  have p0 : m + 34 - 3 = m + 31 := by omega
  have p1 : m + 34 - 1 - 3 = m + 30 := by omega
  have p2 : m + 34 - 2 - 3 = m + 29 := by omega
  have p3 : m + 34 - 3 - 3 = m + 28 := by omega
  rw [e0, e1, e2, e3, p3, p1, p2, p0]
  have hr_lt : m % 8 < 8 := Nat.mod_lt _ (by decide)
  have hp := tail_periodic (m % 8) (by rw [List.mem_range]; exact hr_lt)
  generalize m % 8 = r at hp ⊢
  generalize tailVal = tv at hp ⊢
  have q1 : (10 : ℤ) ^ (m + 31) = 1000 * 10 ^ (m + 28) := by
    rw [show m + 31 = (m + 28) + 3 by omega, pow_add]; ring
  have q2 : (10 : ℤ) ^ (m + 30) = 100 * 10 ^ (m + 28) := by
    rw [show m + 30 = (m + 28) + 2 by omega, pow_add]; ring
  have q3 : (10 : ℤ) ^ (m + 29) = 10 * 10 ^ (m + 28) := by
    rw [show m + 29 = (m + 28) + 1 by omega, pow_add]; ring
  have g1 : G (m + 29) = 10 * G (m + 28) + 1 := G_succ (m + 28)
  have g2 : G (m + 30) = 10 * G (m + 29) + 1 := G_succ (m + 29)
  have g3 : G (m + 31) = 10 * G (m + 30) + 1 := G_succ (m + 30)
  rw [q1, q2, q3, g3, g2, g1]
  generalize (10 : ℤ) ^ (m + 28) = P
  linear_combination (100 * P) * hp

lemma gf_claim :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) * (10 * X - 1) * (10 * X + 1)) =
      -1100 * X ^ 33 + 1000 * X ^ 32 + 11 * X ^ 31 - 10 * X ^ 30 - 110900 * X ^ 13 + 101000 * X ^ 12 + 10009 * X ^ 11 - 10 * X ^ 10 - 89 * X ^ 9 - 10 * X ^ 8 + 100 * X ^ 7 + 9 * X ^ 5 - 10 * X ^ 4 + 11 * X ^ 3 - 10 * X ^ 2 + 9 * X + 1 := by
  let s := PowerSeries.mk (fun n => (a n : ℤ))
  have hring : s * ((X - 1) * (10 * X - 1) * (10 * X + 1)) =
      C (1 : ℤ) * (s * X ^ 0) + C (-1 : ℤ) * (s * X ^ 1) + C (-100 : ℤ) * (s * X ^ 2) + C (100 : ℤ) * (s * X ^ 3) := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hring]
  have hrhs : (-1100 * X ^ 33 + 1000 * X ^ 32 + 11 * X ^ 31 - 10 * X ^ 30 - 110900 * X ^ 13 + 101000 * X ^ 12 + 10009 * X ^ 11 - 10 * X ^ 10 - 89 * X ^ 9 - 10 * X ^ 8 + 100 * X ^ 7 + 9 * X ^ 5 - 10 * X ^ 4 + 11 * X ^ 3 - 10 * X ^ 2 + 9 * X + 1 : PowerSeries ℤ) =
      C (1 : ℤ) * X ^ 0 + C (9 : ℤ) * X ^ 1 + C (-10 : ℤ) * X ^ 2 + C (11 : ℤ) * X ^ 3 + C (-10 : ℤ) * X ^ 4 + C (9 : ℤ) * X ^ 5 + C (100 : ℤ) * X ^ 7 + C (-10 : ℤ) * X ^ 8 + C (-89 : ℤ) * X ^ 9 + C (-10 : ℤ) * X ^ 10 + C (10009 : ℤ) * X ^ 11 + C (101000 : ℤ) * X ^ 12 + C (-110900 : ℤ) * X ^ 13 + C (-10 : ℤ) * X ^ 30 + C (11 : ℤ) * X ^ 31 + C (1000 : ℤ) * X ^ 32 + C (-1100 : ℤ) * X ^ 33 := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hrhs]
  ext n
  simp only [map_add, coeff_C_mul]
  simp only [coeff_mul_X_pow', coeff_X_pow, s, coeff_mk]
  by_cases hn : n ≤ 33
  · interval_cases n <;> norm_num [a_val_0, a_val_1, a_val_2, a_val_3, a_val_4, a_val_5, a_val_6, a_val_7, a_val_8, a_val_9, a_val_10, a_val_11, a_val_12, a_val_13, a_val_14, a_val_15, a_val_16, a_val_17, a_val_18, a_val_19, a_val_20, a_val_21, a_val_22, a_val_23, a_val_24, a_val_25, a_val_26, a_val_27, a_val_28, a_val_29, a_val_30, a_val_31, a_val_32, a_val_33]
  · have hrec := rec_claim n (by omega)
    simp [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 7 by omega, show n ≠ 8 by omega, show n ≠ 9 by omega, show n ≠ 10 by omega, show n ≠ 11 by omega, show n ≠ 12 by omega, show n ≠ 13 by omega, show n ≠ 30 by omega, show n ≠ 31 by omega, show n ≠ 32 by omega, show n ≠ 33 by omega, show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega]
    linarith

end StripProof_S_oeis_a283404


lemma previous : (∀ n : ℕ, 33 < n → (a n : ℤ) = a (n - 1) + 100 * a (n - 2) - 100 * a (n - 3)) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) * ((X - 1) * (10 * X - 1) * (10 * X + 1)) =
      -1100 * X ^ 33 + 1000 * X ^ 32 + 11 * X ^ 31 - 10 * X ^ 30 - 110900 * X ^ 13 + 101000 * X ^ 12 + 10009 * X ^ 11 - 10 * X ^ 10 - 89 * X ^ 9 - 10 * X ^ 8 + 100 * X ^ 7 + 9 * X ^ 5 - 10 * X ^ 4 + 11 * X ^ 3 - 10 * X ^ 2 + 9 * X + 1 :=
  ⟨rec_claim, gf_claim⟩

lemma cell_bridge (n : ℕ) (x y : ℤ) : OMA.S_oeis_a283404.cell 637 n x y = state n x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [OMA.S_oeis_a283404.cell, state, step, ih]
    congr 1
    omega

lemma value_bridge (n : ℕ) : OMA.S_oeis_a283404.a n = (a n : ℤ) := by
  unfold OMA.S_oeis_a283404.a a
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [cell_bridge]
  split <;> rename_i h
  · simp [h]
  · simp [Bool.eq_false_iff.mpr h]

lemma map_series (f : ℕ → ℤ) :
    PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk f) =
      PowerSeries.mk (fun n => (f n : ℚ)) := by
  ext n
  simp
end Adapt283404

open Adapt283404 (value_bridge map_series previous)

theorem OMA.solution : type_of% @OMA.S_oeis_a283404.main := by
  simp only [value_bridge]
  obtain ⟨hrec, hgf⟩ := previous
  refine ⟨?_ , ?_ ⟩
  · intro n hn
    exact_mod_cast hrec n hn
  · have h := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hgf
    simpa only [map_mul, map_one, map_add, map_sub, map_pow, map_neg, map_ofNat, PowerSeries.map_X, map_series, Int.cast_natCast] using h
