import OMAStatements.S_oeis_a283402

/-!
The Rule 633 plane, finite grid evaluator, moving triangle and stable strip are
adapted from @clementtrecourt's proof of A283400, sections 1–4. That proof
adapts @longling12's Rule 637 construction for A283407. Here the half-axis
is read from the left boundary to the origin in base two.

* https://github.com/lefttosolve2/open-math-agents/blob/17f19ea0e677c8957f3e3a1d22e855680826412f/proofs/oeis-a283400.lean
* https://github.com/lefttosolve2/open-math-agents/blob/ed529779c21a132f02338dfb1bd0ba65e681a2b0/proofs/oeis-a283407.lean
-/

namespace Adapt283402

open PowerSeries


def step (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  Nat.testBit 633 ((s x y).toNat + 2 * ((s (x - 1) y).toNat + (s (x + 1) y).toNat +
    (s x (y - 1)).toNat + (s x (y + 1)).toNat))


def state : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => step (state n)


def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (state n ((i : ℤ) - n) 0).toNat * 2 ^ (n - i)


section StripProof_S_oeis_a283402
open Adapt283402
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

def initList : List ℕ := [1, 0, 3, 1, 14, 6, 62, 28, 251, 113, 1022, 510, 4094, 2046, 16382, 8190, 65534, 32766, 262142, 131070, 1048574, 524286, 4194302, 2097148, 16777215, 8388607, 67108863, 33554431, 268435455, 134217727, 1073741823, 536870911, 4294967295, 2147483647]

lemma a_vals : ∀ i < 34, a i = initList.getD i 0 := by
  simp only [a, state_eq_cfg]
  decide +kernel

lemma a_val_0 : a 0 = 1 := a_vals _ (by decide)
lemma a_val_1 : a 1 = 0 := a_vals _ (by decide)
lemma a_val_2 : a 2 = 3 := a_vals _ (by decide)
lemma a_val_3 : a 3 = 1 := a_vals _ (by decide)
lemma a_val_4 : a 4 = 14 := a_vals _ (by decide)
lemma a_val_5 : a 5 = 6 := a_vals _ (by decide)
lemma a_val_6 : a 6 = 62 := a_vals _ (by decide)
lemma a_val_7 : a 7 = 28 := a_vals _ (by decide)
lemma a_val_8 : a 8 = 251 := a_vals _ (by decide)
lemma a_val_9 : a 9 = 113 := a_vals _ (by decide)
lemma a_val_10 : a 10 = 1022 := a_vals _ (by decide)
lemma a_val_11 : a 11 = 510 := a_vals _ (by decide)
lemma a_val_12 : a 12 = 4094 := a_vals _ (by decide)
lemma a_val_13 : a 13 = 2046 := a_vals _ (by decide)
lemma a_val_14 : a 14 = 16382 := a_vals _ (by decide)
lemma a_val_15 : a 15 = 8190 := a_vals _ (by decide)
lemma a_val_16 : a 16 = 65534 := a_vals _ (by decide)
lemma a_val_17 : a 17 = 32766 := a_vals _ (by decide)
lemma a_val_18 : a 18 = 262142 := a_vals _ (by decide)
lemma a_val_19 : a 19 = 131070 := a_vals _ (by decide)
lemma a_val_20 : a 20 = 1048574 := a_vals _ (by decide)
lemma a_val_21 : a 21 = 524286 := a_vals _ (by decide)
lemma a_val_22 : a 22 = 4194302 := a_vals _ (by decide)
lemma a_val_23 : a 23 = 2097148 := a_vals _ (by decide)
lemma a_val_24 : a 24 = 16777215 := a_vals _ (by decide)
lemma a_val_25 : a 25 = 8388607 := a_vals _ (by decide)
lemma a_val_26 : a 26 = 67108863 := a_vals _ (by decide)
lemma a_val_27 : a 27 = 33554431 := a_vals _ (by decide)
lemma a_val_28 : a 28 = 268435455 := a_vals _ (by decide)
lemma a_val_29 : a 29 = 134217727 := a_vals _ (by decide)
lemma a_val_30 : a 30 = 1073741823 := a_vals _ (by decide)
lemma a_val_31 : a 31 = 536870911 := a_vals _ (by decide)
lemma a_val_32 : a 32 = 4294967295 := a_vals _ (by decide)
lemma a_val_33 : a 33 = 2147483647 := a_vals _ (by decide)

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
      Nat.testBit 633 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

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

def tri0 : List (List Bool) := [[false], [false, false, false], [false, true, false, true, false], [false, false, false, true, false, false, false], [false, true, false, true, true, true, false, true, false], [false, false, false, true, false, true, false, true, false, false, false]]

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

end StripProof_S_oeis_a283402
end Adapt283402

/-! Binary left-edge readout of Rule 633. The stable-strip decomposition and
recurrence calculation adapt the proof of OEIS A283400. -/

namespace Adapt283402

def tailVal (r : ℕ) : ℤ :=
  ∑ i ∈ Finset.range 4, ((evalTri (triSeq r) (i : ℤ) 0).toNat : ℤ) * 2 ^ (3 - i)

def G (k : ℕ) : ℤ := ∑ x ∈ Finset.range k, (2 : ℤ) ^ x

lemma G_succ (k : ℕ) : G (k + 1) = G k + 2 ^ k := by
  unfold G; rw [Finset.sum_range_succ]

lemma a_decomp (n : ℕ) (hn : 31 ≤ n) :
    (a n : ℤ) = 2 ^ (n - 3) * tailVal ((n - 31) % 8) + G (n - 3) := by
  unfold a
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
    have hp : (2 : ℤ) ^ (n - i) = 2 ^ (n - 3) * 2 ^ (3 - i) := by
      rw [← pow_add]; congr 1; omega
    rw [hp]; ring
  · unfold G
    rw [← Finset.sum_range_reflect (fun x => (2 : ℤ) ^ x) (n - 3)]
    apply Finset.sum_congr rfl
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
    8 * tailVal ((r0 + 3) % 8) - 4 * tailVal ((r0 + 2) % 8) -
      8 * tailVal ((r0 + 1) % 8) - (-4) * tailVal r0 +
      (7 - 3 - 4) = 0 := by decide

lemma rec_big (m : ℕ) :
    (a (m + 34) : ℤ) = a (m + 34 - 1) + 4 * a (m + 34 - 2) - 4 * a (m + 34 - 3) := by
  rw [a_decomp (m + 34) (by omega), a_decomp (m + 34 - 1) (by omega),
    a_decomp (m + 34 - 2) (by omega), a_decomp (m + 34 - 3) (by omega)]
  have e0 : (m + 34 - 31) % 8 = (m % 8 + 3) % 8 := by omega
  have e1 : (m + 34 - 1 - 31) % 8 = (m % 8 + 2) % 8 := by omega
  have e2 : (m + 34 - 2 - 31) % 8 = (m % 8 + 1) % 8 := by omega
  have e3 : (m + 34 - 3 - 31) % 8 = m % 8 := by omega
  have p3 : m + 34 - 3 - 3 = m + 28 := by omega
  have p1 : m + 34 - 1 - 3 = m + 30 := by omega
  have p2 : m + 34 - 2 - 3 = m + 29 := by omega
  have p0 : m + 34 - 3 = m + 31 := by omega
  rw [e0, e1, e2, e3, p3, p1, p2, p0]
  have hr_lt : m % 8 < 8 := Nat.mod_lt _ (by decide)
  have hp := tail_periodic (m % 8) (by rw [List.mem_range]; exact hr_lt)
  generalize m % 8 = r at hp ⊢
  generalize tailVal = tv at hp ⊢
  obtain ⟨q, hq⟩ : ∃ q, q = m + 28 := ⟨_, rfl⟩
  rw [show m + 31 = q + 1 + 1 + 1 by omega, show m + 30 = q + 1 + 1 by omega,
    show m + 29 = q + 1 by omega, show m + 28 = q by omega]
  simp only [G_succ, pow_succ]
  generalize G q = g
  generalize (2 : ℤ) ^ q = P
  linear_combination P * hp

lemma rec_claim (n : ℕ) (hn : 26 < n) :
    (a n : ℤ) = a (n - 1) + 4 * a (n - 2) - 4 * a (n - 3) := by
  by_cases hbig : 34 ≤ n
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 34 := ⟨n - 34, by omega⟩
    exact rec_big m
  · interval_cases n <;> norm_num [a_val_24, a_val_25, a_val_26, a_val_27, a_val_28, a_val_29, a_val_30, a_val_31, a_val_32, a_val_33]

end Adapt283402

namespace Rule633Binary
open PowerSeries

/-- Adapted from Clem's coefficient proof of A283400, using the binary axis
weights from A283402. The recurrence and the finite prefix are the inputs. -/
theorem generating (f : ℕ → ℚ)
    (hrec : ∀ n : ℕ, 27 ≤ n → f n = f (n-1) + 4*f (n-2) - 4*f (n-3))
    (hprefix : ∀ n : ℕ, n ≤ 26 → f n =
      (([1, 0, 3, 1, 14, 6, 62, 28, 251, 113, 1022, 510, 4094, 2046, 16382, 8190, 65534, 32766, 262142, 131070, 1048574, 524286, 4194302, 2097148, 16777215, 8388607, 67108863] : List ℕ).getD n 0 : ℚ)) :
    mk f * ((X - 1) * (2 * X - 1) * (2 * X + 1)) = -12 * X ^ 26 + 8 * X ^ 25 + 3 * X ^ 24 - 2 * X ^ 23 - 52 * X ^ 12 + 40 * X ^ 11 + 17 * X ^ 10 - 2 * X ^ 9 - X ^ 8 - 2 * X ^ 7 + 4 * X ^ 6 + X ^ 4 + 2 * X ^ 3 - X ^ 2 - X + 1 := by
  let s := mk f
  have hden : s * ((X - 1) * (2 * X - 1) * (2 * X + 1)) =
      C (1 : ℚ) * (s * X^0) + C (-1 : ℚ) * (s * X^1) +
      C (-4 : ℚ) * (s * X^2) + C (4 : ℚ) * (s * X^3) := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  have hnum : (-12 * X ^ 26 + 8 * X ^ 25 + 3 * X ^ 24 - 2 * X ^ 23 - 52 * X ^ 12 + 40 * X ^ 11 + 17 * X ^ 10 - 2 * X ^ 9 - X ^ 8 - 2 * X ^ 7 + 4 * X ^ 6 + X ^ 4 + 2 * X ^ 3 - X ^ 2 - X + 1 : PowerSeries ℚ) =
      C (1 : ℚ) * X^0 + C (-1 : ℚ) * X^1 + C (-1 : ℚ) * X^2 + C (2 : ℚ) * X^3 +
      C (1 : ℚ) * X^4 + C (4 : ℚ) * X^6 + C (-2 : ℚ) * X^7 + C (-1 : ℚ) * X^8 +
      C (-2 : ℚ) * X^9 + C (17 : ℚ) * X^10 + C (40 : ℚ) * X^11 + C (-52 : ℚ) * X^12 +
      C (-2 : ℚ) * X^23 + C (3 : ℚ) * X^24 + C (8 : ℚ) * X^25 + C (-12 : ℚ) * X^26 := by
    simp only [map_neg, map_one, map_ofNat]
    ring
  rw [hden, hnum]
  ext n
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_C, s, coeff_mk]
  by_cases hn : n ≤ 26
  · simp only [hprefix (n-0) (by omega), hprefix (n-1) (by omega),
      hprefix (n-2) (by omega), hprefix (n-3) (by omega)]
    interval_cases n <;> norm_num [List.getD]
  · have h := hrec n (by omega)
    simp (disch := omega) only [if_neg, if_pos, Nat.sub_zero]
    linarith only [h]

end Rule633Binary

namespace Adapt283402

/-- The project uses the same von Neumann neighborhood, in a different order. -/
theorem cell_bridge (n : ℕ) (x y : ℤ) : OMA.S_oeis_a283402.cell 633 n x y = state n x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    simp only [OMA.S_oeis_a283402.cell, state, step, ih]
    congr 1
    omega

theorem value_bridge (n : ℕ) : OMA.S_oeis_a283402.a n = (a n : ℤ) := by
  unfold OMA.S_oeis_a283402.a a
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [cell_bridge]
  split <;> rename_i h
  · simp [h]
  · simp [Bool.eq_false_iff.mpr h]

end Adapt283402

theorem OMA.solution : type_of% @OMA.S_oeis_a283402.main := by
  have hrec (n : ℕ) (hn : 27 ≤ n) : (OMA.S_oeis_a283402.a n : ℚ) =
      OMA.S_oeis_a283402.a (n-1) + 4*OMA.S_oeis_a283402.a (n-2) - 4*OMA.S_oeis_a283402.a (n-3) := by
    simp only [Adapt283402.value_bridge, Int.cast_natCast]
    exact_mod_cast Adapt283402.rec_claim n hn
  refine ⟨hrec, Rule633Binary.generating _ hrec ?_⟩
  intro n hn
  simp only [Adapt283402.value_bridge, Int.cast_natCast]
  interval_cases n <;> norm_num [Adapt283402.a_val_0, Adapt283402.a_val_1, Adapt283402.a_val_2, Adapt283402.a_val_3, Adapt283402.a_val_4, Adapt283402.a_val_5, Adapt283402.a_val_6, Adapt283402.a_val_7, Adapt283402.a_val_8, Adapt283402.a_val_9, Adapt283402.a_val_10, Adapt283402.a_val_11, Adapt283402.a_val_12, Adapt283402.a_val_13, Adapt283402.a_val_14, Adapt283402.a_val_15, Adapt283402.a_val_16, Adapt283402.a_val_17, Adapt283402.a_val_18, Adapt283402.a_val_19, Adapt283402.a_val_20, Adapt283402.a_val_21, Adapt283402.a_val_22, Adapt283402.a_val_23, Adapt283402.a_val_24, Adapt283402.a_val_25, Adapt283402.a_val_26, List.getD]
