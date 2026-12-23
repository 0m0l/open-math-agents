import OMAReductions.R_oeis_a283405_R1

-- Reused from the merged proof file proofs/oeis-a283405.lean of this repository (Apache 2.0), adapted to this step.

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
lemma state_neg (t : ℕ) : ∀ x y : ℤ, state t (-x) y = state t x y ∧ state t x (-y) = state t x y := by
  induction t <;> intro x y
  · simp [state]
  · simp only [state, step, show -x - 1 = -(x + 1) by omega, show -x + 1 = -(x - 1) by omega,
      show -y - 1 = -(y + 1) by omega, show -y + 1 = -(y - 1) by omega, *]
    constructor <;> congr 1 <;> omega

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

-- 2. O(1)-per-cell sliding-window grid evaluator
def lookupL {α : Type} : List α → ℕ → α → α
  | [], _, d => d
  | b :: _, 0, _ => b
  | _ :: bs, i + 1, d => lookupL bs i d

def buildL {α : Type} : ℕ → (ℕ → α) → List α
  | 0, _ => []
  | n + 1, f => f 0 :: buildL n (fun i => f (i + 1))

lemma lookupL_buildL {α : Type} (n : ℕ) (f : ℕ → α) (i : ℕ) (d : α) :
    lookupL (buildL n f) i d = if i < n then f i else d := by
  induction n generalizing f i with
  | zero => simp [buildL, lookupL]
  | succ n ih =>
    cases i with
    | zero => simp [buildL, lookupL]
    | succ i => simp only [buildL, lookupL, ih, Nat.succ_lt_succ_iff]

lemma lookupL_map {α β : Type} (f : α → β) (xs : List α) (i : ℕ) (da : α) (db : β)
    (hi : i < xs.length) :
    lookupL (xs.map f) i db = f (lookupL xs i da) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons _ xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simp at hi; omega)

lemma lookupL_append {α : Type} (xs ys : List α) (i : ℕ) (d : α) :
    lookupL (xs ++ ys) i d = if i < xs.length then lookupL xs i d else lookupL ys (i - xs.length) d := by
  induction xs generalizing i with
  | nil => simp [lookupL]
  | cons _ xs ih =>
    cases i with
    | zero => rfl
    | succ i => simp only [List.cons_append, lookupL, List.length_cons, Nat.succ_lt_succ_iff, Nat.succ_sub_succ_eq_sub, ih]

lemma lookupL_replicate_same {α : Type} (n i : ℕ) (v : α) :
    lookupL (List.replicate n v) i v = v := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

lemma lookupL_out {α : Type} (xs : List α) (i : ℕ) (d : α) (h : xs.length ≤ i) :
    lookupL xs i d = d := by
  induction xs generalizing i with
  | nil => rfl
  | cons _ xs ih =>
    cases i with
    | zero => simp at h
    | succ i => exact ih i (by simp at h; omega)

lemma lookupL_in_mem {α : Type} (xs : List α) (i : ℕ) (d : α) (hi : i < xs.length) :
    lookupL xs i d ∈ xs := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp [lookupL]
    | succ i => exact List.mem_cons_of_mem x (ih i (by simp at hi; omega))

lemma lookupL_congr_default {α : Type} (xs : List α) (i : ℕ) (d1 d2 : α) (hi : i < xs.length) :
    lookupL xs i d1 = lookupL xs i d2 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons _ xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (by simp at hi; omega)

def pad1 {α : Type} (v : α) (xs : List α) : List α :=
  v :: v :: (xs ++ [v, v])

lemma length_pad1 {α : Type} (v : α) (xs : List α) : (pad1 v xs).length = xs.length + 4 := by
  simp [pad1]

lemma lookupL_pad1 {α : Type} (v : α) (xs : List α) (n i : ℕ) (h : xs.length = n) :
    lookupL (pad1 v xs) i v = if 2 ≤ i ∧ i < n + 2 then lookupL xs (i - 2) v else v := by
  subst h
  cases i with
  | zero => simp [pad1, lookupL]
  | succ i =>
    cases i with
    | zero => simp [pad1, lookupL]
    | succ j =>
      simp only [pad1, lookupL, lookupL_append]
      by_cases hj : j < xs.length
      · have hcond : 2 ≤ j + 1 + 1 ∧ j + 1 + 1 < xs.length + 2 := by omega
        simp [hj, hcond]
      · have hcond : ¬(2 ≤ j + 1 + 1 ∧ j + 1 + 1 < xs.length + 2) := by omega
        simp only [if_neg hj, if_neg hcond]
        rcases (show j - xs.length = 0 ∨ j - xs.length = 1 ∨ 2 ≤ j - xs.length by omega) with h0 | h1 | h2
        · rw [h0]; rfl
        · rw [h1]; rfl
        · exact lookupL_out [v, v] (j - xs.length) v (by simp; omega)

def stepRow3 : List Bool → List Bool → List Bool → List Bool
  | _ :: d :: ds, l :: c :: r :: cs, _ :: u :: us =>
      Nat.testBit 637 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat)) ::
        stepRow3 (d :: ds) (c :: r :: cs) (u :: us)
  | _, _, _ => []

lemma length_stepRow3 (r1 r2 r3 : List Bool) (n : ℕ)
    (h1 : r1.length = n + 2) (h2 : r2.length = n + 2) (h3 : r3.length = n + 2) :
    (stepRow3 r1 r2 r3).length = n := by
  induction n generalizing r1 r2 r3 with
  | zero =>
    match r2 with
    | [_, _] => simp [stepRow3]
    | [] | [_] | _ :: _ :: _ :: _ => simp at h2
  | succ n ih =>
    match r1, r2, r3 with
    | _ :: b1 :: cs1, _ :: b2 :: c2 :: cs2, _ :: b3 :: cs3 =>
      simp only [stepRow3, List.length_cons]
      rw [ih (b1 :: cs1) (b2 :: c2 :: cs2) (b3 :: cs3)
        (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega) (by simp at h3 ⊢; omega)]
    | [], _, _ | [_], _, _ => simp at h1
    | _, [], _ | _, [_], _ | _, [_, _], _ => simp at h2
    | _, _, [] | _, _, [_] => simp at h3

lemma lookupL_stepRow3 (r1 r2 r3 : List Bool) (n i : ℕ) (d : Bool)
    (h1 : r1.length = n + 2) (h2 : r2.length = n + 2) (h3 : r3.length = n + 2) (hi : i < n) :
    lookupL (stepRow3 r1 r2 r3) i d =
      Nat.testBit 637 ((lookupL r2 (i + 1) d).toNat + 2 *
        ((lookupL r2 i d).toNat + (lookupL r2 (i + 2) d).toNat +
         (lookupL r1 (i + 1) d).toNat + (lookupL r3 (i + 1) d).toNat)) := by
  induction i generalizing r1 r2 r3 n with
  | zero =>
    rcases n with _ | n
    · omega
    match r1, r2, r3 with
    | _ :: _ :: _, _ :: _ :: _ :: _, _ :: _ :: _ => rfl
    | [], _, _ | [_], _, _ => simp at h1
    | _, [], _ | _, [_], _ | _, [_, _], _ => simp at h2
    | _, _, [] | _, _, [_] => simp at h3
  | succ i ih =>
    rcases n with _ | n
    · omega
    match r1, r2, r3 with
    | _ :: b1 :: cs1, _ :: b2 :: c2 :: cs2, _ :: b3 :: cs3 =>
      simp only [stepRow3, lookupL]
      exact ih (b1 :: cs1) (b2 :: c2 :: cs2) (b3 :: cs3) n
        (by simp at h1 ⊢; omega) (by simp at h2 ⊢; omega) (by simp at h3 ⊢; omega) (by omega)

def stepGrid : List (List Bool) → List (List Bool)
  | r1 :: r2 :: r3 :: rs => stepRow3 r1 r2 r3 :: stepGrid (r2 :: r3 :: rs)
  | _ => []

lemma length_stepGrid (ps : List (List Bool)) (m w : ℕ)
    (hlen : ps.length = m + 2) (hrow : ∀ r ∈ ps, r.length = w + 2) :
    (stepGrid ps).length = m ∧ ∀ r ∈ stepGrid ps, r.length = w := by
  induction m generalizing ps with
  | zero =>
    match ps with
    | [_, _] => simp [stepGrid]
    | [] | [_] | _ :: _ :: _ :: _ => simp at hlen
  | succ m ih =>
    match ps with
    | r1 :: r2 :: r3 :: rs =>
      have hr1 : r1.length = w + 2 := hrow r1 (by simp)
      have hr2 : r2.length = w + 2 := hrow r2 (by simp)
      have hr3 : r3.length = w + 2 := hrow r3 (by simp)
      have hsub := ih (r2 :: r3 :: rs) (by simp at hlen ⊢; omega)
        (fun r hr => hrow r (List.mem_cons_of_mem r1 hr))
      simp only [stepGrid, List.length_cons, hsub.1, true_and, List.mem_cons]
      rintro r (rfl | hr)
      · exact length_stepRow3 r1 r2 r3 w hr1 hr2 hr3
      · exact hsub.2 r hr
    | [] | [_] | [_, _] => simp at hlen

lemma lookupL_stepGrid (ps : List (List Bool)) (m w iy ix : ℕ) (bg : Bool)
    (hlen : ps.length = m + 2) (hrow : ∀ r ∈ ps, r.length = w + 2)
    (hiy : iy < m) (hix : ix < w) :
    lookupL (lookupL (stepGrid ps) iy []) ix bg =
      Nat.testBit 637 ((lookupL (lookupL ps (iy + 1) []) (ix + 1) bg).toNat + 2 *
        ((lookupL (lookupL ps (iy + 1) []) ix bg).toNat +
         (lookupL (lookupL ps (iy + 1) []) (ix + 2) bg).toNat +
         (lookupL (lookupL ps iy []) (ix + 1) bg).toNat +
         (lookupL (lookupL ps (iy + 2) []) (ix + 1) bg).toNat)) := by
  induction iy generalizing ps m with
  | zero =>
    rcases m with _ | m
    · omega
    match ps with
    | r1 :: r2 :: r3 :: rs =>
      simp only [stepGrid, lookupL]
      exact lookupL_stepRow3 r1 r2 r3 w ix bg
        (hrow r1 (by simp)) (hrow r2 (by simp)) (hrow r3 (by simp)) hix
    | [] | [_] | [_, _] => simp at hlen
  | succ iy ih =>
    rcases m with _ | m
    · omega
    match ps with
    | r1 :: r2 :: r3 :: rs =>
      simp only [stepGrid, lookupL]
      exact ih (r2 :: r3 :: rs) m (by simp at hlen ⊢; omega)
        (fun r hr => hrow r (List.mem_cons_of_mem r1 hr)) (by omega)
    | [] | [_] | [_, _] => simp at hlen

def evalBox (rows : List (List Bool)) (t : ℕ) (bg : Bool) (x y : ℤ) : Bool :=
  if -↑t ≤ x ∧ x ≤ ↑t ∧ -↑t ≤ y ∧ y ≤ ↑t then
    lookupL (lookupL rows (y + ↑t).toNat []) (x + ↑t).toNat bg
  else bg

lemma evalBox_out (rows : List (List Bool)) (t : ℕ) (bg : Bool) (x y : ℤ)
    (h : ¬(-↑t ≤ x ∧ x ≤ ↑t ∧ -↑t ≤ y ∧ y ≤ ↑t)) :
    evalBox rows t bg x y = bg :=
  if_neg h

def nextCfg (t : ℕ) (c : Bool × List (List Bool)) : Bool × List (List Bool) :=
  let bg := c.1
  let bg' := Nat.testBit 637 (bg.toNat + 2 * (bg.toNat + bg.toNat + bg.toNat + bg.toNat))
  let blank := List.replicate (2 * t + 5) bg
  let padded := pad1 blank (c.2.map (pad1 bg))
  (bg', stepGrid padded)

def cfg : ℕ → Bool × List (List Bool)
  | 0 => (false, [[true]])
  | t + 1 => nextCfg t (cfg t)

def CfgWf (t : ℕ) (c : Bool × List (List Bool)) : Prop :=
  c.2.length = 2 * t + 1 ∧ ∀ r ∈ c.2, r.length = 2 * t + 1

lemma padded_wf (t : ℕ) (c : Bool × List (List Bool)) (hwf : CfgWf t c) :
    let blank := List.replicate (2 * t + 5) c.1
    let padded := pad1 blank (c.2.map (pad1 c.1))
    padded.length = (2 * (t + 1) + 1) + 2 ∧
      ∀ r ∈ padded, r.length = (2 * (t + 1) + 1) + 2 := by
  dsimp only
  refine ⟨by rw [length_pad1, List.length_map, hwf.1]; omega, ?_⟩
  intro r hr
  simp only [pad1, List.mem_cons, List.mem_append, List.mem_map] at hr
  rcases hr with rfl | rfl | ⟨⟨row, hmem, rfl⟩ | hr2⟩
  · simp; omega
  · simp; omega
  · simp [hwf.2 row hmem]; omega
  · simp only [List.not_mem_nil, or_false] at hr2
    rcases hr2 with rfl | rfl <;> (simp; omega)

lemma cfg_wf (t : ℕ) : CfgWf t (cfg t) := by
  induction t with
  | zero => simp [CfgWf, cfg]
  | succ t ih =>
    unfold CfgWf cfg nextCfg
    dsimp only
    have hp := padded_wf t (cfg t) ih
    exact length_stepGrid _ (2 * (t + 1) + 1) (2 * (t + 1) + 1) hp.1 hp.2

lemma lookupL_padded (t : ℕ) (c : Bool × List (List Bool)) (hwf : CfgWf t c) (ky kx : ℕ) :
    lookupL (lookupL (pad1 (List.replicate (2 * t + 5) c.1) (c.2.map (pad1 c.1))) ky []) kx c.1 =
      evalBox c.2 t c.1 ((kx : ℤ) - ↑t - 2) ((ky : ℤ) - ↑t - 2) := by
  set blank := List.replicate (2 * t + 5) c.1
  have hmap_len : (c.2.map (pad1 c.1)).length = 2 * t + 1 := by simp [hwf.1]
  have hp_len : (pad1 blank (c.2.map (pad1 c.1))).length = 2 * t + 5 := by
    rw [length_pad1, hmap_len]
  have hswap : lookupL (lookupL (pad1 blank (c.2.map (pad1 c.1))) ky []) kx c.1 =
      lookupL (lookupL (pad1 blank (c.2.map (pad1 c.1))) ky blank) kx c.1 := by
    by_cases hky : ky < 2 * t + 5
    · rw [lookupL_congr_default _ ky [] blank (by omega)]
    · rw [lookupL_out _ ky [] (by omega), lookupL_out _ ky blank (by omega),
          lookupL_replicate_same]
      rfl
  rw [hswap, lookupL_pad1 blank (c.2.map (pad1 c.1)) (2 * t + 1) ky hmap_len]
  unfold evalBox
  by_cases hky : 2 ≤ ky ∧ ky < (2 * t + 1) + 2
  · rw [if_pos hky, lookupL_map (pad1 c.1) c.2 (ky - 2) [] blank (by rw [hwf.1]; omega),
      lookupL_pad1 c.1 _ (2 * t + 1) kx (hwf.2 _ (lookupL_in_mem c.2 (ky - 2) [] (by rw [hwf.1]; omega)))]
    split_ifs <;> first | rfl | omega | (congr <;> omega)
  · rw [if_neg hky, lookupL_replicate_same, if_neg]; omega

lemma state_eq_cfg (t : ℕ) : state t = evalBox (cfg t).2 t (cfg t).1 := by
  induction t with
  | zero =>
    funext x y
    simp only [state, cfg, evalBox]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := by omega
      decide
    · simp; omega
  | succ t ih =>
    funext x y
    change step (state t) x y = evalBox (nextCfg t (cfg t)).2 (t + 1) (nextCfg t (cfg t)).1 x y
    rw [ih]
    have hwf := cfg_wf t
    have hp := padded_wf t (cfg t) hwf
    have hsg := length_stepGrid _ (2 * (t + 1) + 1) (2 * (t + 1) + 1) hp.1 hp.2
    by_cases h : -↑(t + 1) ≤ x ∧ x ≤ ↑(t + 1) ∧ -↑(t + 1) ≤ y ∧ y ≤ ↑(t + 1)
    · unfold evalBox nextCfg
      rw [if_pos h]
      dsimp only
      set iy := (y + ↑(t + 1)).toNat
      set ix := (x + ↑(t + 1)).toNat
      have hrow_len : (lookupL (stepGrid (pad1 (List.replicate (2 * t + 5) (cfg t).1)
          ((cfg t).2.map (pad1 (cfg t).1)))) iy []).length = 2 * (t + 1) + 1 :=
        hsg.2 _ (lookupL_in_mem _ iy [] (by rw [hsg.1]; omega))
      rw [lookupL_congr_default _ ix _ (cfg t).1 (by rw [hrow_len]; omega)]
      rw [lookupL_stepGrid _ (2 * (t + 1) + 1) (2 * (t + 1) + 1) iy ix (cfg t).1
        hp.1 hp.2 (by omega) (by omega)]
      simp only [lookupL_padded t (cfg t) hwf, step, show ((ix + 1 : ℕ) : ℤ) - ↑t - 2 = x by omega,
        show ((iy + 1 : ℕ) : ℤ) - ↑t - 2 = y by omega, show (ix : ℤ) - ↑t - 2 = x - 1 by omega,
        show ((ix + 2 : ℕ) : ℤ) - ↑t - 2 = x + 1 by omega, show (iy : ℤ) - ↑t - 2 = y - 1 by omega,
        show ((iy + 2 : ℕ) : ℤ) - ↑t - 2 = y + 1 by omega]
      rfl
    · rw [evalBox_out _ _ _ _ _ h]
      unfold step nextCfg
      dsimp only
      simp (disch := omega) only [evalBox_out]

def sumUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumUp f k + f k

lemma sum_range_eq_sumUp (f : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ Finset.range k, f i) = sumUp f k := by
  induction k with
  | zero => simp [sumUp]
  | succ k ih => rw [Finset.sum_range_succ, ih, sumUp]

def aFromCfg (t : ℕ) (c : Bool × List (List Bool)) : ℕ :=
  sumUp (fun i => (evalBox c.2 t c.1 (i : ℤ) 0).toNat * 10 ^ (t - i)) (t + 1)

lemma a_eq_aFromCfg (t : ℕ) : a t = aFromCfg t (cfg t) := by
  unfold a aFromCfg
  rw [state_eq_cfg, sum_range_eq_sumUp]

def checkInitAux : ℕ → Bool × List (List Bool) → List ℕ → Bool
  | _, _, [] => true
  | t, c, v :: vs => (aFromCfg t c == v) && checkInitAux (t + 1) (nextCfg t c) vs

lemma checkInitAux_ok (t : ℕ) (vals : List ℕ) (h : checkInitAux t (cfg t) vals = true) :
    ∀ i, i < vals.length → a (t + i) = lookupL vals i 0 := by
  induction vals generalizing t with
  | nil => simp
  | cons v vs ih =>
    simp only [checkInitAux, Bool.and_eq_true, beq_iff_eq] at h
    rintro (_ | j) hi
    · exact (a_eq_aFromCfg t).trans h.1
    · rw [show t + (j + 1) = t + 1 + j by omega]
      exact ih _ h.2 j (by simpa using hi)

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

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
lemma init_ok : checkInitAux 0 (cfg 0) initList = true := by decide

lemma initial_value (n : ℕ) (hn : n ≤ 33) : a n = lookupL initList n 0 := by
  simpa using checkInitAux_ok 0 initList init_ok n (Nat.lt_succ_of_le hn)

-- 3. Moving right-front triangle T_5
def evalTri (tr : List (List Bool)) (dx y : ℤ) : Bool :=
  if 0 ≤ dx ∧ dx ≤ 5 ∧ -dx ≤ y ∧ y ≤ dx then
    lookupL (lookupL tr dx.toNat []) (y + dx).toNat true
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
  buildL (5 + 1) fun idx =>
    let dx : ℤ := idx
    buildL (2 * idx + 1) fun iy =>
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
  unfold evalTri nextTri
  rw [if_pos h]
  rw [lookupL_buildL, if_pos (by omega : dx.toNat < 5 + 1)]
  rw [lookupL_buildL, if_pos (by omega : (y + dx).toNat < 2 * dx.toNat + 1)]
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

def triSeq (k : ℕ) : List (List Bool) := nextTri^[k] tri0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
lemma triSeq_period_base : nextTri^[8] tri0 = tri0 := by decide

lemma triSeq_mod (k : ℕ) : triSeq k = triSeq (k % 8) :=
  (Function.IsPeriodicPt.iterate_mod_apply triSeq_period_base k).symm

-- 4. Self-preserving interior strip
def checkT0 : Bool :=
  let c := cfg 31
  (List.range (5 + 1)).all (fun idx =>
    (List.range (2 * idx + 1)).all (fun iy =>
      evalBox c.2 31 c.1 ((31 : ℤ) - idx) ((iy : ℤ) - idx) ==
        evalTri tri0 idx ((iy : ℤ) - idx))) &&
  (List.range (55)).all (fun ix =>
    evalBox c.2 31 c.1 ((ix : ℤ) - 27) 0 == true)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
lemma checkT0_true : checkT0 = true := by decide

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
  | zero => exact triMatch_t0
  | succ k ih =>
    rw [triSeq, Function.iterate_succ_apply']
    exact triMatch_step (31 + k) (by omega) _ ih

lemma xaxis_triple_stay (t : ℕ) (x : ℤ)
    (hl : state t (x - 1) 0 = true) (hc : state t x 0 = true) (hr : state t (x + 1) 0 = true) :
    state (t + 1) x 0 = true := by
  simp only [state, step, hl, hc, hr, zero_sub, zero_add, (state_neg t x 1).2]
  cases state t x 1 <;> rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 200000 in
lemma tri_feed_y0 : ∀ r ∈ List.range 8,
    evalTri (triSeq r) 4 0 = true ∧ evalTri (triSeq r) 5 0 = true := by decide

lemma strip_hold (t : ℕ) (ht : 31 ≤ t) :
    ∀ x : ℤ, 4 - (t : ℤ) ≤ x → x ≤ t - 4 → state t x 0 = true := by
  obtain ⟨k, rfl⟩ : ∃ k, t = 31 + k := ⟨t - 31, by omega⟩
  induction k with
  | zero =>
    have hc := checkT0_true
    unfold checkT0 at hc
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hc
    intro x h1 h2
    rw [Nat.add_zero, state_eq_cfg 31]
    have h3 := hc.2 (x + 27).toNat (by omega)
    rwa [show (((x + 27).toNat : ℕ) : ℤ) - 27 = x by omega] at h3
  | succ k ih =>
    intro x h1 h2
    have ihk := ih (by omega)
    by_cases hin : 5 - ((31 + k : ℕ) : ℤ) ≤ x ∧ x ≤ ((31 + k : ℕ) : ℤ) - 5
    · exact xaxis_triple_stay _ x (ihk _ (by omega) (by omega)) (ihk _ (by omega) (by omega))
        (ihk _ (by omega) (by omega))
    · have hm := triMatch_seq (k + 1)
      rw [triSeq_mod] at hm
      have hf := tri_feed_y0 ((k + 1) % 8) (List.mem_range.2 (Nat.mod_lt _ (by decide)))
      have hw : ∀ u : ℤ, (u = ((31 + (k + 1) : ℕ) : ℤ) - 5 ∨ u = ((31 + (k + 1) : ℕ) : ℤ) - 4) →
          state (31 + (k + 1)) u 0 = true := by
        rintro u (rfl | rfl)
        · rw [hm 5 0 (by omega)]; exact hf.2
        · rw [hm 4 0 (by omega)]; exact hf.1
      by_cases h : 0 ≤ x
      · exact hw x (by omega)
      · rw [← (state_neg _ x 0).1]
        exact hw (-x) (by omega)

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
      strip_hold n hn i (by omega) (by omega)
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

open Rule637 PowerSeries

theorem OMA.solution : OMA.R_oeis_a283405_R1.H2 := by
  simp only [OMA.R_oeis_a283405_R1.H2, value_bridge, Int.cast_natCast, ← map_ofNat C]
  rw [show (X - 1) * (X + 1) * (C 10 * X - 1) = X ^ 3 * C (10:ℚ) - X ^ 2 - X ^ 1 * C 10 + X ^ 0 by ring]
  ext n
  simp only [mul_sub, mul_add, ← mul_assoc, coeff_mul_C, coeff_mul_X_pow', map_add, map_sub, coeff_mk]
  by_cases hn : n ≤ 33
  · interval_cases n <;> norm_num [initial_value, initList, lookupL, coeff_X, coeff_one, coeff_C]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 34 := ⟨n - 34, by omega⟩
    have := vDiff_periodic (k + 34) (by omega)
    simp [vDiff, coeff_one] at this ⊢
    qify at this
    linarith
