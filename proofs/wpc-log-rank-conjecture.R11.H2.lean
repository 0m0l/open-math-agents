import OMAReductions.R_wpc_log_rank_conjecture_R11

/-!
Amplification for the public-coin model of @zxcipo753, reduction #288774.
Run every ordered sequence of 12t draws, preserving multiplicities. For fixed
inputs, assign weight 2 per wrong answer and 1 per correct answer. The total
weight of all sequences is (length + errors)^(12t), while a wrong majority
has weight at least 2^(6t). The comparison uses only natural numbers.
-/

open OMA.S_wpc_log_rank_conjecture

namespace Amplification

variable {X Y : Type}

/-- Replace each leaf by the continuation selected by its output bit. -/
def chain (P : Protocol X Y) (k : Bool → Protocol X Y) : Protocol X Y :=
  match P with
  | .leaf b => k b
  | .alice a p q => .alice a (chain p k) (chain q k)
  | .bob a p q => .bob a (chain p k) (chain q k)

lemma chain_eval (P : Protocol X Y) (k : Bool → Protocol X Y) (x : X) (y : Y) :
    (chain P k).eval x y = (k (P.eval x y)).eval x y := by
  induction P with
  | leaf => rfl
  | alice a p q hp hq => cases ha : a x <;> simp [chain, Protocol.eval, ha, hp, hq]
  | bob a p q hp hq => cases ha : a y <;> simp [chain, Protocol.eval, ha, hp, hq]

lemma chain_depth (P : Protocol X Y) (k : Bool → Protocol X Y) (n : ℕ)
    (h : ∀ b, (k b).depth ≤ n) : (chain P k).depth ≤ P.depth + n := by
  induction P with
  | leaf b => simpa [chain, Protocol.depth] using h b
  | alice a p q hp hq => simp only [chain, Protocol.depth]; omega
  | bob a p q hp hq => simp only [chain, Protocol.depth]; omega

/-- Compute a decision from the number of true outputs. -/
def tally (ps : List (Protocol X Y)) (g : ℕ → Bool) : Protocol X Y :=
  match ps with
  | [] => .leaf (g 0)
  | p :: qs => chain p (fun b => tally qs (fun n => g (n + if b then 1 else 0)))

lemma tally_eval (ps : List (Protocol X Y)) (g : ℕ → Bool) (x : X) (y : Y) :
    (tally ps g).eval x y = g (ps.countP fun p => p.eval x y) := by
  induction ps generalizing g with
  | nil => rfl
  | cons p qs ih =>
    simp only [tally, chain_eval, ih, List.countP_cons]

def vote (ps : List (Protocol X Y)) : Protocol X Y :=
  tally ps (fun n => decide (ps.length < 2 * n))

lemma vote_depth (ps : List (Protocol X Y)) (d : ℕ) (h : ∀ P ∈ ps, P.depth ≤ d) :
    (vote ps).depth ≤ ps.length * d := by
  suffices ∀ g, (tally ps g).depth ≤ ps.length * d from this _
  induction ps with
  | nil => simp [tally, Protocol.depth]
  | cons p qs ih =>
    intro g
    have hp := h p (by simp)
    have hq : ∀ P ∈ qs, P.depth ≤ d := fun P hP => h P (by simp [hP])
    rw [tally, List.length_cons, Nat.succ_mul]
    exact le_trans (chain_depth _ _ (qs.length * d) fun _ => ih hq _) (by omega)

lemma vote_wrong (ps : List (Protocol X Y)) (x : X) (y : Y) (b : Bool)
    (h : (vote ps).eval x y ≠ b) : ps.length ≤ 2 * ps.countP (fun P => P.eval x y != b) := by
  rw [vote, tally_eval] at h
  cases b with
  | false =>
    simp at h ⊢
    omega
  | true =>
    have hsum : ps.countP (fun p => p.eval x y) +
        ps.countP (fun p => p.eval x y != true) = ps.length := by
      clear h
      induction ps with
      | nil => rfl
      | cons p qs ih =>
        cases hP : p.eval x y <;> simp [hP] at ih ⊢ <;> omega
    simp only [ne_eq, decide_eq_true_eq] at h
    omega

end Amplification

namespace Amplification
variable {α β : Type}

def draws (L : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n+1 => L.flatMap fun a => (draws L n).map (a :: ·)

lemma drawn {L : List α} {n : ℕ} {s : List α} (hs : s ∈ draws L n) :
    s.length = n ∧ ∀ a ∈ s, a ∈ L := by
  induction n generalizing s with
  | zero => simp [draws] at hs; simp [hs]
  | succ n ih =>
    obtain ⟨a, ha, t, ht, rfl⟩ : ∃ a ∈ L, ∃ t ∈ draws L n, a :: t = s := by
      simpa [draws] using hs
    exact ⟨by simp [(ih ht).1], fun b hb => (List.mem_cons.mp hb).elim
      (fun e => e.symm ▸ ha) ((ih ht).2 b)⟩

lemma draws_len (L : List α) (n : ℕ) : (draws L n).length = L.length ^ n := by
  induction n with
  | zero => simp [draws]
  | succ n ih =>
    rw [draws, pow_succ', ← ih]
    generalize draws L n = T
    induction L with
    | nil => simp
    | cons a L _ => simp [add_mul, Nat.add_comm]

def wt (bad : α → Bool) (s : List α) : ℕ := 2 ^ s.countP bad

lemma factor (bad : α → Bool) (L : List α) (T : List (List α)) :
    ((L.flatMap fun a => T.map (a :: ·)).map (wt bad)).sum =
      (L.length + L.countP bad) * (T.map (wt bad)).sum := by
  induction L with
  | nil => simp
  | cons a L h =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, h, List.length_cons,
      List.countP_cons]
    have aux : ((T.map (a :: ·)).map (wt bad)).sum =
        (if bad a then 2 else 1) * (T.map (wt bad)).sum := by
      clear h
      induction T with
      | nil => simp
      | cons s T ih =>
        simp only [List.map_cons, List.sum_cons, ih, mul_add]
        congr 1
        cases he : bad a <;> simp [wt, he, pow_succ']
    rw [aux]
    cases bad a <;> simp <;> ring

lemma moment (bad : α → Bool) (L : List α) (n : ℕ) :
    ((draws L n).map (wt bad)).sum = (L.length + L.countP bad) ^ n := by
  induction n with
  | zero => simp [draws, wt]
  | succ n h => rw [draws, factor, h, pow_succ']

lemma tail_estimate (bad : α → Bool) (f : List α → β) (err : β → Bool) (k : ℕ)
    (T : List (List α)) (h : ∀ s ∈ T, err (f s) = true → k ≤ s.countP bad) :
    2 ^ k * (T.map f).countP err ≤ (T.map (wt bad)).sum := by
  induction T with
  | nil => simp
  | cons s T ih =>
    rw [List.map_cons, List.countP_cons, mul_add, List.map_cons, List.sum_cons, add_comm]
    have h' := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    apply Nat.add_le_add _ h'
    split
    next e =>
      rw [mul_one]
      exact Nat.pow_le_pow_right (by decide) (h s (by simp) e)
    next => simp

lemma bound (l e t : ℕ) (h : 3 * e ≤ l) :
    2 ^ t * (l + e) ^ (12 * t) ≤ 2 ^ (6 * t) * l ^ (12 * t) := by
  rw [pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  apply Nat.pow_le_pow_left
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (3 : ℕ)^12 by decide)
  calc
    _ = 2 * (3 * (l + e)) ^ 12 := by ring
    _ ≤ 2 * (4 * l) ^ 12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (2 * 4 ^ 12) * l ^ 12 := by ring
    _ ≤ (3 ^ 12 * 2 ^ 6) * l ^ 12 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ring

end Amplification

open Amplification

theorem OMA.solution : OMA.R_wpc_log_rank_conjecture_R11.H2 := by
  intro X Y f L d t hL hd he
  let T := draws L (12 * t)
  have hlen : T.length = L.length ^ (12 * t) := draws_len _ _
  refine ⟨T.map vote, ?_, ?_, ?_⟩
  · have hp := pow_pos (List.length_pos_iff.mpr hL) (12 * t)
    apply List.length_pos_iff.mp
    rwa [List.length_map, hlen]
  · intro P hP
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hP
    obtain ⟨hn, hl⟩ := drawn hs
    refine (vote_depth s d fun Q hQ => hd Q (hl Q hQ)).trans ?_
    rw [hn]
    exact Nat.mul_le_mul_right d (by omega)
  · intro x y
    let bad := fun P : Protocol X Y => P.eval x y != f x y
    have ht : 2 ^ (6 * t) * (T.map vote).countP bad ≤ (T.map (wt bad)).sum := by
      apply tail_estimate
      intro s hs e
      have hn := (drawn hs).1
      have hw := vote_wrong s x y (f x y) (by simpa [bad] using e)
      change 6 * t ≤ s.countP (fun P => P.eval x y != f x y)
      omega
    change 2 ^ t * (T.map vote).countP bad ≤ (T.map vote).length
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2 : ℕ) ^ (6 * t) by positivity)
    rw [mul_left_comm, List.length_map, hlen]
    refine (Nat.mul_le_mul_left _ ht).trans ?_
    rw [show T = _ from (rfl : T = draws L (12 * t)), moment]
    exact bound _ _ _ (he x y)
