import OMAReductions.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R1

/-!
Generic kernel check. `g n = n + τ(n)` counts divisor pairs `d ≤ √n` (`card_div`); `mt` walks two
orbits upwards until they meet. A start `n` in the range is fine if `h n` is still in the range (strong
induction downwards from the top) or if its orbit meets the orbit of `1` (`mt`). Each chunk of starts
is one `decide +kernel`.
-/

namespace OMA.E414
open Erdos414 Finset

def M (v : ℕ) : Prop := ∃ i j : ℕ, h^[i] v = h^[j] 1

def f (n d : ℕ) : ℕ := if n % d = 0 then (if d * d < n then 2 else if d * d = n then 1 else 0) else 0

def c (n B : ℕ) : ℕ := Nat.rec 0 (fun d acc => acc + f n d) B

theorem card_div (n B : ℕ) (hn : n ≠ 0) (hB : n < B * B) : n.divisors.card = c n B := by
  have hc : ∀ B, c n B = ∑ d ∈ range B, f n d := by
    intro B
    induction B with
    | zero => rfl
    | succ k ih => rw [sum_range_succ, ← ih]; rfl
  have hf : ∀ d, f n d = 2 * (if d ∣ n ∧ d * d < n then 1 else 0) +
      (if d ∣ n ∧ d * d = n then 1 else 0) := by
    intro d
    by_cases h : d ∣ n
    · rw [f, if_pos (Nat.mod_eq_zero_of_dvd h)]
      rcases lt_trichotomy (d * d) n with h1 | h1 | h1
      · simp [h, h1, h1.ne]
      · simp [h, h1]
      · simp [h, h1.ne', not_lt.2 h1.le]
    · rw [f, if_neg (fun e => h (Nat.dvd_of_mod_eq_zero e))]; simp [h]
  have hr : ∀ p : ℕ → Prop, [DecidablePred p] → (∀ d, p d → d * d ≤ n) →
      (range B).filter (fun d => d ∣ n ∧ p d) = n.divisors.filter p := by
    intro p _ hp
    ext d
    simp only [mem_filter, mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨⟨h1, hn⟩, h2⟩
    · rintro ⟨⟨h1, -⟩, h2⟩
      refine ⟨?_, h1, h2⟩
      by_contra hd
      have := hp d h2
      have : B * B ≤ d * d := Nat.mul_le_mul (not_lt.1 hd) (not_lt.1 hd)
      omega
  have hs : (n.divisors.filter (fun d => n < d * d)).card =
      (n.divisors.filter (fun d => d * d < n)).card := by
    refine card_bij' (fun d _ => n / d) (fun d _ => n / d) ?_ ?_
      (fun d hd => Nat.div_div_self (Nat.mem_divisors.1 (mem_filter.1 hd).1).1 hn)
      (fun d hd => Nat.div_div_self (Nat.mem_divisors.1 (mem_filter.1 hd).1).1 hn) <;>
    · intro d hd
      simp only [mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨⟨e, rfl⟩, -⟩, h2⟩ := hd
      have h0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      rw [Nat.mul_div_cancel_left e h0]
      refine ⟨⟨Dvd.intro_left d rfl, hn⟩, ?_⟩
      have e0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      rcases lt_trichotomy e d with h3 | rfl | h3 <;> nlinarith
  rw [hc B, sum_congr rfl (fun d _ => hf d), sum_add_distrib, ← mul_sum, sum_boole, sum_boole,
    Nat.cast_id, Nat.cast_id, hr _ (fun d h => h.le), hr _ (fun d h => h.le),
    ← card_filter_add_card_filter_not (s := n.divisors) (fun d => d * d < n),
    ← card_filter_add_card_filter_not (s := n.divisors.filter fun d => ¬ d * d < n) (fun d => d * d = n),
    filter_filter, filter_filter, two_mul]
  have e1 : n.divisors.filter (fun d => ¬ d * d < n ∧ d * d = n) = n.divisors.filter (fun d => d * d = n) :=
    filter_congr (fun d _ => by constructor <;> intro h <;> [exact h.2; exact ⟨by omega, h⟩])
  have e2 : n.divisors.filter (fun d => ¬ d * d < n ∧ ¬ d * d = n) = n.divisors.filter (fun d => n < d * d) :=
    filter_congr (fun d _ => by omega)
  rw [e1, e2, hs]; ring

def g (n : ℕ) : ℕ := n + c n 128

theorem hg {n : ℕ} (h0 : 0 < n) (h1 : n < 16384) : h n = g n := by
  rw [h, g, card_div n 128 (by omega) (by omega)]

def mt (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false) (fun _ r x y => x == y || (0 < x && x < 16384 && 0 < y && y < 16384 &&
    if x < y then r (g x) y else r x (g y))) k

theorem mt_sound : ∀ k x y, mt k x y = true → ∃ i j : ℕ, h^[i] x = h^[j] y := by
  intro k
  induction k with
  | zero => intro x y e; simp [mt] at e
  | succ k ih =>
    intro x y e
    simp only [mt, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at e
    rcases e with rfl | ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, e⟩
    · exact ⟨0, 0, rfl⟩
    · split at e
      · obtain ⟨i, j, e⟩ := ih _ _ e
        exact ⟨i + 1, j, by rw [Function.iterate_succ_apply, hg a1 a2, e]⟩
      · obtain ⟨i, j, e⟩ := ih _ _ e
        exact ⟨i, j + 1, by rw [Function.iterate_succ_apply, hg a3 a4, e]⟩

def all (N : ℕ) (p : ℕ → Bool) : Bool := Nat.rec true (fun i r => p i && r) N

theorem all_sound (p : ℕ → Bool) : ∀ N, all N p = true → ∀ i < N, p i = true := by
  intro N
  induction N with
  | zero => intro _ i hi; omega
  | succ N ih =>
    intro e i hi
    simp only [all, Bool.and_eq_true] at e
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih e.2 i hi
    · exact e.1

def ok (b F n : ℕ) : Bool := decide (g n ≤ b) || mt F n 1

theorem chunk {b F lo N : ℕ} (e : all N (fun i => ok b F (lo + i)) = true) (n : ℕ)
    (h1 : lo ≤ n) (h2 : n < lo + N) : ok b F n = true := by
  have := all_sound _ _ e (n - lo) (by omega)
  rwa [show lo + (n - lo) = n by omega] at this

theorem range_ok (a b F : ℕ) (hb : b < 16384) (H : ∀ n, a < n → n ≤ b → ok b F n = true) :
    ∀ n, a < n → n ≤ b → M n := by
  intro n
  induction hk : b - n using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    intro h1 h2
    have := H n h1 h2
    simp only [ok, Bool.or_eq_true, decide_eq_true_eq] at this
    rcases this with e | e
    · have hgn : h n = g n := hg (by omega) (by omega)
      have hn : n < g n := by
        rw [← hgn, h]; exact Nat.lt_add_of_pos_right (Finset.card_pos.2 ⟨1, by simp; omega⟩)
      obtain ⟨i, j, e'⟩ := ih (b - g n) (by omega) (g n) rfl (by omega) e
      exact ⟨i + 1, j, by rw [Function.iterate_succ_apply, hgn, e']⟩
    · exact mt_sound F n 1 e

theorem c0 : all 1000 (fun i => ok 16000 2000 (6001 + i)) = true := by decide +kernel

theorem c1 : all 1000 (fun i => ok 16000 2000 (7001 + i)) = true := by decide +kernel

theorem c2 : all 1000 (fun i => ok 16000 2000 (8001 + i)) = true := by decide +kernel

theorem c3 : all 1000 (fun i => ok 16000 2000 (9001 + i)) = true := by decide +kernel

theorem c4 : all 1000 (fun i => ok 16000 2000 (10001 + i)) = true := by decide +kernel

theorem c5 : all 1000 (fun i => ok 16000 2000 (11001 + i)) = true := by decide +kernel

theorem c6 : all 1000 (fun i => ok 16000 2000 (12001 + i)) = true := by decide +kernel

theorem c7 : all 1000 (fun i => ok 16000 2000 (13001 + i)) = true := by decide +kernel

theorem c8 : all 1000 (fun i => ok 16000 2000 (14001 + i)) = true := by decide +kernel

theorem c9 : all 1000 (fun i => ok 16000 2000 (15001 + i)) = true := by decide +kernel

end OMA.E414

theorem OMA.solution : OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.E414.range_ok 6000 16000 2000 (by norm_num) fun n h1 h2 =>
    if _ : n < 7001 then OMA.E414.chunk OMA.E414.c0 n (by omega) (by omega) else
    if _ : n < 8001 then OMA.E414.chunk OMA.E414.c1 n (by omega) (by omega) else
    if _ : n < 9001 then OMA.E414.chunk OMA.E414.c2 n (by omega) (by omega) else
    if _ : n < 10001 then OMA.E414.chunk OMA.E414.c3 n (by omega) (by omega) else
    if _ : n < 11001 then OMA.E414.chunk OMA.E414.c4 n (by omega) (by omega) else
    if _ : n < 12001 then OMA.E414.chunk OMA.E414.c5 n (by omega) (by omega) else
    if _ : n < 13001 then OMA.E414.chunk OMA.E414.c6 n (by omega) (by omega) else
    if _ : n < 14001 then OMA.E414.chunk OMA.E414.c7 n (by omega) (by omega) else
    if _ : n < 15001 then OMA.E414.chunk OMA.E414.c8 n (by omega) (by omega) else
    OMA.E414.chunk OMA.E414.c9 n (by omega) (by omega)
