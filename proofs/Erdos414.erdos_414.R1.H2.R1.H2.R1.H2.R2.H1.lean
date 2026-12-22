import OMAReductions.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R2

-- Step Erdos414.erdos_414.R1.H2.R1.H2.R1.H2.R2.H1.
/-!
Every start `n ≤ 6000` reaches `6570 = h^[709] 1` within at most 710 steps (the predecessor
hypothesis is not even needed). The kernel builds, from `v = 6570` downwards, the list of the
step counts `d(v)` from `v` to `6570` (`d(v) = d(h v) + 1`, looked up `τ(v) - 1` places ahead), with
`τ` evaluated by divisor pairs below `√v` (`card_div`, as in the sibling step `...R1.H1`).
-/

namespace OMA.R414_D710
open Erdos414 Finset

/-- Weight of a candidate divisor `d` below `√n`: `2` for a pair `(d, n / d)` with `d < n / d`, `1` for `d = √n`. -/
def f (n d : ℕ) : ℕ := if n % d = 0 then (if d * d < n then 2 else if d * d = n then 1 else 0) else 0

def c (n B : ℕ) : ℕ := Nat.rec 0 (fun d acc => acc + f n d) B

theorem c_sum (n B : ℕ) : c n B = ∑ d ∈ range B, f n d := by
  induction B with
  | zero => rfl
  | succ k ih =>
    rw [sum_range_succ, ← ih]
    rfl

theorem f_eq (n d : ℕ) : f n d =
    2 * (if d ∣ n ∧ d * d < n then 1 else 0) + (if d ∣ n ∧ d * d = n then 1 else 0) := by
  unfold f
  by_cases h : d ∣ n
  · rw [if_pos (Nat.mod_eq_zero_of_dvd h)]
    by_cases h1 : d * d < n
    · have h2 : ¬ d * d = n := by omega
      simp [h, h1, h2]
    · by_cases h2 : d * d = n <;> simp [h, h1, h2]
  · have h' : ¬ n % d = 0 := fun e => h (Nat.dvd_of_mod_eq_zero e)
    simp [h, h']

theorem swap_lt {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (h : n < d * d) : n / d * (n / d) < n := by
  obtain ⟨e, rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  rw [Nat.mul_div_cancel_left e hd0]
  have he : e < d := by
    by_contra hc
    push Not at hc
    have : d * d ≤ d * e := Nat.mul_le_mul_left d hc
    omega
  have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  exact Nat.mul_lt_mul_of_pos_right he he0

theorem swap_gt {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (h : d * d < n) : n < n / d * (n / d) := by
  obtain ⟨e, rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  rw [Nat.mul_div_cancel_left e hd0]
  have he : d < e := by
    by_contra hc
    push Not at hc
    have : d * e ≤ d * d := Nat.mul_le_mul_left d hc
    omega
  exact Nat.mul_lt_mul_of_pos_right he (by omega)

theorem card_div (n B : ℕ) (hn : n ≠ 0) (hB : n < B * B) : n.divisors.card = c n B := by
  have hGL : (n.divisors.filter (fun d => n < d * d)).card =
      (n.divisors.filter (fun d => d * d < n)).card := by
    refine Finset.card_bij' (fun d _ => n / d) (fun d _ => n / d) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      exact ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hn⟩, swap_lt hn hd.1.1 hd.2⟩
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      exact ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hn⟩, swap_gt hn hd.1.1 hd.2⟩
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1 hn
    · intro d hd
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1 hn
  have hsplit : n.divisors.card = (n.divisors.filter (fun d => d * d < n)).card +
      (n.divisors.filter (fun d => d * d = n)).card +
      (n.divisors.filter (fun d => n < d * d)).card := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rcases Nat.lt_trichotomy (d * d) n with h | h | h
    · have h1 : ¬ d * d = n := by omega
      have h2 : ¬ n < d * d := by omega
      simp [h, h1, h2]
    · simp [h]
    · have h1 : ¬ d * d < n := by omega
      have h2 : ¬ d * d = n := by omega
      simp [h, h1, h2]
  have hL : (range B).filter (fun d => d ∣ n ∧ d * d < n) = n.divisors.filter (fun d => d * d < n) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨⟨h1, hn⟩, h2⟩
    · rintro ⟨⟨h1, -⟩, h2⟩
      refine ⟨?_, h1, h2⟩
      by_contra hc
      push Not at hc
      have : B * B ≤ d * d := Nat.mul_le_mul hc hc
      omega
  have hE : (range B).filter (fun d => d ∣ n ∧ d * d = n) = n.divisors.filter (fun d => d * d = n) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨⟨h1, hn⟩, h2⟩
    · rintro ⟨⟨h1, -⟩, h2⟩
      refine ⟨?_, h1, h2⟩
      by_contra hc
      push Not at hc
      have : B * B ≤ d * d := Nat.mul_le_mul hc hc
      omega
  rw [c_sum, hsplit, hGL, ← hL, ← hE]
  simp only [f_eq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.card_filter]
  ring



theorem hv_eq {v : ℕ} (h0 : v ≠ 0) (hB : v < 82 * 82) : h v = v + c v 82 := by
  rw [h, card_div v 82 h0 hB]

theorem c_pos {v : ℕ} (h0 : v ≠ 0) (hB : v < 82 * 82) : 1 ≤ c v 82 := by
  rw [← card_div v 82 h0 hB]
  exact Finset.card_pos.mpr ⟨1, by simp [h0]⟩

/-- Sentinel for "does not reach `6570`". -/
def INF : ℕ := 1000000

/-- `bl k` lists `d(6570 - k), d(6571 - k), …, d(6570)`. -/
def bl : ℕ → List ℕ
  | 0 => [0]
  | k + 1 => ((bl k).getD (c (6569 - k) 82 - 1) INF + 1) :: bl k

def Good (L : List ℕ) (v0 : ℕ) : Prop :=
  ∀ j, L.getD j INF < INF → h^[L.getD j INF] (v0 + j) = 6570

theorem bl_good : ∀ k, k ≤ 6569 → Good (bl k) (6570 - k) := by
  intro k
  induction k with
  | zero =>
    intro _ j hj
    rcases j with _ | j
    · rfl
    · simp [bl, INF] at hj
  | succ k ih =>
    intro hk j hj
    have hg := ih (by omega)
    rcases j with _ | j
    · simp only [bl, List.getD_cons_zero] at hj ⊢
      have hlt : (bl k).getD (c (6569 - k) 82 - 1) INF < INF := by omega
      have h0 : 6569 - k ≠ 0 := by omega
      have hB : 6569 - k < 82 * 82 := by omega
      have hc := c_pos h0 hB
      rw [Function.iterate_succ_apply, show 6570 - (k + 1) + 0 = 6569 - k by omega, hv_eq h0 hB]
      have := hg _ hlt
      rwa [show 6570 - k + (c (6569 - k) 82 - 1) = 6569 - k + c (6569 - k) 82 by omega] at this
    · simp only [bl, List.getD_cons_succ] at hj ⊢
      have := hg j hj
      rwa [show 6570 - k + j = 6570 - (k + 1) + (j + 1) by omega] at this

/-- Every entry for a start `v ≤ 6000` is at most `710`. -/
def chkAll : List ℕ → ℕ → Bool
  | [], _ => true
  | e :: t, v => (Nat.blt 6000 v || Nat.ble e 710) && chkAll t (v + 1)

theorem chkAll_sound : ∀ (L : List ℕ) v, chkAll L v = true →
    ∀ j, j < L.length → v + j ≤ 6000 → L.getD j INF ≤ 710 := by
  intro L
  induction L with
  | nil => intro v _ j hj; simp at hj
  | cons e t ih =>
    intro v hc j hj hv
    simp only [chkAll, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
    rcases j with _ | j
    · simp only [List.getD_cons_zero]; omega
    · simp only [List.getD_cons_succ]
      exact ih (v + 1) hc.2 j (by simp at hj; omega) (by omega)

def ok (L : List ℕ) : Bool := Nat.beq (L.getD 0 INF) 709 && Nat.beq L.length 6570 && chkAll L 1

set_option maxRecDepth 100000 in
theorem ok_bl : ok (bl 6569) = true := by decide +kernel

end OMA.R414_D710

open Erdos414 OMA.R414_D710 in
theorem OMA.solution : OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro n hn hn6 _
  have hok := ok_bl
  simp only [ok, Bool.and_eq_true, Nat.beq_eq] at hok
  obtain ⟨⟨h709, hlen⟩, hall⟩ := hok
  have hg := bl_good 6569 le_rfl
  have h1 : h^[709] 1 = 6570 := by
    have := hg 0 (by rw [h709]; decide)
    rwa [h709] at this
  have he := chkAll_sound _ 1 hall (n - 1) (by omega) (by omega)
  refine ⟨⟨(bl 6569).getD (n - 1) INF, by omega⟩, ?_⟩
  have := hg (n - 1) (by unfold INF at *; omega)
  rw [h1]
  rwa [show 6570 - 6569 + (n - 1) = n by omega] at this
