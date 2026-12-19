import OMAReductions.R_oeis_a243374_R1

open OMA.S_oeis_a243374

def pc (p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p < 202500) &&
    (List.range 450).all (fun d => decide (d < 2) || decide (p < d * d) || decide (p % d ≠ 0))

lemma pc_sound (p : ℕ) (h : pc p = true) : p.Prime := by
  simp only [pc, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at h
  obtain ⟨⟨h2, hlt⟩, hall⟩ := h
  by_contra hp
  have hm := Nat.minFac_sq_le_self (by omega) hp
  have hm2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  have hdvd := Nat.minFac_dvd p
  have hsq : p.minFac * p.minFac ≤ p := by nlinarith
  have hm450 : p.minFac < 450 := by nlinarith
  have := hall p.minFac hm450
  rcases this with (h1 | h1) | h1
  · omega
  · omega
  · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)

def len (x : ℕ) : ℕ := if x < 10 then 1 else if x < 100 then 2 else 3

lemma len_eq (x : ℕ) (h0 : 0 < x) (h : x < 1000) : (Nat.digits 10 x).length = len x := by
  rw [Nat.length_digits 10 x (by norm_num) (by omega)]
  unfold len
  split_ifs with h1 h2
  · suffices Nat.log 10 x = 0 by omega
    rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]; constructor <;> norm_num <;> omega
  · suffices Nat.log 10 x = 1 by omega
    rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]; constructor <;> norm_num <;> omega
  · suffices Nat.log 10 x = 2 by omega
    rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)]; constructor <;> norm_num <;> omega

def W : List ℕ := [0, 1, 0, 1, 0, 0, 0, 1, 0, 7, 0, 3, 0, 1, 0, 0, 0, 3, 0, 7, 0, 13, 0, 11, 0, 0, 0, 1, 0, 27, 0, 1, 0, 7, 0, 0, 0, 3, 0, 7, 0, 9, 0, 39, 0, 0, 0, 9, 0, 1, 0, 19, 0, 51, 0, 0, 0, 1, 0, 3, 0, 7, 0, 1, 0, 0, 0, 3, 0, 49, 0, 9, 0, 3, 0, 0, 0, 17, 0, 19, 0, 1, 0, 9, 0, 0, 0, 7, 0, 23, 0, 1, 0, 11, 0, 0, 0, 1, 0, 1, 0, 77, 0, 1, 0, 0, 0, 33, 0, 1, 0, 109, 0, 11, 0, 0, 0, 1, 0, 3, 0, 3, 0, 1, 0, 0, 0, 7, 0, 1, 0, 51, 0, 39, 0, 0, 0, 3, 0, 21, 0, 59, 0, 21, 0, 0, 0, 13, 0, 47, 0, 1, 0, 1, 0, 0, 0, 9, 0, 7, 0, 9, 0, 19, 0, 0, 0, 29, 0, 3, 0, 37, 0, 149, 0, 0, 0, 7, 0, 21, 0, 1, 0, 13, 0, 0, 0, 1, 0, 17, 0, 3, 0, 1, 0, 0, 0, 27, 0, 9, 0]

set_option maxHeartbeats 100000000 in
lemma check : ∀ n < 201, 0 < n → (n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) →
    0 < W.getD n 0 ∧ W.getD n 0 < 1000 ∧
    pc (n * 10 ^ len (W.getD n 0) + W.getD n 0) = true ∧
    pc (W.getD n 0 * 10 ^ len n + n) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a243374_R1.H1 := by
  intro n hn h0 hd
  obtain ⟨hk0, hk1, h1, h2⟩ := check n (by omega) h0 hd
  refine ⟨W.getD n 0, hk0, ?_, ?_⟩
  · unfold cat; rw [len_eq _ hk0 hk1]; exact pc_sound _ h1
  · unfold cat; rw [len_eq _ h0 (by omega)]; exact pc_sound _ h2
