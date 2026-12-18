import OMAReductions.R_mo_501409_R1

/- Credit: @bigdegenenergy for the finite-interval reduction. -/

open OMA.S_mo_501409 (S)

private def sums : Array ℕ := #[0, 2, 5, 10, 17, 28, 41, 58, 77, 100, 129,
  160, 197, 238, 281, 328, 381, 440, 501, 568, 639, 712, 791, 874, 963,
  1060, 1161, 1264, 1371, 1480, 1593, 1720, 1851, 1988, 2127, 2276,
  2427, 2584, 2747, 2914, 3087, 3266, 3447, 3638, 3831, 4028, 4227,
  4438, 4661, 4888, 5117, 5350, 5589, 5830, 6081, 6338, 6601, 6870,
  7141, 7418, 7699, 7982, 8275, 8582, 8893, 9206, 9523, 9854, 10191]

private def val (i : ℕ) : ℕ := sums[i]!

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem cert : ∀ i : Fin 68,
    let p := val (i.val + 1) - val i.val
    Nat.Prime p ∧ Nat.count Nat.Prime p = i.val ∧ val (i.val + 1) = val i.val + p := by
  decide

private theorem val_eq (i : ℕ) (hi : i ≤ 68) : val i = S i := by
  induction i with
  | zero => simp [S]; rfl
  | succ i ih =>
    have h : i < 68 := by omega
    let p := val (i + 1) - val i
    obtain ⟨hp, hc, hs⟩ := cert ⟨i, h⟩
    have he : Nat.nth Nat.Prime i = p := by
      simpa only [hc] using Nat.nth_count hp
    rw [show val (i + 1) = val i + p from hs, ih (by omega : i ≤ 68)]
    simp only [S, Finset.sum_range_succ, he]

-- Bit n records reachability of n. Shifting adds a summand.
private def spread (f : ℕ → ℕ) (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: is => (m <<< f i) ||| spread f m is

private theorem spread_spec (f : ℕ → ℕ) (m n : ℕ) (is : List ℕ) :
    (spread f m is).testBit n = true ↔
      ∃ i ∈ is, ∃ t, m.testBit t = true ∧ n = t + f i := by
  induction is with
  | nil => simp [spread]
  | cons i is ih =>
    rw [spread, Nat.testBit_lor, Bool.or_eq_true, ih]
    have shift : (m <<< f i).testBit n = true ↔
        ∃ t, m.testBit t = true ∧ n = t + f i := by
      rw [Nat.testBit_shiftLeft]
      by_cases hn : f i ≤ n
      · simp only [ge_iff_le, hn, decide_true, Bool.true_and]
        constructor
        · intro ht
          exact ⟨n - f i, ht, by omega⟩
        · rintro ⟨t, ht, hnt⟩
          rwa [show n - f i = t by omega]
      · simp only [ge_iff_le, hn, decide_false, Bool.false_and, Bool.false_eq_true, false_iff]
        rintro ⟨t, _, ht⟩
        omega
    rw [shift]
    constructor
    · rintro (⟨t, ht, hn⟩ | ⟨j, hj, t, ht, hn⟩)
      · exact ⟨i, by simp, t, ht, hn⟩
      · exact ⟨j, by simp [hj], t, ht, hn⟩
    · rintro ⟨j, hj, t, ht, hn⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Or.inl ⟨t, ht, hn⟩
      · exact Or.inr ⟨j, hj, t, ht, hn⟩

private def indices : List ℕ := List.range' 1 68

private def mask : ℕ :=
  spread (fun i => 2 * val i) (spread val (spread val 1 indices) indices) indices

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem covered : (mask >>> 5340) % 2^4661 = 2^4661 - 1 := by
  decide

private theorem index_bounds {i : ℕ} (hi : i ∈ indices) : 1 ≤ i ∧ i ≤ 68 := by
  unfold indices at hi
  rw [List.mem_range'] at hi
  omega

theorem OMA.solution : OMA.R_mo_501409_R1.H1 := by
  intro n hn hu
  have h : mask.testBit n = true := by
    have hh := congrArg (fun m : ℕ => m.testBit (n - 5340)) covered
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one] at hh
    have hb : n - 5340 < 4661 := by omega
    simpa [hb, show n - 5340 + 5340 = n by omega,
      show 5340 + (n - 5340) = n by omega] using hh
  obtain ⟨k, hk, a, ha, hn'⟩ := (spread_spec _ _ _ _).mp h
  obtain ⟨j, hj, b, hb, ha'⟩ := (spread_spec _ _ _ _).mp ha
  obtain ⟨i, hi, c, hc, hb'⟩ := (spread_spec _ _ _ _).mp hb
  have hc' : c = 0 := by
    change (2 ^ 0 : ℕ).testBit c = true at hc
    rw [Nat.testBit_two_pow] at hc
    first | exact of_decide_eq_true hc | exact (of_decide_eq_true hc).symm
  obtain ⟨hi₁, hi₂⟩ := index_bounds hi
  obtain ⟨hj₁, hj₂⟩ := index_bounds hj
  obtain ⟨hk₁, hk₂⟩ := index_bounds hk
  refine ⟨i, j, k, hi₁, hj₁, hk₁, ?_⟩
  rw [← val_eq i hi₂, ← val_eq j hj₂, ← val_eq k hk₂]
  omega
