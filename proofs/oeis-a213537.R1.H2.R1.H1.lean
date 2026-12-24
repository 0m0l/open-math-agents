import OMAReductions.R_oeis_a213537_R1_H2_R1

namespace A213537PlusFourCertificate

open OMA.S_oeis_a213537

private def increment (k v : ℕ) : ℕ :=
  if (k + 2) % 2 = 0 then Nat.gcd (k + 2 + 5) v else Nat.gcd (k + 2 + 1) v

private theorem step_value (k : ℕ) : b (k + 1) = b k + increment k (b k) := rfl

private theorem difference (k : ℕ) : d k = increment k (b k) := by
  rw [d, step_value, Nat.add_sub_cancel_left]

private theorem increment_pos (k v : ℕ) : 0 < increment k v := by
  unfold increment
  split <;> exact Nat.gcd_pos_of_pos_left _ (by omega)

private def commonMultiple : ℕ := 860698119427114132035637696119582840522248695659944708267678273965985300864160030155297381872343276696074271786280032299565306102688000

private def dividesThrough (f : ℕ) : ℕ → Bool
  | 0 => true
  | i + 1 => (f % (i + 1) == 0) && dividesThrough f i

private theorem dividesThrough_sound {f k d : ℕ} (h : dividesThrough f k = true)
    (hd : 0 < d) (hk : d ≤ k) : d ∣ f := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [dividesThrough, Bool.and_eq_true, beq_iff_eq] at h
    rcases lt_or_eq_of_le hk with hl | rfl
    · exact ih h.2 (by omega)
    · exact Nat.dvd_of_mod_eq_zero h.1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem allDivisors : dividesThrough commonMultiple 311 = true := by decide

private def primeCheck (p : ℕ) : Bool :=
  if p ≤ 311 then decide p.Prime else
    decide (2 ≤ p ∧ p ≤ 311 ^ 2 ∧ p.Coprime commonMultiple)

private theorem primeCheck_sound {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  by_cases hp : p ≤ 311
  · exact of_decide_eq_true (by simpa only [primeCheck, if_pos hp] using h)
  · obtain ⟨hl, hh, hc⟩ : 2 ≤ p ∧ p ≤ 311 ^ 2 ∧ p.Coprime commonMultiple :=
      of_decide_eq_true (by simpa only [primeCheck, if_neg hp] using h)
    refine Nat.prime_def_le_sqrt.mpr ⟨hl, fun d hd hdp dvd => ?_⟩
    have hs : p.sqrt ≤ 311 :=
      (Nat.sqrt_le_sqrt hh).trans_eq (Nat.sqrt_eq 311)
    have hdiv := Nat.dvd_gcd dvd (dividesThrough_sound allDivisors (by omega) (hdp.trans hs))
    rw [hc.gcd_eq_one] at hdiv
    have := Nat.dvd_one.mp hdiv
    omega

private structure State where
  value : ℕ
  high : ℕ
  valid : Bool
deriving DecidableEq

private def advance (k : ℕ) (s : State) : State :=
  let x := increment k s.value
  ⟨s.value + x, max s.high x, s.valid && (decide (x ≤ s.high) || primeCheck (x + 4))⟩

private def run (k : ℕ) : ℕ → State → State
  | 0, s => s
  | n + 1, s => run (k + 1) n (advance k s)

private def Covers (k : ℕ) (s : State) : Prop :=
  s.value = b k ∧
  (s.high = 0 ∨ ∃ j : ℕ, j < k ∧ d j = s.high) ∧
  ∀ j : ℕ, j < k → (∀ i : ℕ, i < j → d i < d j) → (d j + 4).Prime

private theorem advance_sound {k : ℕ} {s : State} (h : Covers k s)
    (hv : (advance k s).valid = true) : Covers (k + 1) (advance k s) := by
  obtain ⟨hb, hm, hall⟩ := h
  let x := increment k s.value
  have hd : d k = x := by rw [difference, ← hb]
  refine ⟨?_, ?_, ?_⟩
  · change s.value + increment k s.value = b (k + 1)
    rw [hb, step_value]
  · change max s.high x = 0 ∨ ∃ j : ℕ, j < k + 1 ∧ d j = max s.high x
    rcases le_or_gt x s.high with hl | hl
    · rw [max_eq_left hl]
      rcases hm with he | ⟨j, hj, he⟩
      · exact Or.inl he
      · exact Or.inr ⟨j, by omega, he⟩
    · exact Or.inr ⟨k, by omega, hd.trans (max_eq_right hl.le).symm⟩
  · intro j hj hrec
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
    · exact hall j hlt hrec
    · subst j
      have hlarge : s.high < x := by
        rcases hm with he | ⟨i, hi, he⟩
        · rw [he]
          exact increment_pos k s.value
        · rw [← he, ← hd]
          exact hrec i hi
      have hcheck : (s.valid && (decide (x ≤ s.high) || primeCheck (x + 4))) = true := hv
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hcheck
      rw [hd]
      exact primeCheck_sound (hcheck.2.resolve_left (by simp [not_le.mpr hlarge]))

private theorem run_valid {k n : ℕ} {s : State}
    (h : (run k n s).valid = true) : s.valid = true := by
  induction n generalizing k s with
  | zero => exact h
  | succ n ih =>
    have hs : (advance k s).valid = true := ih (k := k + 1) (s := advance k s) h
    simp only [advance, Bool.and_eq_true] at hs
    exact hs.1

private theorem run_sound {k n : ℕ} {s : State} (h : Covers k s)
    (hv : (run k n s).valid = true) : Covers (k + n) (run k n s) := by
  induction n generalizing k s with
  | zero => simpa only [Nat.add_zero, run] using h
  | succ n ih =>
    have hrun : (run (k + 1) n (advance k s)).valid = true := hv
    have hs := advance_sound h (run_valid hrun)
    have hc := ih hs hrun
    rw [show k + (n + 1) = (k + 1) + n by omega]
    exact hc

private theorem carry {k n : ℕ} {s t : State} (hs : Covers k s) (hr : run k n s = t)
    (hv : t.valid = true) : Covers (k + n) t := by
  have h := run_sound hs (show (run k n s).valid = true by rw [hr]; exact hv)
  simpa only [hr] using h

private theorem cover0 : Covers 0 ⟨14, 0, true⟩ := by
  refine ⟨rfl, Or.inl rfl, ?_⟩
  intro j hj
  omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block1 : run 0 512 ⟨14, 0, true⟩ = ⟨1522, 499, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover1 : Covers 512 ⟨1522, 499, true⟩ :=
  carry (k := 0) (n := 512) (s := ⟨14, 0, true⟩)
    (t := ⟨1522, 499, true⟩) cover0 block1 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block2 : run 512 512 ⟨1522, 499, true⟩ = ⟨2310, 499, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover2 : Covers 1024 ⟨2310, 499, true⟩ :=
  carry (k := 512) (n := 512) (s := ⟨1522, 499, true⟩)
    (t := ⟨2310, 499, true⟩) cover1 block2 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block3 : run 1024 512 ⟨2310, 499, true⟩ = ⟨4226, 1279, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover3 : Covers 1536 ⟨4226, 1279, true⟩ :=
  carry (k := 1024) (n := 512) (s := ⟨2310, 499, true⟩)
    (t := ⟨4226, 1279, true⟩) cover2 block3 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block4 : run 1536 512 ⟨4226, 1279, true⟩ = ⟨4738, 1279, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover4 : Covers 2048 ⟨4738, 1279, true⟩ :=
  carry (k := 1536) (n := 512) (s := ⟨4226, 1279, true⟩)
    (t := ⟨4738, 1279, true⟩) cover3 block4 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5 : run 2048 512 ⟨4738, 1279, true⟩ = ⟨5250, 1279, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover5 : Covers 2560 ⟨5250, 1279, true⟩ :=
  carry (k := 2048) (n := 512) (s := ⟨4738, 1279, true⟩)
    (t := ⟨5250, 1279, true⟩) cover4 block5 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block6 : run 2560 512 ⟨5250, 1279, true⟩ = ⟨8582, 2683, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover6 : Covers 3072 ⟨8582, 2683, true⟩ :=
  carry (k := 2560) (n := 512) (s := ⟨5250, 1279, true⟩)
    (t := ⟨8582, 2683, true⟩) cover5 block6 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7 : run 3072 512 ⟨8582, 2683, true⟩ = ⟨9094, 2683, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover7 : Covers 3584 ⟨9094, 2683, true⟩ :=
  carry (k := 3072) (n := 512) (s := ⟨8582, 2683, true⟩)
    (t := ⟨9094, 2683, true⟩) cover6 block7 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block8 : run 3584 512 ⟨9094, 2683, true⟩ = ⟨9606, 2683, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover8 : Covers 4096 ⟨9606, 2683, true⟩ :=
  carry (k := 3584) (n := 512) (s := ⟨9094, 2683, true⟩)
    (t := ⟨9606, 2683, true⟩) cover7 block8 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block9 : run 4096 512 ⟨9606, 2683, true⟩ = ⟨10118, 2683, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover9 : Covers 4608 ⟨10118, 2683, true⟩ :=
  carry (k := 4096) (n := 512) (s := ⟨9606, 2683, true⟩)
    (t := ⟨10118, 2683, true⟩) cover8 block9 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block10 : run 4608 512 ⟨10118, 2683, true⟩ = ⟨10630, 2683, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover10 : Covers 5120 ⟨10630, 2683, true⟩ :=
  carry (k := 4608) (n := 512) (s := ⟨10118, 2683, true⟩)
    (t := ⟨10630, 2683, true⟩) cover9 block10 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block11 : run 5120 512 ⟨10630, 2683, true⟩ = ⟨16884, 5503, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover11 : Covers 5632 ⟨16884, 5503, true⟩ :=
  carry (k := 5120) (n := 512) (s := ⟨10630, 2683, true⟩)
    (t := ⟨16884, 5503, true⟩) cover10 block11 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block12 : run 5632 512 ⟨16884, 5503, true⟩ = ⟨17594, 5503, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover12 : Covers 6144 ⟨17594, 5503, true⟩ :=
  carry (k := 5632) (n := 512) (s := ⟨16884, 5503, true⟩)
    (t := ⟨17594, 5503, true⟩) cover11 block12 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block13 : run 6144 512 ⟨17594, 5503, true⟩ = ⟨18106, 5503, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover13 : Covers 6656 ⟨18106, 5503, true⟩ :=
  carry (k := 6144) (n := 512) (s := ⟨17594, 5503, true⟩)
    (t := ⟨18106, 5503, true⟩) cover12 block13 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block14 : run 6656 512 ⟨18106, 5503, true⟩ = ⟨18618, 5503, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover14 : Covers 7168 ⟨18618, 5503, true⟩ :=
  carry (k := 6656) (n := 512) (s := ⟨18106, 5503, true⟩)
    (t := ⟨18618, 5503, true⟩) cover13 block14 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block15 : run 7168 512 ⟨18618, 5503, true⟩ = ⟨19130, 5503, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover15 : Covers 7680 ⟨19130, 5503, true⟩ :=
  carry (k := 7168) (n := 512) (s := ⟨18618, 5503, true⟩)
    (t := ⟨19130, 5503, true⟩) cover14 block15 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block16 : run 7680 512 ⟨19130, 5503, true⟩ = ⟨19642, 5503, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover16 : Covers 8192 ⟨19642, 5503, true⟩ :=
  carry (k := 7680) (n := 512) (s := ⟨19130, 5503, true⟩)
    (t := ⟨19642, 5503, true⟩) cover15 block16 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block17 : run 8192 512 ⟨19642, 5503, true⟩ = ⟨20154, 5503, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover17 : Covers 8704 ⟨20154, 5503, true⟩ :=
  carry (k := 8192) (n := 512) (s := ⟨19642, 5503, true⟩)
    (t := ⟨20154, 5503, true⟩) cover16 block17 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block18 : run 8704 512 ⟨20154, 5503, true⟩ = ⟨20666, 5503, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover18 : Covers 9216 ⟨20666, 5503, true⟩ :=
  carry (k := 8704) (n := 512) (s := ⟨20154, 5503, true⟩)
    (t := ⟨20666, 5503, true⟩) cover17 block18 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block19 : run 9216 512 ⟨20666, 5503, true⟩ = ⟨21178, 5503, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover19 : Covers 9728 ⟨21178, 5503, true⟩ :=
  carry (k := 9216) (n := 512) (s := ⟨20666, 5503, true⟩)
    (t := ⟨21178, 5503, true⟩) cover18 block19 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block20 : run 9728 512 ⟨21178, 5503, true⟩ = ⟨21690, 5503, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover20 : Covers 10240 ⟨21690, 5503, true⟩ :=
  carry (k := 9728) (n := 512) (s := ⟨21178, 5503, true⟩)
    (t := ⟨21690, 5503, true⟩) cover19 block20 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block21 : run 10240 512 ⟨21690, 5503, true⟩ = ⟨22202, 5503, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover21 : Covers 10752 ⟨22202, 5503, true⟩ :=
  carry (k := 10240) (n := 512) (s := ⟨21690, 5503, true⟩)
    (t := ⟨22202, 5503, true⟩) cover20 block21 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block22 : run 10752 512 ⟨22202, 5503, true⟩ = ⟨22714, 5503, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover22 : Covers 11264 ⟨22714, 5503, true⟩ :=
  carry (k := 10752) (n := 512) (s := ⟨22202, 5503, true⟩)
    (t := ⟨22714, 5503, true⟩) cover21 block22 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block23 : run 11264 512 ⟨22714, 5503, true⟩ = ⟨35106, 11443, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover23 : Covers 11776 ⟨35106, 11443, true⟩ :=
  carry (k := 11264) (n := 512) (s := ⟨22714, 5503, true⟩)
    (t := ⟨35106, 11443, true⟩) cover22 block23 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block24 : run 11776 512 ⟨35106, 11443, true⟩ = ⟨36272, 11443, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover24 : Covers 12288 ⟨36272, 11443, true⟩ :=
  carry (k := 11776) (n := 512) (s := ⟨35106, 11443, true⟩)
    (t := ⟨36272, 11443, true⟩) cover23 block24 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25 : run 12288 512 ⟨36272, 11443, true⟩ = ⟨36784, 11443, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover25 : Covers 12800 ⟨36784, 11443, true⟩ :=
  carry (k := 12288) (n := 512) (s := ⟨36272, 11443, true⟩)
    (t := ⟨36784, 11443, true⟩) cover24 block25 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block26 : run 12800 512 ⟨36784, 11443, true⟩ = ⟨37296, 11443, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover26 : Covers 13312 ⟨37296, 11443, true⟩ :=
  carry (k := 12800) (n := 512) (s := ⟨36784, 11443, true⟩)
    (t := ⟨37296, 11443, true⟩) cover25 block26 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block27 : run 13312 512 ⟨37296, 11443, true⟩ = ⟨37808, 11443, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover27 : Covers 13824 ⟨37808, 11443, true⟩ :=
  carry (k := 13312) (n := 512) (s := ⟨37296, 11443, true⟩)
    (t := ⟨37808, 11443, true⟩) cover26 block27 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block28 : run 13824 512 ⟨37808, 11443, true⟩ = ⟨38320, 11443, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover28 : Covers 14336 ⟨38320, 11443, true⟩ :=
  carry (k := 13824) (n := 512) (s := ⟨37808, 11443, true⟩)
    (t := ⟨38320, 11443, true⟩) cover27 block28 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block29 : run 14336 512 ⟨38320, 11443, true⟩ = ⟨38832, 11443, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover29 : Covers 14848 ⟨38832, 11443, true⟩ :=
  carry (k := 14336) (n := 512) (s := ⟨38320, 11443, true⟩)
    (t := ⟨38832, 11443, true⟩) cover28 block29 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block30 : run 14848 512 ⟨38832, 11443, true⟩ = ⟨39344, 11443, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover30 : Covers 15360 ⟨39344, 11443, true⟩ :=
  carry (k := 14848) (n := 512) (s := ⟨38832, 11443, true⟩)
    (t := ⟨39344, 11443, true⟩) cover29 block30 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block31 : run 15360 512 ⟨39344, 11443, true⟩ = ⟨39856, 11443, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover31 : Covers 15872 ⟨39856, 11443, true⟩ :=
  carry (k := 15360) (n := 512) (s := ⟨39344, 11443, true⟩)
    (t := ⟨39856, 11443, true⟩) cover30 block31 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block32 : run 15872 512 ⟨39856, 11443, true⟩ = ⟨40368, 11443, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover32 : Covers 16384 ⟨40368, 11443, true⟩ :=
  carry (k := 15872) (n := 512) (s := ⟨39856, 11443, true⟩)
    (t := ⟨40368, 11443, true⟩) cover31 block32 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block33 : run 16384 512 ⟨40368, 11443, true⟩ = ⟨40880, 11443, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover33 : Covers 16896 ⟨40880, 11443, true⟩ :=
  carry (k := 16384) (n := 512) (s := ⟨40368, 11443, true⟩)
    (t := ⟨40880, 11443, true⟩) cover32 block33 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block34 : run 16896 512 ⟨40880, 11443, true⟩ = ⟨41392, 11443, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover34 : Covers 17408 ⟨41392, 11443, true⟩ :=
  carry (k := 16896) (n := 512) (s := ⟨40880, 11443, true⟩)
    (t := ⟨41392, 11443, true⟩) cover33 block34 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35 : run 17408 512 ⟨41392, 11443, true⟩ = ⟨41904, 11443, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover35 : Covers 17920 ⟨41904, 11443, true⟩ :=
  carry (k := 17408) (n := 512) (s := ⟨41392, 11443, true⟩)
    (t := ⟨41904, 11443, true⟩) cover34 block35 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block36 : run 17920 512 ⟨41904, 11443, true⟩ = ⟨42416, 11443, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover36 : Covers 18432 ⟨42416, 11443, true⟩ :=
  carry (k := 17920) (n := 512) (s := ⟨41904, 11443, true⟩)
    (t := ⟨42416, 11443, true⟩) cover35 block36 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block37 : run 18432 512 ⟨42416, 11443, true⟩ = ⟨42928, 11443, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover37 : Covers 18944 ⟨42928, 11443, true⟩ :=
  carry (k := 18432) (n := 512) (s := ⟨42416, 11443, true⟩)
    (t := ⟨42928, 11443, true⟩) cover36 block37 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block38 : run 18944 512 ⟨42928, 11443, true⟩ = ⟨43440, 11443, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover38 : Covers 19456 ⟨43440, 11443, true⟩ :=
  carry (k := 18944) (n := 512) (s := ⟨42928, 11443, true⟩)
    (t := ⟨43440, 11443, true⟩) cover37 block38 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block39 : run 19456 512 ⟨43440, 11443, true⟩ = ⟨43952, 11443, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover39 : Covers 19968 ⟨43952, 11443, true⟩ :=
  carry (k := 19456) (n := 512) (s := ⟨43440, 11443, true⟩)
    (t := ⟨43952, 11443, true⟩) cover38 block39 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block40 : run 19968 512 ⟨43952, 11443, true⟩ = ⟨44464, 11443, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover40 : Covers 20480 ⟨44464, 11443, true⟩ :=
  carry (k := 19968) (n := 512) (s := ⟨43952, 11443, true⟩)
    (t := ⟨44464, 11443, true⟩) cover39 block40 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block41 : run 20480 512 ⟨44464, 11443, true⟩ = ⟨44976, 11443, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover41 : Covers 20992 ⟨44976, 11443, true⟩ :=
  carry (k := 20480) (n := 512) (s := ⟨44464, 11443, true⟩)
    (t := ⟨44976, 11443, true⟩) cover40 block41 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block42 : run 20992 512 ⟨44976, 11443, true⟩ = ⟨45488, 11443, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover42 : Covers 21504 ⟨45488, 11443, true⟩ :=
  carry (k := 20992) (n := 512) (s := ⟨44976, 11443, true⟩)
    (t := ⟨45488, 11443, true⟩) cover41 block42 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block43 : run 21504 512 ⟨45488, 11443, true⟩ = ⟨46000, 11443, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover43 : Covers 22016 ⟨46000, 11443, true⟩ :=
  carry (k := 21504) (n := 512) (s := ⟨45488, 11443, true⟩)
    (t := ⟨46000, 11443, true⟩) cover42 block43 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block44 : run 22016 512 ⟨46000, 11443, true⟩ = ⟨46512, 11443, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover44 : Covers 22528 ⟨46512, 11443, true⟩ :=
  carry (k := 22016) (n := 512) (s := ⟨46000, 11443, true⟩)
    (t := ⟨46512, 11443, true⟩) cover43 block44 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block45 : run 22528 512 ⟨46512, 11443, true⟩ = ⟨47024, 11443, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover45 : Covers 23040 ⟨47024, 11443, true⟩ :=
  carry (k := 22528) (n := 512) (s := ⟨46512, 11443, true⟩)
    (t := ⟨47024, 11443, true⟩) cover44 block45 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block46 : run 23040 512 ⟨47024, 11443, true⟩ = ⟨47536, 11443, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover46 : Covers 23552 ⟨47536, 11443, true⟩ :=
  carry (k := 23040) (n := 512) (s := ⟨47024, 11443, true⟩)
    (t := ⟨47536, 11443, true⟩) cover45 block46 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block47 : run 23552 512 ⟨47536, 11443, true⟩ = ⟨72030, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover47 : Covers 24064 ⟨72030, 23977, true⟩ :=
  carry (k := 23552) (n := 512) (s := ⟨47536, 11443, true⟩)
    (t := ⟨72030, 23977, true⟩) cover46 block47 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block48 : run 24064 512 ⟨72030, 23977, true⟩ = ⟨72776, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover48 : Covers 24576 ⟨72776, 23977, true⟩ :=
  carry (k := 24064) (n := 512) (s := ⟨72030, 23977, true⟩)
    (t := ⟨72776, 23977, true⟩) cover47 block48 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49 : run 24576 512 ⟨72776, 23977, true⟩ = ⟨73288, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover49 : Covers 25088 ⟨73288, 23977, true⟩ :=
  carry (k := 24576) (n := 512) (s := ⟨72776, 23977, true⟩)
    (t := ⟨73288, 23977, true⟩) cover48 block49 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block50 : run 25088 512 ⟨73288, 23977, true⟩ = ⟨73800, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover50 : Covers 25600 ⟨73800, 23977, true⟩ :=
  carry (k := 25088) (n := 512) (s := ⟨73288, 23977, true⟩)
    (t := ⟨73800, 23977, true⟩) cover49 block50 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block51 : run 25600 512 ⟨73800, 23977, true⟩ = ⟨74312, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover51 : Covers 26112 ⟨74312, 23977, true⟩ :=
  carry (k := 25600) (n := 512) (s := ⟨73800, 23977, true⟩)
    (t := ⟨74312, 23977, true⟩) cover50 block51 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block52 : run 26112 512 ⟨74312, 23977, true⟩ = ⟨74824, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover52 : Covers 26624 ⟨74824, 23977, true⟩ :=
  carry (k := 26112) (n := 512) (s := ⟨74312, 23977, true⟩)
    (t := ⟨74824, 23977, true⟩) cover51 block52 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block53 : run 26624 512 ⟨74824, 23977, true⟩ = ⟨75336, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover53 : Covers 27136 ⟨75336, 23977, true⟩ :=
  carry (k := 26624) (n := 512) (s := ⟨74824, 23977, true⟩)
    (t := ⟨75336, 23977, true⟩) cover52 block53 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block54 : run 27136 512 ⟨75336, 23977, true⟩ = ⟨75848, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover54 : Covers 27648 ⟨75848, 23977, true⟩ :=
  carry (k := 27136) (n := 512) (s := ⟨75336, 23977, true⟩)
    (t := ⟨75848, 23977, true⟩) cover53 block54 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55 : run 27648 512 ⟨75848, 23977, true⟩ = ⟨76360, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover55 : Covers 28160 ⟨76360, 23977, true⟩ :=
  carry (k := 27648) (n := 512) (s := ⟨75848, 23977, true⟩)
    (t := ⟨76360, 23977, true⟩) cover54 block55 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block56 : run 28160 512 ⟨76360, 23977, true⟩ = ⟨76872, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover56 : Covers 28672 ⟨76872, 23977, true⟩ :=
  carry (k := 28160) (n := 512) (s := ⟨76360, 23977, true⟩)
    (t := ⟨76872, 23977, true⟩) cover55 block56 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block57 : run 28672 512 ⟨76872, 23977, true⟩ = ⟨77384, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover57 : Covers 29184 ⟨77384, 23977, true⟩ :=
  carry (k := 28672) (n := 512) (s := ⟨76872, 23977, true⟩)
    (t := ⟨77384, 23977, true⟩) cover56 block57 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58 : run 29184 512 ⟨77384, 23977, true⟩ = ⟨77896, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover58 : Covers 29696 ⟨77896, 23977, true⟩ :=
  carry (k := 29184) (n := 512) (s := ⟨77384, 23977, true⟩)
    (t := ⟨77896, 23977, true⟩) cover57 block58 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block59 : run 29696 512 ⟨77896, 23977, true⟩ = ⟨78408, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover59 : Covers 30208 ⟨78408, 23977, true⟩ :=
  carry (k := 29696) (n := 512) (s := ⟨77896, 23977, true⟩)
    (t := ⟨78408, 23977, true⟩) cover58 block59 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block60 : run 30208 512 ⟨78408, 23977, true⟩ = ⟨78920, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover60 : Covers 30720 ⟨78920, 23977, true⟩ :=
  carry (k := 30208) (n := 512) (s := ⟨78408, 23977, true⟩)
    (t := ⟨78920, 23977, true⟩) cover59 block60 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block61 : run 30720 512 ⟨78920, 23977, true⟩ = ⟨79432, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover61 : Covers 31232 ⟨79432, 23977, true⟩ :=
  carry (k := 30720) (n := 512) (s := ⟨78920, 23977, true⟩)
    (t := ⟨79432, 23977, true⟩) cover60 block61 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block62 : run 31232 512 ⟨79432, 23977, true⟩ = ⟨79944, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover62 : Covers 31744 ⟨79944, 23977, true⟩ :=
  carry (k := 31232) (n := 512) (s := ⟨79432, 23977, true⟩)
    (t := ⟨79944, 23977, true⟩) cover61 block62 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block63 : run 31744 512 ⟨79944, 23977, true⟩ = ⟨80456, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover63 : Covers 32256 ⟨80456, 23977, true⟩ :=
  carry (k := 31744) (n := 512) (s := ⟨79944, 23977, true⟩)
    (t := ⟨80456, 23977, true⟩) cover62 block63 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block64 : run 32256 512 ⟨80456, 23977, true⟩ = ⟨80968, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover64 : Covers 32768 ⟨80968, 23977, true⟩ :=
  carry (k := 32256) (n := 512) (s := ⟨80456, 23977, true⟩)
    (t := ⟨80968, 23977, true⟩) cover63 block64 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65 : run 32768 512 ⟨80968, 23977, true⟩ = ⟨81480, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover65 : Covers 33280 ⟨81480, 23977, true⟩ :=
  carry (k := 32768) (n := 512) (s := ⟨80968, 23977, true⟩)
    (t := ⟨81480, 23977, true⟩) cover64 block65 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block66 : run 33280 512 ⟨81480, 23977, true⟩ = ⟨81992, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover66 : Covers 33792 ⟨81992, 23977, true⟩ :=
  carry (k := 33280) (n := 512) (s := ⟨81480, 23977, true⟩)
    (t := ⟨81992, 23977, true⟩) cover65 block66 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block67 : run 33792 512 ⟨81992, 23977, true⟩ = ⟨82504, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover67 : Covers 34304 ⟨82504, 23977, true⟩ :=
  carry (k := 33792) (n := 512) (s := ⟨81992, 23977, true⟩)
    (t := ⟨82504, 23977, true⟩) cover66 block67 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block68 : run 34304 512 ⟨82504, 23977, true⟩ = ⟨83016, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover68 : Covers 34816 ⟨83016, 23977, true⟩ :=
  carry (k := 34304) (n := 512) (s := ⟨82504, 23977, true⟩)
    (t := ⟨83016, 23977, true⟩) cover67 block68 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block69 : run 34816 512 ⟨83016, 23977, true⟩ = ⟨83528, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover69 : Covers 35328 ⟨83528, 23977, true⟩ :=
  carry (k := 34816) (n := 512) (s := ⟨83016, 23977, true⟩)
    (t := ⟨83528, 23977, true⟩) cover68 block69 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block70 : run 35328 512 ⟨83528, 23977, true⟩ = ⟨84040, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover70 : Covers 35840 ⟨84040, 23977, true⟩ :=
  carry (k := 35328) (n := 512) (s := ⟨83528, 23977, true⟩)
    (t := ⟨84040, 23977, true⟩) cover69 block70 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block71 : run 35840 512 ⟨84040, 23977, true⟩ = ⟨84552, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover71 : Covers 36352 ⟨84552, 23977, true⟩ :=
  carry (k := 35840) (n := 512) (s := ⟨84040, 23977, true⟩)
    (t := ⟨84552, 23977, true⟩) cover70 block71 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block72 : run 36352 512 ⟨84552, 23977, true⟩ = ⟨85064, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover72 : Covers 36864 ⟨85064, 23977, true⟩ :=
  carry (k := 36352) (n := 512) (s := ⟨84552, 23977, true⟩)
    (t := ⟨85064, 23977, true⟩) cover71 block72 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block73 : run 36864 512 ⟨85064, 23977, true⟩ = ⟨85576, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover73 : Covers 37376 ⟨85576, 23977, true⟩ :=
  carry (k := 36864) (n := 512) (s := ⟨85064, 23977, true⟩)
    (t := ⟨85576, 23977, true⟩) cover72 block73 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block74 : run 37376 512 ⟨85576, 23977, true⟩ = ⟨86088, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover74 : Covers 37888 ⟨86088, 23977, true⟩ :=
  carry (k := 37376) (n := 512) (s := ⟨85576, 23977, true⟩)
    (t := ⟨86088, 23977, true⟩) cover73 block74 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block75 : run 37888 512 ⟨86088, 23977, true⟩ = ⟨86600, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover75 : Covers 38400 ⟨86600, 23977, true⟩ :=
  carry (k := 37888) (n := 512) (s := ⟨86088, 23977, true⟩)
    (t := ⟨86600, 23977, true⟩) cover74 block75 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block76 : run 38400 512 ⟨86600, 23977, true⟩ = ⟨87112, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover76 : Covers 38912 ⟨87112, 23977, true⟩ :=
  carry (k := 38400) (n := 512) (s := ⟨86600, 23977, true⟩)
    (t := ⟨87112, 23977, true⟩) cover75 block76 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77 : run 38912 512 ⟨87112, 23977, true⟩ = ⟨87624, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover77 : Covers 39424 ⟨87624, 23977, true⟩ :=
  carry (k := 38912) (n := 512) (s := ⟨87112, 23977, true⟩)
    (t := ⟨87624, 23977, true⟩) cover76 block77 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block78 : run 39424 512 ⟨87624, 23977, true⟩ = ⟨88136, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover78 : Covers 39936 ⟨88136, 23977, true⟩ :=
  carry (k := 39424) (n := 512) (s := ⟨87624, 23977, true⟩)
    (t := ⟨88136, 23977, true⟩) cover77 block78 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block79 : run 39936 512 ⟨88136, 23977, true⟩ = ⟨88648, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover79 : Covers 40448 ⟨88648, 23977, true⟩ :=
  carry (k := 39936) (n := 512) (s := ⟨88136, 23977, true⟩)
    (t := ⟨88648, 23977, true⟩) cover78 block79 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block80 : run 40448 512 ⟨88648, 23977, true⟩ = ⟨89160, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover80 : Covers 40960 ⟨89160, 23977, true⟩ :=
  carry (k := 40448) (n := 512) (s := ⟨88648, 23977, true⟩)
    (t := ⟨89160, 23977, true⟩) cover79 block80 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block81 : run 40960 512 ⟨89160, 23977, true⟩ = ⟨89672, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover81 : Covers 41472 ⟨89672, 23977, true⟩ :=
  carry (k := 40960) (n := 512) (s := ⟨89160, 23977, true⟩)
    (t := ⟨89672, 23977, true⟩) cover80 block81 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block82 : run 41472 512 ⟨89672, 23977, true⟩ = ⟨90184, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover82 : Covers 41984 ⟨90184, 23977, true⟩ :=
  carry (k := 41472) (n := 512) (s := ⟨89672, 23977, true⟩)
    (t := ⟨90184, 23977, true⟩) cover81 block82 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block83 : run 41984 512 ⟨90184, 23977, true⟩ = ⟨90696, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover83 : Covers 42496 ⟨90696, 23977, true⟩ :=
  carry (k := 41984) (n := 512) (s := ⟨90184, 23977, true⟩)
    (t := ⟨90696, 23977, true⟩) cover82 block83 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block84 : run 42496 512 ⟨90696, 23977, true⟩ = ⟨91208, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover84 : Covers 43008 ⟨91208, 23977, true⟩ :=
  carry (k := 42496) (n := 512) (s := ⟨90696, 23977, true⟩)
    (t := ⟨91208, 23977, true⟩) cover83 block84 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85 : run 43008 512 ⟨91208, 23977, true⟩ = ⟨91720, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover85 : Covers 43520 ⟨91720, 23977, true⟩ :=
  carry (k := 43008) (n := 512) (s := ⟨91208, 23977, true⟩)
    (t := ⟨91720, 23977, true⟩) cover84 block85 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block86 : run 43520 512 ⟨91720, 23977, true⟩ = ⟨92232, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover86 : Covers 44032 ⟨92232, 23977, true⟩ :=
  carry (k := 43520) (n := 512) (s := ⟨91720, 23977, true⟩)
    (t := ⟨92232, 23977, true⟩) cover85 block86 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block87 : run 44032 512 ⟨92232, 23977, true⟩ = ⟨92744, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover87 : Covers 44544 ⟨92744, 23977, true⟩ :=
  carry (k := 44032) (n := 512) (s := ⟨92232, 23977, true⟩)
    (t := ⟨92744, 23977, true⟩) cover86 block87 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block88 : run 44544 512 ⟨92744, 23977, true⟩ = ⟨93256, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover88 : Covers 45056 ⟨93256, 23977, true⟩ :=
  carry (k := 44544) (n := 512) (s := ⟨92744, 23977, true⟩)
    (t := ⟨93256, 23977, true⟩) cover87 block88 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block89 : run 45056 512 ⟨93256, 23977, true⟩ = ⟨93768, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover89 : Covers 45568 ⟨93768, 23977, true⟩ :=
  carry (k := 45056) (n := 512) (s := ⟨93256, 23977, true⟩)
    (t := ⟨93768, 23977, true⟩) cover88 block89 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block90 : run 45568 512 ⟨93768, 23977, true⟩ = ⟨94280, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover90 : Covers 46080 ⟨94280, 23977, true⟩ :=
  carry (k := 45568) (n := 512) (s := ⟨93768, 23977, true⟩)
    (t := ⟨94280, 23977, true⟩) cover89 block90 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91 : run 46080 512 ⟨94280, 23977, true⟩ = ⟨94792, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover91 : Covers 46592 ⟨94792, 23977, true⟩ :=
  carry (k := 46080) (n := 512) (s := ⟨94280, 23977, true⟩)
    (t := ⟨94792, 23977, true⟩) cover90 block91 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block92 : run 46592 512 ⟨94792, 23977, true⟩ = ⟨95304, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover92 : Covers 47104 ⟨95304, 23977, true⟩ :=
  carry (k := 46592) (n := 512) (s := ⟨94792, 23977, true⟩)
    (t := ⟨95304, 23977, true⟩) cover91 block92 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block93 : run 47104 512 ⟨95304, 23977, true⟩ = ⟨95816, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover93 : Covers 47616 ⟨95816, 23977, true⟩ :=
  carry (k := 47104) (n := 512) (s := ⟨95304, 23977, true⟩)
    (t := ⟨95816, 23977, true⟩) cover92 block93 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block94 : run 47616 512 ⟨95816, 23977, true⟩ = ⟨96328, 23977, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover94 : Covers 48128 ⟨96328, 23977, true⟩ :=
  carry (k := 47616) (n := 512) (s := ⟨95816, 23977, true⟩)
    (t := ⟨96328, 23977, true⟩) cover93 block94 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95 : run 48128 512 ⟨96328, 23977, true⟩ = ⟨145104, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover95 : Covers 48640 ⟨145104, 48193, true⟩ :=
  carry (k := 48128) (n := 512) (s := ⟨96328, 23977, true⟩)
    (t := ⟨145104, 48193, true⟩) cover94 block95 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block96 : run 48640 512 ⟨145104, 48193, true⟩ = ⟨145616, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover96 : Covers 49152 ⟨145616, 48193, true⟩ :=
  carry (k := 48640) (n := 512) (s := ⟨145104, 48193, true⟩)
    (t := ⟨145616, 48193, true⟩) cover95 block96 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block97 : run 49152 512 ⟨145616, 48193, true⟩ = ⟨146128, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover97 : Covers 49664 ⟨146128, 48193, true⟩ :=
  carry (k := 49152) (n := 512) (s := ⟨145616, 48193, true⟩)
    (t := ⟨146128, 48193, true⟩) cover96 block97 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block98 : run 49664 512 ⟨146128, 48193, true⟩ = ⟨146640, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover98 : Covers 50176 ⟨146640, 48193, true⟩ :=
  carry (k := 49664) (n := 512) (s := ⟨146128, 48193, true⟩)
    (t := ⟨146640, 48193, true⟩) cover97 block98 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block99 : run 50176 512 ⟨146640, 48193, true⟩ = ⟨147152, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover99 : Covers 50688 ⟨147152, 48193, true⟩ :=
  carry (k := 50176) (n := 512) (s := ⟨146640, 48193, true⟩)
    (t := ⟨147152, 48193, true⟩) cover98 block99 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block100 : run 50688 512 ⟨147152, 48193, true⟩ = ⟨147664, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover100 : Covers 51200 ⟨147664, 48193, true⟩ :=
  carry (k := 50688) (n := 512) (s := ⟨147152, 48193, true⟩)
    (t := ⟨147664, 48193, true⟩) cover99 block100 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block101 : run 51200 512 ⟨147664, 48193, true⟩ = ⟨148176, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover101 : Covers 51712 ⟨148176, 48193, true⟩ :=
  carry (k := 51200) (n := 512) (s := ⟨147664, 48193, true⟩)
    (t := ⟨148176, 48193, true⟩) cover100 block101 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block102 : run 51712 512 ⟨148176, 48193, true⟩ = ⟨148688, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover102 : Covers 52224 ⟨148688, 48193, true⟩ :=
  carry (k := 51712) (n := 512) (s := ⟨148176, 48193, true⟩)
    (t := ⟨148688, 48193, true⟩) cover101 block102 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block103 : run 52224 512 ⟨148688, 48193, true⟩ = ⟨149200, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover103 : Covers 52736 ⟨149200, 48193, true⟩ :=
  carry (k := 52224) (n := 512) (s := ⟨148688, 48193, true⟩)
    (t := ⟨149200, 48193, true⟩) cover102 block103 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block104 : run 52736 512 ⟨149200, 48193, true⟩ = ⟨149712, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover104 : Covers 53248 ⟨149712, 48193, true⟩ :=
  carry (k := 52736) (n := 512) (s := ⟨149200, 48193, true⟩)
    (t := ⟨149712, 48193, true⟩) cover103 block104 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block105 : run 53248 512 ⟨149712, 48193, true⟩ = ⟨150224, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover105 : Covers 53760 ⟨150224, 48193, true⟩ :=
  carry (k := 53248) (n := 512) (s := ⟨149712, 48193, true⟩)
    (t := ⟨150224, 48193, true⟩) cover104 block105 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block106 : run 53760 512 ⟨150224, 48193, true⟩ = ⟨150736, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover106 : Covers 54272 ⟨150736, 48193, true⟩ :=
  carry (k := 53760) (n := 512) (s := ⟨150224, 48193, true⟩)
    (t := ⟨150736, 48193, true⟩) cover105 block106 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block107 : run 54272 512 ⟨150736, 48193, true⟩ = ⟨151248, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover107 : Covers 54784 ⟨151248, 48193, true⟩ :=
  carry (k := 54272) (n := 512) (s := ⟨150736, 48193, true⟩)
    (t := ⟨151248, 48193, true⟩) cover106 block107 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block108 : run 54784 512 ⟨151248, 48193, true⟩ = ⟨151760, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover108 : Covers 55296 ⟨151760, 48193, true⟩ :=
  carry (k := 54784) (n := 512) (s := ⟨151248, 48193, true⟩)
    (t := ⟨151760, 48193, true⟩) cover107 block108 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block109 : run 55296 512 ⟨151760, 48193, true⟩ = ⟨152272, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover109 : Covers 55808 ⟨152272, 48193, true⟩ :=
  carry (k := 55296) (n := 512) (s := ⟨151760, 48193, true⟩)
    (t := ⟨152272, 48193, true⟩) cover108 block109 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block110 : run 55808 512 ⟨152272, 48193, true⟩ = ⟨152784, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover110 : Covers 56320 ⟨152784, 48193, true⟩ :=
  carry (k := 55808) (n := 512) (s := ⟨152272, 48193, true⟩)
    (t := ⟨152784, 48193, true⟩) cover109 block110 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block111 : run 56320 512 ⟨152784, 48193, true⟩ = ⟨153296, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover111 : Covers 56832 ⟨153296, 48193, true⟩ :=
  carry (k := 56320) (n := 512) (s := ⟨152784, 48193, true⟩)
    (t := ⟨153296, 48193, true⟩) cover110 block111 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block112 : run 56832 512 ⟨153296, 48193, true⟩ = ⟨153808, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover112 : Covers 57344 ⟨153808, 48193, true⟩ :=
  carry (k := 56832) (n := 512) (s := ⟨153296, 48193, true⟩)
    (t := ⟨153808, 48193, true⟩) cover111 block112 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block113 : run 57344 512 ⟨153808, 48193, true⟩ = ⟨154320, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover113 : Covers 57856 ⟨154320, 48193, true⟩ :=
  carry (k := 57344) (n := 512) (s := ⟨153808, 48193, true⟩)
    (t := ⟨154320, 48193, true⟩) cover112 block113 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block114 : run 57856 512 ⟨154320, 48193, true⟩ = ⟨154832, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover114 : Covers 58368 ⟨154832, 48193, true⟩ :=
  carry (k := 57856) (n := 512) (s := ⟨154320, 48193, true⟩)
    (t := ⟨154832, 48193, true⟩) cover113 block114 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115 : run 58368 512 ⟨154832, 48193, true⟩ = ⟨155344, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover115 : Covers 58880 ⟨155344, 48193, true⟩ :=
  carry (k := 58368) (n := 512) (s := ⟨154832, 48193, true⟩)
    (t := ⟨155344, 48193, true⟩) cover114 block115 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block116 : run 58880 512 ⟨155344, 48193, true⟩ = ⟨155856, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover116 : Covers 59392 ⟨155856, 48193, true⟩ :=
  carry (k := 58880) (n := 512) (s := ⟨155344, 48193, true⟩)
    (t := ⟨155856, 48193, true⟩) cover115 block116 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block117 : run 59392 512 ⟨155856, 48193, true⟩ = ⟨156368, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover117 : Covers 59904 ⟨156368, 48193, true⟩ :=
  carry (k := 59392) (n := 512) (s := ⟨155856, 48193, true⟩)
    (t := ⟨156368, 48193, true⟩) cover116 block117 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block118 : run 59904 512 ⟨156368, 48193, true⟩ = ⟨156880, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover118 : Covers 60416 ⟨156880, 48193, true⟩ :=
  carry (k := 59904) (n := 512) (s := ⟨156368, 48193, true⟩)
    (t := ⟨156880, 48193, true⟩) cover117 block118 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119 : run 60416 512 ⟨156880, 48193, true⟩ = ⟨157392, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover119 : Covers 60928 ⟨157392, 48193, true⟩ :=
  carry (k := 60416) (n := 512) (s := ⟨156880, 48193, true⟩)
    (t := ⟨157392, 48193, true⟩) cover118 block119 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block120 : run 60928 512 ⟨157392, 48193, true⟩ = ⟨157904, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover120 : Covers 61440 ⟨157904, 48193, true⟩ :=
  carry (k := 60928) (n := 512) (s := ⟨157392, 48193, true⟩)
    (t := ⟨157904, 48193, true⟩) cover119 block120 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block121 : run 61440 512 ⟨157904, 48193, true⟩ = ⟨158416, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover121 : Covers 61952 ⟨158416, 48193, true⟩ :=
  carry (k := 61440) (n := 512) (s := ⟨157904, 48193, true⟩)
    (t := ⟨158416, 48193, true⟩) cover120 block121 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block122 : run 61952 512 ⟨158416, 48193, true⟩ = ⟨158928, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover122 : Covers 62464 ⟨158928, 48193, true⟩ :=
  carry (k := 61952) (n := 512) (s := ⟨158416, 48193, true⟩)
    (t := ⟨158928, 48193, true⟩) cover121 block122 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block123 : run 62464 512 ⟨158928, 48193, true⟩ = ⟨159440, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover123 : Covers 62976 ⟨159440, 48193, true⟩ :=
  carry (k := 62464) (n := 512) (s := ⟨158928, 48193, true⟩)
    (t := ⟨159440, 48193, true⟩) cover122 block123 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block124 : run 62976 512 ⟨159440, 48193, true⟩ = ⟨159952, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover124 : Covers 63488 ⟨159952, 48193, true⟩ :=
  carry (k := 62976) (n := 512) (s := ⟨159440, 48193, true⟩)
    (t := ⟨159952, 48193, true⟩) cover123 block124 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125 : run 63488 512 ⟨159952, 48193, true⟩ = ⟨160464, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover125 : Covers 64000 ⟨160464, 48193, true⟩ :=
  carry (k := 63488) (n := 512) (s := ⟨159952, 48193, true⟩)
    (t := ⟨160464, 48193, true⟩) cover124 block125 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block126 : run 64000 512 ⟨160464, 48193, true⟩ = ⟨160976, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover126 : Covers 64512 ⟨160976, 48193, true⟩ :=
  carry (k := 64000) (n := 512) (s := ⟨160464, 48193, true⟩)
    (t := ⟨160976, 48193, true⟩) cover125 block126 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block127 : run 64512 512 ⟨160976, 48193, true⟩ = ⟨161488, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover127 : Covers 65024 ⟨161488, 48193, true⟩ :=
  carry (k := 64512) (n := 512) (s := ⟨160976, 48193, true⟩)
    (t := ⟨161488, 48193, true⟩) cover126 block127 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block128 : run 65024 512 ⟨161488, 48193, true⟩ = ⟨162000, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover128 : Covers 65536 ⟨162000, 48193, true⟩ :=
  carry (k := 65024) (n := 512) (s := ⟨161488, 48193, true⟩)
    (t := ⟨162000, 48193, true⟩) cover127 block128 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block129 : run 65536 512 ⟨162000, 48193, true⟩ = ⟨162512, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover129 : Covers 66048 ⟨162512, 48193, true⟩ :=
  carry (k := 65536) (n := 512) (s := ⟨162000, 48193, true⟩)
    (t := ⟨162512, 48193, true⟩) cover128 block129 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block130 : run 66048 512 ⟨162512, 48193, true⟩ = ⟨163024, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover130 : Covers 66560 ⟨163024, 48193, true⟩ :=
  carry (k := 66048) (n := 512) (s := ⟨162512, 48193, true⟩)
    (t := ⟨163024, 48193, true⟩) cover129 block130 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block131 : run 66560 512 ⟨163024, 48193, true⟩ = ⟨163536, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover131 : Covers 67072 ⟨163536, 48193, true⟩ :=
  carry (k := 66560) (n := 512) (s := ⟨163024, 48193, true⟩)
    (t := ⟨163536, 48193, true⟩) cover130 block131 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block132 : run 67072 512 ⟨163536, 48193, true⟩ = ⟨164048, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover132 : Covers 67584 ⟨164048, 48193, true⟩ :=
  carry (k := 67072) (n := 512) (s := ⟨163536, 48193, true⟩)
    (t := ⟨164048, 48193, true⟩) cover131 block132 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133 : run 67584 512 ⟨164048, 48193, true⟩ = ⟨164560, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover133 : Covers 68096 ⟨164560, 48193, true⟩ :=
  carry (k := 67584) (n := 512) (s := ⟨164048, 48193, true⟩)
    (t := ⟨164560, 48193, true⟩) cover132 block133 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block134 : run 68096 512 ⟨164560, 48193, true⟩ = ⟨165072, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover134 : Covers 68608 ⟨165072, 48193, true⟩ :=
  carry (k := 68096) (n := 512) (s := ⟨164560, 48193, true⟩)
    (t := ⟨165072, 48193, true⟩) cover133 block134 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block135 : run 68608 512 ⟨165072, 48193, true⟩ = ⟨165584, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover135 : Covers 69120 ⟨165584, 48193, true⟩ :=
  carry (k := 68608) (n := 512) (s := ⟨165072, 48193, true⟩)
    (t := ⟨165584, 48193, true⟩) cover134 block135 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block136 : run 69120 512 ⟨165584, 48193, true⟩ = ⟨166096, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover136 : Covers 69632 ⟨166096, 48193, true⟩ :=
  carry (k := 69120) (n := 512) (s := ⟨165584, 48193, true⟩)
    (t := ⟨166096, 48193, true⟩) cover135 block136 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block137 : run 69632 512 ⟨166096, 48193, true⟩ = ⟨166608, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover137 : Covers 70144 ⟨166608, 48193, true⟩ :=
  carry (k := 69632) (n := 512) (s := ⟨166096, 48193, true⟩)
    (t := ⟨166608, 48193, true⟩) cover136 block137 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block138 : run 70144 512 ⟨166608, 48193, true⟩ = ⟨167120, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover138 : Covers 70656 ⟨167120, 48193, true⟩ :=
  carry (k := 70144) (n := 512) (s := ⟨166608, 48193, true⟩)
    (t := ⟨167120, 48193, true⟩) cover137 block138 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block139 : run 70656 512 ⟨167120, 48193, true⟩ = ⟨167632, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover139 : Covers 71168 ⟨167632, 48193, true⟩ :=
  carry (k := 70656) (n := 512) (s := ⟨167120, 48193, true⟩)
    (t := ⟨167632, 48193, true⟩) cover138 block139 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block140 : run 71168 512 ⟨167632, 48193, true⟩ = ⟨168144, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover140 : Covers 71680 ⟨168144, 48193, true⟩ :=
  carry (k := 71168) (n := 512) (s := ⟨167632, 48193, true⟩)
    (t := ⟨168144, 48193, true⟩) cover139 block140 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block141 : run 71680 512 ⟨168144, 48193, true⟩ = ⟨168656, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover141 : Covers 72192 ⟨168656, 48193, true⟩ :=
  carry (k := 71680) (n := 512) (s := ⟨168144, 48193, true⟩)
    (t := ⟨168656, 48193, true⟩) cover140 block141 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block142 : run 72192 512 ⟨168656, 48193, true⟩ = ⟨169168, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover142 : Covers 72704 ⟨169168, 48193, true⟩ :=
  carry (k := 72192) (n := 512) (s := ⟨168656, 48193, true⟩)
    (t := ⟨169168, 48193, true⟩) cover141 block142 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block143 : run 72704 512 ⟨169168, 48193, true⟩ = ⟨169680, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover143 : Covers 73216 ⟨169680, 48193, true⟩ :=
  carry (k := 72704) (n := 512) (s := ⟨169168, 48193, true⟩)
    (t := ⟨169680, 48193, true⟩) cover142 block143 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block144 : run 73216 512 ⟨169680, 48193, true⟩ = ⟨170192, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover144 : Covers 73728 ⟨170192, 48193, true⟩ :=
  carry (k := 73216) (n := 512) (s := ⟨169680, 48193, true⟩)
    (t := ⟨170192, 48193, true⟩) cover143 block144 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block145 : run 73728 512 ⟨170192, 48193, true⟩ = ⟨170704, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover145 : Covers 74240 ⟨170704, 48193, true⟩ :=
  carry (k := 73728) (n := 512) (s := ⟨170192, 48193, true⟩)
    (t := ⟨170704, 48193, true⟩) cover144 block145 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block146 : run 74240 512 ⟨170704, 48193, true⟩ = ⟨171216, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover146 : Covers 74752 ⟨171216, 48193, true⟩ :=
  carry (k := 74240) (n := 512) (s := ⟨170704, 48193, true⟩)
    (t := ⟨171216, 48193, true⟩) cover145 block146 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block147 : run 74752 512 ⟨171216, 48193, true⟩ = ⟨171728, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover147 : Covers 75264 ⟨171728, 48193, true⟩ :=
  carry (k := 74752) (n := 512) (s := ⟨171216, 48193, true⟩)
    (t := ⟨171728, 48193, true⟩) cover146 block147 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block148 : run 75264 512 ⟨171728, 48193, true⟩ = ⟨172240, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover148 : Covers 75776 ⟨172240, 48193, true⟩ :=
  carry (k := 75264) (n := 512) (s := ⟨171728, 48193, true⟩)
    (t := ⟨172240, 48193, true⟩) cover147 block148 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block149 : run 75776 512 ⟨172240, 48193, true⟩ = ⟨172752, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover149 : Covers 76288 ⟨172752, 48193, true⟩ :=
  carry (k := 75776) (n := 512) (s := ⟨172240, 48193, true⟩)
    (t := ⟨172752, 48193, true⟩) cover148 block149 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block150 : run 76288 512 ⟨172752, 48193, true⟩ = ⟨173264, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover150 : Covers 76800 ⟨173264, 48193, true⟩ :=
  carry (k := 76288) (n := 512) (s := ⟨172752, 48193, true⟩)
    (t := ⟨173264, 48193, true⟩) cover149 block150 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block151 : run 76800 512 ⟨173264, 48193, true⟩ = ⟨173776, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover151 : Covers 77312 ⟨173776, 48193, true⟩ :=
  carry (k := 76800) (n := 512) (s := ⟨173264, 48193, true⟩)
    (t := ⟨173776, 48193, true⟩) cover150 block151 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block152 : run 77312 512 ⟨173776, 48193, true⟩ = ⟨174288, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover152 : Covers 77824 ⟨174288, 48193, true⟩ :=
  carry (k := 77312) (n := 512) (s := ⟨173776, 48193, true⟩)
    (t := ⟨174288, 48193, true⟩) cover151 block152 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block153 : run 77824 512 ⟨174288, 48193, true⟩ = ⟨174800, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover153 : Covers 78336 ⟨174800, 48193, true⟩ :=
  carry (k := 77824) (n := 512) (s := ⟨174288, 48193, true⟩)
    (t := ⟨174800, 48193, true⟩) cover152 block153 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block154 : run 78336 512 ⟨174800, 48193, true⟩ = ⟨175312, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover154 : Covers 78848 ⟨175312, 48193, true⟩ :=
  carry (k := 78336) (n := 512) (s := ⟨174800, 48193, true⟩)
    (t := ⟨175312, 48193, true⟩) cover153 block154 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155 : run 78848 512 ⟨175312, 48193, true⟩ = ⟨175824, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover155 : Covers 79360 ⟨175824, 48193, true⟩ :=
  carry (k := 78848) (n := 512) (s := ⟨175312, 48193, true⟩)
    (t := ⟨175824, 48193, true⟩) cover154 block155 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block156 : run 79360 512 ⟨175824, 48193, true⟩ = ⟨176336, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover156 : Covers 79872 ⟨176336, 48193, true⟩ :=
  carry (k := 79360) (n := 512) (s := ⟨175824, 48193, true⟩)
    (t := ⟨176336, 48193, true⟩) cover155 block156 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block157 : run 79872 512 ⟨176336, 48193, true⟩ = ⟨176848, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover157 : Covers 80384 ⟨176848, 48193, true⟩ :=
  carry (k := 79872) (n := 512) (s := ⟨176336, 48193, true⟩)
    (t := ⟨176848, 48193, true⟩) cover156 block157 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block158 : run 80384 512 ⟨176848, 48193, true⟩ = ⟨177360, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover158 : Covers 80896 ⟨177360, 48193, true⟩ :=
  carry (k := 80384) (n := 512) (s := ⟨176848, 48193, true⟩)
    (t := ⟨177360, 48193, true⟩) cover157 block158 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block159 : run 80896 512 ⟨177360, 48193, true⟩ = ⟨177872, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover159 : Covers 81408 ⟨177872, 48193, true⟩ :=
  carry (k := 80896) (n := 512) (s := ⟨177360, 48193, true⟩)
    (t := ⟨177872, 48193, true⟩) cover158 block159 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block160 : run 81408 512 ⟨177872, 48193, true⟩ = ⟨178384, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover160 : Covers 81920 ⟨178384, 48193, true⟩ :=
  carry (k := 81408) (n := 512) (s := ⟨177872, 48193, true⟩)
    (t := ⟨178384, 48193, true⟩) cover159 block160 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161 : run 81920 512 ⟨178384, 48193, true⟩ = ⟨178896, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover161 : Covers 82432 ⟨178896, 48193, true⟩ :=
  carry (k := 81920) (n := 512) (s := ⟨178384, 48193, true⟩)
    (t := ⟨178896, 48193, true⟩) cover160 block161 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block162 : run 82432 512 ⟨178896, 48193, true⟩ = ⟨179408, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover162 : Covers 82944 ⟨179408, 48193, true⟩ :=
  carry (k := 82432) (n := 512) (s := ⟨178896, 48193, true⟩)
    (t := ⟨179408, 48193, true⟩) cover161 block162 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block163 : run 82944 512 ⟨179408, 48193, true⟩ = ⟨179920, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover163 : Covers 83456 ⟨179920, 48193, true⟩ :=
  carry (k := 82944) (n := 512) (s := ⟨179408, 48193, true⟩)
    (t := ⟨179920, 48193, true⟩) cover162 block163 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block164 : run 83456 512 ⟨179920, 48193, true⟩ = ⟨180432, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover164 : Covers 83968 ⟨180432, 48193, true⟩ :=
  carry (k := 83456) (n := 512) (s := ⟨179920, 48193, true⟩)
    (t := ⟨180432, 48193, true⟩) cover163 block164 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block165 : run 83968 512 ⟨180432, 48193, true⟩ = ⟨180944, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover165 : Covers 84480 ⟨180944, 48193, true⟩ :=
  carry (k := 83968) (n := 512) (s := ⟨180432, 48193, true⟩)
    (t := ⟨180944, 48193, true⟩) cover164 block165 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block166 : run 84480 512 ⟨180944, 48193, true⟩ = ⟨181456, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover166 : Covers 84992 ⟨181456, 48193, true⟩ :=
  carry (k := 84480) (n := 512) (s := ⟨180944, 48193, true⟩)
    (t := ⟨181456, 48193, true⟩) cover165 block166 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block167 : run 84992 512 ⟨181456, 48193, true⟩ = ⟨181968, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover167 : Covers 85504 ⟨181968, 48193, true⟩ :=
  carry (k := 84992) (n := 512) (s := ⟨181456, 48193, true⟩)
    (t := ⟨181968, 48193, true⟩) cover166 block167 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block168 : run 85504 512 ⟨181968, 48193, true⟩ = ⟨182480, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover168 : Covers 86016 ⟨182480, 48193, true⟩ :=
  carry (k := 85504) (n := 512) (s := ⟨181968, 48193, true⟩)
    (t := ⟨182480, 48193, true⟩) cover167 block168 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block169 : run 86016 512 ⟨182480, 48193, true⟩ = ⟨182992, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover169 : Covers 86528 ⟨182992, 48193, true⟩ :=
  carry (k := 86016) (n := 512) (s := ⟨182480, 48193, true⟩)
    (t := ⟨182992, 48193, true⟩) cover168 block169 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block170 : run 86528 512 ⟨182992, 48193, true⟩ = ⟨183504, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover170 : Covers 87040 ⟨183504, 48193, true⟩ :=
  carry (k := 86528) (n := 512) (s := ⟨182992, 48193, true⟩)
    (t := ⟨183504, 48193, true⟩) cover169 block170 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block171 : run 87040 512 ⟨183504, 48193, true⟩ = ⟨184016, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover171 : Covers 87552 ⟨184016, 48193, true⟩ :=
  carry (k := 87040) (n := 512) (s := ⟨183504, 48193, true⟩)
    (t := ⟨184016, 48193, true⟩) cover170 block171 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block172 : run 87552 512 ⟨184016, 48193, true⟩ = ⟨184528, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover172 : Covers 88064 ⟨184528, 48193, true⟩ :=
  carry (k := 87552) (n := 512) (s := ⟨184016, 48193, true⟩)
    (t := ⟨184528, 48193, true⟩) cover171 block172 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block173 : run 88064 512 ⟨184528, 48193, true⟩ = ⟨185040, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover173 : Covers 88576 ⟨185040, 48193, true⟩ :=
  carry (k := 88064) (n := 512) (s := ⟨184528, 48193, true⟩)
    (t := ⟨185040, 48193, true⟩) cover172 block173 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block174 : run 88576 512 ⟨185040, 48193, true⟩ = ⟨185552, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover174 : Covers 89088 ⟨185552, 48193, true⟩ :=
  carry (k := 88576) (n := 512) (s := ⟨185040, 48193, true⟩)
    (t := ⟨185552, 48193, true⟩) cover173 block174 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block175 : run 89088 512 ⟨185552, 48193, true⟩ = ⟨186064, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover175 : Covers 89600 ⟨186064, 48193, true⟩ :=
  carry (k := 89088) (n := 512) (s := ⟨185552, 48193, true⟩)
    (t := ⟨186064, 48193, true⟩) cover174 block175 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block176 : run 89600 512 ⟨186064, 48193, true⟩ = ⟨186576, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover176 : Covers 90112 ⟨186576, 48193, true⟩ :=
  carry (k := 89600) (n := 512) (s := ⟨186064, 48193, true⟩)
    (t := ⟨186576, 48193, true⟩) cover175 block176 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block177 : run 90112 512 ⟨186576, 48193, true⟩ = ⟨187088, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover177 : Covers 90624 ⟨187088, 48193, true⟩ :=
  carry (k := 90112) (n := 512) (s := ⟨186576, 48193, true⟩)
    (t := ⟨187088, 48193, true⟩) cover176 block177 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block178 : run 90624 512 ⟨187088, 48193, true⟩ = ⟨187600, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover178 : Covers 91136 ⟨187600, 48193, true⟩ :=
  carry (k := 90624) (n := 512) (s := ⟨187088, 48193, true⟩)
    (t := ⟨187600, 48193, true⟩) cover177 block178 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block179 : run 91136 512 ⟨187600, 48193, true⟩ = ⟨188112, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover179 : Covers 91648 ⟨188112, 48193, true⟩ :=
  carry (k := 91136) (n := 512) (s := ⟨187600, 48193, true⟩)
    (t := ⟨188112, 48193, true⟩) cover178 block179 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block180 : run 91648 512 ⟨188112, 48193, true⟩ = ⟨188624, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover180 : Covers 92160 ⟨188624, 48193, true⟩ :=
  carry (k := 91648) (n := 512) (s := ⟨188112, 48193, true⟩)
    (t := ⟨188624, 48193, true⟩) cover179 block180 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block181 : run 92160 512 ⟨188624, 48193, true⟩ = ⟨189136, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover181 : Covers 92672 ⟨189136, 48193, true⟩ :=
  carry (k := 92160) (n := 512) (s := ⟨188624, 48193, true⟩)
    (t := ⟨189136, 48193, true⟩) cover180 block181 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block182 : run 92672 512 ⟨189136, 48193, true⟩ = ⟨189648, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover182 : Covers 93184 ⟨189648, 48193, true⟩ :=
  carry (k := 92672) (n := 512) (s := ⟨189136, 48193, true⟩)
    (t := ⟨189648, 48193, true⟩) cover181 block182 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block183 : run 93184 512 ⟨189648, 48193, true⟩ = ⟨190160, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover183 : Covers 93696 ⟨190160, 48193, true⟩ :=
  carry (k := 93184) (n := 512) (s := ⟨189648, 48193, true⟩)
    (t := ⟨190160, 48193, true⟩) cover182 block183 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block184 : run 93696 512 ⟨190160, 48193, true⟩ = ⟨190672, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover184 : Covers 94208 ⟨190672, 48193, true⟩ :=
  carry (k := 93696) (n := 512) (s := ⟨190160, 48193, true⟩)
    (t := ⟨190672, 48193, true⟩) cover183 block184 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185 : run 94208 512 ⟨190672, 48193, true⟩ = ⟨191184, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover185 : Covers 94720 ⟨191184, 48193, true⟩ :=
  carry (k := 94208) (n := 512) (s := ⟨190672, 48193, true⟩)
    (t := ⟨191184, 48193, true⟩) cover184 block185 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block186 : run 94720 512 ⟨191184, 48193, true⟩ = ⟨191696, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover186 : Covers 95232 ⟨191696, 48193, true⟩ :=
  carry (k := 94720) (n := 512) (s := ⟨191184, 48193, true⟩)
    (t := ⟨191696, 48193, true⟩) cover185 block186 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block187 : run 95232 512 ⟨191696, 48193, true⟩ = ⟨192208, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover187 : Covers 95744 ⟨192208, 48193, true⟩ :=
  carry (k := 95232) (n := 512) (s := ⟨191696, 48193, true⟩)
    (t := ⟨192208, 48193, true⟩) cover186 block187 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block188 : run 95744 512 ⟨192208, 48193, true⟩ = ⟨192720, 48193, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover188 : Covers 96256 ⟨192720, 48193, true⟩ :=
  carry (k := 95744) (n := 512) (s := ⟨192208, 48193, true⟩)
    (t := ⟨192720, 48193, true⟩) cover187 block188 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block189 : run 96256 512 ⟨192720, 48193, true⟩ = ⟨290054, 96457, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover189 : Covers 96768 ⟨290054, 96457, true⟩ :=
  carry (k := 96256) (n := 512) (s := ⟨192720, 48193, true⟩)
    (t := ⟨290054, 96457, true⟩) cover188 block189 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block190 : run 96768 512 ⟨290054, 96457, true⟩ = ⟨291826, 96457, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover190 : Covers 97280 ⟨291826, 96457, true⟩ :=
  carry (k := 96768) (n := 512) (s := ⟨290054, 96457, true⟩)
    (t := ⟨291826, 96457, true⟩) cover189 block190 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block191 : run 97280 512 ⟨291826, 96457, true⟩ = ⟨292608, 96457, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover191 : Covers 97792 ⟨292608, 96457, true⟩ :=
  carry (k := 97280) (n := 512) (s := ⟨291826, 96457, true⟩)
    (t := ⟨292608, 96457, true⟩) cover190 block191 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block192 : run 97792 512 ⟨292608, 96457, true⟩ = ⟨293120, 96457, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover192 : Covers 98304 ⟨293120, 96457, true⟩ :=
  carry (k := 97792) (n := 512) (s := ⟨292608, 96457, true⟩)
    (t := ⟨293120, 96457, true⟩) cover191 block192 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block193 : run 98304 512 ⟨293120, 96457, true⟩ = ⟨293632, 96457, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover193 : Covers 98816 ⟨293632, 96457, true⟩ :=
  carry (k := 98304) (n := 512) (s := ⟨293120, 96457, true⟩)
    (t := ⟨293632, 96457, true⟩) cover192 block193 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block194 : run 98816 512 ⟨293632, 96457, true⟩ = ⟨294144, 96457, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover194 : Covers 99328 ⟨294144, 96457, true⟩ :=
  carry (k := 98816) (n := 512) (s := ⟨293632, 96457, true⟩)
    (t := ⟨294144, 96457, true⟩) cover193 block194 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block195 : run 99328 512 ⟨294144, 96457, true⟩ = ⟨294656, 96457, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover195 : Covers 99840 ⟨294656, 96457, true⟩ :=
  carry (k := 99328) (n := 512) (s := ⟨294144, 96457, true⟩)
    (t := ⟨294656, 96457, true⟩) cover194 block195 rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block196 : run 99840 160 ⟨294656, 96457, true⟩ = ⟨294816, 96457, true⟩ := by decide
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cover196 : Covers 100000 ⟨294816, 96457, true⟩ :=
  carry (k := 99840) (n := 160) (s := ⟨294656, 96457, true⟩)
    (t := ⟨294816, 96457, true⟩) cover195 block196 rfl

theorem finite : OMA.R_oeis_a213537_R1_H2_R1.H1 := by
  intro v hv hrecord
  obtain ⟨k, hk, hr⟩ := hrecord
  obtain ⟨_, hhigh, hall⟩ := cover196
  have hex : ∃ j : ℕ, j < 100000 ∧ d j = 96457 := hhigh.resolve_left (by decide)
  obtain ⟨j, hj, hd⟩ := hex
  have hlo : k < 100000 := by
    by_contra! h
    have hc := hr j (by omega)
    omega
  exact hk ▸ hall k hlo (fun i hi => by rw [hk]; exact hr i hi)

end A213537PlusFourCertificate

theorem OMA.solution : OMA.R_oeis_a213537_R1_H2_R1.H1 := A213537PlusFourCertificate.finite
