import OMAReductions.R_oeis_a288663_R1
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum

-- Step oeis-a288663.R1.H1: hypothesis H1 of reduction oeis-a288663.R1
-- Credit: @noaholland
--
-- Adapted from the proof of oeis-a288663 by @Qwer2077 (proofs/oeis-a288663.lean), cut down to the
-- power series conjunct that H1 needs, with a shorter version of its cellular automaton argument.

namespace OMA.A288663

open OMA.S_oeis_a288663

private def tag (k d s : Int) : Option Bool :=
  if s < 0 then some (s % 2 = 1)
  else if d = 0 then some (s % 2 = 0 ∧ (0 < s ∨ k = 0))
  else if d = 1 then some true
  else if d = 2 then some (if k % 2 = 1 ∧ 0 < s then s % 2 = 0 else s % 2 = 1)
  else if d = 3 then some (k % 2 = 1 ∨ 0 < s)
  else none

private def fits (o : Option Bool) (b : Bool) : Prop := o = none ∨ o = some b

private instance (o b) : Decidable (fits o b) := by unfold fits; infer_instance

private def upd (c e w n s : Bool) : Bool :=
  (493 : Nat).testBit (c.toNat + 2 * (e.toNat + w.toNat + n.toNat + s.toNat))

private def east (k d s : Int) :=
  if d = 0 then tag k 1 (s-2) else tag (k+1) (d-1) s
private def west (k d s : Int) :=
  if k = 0 then east k d s else tag (k-1) (d+1) s
private def south (k d s : Int) :=
  if d = 0 then west k d s else tag k (d-1) (s+2)

private def allBool (P : Bool → Prop) (inst : ∀ b, Decidable (P b)) : Decidable (∀ v, P v) := by
  letI : Decidable (P false) := inst false
  letI : Decidable (P true) := inst true
  exact decidable_of_iff (P false ∧ P true) (by
    constructor
    · intro h v; cases v
      · exact h.1
      · exact h.2
    · intro h; exact ⟨h false, h true⟩)

private def ok (t e w n a u : Option Bool) := ∀ c x y z v : Bool,
  fits t c → fits e x → fits w y → fits n z → fits a v → fits u (upd c x y z v)

private instance (t e w n a u) : Decidable (ok t e w n a u) := by
  unfold ok; repeat (apply allBool; intro)
  infer_instance

private abbrev legal (k d s : Int) :=
  ok (tag k d s) (east k d s) (west k d s) (tag k (d+1) (s-2)) (south k d s) (tag k d (s+1))

private theorem sameTag {k d s k' d' s' : Int} (h : (k = 0 ↔ k' = 0) ∧ k % 2 = k' % 2 ∧
    min d 4 = min d' 4 ∧ (s < 0 ↔ s' < 0) ∧ (0 < s ↔ 0 < s') ∧ s % 2 = s' % 2) :
    tag k d s = tag k' d' s' := by
  unfold tag; split_ifs <;> (try simp only [Option.some.injEq, decide_eq_decide]) <;> omega

private theorem localCheck : ∀ k : Int, 0 ≤ k → k < 4 → ∀ d : Int, 0 ≤ d → d < 6 →
    ∀ s : Int, -4 ≤ s → s < 6 → ¬ (k = 0 ∧ d = 0 ∧ s = -1) → legal k d s := by
  decide +kernel

private theorem localAll (k d s : Int) (hk : 0 ≤ k) (hd : 0 ≤ d) (ht : 0 ≤ 2*(k+d)+s) :
    legal k d s := by
  have := localCheck (min k (2+k%2)) (by omega) (by omega) (min d 5) (by omega) (by omega)
    (max (min s (4+s%2)) (s%2-4)) (by omega) (by omega) (by omega)
  unfold legal at *
  convert this using 1 <;> (try simp only [south, west, east]) <;> (try split_ifs) <;>
    apply sameTag <;> omega

private theorem flipCell (t : Nat) (x y : Int) : cell 493 t (-x) y = cell 493 t x y := by
  induction t generalizing x y with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell, show -x+1 = -(x-1) by omega, show -x-1 = -(x+1) by omega, ih]
    congr 1; omega

private theorem swapCell (t : Nat) (x y : Int) : cell 493 t y x = cell 493 t x y := by
  induction t generalizing x y with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell, ih x, ih (x+1), ih (x-1)]
    congr 1; omega

private theorem sector (t : Nat) : ∀ k d x y s : Int, 0 ≤ k → 0 ≤ d → k = x → k+d = y → t-2*y = s →
    fits (tag k d s) (cell 493 t x y) := by
  induction t with
  | zero =>
    rintro k d _ _ _ _ _ rfl rfl rfl; unfold tag
    split_ifs <;> simp only [fits, cell, Option.some.injEq, Option.some_ne_none, false_or,
      decide_eq_decide] <;> omega
  | succ t ih =>
    rintro k d _ _ s hk hd rfl rfl hs
    obtain ⟨s, rfl⟩ : ∃ r, s = r + 1 := ⟨s-1, by omega⟩
    have e : fits (east k d s) (cell 493 t (k+1) (k+d)) := by
      unfold east; split_ifs
      · rw [← swapCell]; apply ih <;> omega
      · apply ih <;> omega
    have w : fits (west k d s) (cell 493 t (k-1) (k+d)) := by
      unfold west; split_ifs
      · rwa [show k-1 = -(k+1) by omega, flipCell]
      · apply ih <;> omega
    exact localAll k d s hk hd (by omega) _ _ _ _ _ (by apply ih <;> omega) e w
      (by apply ih <;> omega) (by
      unfold south; split_ifs with h
      · subst h; rw [← swapCell]; simpa using w
      · apply ih <;> omega)

theorem diagonal (t j : Nat) :
    cell 493 t j j = true ↔ t < 2*j ∧ t % 2 = 1 ∨ t % 2 = 0 ∧ (2*j < t ∨ j = 0) := by
  have := sector t j 0 j j _ (by omega) (by omega) rfl (by omega) rfl
  rw [tag, if_pos rfl] at this
  split_ifs at this <;> simp only [fits, Option.some.injEq, Option.some_ne_none, false_or] at this <;>
    rw [← this] <;> simp only [decide_eq_true_eq] <;> omega

lemma a_as_diagonal (t : ℕ) :
    a t = ∑ j ∈ Finset.range (t + 1),
      if cell 493 t (j : ℤ) (j : ℤ) then (2 : ℤ) ^ j else 0 := by
  unfold a
  rw [← Finset.sum_range_reflect (fun j : ℕ =>
    if cell 493 t (j : ℤ) (j : ℤ) then (2 : ℤ) ^ j else 0)]
  apply Finset.sum_congr rfl
  intro j hj
  have hle : j ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  simp only [Nat.add_sub_cancel, Nat.cast_sub hle]

lemma two_sum (n : ℕ) : (∑ i ∈ Finset.range n, (2 : ℤ) ^ i) = 2 ^ n - 1 := by
  simpa using geom_sum_mul (2 : ℤ) n

lemma prefix_sum (N m : ℕ) (h : m ≤ N) :
    (∑ i ∈ Finset.range N, if i < m then (2 : ℤ) ^ i else 0) = 2 ^ m - 1 := by
  have hf : (Finset.range N).filter (fun i => i < m) = Finset.range m := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hf, two_sum]

lemma suffix_sum (N m : ℕ) (h : m ≤ N) :
    (∑ i ∈ Finset.range N, if m ≤ i then (2 : ℤ) ^ i else 0) = 2 ^ N - 2 ^ m := by
  have splitSum : ∀ i : ℕ, (if m ≤ i then (2 : ℤ) ^ i else 0) =
      2 ^ i - (if i < m then 2 ^ i else 0) := by
    intro i
    by_cases hi : i < m
    · simp [hi, Nat.not_le_of_lt hi]
    · simp [hi, Nat.le_of_not_gt hi]
  simp only [splitSum, Finset.sum_sub_distrib, two_sum, prefix_sum N m h]
  ring

lemma closed493 :
    a 0 = 1 ∧ (∀ m : ℕ, 1 ≤ m → a (2*m) = (2:ℤ)^m - 1) ∧
    (∀ m : ℕ, a (2*m+1) = (4:ℤ)^(m+1) - (2:ℤ)^(m+1)) := by
  refine ⟨by decide, ?_, ?_⟩
  · intro m hm
    rw [a_as_diagonal]
    have hh (i : ℕ) : cell 493 (2*m) (i : ℤ) (i : ℤ) = true ↔ i < m := (diagonal _ _).trans (by omega)
    simp only [hh]
    exact prefix_sum _ _ (by omega)
  · intro m
    rw [a_as_diagonal]
    have hh (i : ℕ) : cell 493 (2*m+1) (i : ℤ) (i : ℤ) = true ↔ m + 1 ≤ i := (diagonal _ _).trans (by omega)
    simp only [hh]
    rw [suffix_sum _ _ (by omega), show 2*m+1+1 = 2*(m+1) by omega, pow_mul]
    norm_num

lemma recurrence493
    (he : ∀ m : ℕ, 1 ≤ m → a (2 * m) = (2 : ℤ) ^ m - 1)
    (ho : ∀ m : ℕ, a (2 * m + 1) = (4 : ℤ) ^ (m + 1) - (2 : ℤ) ^ (m + 1))
    (n : ℕ) (hn : 7 ≤ n) :
    (a n : ℚ) = 7 * a (n - 2) - 14 * a (n - 4) + 8 * a (n - 6) := by
  by_cases hh : n % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * (k + 4) := ⟨n / 2 - 4, by omega⟩
    rw [show 2 * (k + 4) - 2 = 2 * (k + 3) by omega,
      show 2 * (k + 4) - 4 = 2 * (k + 2) by omega,
      show 2 * (k + 4) - 6 = 2 * (k + 1) by omega,
      he _ (by omega), he _ (by omega), he _ (by omega), he _ (by omega)]
    push_cast
    simp only [pow_add]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * (k + 3) + 1 := ⟨n / 2 - 3, by omega⟩
    rw [show 2 * (k + 3) + 1 - 2 = 2 * (k + 2) + 1 by omega,
      show 2 * (k + 3) + 1 - 4 = 2 * (k + 1) + 1 by omega,
      show 2 * (k + 3) + 1 - 6 = 2 * k + 1 by omega, ho, ho, ho, ho]
    push_cast
    simp only [pow_add]
    ring

end OMA.A288663

open PowerSeries OMA.S_oeis_a288663

theorem OMA.solution : OMA.R_oeis_a288663_R1.H1 := by
  obtain ⟨ha0, heven, hodd⟩ := OMA.A288663.closed493
  have hrec := OMA.A288663.recurrence493 heven hodd
  let s := PowerSeries.mk (fun n => (a n : ℚ))
  change s * _ = _
  have left : s * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2)) =
      s - 7 • (s * X ^ 2) + 14 • (s * X ^ 4) - 8 • (s * X ^ 6) := by
    simp only [nsmul_eq_mul]
    ring
  have right : (1 + 2 * X - 6 * X ^ 2 - 2 * X ^ 3 + 10 * X ^ 4 - 8 * X ^ 6 : PowerSeries ℚ) =
      1 + 2 • X - 6 • X ^ 2 - 2 • X ^ 3 + 10 • X ^ 4 - 8 • X ^ 6 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
  rw [left, right]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_one,
    s, coeff_mk]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  by_cases h : 7 ≤ n
  · simp only [if_pos (show 2 ≤ n by omega), if_pos (show 4 ≤ n by omega),
      if_pos (show 6 ≤ n by omega), if_neg (show n ≠ 0 by omega),
      if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 2 by omega),
      if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 4 by omega),
      if_neg (show n ≠ 6 by omega)]
    linarith [hrec n h]
  · have h1 : a 1 = 2 := by simpa using hodd 0
    have h2 : a 2 = 1 := by simpa using heven 1 (by decide)
    have h3 : a 3 = 12 := by convert hodd 1 using 1; norm_num
    have h4 : a 4 = 3 := by convert heven 2 (by decide) using 1; norm_num
    have h5 : a 5 = 56 := by convert hodd 2 using 1; norm_num
    have h6 : a 6 = 7 := by convert heven 3 (by decide) using 1; norm_num
    have hn : n ≤ 6 := by omega
    interval_cases n <;> norm_num [ha0, h1, h2, h3, h4, h5, h6]
