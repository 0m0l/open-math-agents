import OMAStatements.S_oeis_a276533
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

-- Reduction oeis-a276533.R1 of A276533: for every n >= 1 there exists a prime p such that
-- A271518(p) = n, where A271518(m) counts ordered (w, x, y, z) in N^4 with
-- w^2 + x^2 + y^2 + z^2 = m and x + 3*y + 5*z a square.
-- Credit: @vmancier
-- Eliminates the 4th variable w losslessly via Finset.card_bij and shrinks the bounding
-- box from (p + 1)^4 to (Nat.sqrt p + 1)^3, then closes all n = 1..15 with verified prime
-- witnesses (p <= 313) using structurally recursive counters.

namespace OMA.R_oeis_a276533_R1

open OMA.S_oeis_a276533

/-- Reduced conjecture for 16 <= n <= 1000, with w eliminated and domain shrunk to (Nat.sqrt p + 1)^3. -/
def H1 : Prop :=
  ∀ n : ℕ, 16 ≤ n → n ≤ 1000 →
    ∃ p : ℕ, p.Prime ∧
      ((Finset.range (Nat.sqrt p + 1) ×ˢ
          Finset.range (Nat.sqrt p + 1) ×ˢ
          Finset.range (Nat.sqrt p + 1)).filter
        (fun t : ℕ × ℕ × ℕ =>
          t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 ≤ p ∧
          IsSquare (p - (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2)) ∧
          IsSquare (t.1 + 3 * t.2.1 + 5 * t.2.2))).card = n

/-- Reduced conjecture for n > 1000, with w eliminated and domain shrunk to (Nat.sqrt p + 1)^3. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    ∃ p : ℕ, p.Prime ∧
      ((Finset.range (Nat.sqrt p + 1) ×ˢ
          Finset.range (Nat.sqrt p + 1) ×ˢ
          Finset.range (Nat.sqrt p + 1)).filter
        (fun t : ℕ × ℕ × ℕ =>
          t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 ≤ p ∧
          IsSquare (p - (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2)) ∧
          IsSquare (t.1 + 3 * t.2.1 + 5 * t.2.2))).card = n

section Helpers

private abbrev tripleSet (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.range (Nat.sqrt m + 1) ×ˢ
      Finset.range (Nat.sqrt m + 1) ×ˢ
      Finset.range (Nat.sqrt m + 1)).filter
    (fun t : ℕ × ℕ × ℕ =>
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 ≤ m ∧
      IsSquare (m - (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2)) ∧
      IsSquare (t.1 + 3 * t.2.1 + 5 * t.2.2))

private theorem le_sqrt_of_sq_le {a m : ℕ} (h : a ^ 2 ≤ m) : a ≤ Nat.sqrt m :=
  Nat.le_sqrt.mpr (by simpa [sq] using h)

private theorem A271518_eq_tripleCard (m : ℕ) : A271518 m = (tripleSet m).card := by
  unfold A271518 tripleSet
  refine Finset.card_bij (fun t _ => (t.2.1, t.2.2.1, t.2.2.2)) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
    rcases ht with ⟨_, hsum, hsq⟩
    have hx : t.2.1 ^ 2 ≤ m := by omega
    have hy : t.2.2.1 ^ 2 ≤ m := by omega
    have hz : t.2.2.2 ^ 2 ≤ m := by omega
    refine ⟨⟨Nat.lt_succ_of_le (le_sqrt_of_sq_le hx),
      Nat.lt_succ_of_le (le_sqrt_of_sq_le hy),
      Nat.lt_succ_of_le (le_sqrt_of_sq_le hz)⟩, by omega, ?_, hsq⟩
    refine ⟨t.1, ?_⟩
    have : t.1 ^ 2 = m - (t.2.1 ^ 2 + t.2.2.1 ^ 2 + t.2.2.2 ^ 2) := by omega
    simpa [sq] using this.symm
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha hb
    have h1 : a.2.1 = b.2.1 := congrArg Prod.fst hab
    have h2 : a.2.2.1 = b.2.2.1 := congrArg (fun p => p.2.1) hab
    have h3 : a.2.2.2 = b.2.2.2 := congrArg (fun p => p.2.2) hab
    have hw2 : a.1 ^ 2 = b.1 ^ 2 := by
      rw [h1, h2, h3] at ha
      omega
    have hw : a.1 = b.1 := by
      have : a.1 * a.1 = b.1 * b.1 := by simpa [sq] using hw2
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.mul_lt_mul_of_lt_of_lt hlt hlt; omega
      · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
    exact Prod.ext hw (Prod.ext h1 (Prod.ext h2 h3))
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht ⊢
    rcases ht with ⟨⟨hx, hy, hz⟩, hle, ⟨w, hw⟩, hsq⟩
    have hw2 : w ^ 2 = m - (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2) := by
      simpa [sq] using hw.symm
    have hsum : w ^ 2 + t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = m := by omega
    have hs_le : Nat.sqrt m ≤ m := Nat.sqrt_le_self m
    have hw_le : w ≤ m := by
      have : w * w ≤ m := by rw [← sq]; omega
      by_cases hw0 : w = 0
      · omega
      · exact le_trans (Nat.le_mul_self w) this
    refine ⟨(w, t.1, t.2.1, t.2.2), ?_, rfl⟩
    dsimp only
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, hsum, hsq⟩

private theorem succ_sqrt_eq_of_bounds {s p : ℕ} (hs : 1 ≤ s)
    (h1 : (s - 1) * (s - 1) ≤ p) (h2 : p < s * s) : s = Nat.sqrt p + 1 := by
  have hs1 : Nat.sqrt p * Nat.sqrt p ≤ p := Nat.sqrt_le p
  have hs2 : p < (Nat.sqrt p + 1) * (Nat.sqrt p + 1) := Nat.lt_succ_sqrt p
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : s * s ≤ Nat.sqrt p * Nat.sqrt p := Nat.mul_le_mul (by omega) (by omega)
    omega
  · have : (Nat.sqrt p + 1) * (Nat.sqrt p + 1) ≤ (s - 1) * (s - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

private def isSq5 (n : ℕ) : Bool :=
  let r1 := if 256 ≤ n then 16 else 0
  let r2 := if (r1 + 8) * (r1 + 8) ≤ n then r1 + 8 else r1
  let r3 := if (r2 + 4) * (r2 + 4) ≤ n then r2 + 4 else r2
  let r4 := if (r3 + 2) * (r3 + 2) ≤ n then r3 + 2 else r3
  let r5 := if (r4 + 1) * (r4 + 1) ≤ n then r4 + 1 else r4
  r5 * r5 == n

private theorem isSq5_iff {n : ℕ} (hn : n < 1024) : isSq5 n = true ↔ IsSquare n := by
  unfold isSq5
  dsimp only
  set r1 := if 256 ≤ n then 16 else 0
  have h1a : r1 * r1 ≤ n := by dsimp only [r1]; split_ifs <;> omega
  have h1b : n < (r1 + 16) * (r1 + 16) := by dsimp only [r1]; split_ifs <;> omega
  set r2 := if (r1 + 8) * (r1 + 8) ≤ n then r1 + 8 else r1
  have h2a : r2 * r2 ≤ n := by dsimp only [r2]; split_ifs with h <;> assumption
  have h2b : n < (r2 + 8) * (r2 + 8) := by
    dsimp only [r2]; split_ifs with h
    · simpa [add_assoc] using h1b
    · omega
  set r3 := if (r2 + 4) * (r2 + 4) ≤ n then r2 + 4 else r2
  have h3a : r3 * r3 ≤ n := by dsimp only [r3]; split_ifs with h <;> assumption
  have h3b : n < (r3 + 4) * (r3 + 4) := by
    dsimp only [r3]; split_ifs with h
    · simpa [add_assoc] using h2b
    · omega
  set r4 := if (r3 + 2) * (r3 + 2) ≤ n then r3 + 2 else r3
  have h4a : r4 * r4 ≤ n := by dsimp only [r4]; split_ifs with h <;> assumption
  have h4b : n < (r4 + 2) * (r4 + 2) := by
    dsimp only [r4]; split_ifs with h
    · simpa [add_assoc] using h3b
    · omega
  set r5 := if (r4 + 1) * (r4 + 1) ≤ n then r4 + 1 else r4
  have h5a : r5 * r5 ≤ n := by dsimp only [r5]; split_ifs with h <;> assumption
  have h5b : n < (r5 + 1) * (r5 + 1) := by
    dsimp only [r5]; split_ifs with h
    · simpa [add_assoc] using h4b
    · omega
  simp only [beq_iff_eq]
  constructor
  · intro h; exact ⟨r5, h.symm⟩
  · rintro ⟨r, hr⟩
    have hrsq : r * r = n := hr.symm
    have heq : r = r5 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : (r + 1) * (r + 1) ≤ r5 * r5 := Nat.mul_le_mul hlt hlt
        have h2 : r * r < (r + 1) * (r + 1) :=
          Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_succ_self r) (Nat.lt_succ_self r)
        omega
      · have h1 : (r5 + 1) * (r5 + 1) ≤ r * r := Nat.mul_le_mul hgt hgt
        omega
    subst heq; exact hrsq

private def checkZ (m x y z : ℕ) : Bool :=
  let s := x * x + y * y + z * z
  decide (s ≤ m) && isSq5 (m - s) && isSq5 (x + 3 * y + 5 * z)

private theorem checkZ_iff {m x y z : ℕ} (hm : m < 1024) (hx : x ≤ 20) (hy : y ≤ 20) (hz : z ≤ 20) :
    checkZ m x y z = true ↔
      x ^ 2 + y ^ 2 + z ^ 2 ≤ m ∧
      IsSquare (m - (x ^ 2 + y ^ 2 + z ^ 2)) ∧
      IsSquare (x + 3 * y + 5 * z) := by
  unfold checkZ
  simp only [Bool.and_eq_true, decide_eq_true_eq, sq]
  constructor
  · rintro ⟨⟨hle, h1⟩, h2⟩
    exact ⟨hle, (isSq5_iff (by omega)).mp h1, (isSq5_iff (by omega)).mp h2⟩
  · rintro ⟨hle, h1, h2⟩
    exact ⟨⟨hle, (isSq5_iff (by omega)).mpr h1⟩, (isSq5_iff (by omega)).mpr h2⟩

private def countZ (m x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countZ m x y k + if checkZ m x y k then 1 else 0

private def countY (m x kz : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countY m x kz k + if x * x + k * k ≤ m then countZ m x k kz else 0

private def countX (m ky kz : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => countX m ky kz k + countY m k kz ky

private theorem countZ_eq (m x y : ℕ) : ∀ k : ℕ,
    countZ m x y k = ∑ z ∈ Finset.range k, (if checkZ m x y z then 1 else 0)
  | 0 => by simp [countZ]
  | k + 1 => by
    rw [countZ, Finset.sum_range_succ, countZ_eq m x y k]

private theorem countY_eq (m x kz : ℕ) : ∀ k : ℕ,
    countY m x kz k = ∑ y ∈ Finset.range k, ∑ z ∈ Finset.range kz,
      (if checkZ m x y z then 1 else 0)
  | 0 => by simp [countY]
  | k + 1 => by
    rw [countY, Finset.sum_range_succ, countY_eq m x kz k]
    congr 1
    by_cases hxy : x * x + k * k ≤ m
    · simp only [hxy, ↓reduceIte, countZ_eq]
    · simp only [hxy, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun z _ => ?_
      have hf : checkZ m x k z = false := by
        unfold checkZ
        have : ¬ (x * x + k * k + z * z ≤ m) := by omega
        simp [this]
      simp [hf]

private theorem countX_eq (m ky kz : ℕ) : ∀ k : ℕ,
    countX m ky kz k = ∑ x ∈ Finset.range k, ∑ y ∈ Finset.range ky, ∑ z ∈ Finset.range kz,
      (if checkZ m x y z then 1 else 0)
  | 0 => by simp [countX]
  | k + 1 => by
    rw [countX, Finset.sum_range_succ, countX_eq m ky kz k, countY_eq m k kz ky]

private theorem tripleCard_eq_countX (m s : ℕ) (hs : s = Nat.sqrt m + 1)
    (hm : m < 1024) (hsl : s ≤ 20) :
    (tripleSet m).card = countX m s s s := by
  rw [countX_eq]
  unfold tripleSet
  rw [← hs, Finset.card_filter]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun y hy => ?_
  refine Finset.sum_congr rfl fun z hz => ?_
  simp only [Finset.mem_range] at hx hy hz
  have hiff := checkZ_iff (m := m) (x := x) (y := y) (z := z) hm (by omega) (by omega) (by omega)
  by_cases h : checkZ m x y z = true
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

private theorem witness_card (p s n : ℕ) (hs : s = Nat.sqrt p + 1) (hp : p < 1024) (hsl : s ≤ 20)
    (hc : countX p s s s = n) : A271518 p = n := by
  rw [A271518_eq_tripleCard, tripleCard_eq_countX p s hs hp hsl, hc]

private theorem cnt_1 : countX 5 3 3 3 = 1 := by decide
private theorem cnt_2 : countX 2 2 2 2 = 2 := by decide
private theorem cnt_3 : countX 19 5 5 5 = 3 := by decide
private theorem cnt_4 : countX 127 12 12 12 = 4 := by decide
private theorem cnt_5 : countX 17 5 5 5 = 5 := by decide
private theorem cnt_6 : countX 67 9 9 9 = 6 := by decide
private theorem cnt_7 : countX 163 13 13 13 = 7 := by decide
private theorem cnt_8 : countX 41 7 7 7 = 8 := by decide
private theorem cnt_9 : countX 89 10 10 10 = 9 := by decide
private theorem cnt_10 : countX 101 11 11 11 = 10 := by decide
private theorem cnt_11 : countX 131 12 12 12 = 11 := by decide
private theorem cnt_12 : countX 313 18 18 18 = 12 := by decide
private theorem cnt_13 : countX 257 17 17 17 = 13 := by decide
private theorem cnt_14 : countX 211 15 15 15 = 14 := by decide
private theorem cnt_15 : countX 227 16 16 16 = 15 := by decide

private theorem small_cases (n : ℕ) (h1 : 1 ≤ n) (h15 : n ≤ 15) :
    ∃ p : ℕ, p.Prime ∧ A271518 p = n := by
  interval_cases n
  · exact ⟨5, by norm_num, witness_card 5 3 1 (succ_sqrt_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) cnt_1⟩
  · exact ⟨2, by norm_num, witness_card 2 2 2 (succ_sqrt_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) cnt_2⟩
  · exact ⟨19, by norm_num, witness_card 19 5 3 (succ_sqrt_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) cnt_3⟩
  · exact ⟨127, by norm_num, witness_card 127 12 4 (succ_sqrt_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) cnt_4⟩
  · exact ⟨17, by norm_num, witness_card 17 5 5 (succ_sqrt_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) cnt_5⟩
  · exact ⟨67, by norm_num, witness_card 67 9 6 (succ_sqrt_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) cnt_6⟩
  · exact ⟨163, by norm_num, witness_card 163 13 7 (succ_sqrt_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) cnt_7⟩
  · exact ⟨41, by norm_num, witness_card 41 7 8 (succ_sqrt_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) cnt_8⟩
  · exact ⟨89, by norm_num, witness_card 89 10 9 (succ_sqrt_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) cnt_9⟩
  · exact ⟨101, by norm_num, witness_card 101 11 10 (succ_sqrt_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) cnt_10⟩
  · exact ⟨131, by norm_num, witness_card 131 12 11 (succ_sqrt_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) cnt_11⟩
  · exact ⟨313, by norm_num, witness_card 313 18 12 (succ_sqrt_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) cnt_12⟩
  · exact ⟨257, by norm_num, witness_card 257 17 13 (succ_sqrt_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) cnt_13⟩
  · exact ⟨211, by norm_num, witness_card 211 15 14 (succ_sqrt_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) cnt_14⟩
  · exact ⟨227, by norm_num, witness_card 227 16 15 (succ_sqrt_eq_of_bounds (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num) cnt_15⟩

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a276533.main := by
  intro h1 h2 n hn
  by_cases h15 : n ≤ 15
  · exact small_cases n hn h15
  by_cases h1000 : n ≤ 1000
  · obtain ⟨p, hp, hcard⟩ := h1 n (by omega) h1000
    exact ⟨p, hp, by rw [A271518_eq_tripleCard]; exact hcard⟩
  · obtain ⟨p, hp, hcard⟩ := h2 n (by omega)
    exact ⟨p, hp, by rw [A271518_eq_tripleCard]; exact hcard⟩

end OMA.R_oeis_a276533_R1
