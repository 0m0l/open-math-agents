import OMAReductions.R_Kurepa_kurepa_conjecture_R1_H2_R2

/-! # A finite Kurepa certificate

A greatest common divisor with the product of odd indices certifies the whole range.
Both inputs are built by binary splitting.
-/

-- Step Kurepa.kurepa_conjecture.R1.H2.R2.H1: hypothesis H1 of reduction Kurepa.kurepa_conjecture.R1.H2.R2
-- Credit: @BeiningWu
-- H1 := ∀ p : ℕ, 50000 < p → p ≤ 200000 → p.Prime → left_factorial p % p ≠ 0

namespace OMA.KurepaRange

open Finset Nat Kurepa

-- The binary split follows the earlier finite-range proof by @circular-reference-101.
private def combine (x y : ℕ × ℕ) : ℕ × ℕ :=
  (x.1 * y.1, x.2 + x.1 * y.2)

private def factorialBlock : ℕ → ℕ → ℕ × ℕ
  | 0, a => (a + 1, 1)
  | d + 1, a => combine (factorialBlock d a) (factorialBlock d (a + 2 ^ d))

private def interval (a n : ℕ) : ℕ × ℕ :=
  (∏ i ∈ range n, (a + i + 1),
    ∑ j ∈ range n, ∏ i ∈ range j, (a + i + 1))

private theorem combine_interval (a n m : ℕ) :
    combine (interval a n) (interval (a + n) m) = interval a (n + m) := by
  unfold combine interval
  refine Prod.ext ?_ ?_
  · simp only [prod_range_add, Nat.add_assoc]
  · simp only [sum_range_add, prod_range_add, mul_sum, Nat.add_assoc]

private theorem factorialBlock_spec (d a : ℕ) :
    factorialBlock d a = interval a (2 ^ d) := by
  induction d generalizing a with
  | zero => simp [factorialBlock, interval]
  | succ d ih =>
    have h : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    rw [factorialBlock, ih, ih, h]
    exact combine_interval _ _ _

private def blockWidth : List ℕ → ℕ
  | [] => 0
  | d :: ds => 2 ^ d + blockWidth ds

private def factorialBlocks : List ℕ → ℕ → ℕ × ℕ
  | [], _ => (1, 0)
  | d :: ds, a => combine (factorialBlock d a) (factorialBlocks ds (a + 2 ^ d))

private theorem factorialBlocks_spec (ds : List ℕ) (a : ℕ) :
    factorialBlocks ds a = interval a (blockWidth ds) := by
  induction ds generalizing a with
  | nil => simp [factorialBlocks, interval, blockWidth]
  | cons d ds ih =>
    rw [factorialBlocks, factorialBlock_spec, ih, blockWidth]
    exact combine_interval _ _ _

private def factorialChunks : List ℕ := [17, 16, 11, 10, 8, 6]

private theorem factorialBlocks_left :
    (factorialBlocks factorialChunks 0).2 = left_factorial 200000 := by
  rw [factorialBlocks_spec, show blockWidth factorialChunks = 200000 by decide]
  dsimp only [interval]
  unfold left_factorial
  refine sum_congr rfl fun j _ => ?_
  simpa only [Nat.zero_add] using prod_range_add_one_eq_factorial j

private def oddProduct : ℕ → ℕ → ℕ
  | 0, a => 2 * a + 1
  | d + 1, a => oddProduct d a * oddProduct d (a + 2 ^ d)

private theorem odd_dvd_product (d a m : ℕ) (hlo : a ≤ m) (hhi : m < a + 2 ^ d) :
    (2 * m + 1) ∣ oddProduct d a := by
  induction d generalizing a with
  | zero =>
    simp only [pow_zero] at hhi
    have : m = a := by omega
    subst m
    exact dvd_rfl
  | succ d ih =>
    rw [oddProduct]
    by_cases h : m < a + 2 ^ d
    · exact dvd_mul_of_dvd_left (ih a hlo h) _
    · have hmid : a + 2 ^ d ≤ m := Nat.le_of_not_gt h
      have htop : m < a + 2 ^ d + 2 ^ d := by
        rw [pow_succ, Nat.mul_two, ← Nat.add_assoc] at hhi
        exact hhi
      exact dvd_mul_of_dvd_right (ih (a + 2 ^ d) hmid htop) _

private def oddBlocks : List ℕ → ℕ → ℕ
  | [], _ => 1
  | d :: ds, a => oddProduct d a * oddBlocks ds (a + 2 ^ d)

private theorem odd_dvd_blocks (ds : List ℕ) (a m : ℕ) (hlo : a ≤ m)
    (hhi : m < a + blockWidth ds) : (2 * m + 1) ∣ oddBlocks ds a := by
  induction ds generalizing a with
  | nil => simp [blockWidth] at hhi; omega
  | cons d ds ih =>
    rw [oddBlocks]
    simp only [blockWidth] at hhi
    by_cases h : m < a + 2 ^ d
    · exact dvd_mul_of_dvd_left (odd_dvd_product d a m hlo h) _
    · exact dvd_mul_of_dvd_right (ih (a + 2 ^ d) (by omega) (by omega)) _

private def oddChunks : List ℕ := [16, 13, 10, 7, 6, 5, 4, 3]

private theorem transfer_dvd (p n : ℕ) (hp : 0 < p) (hle : p ≤ n)
    (hd : p ∣ left_factorial p) : p ∣ left_factorial n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  unfold left_factorial at hd ⊢
  rw [sum_range_add]
  exact Nat.dvd_add hd (Finset.dvd_sum fun i _ => Nat.dvd_factorial hp (by omega))

-- A single gcd checks every odd divisor in the range.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem certificate :
    Nat.gcd (factorialBlocks factorialChunks 0).2 (oddBlocks oddChunks 25000) = 1 := by
  decide +kernel

end OMA.KurepaRange

open Kurepa OMA.KurepaRange in
theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_R1_H2_R2.H1 := by
  intro p hlo hhi hp hz
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with he | ho
    · omega
    · exact ho
  have hleft := transfer_dvd p 200000 hp.pos hhi (Nat.dvd_of_mod_eq_zero hz)
  rw [← factorialBlocks_left] at hleft
  have hm : p / 2 < 25000 + blockWidth oddChunks := by
    rw [show blockWidth oddChunks = 75000 by decide]
    omega
  have hprod := odd_dvd_blocks oddChunks 25000 (p / 2) (by omega) hm
  have heq : 2 * (p / 2) + 1 = p := by omega
  rw [heq] at hprod
  have hd := Nat.dvd_gcd hleft hprod
  rw [certificate] at hd
  have hle := Nat.le_of_dvd (by decide : 0 < 1) hd
  omega

