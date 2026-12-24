import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R3

-- Step CollatzConjecture.collatz_conjecture.R1.H1.R3.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R1.H1.R3
-- Credit: @0m0l

/-!
A weighted parity count for distinct finite shortcut paths.

Each block of 2^k consecutive inputs aligned at a multiple of 2^k has total
weight (5/2)^k, assigning a factor 3/2 per odd input in the first k steps.
In a shell [32^m,32^(m+1)), take k = 5m. Paths with few odd inputs land
in a short interval, while paths with many odd inputs have large weight.
This gives the stronger bound 200 * (3125/3456)^m below.
-/

open Finset Function
namespace ShortcutPacking

def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3*x+1)/2

def odds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => odds k x + T^[k] x % 2

def weight (k x : ℕ) : ℚ := (3/2 : ℚ) ^ odds k x

lemma shift (k x b : ℕ) :
    odds k (x + 2^k*b) = odds k x ∧
    T^[k] (x + 2^k*b) = T^[k] x + 3^odds k x*b := by
  induction k generalizing b with
  | zero => simp [odds]
  | succ k ih =>
    rw [pow_succ 2, mul_assoc, odds, odds, iterate_succ_apply', iterate_succ_apply',
        (ih (2*b)).1, (ih (2*b)).2, ← mul_assoc, mul_right_comm (3^odds k x) 2 b]
    generalize T^[k] x = y
    generalize odds k x = o
    have hp : (y + 3^o*b*2) % 2 = y % 2 := by omega
    rw [hp]
    refine ⟨rfl, ?_⟩
    unfold T
    rw [hp]
    split
    · rename_i h
      rw [h, add_zero]
      omega
    · rename_i h
      rw [show y % 2 = 1 by omega, pow_succ, mul_right_comm (3^o) 3 b]
      omega

lemma pair_weight (k x : ℕ) :
    weight (k+1) x + weight (k+1) (x+2^k) = 5/2 * weight k x := by
  have hs := shift k x 1
  simp only [mul_one] at hs
  simp only [weight, odds, hs.1, hs.2, pow_add]
  have ho : 3^odds k x % 2 = 1 := by
    rw [Nat.pow_mod]; norm_num
  rcases Nat.mod_two_eq_zero_or_one (T^[k] x) with h | h
  · rw [h, show (T^[k] x + 3^odds k x) % 2 = 1 by omega]
    ring
  · rw [h, show (T^[k] x + 3^odds k x) % 2 = 0 by omega]
    ring

lemma block (k : ℕ) : ∑ x ∈ range (2^k), weight k x = (5/2 : ℚ)^k := by
  induction k with
  | zero => simp [weight, odds]
  | succ k ih =>
    rw [pow_succ 2, mul_two, sum_range_add]
    simp_rw [add_comm (2^k)]
    rw [← sum_add_distrib]
    simp_rw [pair_weight]
    rw [← mul_sum, ih, pow_succ, mul_comm]

lemma blocks (k b : ℕ) :
    ∑ x ∈ range (2^k*b), weight k x = b * (5/2 : ℚ)^k := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    have he (x : ℕ) : weight k (2^k*b+x) = weight k x := by
      rw [add_comm, weight, weight, (shift k x b).1]
    simp_rw [he]
    rw [block, Nat.cast_succ, add_mul, one_mul]

lemma endpoint (k x : ℕ) :
    2^k * T^[k] x ≤ (x + 2^k) * 3^odds k x := by
  induction k with
  | zero => simp [odds]
  | succ k ih =>
    rw [odds, iterate_succ_apply', pow_succ 2]
    by_cases h : T^[k] x % 2 = 0
    · rw [h, add_zero, T.eq_def (T^[k] x), if_pos h, mul_assoc]
      exact (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)).trans
        (ih.trans (Nat.mul_le_mul_right _ (by omega)))
    · have h1 : T^[k] x % 2 = 1 := by omega
      rw [h1, pow_succ, T.eq_def (T^[k] x), if_neg h, mul_assoc]
      apply (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)).trans
      have hx : 2^k ≤ 2^k * 3^odds k x := Nat.le_mul_of_pos_right _ (by positivity)
      linarith only [ih, hx, Nat.zero_le (2^k)]

end ShortcutPacking

namespace ShortcutPacking

lemma small_image {x m : ℕ} (hx : x < 32^(m+1)) (ho : odds (5*m) x ≤ 3*m) :
    T^[5*m] x < 33 * 27^m := by
  have he := endpoint (5*m) x
  rw [pow_mul 2 5 m, show (2:ℕ)^5 = 32 by norm_num] at he
  have hp : 3^odds (5*m) x ≤ 27^m := by
    convert Nat.pow_le_pow_right (show 0 < (3:ℕ) by decide) ho using 1
    rw [pow_mul]; rfl
  rw [pow_succ] at hx
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (32^m))
  calc
    _ ≤ _ := he
    _ ≤ (x + 32^m) * 27^m := Nat.mul_le_mul_left _ hp
    _ < (32^m * 33) * 27^m := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = _ := by ring

-- Large parity counts are rare in every complete block.
lemma many_odd (m n : ℕ) (A : Finset ℕ)
    (inj : Set.InjOn (fun i => T^[i] n) (A : Set ℕ))
    (bound : ∀ i ∈ A, T^[i] n < 32^(m+1))
    (high : ∀ i ∈ A, 3*m < odds (5*m) (T^[i] n)) :
    (A.card : ℚ) ≤ 22 * (3125/108:ℚ)^m := by
  let f := fun i => T^[i] n
  have sub : A.image f ⊆ range (2^(5*m)*32) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    rw [mem_range, pow_mul, show (2:ℕ)^5 = 32 by norm_num, ← pow_succ]
    exact bound i hi
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < (3/2)^(3*m+1) by positivity)
  calc
    _ = ∑ _i ∈ A, (3/2:ℚ)^(3*m+1) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ A, weight (5*m) (f i) := by
      exact sum_le_sum fun i hi => pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 3/2) (high i hi)
    _ = ∑ x ∈ A.image f, weight (5*m) x := (sum_image inj).symm
    _ ≤ ∑ x ∈ range (2^(5*m)*32), weight (5*m) x :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by unfold weight; positivity)
    _ = 32 * (5/2:ℚ)^(5*m) := by rw [blocks]; norm_num
    _ ≤ 22 * (3125/108:ℚ)^m * (3/2)^(3*m+1) := by
      rw [pow_succ, pow_mul, pow_mul]
      have h : (3125/108:ℚ)^m * ((3/2:ℚ)^3)^m = ((5/2:ℚ)^5)^m := by
        rw [← mul_pow]; norm_num
      linarith only [h, show (0:ℚ) ≤ ((5/2:ℚ)^5)^m by positivity]

-- A small odd count forces the image after 5m steps into a short interval.
-- The final 5m input states need not have their images inside the path.
lemma few_odd (m n J : ℕ) (A : Finset ℕ)
    (inj : Set.InjOn (fun i => T^[i] n) (Set.Iio J))
    (inside : A ⊆ range J)
    (bound : ∀ i ∈ A, T^[i] n < 32^(m+1))
    (low : ∀ i ∈ A, odds (5*m) (T^[i] n) ≤ 3*m) :
    A.card ≤ 33 * 27^m + 5*m := by
  have h₁ : (A.filter fun i => i + 5*m < J).card ≤ 33 * 27^m := by
    rw [← card_range (33 * 27^m)]
    apply card_le_card_of_injOn (fun i => T^[i + 5*m] n)
    · intro i hi
      obtain ⟨ha, _⟩ := mem_filter.mp hi
      apply mem_range.mpr
      change T^[i + 5*m] n < 33 * 27^m
      rw [add_comm, iterate_add_apply]
      exact small_image (bound i ha) (low i ha)
    · intro i hi j hj e
      have h := inj (mem_filter.mp hi).2 (mem_filter.mp hj).2 e
      exact Nat.add_right_cancel h
  have h₂ : (A.filter fun i => ¬ i + 5*m < J).card ≤ 5*m := by
    apply le_trans _ (card_range (5*m)).le
    apply card_le_card_of_injOn (fun i => J - 1 - i)
    · intro i hi
      have h := (mem_filter.mp hi).2
      have hlt := mem_range.mp (inside (mem_filter.mp hi).1)
      apply mem_range.mpr
      change J - 1 - i < 5*m
      omega
    · intro i hi j hj e
      have hi' := mem_range.mp (inside (mem_filter.mp hi).1)
      have hj' := mem_range.mp (inside (mem_filter.mp hj).1)
      change J - 1 - i = J - 1 - j at e
      omega
  rw [← card_filter_add_card_filter_not (s := A) (fun i => i + 5*m < J)]
  exact Nat.add_le_add h₁ h₂

lemma visits (m n J : ℕ) (A : Finset ℕ)
    (inj : Set.InjOn (fun i => T^[i] n) (Set.Iio J))
    (inside : A ⊆ range J)
    (bound : ∀ i ∈ A, T^[i] n < 32^(m+1)) :
    (A.card : ℚ) ≤ 57 * (3125/108:ℚ)^m := by
  let P := fun i => odds (5*m) (T^[i] n) ≤ 3*m
  have hl := few_odd m n J (A.filter P) inj ((filter_subset _ _).trans inside)
    (fun i hi => bound i (mem_filter.mp hi).1) (fun _ hi => (mem_filter.mp hi).2)
  have hh := many_odd m n (A.filter fun i => ¬ P i)
    (inj.mono (fun _ hi => mem_range.mp (inside (mem_filter.mp hi).1)))
    (fun i hi => bound i (mem_filter.mp hi).1) (fun _ hi => lt_of_not_ge (mem_filter.mp hi).2)
  have tail : 5*m ≤ 27^m := by
    clear * - m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [pow_succ]
      have : 0 < (27:ℕ)^m := by positivity
      omega
  have hc : ((A.filter P).card : ℚ) ≤ 34 * (27:ℚ)^m := by
    exact_mod_cast (show (A.filter P).card ≤ 34 * 27^m by omega)
  have hp : (27:ℚ)^m ≤ (3125/108:ℚ)^m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [← card_filter_add_card_filter_not (s := A) P, Nat.cast_add]
  linarith only [hc, hh, hp, show (0:ℚ) ≤ (3125/108:ℚ)^m by positivity]

lemma shell (m n J : ℕ) (A : Finset ℕ)
    (inj : Set.InjOn (fun i => T^[i] n) (Set.Iio J))
    (inside : A ⊆ range J)
    (lo : ∀ i ∈ A, 32^m ≤ T^[i] n)
    (hi : ∀ i ∈ A, T^[i] n < 32^(m+1)) :
    ∑ i ∈ A, (1:ℚ) / (3 * (T^[i] n : ℚ)) ≤ 19 * (3125/3456:ℚ)^m := by
  calc
    _ ≤ ∑ _i ∈ A, (1:ℚ) / (3 * 32^m) := by
      apply sum_le_sum
      intro i hi'
      have h : (32:ℚ)^m ≤ (T^[i] n : ℚ) := by exact_mod_cast lo i hi'
      exact one_div_le_one_div_of_le (by positivity) (by gcongr)
    _ = A.card * ((1:ℚ) / (3 * 32^m)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (57 * (3125/108:ℚ)^m) * (1 / (3 * 32^m)) :=
      mul_le_mul_of_nonneg_right (visits m n J A inj inside hi) (by positivity)
    _ = _ := by
      rw [show (3125/3456:ℚ) = 3125/108/32 by norm_num, div_pow (3125/108:ℚ) 32 m]
      ring

lemma shells (n J b m : ℕ)
    (inj : Set.InjOn (fun i => T^[i] n) (Set.Iio J))
    (upper : ∀ i < J, T^[i] n < 32^(m+b)) :
    ∑ i ∈ (range J).filter (fun i => 32^m ≤ T^[i] n),
      (1:ℚ) / (3 * (T^[i] n : ℚ)) ≤ 200 * (3125/3456:ℚ)^m := by
  induction b generalizing m with
  | zero =>
    simp only [Nat.add_zero] at upper
    rw [filter_eq_empty_iff.mpr (fun i hi => not_le.mpr (upper i (mem_range.mp hi))), sum_empty]
    positivity
  | succ b ih =>
    let A := (range J).filter (fun i => 32^m ≤ T^[i] n)
    let P := fun i => T^[i] n < 32^(m+1)
    have h₁ := shell m n J (A.filter P) inj
      ((filter_subset _ _).trans (filter_subset _ _))
      (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2)
      (fun _ h => (mem_filter.mp h).2)
    have h₂ := ih (m+1) (by rw [show m+1+b = m+b.succ by omega]; exact upper)
    have he : A.filter (fun i => ¬ P i) =
        (range J).filter (fun i => 32^(m+1) ≤ T^[i] n) := by
      ext i
      simp only [A, P, mem_filter, not_lt]
      have : 32^m ≤ (32:ℕ)^(m+1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, this.trans h.2⟩, h.2⟩⟩
    rw [← sum_filter_add_sum_filter_not A P, he]
    apply (add_le_add h₁ h₂).trans
    rw [pow_succ]
    linarith only [show (0:ℚ) ≤ (3125/3456:ℚ)^m by positivity]

-- The lower cutoff applies only to the summands, not to the whole path.
theorem reciprocal_tail (m n J : ℕ)
    (inj : Set.InjOn (fun i => T^[i] n) (Set.Iio J)) :
    ∑ i ∈ (range J).filter (fun i => 32^m ≤ T^[i] n), (1:ℚ) / (3 * (T^[i] n : ℚ)) ≤ 200 * (3125/3456:ℚ)^m := by
  let b := ∑ i ∈ range J, T^[i] n
  have upper (i : ℕ) (hi : i < J) : T^[i] n < 32^(m+b) := by
    have h : T^[i] n ≤ b :=
      single_le_sum (f := fun j => T^[j] n) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
    exact (h.trans (Nat.le_add_left _ _)).trans_lt
      (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 32) _))
  exact shells n J b m inj upper

end ShortcutPacking

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R3.H1 := by
  unfold OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R3.H1
  dsimp only
  intro m n J inj floor
  have h := ShortcutPacking.reciprocal_tail m n J inj
  change ∀ i < J, 32^m ≤ ShortcutPacking.T^[i] n at floor
  rw [filter_true_of_mem (fun i hi => floor i (mem_range.mp hi))] at h
  apply h.trans
  exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (by positivity) (by norm_num)
