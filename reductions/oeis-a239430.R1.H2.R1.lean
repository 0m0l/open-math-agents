import OMAReductions.R_oeis_a239430_R1

-- Reduction of the odd-input bound for A239430.
-- Credit: @Wineondili

namespace OMA.R_oeis_a239430_R1_H2_R1

open OMA.S_oeis_a239430 Finset

/-- After pooling adjacent indices on each side, there are at least six pairs. -/
def H1 : Prop :=
  let P := fun k : ℕ => if (intervalCount k).Prime then (1 : ℤ) else 0
  let S := fun m : ℕ => if 0 < m ∧ IsSquare (intervalCount m) then (1 : ℤ) else 0
  ∀ t : ℕ, 20 ≤ t →
    6 ≤ ∑ i ∈ range (t + 1),
      (P (2 * i) + P (2 * i + 1)) * (S (2 * (t - i)) + S (2 * (t - i) + 1))

/-- Cells with just one admissible index on each side, both of the same parity,
    account for strictly less than two thirds of all pooled pairs. -/
def H2 : Prop :=
  let P := fun k : ℕ => if (intervalCount k).Prime then (1 : ℤ) else 0
  let S := fun m : ℕ => if 0 < m ∧ IsSquare (intervalCount m) then (1 : ℤ) else 0
  ∀ t : ℕ, 20 ≤ t →
    3 * (∑ i ∈ range (t + 1),
      max ((P (2 * i) - P (2 * i + 1)) * (S (2 * (t - i)) - S (2 * (t - i) + 1))) 0) <
    2 * (∑ i ∈ range (t + 1),
      (P (2 * i) + P (2 * i + 1)) * (S (2 * (t - i)) + S (2 * (t - i) + 1)))

lemma sum_pairs (f : ℕ → ℤ) (v : ℕ) :
    (∑ k ∈ range (2 * v), f k) =
      ∑ i ∈ range v, (f (2 * i) + f (2 * i + 1)) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [show 2 * (v + 1) = 2 * v + 1 + 1 by omega,
      sum_range_succ f, sum_range_succ f, ih, sum_range_succ (fun i => _ + _)]
    ring

lemma ordered_sum (n : ℕ) (P S : ℕ → ℤ)
    (hP : ∀ k, P k = if (intervalCount k).Prime then 1 else 0)
    (hS : ∀ m, S m = if 0 < m ∧ IsSquare (intervalCount m) then 1 else 0) :
    (∑ k ∈ range (n + 1), P k * S (n - k)) = (a n : ℤ) := by
  have sub : Ico 1 n ⊆ range (n + 1) := by
    intro k hk
    have := (mem_Ico.mp hk).2
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ k ∈ Ico 1 n, P k * S (n - k) := by
      symm
      apply sum_subset sub
      intro k hk hnot
      have hkn := mem_range.mp hk
      simp only [mem_Ico, not_and_or, not_le, not_lt] at hnot
      rcases (show k = 0 ∨ k = n by omega) with rfl | rfl
      · simp [hP, intervalCount, Nat.not_prime_zero]
      · simp [hS]
    _ = _ := by
      unfold a
      rw [natCast_card_filter]
      apply sum_congr rfl
      intro k hk
      have hpos : 0 < n - k := Nat.sub_pos_of_lt (mem_Ico.mp hk).2
      by_cases prime : (intervalCount k).Prime <;> simp [hP, hS, prime, hpos]

/-- Partition the ordered representations of an odd input into adjacent pairs of indices. -/
lemma cross_sum (t : ℕ) (P S : ℕ → ℤ)
    (hP : ∀ k, P k = if (intervalCount k).Prime then 1 else 0)
    (hS : ∀ m, S m = if 0 < m ∧ IsSquare (intervalCount m) then 1 else 0) :
    (∑ i ∈ range (t + 1),
      (P (2 * i) * S (2 * (t - i) + 1) + P (2 * i + 1) * S (2 * (t - i)))) =
    (a (2 * t + 1) : ℤ) := by
  rw [← ordered_sum (2 * t + 1) P S hP hS,
    show 2 * t + 1 + 1 = 2 * (t + 1) by omega, sum_pairs]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show 2 * t + 1 - 2 * i = 2 * (t - i) + 1 by omega,
    show 2 * t + 1 - (2 * i + 1) = 2 * (t - i) by omega]

/-- The pooled count equals twice the desired count plus a signed boundary term. -/
lemma parity_identity (t : ℕ) (P S : ℕ → ℤ)
    (hP : ∀ k, P k = if (intervalCount k).Prime then 1 else 0)
    (hS : ∀ m, S m = if 0 < m ∧ IsSquare (intervalCount m) then 1 else 0) :
    (∑ i ∈ range (t + 1),
      (P (2 * i) + P (2 * i + 1)) * (S (2 * (t - i)) + S (2 * (t - i) + 1))) =
    2 * (a (2 * t + 1) : ℤ) + ∑ i ∈ range (t + 1),
      (P (2 * i) - P (2 * i + 1)) * (S (2 * (t - i)) - S (2 * (t - i) + 1)) := by
  rw [← cross_sum t P S hP hS, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  ring

/-- Away from the zero index, a change in the count requires a prime entering
    or leaving the interval. The new even upper endpoint is composite. -/
lemma change_requires_endpoint {k : ℕ} (hk : 0 < k)
    (h : intervalCount k ≠ intervalCount (k + 1)) :
    (2 * k + 1).Prime ∨ (k + 1).Prime := by
  have step (v : ℕ) : Nat.primeCounting (v + 1) =
      Nat.primeCounting v + if (v + 1).Prime then 1 else 0 :=
    Nat.count_succ Nat.Prime (v + 1)
  by_contra! hnone
  have evenEnd : ¬ (2 * k + 1 + 1).Prime := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
    exact Nat.not_prime_mul (by decide) (by omega)
  apply h
  unfold intervalCount
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
    step (2 * k + 1), if_neg evenEnd, Nat.add_zero,
    step (2 * k), if_neg hnone.1, Nat.add_zero,
    step k, if_neg hnone.2, Nat.add_zero]

/-- A positive interior correction needs an endpoint prime in each of its two blocks. -/
lemma boundary_support (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (P S : ℕ → ℤ)
    (hP : ∀ k, P k = if (intervalCount k).Prime then 1 else 0)
    (hS : ∀ m, S m = if 0 < m ∧ IsSquare (intervalCount m) then 1 else 0)
    (h : 0 < max ((P (2 * i) - P (2 * i + 1)) * (S (2 * j) - S (2 * j + 1))) 0) :
    ((4 * i + 1).Prime ∨ (2 * i + 1).Prime) ∧
    ((4 * j + 1).Prime ∨ (2 * j + 1).Prime) := by
  constructor
  · rw [show 4 * i = 2 * (2 * i) by omega]
    apply change_requires_endpoint (by omega)
    intro same
    have eqP : P (2 * i) = P (2 * i + 1) := by rw [hP, hP, same]
    simp [eqP] at h
  · rw [show 4 * j = 2 * (2 * j) by omega]
    apply change_requires_endpoint (by omega)
    intro same
    have eqS : S (2 * j) = S (2 * j + 1) := by
      simp [hS, same, show 0 < 2 * j by omega]
    simp [eqS] at h


lemma small_odd : ∀ n ≤ 39, 30 < n → Odd n → 2 ≤ a n := by decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a239430_R1.H2 := by
  intro hmass hbad n hn ho
  by_cases hsmall : n ≤ 39
  · exact small_odd n hsmall hn ho
  obtain ⟨t, ht⟩ := ho
  obtain rfl : n = 2 * t + 1 := by omega
  have ht20 : 20 ≤ t := by omega
  let P := fun k : ℕ => if (intervalCount k).Prime then (1 : ℤ) else 0
  let S := fun m : ℕ => if 0 < m ∧ IsSquare (intervalCount m) then (1 : ℤ) else 0
  let diff := fun i => (P (2 * i) - P (2 * i + 1)) *
    (S (2 * (t - i)) - S (2 * (t - i) + 1))
  let mass := ∑ i ∈ range (t + 1),
    (P (2 * i) + P (2 * i + 1)) * (S (2 * (t - i)) + S (2 * (t - i) + 1))
  have hm : 6 ≤ mass := hmass t ht20
  have hb : 3 * (∑ i ∈ range (t + 1), max (diff i) 0) < 2 * mass := hbad t ht20
  have hid : mass = 2 * (a (2 * t + 1) : ℤ) + ∑ i ∈ range (t + 1), diff i :=
    parity_identity t P S (fun _ => rfl) (fun _ => rfl)
  have hle : (∑ i ∈ range (t + 1), diff i) ≤ ∑ i ∈ range (t + 1), max (diff i) 0 :=
    sum_le_sum fun i _ => le_max_left (diff i) 0
  omega

end OMA.R_oeis_a239430_R1_H2_R1
