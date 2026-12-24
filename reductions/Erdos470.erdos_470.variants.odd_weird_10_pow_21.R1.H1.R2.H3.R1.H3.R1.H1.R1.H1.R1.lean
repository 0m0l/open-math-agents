import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1

-- Reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R1.H1.R1.H1.R1
-- Credit: @maxkrut

/-!
For the eight-prime case write a = v₃(n), b = v₅(n). Keep the full
contribution of these two primes and at least one copy of each other
prime. This gives a product budget that an enumeration can test before
considering any higher powers in the remaining six positions.

The first two cases have respectively a fixed third prime and a fixed
power of three. The last two separate b = 2 from b ≥ 3. In each case
the cap on the third prime is stated without the original lookup table.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (n r : ℕ) (ps : List ℕ), n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.sort = 3 :: 5 :: r :: ps → ps.length = 5 →
    r = 43 → 4 ≤ n.factorization 3 → n.factorization 3 ≤ 22 →
    n.factorization 5 = 1 →
    3 ^ n.factorization 3 * (5 ^ n.factorization 5 * (r * ps.prod)) ≤ n →
    n.Pseudoperfect

def H2 : Prop :=
  ∀ (n r : ℕ) (ps : List ℕ), n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.sort = 3 :: 5 :: r :: ps → ps.length = 5 →
    43 ≤ r → r ≤ 47 → n.factorization 3 = 2 →
    2 ≤ n.factorization 5 → n.factorization 5 ≤ 14 →
    (n.factorization 5 = 2 → r = 43) →
    3 ^ n.factorization 3 * (5 ^ n.factorization 5 * (r * ps.prod)) ≤ n →
    n.Pseudoperfect

def H3 : Prop :=
  ∀ (n r : ℕ) (ps : List ℕ), n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.sort = 3 :: 5 :: r :: ps → ps.length = 5 →
    43 ≤ r → r ≤ 71 → 3 ≤ n.factorization 3 → n.factorization 3 ≤ 22 →
    n.factorization 5 = 2 →
    (n.factorization 3 = 3 → r ≤ 59) → (n.factorization 3 = 4 → r ≤ 67) →
    3 ^ n.factorization 3 * (5 ^ n.factorization 5 * (r * ps.prod)) ≤ n →
    n.Pseudoperfect

def H4 : Prop :=
  ∀ (n r : ℕ) (ps : List ℕ), n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) →
    n.primeFactors.sort = 3 :: 5 :: r :: ps → ps.length = 5 →
    43 ≤ r → r ≤ 79 → 3 ≤ n.factorization 3 → n.factorization 3 ≤ 22 →
    3 ≤ n.factorization 5 → n.factorization 5 ≤ 14 →
    (n.factorization 3 = 3 → r ≤ 67) → (n.factorization 3 = 4 → r ≤ 73) →
    3 ^ n.factorization 3 * (5 ^ n.factorization 5 * (r * ps.prod)) ≤ n →
    n.Pseudoperfect

lemma tailBounds (n : ℕ) (xs : List ℕ)
    (lo : ∀ p ∈ xs, 43 ≤ p) (pos : ∀ p ∈ xs, 0 < n.factorization p) :
    43 ^ xs.length ≤ xs.prod ∧
    xs.prod ≤ (xs.map (fun p => p ^ n.factorization p)).prod := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨hl, hu⟩ := ih (fun q h => lo q (List.mem_cons_of_mem _ h))
      (fun q h => pos q (List.mem_cons_of_mem _ h))
    simp only [List.length_cons, List.prod_cons, List.map_cons, pow_succ']
    exact ⟨Nat.mul_le_mul (lo p (by simp)) hl,
      Nat.mul_le_mul (Nat.le_self_pow (ne_of_gt (pos p (by simp))) p) hu⟩

lemma readCap (a b r : ℕ) (ha : 0 < a) (hb : 0 < b) (hr : 43 ≤ r)
    (h : r ≤ (match min a 5, min b 3 with
      | 1, 1 => 17 | 1, 2 => 19 | 1, _ => 23
      | 2, 1 => 31 | 2, 2 => 43 | 2, _ => 47
      | 3, 1 => 41 | 3, 2 => 59 | 3, _ => 67
      | 4, 1 => 43 | 4, 2 => 67 | 4, _ => 73
      | _, 1 => 43 | _, 2 => 71 | _, _ => 79)) :
    2 ≤ a ∧
    (b = 1 → r = 43 ∧ 4 ≤ a) ∧
    (a = 2 → r ≤ 47 ∧ (b = 2 → r = 43)) ∧
    (b = 2 → r ≤ 71 ∧ (a = 3 → r ≤ 59) ∧ (a = 4 → r ≤ 67)) ∧
    (r ≤ 79 ∧ (a = 3 → r ≤ 67) ∧ (a = 4 → r ≤ 73)) := by
  have ea : min a 5 = 1 ∨ min a 5 = 2 ∨ min a 5 = 3 ∨ min a 5 = 4 ∨ min a 5 = 5 := by omega
  have eb : min b 3 = 1 ∨ min b 3 = 2 ∨ min b 3 = 3 := by omega
  rcases ea with h₁ | h₁ | h₁ | h₁ | h₁ <;> rcases eb with h₂ | h₂ | h₂ <;>
    rw [h₁, h₂] at h <;> norm_num at h <;> omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 n r ps hn ho ha hd hc hs hr _ _ hcap
  have len : (n.primeFactors.sort).length = n.primeFactors.card := Finset.length_sort _
  rw [hs, hc] at len
  simp only [List.length_cons] at len
  have hlen : ps.length = 5 := by omega
  have ord := n.primeFactors.sortedLT_sort.pairwise
  rw [hs] at ord
  have tail : ∀ p ∈ r :: ps, 43 ≤ p := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hr
    · exact le_trans hr (Nat.le_of_lt ((List.pairwise_cons.mp
        (List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).2).1 p hp))
  have mem : ∀ p ∈ 3 :: 5 :: r :: ps, p ∈ n.primeFactors := by
    intro p hp
    rw [← hs] at hp
    exact (Finset.mem_sort _).mp hp
  have nz := (Nat.mem_primeFactors.mp (mem 3 (by simp))).2.2
  have pos : ∀ p ∈ 3 :: 5 :: r :: ps, 0 < n.factorization p := by
    intro p hp
    obtain ⟨hprime, hdiv, _⟩ := Nat.mem_primeFactors.mp (mem p hp)
    exact hprime.factorization_pos_of_dvd nz hdiv
  have pa := pos 3 (by simp)
  have pb := pos 5 (by simp)
  obtain ⟨lower, upper⟩ := tailBounds n (r :: ps) tail
    (fun p h => pos p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
  rw [List.length_cons, hlen, List.prod_cons] at lower
  have budget : 3 ^ n.factorization 3 * (5 ^ n.factorization 5 * (r * ps.prod)) ≤ n := by
    have ht := Nat.prod_factorization_pow_eq_self nz
    change (n.primeFactors.val.map (fun x => x ^ n.factorization x)).prod = n at ht
    rw [← Finset.sort_eq n.primeFactors (· ≤ ·), hs, Multiset.map_coe, Multiset.prod_coe,
      List.map_cons, List.map_cons, List.prod_cons, List.prod_cons] at ht
    exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ upper)) (le_of_eq ht)
  obtain ⟨ha2, hb1, haeq, hb2, hall⟩ := readCap _ _ _ pa pb hr hcap
  have cap3 : n.factorization 3 ≤ 22 := by
    by_contra! h
    have hbig := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) h)
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 5) pb) lower)
    exact (by decide : ¬ (3 : ℕ)^23 * (5^1 * 43^6) < 10^21)
      (lt_of_le_of_lt (le_trans hbig budget) hn)
  have cap5 : n.factorization 5 ≤ 14 := by
    by_contra! h
    have hbig := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 3) ha2)
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 5) h) lower)
    exact (by decide : ¬ (3 : ℕ)^2 * (5^15 * 43^6) < 10^21)
      (lt_of_le_of_lt (le_trans hbig budget) hn)
  by_cases b1 : n.factorization 5 = 1
  · exact h1 n r ps hn ho ha hd hs hlen (hb1 b1).1 (hb1 b1).2 cap3 b1 budget
  by_cases a2 : n.factorization 3 = 2
  · exact h2 n r ps hn ho ha hd hs hlen hr (haeq a2).1 a2 (by omega) cap5 (haeq a2).2 budget
  by_cases b2 : n.factorization 5 = 2
  · exact h3 n r ps hn ho ha hd hs hlen hr (hb2 b2).1 (by omega) cap3 b2
      (hb2 b2).2.1 (hb2 b2).2.2 budget
  exact h4 n r ps hn ho ha hd hs hlen hr hall.1 (by omega) cap3 (by omega) cap5
    hall.2.1 hall.2.2 budget

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R1_H1_R1_H1_R1
