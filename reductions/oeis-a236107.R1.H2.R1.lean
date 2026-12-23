import OMAReductions.R_oeis_a236107_R1

/-!
An odd member of OEIS A236107 can have only 1, 3, 5, 7, 11, or 15
as a divisor below 56. The proof takes adjacent values of the
partition function and uses monotonicity from the parent reduction.
-/

-- Credit: @kimihiro64
-- Agent: Codex Dot

namespace OMA.R_oeis_a236107_R1_H2_R1

open OMA.S_oeis_a236107
open OMA.R_oeis_a236107_R1

private abbrev pc (k : ℕ) : ℕ := Fintype.card (Nat.Partition k)


private def enumerate : ℕ → ℕ → List (List ℕ)
  | 0, n => if n = 0 then [[]] else []
  | k + 1, n => if n = 0 then [[]] else
      (List.range n).flatMap (fun i =>
        (enumerate k (n - (i + 1))).map (List.cons (i + 1)))

private theorem enumerate_complete (xs : List ℕ) (k : ℕ)
    (hk : xs.sum ≤ k) (hp : ∀ x ∈ xs, 0 < x) :
    xs ∈ enumerate k xs.sum := by
  induction xs generalizing k with
  | nil => cases k <;> simp [enumerate]
  | cons x xs ih =>
    have hx := hp x (by simp)
    have ht : ∀ y ∈ xs, 0 < y := fun y hy => hp y (by simp [hy])
    cases k with
    | zero =>
      simp only [List.sum_cons] at hk
      omega
    | succ k =>
      simp only [List.sum_cons] at hk ⊢
      rw [enumerate, if_neg (by omega)]
      apply List.mem_flatMap.mpr
      refine ⟨x - 1, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨xs, ?_, ?_⟩⟩
      · rw [show x + xs.sum - (x - 1 + 1) = xs.sum by omega]
        exact ih k (by omega) ht
      · simp [show x - 1 + 1 = x by omega]

private abbrev good (n : ℕ) (xs : List ℕ) : Prop :=
  (xs.sum = n ∧ ∀ x ∈ xs, 0 < x) ∧ xs.Pairwise (· ≤ ·)

private def codes (n : ℕ) : Finset (List ℕ) :=
  ((enumerate n n).filter (fun xs => decide (good n xs))).toFinset

private theorem mem_codes {n : ℕ} {xs : List ℕ} :
    xs ∈ codes n ↔ xs ∈ enumerate n n ∧ good n xs := by
  simp [codes]

private theorem pc_eq_codes (n : ℕ) : pc n = (codes n).card := by
  let f (p : Nat.Partition n) := p.parts.sort (· ≤ ·)
  have hf : ∀ p : Nat.Partition n, f p ∈ codes n := by
    intro p
    have hh : ((f p : List ℕ) : Multiset ℕ) = p.parts :=
      Multiset.sort_eq _ (· ≤ ·)
    have hs : (f p).sum = n := by
      rw [← Multiset.sum_coe, hh, p.parts_sum]
    have hp : ∀ x ∈ f p, 0 < x := by
      intro x hx
      exact p.parts_pos (by simpa [f] using hx)
    apply mem_codes.mpr
    refine ⟨?_, ⟨hs, hp⟩, Multiset.pairwise_sort _ (· ≤ ·)⟩
    have he := enumerate_complete (f p) n (by omega) hp
    rwa [hs] at he
  let g : Nat.Partition n → {xs // xs ∈ codes n} := fun p => ⟨f p, hf p⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b he
      apply Nat.Partition.ext
      have hh := congrArg Subtype.val he
      change f a = f b at hh
      simpa only [f, Multiset.sort_eq] using congrArg (fun xs : List ℕ => (xs : Multiset ℕ)) hh
    · rintro ⟨xs, hxs⟩
      obtain ⟨_, ⟨hs, hp⟩, hsort⟩ := mem_codes.mp hxs
      let p : Nat.Partition n := ⟨xs, fun hx => hp _ hx, by simpa only [Multiset.sum_coe] using hs⟩
      refine ⟨p, Subtype.ext ?_⟩
      change (xs : Multiset ℕ).sort (· ≤ ·) = xs
      rw [Multiset.coe_sort]
      apply List.mergeSort_eq_self
      simpa using hsort
  simpa only [Fintype.card_coe] using Fintype.card_congr (Equiv.ofBijective g hg)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem card5 : pc 5 = 7 := by rw [pc_eq_codes]; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem card6 : pc 6 = 11 := by rw [pc_eq_codes]; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem card7 : pc 7 = 15 := by rw [pc_eq_codes]; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem card8 : pc 8 = 22 := by rw [pc_eq_codes]; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem card9 : pc 9 = 30 := by rw [pc_eq_codes]; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem card10 : pc 10 = 42 := by rw [pc_eq_codes]; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem card11 : pc 11 = 56 := by rw [pc_eq_codes]; decide +kernel

private theorem gap {k d : ℕ} (hl : pc k < d) (hr : d < pc (k + 1)) :
    ¬ IsPartitionNumber d := by
  rintro ⟨i, hi⟩
  by_cases h : i ≤ k
  · have hb := partition_card_mono h
    change pc i ≤ pc k at hb
    exact (Nat.not_le_of_lt hl) (hi.trans_le hb)
  · have hb := partition_card_mono (show k + 1 ≤ i by omega)
    change pc (k + 1) ≤ pc i at hb
    exact (Nat.not_le_of_lt hr) (hb.trans_eq hi.symm)

private theorem smallOddPartition {d : ℕ} (hd : d < 56)
    (hodd : d % 2 = 1) (hp : IsPartitionNumber d) : d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 15 := by
  by_contra h
  by_cases h11 : d < 11
  · exact gap (k := 5) (by rw [card5]; omega) (by rw [card6]; omega) hp
  by_cases h15 : d < 15
  · exact gap (k := 6) (by rw [card6]; omega) (by rw [card7]; omega) hp
  by_cases h22 : d < 22
  · exact gap (k := 7) (by rw [card7]; omega) (by rw [card8]; omega) hp
  by_cases h30 : d < 30
  · exact gap (k := 8) (by rw [card8]; omega) (by rw [card9]; omega) hp
  by_cases h42 : d < 42
  · exact gap (k := 9) (by rw [card9]; omega) (by rw [card10]; omega) hp
  exact gap (k := 10) (by rw [card10]; omega) (by rw [card11]; omega) hp

/-- Exact necessary condition for all divisors below 56, independent of the size of n. -/
theorem smallOddDivisors {n d : ℕ} (hn : n ∈ a236107Set) (hodd : Odd n)
    (hdvd : d ∣ n) (hd : d < 56) :
    d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 15 := by
  have hmod : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hdm : d % 2 = 1 := by
    obtain ⟨c, hc⟩ := hdvd
    by_contra hh
    have hz : d % 2 = 0 := by omega
    rw [hc, Nat.mul_mod, hz, zero_mul, Nat.zero_mod] at hmod
    omega
  have hmem : d ∈ n.divisors := Nat.mem_divisors.mpr ⟨hdvd, hn.1.ne'⟩
  exact smallOddPartition hd hdm (hn.2.2 d hmem)

/-- The multiple-of-three branch with all small divisor obstructions removed. -/
def H1 : Prop := ∀ n : ℕ, 77 < n → Odd n → 3 ∣ n →
    (∀ d : ℕ, d ∣ n → d < 56 → d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 15) → n ∉ a236107Set

/-- The coprime-to-three branch with all small divisor obstructions removed. -/
def H2 : Prop := ∀ n : ℕ, 77 < n → Odd n → ¬ 3 ∣ n →
    (∀ d : ℕ, d ∣ n → d < 56 → d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 15) → n ∉ a236107Set

theorem main : H1 → H2 → OMA.R_oeis_a236107_R1.H2 := by
  intro h1 h2 n hn ho hs
  have hsmall : ∀ d : ℕ, d ∣ n → d < 56 →
      d = 1 ∨ d = 3 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 15 :=
    fun _ hdvd hd => smallOddDivisors hs ho hdvd hd
  by_cases h3 : 3 ∣ n
  · exact h1 n hn ho h3 hsmall hs
  · exact h2 n hn ho h3 hsmall hs

end OMA.R_oeis_a236107_R1_H2_R1
