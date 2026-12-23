import OMAReductions.R_OeisA238568_conjecture_1_R2

-- Reduction OeisA238568.conjecture_1.R2.H2.R1 of step OeisA238568.conjecture_1.R2.H2
-- Credit: @NotAnonymous33

namespace OMA.R_OeisA238568_conjecture_1_R2_H2_R1

open Finset

/- Keep complete prime gaps [p i, p (i+1)) below n² for which
n²-(i+1) passes the cube-root test. The hypotheses concern the total
length and signed endpoint discrepancy of this family of gaps.
They use only indexed primes, with no sampling of π at multiples of n.
The two bounds would actually give at least n/(6 floor(log₂ n)) hits. -/

def H1 : Prop :=
  ∀ n : ℕ, 60 < n →
    let p := Nat.nth Nat.Prime
    let J := (range (n^2)).filter fun i =>
      p (i+1) ≤ n^2 ∧ 1 < n^2 - (i+1) ∧ n^2 - (i+1) < (n^2 - (i+1)).minFac^3
    5*n^2 ≤ 6 * Nat.log 2 n * ∑ i ∈ J, (p (i+1) - p i)

def H2 : Prop :=
  ∀ n : ℕ, 60 < n →
    let p := Nat.nth Nat.Prime
    let J := (range (n^2)).filter fun i =>
      p (i+1) ≤ n^2 ∧ 1 < n^2 - (i+1) ∧ n^2 - (i+1) < (n^2 - (i+1)).minFac^3
    6 * Nat.log 2 n * (∑ i ∈ J, (p (i+1) - 1) % n) ≤
      4*n^2 + 6 * Nat.log 2 n * (∑ i ∈ J, (p i - 1) % n)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/mo-313999.R1.lean#L59-L74 (via LTS Wiki)
lemma primeCounting_eq_of_mem_Ico {k x : ℕ}
    (hlo : Nat.nth Nat.Prime k ≤ x) (hhi : x < Nat.nth Nat.Prime (k + 1)) :
    Nat.primeCounting x = k + 1 := by
  rw [Nat.primeCounting, Nat.primeCounting']
  have h1 : Nat.count Nat.Prime (Nat.nth Nat.Prime k + 1) = k + 1 := by
    rw [Nat.count_succ, if_pos (Nat.prime_nth_prime k),
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  have h2 : Nat.count Nat.Prime (Nat.nth Nat.Prime (k + 1)) = k + 1 :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (k + 1)
  have hle1 : k + 1 ≤ Nat.count Nat.Prime (x + 1) := by
    rw [← h1]
    exact Nat.count_monotone Nat.Prime (by omega)
  have hle2 : Nat.count Nat.Prime (x + 1) ≤ k + 1 := by
    rw [← h2]
    exact Nat.count_monotone Nat.Prime (by omega)
  omega

theorem mem_sample {n i k : ℕ} (hn : 0 < n)
    (hk : k ∈ Ioc ((Nat.nth Nat.Prime i - 1) / n)
      ((Nat.nth Nat.Prime (i+1) - 1) / n)) :
    0 < k ∧ k*n < Nat.nth Nat.Prime (i+1) ∧ Nat.primeCounting (k*n) = i+1 := by
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hk
  have hl := (Nat.div_lt_iff_lt_mul hn).mp hlo
  have hu := (Nat.le_div_iff_mul_le hn).mp hhi
  have hpos := Nat.add_two_le_nth_prime (i+1)
  refine ⟨Nat.zero_lt_of_lt hlo, by omega, primeCounting_eq_of_mem_Ico (by omega) (by omega)⟩

theorem gap_identity {n : ℕ} (hn : 0 < n) (J : Finset ℕ) :
    let p := Nat.nth Nat.Prime
    let sample := fun i => Ioc ((p i - 1) / n) ((p (i+1) - 1) / n)
    (∑ i ∈ J, (p (i+1) - p i)) + (∑ i ∈ J, (p i - 1) % n) =
      n * (J.biUnion sample).card + ∑ i ∈ J, (p (i+1) - 1) % n := by
  intro p sample
  have hd : (J : Set ℕ).PairwiseDisjoint sample := by
    intro i _ j _ hne
    apply disjoint_left.mpr
    intro k hi hj
    have h1 := (mem_sample (i := i) hn hi).2.2
    have h2 := (mem_sample (i := j) hn hj).2.2
    exact hne (Nat.succ.inj (h1.symm.trans h2))
  rw [card_biUnion hd, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [sample]
  rw [Nat.card_Ioc, Nat.mul_sub]
  have hp : p i < p (i+1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  have hi : 1 ≤ p i := (Nat.prime_nth_prime i).pos
  have hx := Nat.mod_add_div (p i - 1) n
  have hy := Nat.mod_add_div (p (i+1) - 1) n
  have hdv := Nat.mul_le_mul_left n
    (Nat.div_le_div_right (c := n) (Nat.sub_le_sub_right hp.le 1))
  omega

theorem sample_bound {n L : ℕ} (hn : 0 < n) (J : Finset ℕ)
    (mass : 5*n^2 ≤ 6*L * ∑ i ∈ J, (Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i))
    (drift : 6*L * (∑ i ∈ J, (Nat.nth Nat.Prime (i+1) - 1) % n) ≤
      4*n^2 + 6*L * (∑ i ∈ J, (Nat.nth Nat.Prime i - 1) % n)) :
    n ≤ 6*L * (J.biUnion (fun i => Ioc ((Nat.nth Nat.Prime i - 1) / n)
      ((Nat.nth Nat.Prime (i+1) - 1) / n))).card := by
  have h := congrArg (fun z => 6*L*z) (gap_identity hn J)
  rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc (6*L) n, Nat.mul_comm (6*L) n,
    Nat.mul_assoc n (6*L)] at h
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [← Nat.pow_two]
  omega


theorem rough_lower_bound (mass : H1) (drift : H2) (n : ℕ) (hn : 60 < n) :
    n ≤ 6 * Nat.log 2 n * ((Ico 1 n).filter (fun k =>
      1 < n^2 - Nat.primeCounting (k*n) ∧
      n^2 - Nat.primeCounting (k*n) < (n^2 - Nat.primeCounting (k*n)).minFac^3)).card := by
  have hn0 : 0 < n := by omega
  let p := Nat.nth Nat.Prime
  let J := (range (n^2)).filter fun i =>
    p (i+1) ≤ n^2 ∧ 1 < n^2 - (i+1) ∧ n^2 - (i+1) < (n^2 - (i+1)).minFac^3
  have bound := sample_bound (L := Nat.log 2 n) hn0 J (mass n hn) (drift n hn)
  refine bound.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro k hk
  obtain ⟨i,hi,hki⟩ := mem_biUnion.mp hk
  obtain ⟨hp, hrough⟩ := (mem_filter.mp hi).2
  obtain ⟨hk0,hklt,hπ⟩ := mem_sample (i := i) hn0 hki
  have hkn : k*n < n*n := by simpa only [sq] using hklt.trans_le hp
  have hkn' := lt_of_mul_lt_mul_right hkn (Nat.zero_le n)
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hk0,hkn'⟩, by rw [hπ]; exact hrough⟩

theorem main : H1 → H2 → OMA.R_OeisA238568_conjecture_1_R2.H2 := by
  intro mass drift n hn
  have h := rough_lower_bound mass drift n hn
  exact card_pos.mp (Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by omega : 0 < n) h))

end OMA.R_OeisA238568_conjecture_1_R2_H2_R1
