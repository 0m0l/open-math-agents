import OMAReductions.R_Erdos1052_erdos_1052_R22
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

/-!
# Split the dyadic bound by the two contributions to the binary budget

Starting from the binary successor of a unitary perfect number, follow suppliers
through simple odd primes. Let C count their dyadic cost and D be the product
sent to repeated odd primes. Exact cancellation gives C + clog₂(D) = a + 1.

H1 asks for a certificate with this budget and two quantitative restrictions on
D: projections at common odd multiples and an explicit two-prime collision.
H2 and H3 ask for bounds on the larger contribution in each of the two regimes.
Both bounds refer to the actual reachability set and actual transfer.
The certificate is independent of the two finiteness hypotheses. The projection
lemmas below also apply to any selected set of rows.

Research notes and the separate witness construction:
https://github.com/steven-khimba/open-math-agents/blob/65518ded608bdc7f192dff3f1065672f1c3c91d1/research/erdos1052/erdos1052-common-multiple-transfer.lean
-/

namespace OMA.R_Erdos1052_erdos_1052_R22_H2_R1

open scoped BigOperators

/-- A common odd multiple of several exponents supplies their seed lcm. -/
theorem seed_lcm_dvd (exponents : Finset ℕ) (c : ℕ)
    (common : ∀ a ∈ exponents, ∃ m : ℕ, Odd m ∧ c = a * m) :
    exponents.lcm (fun a => (2 : ℕ) ^ a + 1) ∣ 2 ^ c + 1 := by
  apply Finset.lcm_dvd
  intro a ha
  obtain ⟨m, hm, rfl⟩ := common a ha
  simpa only [one_pow, pow_mul] using hm.nat_add_dvd_pow_add_pow (2 ^ a) 1

/-- The finite-product comparison when only the rows in `active` still supply copies. -/
theorem projection_identity {α : Type*} [DecidableEq α]
    (active omitted : Finset α) (input : ℚ) (row successor : α → ℚ)
    (disjoint : Disjoint active omitted)
    (row_pos : ∀ p ∈ active ∪ omitted, 0 < row p)
    (successor_pos : ∀ p ∈ omitted, 0 < successor p) :
    (input * (∏ p ∈ active ∪ omitted, successor p) /
        (∏ p ∈ active ∪ omitted, row p)) * (∏ p ∈ omitted, row p / successor p) =
      input * (∏ p ∈ active, successor p) / (∏ p ∈ active, row p) := by
  have active_pos : 0 < ∏ p ∈ active, row p :=
    Finset.prod_pos fun p hp => row_pos p (Finset.mem_union_left _ hp)
  have omitted_pos : 0 < ∏ p ∈ omitted, row p :=
    Finset.prod_pos fun p hp => row_pos p (Finset.mem_union_right _ hp)
  have output_pos : 0 < ∏ p ∈ omitted, successor p :=
    Finset.prod_pos successor_pos
  rw [Finset.prod_union disjoint, Finset.prod_union disjoint, Finset.prod_div_distrib]
  field_simp [active_pos.ne', omitted_pos.ne', output_pos.ne']

/-- Each omitted odd row contributes a factor of at least `3 / 2` when its
recorded odd output divides its successor. This theorem uses the size consequence
of that divisibility, `successor p ≤ (row p + 1) / 2`. -/
theorem projection_lower_bound {α : Type*} [DecidableEq α]
    (active omitted : Finset α) (input : ℚ) (row successor : α → ℚ)
    (disjoint : Disjoint active omitted) (input_nonneg : 0 ≤ input)
    (row_ge : ∀ p ∈ active ∪ omitted, 3 ≤ row p)
    (successor_pos : ∀ p ∈ active ∪ omitted, 0 < successor p)
    (successor_le : ∀ p ∈ omitted, successor p ≤ (row p + 1) / 2) :
    (input * (∏ p ∈ active ∪ omitted, successor p) /
        (∏ p ∈ active ∪ omitted, row p)) * (3 / 2 : ℚ) ^ omitted.card ≤
      input * (∏ p ∈ active, successor p) / (∏ p ∈ active, row p) := by
  have row_pos p hp : 0 < row p := lt_of_lt_of_le (by norm_num) (row_ge p hp)
  rw [← projection_identity active omitted input row successor disjoint row_pos
    (fun p hp => successor_pos p (Finset.mem_union_right _ hp))]
  apply mul_le_mul_of_nonneg_left
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by norm_num) fun p hp => by
      apply (le_div_iff₀ (successor_pos p (Finset.mem_union_right _ hp))).2
      linarith [successor_le p hp, row_ge p (Finset.mem_union_right _ hp)]
  · exact div_nonneg (mul_nonneg input_nonneg (Finset.prod_pos successor_pos).le)
      (Finset.prod_pos row_pos).le

/-- The actual reachable simple rows give the binary budget and transfer estimates. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∃ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p ∈ n.primeFactors.erase 2 ∧ n.factorization p = 1 ∧
        (p ∣ 1 + 2 ^ padicValNat 2 n ∨ ∃ q ∈ S, p ∣ 1 + q)) ∧
    let C := ∑ p ∈ S, (1 + p).factorization 2
    let supply := (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ S, (1 + p)
    let D := ∏ p ∈ (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p),
      p ^ supply.factorization p
    C + Nat.clog 2 D = padicValNat 2 n + 1 ∧
      0 < D ∧ D ≤ 1 + 2 ^ padicValNat 2 n ∧
      (∀ A V : Finset ℕ,
        (∀ a ∈ A, ∃ m : ℕ, Odd m ∧ padicValNat 2 n = a * m) →
        (∀ p ∈ V, p.Prime ∧ p ≠ 2) →
        let seed := A.lcm (fun a => (2 : ℕ) ^ a + 1)
        let part := fun k : ℕ => ∏ p ∈ V, p ^ k.factorization p
        ((part seed : ℚ) * (∏ p ∈ V, (part (1 + p) : ℚ)) /
          (∏ p ∈ V, (p : ℚ))) ≤ D) ∧
      (∀ p q : ℕ, p.Prime → q.Prime → p ≠ 2 → q ≠ 2 →
        p ∣ 1 + 2 ^ padicValNat 2 n → q ∣ 1 + 2 ^ padicValNat 2 n →
        q ∣ 1 + p → p ∣ D ∨ q ^ 2 ∣ D)

/-- Bound the transfer term when it is at least the simple cost. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    ∀ S : Finset ℕ,
      (∀ p, p ∈ S ↔ p ∈ n.primeFactors.erase 2 ∧ n.factorization p = 1 ∧
        (p ∣ 1 + 2 ^ padicValNat 2 n ∨ ∃ q ∈ S, p ∣ 1 + q)) →
    let C := ∑ p ∈ S, (1 + p).factorization 2
    let supply := (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ S, (1 + p)
    let D := ∏ p ∈ (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p),
      p ^ supply.factorization p
    C + Nat.clog 2 D = padicValNat 2 n + 1 → C ≤ Nat.clog 2 D → Nat.clog 2 D ≤ B

/-- Bound the simple cost when it is larger than the transfer term. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    ∀ S : Finset ℕ,
      (∀ p, p ∈ S ↔ p ∈ n.primeFactors.erase 2 ∧ n.factorization p = 1 ∧
        (p ∣ 1 + 2 ^ padicValNat 2 n ∨ ∃ q ∈ S, p ∣ 1 + q)) →
    let C := ∑ p ∈ S, (1 + p).factorization 2
    let supply := (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ S, (1 + p)
    let D := ∏ p ∈ (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p),
      p ^ supply.factorization p
    C + Nat.clog 2 D = padicValNat 2 n + 1 → Nat.clog 2 D < C → C ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R22.H2 := by
  intro hcertificate htransfer hsimple
  obtain ⟨B, hB⟩ := htransfer
  obtain ⟨K, hK⟩ := hsimple
  refine ⟨2 * max B K, ?_⟩
  intro n hn ha _ _ _ _ _
  obtain ⟨S, hrows, hcertificate⟩ := hcertificate n hn
  let C := ∑ p ∈ S, (1 + p).factorization 2
  let supply := (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ S, (1 + p)
  let D := ∏ p ∈ (n.primeFactors.erase 2).filter (fun p => 2 ≤ n.factorization p),
    p ^ supply.factorization p
  have hbudget : C + Nat.clog 2 D = padicValNat 2 n + 1 := hcertificate.1
  by_cases h : C ≤ Nat.clog 2 D
  · have hb : Nat.clog 2 D ≤ B := hB n hn ha S hrows hbudget h
    have hm := Nat.le_max_left B K
    omega
  · have hk : C ≤ K := hK n hn ha S hrows hbudget (Nat.lt_of_not_ge h)
    have hm := Nat.le_max_right B K
    omega

end OMA.R_Erdos1052_erdos_1052_R22_H2_R1
