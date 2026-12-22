import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1
import Mathlib

/-! For sums congruent to two modulo three, separate the analytic Mangoldt mean
from the sparse proper-power error. The weight comparison adapts the sibling
reduction `MathOverflow434111.restricted_prime_number_theorem.variants.even_subsequence.R1.H1.R1`; squares never occur in this class. -/

namespace OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1_H2_R1
open Filter Topology Asymptotics MathOverflow434111
open scoped BigOperators ArithmeticFunction Classical

/-- The raw von Mangoldt weights on the residue class have mean one. -/
def H1 : Prop :=
  Tendsto (fun m : ℕ => (∑ k ∈ Finset.Icc 1 m,
    if S (2*k) % 3 = 2 then Λ (S (2*k)) else 0) / (m : ℝ)) atTop (𝓝 1)

/-- Sparse intersection of the sequence with the proper prime powers. -/
def H2 : Prop :=
  (fun m : ℕ => (((Finset.Icc 1 m).filter (fun k =>
    IsPrimePow (S (2*k)) ∧ ¬ Nat.Prime (S (2*k)) ∧ S (2*k) % 3 = 2)).card : ℝ))
    =o[atTop] (fun m : ℕ => (m : ℝ) / (2 * Real.log m))

/-- Removing the logarithm from bounded nonnegative weights on the even sums. -/
def H3 : Prop :=
  ∀ A : ℕ → ℝ, (∀ k, 1 ≤ k → 0 ≤ A k) →
    (∀ k, 1 ≤ k → A k ≤ Real.log (S (2*k))) →
    (Tendsto (fun m : ℕ => (∑ k ∈ Finset.Icc 1 m, A k) / (m : ℝ)) atTop (𝓝 1) ↔
      (fun m : ℕ => ∑ k ∈ Finset.Icc 1 m, A k / Real.log (S (2*k))) ~[atTop]
        (fun m : ℕ => (m : ℝ) / (2 * Real.log m)))

private theorem weight_error (n : ℕ) :
    ‖(if n % 3 = 2 then Λ n / Real.log n else 0) -
      (if n.Prime ∧ n % 3 = 2 then (1 : ℝ) else 0)‖ ≤
      (if IsPrimePow n ∧ ¬ n.Prime ∧ n % 3 = 2 then (1 : ℝ) else 0) := by
  classical
  by_cases hr : n % 3 = 2
  · by_cases hp : n.Prime
    · have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
      simp [hr, hp, ArithmeticFunction.vonMangoldt_apply_prime hp, hpos.ne']
    · by_cases hpow : IsPrimePow n
      · have hn : 1 < n := hpow.one_lt
        have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
        have hnonneg := div_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n)) hpos.le
        simpa [hr, hp, hpow, Real.norm_eq_abs, abs_of_nonneg hnonneg, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_nonneg hpos.le] using
          (div_le_one hpos).mpr (ArithmeticFunction.vonMangoldt_le_log (n := n))
      · simp [hr, hp, hpow, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow]
  · simp [hr]

theorem raw_mean_iff (hs : H2) (ht : H3) : H1 ↔
    OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1.H2 := by
  classical
  let W (m : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 m,
    if S (2*k) % 3 = 2 then Λ (S (2*k)) / Real.log (S (2*k)) else 0
  let P (m : ℕ) : ℝ := ((Finset.Icc 1 m).filter (fun k =>
    Nat.Prime (S (2*k)) ∧ S (2*k) % 3 = 2)).card
  let E (m : ℕ) : ℝ := ((Finset.Icc 1 m).filter (fun k =>
    IsPrimePow (S (2*k)) ∧ ¬ Nat.Prime (S (2*k)) ∧ S (2*k) % 3 = 2)).card
  have hbound : (W - P) =O[atTop] E := by
    apply IsBigO.of_bound'
    apply Filter.Eventually.of_forall
    intro m
    rw [Pi.sub_apply, show ‖E m‖ = E m by simp [E]]
    dsimp only [W, P, E]
    rw [← Finset.sum_boole, ← Finset.sum_sub_distrib]
    exact (norm_sum_le _ _).trans (by
      simpa only [Finset.sum_boole] using
        (Finset.sum_le_sum (s := Finset.Icc 1 m) (fun k _ => weight_error (S (2*k)))))
  have err := hbound.trans_isLittleO hs
  let A (k : ℕ) : ℝ := if S (2*k) % 3 = 2 then Λ (S (2*k)) else 0
  have ha (k : ℕ) (_ : 1 ≤ k) : 0 ≤ A k := by
    dsimp [A]; split_ifs <;> first | exact ArithmeticFunction.vonMangoldt_nonneg | rfl
  have hb (k : ℕ) (hk : 1 ≤ k) : A k ≤ Real.log (S (2*k)) := by
    dsimp [A]; split_ifs
    · exact ArithmeticFunction.vonMangoldt_le_log
    · apply Real.log_nonneg
      exact_mod_cast (show 1 ≤ S (2*k) by
        have h := Finset.single_le_sum (s := Finset.range (2*k)) (f := Nat.nth Nat.Prime)
          (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (show 0 < 2*k by omega))
        simpa [S, Nat.nth_prime_zero_eq_two] using (Nat.le_trans (by decide : 1 ≤ 2) (by simpa using h)))
  have htransfer : H1 ↔ W ~[atTop] (fun m : ℕ => (m : ℝ) / (2 * Real.log m)) := by
    simpa [H1, W, A, ite_div] using ht A ha hb
  rw [htransfer]
  change _ ↔ P ~[atTop] _
  constructor
  · intro h
    simpa only [sub_sub_cancel] using h.sub_isLittleO err
  · intro h
    simpa only [sub_add_cancel] using err.add_isEquivalent h

theorem main : H1 → H2 → H3 → OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1.H2 :=
  fun hw hs ht => (raw_mean_iff hs ht).mp hw

end OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R1_H2_R1

