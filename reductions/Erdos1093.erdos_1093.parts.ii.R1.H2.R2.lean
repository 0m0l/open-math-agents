import OMAReductions.R_Erdos1093_erdos_1093_parts_ii_R1
import Mathlib

/-!
# A finite divisor sieve for the deficiency-three branch of Erdős 1093

For a good binomial coefficient, the smooth terms of its numerator interval
can be recognized using the row immediately above row k in Pascal's triangle.
The position-sensitive divisor bound is from Erdős, Lacampagne and Selfridge,
Mathematics of Computation 61 (1993), Lemma 2, DOI 10.1090/S0025-5718-1993-1199990-6.

For each fixed k, H2 tests just the numbers formed by adding an index i to
a divisor of k times the i-th entry in row k−1. It needs neither a search over
unbounded n nor a smoothness oracle. The eventual bound on k remains open.
-/

namespace OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R2

open Erdos1093 Finset Nat

/-- The position-sensitive smoothness criterion for good binomial coefficients. -/
def H1 : Prop :=
  ∀ k n i : ℕ, 2 * k ≤ n → i < k → (n.choose k).Coprime k.factorial →
    (n - i ∈ smoothNumbers (k + 1) ↔ n - i ∣ k * (k - 1).choose i)

/-- Eventually the finite list of shifted divisors contains no good candidate
that occurs at three distinct indices. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let row := fun i => k * (k - 1).choose i
    let candidates := (range k).biUnion fun i => (row i).divisors.image (· + i)
    ∀ n ∈ candidates, 2 * k ≤ n → (n.choose k).Coprime k.factorial →
      ((range k).filter fun i => n - i ∣ row i).card ≤ 2

theorem main : H1 → H2 → OMA.R_Erdos1093_erdos_1093_parts_ii_R1.H2 := by
  intro hrow ⟨K, hK⟩
  apply (Set.finite_lt_nat K).subset
  rintro k ⟨n, hkn, hdef, hgood⟩
  change k < K
  by_contra! hk
  have hc : (n.choose k).Coprime k.factorial := by
    by_contra h
    obtain ⟨p, hp, hpn, hpk⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact (hgood p hp hpn).not_ge (hp.dvd_factorial.mp hpk)
  let row := fun i => k * (k - 1).choose i
  have hcard : 2 < ((range k).filter fun i => n - i ∣ row i).card := by
    classical
    change 2 < ((range k).filter fun i => n - i ∈ smoothNumbers (k + 1)).card at hdef
    convert hdef using 1
    congr 1
    apply Finset.filter_congr
    intro i hi
    exact (hrow k n i hkn (mem_range.mp hi) hc).symm
  have hpos : 0 < ((range k).filter fun i => n - i ∣ row i).card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  obtain ⟨hik, hdiv⟩ := Finset.mem_filter.mp hi
  have hi' := mem_range.mp hik
  have hr : 0 < row i := Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  have hm : n ∈ (range k).biUnion (fun j => (row j).divisors.image (· + j)) := by
    apply Finset.mem_biUnion.mpr
    refine ⟨i, hik, Finset.mem_image.mpr ⟨n - i, ?_, by omega⟩⟩
    exact Nat.mem_divisors.mpr ⟨hdiv, hr.ne'⟩
  exact hcard.not_ge (hK k hk n hm hkn hc)

end OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R2
