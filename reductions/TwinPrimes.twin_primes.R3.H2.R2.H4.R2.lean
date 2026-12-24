import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R2
import Mathlib

-- Credit: @mattdax

/-
# A lower bound involving composites on both sides of a gap of two

Sift the left entry to the tenth root and the right entry to the
seventh root. Require two or three prime factors on the right, counted
with multiplicity. H1 is an upper bound before testing the left entry
for primality. Marking a prime on the right gives a well-distributed
sequence for that sieve. H2 is the open lower bound for a subset where
both entries are composite. It has no signed or logarithmic weights.
-/

namespace OMA.R_TwinPrimes_twin_primes_R3_H2_R2_H4_R2
open Filter Finset ArithmeticFunction
open scoped Classical

/-- Upper count of the whole sifted set with two or three factors on the right. -/
def H1 : Prop :=
  ∀ᶠ x : ℕ in atTop,
    let A := (Ioc x (2*x)).filter (fun n =>
      n+2 ≤ 2*x ∧ x < n.minFac^10 ∧ x < (n+2).minFac^7 ∧
        2 ≤ cardFactors (n+2) ∧ cardFactors (n+2) ≤ 3)
    A.card*Real.log x^2 ≤ 20.43411*x

/-- Lower count of pairs of composites in the same set. -/
def H2 : Prop :=
  ∀ᶠ x : ℕ in atTop,
    let A := (Ioc x (2*x)).filter (fun n =>
      n+2 ≤ 2*x ∧ x < n.minFac^10 ∧ x < (n+2).minFac^7 ∧
        2 ≤ cardFactors (n+2) ∧ cardFactors (n+2) ≤ 3)
    let D := A.filter (fun n => ¬n.Prime)
    16.645*x ≤ D.card*Real.log x^2

theorem main : H1 → H2 → OMA.R_TwinPrimes_twin_primes_R3_H2_R2.H4 := by
  intro h1 h2
  filter_upwards [h1,h2] with x hu hl
  let A := (Ioc x (2*x)).filter (fun n =>
    n+2 ≤ 2*x ∧ x < n.minFac^10 ∧ x < (n+2).minFac^7 ∧
      2 ≤ cardFactors (n+2) ∧ cardFactors (n+2) ≤ 3)
  let B := (Ioc x (2*x)).filter (fun p =>
    p+2 ≤ 2*x ∧ p.Prime ∧ Squarefree (p+2) ∧ x < (p+2).minFac^7)
  let E := B.filter (fun p => 2 ≤ cardFactors (p+2) ∧ cardFactors (p+2) ≤ 3)
  let D := A.filter (fun n => ¬n.Prime)
  have he : E ⊆ A.filter Nat.Prime := by
    intro p hp
    obtain ⟨hb,hk⟩ := mem_filter.mp hp
    obtain ⟨ht,hp,hq,_,hr⟩ := mem_filter.mp hb
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨ht,hp,?_,hr,hk⟩,hq⟩
    rw [Nat.Prime.minFac_eq hq]
    exact (mem_Ioc.mp ht).1.trans_le (Nat.le_self_pow (by decide) _)
  have hm : E.card+D.card ≤ A.card :=
    (Nat.add_le_add_right (card_le_card he) _).trans (card_filter_add_card_filter_not Nat.Prime).le
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hm) (sq_nonneg (Real.log x))
  rw [Nat.cast_add] at hh
  change 16.645*x ≤ D.card*Real.log x^2 at hl
  change E.card*Real.log x^2 ≤ 3.79*x
  linarith only [hl,hh.trans hu,Nat.cast_nonneg (α:=ℝ) x]

end OMA.R_TwinPrimes_twin_primes_R3_H2_R2_H4_R2
