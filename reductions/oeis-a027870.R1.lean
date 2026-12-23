import OMAStatements.S_oeis_a027870

/-!
A027870. Separate the last 2t decimal places of 2^n from the prefix.
Compute the suffix modulo 100^t and put a 1 on its left to keep any
padding zeros. In an interval of 5^(2t-1) consecutive exponents, only
2^x * 24^t candidates at most survive the test of having at most x zeros
in the suffix. Thus for fixed x the proportion to check tends to zero.

The remaining step concerns only the prefixes of the surviving exponents.
As x ranges over all bounds, eventual prefix growth on these lists is
also necessary for the conjecture. Indeed, a survivor with at most x
prefix zeros has at most 2x zeros in total.
-/

namespace OMA.R_oeis_a027870_R1
open Finset

/-- Uniform bound for the suffix test, and coverage of all possible exceptions. -/
def H1 : Prop :=
  let Z := fun r : ℕ => ((Nat.digits 10 r).filter (· = 0)).length
  ∀ t x L : ℕ, 7*t ≤ L →
    let S := (Ico L (L+5^(2*t-1))).filter fun n => Z (2^n % 100^t + 100^t) ≤ x
    S.card ≤ 2^x * 24^t ∧
    ∀ n ∈ Ico L (L+5^(2*t-1)), Z (2^n) ≤ x → n ∈ S ∧ Z (2^n / 100^t) ≤ x

/-- Eventual growth of the prefix zero count on the sparse candidate lists. -/
def H2 : Prop :=
  let Z := fun r : ℕ => ((Nat.digits 10 r).filter (· = 0)).length
  ∀ x : ℕ, ∃ T : ℕ, ∀ t ≥ T,
    let S := (Ico (7*t) (7*t+5^(2*t-1))).filter fun n => Z (2^n % 100^t + 100^t) ≤ x
    ∀ n ∈ (S.sort (· ≤ ·)).take (2^x * 24^t), x < Z (2^n / 100^t)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a027870.main := by
  intro sieve grow x
  obtain ⟨T,hT⟩ := grow x
  refine (Set.finite_Iio (7*(T+2))).subset ?_
  intro n hn
  change OMA.S_oeis_a027870.a n = x at hn
  change n < 7*(T+2)
  by_contra! h
  let t := n/7
  have ht : T+2 ≤ t := by unfold t; omega
  have hsize : 25 ≤ (5:ℕ)^(2*t-1) :=
    Nat.pow_le_pow_right (by decide : 0 < (5:ℕ)) (show 2 ≤ 2*t-1 by omega)
  have hr : n ∈ Ico (7*t) (7*t+5^(2*t-1)) := by
    apply mem_Ico.mpr
    have hu : 7*t ≤ n ∧ n < 7*t+7 := by unfold t; omega
    omega
  obtain ⟨hcard,hcover⟩ := sieve t x (7*t) le_rfl
  obtain ⟨hm,hle⟩ := hcover n hr hn.le
  have hp := hT t (by omega)
  dsimp only at hp
  rw [List.take_of_length_le (by rw [Finset.length_sort]; exact hcard)] at hp
  exact (hp n (by rw [Finset.mem_sort]; exact hm)).not_ge hle

end OMA.R_oeis_a027870_R1
