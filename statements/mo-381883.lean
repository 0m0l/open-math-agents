import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Regular

/-!
# MathOverflow 381883: Can we bound `2^(ℵ_ω)` without pcf theory?

Reference: https://mathoverflow.net/questions/381883

We formalize the core PCF-free ZFC cardinal arithmetic theory governing `2^(ℵ_ω)` when `ℵ_ω` is
a strong limit cardinal, together with PCF-free covering and tame-forcing bounds:
1. Cofinality and strong-limit characterization of `ℵ_ω`: `cf(ℵ_ω) = ℵ_0`, and `ℵ_ω` is a strong
   limit cardinal iff `2^(ℵ_n) < ℵ_ω` for all `n : ℕ`.
2. König's theorem lower bound: `ℵ_ω < cf(2^(ℵ_ω))` and `ℵ_(ω + 1) ≤ 2^(ℵ_ω)`.
3. Bukovský–Tarski singular cardinal reduction: unconditionally `2^(ℵ_ω) = ∏_{n : ℕ} 2^(ℵ_n)`,
   and when `ℵ_ω` is a strong limit cardinal, `2^(ℵ_ω) = (ℵ_ω)^(ℵ_0) = ∏_{n : ℕ} ℵ_n`.
4. PCF-free covering bound: if `ℵ_ω` is a strong limit cardinal and `𝒞` is a family of subsets of
   `ω_ω` of cardinality `< ℵ_ω` covering every countable sequence in `ω_ω`, then
   `2^(ℵ_ω) ≤ max (#𝒞) ℵ_ω`.
5. PCF-free tame-forcing nice-name bound: for any forcing poset `P` with `#P ≤ 2^(ℵ_ω)` whose
   antichains all have cardinality `≤ κ ≤ ℵ_ω` (including all small forcings `#P < ℵ_ω` and all
   ccc forcings of size `≤ 2^(ℵ_ω)`), the set of nice `P`-names for subsets of `ω_ω` has
   cardinality `≤ 2^(ℵ_ω)`.
-/

namespace OMA.S_mo_381883

/-- The first singular cardinal `ℵ_ω`. -/
noncomputable abbrev alephOmega : Cardinal.{0} := Cardinal.aleph.{0} Ordinal.omega0

/-- A forcing antichain in a poset `(P, ≤)` is a subset of pairwise incompatible elements. -/
def IsForcingAntichain {P : Type 0} [Preorder P] (A : Set P) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ ∃ r : P, r ≤ p ∧ r ≤ q

/-- A nice `P`-name for a subset of `ω_ω` assigns a forcing antichain of `P` to each `α < ω_ω`. -/
abbrev NiceName (P : Type 0) [Preorder P] : Type 1 :=
  Set.Iio alephOmega.ord → { A : Set P // IsForcingAntichain A }

/-- Core PCF-free ZFC theorems and tame-forcing bounds on `2^(ℵ_ω)`. -/
theorem main :
    (alephOmega.ord.cof = Cardinal.aleph0.{0} ∧
      (Cardinal.IsStrongLimit alephOmega ↔ ∀ n : ℕ, 2 ^ Cardinal.aleph.{0} n < alephOmega)) ∧
    (alephOmega < ((2 : Cardinal.{0}) ^ alephOmega).ord.cof ∧
      Cardinal.aleph.{0} (Ordinal.omega0 + 1) ≤ 2 ^ alephOmega) ∧
    (2 ^ alephOmega = Cardinal.prod (fun n : ℕ => 2 ^ Cardinal.aleph.{0} n) ∧
      (Cardinal.IsStrongLimit alephOmega →
        2 ^ alephOmega = alephOmega ^ Cardinal.aleph0.{0} ∧
        alephOmega ^ Cardinal.aleph0.{0} = Cardinal.prod (fun n : ℕ => Cardinal.aleph.{0} n))) ∧
    (Cardinal.IsStrongLimit alephOmega →
      ∀ 𝒞 : Set (Set (Set.Iio alephOmega.ord)),
        (∀ S ∈ 𝒞, Cardinal.mk S < Cardinal.lift.{1, 0} alephOmega) →
        (∀ f : ℕ → Set.Iio alephOmega.ord, ∃ S ∈ 𝒞, Set.range f ⊆ S) →
        Cardinal.lift.{1, 0} (2 ^ alephOmega) ≤
          max (Cardinal.mk 𝒞) (Cardinal.lift.{1, 0} alephOmega)) ∧
    (∀ (P : Type 0) [Preorder P] (κ : Cardinal.{0}),
      κ ≤ alephOmega →
      Cardinal.mk P ≤ 2 ^ alephOmega →
      (∀ A : Set P, IsForcingAntichain A → Cardinal.mk A ≤ κ) →
      Cardinal.mk (NiceName P) ≤ Cardinal.lift.{1, 0} (2 ^ alephOmega)) := by
  sorry

end OMA.S_mo_381883
