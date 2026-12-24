import Mathlib

/-!
# Local Class Group, Divisorial Ideals, and `ℚ`-Factoriality

Source: https://arxiv.org/abs/1804.02424
Antonella Grassi and Timo Weigand, *On topological invariants of algebraic threefolds with
(`ℚ`-factorial) singularities* (`TopologicalInvariantsGrassiWeigand.tex`), Section 3.1
(`FQFAF`, Proposition `BerltramettiOdettiFossumStorch` and the remark following it).

What is stated:
Let `A : Type` be an integral domain (`[CommRing A] [IsDomain A]`) and `K : Type` a field
of fractions of `A` (`[Field K] [Algebra A K] [IsFractionRing A K]`). For fractional ideals
`I : FractionalIdeal A⁰ K`, define `divDual I := 1 / I`, `divClose I := divDual (divDual I)`,
and `IsDivisorial I := I ≠ 0 ∧ divClose I = I`.
1. (Invertible ideals are divisorial; over a local domain, invertible implies principal.)
   - For every `I : (FractionalIdeal A⁰ K)ˣ`, `divDual (I : FractionalIdeal A⁰ K) = (I⁻¹ : _)`
     and `IsDivisorial (I : FractionalIdeal A⁰ K)`.
   - If `[IsLocalRing A]`, every `I : (FractionalIdeal A⁰ K)ˣ` is principal
     (`I ∈ (toPrincipalIdeal A K).range`), and consequently `Subsingleton (ClassGroup A)`.
2. (Proposition `BerltramettiOdettiFossumStorch`.) For any local integral domain `A` with
   fraction field `K` and any family `W : Set (FractionalIdeal A⁰ K)` of divisorial ideals
   containing `1` and all invertible fractional ideals, closed under the divisorial product
   `I ⋆ J := divClose (I * J)`, and closed under `divDual` with `divClose (I * divDual I) = 1`
   (the group `WDiv(A)` of Weil divisors, e.g., for a local Noetherian normal domain):
   There exist a `CommGroup` structure on `↥W` with multiplication `(I, J) ↦ divClose (I * J)`
   and identity `1`, and subgroups `prinSub ≤ cartierSub` of `↥W` consisting respectively of
   principal and invertible fractional ideals, such that `cartierSub = prinSub`,
   `Nonempty (↥W ⧸ prinSub ≃* ↥W ⧸ cartierSub)` (i.e., `Cl(A) ≃* WDiv(A) / Div(A)`),
   `(∀ x : ↥W ⧸ prinSub, ∃ n : ℕ, 0 < n ∧ x ^ n = 1) ↔
    (∀ x : ↥W ⧸ cartierSub, ∃ n : ℕ, 0 < n ∧ x ^ n = 1)` and
   `↔ (∀ I : ↥W, ∃ n : ℕ, 0 < n ∧ IsUnit (I ^ n).1)` (every Weil divisor is `ℚ`-Cartier),
   and `Subsingleton (↥W ⧸ prinSub) ↔ Subsingleton (↥W ⧸ cartierSub)` and
   `↔ (∀ I : ↥W, IsUnit I.1)` (every Weil divisor is Cartier).
3. (Rational tensor product characterization of torsion.) For any abelian group `M`,
   `(∀ x : M, ∃ n : ℕ, 0 < n ∧ n • x = 0) ↔ Subsingleton (TensorProduct ℤ ℚ M)`.
   (Note: in the sentence immediately after `prop:BerltramettiOdettiFossumStorch`, the paper
   writes that `WDiv(A)_ℚ / Div(A)_ℚ` is torsion; for `ℚ`-vector spaces being torsion is
   equivalent to vanishing, which holds iff `WDiv(A) / Div(A)` is torsion.)

Not stated:
- Geometric varieties, resolution of singularities, analytic/henselian local rings,
  Noetherianity implying that all divisorial ideals of a normal domain form a group
  (the group property of `W` is assumed as a hypothesis in (2)), Proposition `hartshorne1`,
  Corollary `hartshorne2`, Milnor/Tyurina formulas, and Srinivas's Appendix (`Lefschetz`).

Credit: @yhay81
-/

namespace OMA.S_arxiv_1804_02424

open scoped nonZeroDivisors

noncomputable def divDual {A K : Type} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] (I : FractionalIdeal A⁰ K) : FractionalIdeal A⁰ K :=
  1 / I

noncomputable def divClose {A K : Type} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] (I : FractionalIdeal A⁰ K) : FractionalIdeal A⁰ K :=
  divDual (divDual I)

def IsDivisorial {A K : Type} [CommRing A] [IsDomain A] [Field K]
    [Algebra A K] [IsFractionRing A K] (I : FractionalIdeal A⁰ K) : Prop :=
  I ≠ 0 ∧ divClose I = I

def MainClaim : Prop :=
  (∀ (A K : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K],
    (∀ I : (FractionalIdeal A⁰ K)ˣ,
      divDual (I : FractionalIdeal A⁰ K) = ((I⁻¹ : (FractionalIdeal A⁰ K)ˣ) : FractionalIdeal A⁰ K) ∧
      IsDivisorial (I : FractionalIdeal A⁰ K)) ∧
    (∀ [IsLocalRing A],
      (∀ I : (FractionalIdeal A⁰ K)ˣ, I ∈ (toPrincipalIdeal A K).range) ∧
      Subsingleton (ClassGroup A))) ∧
  (∀ (A K : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [Field K]
    [Algebra A K] [IsFractionRing A K] (W : Set (FractionalIdeal A⁰ K)),
    (∀ I ∈ W, IsDivisorial I) →
    (1 : FractionalIdeal A⁰ K) ∈ W →
    (∀ I ∈ W, ∀ J ∈ W, divClose (I * J) ∈ W) →
    (∀ I ∈ W, divDual I ∈ W ∧ divClose (I * divDual I) = 1) →
    (∀ I : (FractionalIdeal A⁰ K)ˣ, (I : FractionalIdeal A⁰ K) ∈ W) →
    ∃ (inst : CommGroup ↥W),
      let _ := inst
      (∀ I J : ↥W, (I * J).1 = divClose (I.1 * J.1)) ∧
      ((1 : ↥W).1 = (1 : FractionalIdeal A⁰ K)) ∧
      ∃ (prinSub cartierSub : Subgroup ↥W),
        (∀ I : ↥W, I ∈ prinSub ↔ ∃ x : Kˣ, I.1 = FractionalIdeal.spanSingleton A⁰ (x : K)) ∧
        (∀ I : ↥W, I ∈ cartierSub ↔ IsUnit I.1) ∧
        prinSub ≤ cartierSub ∧
        cartierSub = prinSub ∧
        Nonempty (↥W ⧸ prinSub ≃* ↥W ⧸ cartierSub) ∧
        ((∀ x : ↥W ⧸ prinSub, ∃ n : ℕ, 0 < n ∧ x ^ n = 1) ↔
         (∀ x : ↥W ⧸ cartierSub, ∃ n : ℕ, 0 < n ∧ x ^ n = 1)) ∧
        ((∀ x : ↥W ⧸ prinSub, ∃ n : ℕ, 0 < n ∧ x ^ n = 1) ↔
         (∀ I : ↥W, ∃ n : ℕ, 0 < n ∧ IsUnit (I ^ n).1)) ∧
        (Subsingleton (↥W ⧸ prinSub) ↔ Subsingleton (↥W ⧸ cartierSub)) ∧
        (Subsingleton (↥W ⧸ prinSub) ↔ ∀ I : ↥W, IsUnit I.1)) ∧
  (∀ (M : Type) [AddCommGroup M],
    (∀ x : M, ∃ n : ℕ, 0 < n ∧ n • x = 0) ↔ Subsingleton (TensorProduct ℤ ℚ M))

theorem main : MainClaim := by sorry

end OMA.S_arxiv_1804_02424
