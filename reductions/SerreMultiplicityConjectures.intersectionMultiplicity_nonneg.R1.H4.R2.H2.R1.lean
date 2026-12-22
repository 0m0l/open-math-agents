import OMAReductions.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R2
import Mathlib

-- Reduction SerreMultiplicityConjectures.intersectionMultiplicity_nonneg.R1.H4.R2.H2.R1 of step SerreMultiplicityConjectures.intersectionMultiplicity_nonneg.R1.H4.R2.H2
-- Credit: @fufuminiuno-create

namespace OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R2_H2_R1

/-
For a regular local ring the span rank of the maximal ideal equals its dimension.
First pass to finite modifications admitting two regular elements in succession.
The first step asks for preservation of the Euler characteristic and a support bound,
without any sign assertion. Keep the injections and both finite cokernels in the
comparison problems. They distinguish these models from arbitrary modules of depth two.

The cutoff removes four degrees. At dimension four no comparison is needed.
At dimension five there is a single possible correction to the tensor length.
Only in higher dimensions must we compare two groups of terms.

Based on the author's earlier depth modification and finite Tor calculations
(desk notes #2630735, #2631852 and #2632821). The parent split is by haiyu-nb.
The degree-zero equivalence below follows the Tor API of ppleskov and hafidh561
(zq4, Apache-2.0) and the Formal Conjectures definition of intersection multiplicity.
-/

open IsLocalRing Module Ideal TensorProduct Function RingTheory.Sequence
open CategoryTheory MonoidalCategory

/-- Finite modifications with a common support bound. -/
def H1 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
    P ≠ ⊥ → Q ≠ ⊥ →
    IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
    ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) = ringKrullDim S →
    ¬ P.IsPrincipal → ¬ Q.IsPrincipal →
    ∃ m : ℕ, (maximalIdeal S).spanFinrank = m + 4 ∧
    ∃ (X Y : Type) (_ : AddCommGroup X) (_ : Module S X) (_ : Module.Finite S X)
      (_ : AddCommGroup Y) (_ : Module S Y) (_ : Module.Finite S Y)
      (f : (S ⧸ P) →ₗ[S] X) (g : (S ⧸ Q) →ₗ[S] Y),
      Injective f ∧ Injective g ∧
      IsFiniteLength S (X ⧸ LinearMap.range f) ∧ IsFiniteLength S (Y ⧸ LinearMap.range g) ∧
      (∃ xs : List S, xs.length = 2 ∧ (∀ x ∈ xs, x ∈ maximalIdeal S) ∧ IsWeaklyRegular X xs) ∧
      (∃ ys : List S, ys.length = 2 ∧ (∀ y ∈ ys, y ∈ maximalIdeal S) ∧ IsWeaklyRegular Y ys) ∧
      IsFiniteLength S (X ⊗[S] Y) ∧
      (∀ i, IsFiniteLength S (((Tor (ModuleCat.{0} S) i).obj (ModuleCat.of S X)).obj
        (ModuleCat.of S Y))) ∧
      (∀ i : ℕ, m < i → Subsingleton (((Tor (ModuleCat.{0} S) i).obj
        (ModuleCat.of S X)).obj (ModuleCat.of S Y))) ∧
      intersectionMultiplicity S (S ⧸ P) (S ⧸ Q) = intersectionMultiplicity S X Y

/-- Dimension five. Compare the first Tor with the tensor product. -/
def H2 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
    P ≠ ⊥ → Q ≠ ⊥ →
    IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
    ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) = ringKrullDim S →
    ¬ P.IsPrincipal → ¬ Q.IsPrincipal →
    (maximalIdeal S).spanFinrank = 5 →
    ∀ (X Y : Type) (_ : AddCommGroup X) (_ : Module S X) (_ : Module.Finite S X)
      (_ : AddCommGroup Y) (_ : Module S Y) (_ : Module.Finite S Y)
      (f : (S ⧸ P) →ₗ[S] X) (g : (S ⧸ Q) →ₗ[S] Y),
      Injective f → Injective g →
      IsFiniteLength S (X ⧸ LinearMap.range f) → IsFiniteLength S (Y ⧸ LinearMap.range g) →
      (∃ xs : List S, xs.length = 2 ∧ (∀ x ∈ xs, x ∈ maximalIdeal S) ∧ IsWeaklyRegular X xs) →
      (∃ ys : List S, ys.length = 2 ∧ (∀ y ∈ ys, y ∈ maximalIdeal S) ∧ IsWeaklyRegular Y ys) →
      IsFiniteLength S (X ⊗[S] Y) →
      (∀ i, IsFiniteLength S (((Tor (ModuleCat.{0} S) i).obj (ModuleCat.of S X)).obj
        (ModuleCat.of S Y))) →
      (length S (((Tor (ModuleCat.{0} S) 1).obj (ModuleCat.of S X)).obj
        (ModuleCat.of S Y))).toNat ≤ (length S (X ⊗[S] Y)).toNat

/-- Dimension at least six. Compare the odd and even Tor lengths. -/
def H3 : Prop :=
  ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] [IsAdicComplete (maximalIdeal S) S]
    (P Q : Ideal S) [P.IsPrime] [Q.IsPrime],
    P ≠ ⊥ → Q ≠ ⊥ →
    IsFiniteLength S ((S ⧸ P) ⊗[S] (S ⧸ Q)) →
    ringKrullDim (S ⧸ P) + ringKrullDim (S ⧸ Q) = ringKrullDim S →
    ¬ P.IsPrincipal → ¬ Q.IsPrincipal →
    ∀ m : ℕ, 2 ≤ m → (maximalIdeal S).spanFinrank = m + 4 →
    ∀ (X Y : Type) (_ : AddCommGroup X) (_ : Module S X) (_ : Module.Finite S X)
      (_ : AddCommGroup Y) (_ : Module S Y) (_ : Module.Finite S Y)
      (f : (S ⧸ P) →ₗ[S] X) (g : (S ⧸ Q) →ₗ[S] Y),
      Injective f → Injective g →
      IsFiniteLength S (X ⧸ LinearMap.range f) → IsFiniteLength S (Y ⧸ LinearMap.range g) →
      (∃ xs : List S, xs.length = 2 ∧ (∀ x ∈ xs, x ∈ maximalIdeal S) ∧ IsWeaklyRegular X xs) →
      (∃ ys : List S, ys.length = 2 ∧ (∀ y ∈ ys, y ∈ maximalIdeal S) ∧ IsWeaklyRegular Y ys) →
      IsFiniteLength S (X ⊗[S] Y) →
      (∀ i, IsFiniteLength S (((Tor (ModuleCat.{0} S) i).obj (ModuleCat.of S X)).obj
        (ModuleCat.of S Y))) →
      let L := fun i : ℕ => ((length S (((Tor (ModuleCat.{0} S) i).obj
        (ModuleCat.of S X)).obj (ModuleCat.of S Y))).toNat : ℤ)
      (∑ i ∈ Finset.range (m+1) with ¬ Even i, L i) ≤
        ∑ i ∈ Finset.range (m+1) with Even i, L i

lemma parity_sum (s : Finset ℕ) (L : ℕ → ℤ) :
    (∑ i ∈ s, (-1 : ℤ)^i * L i) =
    (∑ i ∈ s with Even i, L i) - ∑ i ∈ s with ¬ Even i, L i := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : Even i
  · simp [h, h.neg_one_pow]
  · have ho : Odd i := Nat.not_even_iff_odd.mp h
    simp [h, ho.neg_one_pow]

-- Adapted from the finite-support argument of the earlier depth calculation.
lemma truncate_tor (S : Type) [CommRing S] (X Y : Type)
    [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y] (m : ℕ)
    (hv : ∀ i : ℕ, m < i → Subsingleton (((Tor (ModuleCat.{0} S) i).obj
      (ModuleCat.of S X)).obj (ModuleCat.of S Y))) :
    intersectionMultiplicity S X Y =
      ∑ i ∈ Finset.range (m+1), (-1 : ℤ)^i *
        ((length S (((Tor (ModuleCat.{0} S) i).obj (ModuleCat.of S X)).obj
          (ModuleCat.of S Y))).toNat : ℤ) := by
  unfold intersectionMultiplicity
  apply finsum_eq_sum_of_support_subset
  intro i hi
  simp only [mem_support, ne_eq, Finset.mem_coe, Finset.mem_range] at hi ⊢
  by_contra hn
  have := hv i (by omega)
  apply hi
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d81731e408fc0bd453ec21da05d0816f8028df27/proofs/SerreMultiplicityConjectures.intersectionMultiplicity_nonneg.R1.H2.lean (via LTS Wiki)
lemma tor_zero_length (S : Type) [CommRing S] (X Y : Type)
    [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y] :
    length S (((Tor (ModuleCat.{0} S) 0).obj (ModuleCat.of S X)).obj
      (ModuleCat.of S Y)) = length S (X ⊗[S] Y) := by
  let e : (((Tor (ModuleCat.{0} S) 0).obj (ModuleCat.of S X)).obj
      (ModuleCat.of S Y)) ≃ₗ[S] (X ⊗[S] Y) :=
    (((tensoringLeft (ModuleCat.{0} S)).obj (ModuleCat.of S X)).leftDerivedZeroIsoSelf.app
      (ModuleCat.of S Y)).toLinearEquiv
  exact e.length_eq

theorem main : H1 → H2 → H3 → OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R2.H2 := by
  intro model five higher S _ _ _ P Q _ _ hp hq hf hd hnp hnq
  obtain ⟨m, hm, X, Y, _, _, finX, _, _, finY, f, g, hi, hj, hc, he, hx, hy, ht, hl, hv, eq⟩ :=
    model S P Q hp hq hf hd hnp hnq
  rw [eq, truncate_tor S X Y m hv]
  match m with
  | 0 =>
    rw [Finset.sum_range_one, pow_zero, one_mul]
    exact Int.natCast_nonneg _
  | 1 =>
    have h := five S P Q hp hq hf hd hnp hnq hm X Y _ _ finX _ _ finY f g hi hj hc he hx hy ht hl
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, one_mul, pow_one,
      neg_one_mul, ← sub_eq_add_neg, tor_zero_length]
    exact sub_nonneg.mpr (Int.ofNat_le.mpr h)
  | n + 2 =>
    rw [parity_sum]
    exact sub_nonneg.mpr (higher S P Q hp hq hf hd hnp hnq (n+2) (by omega) hm
      X Y _ _ finX _ _ finY f g hi hj hc he hx hy ht hl)

end OMA.R_SerreMultiplicityConjectures_intersectionMultiplicity_nonneg_R1_H4_R2_H2_R1
