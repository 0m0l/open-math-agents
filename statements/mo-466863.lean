import Mathlib

/-!
# Riemann–Hilbert problem via quiver description

Source: https://mathoverflow.net/questions/466863

Fix one adjoint orbit of complex `n × n` residue matrices at each of `m`
distinct poles on the complex projective line. The additive Deligne–Simpson space consists of
tuples in those orbits with sum zero, modulo simultaneous conjugation. For
nonresonant residues, the matching multiplicative space consists of tuples in
the conjugacy classes of `exp(2π i A_j)` with ordered product one, modulo
simultaneous conjugation.

The question asks whether the two quiver descriptions are isomorphic in
general, via Riemann–Hilbert or by another construction. We test existence of
an isomorphism at the level of the displayed orbit sets. A variety
isomorphism would in particular give such a bijection. The pole locations
do not occur in these two descriptions. The order on `Fin m` records the
order of the monodromy factors.
-/

namespace OMA.S_mo_466863

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def conjugate {n : ℕ} (g : (Mat n)ˣ) (A : Mat n) : Mat n :=
  (g : Mat n) * A * (↑(g⁻¹) : Mat n)

def SameOrbit {n : ℕ} (A B : Mat n) : Prop :=
  ∃ g : (Mat n)ˣ, conjugate g A = B

def SameTupleOrbit {n m : ℕ} (A B : Fin m → Mat n) : Prop :=
  ∃ g : (Mat n)ˣ, ∀ j, conjugate g (A j) = B j

/-- Nonresonance excludes a nonzero integer difference between eigenvalues. -/
def Nonresonant {n : ℕ} (A : Mat n) : Prop :=
  ∀ a ∈ spectrum ℂ A, ∀ b ∈ spectrum ℂ A, ∀ k : ℤ, a - b = (k : ℂ) → k = 0

noncomputable def localExponential {n : ℕ} (A : Mat n) : Mat n :=
  NormedSpace.exp ((2 * (Real.pi : ℂ) * Complex.I) • A)

def AdditiveTuples {n m : ℕ} (A : Fin m → Mat n) :=
  {B : Fin m → Mat n // (∀ j, SameOrbit (A j) (B j)) ∧ ∑ j, B j = 0}

def MultiplicativeTuples {n m : ℕ} (A : Fin m → Mat n) :=
  {M : Fin m → (Mat n)ˣ //
    (∀ j, SameOrbit (localExponential (A j)) (M j : Mat n)) ∧ (List.ofFn M).prod = 1}

def AdditiveSpace {n m : ℕ} (A : Fin m → Mat n) :=
  Quot (fun B C : AdditiveTuples A => SameTupleOrbit B.val C.val)

def MultiplicativeSpace {n m : ℕ} (A : Fin m → Mat n) :=
  Quot (fun M N : MultiplicativeTuples A =>
    SameTupleOrbit (fun j => (M.val j : Mat n)) (fun j => (N.val j : Mat n)))

theorem main :
    ∀ (n m : ℕ), 0 < n → 0 < m → ∀ A : Fin m → Mat n,
      (∀ j, Nonresonant (A j)) →
      Nonempty (AdditiveSpace A ≃ MultiplicativeSpace A) := by
  sorry

end OMA.S_mo_466863
