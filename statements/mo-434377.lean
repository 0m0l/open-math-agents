import Mathlib

namespace OMA.S_mo_434377

abbrev Lattice (r : ℕ) := Fin r → ℤ

-- Primitive inward normals of a bounded simple polytope with nonempty interior.
def FanRays {r m : ℕ} (v : Fin m → Lattice r) : Prop :=
  (∀ i, ∃ u : Lattice r, v i ⬝ᵥ u = 1) ∧
  ∃ h : Fin m → ℚ,
    let w := fun i j => (v i j : ℚ)
    let P := {x : Fin r → ℚ | ∀ i, -h i ≤ w i ⬝ᵥ x}
    Bornology.IsBounded P ∧
    (∃ x : Fin r → ℚ, ∀ i, -h i < w i ⬝ᵥ x) ∧
    (∀ i, ∃ x ∈ P, -h i = w i ⬝ᵥ x) ∧
    ∀ x ∈ P, LinearIndependent ℚ (fun i : {i // -h i = w i ⬝ᵥ x} => w i.val)

abbrev Laurent (K : Type) [Field K] (r : ℕ) := AddMonoidAlgebra K (Lattice r)

variable {K : Type} [Field K] {r m n : ℕ}

noncomputable def pointIdeal (p : Fin r → Kˣ) : Ideal (Laurent K r) :=
  Ideal.span (Set.range fun j : Fin r =>
    AddMonoidAlgebra.single (Pi.single j 1 : Lattice r) (1 : K) -
    AddMonoidAlgebra.single (0 : Lattice r) (p j : K))

abbrev Ambient (K : Type) [Field K] (m n : ℕ) :=
  AddMonoidAlgebra K (Lattice m × Lattice n)

-- A character u in divisor degree (a,b) has Cox exponents (a + div u,b).
noncomputable def sectionImage (v : Fin m → Lattice r) (a : Lattice m)
    (b : Lattice n) (f : Laurent K r) : Ambient K m n :=
  ∑ u ∈ f.coeff.support, AddMonoidAlgebra.single ((fun i => a i + v i ⬝ᵥ u), b) (f.coeff u)

noncomputable def blowupCox (v : Fin m → Lattice r) (p : Fin n → Fin r → Kˣ) :
    Subalgebra K (Ambient K m n) :=
  Algebra.adjoin K {z | ∃ (a : Lattice m) (b : Lattice n) (f : Laurent K r),
    (∀ u ∈ f.coeff.support, ∀ i, 0 ≤ a i + v i ⬝ᵥ u) ∧
    (∀ j, f ∈ pointIdeal (p j) ^ (-b j).toNat) ∧
    z = sectionImage v a b f}

-- General position is interpreted as genericity over the prime field.
def GeneralPosition (p : Fin n → Fin r → Kˣ) : Prop :=
  ∀ F : MvPolynomial (Fin n × Fin r) ℤ,
    MvPolynomial.map (Int.castRingHom K) F ≠ 0 →
    MvPolynomial.eval (fun ij => (p ij.1 ij.2 : K))
      (MvPolynomial.map (Int.castRingHom K) F) ≠ 0

-- In dimension one, blowing up smooth points leaves the curve unchanged.
theorem main : ∀ r : ℕ, 2 ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (K : Type) [Field K] (m : ℕ) (v : Fin m → Lattice r), FanRays v →
    ∀ p : Fin n → Fin r → Kˣ, GeneralPosition p → ¬ (blowupCox v p).FG := by sorry

end OMA.S_mo_434377
