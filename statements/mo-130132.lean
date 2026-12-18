import Mathlib

/-!
# Casselman–Shalika formula in terms of the Satake parameter

Source: https://mathoverflow.net/questions/130132

Given the explicit spherical Whittaker formula of Casselman and Shalika and the
Weyl character formula, derive the Satake-parameter evaluation for an unramified
principal series of a split connected reductive group. The two formulas are inputs
to this conversion. See Casselman–Shalika, Theorem 5.4, and
https://arxiv.org/abs/math/0309168, Theorem 6.5.1 and its proof.

Use the based root datum of the dual group. Its weight lattice is the coweight
lattice of the original group. Write X^ν for a basis monomial in the complex
group algebra of this lattice. Use the torus representative s of the Satake
parameter in the convention that X^ν specializes to s^ν and the Whittaker
value is taken at π^(-μ), as in Haines–Kottwitz–Prasad.
Here μ is dominant, q is the residue-field size, and the modulus factor
is δ_B(π^μ)^(1/2). The Whittaker character has unramified conductor
and the Whittaker value uses the Casselman–Shalika normalization.

The denominator-cleared Whittaker formula has an alternating sum with exponent
wμ minus the sum of the positive dual roots β for which w⁻¹β is negative.
The dual roots are the original coroots. This uses the inverse Weyl index
relative to Casselman–Shalika's sum. The Weyl character formula, after
cancelling the common X^ρ from the numerator and denominator, has exponent
wμ + wρ - ρ, with 2ρ equal to the sum of the positive dual roots. The difference
wρ - ρ belongs to the lattice even when ρ does not.

The conclusion is
  W_s(π^(-μ)) = δ_B(π^μ)^(1/2) · (∏_{β>0} (1 - q⁻¹ s^(-β))) · ch_μ(s).
The identity is proved before specialization and includes parameters for which
s^β = 1. The values whittaker and character satisfy the two input formulas in
the group algebra.
-/

namespace OMA.S_mo_130132

open scoped BigOperators

noncomputable section

abbrev Lattice (n : ℕ) := Fin n → ℤ

abbrev GroupAlgebra (n : ℕ) := AddMonoidAlgebra ℂ (Lattice n)

def monomial {n : ℕ} (ν : Lattice n) : GroupAlgebra n :=
  AddMonoidAlgebra.of' ℂ (Lattice n) ν

variable {n : ℕ} {ι : Type} [Fintype ι]
variable {P : RootPairing ι ℤ (Lattice n) (Lattice n)}

def positive (b : P.Base) : Finset ι := by
  classical
  exact Finset.univ.filter b.IsPos

def twoRho (b : P.Base) : Lattice n :=
  ∑ i ∈ positive b, P.root i

def inversionShift (b : P.Base) (w : P.weylGroup) : Lattice n := by
  classical
  exact -∑ i ∈ (positive b).filter (fun i => ¬ b.IsPos ((P.weylGroupToPerm w).symm i)),
    P.root i

def rhoShift (b : P.Base) (w : P.weylGroup) : Lattice n :=
  fun j => ((w • twoRho b) j - twoRho b j) / 2

def alternant [Finite P.weylGroup] (μ : Lattice n)
    (shift : P.weylGroup → Lattice n) : GroupAlgebra n := by
  letI := Fintype.ofFinite P.weylGroup
  exact ∑ w : P.weylGroup,
    algebraMap ℂ (GroupAlgebra n)
      (((↑(LinearEquiv.det (RootPairing.Equiv.weightHom P w.val)) : ℤ) : ℂ)) *
    monomial (w • μ + shift w)

def denominator (b : P.Base) : GroupAlgebra n :=
  ∏ i ∈ positive b, (1 - monomial (-P.root i))

def deformedFactor (b : P.Base) (q : ℂ) : GroupAlgebra n :=
  ∏ i ∈ positive b, (1 - algebraMap ℂ (GroupAlgebra n) q⁻¹ * monomial (-P.root i))

def modulusFactor (b : P.Base) (q : ℕ) (μ : Lattice n) : ℂ :=
  (Real.sqrt ((q : ℝ) ^ (-(∑ i ∈ positive b, P.coroot' i μ) : ℤ)) : ℝ)

def specialize {n : ℕ} (s : Multiplicative (Lattice n) →* ℂˣ) :
    GroupAlgebra n →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Lattice n) ((Units.coeHom ℂ).comp s)

theorem main :
    ∀ (n : ℕ) (ι : Type) [Fintype ι]
    (P : RootPairing ι ℤ (Lattice n) (Lattice n)) [P.IsReduced] [Finite P.weylGroup]
    (b : P.Base) (p f : ℕ) (hp : p.Prime) (hf : 0 < f) (μ : Lattice n)
    (hμ : ∀ i ∈ b.support, 0 ≤ P.coroot' i μ)
    (whittaker character : GroupAlgebra n)
    (hCS : whittaker * denominator b =
      algebraMap ℂ (GroupAlgebra n) (modulusFactor b (p ^ f) μ) *
      deformedFactor b ((p ^ f : ℕ) : ℂ) * alternant μ (inversionShift b))
    (hWeyl : character * denominator b = alternant μ (rhoShift b))
    (s : Multiplicative (Lattice n) →* ℂˣ),
      specialize s whittaker =
        modulusFactor b (p ^ f) μ *
        (∏ i ∈ positive b,
          (1 - (((p ^ f : ℕ) : ℂ)⁻¹) * (s (.ofAdd (-P.root i)) : ℂ))) *
        specialize s character := by
  sorry

end

end OMA.S_mo_130132
