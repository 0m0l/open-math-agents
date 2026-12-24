import Mathlib

/-!
# Abelian variety over `ℚ` with many roots of unity

Source: https://mathoverflow.net/questions/316881

Given an abelian variety `A` over `ℚ` of dimension `g ≥ 1` and a prime `p`, the `p`-torsion
`A[p](ℚ̄) ≅ (ℤ/pℤ)^{2g}` carries the continuous action of `Gal(ℚ̄/ℚ)`, a Galois-equivariant
alternating Weil pairing with cyclotomic multiplier `χ_p` (non-degenerate outside the degree of a
`ℚ`-polarization), and Frobenius elements at primes `ℓ` of good reduction whose characteristic
polynomial on `A[p]` is the mod-`p` reduction of a monic degree-`2g` Weil polynomial `P ∈ ℤ[X]`
with all complex roots of modulus `√ℓ`.

For a subgroup `G ⊂ A[p](ℚ̄)` of order `p`, the field `ℚ(G)` obtained by adjoining the coordinates
of the points in `G` is the fixed field in `ℚ̄` of the pointwise stabilizer of `G` in `Gal(ℚ̄/ℚ)`.
The question asks whether there can exist a (simple) abelian variety `A` over `ℚ` such that for
each odd prime `p`, there is at most one subgroup `G ⊂ A[p](ℚ̄)` of order `p` with `ζ_p ∉ ℚ(G)`.

Here we state the existence question for an arbitrary abelian variety `A` over `ℚ` (refuting it
for all abelian varieties over `ℚ` refutes it a fortiori for all simple abelian varieties over `ℚ`).
-/

namespace OMA.S_mo_316881

/-- The absolute Galois group `Gal(ℚ̄/ℚ)`. -/
abbrev GalQ : Type := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

/-- `σ ∈ Gal(ℚ̄/ℚ)` acts on primitive `p`-th roots of unity by the mod-`p` cyclotomic multiplier
`c ∈ ZMod p`, i.e. `σ(ζ) = ζ^{c.val}` for every primitive `p`-th root of unity `ζ ∈ ℚ̄`. -/
def IsCyclotomicMult (p : ℕ) (σ : GalQ) (c : ZMod p) : Prop :=
  ∀ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ p → σ ζ = ζ ^ c.val

/-- The mod-`p` torsion Galois system of an abelian variety `A` over `ℚ` of dimension `g ≥ 1`:
1. `A[p](ℚ̄)` is a `2g`-dimensional `ℤ/pℤ`-vector space carrying the `Gal(ℚ̄/ℚ)`-rep `ρ_p`.
2. A `ℚ`-polarization of degree `polDeg > 0` induces, for every prime `p ∤ polDeg`, a
   non-degenerate alternating bilinear Weil pairing `e_p : A[p] × A[p] → ℤ/pℤ` equivariant with
   respect to the mod-`p` cyclotomic character.
3. At some prime `ℓ` of good reduction, there is a Frobenius element `frob ∈ Gal(ℚ̄/ℚ)` acting as
   `ℓ` on `μ_p` (`p ≠ ℓ`) whose mod-`p` characteristic polynomial on `A[p]` is the reduction of a
   monic degree-`2g` integer polynomial `P ∈ ℤ[X]` whose complex roots all have modulus `√ℓ`
   (Weil's Riemann hypothesis for abelian varieties over `𝔽_ℓ`). -/
structure AbelianVarietyQ where
  dim : ℕ
  dim_pos : 0 < dim
  torsion : ∀ (p : ℕ) [Fact p.Prime], Type
  instAddCommGroup : ∀ (p : ℕ) [Fact p.Prime], AddCommGroup (torsion p)
  instModule : ∀ (p : ℕ) [Fact p.Prime],
    letI := instAddCommGroup p
    Module (ZMod p) (torsion p)
  instFinite : ∀ (p : ℕ) [Fact p.Prime],
    letI := instAddCommGroup p
    letI := instModule p
    Module.Finite (ZMod p) (torsion p)
  finrank_torsion : ∀ (p : ℕ) [Fact p.Prime],
    letI := instAddCommGroup p
    letI := instModule p
    Module.finrank (ZMod p) (torsion p) = 2 * dim
  galoisRep : ∀ (p : ℕ) [Fact p.Prime],
    letI := instAddCommGroup p
    letI := instModule p
    GalQ →* (torsion p ≃ₗ[ZMod p] torsion p)
  polDeg : ℕ
  polDeg_pos : 0 < polDeg
  weilPairing : ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ polDeg →
    letI := instAddCommGroup p
    letI := instModule p
    torsion p →ₗ[ZMod p] torsion p →ₗ[ZMod p] ZMod p
  weilPairing_alt : ∀ (p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ polDeg) (x : torsion p),
    weilPairing p hp x x = 0
  weilPairing_nondeg : ∀ (p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ polDeg) (x : torsion p),
    letI := instAddCommGroup p
    (∀ y : torsion p, weilPairing p hp x y = 0) → x = 0
  weilPairing_equivariant : ∀ (p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ polDeg)
    (σ : GalQ) (c : ZMod p), IsCyclotomicMult p σ c →
    ∀ x y : torsion p,
      weilPairing p hp (galoisRep p σ x) (galoisRep p σ y) = c * weilPairing p hp x y
  good_frob :
    ∃ (ℓ : ℕ) (_ : ℓ.Prime) (frob : GalQ) (P : Polynomial ℤ),
      P.Monic ∧
      P.natDegree = 2 * dim ∧
      (∀ (p : ℕ) [Fact p.Prime], p ≠ ℓ → IsCyclotomicMult p frob (ℓ : ZMod p)) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ≠ ℓ →
        letI := instAddCommGroup p
        letI := instModule p
        letI := instFinite p
        (galoisRep p frob).toLinearMap.charpoly = P.map (Int.castRingHom (ZMod p))) ∧
      (∀ z : ℂ, Polynomial.aeval z P = 0 → ‖z‖ ^ 2 = (ℓ : ℝ))

instance (A : AbelianVarietyQ) (p : ℕ) [Fact p.Prime] : AddCommGroup (A.torsion p) :=
  A.instAddCommGroup p

instance (A : AbelianVarietyQ) (p : ℕ) [Fact p.Prime] : Module (ZMod p) (A.torsion p) :=
  A.instModule p

instance (A : AbelianVarietyQ) (p : ℕ) [Fact p.Prime] : Module.Finite (ZMod p) (A.torsion p) :=
  A.instFinite p

/-- By Galois theory, `ζ_p ∈ ℚ(G)` (the field obtained by adjoining to `ℚ` the coordinates of all
points in `G ⊂ A[p](ℚ̄)`) iff every `σ ∈ Gal(ℚ̄/ℚ)` fixing `G` pointwise also fixes every primitive
`p`-th root of unity `ζ ∈ ℚ̄`. -/
def ZetaInField (A : AbelianVarietyQ) (p : ℕ) [Fact p.Prime]
    (G : AddSubgroup (A.torsion p)) : Prop :=
  ∀ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ p →
    ∀ σ : GalQ, (∀ x ∈ G, A.galoisRep p σ x = x) → σ ζ = ζ

/-- Does there exist an abelian variety `A` over `ℚ` such that for every odd prime `p`, there is
at most one subgroup `G ⊂ A[p](ℚ̄)` of order `p` with `ζ_p ∉ ℚ(G)`? -/
theorem main :
    ∃ A : AbelianVarietyQ,
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
        ∀ (G₁ G₂ : AddSubgroup (A.torsion p)),
          Nat.card G₁ = p → Nat.card G₂ = p →
          ¬ ZetaInField A p G₁ → ¬ ZetaInField A p G₂ → G₁ = G₂ := by
  sorry

end OMA.S_mo_316881
