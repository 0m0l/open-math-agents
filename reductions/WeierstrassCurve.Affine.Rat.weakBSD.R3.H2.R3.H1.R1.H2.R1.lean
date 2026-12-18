import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1
import Mathlib

/-!
# Draft reduction of `R3.H2.R3.H1.R1.H2`

Splits the Kummer cardinal bound into (H1) the Sha class coordinate/coefficient
compatibility bridge and (H2) the Kummer coordinate/Choice section on Sha fibres.
The parent follows from the two by finite cardinality of `E.Point × E.tateShafarevich`.
-/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R3.H1.R1.H2.R1
-- Draft decomposition of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R3.H1.R1.H2.
-- Credit: @MBimrose

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1_H2_R1

open WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain
open scoped Classical

/-- The Selmer local-triviality/continuity conditions on a `2^n`-torsion cocycle
which occur in the target `H2`. -/
private abbrev IsSelmerCocycle (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (n : ℕ)
    (c : Field.absoluteGaloisGroup ℚ → Affine.Point (E⁄(AlgebraicClosure ℚ))) : Prop :=
  (∀ P, IsOpen {σ | c σ = P}) ∧
  (∀ σ τ, c (σ * τ) = c σ + Affine.Point.map (W' := E) σ.toAlgHom (c τ)) ∧
  (∀ σ, 2 ^ n • c σ = 0) ∧
  (∀ (v : InfinitePlace ℚ) (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure v.Completion),
    ∃ P : Affine.Point (E⁄(AlgebraicClosure v.Completion)),
      ∀ (τ : Field.absoluteGaloisGroup v.Completion) (σ : Field.absoluteGaloisGroup ℚ),
        (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
          Affine.Point.map (W' := E) j (c σ) =
            Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom P - P) ∧
  (∀ (v : HeightOneSpectrum (𝓞 ℚ))
      (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (v.adicCompletion ℚ)),
    ∃ P : Affine.Point (E⁄(AlgebraicClosure (v.adicCompletion ℚ))),
      ∀ (τ : Field.absoluteGaloisGroup (v.adicCompletion ℚ))
        (σ : Field.absoluteGaloisGroup ℚ),
        (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
          Affine.Point.map (W' := E) j (c σ) =
            Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom P - P)

/-- Two cocycles have the same `Sha` class exactly when their difference is a coboundary
of a point over `ℚ̄`. -/
private def IsCoboundary (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (c d : Field.absoluteGaloisGroup ℚ → Affine.Point (E⁄(AlgebraicClosure ℚ))) : Prop :=
  ∃ T : Affine.Point (E⁄(AlgebraicClosure ℚ)),
    ∀ σ : Field.absoluteGaloisGroup ℚ,
      c σ - d σ = Affine.Point.map (W' := E) σ.toAlgHom T - T

/-- **H1 (Sha coordinate / coefficient-compatibility bridge).**
For each `(E, n, S)` of locally trivial `2^n`-torsion cocycles, the cohomology class map
to `E.tateShafarevich` exists and detects coboundaries exactly. This is the
`HasGlobalAlgebraicSplit`/coefficient-compatibility obligation (`L4058`); it does not
assert any cardinal bound or `E.Point` coordinate. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  Finite E.Point → Finite E.tateShafarevich →
  ∀ (n : ℕ)
    (S : Finset (Field.absoluteGaloisGroup ℚ → Affine.Point (E⁄(AlgebraicClosure ℚ)))),
    (∀ c ∈ S, IsSelmerCocycle E n c) →
    ∃ toSha : {c // c ∈ S} → E.tateShafarevich,
      ∀ c d : {c // c ∈ S},
        toSha c = toSha d ↔ IsCoboundary E c.1 d.1

/-- **H2 (Kummer coordinate on each Sha fibre / Choice section).**
Given a Sha-class coordinate satisfying exactness and the `2^n`-torsion separation
hypothesis `hsep`, there is a Kummer coordinate in `E.Point` separating points
inside every Sha fibre. This is the point-section/Choice step; it does not construct
the Sha class map or assert the total cardinal bound. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  Finite E.Point → Finite E.tateShafarevich →
  ∀ (n : ℕ)
    (S : Finset (Field.absoluteGaloisGroup ℚ → Affine.Point (E⁄(AlgebraicClosure ℚ)))),
    (∀ c ∈ S, IsSelmerCocycle E n c) →
    (∀ c ∈ S, ∀ d ∈ S,
      (∃ T : Affine.Point (E⁄(AlgebraicClosure ℚ)), 2 ^ n • T = 0 ∧
        ∀ σ, c σ - d σ = Affine.Point.map (W' := E) σ.toAlgHom T - T) → c = d) →
    ∀ (toSha : {c // c ∈ S} → E.tateShafarevich),
      (∀ c d : {c // c ∈ S},
        toSha c = toSha d ↔ IsCoboundary E c.1 d.1) →
      ∃ kummer : {c // c ∈ S} → E.Point,
        ∀ c d : {c // c ∈ S}, toSha c = toSha d → kummer c = kummer d → c = d

/-- The parent `H2` follows from the two smaller statements by pure finite
cardinality of the injective product map into `E.Point × E.tateShafarevich`. -/
theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1.H2 := by
  intro h1 h2 E _ hP hSha n S hsel hsep
  obtain ⟨toSha, hto⟩ := h1 E hP hSha n S hsel
  obtain ⟨kummer, hk⟩ := h2 E hP hSha n S hsel hsep toSha hto
  classical
  have : Fintype E.Point := Fintype.ofFinite E.Point
  have : Fintype E.tateShafarevich := Fintype.ofFinite E.tateShafarevich
  have : Fintype {c // c ∈ S} := Fintype.ofFinite {c // c ∈ S}
  let Φ : {c // c ∈ S} → E.Point × E.tateShafarevich := fun c => (kummer c, toSha c)
  have hΦ : Function.Injective Φ := by
    intro c d h
    exact hk c d (congrArg Prod.snd h) (congrArg Prod.fst h)
  calc
    S.card = Fintype.card {c // c ∈ S} := (Fintype.card_coe S).symm
    _ ≤ Fintype.card (E.Point × E.tateShafarevich) :=
      Fintype.card_le_of_injective Φ hΦ
    _ = Fintype.card E.Point * Fintype.card E.tateShafarevich :=
      Fintype.card_prod E.Point E.tateShafarevich
    _ = Nat.card E.Point * Nat.card E.tateShafarevich := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1_H2_R1
