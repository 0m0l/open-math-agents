import Mathlib

/-!
# Descent of Frobenius-invariant elliptic curves with full level structure

Source: https://mathoverflow.net/questions/196018

The theorem uses a long Weierstrass model and the usual full level structure
on its actual group of nonsingular points. An admissible change of variables
from the Frobenius-twisted model back to the original model represents the
given level-preserving isomorphism. The result supplies a model and the full
level structure over the fixed subfield of exactly the requested cardinality.
The new change of variables intertwines the given Frobenius isomorphism with
the canonical one on this model. The proof works for arbitrary elliptic
curves with such an isomorphism, including the supersingular curves in the
question.
-/

open WeierstrassCurve
open scoped Classical

noncomputable section

namespace OMA.S_mo_196018

variable {K : Type*} [Field K]

abbrev CX (C : VariableChange K) (x : K) : K := (C.u : K) ^ 2 * x + C.r

abbrev CY (C : VariableChange K) (x y : K) : K :=
  (C.u : K) ^ 3 * y + (C.u : K) ^ 2 * C.s * x + C.t

abbrev pointCoords {W : WeierstrassCurve K} : W.toAffine.Point → Option (K × K)
  | .zero => none
  | .some x y _ => some (x, y)

abbrev convertCoords (C : VariableChange K) :
    Option (K × K) → Option (K × K) :=
  Option.map (fun xy => (CX C xy.1, CY C xy.1 xy.2))

abbrev mapCoords {L : Type*} [Field L] (f : K →+* L) :
    Option (K × K) → Option (L × L) :=
  Option.map (fun xy => (f xy.1, f xy.2))

abbrev fixedField (σ : K →+* K) : Subfield K := σ.eqLocusField (RingHom.id K)


def FullLevel [DecidableEq K] {W : WeierstrassCurve K} {N : ℕ}
    (φ : (ZMod N × ZMod N) →+ W.toAffine.Point) : Prop :=
  Function.Injective φ ∧ ∀ P, N • P = 0 ↔ ∃ i, φ i = P


theorem main :
    ∀ (K : Type*) [Field K] [IsAlgClosed K] (p n N : ℕ)
      [Fact p.Prime] [CharP K p],
      0 < n → 3 ≤ N → p.Coprime N →
      ∀ (W : WeierstrassCurve K) [W.IsElliptic]
        (φ : (ZMod N × ZMod N) →+ W.toAffine.Point), FullLevel φ →
      let σ := iterateFrobenius K p (2 * n)
      ∀ A : VariableChange K, A • W = W.map σ →
        (∀ i, pointCoords (φ i) = convertCoords A (mapCoords σ (pointCoords (φ i)))) →
        Nat.card (fixedField σ) = p ^ (2 * n) ∧
          ∃ W₀ : WeierstrassCurve (fixedField σ), W₀.IsElliptic ∧
          ∃ ψ : (ZMod N × ZMod N) →+ W₀.toAffine.Point, FullLevel (W := W₀) (N := N) ψ ∧
          ∃ B : VariableChange K, B • W = W₀.map (fixedField σ).subtype ∧
            B.map σ * A = B ∧ ∀ i, pointCoords (φ i) =
              convertCoords B (mapCoords (fixedField σ).subtype (pointCoords (ψ i))) := by
  sorry

end OMA.S_mo_196018
