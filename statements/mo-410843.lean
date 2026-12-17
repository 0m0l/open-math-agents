import Mathlib

/-!
# Is a Banach space with a predual of arbitrary order necessarily reflexive?

Source: https://mathoverflow.net/questions/410843 (Rick Sternbach, CC BY-SA 4.0).
Credit: @jeremyfo

The source: let `X` be a Banach space. A predual of order `n` (`n` a positive integer) is a
Banach space `X_n` whose `n`-th dual is isometrically isomorphic to `X`. Suppose `X_n` exists
for every `n ≥ 1`. Does it follow that `X` is reflexive?

`main` states the positive answer to this question, exactly as it is asked. A negative answer
is therefore a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* The scalar field is not named in the source. `main` quantifies over every `RCLike` field,
  that is over real and over complex Banach spaces, the standard meaning of Banach space.
* Duals are continuous duals with the operator norm (`StrongDual`), and the isomorphism is a
  linear isometric equivalence, as in the source (isometrically isomorphic).
* Reflexive has its usual meaning: the canonical embedding into the bidual is surjective.
* The preduals are taken in the universe of `X`. This loses nothing: a predual of order `n`
  embeds isometrically into the dual or the bidual of `X`.

Status, from the comments under the source (not part of the statement): M. Daws points to the
James space, and the author accepts it as a non-reflexive example (James, 1951, built a
non-reflexive Banach space isometric to its bidual). The follow-up questions of the source
(locally convex spaces, and whether a W*-algebra can have the same property) are conditional
on the answer and are not stated here.
-/

namespace OMA.S_mo_410843

universe u

/-- A Banach space over `𝕜`, bundled, so that taking the dual can be iterated. -/
structure BanachSpace (𝕜 : Type) [RCLike 𝕜] where
  /-- The underlying type. -/
  carrier : Type u
  /-- The norm and the additive group structure. -/
  normedAddCommGroup : NormedAddCommGroup carrier
  /-- The compatible `𝕜`-vector space structure. -/
  normedSpace : NormedSpace 𝕜 carrier
  /-- Completeness. -/
  completeSpace : CompleteSpace carrier

instance (𝕜 : Type) [RCLike 𝕜] (Y : BanachSpace 𝕜) : NormedAddCommGroup Y.carrier :=
  Y.normedAddCommGroup

instance (𝕜 : Type) [RCLike 𝕜] (Y : BanachSpace 𝕜) : NormedSpace 𝕜 Y.carrier :=
  Y.normedSpace

instance (𝕜 : Type) [RCLike 𝕜] (Y : BanachSpace 𝕜) : CompleteSpace Y.carrier :=
  Y.completeSpace

/-- The dual Banach space: continuous linear functionals with the operator norm. -/
noncomputable def BanachSpace.dual {𝕜 : Type} [RCLike 𝕜] (Y : BanachSpace.{u} 𝕜) : BanachSpace.{u} 𝕜 where
  carrier := StrongDual 𝕜 Y.carrier
  normedAddCommGroup := inferInstance
  normedSpace := inferInstance
  completeSpace := inferInstance

/-- The `n`-th dual of a Banach space (`n = 0` gives the space itself). -/
noncomputable def BanachSpace.nthDual {𝕜 : Type} [RCLike 𝕜] (n : ℕ) (Y : BanachSpace.{u} 𝕜) :
    BanachSpace.{u} 𝕜 :=
  BanachSpace.dual^[n] Y

/-- `X` has a predual of order `n`: there is a Banach space whose `n`-th dual is isometrically
isomorphic to `X`. -/
def HasPredualOfOrder (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (X : Type u) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] : Prop :=
  ∃ Y : BanachSpace.{u} 𝕜, Nonempty ((BanachSpace.nthDual n Y).carrier ≃ₗᵢ[𝕜] X)

/-- `X` is reflexive: the canonical embedding of `X` into its bidual is surjective. -/
def IsReflexive (𝕜 : Type) [RCLike 𝕜] (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)

theorem main :
    ∀ (𝕜 : Type) [RCLike 𝕜] (X : Type u) [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      [CompleteSpace X],
      (∀ n : ℕ, 1 ≤ n → HasPredualOfOrder 𝕜 n X) → IsReflexive 𝕜 X := by
  sorry

end OMA.S_mo_410843
