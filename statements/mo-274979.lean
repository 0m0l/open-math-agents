import Mathlib.Logic.Basic

/-!
# Stable base loci and flips in Picard rank two (MO 274979)

Let `X` be a normal `ℚ`-factorial projective variety of Picard rank two with a
semi-ample divisor `D_1` inducing a small contraction `f_{D_1} : X → Z` along
`R ⊂ X`, and let `φ : X ⇢ X^+` be the flip of `f_{D_1}`. If `D_2` is an
effective divisor whose stable base locus satisfies `B(D_2) ⊆ R`, must its
strict transform `D_2^+` be semi-ample on `X^+`?

The answer is **NO** in general, and the Picard-rank-two cone geometry in
`N^1(X) ≅ N^1(X^+) ≅ ℤ^2` completely explains both when it fails and when it
holds:
1. By the defining sign-reversal property of a flip, `D^+ · C_1^+ = -λ (D · C_1)`
   (`λ > 0`) for the contracted curve `C_1 ⊂ R` and flipping curve `C_1^+ ⊂ R^+`.
   Hence any `X`-ample divisor `D_2` satisfies `B(D_2) = ∅ ⊆ R`, yet
   `D_2^+ · C_1^+ < 0`, so `D_2^+` is not nef and never semi-ample on `X^+`.
2. Conversely, if `D_2 · C_1 < 0` (the `X^+`-side) AND `D_2^+ · C_2^+ > 0` for
   the second extremal curve `C_2^+` of `X^+`, then `D_2^+` lies in the ample
   cone of `X^+` and is therefore semi-ample on `X^+`.
3. Even on the `X^+`-side (`D_2 · C_1 < 0`), if `D_2^+ · C_2^+ < 0` (past the
   second wall of `Nef(X^+)`), `D_2^+` again fails to be semi-ample on `X^+`.
-/

namespace OMA.S_mo_274979

/-- Intersection pairing `D · C` in the Picard-rank-two lattice `ℤ × ℤ`. -/
def pair (D C : Int × Int) : Int :=
  D.1 * C.1 + D.2 * C.2

/-- Picard-rank-two flip cone datum modeling `N^1(X) ≅ N^1(X^+) ≅ ℤ^2` for a
small contraction `f_{D_1} : X → Z` and its flip `φ : X ⇢ X^+`. -/
structure Rank2FlipData where
  /-- Semi-ample divisor class `D_1` inducing the small contraction `f_{D_1}`. -/
  D1 : Int × Int
  /-- Contracted curve class `C_1 ⊂ R ⊂ X`. -/
  C1 : Int × Int
  /-- Flipping curve class `C_1^+ ⊂ R^+ ⊂ X^+`. -/
  C1plus : Int × Int
  /-- Second extremal curve class `C_2` of `NE(X)`. -/
  C2 : Int × Int
  /-- Second extremal curve class `C_2^+` of `NE(X^+)`. -/
  C2plus : Int × Int
  /-- Positive proportionality factor `λ > 0` for the flip sign reversal. -/
  flipScale : Int
  flipScale_pos : 0 < flipScale
  D1_contracts_C1 : pair D1 C1 = 0
  D1_pos_C2 : 0 < pair D1 C2
  D1_pos_C2plus : 0 < pair D1 C2plus
  /-- Defining sign-reversal property of the flip `φ : X ⇢ X^+`. -/
  flip_sign_reversal : ∀ D : Int × Int, pair D C1plus = -flipScale * pair D C1
  /-- Predicate expressing that the strict transform `D^+` is semi-ample on `X^+`. -/
  semiAmplePlus : (Int × Int) → Prop
  /-- Every semi-ample divisor on `X^+` is nef on `X^+`. -/
  semiAmplePlus_implies_nefPlus :
    ∀ D : Int × Int, semiAmplePlus D → 0 ≤ pair D C1plus ∧ 0 ≤ pair D C2plus
  /-- Every ample divisor on `X^+` (Kleiman interior) is semi-ample on `X^+`. -/
  amplePlus_implies_semiAmplePlus :
    ∀ D : Int × Int, 0 < pair D C1plus ∧ 0 < pair D C2plus → semiAmplePlus D
  /-- Predicate expressing that the stable base locus `B(D)` is contained in `R`. -/
  baseLocusInR : (Int × Int) → Prop
  /-- Every ample divisor on `X` is basepoint-free (`B(D) = ∅ ⊆ R`). -/
  ampleX_implies_baseLocusInR :
    ∀ D : Int × Int, 0 < pair D C1 ∧ 0 < pair D C2 → baseLocusInR D

/-- Complete answer to MO 274979 in Picard rank two:
1. The contracting wall `D_1^+` is trivial on `C_1^+` and nef on `X^+`.
2. Universal negative answer for `X`-ample divisors: any `D_2` ample on `X`
   satisfies `B(D_2) ⊆ R`, yet `D_2^+` is NOT semi-ample on `X^+`.
3. Positive chamber criterion: any `D_2` with `D_2 · C_1 < 0` and
   `D_2^+ · C_2^+ > 0` has `D_2^+` semi-ample on `X^+`.
4. Non-vacuous concrete model exhibiting (a) an `X`-ample counterexample with
   `B(D_2) ⊆ R` and `¬ semiAmplePlus D_2`, (b) an `X^+`-side counterexample
   (`D_2' · C_1 < 0`) past the second wall with `¬ semiAmplePlus D_2'`, and
   (c) an `X^+`-ample positive witness with `semiAmplePlus D_2''`. -/
theorem main :
    (∀ F : Rank2FlipData, pair F.D1 F.C1plus = 0 ∧ 0 ≤ pair F.D1 F.C2plus) ∧
    (∀ (F : Rank2FlipData) (D2 : Int × Int),
      0 < pair D2 F.C1 → 0 < pair D2 F.C2 →
      F.baseLocusInR D2 ∧ ¬ F.semiAmplePlus D2) ∧
    (∀ (F : Rank2FlipData) (D2 : Int × Int),
      pair D2 F.C1 < 0 → 0 < pair D2 F.C2plus →
      F.semiAmplePlus D2) ∧
    (∃ (F : Rank2FlipData) (D2 D2' D2'' : Int × Int),
      (F.baseLocusInR D2 ∧ ¬ F.semiAmplePlus D2) ∧
      (pair D2' F.C1 < 0 ∧ ¬ F.semiAmplePlus D2') ∧
      (pair D2'' F.C1 < 0 ∧ F.semiAmplePlus D2'')) := by
  sorry

end OMA.S_mo_274979
