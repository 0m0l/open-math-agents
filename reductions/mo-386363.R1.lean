import OMAStatements.S_mo_386363

/-!
Reduction R1 for mo-386363 (principal vs optimal complex AGM).
Credit: @bigdegenenergy.

H1 (provable special case): both inputs have positive real part. Then the principal root
of `a * b` has the midpoint argument, which lies within less than `π/2` of the argument of
`(a + b) / 2`, so the principal root is always the (strict) right choice; the AGP and AGO
orbits coincide, stay in the open right half-plane, and converge geometrically to a common
nonzero limit. Hence both characterizations hold with `Lp = Lo` and all `b_n ∈ H_+`.

H2 (open remainder): the same pointwise characterization for nondegenerate pairs outside H1.
H3 (open remainder): arbitrarily delayed failure of the half-plane condition.

Combination: case split on `0 < a.re ∧ 0 < b.re` for the first conjunct, H3 is the second.
-/

namespace OMA.R_mo_386363_R1

open OMA.S_mo_386363

def H1 : Prop :=
  ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b → 0 < a.re → 0 < b.re →
    ∃ Lp Lo : ℂ, Lp ≠ 0 ∧ Lo ≠ 0 ∧
      HasAGM (agpSeq a b) Lp ∧ HasAGM (agoSeq a b) Lo ∧
      (Lp = Lo ↔
        inPrincipalHalfPlane (agoSeq a b 1).2 ∧
          inPrincipalHalfPlane (agoSeq a b (firstCrossing a b + 1)).2) ∧
      (Lp = Lo ↔ ∀ n : ℕ, 1 ≤ n → inPrincipalHalfPlane (agoSeq a b n).2)

def H2 : Prop :=
  ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b → ¬ (0 < a.re ∧ 0 < b.re) →
    ∃ Lp Lo : ℂ, Lp ≠ 0 ∧ Lo ≠ 0 ∧
      HasAGM (agpSeq a b) Lp ∧ HasAGM (agoSeq a b) Lo ∧
      (Lp = Lo ↔
        inPrincipalHalfPlane (agoSeq a b 1).2 ∧
          inPrincipalHalfPlane (agoSeq a b (firstCrossing a b + 1)).2) ∧
      (Lp = Lo ↔ ∀ n : ℕ, 1 ≤ n → inPrincipalHalfPlane (agoSeq a b n).2)

def H3 : Prop :=
  ∀ K : ℕ, ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ K → inPrincipalHalfPlane (agoSeq a b n).2) ∧
    (∃ Lo : ℂ, HasAGM (agoSeq a b) Lo ∧ inPrincipalHalfPlane Lo) ∧
    ¬ inPrincipalHalfPlane (agoSeq a b (K + 1)).2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_386363.main := by
  intro h1 h2 h3
  refine ⟨fun a b ha hb hab hab' => ?_, h3⟩
  by_cases h : 0 < a.re ∧ 0 < b.re
  · exact h1 a b ha hb hab hab' h.1 h.2
  · exact h2 a b ha hb hab hab' h

end OMA.R_mo_386363_R1
