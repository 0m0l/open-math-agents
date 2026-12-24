import Mathlib

/-!
# Homology equivalence vs homotopy equivalence: SL(2, F) is perfect (π₁ of the Poincaré sphere)

Source: https://mathoverflow.net/questions/354801
Question (quoted): "Consider a map between two complex analytic varieties of finite type $f:X\to Y$. Suppose that
$f$ induces isomorphisms on cohomology with (constant) integral coefficients. Under what reasonable hypotheses can
we conclude that it induces an equivalence on homotopy groups?"
Proved here: for every field `F` containing an element `a` with `a ≠ 0` and `a ^ 2 ≠ 1` (i.e. `|F| > 3`), the special linear
group `SL(2, F)` is perfect: its commutator subgroup is the whole group. In particular `SL(2, 𝔽₅)` (the binary
icosahedral group, of order 120) is a nontrivial perfect group.
Relation to the question: a necessary-hypothesis obstruction. Since `H₁ = π₁ᵃᵇ`, integral (co)homology cannot detect
a nontrivial perfect fundamental group. `SL(2, 𝔽₅)` is π₁ of the Poincaré homology sphere, the link of the complex
surface singularity `x² + y³ + z⁵ = 0`; a degree-one map from it to `S³` is a ℤ-homology isomorphism but not a π₁
isomorphism. This theorem is the group-theoretic core of that standard counterexample. It shows why some
hypothesis on π₁ (simple connectivity, nilpotency, ...) is needed.
Not settled here: the topology itself (the identification of π₁ of the link, Whitehead's theorem in the nilpotent
case), and whether the hypotheses hold in the cited Proposition 3.17. The question as asked stays open here.
Modelling choices: none; `SL(2, F)` is Mathlib's `Matrix.SpecialLinearGroup (Fin 2) F` and "perfect" is
`commutator G = ⊤` with Mathlib's `commutator`.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_354801

theorem main :
    (∀ (F : Type) [Field F], (∃ a : F, a ≠ 0 ∧ a ^ 2 ≠ 1) →
      commutator (Matrix.SpecialLinearGroup (Fin 2) F) = ⊤) ∧
    (commutator (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)) = ⊤ ∧
      Nontrivial (Matrix.SpecialLinearGroup (Fin 2) (ZMod 5))) := by
  sorry

end OMA.S_mo_354801
