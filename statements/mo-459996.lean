import Mathlib

/-!
# Normalizer of the group of segment $C^\infty$ diffeomorphisms in the group of segment homeomorphisms

Source: https://mathoverflow.net/questions/459996
Credit: @aysms

Question (as posed): what is the normalizer of the group of `C^∞` diffeomorphisms of `[0, 1]`
(group law: composition) in the group of all homeomorphisms of `[0, 1]`?

Conventions.
* The source gives no conjectured answer. The statement records the expected one: the normalizer
  is the diffeomorphism group itself, i.e. a homeomorphism `h` of `[0,1]` such that conjugation by
  `h` maps the `C^∞` diffeomorphisms onto themselves is a `C^∞` diffeomorphism. (This is the
  rigidity phenomenon of Takens and Filipkiewicz for diffeomorphism groups.)
* A map `f : [0,1] → [0,1]` is `C^∞` if it is `C^∞` on `[0,1]` as a real function, with one-sided
  derivatives at the endpoints (`ContDiffOn ℝ ∞ … (Set.Icc 0 1)`, applied to `f` extended to `ℝ`
  by `Set.projIcc`; the extension does not matter on `[0,1]`).
* A `C^∞` diffeomorphism is a homeomorphism `g` with `g` and `g⁻¹` both `C^∞`.
* The normalizer of a subgroup `D` is `{h | ∀ g, g ∈ D ↔ h g h⁻¹ ∈ D}`, with `h g h⁻¹` written as
  `(h.symm.trans g).trans h`.
* The source's second question (an elementary proof) is not a mathematical statement and is not
  stated.
-/

namespace OMA.S_mo_459996

open scoped ContDiff

/-- The closed unit interval `[0, 1]`. -/
abbrev I01 : Type := Set.Icc (0 : ℝ) 1

/-- `f : [0,1] → [0,1]` is `C^∞` on `[0,1]` (one-sided derivatives at the endpoints). -/
def IsSmooth (f : I01 → I01) : Prop :=
  ContDiffOn ℝ ∞ (fun x : ℝ => (f (Set.projIcc 0 1 zero_le_one x) : ℝ)) (Set.Icc 0 1)

/-- The `C^∞` diffeomorphisms of `[0,1]`, as a subset of the homeomorphism group. -/
def Diff : Set (I01 ≃ₜ I01) :=
  {g | IsSmooth g ∧ IsSmooth g.symm}

theorem main :
    {h : I01 ≃ₜ I01 | ∀ g : I01 ≃ₜ I01, g ∈ Diff ↔ (h.symm.trans g).trans h ∈ Diff} = Diff := by
  sorry

end OMA.S_mo_459996
