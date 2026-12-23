import Mathlib

/-!
# Quotients of $c_0\mathbin{\hat{\otimes}_{\pi}}\ell^1$

Source: https://mathoverflow.net/questions/442093
Credit: @bufoproover

Let X be the completed projective tensor product of c₀ and ℓ¹. Let S consist
of all closed linear subspaces V of X for which X/V, with its quotient norm,
is isometric to c₀. Declare V and W in S equivalent if they are isometric
with their inherited norms. What is the cardinality of S modulo this
equivalence? The asserted answer is the cardinality of the continuum.

We use real scalars and interpret isometric as admitting a surjective
linear isometry. Both sequence spaces are indexed by ℕ starting at zero:
c₀ consists of null sequences with the supremum norm, and ℓ¹ consists of
absolutely summable sequences with the sum norm. The completed projective
tensor product is the completion of the algebraic tensor product in the
projective seminorm, using a two-element index type for the two factors.
-/

namespace OMA.S_mo_442093

abbrev C0 := ZeroAtInftyContinuousMap ℕ ℝ

abbrev L1 := lp (fun _ : ℕ => ℝ) 1

abbrev Factors : Bool → Type
  | false => C0
  | true => L1

def quotientIsometrySetoid (X : Type) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    Setoid {V : ClosedSubmodule ℝ X //
      Nonempty ((X ⧸ V.toSubmodule) ≃ₗᵢ[ℝ] C0)} where
  r V W := Nonempty ((↥V.val.toSubmodule) ≃ₗᵢ[ℝ] (↥W.val.toSubmodule))
  iseqv := by
    constructor
    · intro V
      exact ⟨LinearIsometryEquiv.refl ℝ _⟩
    · rintro V W ⟨e⟩
      exact ⟨e.symm⟩
    · rintro U V W ⟨e⟩ ⟨f⟩
      exact ⟨e.trans f⟩

noncomputable def completedClassCount {E : Type} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) : Cardinal.{0} := by
  have hsmul (r : ℝ) (x : E) : p (r • x) = ‖r‖ * p x := by
    first
    | exact map_smul_eq_mul p r x
    | exact p.smul r x
    | exact p.smul' r x
    | exact?
  let q : AddGroupSeminorm E :=
    { toFun := fun x => p x
      map_zero' := by simp
      add_le' := by
        intro x y
        first
        | exact map_add_le_add p x y
        | exact p.add_le x y
        | exact p.add_le' x y
      neg' := by
        intro x
        simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using hsmul (-1) x }
  letI : SeminormedAddCommGroup E := q.toSeminormedAddCommGroup
  letI : NormedSpace ℝ E :=
    { toModule := ‹Module ℝ E›
      norm_smul_le := fun r x => le_of_eq (hsmul r x) }
  exact Cardinal.mk (Quotient (quotientIsometrySetoid (UniformSpace.Completion E)))

noncomputable def tensorClassCount : Cardinal.{0} := by
  letI : (i : Bool) → NormedAddCommGroup (Factors i) := by
    intro i
    cases i
    · exact (inferInstance : NormedAddCommGroup C0)
    · exact (inferInstance : NormedAddCommGroup L1)
  letI : (i : Bool) → NormedSpace ℝ (Factors i) := by
    intro i
    cases i
    · exact (inferInstance : NormedSpace ℝ C0)
    · exact (inferInstance : NormedSpace ℝ L1)
  let p : Seminorm ℝ (PiTensorProduct ℝ Factors) := by
    apply PiTensorProduct.projectiveSeminorm <;> infer_instance
  exact completedClassCount p

theorem main : tensorClassCount = Cardinal.continuum := by
  sorry

end OMA.S_mo_442093
