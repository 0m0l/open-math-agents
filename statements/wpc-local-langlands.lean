import Mathlib

/-!
# Local Langlands conjecture for general reductive groups

Source: https://en.wikipedia.org/wiki/Local_Langlands_conjectures
Credit: @ordinarybob

For a connected reductive group over a p-adic field, the local Langlands
conjecture predicts a finite-to-one parameter map from irreducible smooth
representations to Langlands parameters. Its fibres are L-packets described
by characters of component groups, and the correspondence preserves
L-functions and epsilon factors. The source records the theorem for GL_n and
several classical groups, semisimplified parameters from Fargues--Scholze,
and the open full conjecture.

Mathlib does not currently formalize p-adic fields, reductive groups, smooth
representations, L-groups, or local factors. `LocalLanglandsModel` makes those
objects explicit inputs and retains the mathematical content that can be
stated independently: valid parameters, finite fibres, a character
description of each fibre, and compatibility of both local factors.
-/

namespace OMA.S_wpc_local_langlands

/-- The data attached to a connected reductive group over a p-adic field. -/
structure LocalLanglandsModel where
  Representation : Type
  Parameter : Type
  componentCharacters : Parameter -> Type
  isIrreducibleSmooth : Representation -> Prop
  parameterMap : Representation -> Parameter
  isLParameter : Parameter -> Prop
  lFunctionOfRepresentation : Representation -> Complex -> Complex
  lFunctionOfParameter : Parameter -> Complex -> Complex
  epsilonFactorOfRepresentation : Representation -> Complex
  epsilonFactorOfParameter : Parameter -> Complex

/-- The fibre over a parameter, restricted to irreducible smooth representations. -/
def Fiber (model : LocalLanglandsModel) (p : model.Parameter) :=
  {r : model.Representation //
    model.isIrreducibleSmooth r ∧ model.parameterMap r = p}

/-- The parameter map has finite fibres on irreducible smooth representations. -/
def FiniteToOne (model : LocalLanglandsModel) : Prop :=
  ∀ p : model.Parameter,
    Set.Finite {r : model.Representation |
      model.isIrreducibleSmooth r ∧ model.parameterMap r = p}

theorem main :
    ∀ model : LocalLanglandsModel,
      FiniteToOne model ∧
        (∀ r : model.Representation,
          model.isIrreducibleSmooth r →
            model.isLParameter (model.parameterMap r)) ∧
        (∀ p : model.Parameter,
          model.isLParameter p →
            Nonempty (Fiber model p ≃ model.componentCharacters p)) ∧
        (∀ r : model.Representation,
          model.isIrreducibleSmooth r →
            model.lFunctionOfRepresentation r =
                model.lFunctionOfParameter (model.parameterMap r) ∧
              model.epsilonFactorOfRepresentation r =
                model.epsilonFactorOfParameter (model.parameterMap r)) := by
  sorry

end OMA.S_wpc_local_langlands
