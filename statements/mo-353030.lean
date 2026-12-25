/-
Transversality dimension formula for Cartesian diagrams (EGA IV_4 Prop 17.13.2)

Source: https://mathoverflow.net/questions/353030
For a Cartesian diagram of algebraic spaces Y' = X' x_X Y over S, the question
considers applying EGA IV_4 Proposition 17.13.2 to compute the relative
dimension of Y' from the surjectivity of the map on tangent spaces.

We formalize the exact linear-algebraic fiber-product tangent-space and
transversality dimension theorem (including the excess-dimension jump when
transversality fails, and base change of smooth morphisms):
1. Fiber-product tangent space T Y' = {(u, v) in TX' x TY | df u = dg v}:
   For ANY field K, finite-dimensional K-vector spaces TX', TY, TX, and linear
   maps df : TX' ->ₗ[K] TX and dg : TY ->ₗ[K] TX, define the difference map
     transMap df dg : (TX' × TY) ->ₗ[K] TX  by  (u, v) |-> df u - dg v.
   Prove:
   - Exact fiber-product kernel: (u, v) in ker(transMap df dg) <-> df u = dg v;
   - Surjectivity equivalence: Function.Surjective (transMap df dg)
       <-> LinearMap.range df ⊔ LinearMap.range dg = ⊤ (transversality!);
   - Exact EGA IV_4 17.13.2 dimension formula: if transMap df dg is surjective,
       finrank_K(ker (transMap df dg)) + finrank_K TX = finrank_K TX' + finrank_K TY
     (equivalently dim Y' = dim X' + dim Y - dim X!);
   - Non-transverse excess dimension: in general,
       finrank_K TX' + finrank_K TY <= finrank_K(ker (transMap df dg)) + finrank_K TX,
     with STRICT inequality iff transMap df dg is NOT surjective!
2. Base change of smoothness:
   If dg : TY ->ₗ[K] TX is surjective (modeling a smooth morphism Y -> X), then
   for ANY df : TX' ->ₗ[K] TX, transMap df dg is AUTOMATICALLY surjective AND
   the first projection ker(transMap df dg) ->ₗ[K] TX' is surjective (with
   fiber dimension finrank_K(ker dg) = relative dimension of Y/X!).

Not formalized: scheme/algebraic-space atlas reduction from EGA IV_4 Prop
17.13.2 to tangent spaces of smooth covers (Lafforgue Prop. 1).

Conventions: fields and vector spaces live in Type.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_353030

/-- Difference map (u, v) |-> df u - dg v defining the tangent fiber product. -/
def transMap {K TX' TY TX : Type} [Field K]
    [AddCommGroup TX'] [Module K TX'] [AddCommGroup TY] [Module K TY]
    [AddCommGroup TX] [Module K TX]
    (df : TX' →ₗ[K] TX) (dg : TY →ₗ[K] TX) : (TX' × TY) →ₗ[K] TX :=
  df.coprod (-dg)

theorem main : (∀ (K TX' TY TX : Type) [Field K] [AddCommGroup TX'] [Module K TX'] [AddCommGroup TY] [Module K TY] [AddCommGroup TX] [Module K TX] [FiniteDimensional K TX'] [FiniteDimensional K TY] [FiniteDimensional K TX] (df : TX' →ₗ[K] TX) (dg : TY →ₗ[K] TX), (∀ (u : TX') (v : TY), (u, v) ∈ LinearMap.ker (transMap df dg) ↔ df u = dg v) ∧ (Function.Surjective (transMap df dg) ↔ LinearMap.range df ⊔ LinearMap.range dg = ⊤) ∧ (Function.Surjective (transMap df dg) → Module.finrank K (LinearMap.ker (transMap df dg)) + Module.finrank K TX = Module.finrank K TX' + Module.finrank K TY) ∧ (Module.finrank K TX' + Module.finrank K TY ≤ Module.finrank K (LinearMap.ker (transMap df dg)) + Module.finrank K TX) ∧ (Module.finrank K TX' + Module.finrank K TY < Module.finrank K (LinearMap.ker (transMap df dg)) + Module.finrank K TX ↔ ¬ Function.Surjective (transMap df dg))) ∧ (∀ (K TX' TY TX : Type) [Field K] [AddCommGroup TX'] [Module K TX'] [AddCommGroup TY] [Module K TY] [AddCommGroup TX] [Module K TX] (df : TX' →ₗ[K] TX) (dg : TY →ₗ[K] TX), Function.Surjective dg → Function.Surjective (transMap df dg) ∧ ∀ u : TX', ∃ v : TY, (u, v) ∈ LinearMap.ker (transMap df dg)) := by sorry

end OMA.S_mo_353030
