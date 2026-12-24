import Mathlib.LinearAlgebra.Prod

/-!
Source: https://mathoverflow.net/questions/215988
Credit: @Kay0k1

Obstruction to intrinsic recovery from the Hodge filtration alone.
Consider rationally split two-step Tate data in degree two, with types
(1,1) and (2,2). Write H = U times V, F^1 = H, F^2 = 0 times V,
F^3 = 0, and W_2 = W_3 = W. Purity on the two graded pieces says
that F^2 intersects W trivially and surjects onto H/W. These are the
two coordinate conditions in Compatible. Work before complexification,
so both Hodge filtrations are defined over the ground field.

All compatible weights are classified by linear maps U to V. The shears
(x,y) to (x,y + f x) act simply transitively, although they fix F^2
pointwise and act identically on H/F^2. Thus even the labelled graded
Hodge data do not select a weight filtration when nonzero shears exist.
This limits a filtered-vector-space approach only, not constructions
using the variety itself or extra analytic data at infinity.
-/

namespace OMA.S_mo_215988

variable {k U V : Type} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V]

def Compatible (W : Submodule k (U × V)) : Prop :=
  (∀ y, ((0 : U), y) ∈ W → y = 0) ∧ (∀ x : U, ∃ y : V, (x, y) ∈ W)

theorem main :
    ∀ (k U V : Type) [Field k] [AddCommGroup U] [Module k U]
      [AddCommGroup V] [Module k V],
      (∀ W : Submodule k (U × V), Compatible W ↔
        ∃! f : U →ₗ[k] V, ∀ x y, (x, y) ∈ W ↔ y = f x) ∧
      (∀ f : U →ₗ[k] V, ∃ W : Submodule k (U × V), Compatible W ∧
        ∀ x y, (x, y) ∈ W ↔ y = f x) ∧
      (∀ W Z : Submodule k (U × V), Compatible W → Compatible Z →
        ∃! g : U →ₗ[k] V, ∀ x y, (x, y) ∈ W ↔ (x, y + g x) ∈ Z) := by
  sorry

end OMA.S_mo_215988
