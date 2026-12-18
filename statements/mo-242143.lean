import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Is $T(V) \rtimes T(V^* \otimes V)$ a bialgebra?

Source: https://mathoverflow.net/questions/242143 (answer).
Credit: @yhay81

The answer explains the comodule structure on `V` by identifying `V* ⊗ V ≅ (End(V))*`, under
which a pure tensor `f ⊗ v` corresponds to the linear functional `T ↦ f (T v)` on `End(V)`.

We state this canonical isomorphism for any field `k` and finite-dimensional `k`-vector space `V`:
there exists a `k`-linear equivalence `e : Module.Dual k V ⊗[k] V ≃ₗ[k] Module.Dual k (Module.End k V)`
such that `e (f ⊗ₜ[k] v) T = f (T v)` for all `f : Module.Dual k V`, `v : V`, and `T : Module.End k V`.

Not stated here: tensor algebras `T(V)` and `T(V* ⊗ V)`, bicross-products, Yetter-Drinfeld
bialgebras, or infinitesimal bialgebras.
-/

namespace OMA.S_mo_242143

open scoped TensorProduct

/-- For any finite-dimensional vector space `V` over a field `k`, there is a canonical linear
isomorphism `V* ⊗ V ≃ₗ[k] (End(V))*` sending `f ⊗ₜ v` to `T ↦ f (T v)`. -/
theorem main :
    ∀ (k : Type) [Field k] (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V],
      ∃ e : Module.Dual k V ⊗[k] V ≃ₗ[k] Module.Dual k (Module.End k V),
        ∀ (f : Module.Dual k V) (v : V) (T : Module.End k V),
          e (f ⊗ₜ[k] v) T = f (T v) := by
  sorry

end OMA.S_mo_242143
