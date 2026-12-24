import Mathlib

/-!
# Blow-up of affine plane minus a point: contractible fibers yet nonvanishing R^2 f_*

Source: https://mathoverflow.net/questions/37345
(question body asking whether a surjective morphism `f : X → Y` of connected algebraic varieties
over an algebraically closed field with `H^i(X_y, F) = 0` for `i > 0` forces `R^i f_* F = 0`
for `i > 0`, where `F` is a constructible sheaf with stalks of order prime to `char k`;
comment by Dustin Clausen giving the counterexample `Bl_0(A^2) \ {p} → A^2` with constant
sheaf `F`, noting that both the base and all fibers are contractible while the total space has
higher homology; comment by Torsten Ekedahl noting that the map is not proper.)

Formalization conventions:
- We model `Bl_0(A^2_C) \ {((0, 0), [0 : 1])}` as the explicit subtype `X` of
  `(ℂ × ℂ) × OnePoint ℂ` (identifying `ℂℙ¹` with `OnePoint ℂ` via `some z ↔ [1 : z]` and
  `none ↔ [0 : 1]`), cut out by `y = x * z` on `some z` and `x = 0 ∧ y ≠ 0` on `none`, with
  the projection `f : C(X, ℂ × ℂ)` and the blow-up ruling projection `π : C(X, OnePoint ℂ)`.
- We prove:
  1. `ℂ × ℂ` is contractible, `f` is surjective, `X` is path-connected, and every fiber
     `f ⁻¹' {y}` is contractible (singleton for `y ≠ 0`, homeomorphic to `ℂ` for `y = 0`).
  2. `f` is not proper (explicit sequence `n ↦ ((0, (n + 1 : ℂ)⁻¹), none)` whose image in
     `ℂ × ℂ` converges to `(0, 0)` while its limit `((0, 0), none)` lies outside `X`),
     matching Ekedahl's remark.
  3. Every open Euclidean ball `B_ε(0, 0) ⊂ ℂ × ℂ` (`ε > 0`) admits a continuous section
     `σ_ε : C(OnePoint ℂ, X)` of `π` landing inside `f ⁻¹' B_ε(0, 0)` (explicit smooth formula
     `some z ↦ ((δ * conj z / (1 + ‖z‖²), δ * ‖z‖² / (1 + ‖z‖²)), some z)`, `none ↦ ((0, δ), none)`
     with `δ = ε / 2`).
  4. For every nontrivial additive commutative group `A` (in particular `A = ZMod l` for any
     prime `l`, whose order is prime to `char ℂ = 0`) and every contravariant cohomology theory
     `H : ℕ → TopCat.{0}ᵒᵖ ⥤ AddCommGrpCat.{0}` satisfying `H^0(U) ≃+ LocallyConstant U A`
     naturally, `H^1(U) = 0` for spaces homeomorphic to `ℂ`, and Mayer-Vietoris exactness for
     binary open covers (`H^n(U) × H^n(V) → H^n(U ⊓ V) →[δ] H^{n+1}(T)`), there exists a class
     `y ∈ H^2(OnePoint ℂ)` whose pullback along `π` to `H^2(f ⁻¹' B_ε(0, 0))` is nonzero for
     every `ε > 0` (detected by `σ_ε`). Hence the stalk `(R^2 f_* A)_{(0, 0)}` does not vanish
     even though every fiber is contractible.

What is not formalized:
- We do not construct Grothendieck's étale site on `Scheme` or Artin's comparison theorem
  between classical/sheaf cohomology and étale cohomology with `ZMod l` coefficients; the
  counterexample is verified in the complex-analytic/topological setting over `ℂ` for any
  abstract cohomology theory obeying the standard `H^0`, `H^1(ℂ) = 0`, and Mayer-Vietoris axioms.

Credit: @yhay81
-/

open CategoryTheory Opposite TopologicalSpace

namespace OMA.S_mo_37345

theorem main : let X := {p : (ℂ × ℂ) × OnePoint ℂ // match p.2 with | some z => p.1.2 = p.1.1 * z | none => p.1.1 = 0 ∧ p.1.2 ≠ 0}; let f : C(X, ℂ × ℂ) := ⟨fun p => p.val.1, continuous_fst.comp continuous_subtype_val⟩; let π : C(X, OnePoint ℂ) := ⟨fun p => p.val.2, continuous_snd.comp continuous_subtype_val⟩; let ball : ℝ → Set (ℂ × ℂ) := fun ε => {y | ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2 < ε ^ 2}; ContractibleSpace (ℂ × ℂ) ∧ Function.Surjective f ∧ PathConnectedSpace X ∧ (∀ y : ℂ × ℂ, ContractibleSpace (f ⁻¹' {y})) ∧ ¬ IsProperMap f ∧ (∀ ε : ℝ, 0 < ε → ∃ σ : C(OnePoint ℂ, X), (∀ w, f (σ w) ∈ ball ε) ∧ (∀ w, π (σ w) = w)) ∧ (∀ (A : Type) [AddCommGroup A] [Nontrivial A] (H : ℕ → TopCat.{0}ᵒᵖ ⥤ AddCommGrpCat.{0}) (h0 : ∀ U : TopCat.{0}, (H 0).obj (op U) ≃+ LocallyConstant U A), (∀ (U V : TopCat.{0}) (g : U ⟶ V) (x : (H 0).obj (op V)), h0 U ((H 0).map g.op x) = (h0 V x).comap g.hom) → (∀ U : TopCat.{0}, Nonempty (U ≃ₜ ℂ) → Subsingleton ((H 1).obj (op U))) → (∀ (T : TopCat.{0}) (U V : Opens T), U ⊔ V = ⊤ → ∀ n : ℕ, ∃ δ : (H n).obj (op (TopCat.of (U ⊓ V : Set T))) →+ (H (n + 1)).obj (op T), ∀ c, δ c = 0 ↔ ∃ (a : (H n).obj (op (TopCat.of (U : Set T)))) (b : (H n).obj (op (TopCat.of (V : Set T)))), (H n).map (TopCat.ofHom ⟨Set.inclusion inf_le_left, continuous_inclusion inf_le_left⟩).op a - (H n).map (TopCat.ofHom ⟨Set.inclusion inf_le_right, continuous_inclusion inf_le_right⟩).op b = c) → ∃ y : (H 2).obj (op (TopCat.of (OnePoint ℂ))), y ≠ 0 ∧ ∀ (ε : ℝ), 0 < ε → (H 2).map (TopCat.ofHom ⟨fun p : f ⁻¹' ball ε => π p.val, π.continuous.comp continuous_subtype_val⟩).op y ≠ 0) := by sorry

end OMA.S_mo_37345
