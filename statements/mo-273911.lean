import Mathlib

/-!
# Direct Factors vs Isogenous Factors of Jacobians: Idempotents vs Poincaré Reducibility

Source: https://mathoverflow.net/q/273911 (question body asking which abelian
varieties appear as direct factors of a Jacobian; comment `[1]` by abx proving
that every abelian variety is isogenous to a direct factor via Poincaré
reducibility, while direct-factor isomorphism is subtler).

This statement formalizes four exact algebraic pillars contrasting direct
summands (`e^2 = e`) with Poincaré-reducibility isogenies (`σ^2 = n σ`):

1. Exact direct-factor splitting from a genuine idempotent `e : J →+ J`
   (`e ∘ e = e`): `f := id_J - e` is idempotent, orthogonal to `e`, sums to
   `id_J`, and `(x, y) ↦ x + y` gives a bijection `e.range × f.range → J`.
2. Exact Poincaré reducibility quasi-idempotent `σ : J →+ J` (`σ ∘ σ = n • σ`):
   `τ := n • id_J - σ` satisfies `τ^2 = n τ`, `στ = τσ = 0`, `σ + τ = n id_J`,
   `σ.range ∩ τ.range ⊆ J[n]`, and `n • J ⊆ σ.range + τ.range`.
3. Non-splitting counterexamples over `ℤ` and `ℤ/4ℤ`:
   - `σ(x, y) = (x+y, x+y)`, `τ(x, y) = (x-y, y-x)` satisfy `σ^2 = 2σ`,
     `τ^2 = 2τ`, `σ + τ = 2 id`, yet `(1, 0) ∉ σ.range + τ.range`;
   - in `ZMod 4`, the subgroup `2(ZMod 4) = {0, 2}` has no direct-sum complement.
4. Over `ℚ` (modeling the isogeny category `End^0(J) = ℚ ⊗ End(J)`), for
   `n ≥ 1` and `σ^2 = n σ`, `e := n⁻¹ • σ` is an exact idempotent `e^2 = e`.

What is not formalized: Poincaré's complete reducibility theorem for abelian
varieties, Poonen's Bertini theorem over finite fields, or Torelli's theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_273911

theorem main :
    (∀ (J : Type) [AddCommGroup J] (e : J →+ J),
      (∀ x : J, e (e x) = e x) →
      let f : J →+ J := AddMonoidHom.id J - e
      (∀ x : J, f (f x) = f x) ∧
      (∀ x : J, e (f x) = 0) ∧
      (∀ x : J, f (e x) = 0) ∧
      (∀ x : J, e x + f x = x) ∧
      Function.Bijective (fun p : e.range × f.range ↦ p.1.1 + p.2.1)) ∧
    (∀ (J : Type) [AddCommGroup J] (σ : J →+ J) (n : ℕ),
      (∀ x : J, σ (σ x) = n • σ x) →
      let τ : J →+ J := n • AddMonoidHom.id J - σ
      (∀ x : J, τ (τ x) = n • τ x) ∧
      (∀ x : J, σ (τ x) = 0) ∧
      (∀ x : J, τ (σ x) = 0) ∧
      (∀ x : J, σ x + τ x = n • x) ∧
      (∀ x ∈ σ.range ⊓ τ.range, n • x = 0) ∧
      (∀ x : J, ∃ a ∈ σ.range, ∃ b ∈ τ.range, a + b = n • x)) ∧
    (let σ : (ℤ × ℤ) →+ (ℤ × ℤ) :=
        { toFun := fun p ↦ (p.1 + p.2, p.1 + p.2)
          map_zero' := by simp
          map_add' := fun a b ↦ by ext <;> simp <;> ring }
      let τ : (ℤ × ℤ) →+ (ℤ × ℤ) :=
        { toFun := fun p ↦ (p.1 - p.2, p.2 - p.1)
          map_zero' := by simp
          map_add' := fun a b ↦ by ext <;> simp <;> ring }
      (∀ p : ℤ × ℤ, σ (σ p) = (2 : ℕ) • σ p ∧ τ (τ p) = (2 : ℕ) • τ p ∧ σ p + τ p = (2 : ℕ) • p) ∧
      (¬ ∃ a ∈ σ.range, ∃ b ∈ τ.range, a + b = (1, 0)) ∧
      (∀ H : AddSubgroup (ZMod 4),
        ¬ (AddSubgroup.zmultiples (2 : ZMod 4) ⊓ H = ⊥ ∧ AddSubgroup.zmultiples (2 : ZMod 4) ⊔ H = ⊤))) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℚ V] (σ : V →ₗ[ℚ] V) (n : ℕ),
      1 ≤ n → (∀ x : V, σ (σ x) = (n : ℚ) • σ x) →
      let e : V →ₗ[ℚ] V := ((n : ℚ)⁻¹) • σ
      ∀ x : V, e (e x) = e x) := by
  sorry

end OMA.S_mo_273911
