import Mathlib

/-!
# Connecting Map to `l`-Torsion and `(Z/lZ)^{2g}` Cardinality in Abelian-Scheme Sequences

Source: https://mathoverflow.net/questions/277644 (question body giving the
long exact sequence from multiplication by `l` on `R^{2g-1} pi_* Z_l` and
identifying `H^0(S, R^{2g-1} pi_* mu_l)` with `l`-torsion sections).

This statement formalizes three exact algebraic cores:
1. **Connecting map exactness:**
   for any additive abelian groups `A, B, C`, any `l : ℕ`, and group
   homomorphisms `q : A →+ B`, `δ : B →+ C`, and `μC : C →+ C` with `μC c = l • c`,
   if `Function.Exact q δ` and `Function.Exact δ μC`, then `δ.range = μC.ker`
   (so `δ` lands in the `l`-torsion `C[l]`), `δ.ker = q.range`, and
   `B ⧸ q.range ≃+ μC.ker`.
2. **Mod-`l` quotient of a rank-`2g` free `ℤ`-module:**
   for any `g, l : ℕ` with `0 < l`, letting `μ : (Fin (2 * g) → ℤ) →+ (Fin (2 * g) → ℤ)`
   be `v ↦ l • v`, the quotient `(Fin (2 * g) → ℤ) ⧸ μ.range` is isomorphic to
   `Fin (2 * g) → ZMod l`, which has cardinality `l ^ (2 * g)`.
3. **Every element of `C[l]` has order dividing `l`:**
   if `c ∈ μC.ker` then `l • c = 0`, and if `l` is prime and `c ≠ 0` then
   `addOrderOf c = l`.

What is not formalized: etale cohomology `R^{2g-1} pi_* Z_l`, Leray filtrations,
or crystalline cohomology for `p`-torsion sections.

Credit: @yhay81
-/

namespace OMA.S_mo_277644

theorem main : (∀ (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] (l : ℕ) (q : A →+ B) (δ : B →+ C), Function.Exact q δ → Function.Exact δ (nsmulAddMonoidHom l) → δ.range = (nsmulAddMonoidHom l : C →+ C).ker ∧ δ.ker = q.range ∧ Nonempty ((B ⧸ q.range) ≃+ (nsmulAddMonoidHom l : C →+ C).ker)) ∧ (∀ (g l : ℕ), 0 < l → Nonempty (((Fin (2 * g) → ℤ) ⧸ (nsmulAddMonoidHom l : (Fin (2 * g) → ℤ) →+ _).range) ≃+ (Fin (2 * g) → ZMod l)) ∧ Nat.card (Fin (2 * g) → ZMod l) = l ^ (2 * g)) ∧ (∀ (C : Type) [AddCommGroup C] (l : ℕ), l.Prime → ∀ c : C, l • c = 0 → c ≠ 0 → addOrderOf c = l) := by sorry

end OMA.S_mo_277644
