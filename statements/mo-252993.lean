import Mathlib

/-!
# Perfect Intersection and Linking Pairings from Poincaré Duality and UCT (MO 252993)

Source: https://mathoverflow.net/q/252993
Claim location: Question body (the perfect intersection pairing on torsion-free homology
`H_k(M; Z)_tf × H_{n-k}(M; Z)_tf → Z` and the perfect linking pairing on torsion homology
`H_k(M; Z)_tors × H_{n-k-1}(M; Z)_tors → Q/Z`) and comment 0 (that the existence of these
two pairings is a formal consequence of the universal coefficient theorem and Poincaré
duality with integral coefficients).

Let `H C : ℤ → Type u` be families of finitely generated abelian groups (representing
integral homology `H_k` and cohomology `H^k`), and fix `n : ℤ`. Write
- `T A := AddCommGroup.torsion A` for the torsion subgroup,
- `F A := A ⧸ AddCommGroup.torsion A` for the torsion-free quotient,
- `QZ := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)` for `ℚ / ℤ`.

Assume:
1. Integral Poincaré duality: `∀ k : ℤ, Nonempty (H k ≃+ C (n - k))`.
2. Integral Universal Coefficient Theorem:
   `∀ k : ℤ, Nonempty (C k ≃+ (H k →+ ℤ) × (T (H (k - 1)) →+ QZ))`.
   (Here `Ext¹_Z(A, Z)` is identified with `Hom_Z(T A, Q/Z)` for finitely generated `A`.)

Then:
1. For every finite abelian group `G`, Pontryagin duality holds:
   `Nonempty (G ≃+ (G →+ QZ))` and the canonical evaluation homomorphism
   `G →+ ((G →+ QZ) →+ QZ)` is bijective.
2. For every finitely generated abelian group `A`, `T A` is finite, `F A` is torsion-free,
   and `(A →+ ℤ)` is torsion-free and canonically isomorphic to `(F A →+ ℤ)`.
3. **Perfect intersection pairing:** For every `k : ℤ`, there exists a bi-additive pairing
   `I : F (H k) →+ (F (H (n - k)) →+ ℤ)` such that both `I` and `I.flip` are bijective.
4. **Perfect linking pairing:** For every `k : ℤ`, there exists a bi-additive pairing
   `L : T (H k) →+ (T (H (n - k - 1)) →+ QZ)` such that both `L` and `L.flip` are bijective.

This formalizes the algebraic deduction stated in comment 0; it does not construct étale
or crystalline cohomology with integral coefficients or prove Poincaré duality / UCT for
any specific cohomology theory.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_252993

theorem main : ∀ (n : ℤ) (H C : ℤ → Type u) [∀ k : ℤ, AddCommGroup (H k)] [∀ k : ℤ, Module.Finite ℤ (H k)] [∀ k : ℤ, AddCommGroup (C k)] [∀ k : ℤ, Module.Finite ℤ (C k)] (_hPD : ∀ k : ℤ, Nonempty (H k ≃+ C (n - k))) (_hUCT : ∀ k : ℤ, Nonempty (C k ≃+ (H k →+ ℤ) × (AddCommGroup.torsion (H (k - 1)) →+ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))))), (∀ (G : Type u) [AddCommGroup G] [Finite G], Nonempty (G ≃+ (G →+ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))) ∧ ∃ ev : G →+ ((G →+ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) →+ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))), (∀ g φ, ev g φ = φ g) ∧ Function.Bijective ev) ∧ (∀ (A : Type u) [AddCommGroup A] [Module.Finite ℤ A], Finite (AddCommGroup.torsion A) ∧ (∀ x : A ⧸ AddCommGroup.torsion A, ∀ m : ℤ, m ≠ 0 → m • x = 0 → x = 0) ∧ (∀ f : A →+ ℤ, ∀ m : ℤ, m ≠ 0 → m • f = 0 → f = 0) ∧ Nonempty ((A →+ ℤ) ≃+ ((A ⧸ AddCommGroup.torsion A) →+ ℤ))) ∧ (∀ k : ℤ, ∃ I : (H k ⧸ AddCommGroup.torsion (H k)) →+ ((H (n - k) ⧸ AddCommGroup.torsion (H (n - k))) →+ ℤ), Function.Bijective I ∧ Function.Bijective I.flip) ∧ (∀ k : ℤ, ∃ L : AddCommGroup.torsion (H k) →+ (AddCommGroup.torsion (H (n - k - 1)) →+ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))), Function.Bijective L ∧ Function.Bijective L.flip) := by sorry

end OMA.S_mo_252993
