/-
Stability of mixed complexes under open embeddings: Frobenius weights and excision exact sequence

Source: https://mathoverflow.net/questions/292326
For an open embedding j : U -> X with closed complement i : Z -> X over F_q,
the question asks directly how Rj_! K and Rj_* K stay mixed (Deligne Weil II),
using the curve excision sequence 0 -> j_! F -> j_* F -> i_* i^* j_* F -> 0
and Frobenius eigenvalue norms |alpha| = q^{w/2}.

We formalize both the exact Deligne Frobenius-weight algebra and the
excision-sequence dimension / spectrum closure theorem:
1. Deligne Frobenius weight calculus (for q : R with 1 < q):
   Say alpha : C is pure of weight w : Z if norm alpha = q ^ ((w : R) / 2). Prove:
   - Multiplicativity under tensor product: pure w1 * pure w2 -> pure (w1 + w2);
   - Inversion / duality: pure w (alpha != 0) -> alpha⁻¹ is pure (-w);
   - Tate twist Q_l(n): ((q : C) ^ (-n)) is pure (-2 * n);
   - Mixed weight-interval closure: if a <= b and norm alpha lies in
     [q^{a/2}, q^{b/2}], then for any extension where every eigenvalue comes
     from either A or C (both mixed in [a, b]), every eigenvalue of B stays
     mixed in [a, b]!
2. Excision exact sequence 0 -> A ->[f] B ->[g] C -> 0 (finite-dimensional K-spaces):
   - Exact additivity: finrank_K B = finrank_K A + finrank_K C;
   - Eigenvalue preservation for an invariant subspace: given a linear
     endomorphism T : B ->ₗ[K] B preserving range f (i.e. T (f a) = f (TA a))
     and inducing TC on C (i.e. g (T b) = TC (g b)), EVERY eigenvalue lam : K
     of T (i.e. exists b != 0, T b = lam • b) is EITHER an eigenvalue of TA
     OR an eigenvalue of TC!
   (This is the exact mechanism proving that if j_! F and i_* i^* j_* F are
    mixed in weights [a, b], then j_* F is mixed in weights [a, b]!)

Not formalized: Deligne's Weil II weight-preservation theorem for Rj_* on
higher-dimensional separated finite-type morphisms over F_q.

Conventions: fields and vector spaces live in Type; Frobenius eigenvalues live in C.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_292326

/-- Purity of a Frobenius eigenvalue alpha of weight w relative to q. -/
def IsPure (q : ℝ) (w : ℤ) (α : ℂ) : Prop :=
  ‖α‖ = q ^ ((w : ℝ) / 2)

/-- Mixedness of a Frobenius eigenvalue alpha in weight interval [a, b]. -/
def IsMixed (q : ℝ) (a b : ℤ) (α : ℂ) : Prop :=
  q ^ ((a : ℝ) / 2) ≤ ‖α‖ ∧ ‖α‖ ≤ q ^ ((b : ℝ) / 2)

theorem main : (∀ (q : ℝ) (w1 w2 n : ℤ) (α β : ℂ), 0 < q → (IsPure q w1 α → IsPure q w2 β → IsPure q (w1 + w2) (α * β)) ∧ (IsPure q w1 α → IsPure q (-w1) α⁻¹) ∧ IsPure q (-2 * n) ((q : ℂ) ^ (-n)) ∧ (IsPure q w1 α → ∀ a b : ℤ, a ≤ w1 → w1 ≤ b → 1 < q → IsMixed q a b α)) ∧ (∀ (K A B C : Type) [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C] [FiniteDimensional K A] [FiniteDimensional K B] [FiniteDimensional K C] (f : A →ₗ[K] B) (g : B →ₗ[K] C) (TA : A →ₗ[K] A) (TB : B →ₗ[K] B) (TC : C →ₗ[K] C), Function.Injective f → Function.Surjective g → LinearMap.range f = LinearMap.ker g → (∀ a : A, TB (f a) = f (TA a)) → (∀ b : B, g (TB b) = TC (g b)) → Module.finrank K B = Module.finrank K A + Module.finrank K C ∧ ∀ (μ : K) (b : B), b ≠ 0 → TB b = μ • b → (∃ a : A, a ≠ 0 ∧ TA a = μ • a) ∨ (∃ c : C, c ≠ 0 ∧ TC c = μ • c)) := by sorry

end OMA.S_mo_292326
