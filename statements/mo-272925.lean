import Mathlib

/-!
# Non-representability of the Brauer group (Q/Z)^n by finite-type C-schemes (MO 272925)

Source: https://mathoverflow.net/questions/272925
Specifically, comment [3] on the question: for a smooth complex projective variety X, the Brauer
group H^2_et(X, G_m) is isomorphic to (Q/Z)^n for some n (n = b_2 - rho), and "it is certainly
not 'representable by a scheme'".

Formalized here (all self-contained):
1. Let QmodZ := Q / AddSubgroup.zmultiples (1 : Q). For every n >= 1, (Fin n -> QmodZ) is
   countably infinite, divisible (for every m >= 1, multiplication by m is surjective), not
   finitely generated as a Z-module, and for every m >= 1 its m-torsion subgroup is additively
   isomorphic to (Fin n -> ZMod m) (hence of exact cardinality m^n).
2. For every finitely generated C-algebra A (Algebra.FiniteType C A), the set of C-points
   (A ->ₐ[C] C) is either finite or uncountable (proved via Noether normalization, going-up,
   and Hilbert's Nullstellensatz).
3. Consequently, for any quasi-compact complex scheme of finite type (covered by finitely many
   affine charts Spec(A_i) with Algebra.FiniteType C (A_i)), its set of C-points is never
   countably infinite, and in particular admits no bijection with (Fin n -> QmodZ) for any
   n >= 1.

Note: The identification H^2_et(X, G_m) ≅ (Q/Z)^{b_2 - rho} for smooth complex projective
varieties and representability by ind-schemes or non-quasi-compact group schemes (e.g. an
infinite disjoint union of points) are not formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_272925

abbrev QmodZ : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

def torsionSub (G : Type) [AddCommGroup G] (m : ℕ) : AddSubgroup G where
  carrier := {x | m • x = 0}
  add_mem' := fun {a b} ha hb => by change m • (a + b) = 0; rw [smul_add, ha, hb, add_zero]
  zero_mem' := by change m • (0 : G) = 0; simp
  neg_mem' := fun {a} ha => by change m • (-a) = 0; rw [smul_neg, ha, neg_zero]

theorem main : (∀ (n : ℕ), 1 ≤ n → Infinite (Fin n → QmodZ) ∧ Countable (Fin n → QmodZ) ∧ (∀ m : ℕ, 0 < m → ∀ x : Fin n → QmodZ, ∃ y : Fin n → QmodZ, m • y = x) ∧ (∀ m : ℕ, 0 < m → Nonempty (↥(torsionSub (Fin n → QmodZ) m) ≃+ (Fin n → ZMod m)) ∧ Nat.card {x : Fin n → QmodZ // m • x = 0} = m ^ n) ∧ ¬ Module.Finite ℤ (Fin n → QmodZ)) ∧ (∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A], Finite (A →ₐ[ℂ] ℂ) ∨ ¬ Countable (A →ₐ[ℂ] ℂ)) ∧ (∀ (n k : ℕ), 1 ≤ n → ∀ (A : Fin k → Type) [∀ i, CommRing (A i)] [∀ i, Algebra ℂ (A i)] [∀ i, Algebra.FiniteType ℂ (A i)] (S : Type) (f : ∀ i : Fin k, (A i →ₐ[ℂ] ℂ) → S), (∀ s : S, ∃ i : Fin k, ∃ p : A i →ₐ[ℂ] ℂ, f i p = s) → (∀ i : Fin k, Function.Injective (f i)) → IsEmpty (S ≃ (Fin n → QmodZ))) := by sorry

end OMA.S_mo_272925
