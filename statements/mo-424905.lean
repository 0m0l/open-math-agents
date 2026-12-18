import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace OMA.S_mo_424905

/-!
Lubin-Tate polynomials, iterates, and valuations without uniformizers for mo-424905:
Let Omega be an algebraically closed field equipped with a non-archimedean valuation
v : Valuation Omega Gamma0 (in multiplicative notation, O_Omega = v.integer = {x | v x <= 1}
and P_Omega = {x | v x < 1}), and let pi in Omega satisfy 0 < v pi < 1.
Let f in Omega[X] be a monic Lubin-Tate polynomial of degree q >= 2 of the form
f(X) = X^q + pi * (a_{q-1} X^{q-1} + ... + a_2 X^2) + pi * X with a_j in O_Omega.

1. Valuation and maximal ideal P_Omega without a uniformizer:
   (a) P_Omega = {x in O_Omega | v x < 1} is the set of non-units (the unique maximal
       ideal) of O_Omega, defined directly from v without requiring any uniformizer.
   (b) Since Omega is algebraically closed, every nonzero element of P_Omega has an
       n-th root in P_Omega with strictly larger valuation for every n >= 2.
   (c) Consequently, P_Omega is not principal in O_Omega (Omega has no uniformizer).
   (d) For any subfield i : K ->+* Omega, v restricts to v.comap i and satisfies
       v(x)^n = (v.comap i)(a) whenever x^n = i(a).

2. Lubin-Tate polynomial iterates f^(m), scalar action, typo refutation, and torsion:
   (a) For every m >= 1, the m-fold iterate f^(m) is monic of degree q^m, has constant
       term 0 and linear coefficient pi^m, preserves P_Omega, and evaluates via
       f^(m)(lambda) = (f.eval)^[m](lambda).
   (b) For any multiplicative action endo : O_Omega -> Omega -> Omega satisfying
       endo(pi) = f.eval and endo(a * b) = endo(a) o endo(b) (Childress Corollary 5.3),
       we have f^(m)(lambda) = endo(pi^m, lambda) for all m >= 1 and lambda in P_Omega,
       whereas as polynomials in Omega[X], f^(m)(X) != C(endo(pi^m, lambda)), confirming
       that the printed identity f^(m)(X) = pi_K^m ._f lambda is a typo for
       f^(m)(lambda) = pi_K^m ._f lambda.
   (c) Every root lambda in Omega of f^(m)(lambda) = 0 lies in P_Omega, and f admits a
       nonzero root lambda in P_Omega (which is a nonzero root of f^(m) for all m >= 1).
-/

/-- Recursive polynomial iterates: polyIter f 0 = X, polyIter f (m + 1) = f(polyIter f m). -/
noncomputable def polyIter {R : Type} [Semiring R] (f : Polynomial R) : ℕ → Polynomial R
  | 0 => Polynomial.X
  | m + 1 => f.comp (polyIter f m)

/-- A monic Lubin-Tate polynomial of degree q >= 2 with parameter pi over O_Omega = v.integer. -/
def IsLubinTatePoly {Ω Γ₀ : Type} [Field Ω] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation Ω Γ₀) (π : Ω) (q : ℕ) (f : Polynomial Ω) : Prop :=
  2 ≤ q ∧ f.Monic ∧ f.natDegree = q ∧ f.coeff 0 = 0 ∧ f.coeff 1 = π ∧
    ∀ j : ℕ, 2 ≤ j → j < q → ∃ a : Ω, v a ≤ 1 ∧ f.coeff j = π * a

theorem main :
    ∀ (Ω Γ₀ : Type) [Field Ω] [IsAlgClosed Ω] [LinearOrderedCommGroupWithZero Γ₀]
      (v : Valuation Ω Γ₀) (π : Ω) (q : ℕ) (f : Polynomial Ω)
      (_hπ0 : 0 < v π) (hπ1 : v π < 1),
      IsLubinTatePoly v π q f →
      ((∀ x : v.integer, ¬ IsUnit x ↔ v x.1 < 1) ∧
       (∀ x : Ω, 0 < v x → v x < 1 → ∀ n : ℕ, 2 ≤ n →
         ∃ y : Ω, y ^ n = x ∧ v x < v y ∧ v y < 1) ∧
       (¬ ∃ ϖ : v.integer, v ϖ.1 < 1 ∧
         ∀ x : v.integer, v x.1 < 1 → ∃ u : v.integer, x = ϖ * u) ∧
       (∀ (K : Type) [Field K] (i : K →+* Ω) (a : K) (x : Ω) (n : ℕ),
         x ^ n = i a → v x ^ n = (v.comap i) a)) ∧
      ((∀ m : ℕ, 1 ≤ m →
        (polyIter f m).Monic ∧
        (polyIter f m).natDegree = q ^ m ∧
        (polyIter f m).coeff 0 = 0 ∧
        (polyIter f m).coeff 1 = π ^ m ∧
        (∀ lam : Ω, v lam < 1 →
          v ((polyIter f m).eval lam) < 1 ∧
          (polyIter f m).eval lam = (fun x => f.eval x)^[m] lam)) ∧
       (∀ (endo : v.integer → Ω → Ω),
        (∀ x : Ω, endo ⟨π, le_of_lt hπ1⟩ x = f.eval x) →
        (∀ a b : v.integer, ∀ x : Ω, endo (a * b) x = endo a (endo b x)) →
        ∀ m : ℕ, 1 ≤ m → ∀ lam : Ω, v lam < 1 →
          (polyIter f m).eval lam = endo (⟨π, le_of_lt hπ1⟩ ^ m) lam ∧
          polyIter f m ≠ Polynomial.C (endo (⟨π, le_of_lt hπ1⟩ ^ m) lam)) ∧
       (∀ m : ℕ, 1 ≤ m → ∀ lam : Ω, (polyIter f m).eval lam = 0 → v lam < 1) ∧
       (∃ lam : Ω, lam ≠ 0 ∧ v lam < 1 ∧
         ∀ m : ℕ, 1 ≤ m → (polyIter f m).eval lam = 0)) := by
  sorry

end OMA.S_mo_424905
