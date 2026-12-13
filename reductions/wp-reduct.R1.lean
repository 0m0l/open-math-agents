-- Credit: @dynamicwebpaige
import OMAStatements.S_wp_reduct

/-!
# Reduction R1 for `wp-reduct`

Exact, zero-strengthening case split of `OMA.S_wp_reduct.main` (Thomas's conjecture on reducts of
finitely bounded homogeneous structures) on whether the structure `M` belongs to the solved
structural regime:

* `H1`: Finiteness of closed supergroups of `Aut(M)` in `Sym(ℕ)` for every finitely bounded
  homogeneous structure `M` satisfying any of the following:
  1. All relations are unary or nullary (`∀ i, ar i ≤ 1`);
  2. `Aut(M)` contains a finite-partition symmetric product `∏_{t : Fin r} Sym(C_t)` (covering all
     unary/nullary structures, finite-constant expansions, equivalence relations `E_{k, ∞}` with
     finitely many classes, and complete multipartite graphs `K_{∞, ..., ∞}`);
  3. `Aut(M)` contains the automorphism group of an infinite-class homogeneous equivalence
     relation `E_{∞, k}` (`ℕ ≃ ℕ × Fin k`) or `E_{∞, ∞}` (`ℕ ≃ ℕ × ℕ`);
  4. `Aut(M)` contains a conjugate of `Aut(ℚ, <)` (covering the dense linear order `(ℚ, <)` and
     all five of its reducts via Cameron's 1976 classification theorem).
* `H2`: The exact complementary regime (`¬ Q m ar M`).

Logically `(H1 ∧ H2) ↔ main` with zero strengthening.
-/

namespace OMA.R_wp_reduct_R1

open OMA.S_wp_reduct

/-- Solved structural regime: unary/nullary structures, finite-partition symmetric products,
infinite-class homogeneous equivalence relations `E_{∞, k}` and `E_{∞, ∞}`, and structures
whose automorphism group contains a conjugate of `Aut(ℚ, <)`. -/
def H1 : Prop :=
  ∀ (m : ℕ) (ar : Fin m → ℕ) (M : Str m ar ℕ),
    ((∀ i : Fin m, ar i ≤ 1) ∨
      (∃ (r : ℕ) (c : ℕ → Fin r),
        ∀ σ : Equiv.Perm ℕ, (∀ x, c (σ x) = c x) → IsAut M σ) ∨
      (∃ (k : ℕ) (e : ℕ ≃ ℕ × Fin k),
        ∀ σ : Equiv.Perm ℕ, (∀ x y, (e x).1 = (e y).1 ↔ (e (σ x)).1 = (e (σ y)).1) →
          IsAut M σ) ∨
      (∃ e : ℕ ≃ ℕ × ℕ,
        ∀ σ : Equiv.Perm ℕ, (∀ x y, (e x).1 = (e y).1 ↔ (e (σ x)).1 = (e (σ y)).1) →
          IsAut M σ) ∨
      (∃ e : ℕ ≃ ℚ,
        ∀ σ : Equiv.Perm ℕ, (∀ x y, e x < e y ↔ e (σ x) < e (σ y)) → IsAut M σ)) →
    Homogeneous M → FinitelyBounded M →
      {H : Subgroup (Equiv.Perm ℕ) | IsClosed' H ∧ ∀ σ, IsAut M σ → σ ∈ H}.Finite

/-- Complementary open regime: exact negation of the `H1` structural condition on `(m, ar, M)`. -/
def H2 : Prop :=
  ∀ (m : ℕ) (ar : Fin m → ℕ) (M : Str m ar ℕ),
    ¬ ((∀ i : Fin m, ar i ≤ 1) ∨
      (∃ (r : ℕ) (c : ℕ → Fin r),
        ∀ σ : Equiv.Perm ℕ, (∀ x, c (σ x) = c x) → IsAut M σ) ∨
      (∃ (k : ℕ) (e : ℕ ≃ ℕ × Fin k),
        ∀ σ : Equiv.Perm ℕ, (∀ x y, (e x).1 = (e y).1 ↔ (e (σ x)).1 = (e (σ y)).1) →
          IsAut M σ) ∨
      (∃ e : ℕ ≃ ℕ × ℕ,
        ∀ σ : Equiv.Perm ℕ, (∀ x y, (e x).1 = (e y).1 ↔ (e (σ x)).1 = (e (σ y)).1) →
          IsAut M σ) ∨
      (∃ e : ℕ ≃ ℚ,
        ∀ σ : Equiv.Perm ℕ, (∀ x y, e x < e y ↔ e (σ x) < e (σ y)) → IsAut M σ)) →
    Homogeneous M → FinitelyBounded M →
      {H : Subgroup (Equiv.Perm ℕ) | IsClosed' H ∧ ∀ σ, IsAut M σ → σ ∈ H}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_wp_reduct.main := by
  intro h1 h2 m ar M hhom hfb
  by_cases hq :
      (∀ i : Fin m, ar i ≤ 1) ∨
        (∃ (r : ℕ) (c : ℕ → Fin r),
          ∀ σ : Equiv.Perm ℕ, (∀ x, c (σ x) = c x) → IsAut M σ) ∨
        (∃ (k : ℕ) (e : ℕ ≃ ℕ × Fin k),
          ∀ σ : Equiv.Perm ℕ, (∀ x y, (e x).1 = (e y).1 ↔ (e (σ x)).1 = (e (σ y)).1) →
            IsAut M σ) ∨
        (∃ e : ℕ ≃ ℕ × ℕ,
          ∀ σ : Equiv.Perm ℕ, (∀ x y, (e x).1 = (e y).1 ↔ (e (σ x)).1 = (e (σ y)).1) →
            IsAut M σ) ∨
        (∃ e : ℕ ≃ ℚ,
          ∀ σ : Equiv.Perm ℕ, (∀ x y, e x < e y ↔ e (σ x) < e (σ y)) → IsAut M σ)
  · exact h1 m ar M hq hhom hfb
  · exact h2 m ar M hq hhom hfb

end OMA.R_wp_reduct_R1
