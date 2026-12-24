import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Group.Prod

/-!
Source: https://mathoverflow.net/questions/221314
Credit: @Kay0k1

Fixed stem version of the convergence argument. Assume joint detection
by a tower (already stronger than mere convergence of spectra in the
presence of a derived limit). For a finite source this implies eventual
injectivity. Even a genuine inverse limit of finite abelian groups gives
no uniform bound from the source, and need never give surjectivity:
for each nontrivial finite abelian A and prescribed N we construct a
tower with every stage A times A and limit A, first detecting A at N
and having extra classes at every stage. No assertion about realization
of these towers by chromatic localizations is made.
-/

namespace OMA.S_mo_221314

def Compatible {B : Type} (p : ℕ → B → B) (x : ℕ → B) : Prop :=
  ∀ n, p n (x (n+1)) = x n

theorem main :
    (∀ (A : Type) [Fintype A] (B : ℕ → Type) (f : ∀ n, A → B n)
      (p : ∀ n, B (n+1) → B n), (∀ n x, p n (f (n+1) x) = f n x) →
      (∀ x y, (∀ n, f n x = f n y) → x = y) →
      ∃ N, ∀ n ≥ N, Function.Injective (f n)) ∧
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [Nontrivial A] (N : ℕ),
      ∃ (p : ℕ → A × A → A × A) (f : ℕ → A → A × A),
        (∀ n x y, p n (x + y) = p n x + p n y) ∧
        (∀ n x y, f n (x + y) = f n x + f n y) ∧
        (∀ a, Compatible p (fun n => f n a)) ∧
        (∀ x, Compatible p x → ∃! a, ∀ n, f n a = x n) ∧
        (∀ n, Function.Injective (f n) ↔ N ≤ n) ∧
        ∀ n, ¬ Function.Surjective (f n) := by
  sorry

end OMA.S_mo_221314
