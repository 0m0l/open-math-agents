import Mathlib.Algebra.Algebra.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.Abel

/-!
# MO 445894, part (b). A sufficient condition for a finite-rank model

https://mathoverflow.net/questions/445894

Work over a point, or apply the criterion on stalks of an inclusion of dg-algebras
over a common smooth base. The small algebra at stage zero is the given finite-rank
dg-manifold model. Allow a countable sequence of new pairs u,v in degrees -2,-1,
with du=v, dv=0. Take ordinary free graded commutative extensions, not completions.
Thus old coefficients are on the right in a polynomial in u times an exterior
algebra in v. The criterion uses only the corresponding normal forms and the
Leibniz formulas on monomials. It also applies to more general nested complexes
admitting those formulas. The ambient ring is allowed to be noncommutative because
odd generators anticommute.

T n q is the degree q part of stage n inside the total algebra A. At a point one
may use the result with a degreewise finite model, including the ground field.
The large object is the union in each degree. The conclusion states that inclusion
induces surjections and injections on cohomology in every degree. No splitting of
complexes, homotopy, or cohomology comparison is required in the hypotheses.
-/
namespace OMA.S_mo_445894
variable {K A : Type} [Field K] [CharZero K] [Ring A] [Algebra K A]

def E (u : A) (r : ℕ) (x : A) := u^(r+1) * x
def O (u v : A) (r : ℕ) (x : A) := u^r * v * x

def poly (u v a : A) {m : ℕ} (b c : Fin m → A) :=
  a + ∑ r, (E u r.val (b r) + O u v r.val (c r))

def Coeff (U : ℤ → Submodule K A) (q : ℤ) {m : ℕ} (b c : Fin m → A) :=
  ∀ r, b r ∈ U (q + 2 * (r.val + 1)) ∧ c r ∈ U (q + 2 * r.val + 1)

structure Tower (K A : Type) [Field K] [CharZero K] [Ring A] [Algebra K A] where
  T : ℕ → ℤ → Submodule K A
  d : A →ₗ[K] A
  u : ℕ → A
  v : ℕ → A
  dd : ∀ x, d (d x) = 0
  diff : ∀ n q x, x ∈ T n q → d x ∈ T n (q+1)
  nested : ∀ n q, T n q ≤ T (n+1) q
  evenMem : ∀ n q r x, x ∈ T n (q + 2 * ((r : ℕ) + 1)) → E (u n) r x ∈ T (n+1) q
  oddMem : ∀ n q r x, x ∈ T n (q + 2 * (r : ℕ) + 1) → O (u n) (v n) r x ∈ T (n+1) q
  de : ∀ n r x, d (E (u n) r x) =
    E (u n) r (d x) + O (u n) (v n) r (((r : K) + 1) • x)
  do' : ∀ n r x, d (O (u n) (v n) r x) = O (u n) (v n) r (-(d x))
  expand : ∀ n q x, x ∈ T (n+1) q → ∃ (a : A) (m : ℕ) (b c : Fin m → A),
    a ∈ T n q ∧ Coeff (T n) q b c ∧ x = poly (u n) (v n) a b c
  free : ∀ n q a {m : ℕ} (b c : Fin m → A), a ∈ T n q → Coeff (T n) q b c →
    poly (u n) (v n) a b c = 0 → a = 0 ∧ (∀ r, b r = 0) ∧ ∀ r, c r = 0

def UnionPart (F : Tower K A) (q : ℤ) (x : A) := ∃ n, x ∈ F.T n q

theorem main : ∀ {K A : Type} [Field K] [CharZero K] [Ring A] [Algebra K A]
    (F : Tower K A) (q : ℤ),
    (∀ x, UnionPart F q x → F.d x = 0 → ∃ a y, a ∈ F.T 0 q ∧ F.d a = 0 ∧
      UnionPart F (q-1) y ∧ x = a + F.d y) ∧
    (∀ a, a ∈ F.T 0 q → (∃ y, UnionPart F (q-1) y ∧ F.d y = a) →
      ∃ z, z ∈ F.T 0 (q-1) ∧ F.d z = a) := by
  sorry

end OMA.S_mo_445894
