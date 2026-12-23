import Mathlib
/-! # Correspondence between dual center and linear characters of finite reductive group
https://mathoverflow.net/questions/239891

Split type A lattice formulation of the proposed counterexample to step 2.
The cocharacters of the diagonal torus of SL_n are the sum-zero tuples.
The roots evaluate by coordinate differences; under split torus duality the
same tuples are weights of PGL_n, evaluated on its simple coroots by the
same differences. Frobenius minus identity on the lattice is q-1.
-/
namespace OMA.S_mo_239891

def L (n : ℕ) := {x : Fin n → ℤ // ∑ i, x i = 0}

def sameClass {n : ℕ} (m : ℤ) (x y : L n) : Prop :=
  ∃ z : L n, ∀ i, x.val i - y.val i = m * z.val i

/-- For every prime power q>2 take n=q-1. The class of a primitive scalar
in the dual SL_n is killed by every root on rational points, yet is nonzero
on the full primal torus (the algebraic coroot subtorus in adjoint type A),
and admits no lift killed integrally by every root. -/
theorem main : ∀ q : ℕ, IsPrimePow q → 2 < q → let n := q-1
  ∃ x : L n, (∀ i, (x.val i : ZMod n) = 1) ∧
    (∀ i j, ((x.val i - x.val j : ℤ) : ZMod n) = 0) ∧
    ¬ sameClass n x ⟨0, by simp⟩ ∧
    ¬ ∃ y : L n, sameClass n x y ∧ ∀ i j, y.val i - y.val j = 0 := by sorry
end OMA.S_mo_239891
