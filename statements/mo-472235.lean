import Mathlib

/-!
# Explicit proof that the truncated polynomial algebra is not derived discrete

Source: https://mathoverflow.net/questions/472235

The question asks for an explicit infinite sequence of pairwise non-isomorphic
indecomposable complexes for `k[X]/(X^n)` with a fixed cohomology dimension vector.
The six-term family below works over every infinite field and for every `n ≥ 3`.
Any embedding of the natural numbers into the field gives the requested sequence.
The terms are finite free and the indecomposability and isomorphism claims hold
in the derived category of all modules. The complexes are bounded and projective,
so the claims also hold in the bounded derived category of finite-dimensional modules.

Bekkert, Drozd and Futorny establish derived wildness in Theorem A and give
a box-based construction in §3.2 of https://arxiv.org/abs/0812.4783.
The six-term scalar family below is given here. Bautista's *On derived tame
algebras* gives general results on families and generic complexes.
-/

open CategoryTheory

namespace OMA.S_mo_472235

universe u w

abbrev A (k : Type u) [Field k] (n : ℕ) :=
  AdjoinRoot ((Polynomial.X : Polynomial k) ^ n)

noncomputable abbrev x (k : Type u) [Field k] (n : ℕ) : A k n :=
  AdjoinRoot.root ((Polynomial.X : Polynomial k) ^ n)

noncomputable abbrev b (k : Type u) [Field k] (n : ℕ) : A k n := x k n ^ (n - 1)

/-- The free ranks in degrees zero through five. -/
abbrev termRank (j : ℤ) : ℕ :=
  if j = 0 ∨ j = 5 then 1 else if 1 ≤ j ∧ j ≤ 4 then 2 else 0

/-- Matrices act on column vectors, with rows indexed by the target. -/
noncomputable def differentialMatrix {k : Type u} [Field k] {n : ℕ} (a : k) (j : ℤ) :
    Matrix (Fin (termRank (j + 1))) (Fin (termRank j)) (A k n) :=
  if h : j = 0 then by
    subst j
    exact !![x k n; 0]
  else if h : j = 1 then by
    subst j
    exact !![0, x k n; b k n, 0]
  else if h : j = 2 then by
    subst j
    exact !![b k n, 0; b k n, b k n]
  else if h : j = 3 then by
    subst j
    exact !![0, x k n; b k n, algebraMap k (A k n) a * b k n]
  else if h : j = 4 then by
    subst j
    exact !![0, x k n]
  else 0

noncomputable def P {k : Type u} [Field k] {n : ℕ} (hn : 3 ≤ n) (a : k) :
    CochainComplex (ModuleCat.{u} (A k n)) ℤ :=
  CochainComplex.of (fun j => ModuleCat.of (A k n) (Fin (termRank j) → A k n))
    (fun j => ModuleCat.ofHom (Matrix.toLin' (differentialMatrix (n := n) a j))) (by
      have hx : x k n ^ n = 0 := by
        simpa only [map_pow, AdjoinRoot.mk_X] using
          (AdjoinRoot.mk_self (f := (Polynomial.X : Polynomial k) ^ n))
      have hxb : x k n * b k n = 0 := by
        change x k n * x k n ^ (n - 1) = 0
        rw [← pow_succ', show n - 1 + 1 = n by omega, hx]
      have hbb : b k n * b k n = 0 := by
        change x k n ^ (n - 1) * x k n ^ (n - 1) = 0
        rw [← pow_add, show n - 1 + (n - 1) = n + (n - 2) by omega, pow_add, hx, zero_mul]
      intro j
      suffices (differentialMatrix (n := n) a (j + 1) * differentialMatrix (n := n) a j :
          Matrix (Fin (termRank (j + 1 + 1))) (Fin (termRank j)) (A k n)) = 0 by
        rw [← ModuleCat.ofHom_comp, ← Matrix.toLin'_mul]
        exact (congrArg (fun M : Matrix (Fin (termRank (j + 1 + 1))) (Fin (termRank j))
          (A k n) => ModuleCat.ofHom (Matrix.toLin' M)) this).trans (by simp)
      have eqZero (i : ℤ) (h0 : i ≠ 0) (h1 : i ≠ 1) (h2 : i ≠ 2)
          (h3 : i ≠ 3) (h4 : i ≠ 4) : differentialMatrix (n := n) a i = 0 := by
        simp [differentialMatrix, h0, h1, h2, h3, h4]
      by_cases hj : 0 ≤ j ∧ j ≤ 3
      · obtain ⟨hj₁, hj₂⟩ := hj
        have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases h with rfl | rfl | rfl | rfl
        · change (!![0, x k n; b k n, 0] * !![x k n; 0] :
              Matrix (Fin 2) (Fin 1) (A k n)) = 0
          ext i l
          fin_cases i <;> fin_cases l <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm (b k n) (x k n), hxb]
        · change (!![b k n, 0; b k n, b k n] * !![0, x k n; b k n, 0] :
              Matrix (Fin 2) (Fin 2) (A k n)) = 0
          ext i l
          fin_cases i <;> fin_cases l <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm (b k n) (x k n), hxb, hbb]
        · change (!![0, x k n; b k n, algebraMap k (A k n) a * b k n] *
              !![b k n, 0; b k n, b k n] : Matrix (Fin 2) (Fin 2) (A k n)) = 0
          ext i l
          fin_cases i <;> fin_cases l <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, hxb, hbb, mul_assoc]
        · change (!![0, x k n] * !![0, x k n; b k n, algebraMap k (A k n) a * b k n] :
              Matrix (Fin 1) (Fin 2) (A k n)) = 0
          ext i l
          fin_cases i <;> fin_cases l <;>
            simp [Matrix.mul_apply, Fin.sum_univ_two, hxb]
          rw [mul_left_comm (x k n), hxb, mul_zero]
      · by_cases hi : j = 4
        · subst j
          rw [eqZero (4 + 1) (by decide) (by decide) (by decide) (by decide) (by decide)]
          simp
        · rw [eqZero j (by omega) (by omega) (by omega) (by omega) hi]
          simp)

/-- The explicit family has a common dimension vector and distinct indecomposable derived objects. -/
theorem main : ∀ (k : Type u) [Field k] [Infinite k] (n : ℕ) (hn : 3 ≤ n)
    [HasDerivedCategory.{w} (ModuleCat.{u} (A k n))],
    let restrict := ModuleCat.restrictScalars.{u} (algebraMap k (A k n))
    let Q := DerivedCategory.Q (C := ModuleCat.{u} (A k n))
    (∀ a j, FiniteDimensional k (restrict.obj ((P hn a).X j))) ∧
    (∀ (a : k) j, j < 0 ∨ 5 < j → Limits.IsZero ((P hn a).X j)) ∧
    (∀ a, Indecomposable (Q.obj (P hn a))) ∧
    Pairwise (fun a b : k => ¬ Nonempty (Q.obj (P hn a) ≅ Q.obj (P hn b))) ∧
    (∀ (a : k) (j : ℤ), Module.finrank k (restrict.obj ((P hn a).homology j)) =
      if j = 2 ∨ j = 3 then n - 2 else if 0 ≤ j ∧ j ≤ 5 then 1 else 0) := by
  sorry

end OMA.S_mo_472235
