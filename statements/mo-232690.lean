import Mathlib

namespace OMA.S_mo_232690
open scoped Matrix
namespace QGr

structure Param where
  c : ℝ
  d : ℝ
  hc : 0 ≤ c
  hd : 0 ≤ d
  pos : 0 < c + d

def wt (m : ℕ) (q : ℝ) (j : Fin m) : ℂ := (q : ℂ) ^ (2 * (m - 1 - j.val))

/-- Unitary FRT presentation with the quantum orthogonality relation.
Use all small models: equality of polynomial functions means equality
in every complex *-algebra satisfying the indicated relations. -/
structure Model (m : ℕ) (q : ℝ) where
  A : Type
  [ringA : Ring A]
  [starA : StarRing A]
  [algA : Algebra ℂ A]
  [smA : StarModule ℂ A]
  u : Matrix (Fin m) (Fin m) A
  rows : u * uᴴ = 1
  cols : uᴴ * u = 1
  orth : ∀ i k, ∑ j, wt m q j • (star (u i j) * u k j) =
    if i = k then algebraMap ℂ A (wt m q i) else 0
  row : ∀ i j l, j < l → u i j * u i l = (q : ℂ) • (u i l * u i j)
  col : ∀ i k j, i < k → u i j * u k j = (q : ℂ) • (u k j * u i j)
  cross : ∀ i k j l, i < k → j < l → u i l * u k j = u k j * u i l
  rect : ∀ i k j l, i < k → j < l →
    u i j * u k l - u k l * u i j = ((q - q⁻¹ : ℝ) : ℂ) • (u i l * u k j)

instance {m : ℕ} {q : ℝ} (M : Model m q) : Ring M.A := M.ringA
instance {m : ℕ} {q : ℝ} (M : Model m q) : StarRing M.A := M.starA
instance {m : ℕ} {q : ℝ} (M : Model m q) : Algebra ℂ M.A := M.algA
instance {m : ℕ} {q : ℝ} (M : Model m q) : StarModule ℂ M.A := M.smA

abbrev Ambient (m : ℕ) (q : ℝ) := (M : Model m q) → M.A

def U (m : ℕ) (q : ℝ) : Matrix (Fin m) (Fin m) (Ambient m q) :=
  Matrix.of fun i j M => M.u i j

/-- Use orthogonal complement for ranks above half the dimension. -/
abbrev rankG (n m : ℕ) := min n (m - n)

def front {n m : ℕ} (i : Fin (rankG n m)) : Fin m :=
  ⟨i.val, by have h : i.val < min n (m - n) := i.isLt; omega⟩

def back {n m : ℕ} (i : Fin (rankG n m)) : Fin m :=
  ⟨m - 1 - i.val, by have h : i.val < min n (m - n) := i.isLt; omega⟩

/-- Paired rows give the orbit seed c(I-J^σ) of Dijkhuizen–Stokman
§6 (6.1) for q^σ = √(d/c), and include the two boundary cases. -/
noncomputable def frame (n m : ℕ) (q : ℝ) (p : Param) :
    Matrix (Fin (rankG n m)) (Fin m) (Ambient m q) :=
  (Real.sqrt p.d : ℂ) • (U m q).submatrix (front (n := n)) id +
  (Real.sqrt p.c : ℂ) • (U m q).submatrix (back (n := n)) id

noncomputable def gram (n m : ℕ) (q : ℝ) (p : Param) :=
  (frame n m q p)ᴴ * frame n m q p

def fiber (n m : ℕ) (q : ℝ) (p : Param) :=
  StarAlgebra.adjoin ℂ (Set.range fun ij : Fin m × Fin m => gram n m q p ij.1 ij.2)

def base (m : ℕ) (q : ℝ) (f : Param → ℝ) : Param → Ambient m q :=
  fun p => algebraMap ℂ (Ambient m q) (f p : ℂ)

def total (n m : ℕ) (q : ℝ) :=
  StarAlgebra.adjoin ℂ ({base m q Param.c, base m q Param.d} ∪
    Set.range fun ij : Fin m × Fin m => fun p : Param => gram n m q p ij.1 ij.2)

noncomputable def z (n : ℕ) (q : ℝ) (p : Param) (j : Fin (n+1)) :=
  (Real.sqrt p.d : ℂ) • U (n+1) q 0 j + (Real.sqrt p.c : ℂ) • U (n+1) q (Fin.last n) j

def traceValue (n m : ℕ) (q : ℝ) (p : Param) : ℂ :=
  ∑ i : Fin (rankG n m), ((p.d : ℂ) * wt m q (front (n := n) i) +
    (p.c : ℂ) * wt m q (back (n := n) i))

end QGr
open QGr

theorem main : ∀ (m : ℕ) (q : ℝ), 0 < q → q < 1 →
    ∀ n : ℕ, 0 < n → n < m →
    (∀ p : Param,
      (total n m q).map (Pi.evalStarAlgHom ℂ (fun _ : Param => Ambient m q) p) =
        fiber n m q p ∧
      frame n m q p * (frame n m q p)ᴴ = ((p.c + p.d : ℝ) : ℂ) • 1 ∧
      (gram n m q p)ᴴ = gram n m q p ∧
      gram n m q p * gram n m q p = ((p.c + p.d : ℝ) : ℂ) • gram n m q p ∧
      ∑ j, wt m q j • gram n m q p j j =
        algebraMap ℂ (Ambient m q) (traceValue n m q p)) ∧
    (∃ χ : Ambient m q →⋆ₐ[ℂ] ℂ, ∃ a b : Fin m, ∀ p : Param,
      χ (gram n m q p a a) = (p.d : ℂ) ∧ χ (gram n m q p b b) = (p.c : ℂ)) ∧
    (m = n + 1 → ∀ p : Param, fiber n (n+1) q p =
      StarAlgebra.adjoin ℂ (Set.range fun ij : Fin (n+1) × Fin (n+1) =>
        star (z n q p ij.1) * z n q p ij.2)) := by sorry

end OMA.S_mo_232690
