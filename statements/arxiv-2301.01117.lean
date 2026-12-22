import Mathlib

namespace OMA.S_arxiv_2301_01117

open Polynomial
abbrev P := Polynomial ℂ

/-- A term of a degree-d ternary form is c x^i y^j z^(d-i-j). -/
structure Term where
  i : ℕ
  j : ℕ
  c : ℂ

abbrev Form := List Term

noncomputable def restrictLine (d : ℕ) (f : Form) (x y z : P) : P :=
  (f.map fun t => C t.c * x ^ t.i * y ^ t.j * z ^ (d - (t.i + t.j))).sum

/-- A transverse line has d distinct intersections, all in the chosen affine parameter. -/
def transverse (d : ℕ) (p : P) : Prop :=
  p.natDegree = d ∧ ∀ t : ℂ, p.eval t = 0 → p.derivative.eval t ≠ 0

def reduced (d : ℕ) (f : Form) : Prop :=
  ∃ a b : Fin 3 → ℂ, transverse d (restrictLine d f
    (C (a 0) + X * C (b 0)) (C (a 1) + X * C (b 1)) (C (a 2) + X * C (b 2)))

/-- In some frame the projection from (0:1:0) has constant intersection multiplicity
there and all other intersections are transverse, except on lines contained in the curve. -/
def supersolvable (d : ℕ) (f : Form) : Prop :=
  ∃ M : Matrix (Fin 3) (Fin 3) ℂ, M.det ≠ 0 ∧ ∃ m < d,
    ∀ a c : ℂ, (a ≠ 0 ∨ c ≠ 0) →
      let coord := fun i => C (M i 0 * a + M i 2 * c) + X * C (M i 1)
      let p := restrictLine d f (coord 0) (coord 1) (coord 2)
      p = 0 ∨ transverse m p

abbrev Triple := Fin 3 → ℕ → ℕ → ℂ

def bounded (e : ℕ) (A : Triple) : Prop :=
  ∀ r i j, e < i + j → A r i j = 0

noncomputable def shifted (A : Triple) (r : Fin 3) (i j u v : ℕ) : ℂ :=
  if u ≤ i ∧ v ≤ j then A r (i-u) (j-v) else 0

/-- Coefficient (i,j) of the dot product with the three homogeneous partial derivatives. -/
noncomputable def relation (d : ℕ) (f : Form) (A : Triple) (i j : ℕ) : ℂ :=
  (f.map fun t => t.c * ((t.i : ℂ) * shifted A 0 i j (t.i-1) t.j +
    (t.j : ℂ) * shifted A 1 i j t.i (t.j-1) +
    ((d-(t.i+t.j) : ℕ) : ℂ) * shifted A 2 i j t.i t.j)).sum

noncomputable def component (e : ℕ) (A : Triple) (r : Fin 3) (x y : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (e+1), ∑ j ∈ Finset.range (e+1-i), A r i j * x^i * y^j

/-- The two independent homogeneous Jacobian syzygies in Saito's criterion. -/
def freeCurve (d : ℕ) (f : Form) : Prop :=
  ∃ e g : ℕ, e + g = d - 1 ∧ ∃ A B : Triple,
    bounded e A ∧ bounded g B ∧
    (∀ i j, relation d f A i j = 0) ∧ (∀ i j, relation d f B i j = 0) ∧
    ∃ x y : ℂ, ∃ r s : Fin 3,
      component e A r x y * component g B s x y ≠ component e A s x y * component g B r x y

theorem main : ∀ d : ℕ, 0 < d → ∀ f : Form, (∀ t ∈ f, t.i + t.j ≤ d) →
    reduced d f → supersolvable d f → freeCurve d f := by sorry

end OMA.S_arxiv_2301_01117
