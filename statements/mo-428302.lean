import Mathlib

/-!
# Are these CW-complexes homotopy dominated by each other?

Source: https://mathoverflow.net/questions/428302
Credit: @myonlinecode1988

The source: for a prime `i`, let `K_i` be the 2-dimensional CW-complex with a single vertex
associated with the presentation
`P_i = ⟨ r, s, t | s^2 = t^3, [r^2, s^(2i+1)] = 1, [r^2, t^(3i+1)] = 1 ⟩`.
Question: for `i ≠ j`, are `K_i` and `K_j` homotopy dominated by each other?
Here `Y` is homotopy dominated by `X` if there are maps `f : X → Y` and `g : Y → X` with
`f ∘ g` homotopic to the identity of `Y`.

THIS IS AN OPEN YES/NO QUESTION, not a claim of the source: the source does not say which answer
is expected. `main` states it in the affirmative polarity (for all primes `i ≠ j`, `K_i` is
homotopy dominated by `K_j`; since the quantifier is symmetric in `i` and `j` this is the same as
mutual domination for every pair). A proof of `main` or of its negation both settle the question.

Mathlib has no presentation complex, so the standard one is built here: a wedge of three circles
(one per generator) with one closed disc per relator glued along the relator word, the boundary
circle of the disc being cut into as many equal arcs as the word has letters.
Conventions: the relation `s^2 = t^3` is the relator `s^2 t^(-3)` and `[a, b] = a b a⁻¹ b⁻¹`
(other conventions change a relator by a cyclic permutation or an inversion, hence give a
homeomorphic complex).
-/

namespace OMA.S_mo_428302

open Complex

/-- A letter: a generator (`0 = r`, `1 = s`, `2 = t`) and a sign (`true` = the generator,
`false` = its inverse). -/
abbrev Letter : Type := Fin 3 × Bool

/-- The word `g^n` (if `e = true`) or `g^(-n)` (if `e = false`). -/
def pow (g : Fin 3) (e : Bool) (n : ℕ) : List Letter := List.replicate n (g, e)

/-- The commutator word `a^m b^n a^(-m) b^(-n)` of the powers `a^m` and `b^n`. -/
def comm (a : Fin 3) (m : ℕ) (b : Fin 3) (n : ℕ) : List Letter :=
  pow a true m ++ pow b true n ++ pow a false m ++ pow b false n

/-- The three relators of `P_i`: `s^2 t^(-3)`, `[r^2, s^(2i+1)]`, `[r^2, t^(3i+1)]`. -/
def relator (i : ℕ) : Fin 3 → List Letter
  | 0 => pow 1 true 2 ++ pow 2 false 3
  | 1 => comm 0 2 1 (2 * i + 1)
  | 2 => comm 0 2 2 (3 * i + 1)

/-- The cells before gluing: three edges `[0, 1]` (one per generator) and three closed unit
discs (one per relator). -/
abbrev Cells : Type := (Fin 3 × unitInterval) ⊕ (Fin 3 × Metric.closedBall (0 : ℂ) 1)

/-- The gluing relation of the presentation complex of `P_i`.
* `base`, `loop`: all endpoints of all edges are one single vertex.
* `attach`: on the disc of relator number `m`, of length `n`, the boundary point
  `exp (2 π I (k + u) / n)` (position `u ∈ [0, 1]` on the `k`-th arc, `k < n`) is glued to the
  point `u` of the edge of the `k`-th letter if that letter is a generator, and to the point
  `1 - u` of that edge if it is the inverse of a generator. -/
inductive Glue (i : ℕ) : Cells → Cells → Prop
  | base (a b : Fin 3) : Glue i (Sum.inl (a, 0)) (Sum.inl (b, 0))
  | loop (a : Fin 3) : Glue i (Sum.inl (a, 0)) (Sum.inl (a, 1))
  | attach (m : Fin 3) (k : ℕ) (hk : k < (relator i m).length) (u : unitInterval)
      (z : Metric.closedBall (0 : ℂ) 1)
      (hz : (z : ℂ) = exp (2 * Real.pi * I * ((k : ℂ) + ((u : ℝ) : ℂ)) /
        (((relator i m).length : ℕ) : ℂ))) :
      Glue i (Sum.inr (m, z))
        (Sum.inl (((relator i m)[k]).1,
          if ((relator i m)[k]).2 then u else unitInterval.symm u))

/-- The presentation complex `K_i` of `P_i`: the cells modulo the equivalence relation generated
by `Glue i`, with the quotient topology. -/
abbrev K (i : ℕ) : Type := Quot (Glue i)

/-- `Y` is homotopy dominated by `X`: there are maps `f : X → Y` and `g : Y → X` with
`f ∘ g` homotopic to the identity of `Y`. -/
def HomotopyDominatedBy (Y X : Type) [TopologicalSpace Y] [TopologicalSpace X] : Prop :=
  ∃ (f : C(X, Y)) (g : C(Y, X)), (f.comp g).Homotopic (ContinuousMap.id Y)

theorem main : ∀ i j : ℕ, i.Prime → j.Prime → i ≠ j → HomotopyDominatedBy (K i) (K j) := by
  sorry

end OMA.S_mo_428302
