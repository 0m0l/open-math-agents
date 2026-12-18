import Mathlib

/-!
# Constructing short straight-line programs in SL₂ over a prime field

Source: https://mathoverflow.net/questions/166202

The question asks for groups and generators for which navigation by a short
straight-line program is efficient. We treat the SL₂(F_p) family discussed in
the original answers, allowing arbitrary nonzero upper and lower shear steps.
The input is a two-by-two determinant-one matrix in standard coordinates.

The output is a literal instruction list. The output and temporary matrix
registers start at the identity. Multiplication uses the two supplied matrices
or stored results. Squaring reuses a register. Elimination computes four field
elements directly. Each binary expansion takes one pass and prepends at most
two instructions per bit. Thus constructing the list takes O(log p) elementary
steps in addition to a constant number of field operations. See also Niemeyer,
Popiel, Praeger and Rademacher, “Showcasing straight-line programs with memory via matrix
Bruhat decomposition” (https://arxiv.org/abs/1305.5617).
-/

namespace OMA.S_mo_166202

abbrev Mat (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod p)

def up {p : ℕ} (s : ZMod p) : Mat p := !![1, s; 0, 1]
def low {p : ℕ} (s : ZMod p) : Mat p := !![1, 0; s, 1]

inductive Op where
  | reset | square | timesUpper | timesLower | saveProduct
  deriving DecidableEq

/-- The first register accumulates the answer and the second builds a power. -/
def step {p : ℕ} (u v : ZMod p) (state : Mat p × Mat p) : Op → Mat p × Mat p
  | .reset => (state.1, 1)
  | .square => (state.1, state.2 * state.2)
  | .timesUpper => (state.1, state.2 * up u)
  | .timesLower => (state.1, state.2 * low v)
  | .saveProduct => (state.1 * state.2, state.2)

def emit (g : Op) : ℕ → ℕ → List Op → List Op
  | 0, _, tail => tail
  | b + 1, n, tail =>
      emit g b (n / 2) (.square :: (if n % 2 = 1 then g :: tail else tail))

def block {p : ℕ} (g : Op) (a : ZMod p) : List Op :=
  .reset :: emit g (Nat.log 2 p + 1) a.val [.saveProduct]

def compile {p : ℕ} [Fact p.Prime] (u v : ZMod p) (M : Mat p) : List Op :=
  let t : ZMod p := if M 1 0 = 0 then 1 else 0
  let c := M 1 0 + t * M 0 0
  block .timesLower (-t / v) ++ block .timesUpper ((M 0 0 - 1) / c / u) ++
    block .timesLower (c / v) ++ block .timesUpper ((M 1 1 + t * M 0 1 - 1) / c / u)

theorem main : ∀ (p : ℕ) [Fact p.Prime] (u v : ZMod p), u ≠ 0 → v ≠ 0 →
    ∀ M : Mat p, M.det = 1 →
    ((compile u v M).foldl (step u v) (1, 1)).1 = M ∧
    (compile u v M).length ≤ 8 * (Nat.log 2 p + 1) + 8 := by
  sorry

end OMA.S_mo_166202
