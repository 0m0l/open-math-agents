import Mathlib

/-!
Source: https://mathoverflow.net/questions/449594

Does the proposed family of intuitionistic Kripke frames in Figure 2 satisfy the
two requirements? In every `A_n(x)`, a point of depth 2 has two immediate
successors, and a point of depth greater than 2 has at least three. For each
variable bound `m`, for all sufficiently large `n`, if a formula in `m`
variables fails in every `A_n(x)` for `2 ≤ x ≤ n - 2`, it fails in some
`C_n(s)` from Figure 1, where `1 ≤ s ≤ n - 2`.

Levels are numbered from 0 at the maximal worlds to `n - 1` at the root.
The relation includes equality and all pairs two or more levels apart in the
direction toward the maximal worlds. Between adjacent four-point levels it
omits exactly the same-column edges, except for the complete layer of edges
from level `x` to `x - 1` in Figure 2. Edges incident to level 0, the root,
or the singleton layer of Figure 1 are complete between adjacent levels.
Depth counts worlds along an accessibility chain starting at the point.
-/

namespace OMA.S_mo_449594

def width (n : ℕ) (pinch : Option ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 2 else if i + 1 = n ∨ pinch = some i then 1 else 4

def World (n : ℕ) (pinch : Option ℕ) :=
  {p : Fin n × Fin 4 // p.2.val < width n pinch p.1.val}

abbrev level {n : ℕ} {p : Option ℕ} (u : World n p) : ℕ := u.val.1.val

abbrev col {n : ℕ} {p : Option ℕ} (u : World n p) : Fin 4 := u.val.2

def reaches {n : ℕ} {pinch : Option ℕ} (full : Option ℕ)
    (u v : World n pinch) : Prop :=
  u = v ∨ level v + 2 ≤ level u ∨
    (level u = level v + 1 ∧
      (level v = 0 ∨ level u + 1 = n ∨ pinch = some (level u) ∨
        pinch = some (level v) ∨ full = some (level u) ∨ col u ≠ col v))

inductive Formula (m : ℕ) where
  | var : Fin m → Formula m
  | bot : Formula m
  | conj : Formula m → Formula m → Formula m
  | disj : Formula m → Formula m → Formula m
  | impl : Formula m → Formula m → Formula m

def Forces {W : Type} {m : ℕ} (R : W → W → Prop) (V : Fin m → W → Prop) :
    Formula m → W → Prop
  | .var p, u => V p u
  | .bot, _ => False
  | .conj a b, u => Forces R V a u ∧ Forces R V b u
  | .disj a b, u => Forces R V a u ∨ Forces R V b u
  | .impl a b, u => ∀ v, R u v → Forces R V a v → Forces R V b v

def Valid {W : Type} {m : ℕ} (R : W → W → Prop) (φ : Formula m) : Prop :=
  ∀ V : Fin m → W → Prop, (∀ p u v, R u v → V p u → V p v) → ∀ u, Forces R V φ u

def Chain {W : Type} (R : W → W → Prop) (u : W) (steps : ℕ) : Prop :=
  ∃ f : Fin (steps + 1) → W, f 0 = u ∧
    ∀ i : Fin steps, R (f i.castSucc) (f i.succ) ∧ f i.castSucc ≠ f i.succ

noncomputable def branching {W : Type} (R : W → W → Prop) (u : W) : ℕ :=
  Nat.card {v : W // R u v ∧ u ≠ v ∧ ¬ ∃ w, R u w ∧ R w v ∧ u ≠ w ∧ w ≠ v}

/-- The requirements on the proposed frames of Figure 2. -/
theorem main :
    ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, 4 ≤ n → N ≤ n →
      (∀ x : ℕ, 2 ≤ x → x ≤ n - 2 →
        ∀ u : World n none,
          ((Chain (reaches (some x)) u 1 ∧ ¬ Chain (reaches (some x)) u 2) →
            branching (reaches (some x)) u = 2) ∧
          (Chain (reaches (some x)) u 2 → 3 ≤ branching (reaches (some x)) u)) ∧
      (∀ φ : Formula m,
        (∀ x : ℕ, 2 ≤ x → x ≤ n - 2 →
          ¬ Valid (reaches (n := n) (pinch := none) (some x)) φ) →
        ∃ s : ℕ, 1 ≤ s ∧ s ≤ n - 2 ∧
          ¬ Valid (reaches (n := n) (pinch := some s) none) φ) := by
  sorry

end OMA.S_mo_449594
