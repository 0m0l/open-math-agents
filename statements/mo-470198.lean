import Mathlib

namespace OMA.S_mo_470198

abbrev Letter := Fin 26
abbrev Tape := ℕ → Letter
abbrev Stamp := ℕ × Bool

/-- Only cells strictly below `len` are part of an instance. -/
structure Instance where
  len : ℕ
  initial : Tape
  target : Tape

def block (n : ℕ) (x y : Tape) : Instance := ⟨n, x, y⟩

def join (a b : Instance) : Instance :=
  ⟨a.len + b.len,
    fun i => if i < a.len then a.initial i else b.initial (i - a.len),
    fun i => if i < a.len then a.target i else b.target (i - a.len)⟩

def concat (xs : List Instance) : Instance :=
  xs.foldr join (block 0 (fun _ => 0) (fun _ => 0))

def pad (l : ℕ) : Instance := block l (fun _ => 4) (fun _ => 2)

def guard (l : ℕ) (m : Letter) : Instance := block l (fun _ => m) (fun _ => m)

def ends (l : ℕ) : Instance :=
  block (2 * l + 2) (fun _ => 4) (fun i => if i = 0 ∨ i = 2 * l + 1 then 3 else 2)

def bit (b : Bool) : Letter := if b then 1 else 0

def data (l : ℕ) (s : List Bool) : Instance :=
  join (pad l) (join (block s.length (fun _ => 4) (fun i => bit (s.getD i false))) (pad l))

/-- Each of the two templates contributes at most two forbidden separator letters. -/
def markers : List Letter := [5, 6, 7, 8, 9]

def gadgets (l : ℕ) (ss : List (List Bool)) : List Instance :=
  pad l :: ends l :: ss.map (data l)

def surrounded (l : ℕ) (m : Letter) (p : Instance) : Instance :=
  join (guard l m) (join p (guard l m))

def pieces (l : ℕ) (ss : List (List Bool)) : List Instance :=
  markers.flatMap fun m => (gadgets l ss).map (surrounded l m)

def reduction (L : ℕ) (ss : List (List Bool)) : Instance :=
  concat (pieces (L + 2) ss)

/-- Both tapes represent templates of the same length `l`. A plan may use
either, both or neither, and the first list entry is the last stamp applied. -/
def choose (t f : Tape) (b : Bool) : Tape := if b then t else f

def covers (l : ℕ) (p : Stamp) (i : ℕ) : Prop := p.1 ≤ i ∧ i < p.1 + l

def paint (l : ℕ) (t f x : Tape) : List Stamp → Tape
  | [], i => x i
  | p :: ps, i =>
    if p.1 ≤ i ∧ i < p.1 + l then choose t f p.2 (i - p.1) else paint l t f x ps i

def Works (p : Instance) (l : ℕ) (t f : Tape) : Prop :=
  ∃ ps : List Stamp, (∀ a ∈ ps, a.1 + l ≤ p.len) ∧
    ∀ i < p.len, paint l t f p.initial ps i = p.target i

def Transformable (p : Instance) (l : ℕ) : Prop := ∃ t f : Tape, Works p l t f

def Superstring (L : ℕ) (ss : List (List Bool)) : Prop :=
  ∃ w : ℕ → Bool, ∀ s ∈ ss, ∃ j : ℕ, j + s.length ≤ L ∧
    ∀ i < s.length, w (j + i) = s.getD i false

/-- Correctness of the reduction from binary Shortest Common Superstring to
string transformation with two reusable, equal-length templates. -/
theorem main : ∀ (L : ℕ) (ss : List (List Bool)),
    (reduction L ss).len =
      5 * (7 * (L + 2) + 2 + (ss.map fun s => 4 * (L + 2) + s.length).sum) ∧
    (Superstring L ss ↔ Transformable (reduction L ss) (L + 2)) := by sorry

end OMA.S_mo_470198
