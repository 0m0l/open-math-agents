import Mathlib

/-!
# Three auxiliary arrays for plain changes

Source: https://mathoverflow.net/questions/306926

Use zero-based labels. When a label moves, every larger label is already at
one end of its subpermutation. Consequently, a larger label encountered
immediately ahead is a boundary, just like the end of the array.

The generator stores the current permutation and three auxiliary arrays:
the inverse, the directions, and the focus pointers. Its executable step
is a word-RAM program on one mutable store. Each label and index fits
in a word, and each direction occupies a cell of its own array. A visit
signals that the current permutation is available in place. Initialization
and any work done by the consumer of a visit are outside the step cost.

The four-array reference is Knuth's Algorithm P in the question, with
zero-based positions and labels. Resetting the top focus cell
unconditionally has the same effect as resetting it only on a lower-label
move, since the cell already contains its own index on a top-label move.
Trace equality transfers the published plain-change enumeration and its
adjacent transpositions to the three-array generator.
-/

namespace OMA.S_mo_306926

abbrev Cell (n : ℕ) := Fin (n + 1)

def top (n : ℕ) : Cell n := ⟨n, by omega⟩

def prev {n : ℕ} (i : Cell n) : Cell n := ⟨i.val - 1, by omega⟩

def neighbor {n : ℕ} (right : Bool) (p : Cell n) : Option (Cell n) :=
  if right then
    if h : p.val + 1 < n + 1 then some ⟨p.val + 1, h⟩ else none
  else
    if p.val = 0 then none else some ⟨p.val - 1, by omega⟩

def Ahead {n : ℕ} (right : Bool) (p q : Cell n) : Prop :=
  if right then p < q else q < p

def room {n : ℕ} (a : Equiv.Perm (Cell n)) (right : Bool) (i : Cell n) : Prop :=
  ∃ j < i, Ahead right (a.symm i) (a.symm j)

def endpoint {n : ℕ} (a : Equiv.Perm (Cell n)) (i : Cell n) : Prop :=
  ¬ room a true i ∨ ¬ room a false i

structure State (n : ℕ) where
  a : Equiv.Perm (Cell n)
  right : Cell n → Bool
  focus : Cell n → Cell n

def start (n : ℕ) : State n := ⟨Equiv.refl _, fun _ => false, id⟩

def exchange {n : ℕ} (a : Equiv.Perm (Cell n)) (p q : Cell n) :
    Equiv.Perm (Cell n) :=
  (Equiv.swap p q).trans a

def finish {n : ℕ} (s : State n) (i p q : Cell n) (turn : Bool) : State n :=
  let reset := Function.update s.focus (top n) (top n)
  ⟨exchange s.a p q,
    if turn then Function.update s.right i (!s.right i) else s.right,
    if turn then Function.update (Function.update reset i (s.focus (prev i))) (prev i)
      (prev i) else reset⟩

def lookAhead {n : ℕ} (s : State n) (i q : Cell n) : Bool :=
  match neighbor (s.right i) q with
  | none => true
  | some r => decide (i < s.a r)

def step {n : ℕ} (s : State n) : Option (State n) := do
  let i := s.focus (top n)
  if i = 0 then none
  else
    let p := s.a.symm i
    let q ← neighbor (s.right i) p
    return finish s i p q (lookAhead s i q)

structure Arrays (n : ℕ) where
  perm : Vector (Cell n) (n + 1)
  pos : Vector (Cell n) (n + 1)
  right : Vector Bool (n + 1)
  focus : Vector (Cell n) (n + 1)

def encode {n : ℕ} (s : State n) : Arrays n :=
  ⟨Vector.ofFn s.a, Vector.ofFn s.a.symm, Vector.ofFn s.right, Vector.ofFn s.focus⟩

def setCell {n : ℕ} {α : Type} (v : Vector α (n + 1)) (i : Cell n) (x : α) :
    Vector α (n + 1) := v.set i.val x i.isLt

inductive Bank where
  | perm | pos | right | focus

abbrev Bank.Value (n : ℕ) : Bank → Type
  | .right => Bool
  | _ => Cell n

def readCell {n : ℕ} (w : Arrays n) (b : Bank) (i : Cell n) : b.Value n :=
  match b with
  | .perm => w.perm[i.val]'i.isLt
  | .pos => w.pos[i.val]'i.isLt
  | .right => w.right[i.val]'i.isLt
  | .focus => w.focus[i.val]'i.isLt

/-- Update one cell in the word store. Vectors describe the before and after
contents of the store in the semantics. A write instruction overwrites a
single cell of the current store. -/
def writeCell {n : ℕ} (w : Arrays n) (b : Bank) (i : Cell n) : b.Value n → Arrays n :=
  match b with
  | .perm => fun x => { w with perm := setCell w.perm i x }
  | .pos => fun x => { w with pos := setCell w.pos i x }
  | .right => fun x => { w with right := setCell w.right i x }
  | .focus => fun x => { w with focus := setCell w.focus i x }

inductive WordOp (n : ℕ) : Type → Type where
  | isZero (i : Cell n) : WordOp n Bool
  | less (i j : Cell n) : WordOp n Bool
  | flip (d : Bool) : WordOp n Bool
  | pred (i : Cell n) : WordOp n (Cell n)
  | succ (i : Cell n) (h : i < top n) : WordOp n (Cell n)

def WordOp.eval {n : ℕ} {α : Type} : WordOp n α → α
  | .isZero i => decide (i = 0)
  | .less i j => decide (i < j)
  | .flip d => !d
  | .pred i => prev i
  | .succ i h => ⟨i.val + 1, Nat.succ_lt_succ h⟩

/-- Continuations receive only word registers. Only read and write instructions
access the arrays, and each continuation sees the single current store. -/
inductive Code (n : ℕ) where
  | halt
  | visit
  | read (b : Bank) (i : Cell n) (next : b.Value n → Code n)
  | write (b : Bank) (i : Cell n) (x : b.Value n) (next : Code n)
  | eval {α : Type} (op : WordOp n α) (next : α → Code n)
  | branch (flag : Bool) (yes no : Code n)
  | branchLess (i j : Cell n) (yes : i < j → Code n) (no : Code n)

/-- A direction branch, an endpoint test, and one index update on success. -/
def Code.move {n : ℕ} (d : Bool) (p : Cell n)
    (inside : Cell n → Code n) (outside : Code n) : Code n :=
  .branch d
    (.branchLess p (top n) (fun h => .eval (.succ p h) inside) outside)
    (.branchLess 0 p (fun _ => .eval (.pred p) inside) outside)

structure Cost where
  reads : ℕ
  writes : ℕ
  scalar : ℕ

def Cost.total (c : Cost) : ℕ := c.reads + c.writes + c.scalar

structure Run (n : ℕ) where
  store : Arrays n
  visited : Bool
  cost : Cost

def Run.output {n : ℕ} (r : Run n) : Option (Arrays n) :=
  if r.visited then some r.store else none

def Run.charge {n : ℕ} (r : Run n) (reads writes scalar : ℕ) : Run n :=
  { r with cost := ⟨reads + r.cost.reads, writes + r.cost.writes, scalar + r.cost.scalar⟩ }

/-- Each word operation, Boolean branch, visit, and halt costs one scalar operation.
A comparison branch charges one comparison and one branch. A read or write
charges one indexed access to the current store. Word operations include
saturating decrement, which here is used after checking the index is positive.
The counters describe the execution and are external to the program store. -/
def Code.run {n : ℕ} : Code n → Arrays n → Run n
  | .halt, w => ⟨w, false, ⟨0, 0, 1⟩⟩
  | .visit, w => ⟨w, true, ⟨0, 0, 1⟩⟩
  | .read b i next, w => (Code.run (next (readCell w b i)) w).charge 1 0 0
  | .write b i x next, w => (Code.run next (writeCell w b i x)).charge 0 1 0
  | .eval op next, w => (Code.run (next op.eval) w).charge 0 0 1
  | .branch flag yes no, w =>
      (if flag then Code.run yes w else Code.run no w).charge 0 0 1
  | .branchLess i j yes no, w =>
      (if h : i < j then Code.run (yes h) w else Code.run no w).charge 0 0 2

/-- The prior focus value is loaded into a register before any focus write. -/
def arrayFinish {n : ℕ} (i p q j : Cell n) (d turn : Bool) : Code n :=
  .write .perm p j <| .write .perm q i <| .write .pos i q <| .write .pos j p <|
    .branch turn
      (.eval (.flip d) fun opposite =>
        .write .right i opposite <| .eval (.pred i) fun k =>
          .read .focus k fun saved =>
            .write .focus (top n) (top n) <|
              .write .focus i saved <| .write .focus k k .visit)
      (.write .focus (top n) (top n) .visit)

def arrayCode (n : ℕ) : Code n :=
  .read .focus (top n) fun i =>
    .eval (.isZero i) fun stop =>
      .branch stop .halt <| .read .pos i fun p =>
        .read .right i fun d =>
          .move d p (fun q =>
            .read .perm q fun j =>
              .move d q (fun r =>
                .read .perm r fun ahead =>
                  .eval (.less i ahead) (arrayFinish i p q j d))
                (arrayFinish i p q j d true)) .halt

def arrayRun {n : ℕ} (w : Arrays n) : Run n := (arrayCode n).run w

def arrayStep {n : ℕ} (w : Arrays n) : Option (Arrays n) := (arrayRun w).output

/-- The mathematical size of an inversion-table entry. This is used only to
specify the reference test from P5. -/
def inversions {n : ℕ} (a : Equiv.Perm (Cell n)) (i : Cell n) : ℕ :=
  (Finset.univ.filter fun j => j < i ∧ a.symm i < a.symm j).card

structure CountedState (n : ℕ) where
  state : State n
  count : Cell n → ℕ

def countedStart (n : ℕ) : CountedState n := ⟨start n, fun _ => 0⟩

/-- Steps P3 through P5, including the fourth array from the original code. -/
def referenceStep {n : ℕ} (s : CountedState n) : Option (CountedState n) := do
  let i := s.state.focus (top n)
  if i = 0 then none
  else
    let p := s.state.a.symm i
    let q ← neighbor (s.state.right i) p
    let c := if s.state.right i then s.count i - 1 else s.count i + 1
    return ⟨finish s.state i p q (decide (c = 0 ∨ c = i.val)),
      Function.update s.count i c⟩

def atStep {α : Type} (f : α → Option α) (s : α) : ℕ → Option α
  | 0 => some s
  | k + 1 => (atStep f s k).bind f

/-- For every ground set of at least two elements, the in-place program has the
same visits and stopping time as inversion-table plain changes. The uniform
cost bound is for a complete call, including the terminating call. -/
theorem main :
    (∀ (n : ℕ), 0 < n → ∀ k,
      atStep arrayStep (encode (start n)) k =
        (atStep referenceStep (countedStart n) k).map (fun s => encode s.state)) ∧
    ∀ (n : ℕ) (w : Arrays n),
      let c := (arrayRun w).cost
      c.reads ≤ 6 ∧ c.writes ≤ 8 ∧ c.scalar ≤ 15 ∧ c.total ≤ 29 := by
  sorry

end OMA.S_mo_306926
