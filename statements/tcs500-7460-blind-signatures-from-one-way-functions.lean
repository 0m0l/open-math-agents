import Mathlib

/-!
# Blind signatures from one-way functions alone

Source: https://vaclavrozhon.github.io/TCS500/
Credit: @drdedge
TCS-7460, Atlas500.B.Extended.blindSignatures at b8c7c680650176a0e5b4a613c7f16a5b1df24065.
The finite machine reads its randomness as encoded input, so only its
deterministic transition table is required. All experiments average over
independent finite tapes. Each call to a party sees its own local history.
-/

namespace OMA.S_tcs500_7460_blind_signatures_from_one_way_functions
noncomputable section
open scoped Classical

abbrev Bits := List Bool
abbrev MapBits := Bits → Bits
abbrev Draw (size : ℕ) := Fin size → Bool
def marks (m : ℕ) := List.replicate m true
def pack (fields : List Bits) : Bits :=
  fields.flatMap fun w => marks w.length ++ (false :: w)
def budget (c d m : ℕ) := c * (m + 1) ^ d

-- A missing transition halts. Directions 0, 1 and 2 move left, stay and move right.
structure Device where
  q : ℕ
  a : ℕ
  t : ℕ
  transition : Fin (q+1) → (Fin (t+1) → Fin (a+3)) →
    Option (Fin (q+1) × (Fin (t+1) → Fin (a+3) × Fin 3) × Option Bool)

def compute (D : Device) : ℕ → Fin (D.q+1) → (Fin (D.t+1) → ℤ) →
    (Fin (D.t+1) → ℤ → Fin (D.a+3)) → Bits → Option Bits
  | 0, _, _, _, _ => none
  | fuel+1, state, pos, mem, out =>
    match D.transition state (fun i => mem i (pos i)) with
    | none => some out
    | some (s, actions, bit) =>
      compute D fuel s
        (fun i => pos i + ((actions i).2.val : ℤ) - 1)
        (fun i j => if j = pos i then (actions i).1 else mem i j)
        (out ++ bit.toList)

def fast (f : MapBits) : Prop :=
  ∃ (D : Device) (c d : ℕ), ∀ w : Bits,
    let start : Fin (D.t+1) → ℤ → Fin (D.a+3) := fun i z =>
      if i = 0 ∧ 0 ≤ z then
        match w[z.toNat]? with
        | some true => 2
        | some false => 1
        | none => 0
      else 0
    compute D (budget c d w.length) 0 (fun _ => 0) start [] = some (f w)

structure Coins (X Y : Type) where
  c : ℕ
  d : ℕ
  run : X → Bits → Y

def width {X Y : Type} (p : Coins X Y) (encode : X → Bits) (x : X) :=
  budget p.c p.d (encode x).length

def feasible {X Y : Type} (p : Coins X Y) (input : X → Bits) (output : Y → Bits) : Prop :=
  ∃ g, fast g ∧ ∀ x (r : Bits), r.length = width p input x →
    g (pack [input x, r]) = output (p.run x r)

def average (n : ℕ) (v : Draw n → ℝ) : ℝ := (∑ r, v r) / 2^n
def toss {X Y : Type} (p : Coins X Y) (input : X → Bits) (x : X) (v : Y → ℝ) :=
  average (width p input x) fun r => v (p.run x (List.ofFn r))
def small (v : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ k : ℕ, ∀ m ≥ k, v m ≤ 1 / (m : ℝ)^d
def shortAdvice (a : ℕ → Bits) : Prop :=
  ∃ c d, ∀ m, (a m).length ≤ budget c d m

def premise : Prop :=
  ∃ f, fast f ∧
    (∀ p : Coins Bits Bits, feasible p id id → ∀ a, shortAdvice a →
      small fun m => average m fun r =>
        let y := f (List.ofFn r)
        toss p id (pack [marks m, y, a m]) fun z =>
          if z.length = m ∧ f z = y then 1 else 0) ∧
    ∃ (l : ℕ → ℕ) (g : MapBits), fast g ∧ (∀ n, g (marks n) = marks (l n)) ∧
      ∀ w, (f w).length = l w.length

def pairCode (p : Bits × Bits) := pack [p.1, p.2]

inductive Reply where
  | text (w : Bits)
  | signed (w : Bits)
  | cancel

def wire : Reply → Bits
  | .text b => false :: b
  | .signed b => true :: true :: b
  | .cancel => [true, false]

structure Service where
  gen : Coins ℕ (Bits × Bits)
  customer : Bits → Reply
  issuer : Bits → Reply
  check : Bits → Bool
  c : ℕ
  d : ℕ

def implementable (s : Service) : Prop :=
  feasible s.gen marks pairCode ∧ fast (wire ∘ s.customer) ∧
    fast (wire ∘ s.issuer) ∧ fast (fun w => [s.check w])

def quota (s : Service) (n : ℕ) (pub : Bits) (size : ℕ) :=
  budget s.c s.d (n + pub.length + size)

def authentic (s : Service) (n : ℕ) (pub message cert : Bits) :=
  s.check (pack [marks n, pub, message, cert]) = true

structure Record where
  privateData : Bits
  size : ℕ
  tape : Bits
  journal : List Bits
  closed : Bool
  cert : Option Bits

def fresh (data : Bits) (size : ℕ) (tape : Bits) : Record :=
  ⟨data, size, tape, [], false, none⟩

def advance (s : Service) (n : ℕ) (pub : Bits) (client : Bool)
    (r : Record) (incoming : Bits) : Record × Option Bits :=
  let bound := quota s n pub r.size
  let reject : Record × Option Bits := ({r with closed := true, cert := none}, none)
  if r.closed then (r, none)
  else if incoming.length > bound ∨ r.journal.length > 2 * bound then reject
  else
    let h := r.journal ++ [incoming]
    let view := pack [marks n, pub, marks r.size, r.privateData, r.tape, pack h]
    let party := if client then s.customer else s.issuer
    match party view with
    | .cancel => reject
    | .text b =>
      if b.length > bound then reject
      else ({r with journal := h ++ [b]}, some b)
    | .signed b =>
      if client = true ∧ b.length ≤ bound ∧ authentic s n pub r.privateData b then
        ({r with closed := true, cert := some b, journal := h}, none)
      else reject

def honest (s : Service) (n : ℕ) (pub : Bits) : ℕ → Bits → Record → Record → Bool
  | 0, _, _, _ => false
  | t+1, msg, seller, buyer =>
    match advance s n pub false seller msg with
    | (_, none) => false
    | (seller', some b) =>
      match advance s n pub true buyer b with
      | (buyer', none) => buyer'.cert.isSome
      | (buyer', some a) => honest s n pub t a seller' buyer'

def errorRate (s : Service) (m : ℕ → Bits) (n : ℕ) : ℝ :=
  toss s.gen marks n fun k =>
    let size := (m n).length
    let cap := quota s n k.1 size
    average cap fun u => average cap fun v =>
      let seller := fresh k.2 size (List.ofFn u)
      let buyer := fresh (m n) size (List.ofFn v)
      if honest s n k.1 (cap+2) [] seller buyer then 0 else 1

def numberCode (i : ℕ) : Bits :=
  let j := i + 1
  pack [((List.range (j.log2 + 1)).reverse.map j.testBit)]

inductive Request where
  | start (m : Bits)
  | route (i : ℕ) (w : Bits)
  | disclose
  | conclude (w : Bits)

def serialise : Request → Bits
  | .start b => false :: false :: b
  | .route i b => false :: true :: (numberCode i ++ b)
  | .disclose => [true, false]
  | .conclude b => true :: true :: b

structure Controller where
  setup : Bits → Bits × Bits × Bits
  choose : Bits → Request
  c : ℕ
  d : ℕ

def admissible (a : Controller) : Prop :=
  fast (fun w => let z := a.setup w; pack [z.1, z.2.1, z.2.2]) ∧
    fast (serialise ∘ a.choose)

def publicReply : Option Bits → Bits
  | none => [false]
  | some b => true :: b

def releasePair (reverseOrder : Bool) : List Record → Bits
  | x :: y :: _ =>
    match x.cert, y.cert with
    | some a, some b => true :: pack (if reverseOrder then [b, a] else [a, b])
    | _, _ => [false]
  | _ => [false]

def excess (s : Service) (n : ℕ) (pub output : Bits) (count : ℕ) : Prop :=
  ∃ xs : List (Bits × Bits), pack (xs.map pairCode) = output ∧
    count < xs.length ∧ (xs.map Prod.fst).Nodup ∧
    ∀ x ∈ xs, authentic s n pub x.1 x.2

structure Game where
  n : ℕ
  pub : Bits
  secretKey : Bits
  context : Bits
  privacy : Bool
  reversed : Bool

-- The journal alternates requests and responses. Extra customer sessions
-- disclose their final result individually, unlike the two challenge sessions.
def play (s : Service) (a : Controller) (g : Game) : ℕ → List Record → List Bits → ℝ
  | 0, _, _ => 0
  | t+1, rs, journal =>
    let q := a.choose (pack [g.context, pack journal])
    let code := serialise q
    let resume := fun (next : List Record) (answer : Bits) =>
      play s a g t next (journal ++ [code, answer])
    if code.length > budget a.c a.d g.n then 0
    else
      match q with
      | .conclude out =>
        if g.privacy then (if out = [true] then 1 else 0)
        else if excess s g.n g.pub out rs.length then 1 else 0
      | .disclose =>
        resume rs (if g.privacy then releasePair g.reversed rs else [false])
      | .route i b =>
        match rs[i]? with
        | none => resume rs [false]
        | some r =>
          let (r', result) := advance s g.n g.pub g.privacy r b
          let visible := publicReply result
          let info := if g.privacy = true ∧ i ≥ 2 ∧ r'.closed = true then
              pack [visible, publicReply r'.cert]
            else visible
          resume (rs.set i r') info
      | .start m =>
        let size := m.length
        let tag := numberCode rs.length
        average (quota s g.n g.pub size) fun u =>
          let tape := List.ofFn u
          if g.privacy then resume (rs ++ [fresh m size tape]) tag
          else
            let (r, result) := advance s g.n g.pub false (fresh g.secretKey size tape) []
            resume (rs ++ [r]) (pack [tag, publicReply result])

def hidden (s : Service) (a : Controller) (ad : ℕ → Bits) (rev : Bool) (n : ℕ) : ℝ :=
  let limit := budget a.c a.d n
  average limit fun u =>
    let seed := pack [marks n, ad n, List.ofFn u]
    let (pub, x, y) := a.setup seed
    if x.length ≠ y.length ∨ pub.length + x.length + y.length > limit then 0
    else
      let g : Game := ⟨n, pub, [], pack [seed, pub, x, y], true, rev⟩
      let cap := quota s n pub x.length
      average cap fun v => average cap fun w =>
        let left := fresh (if rev then y else x) x.length (List.ofFn v)
        let right := fresh (if rev then x else y) x.length (List.ofFn w)
        play s a g limit [left, right] []

def overIssue (s : Service) (a : Controller) (ad : ℕ → Bits) (n : ℕ) : ℝ :=
  let limit := budget a.c a.d n
  toss s.gen marks n fun k =>
    average limit fun u =>
      let view := pack [marks n, k.1, ad n, List.ofFn u]
      play s a ⟨n, k.1, k.2, view, false, false⟩ limit [] []

theorem main : premise → ∃ s : Service, implementable s ∧
    (∀ m, shortAdvice m → small (errorRate s m)) ∧
    ∀ a : Controller, admissible a → ∀ ad, shortAdvice ad →
      small (fun n => |hidden s a ad true n - hidden s a ad false n|) ∧
      small (overIssue s a ad) := by
  sorry

end
end OMA.S_tcs500_7460_blind_signatures_from_one_way_functions
