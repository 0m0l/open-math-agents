import Mathlib

/-!
# Efficient split-state non-malleable codes approaching capacity

Source: https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupB/Crypto.lean#L77
Credit: @drdedge

Independent formulation of TCS-7454. For the deterministic polynomial-time
condition, tapes are indexed relative to their heads. Moving a head by d
changes the symbol at relative index j to the updated symbol at j+d.
The encoder gets its random bits explicitly, as in the source.
-/

namespace OMA.S_tcs500_7454_efficient_split_state_non_malleable_code

abbrev Bits := List Bool
abbrev Block (width : ℕ) := Fin width → Bool

def ones (n : ℕ) : Bits := List.replicate n true

def pack (parts : List Bits) : Bits :=
  parts.flatMap fun s => ones s.length ++ (false :: s)

-- A finite transducer with at least one state and tape. Symbol 0 is blank.
inductive Direction where
  | back | hold | forward

def shift : Direction → ℤ
  | .back => -1
  | .hold => 0
  | .forward => 1

structure Device where
  q : ℕ
  t : ℕ
  a : ℕ
  rule : Fin (q+1) → (Fin (t+1) → Fin (a+3)) →
    Option (Fin (q+1) × (Fin (t+1) → Fin (a+3) × Direction) × Option Bool)

def loadInput (d : Device) (x : Bits) (i : Fin (d.t+1)) (j : ℤ) : Fin (d.a+3) :=
  if i ≠ 0 ∨ j < 0 then 0 else
    match x[j.toNat]? with
    | some true => 2
    | some false => 1
    | none => 0

def execute (d : Device) : ℕ → Fin (d.q+1) →
    (Fin (d.t+1) → ℤ → Fin (d.a+3)) → Bits → Option Bits
  | 0, _, _, _ => none
  | fuel+1, state, tape, output =>
    match d.rule state (fun i => tape i 0) with
    | none => some output
    | some (nextState, changes, emit) =>
      let updated := fun (i : Fin (d.t+1)) (j : ℤ) =>
        let oldIndex := j + shift (changes i).2
        if oldIndex = 0 then (changes i).1 else tape i oldIndex
      execute d fuel nextState updated (output ++ emit.toList)

def polyTime (f : Bits → Bits) : Prop :=
  ∃ (d : Device) (c e : ℕ), ∀ x : Bits,
    execute d (c * (x.length + 1)^e) 0 (loadInput d x) [] = some (f x)

structure CoinsEncoder where
  factor : ℕ
  degree : ℕ
  encode : Bits → Bits → Bits × Bits

def budget (e : CoinsEncoder) (k : ℕ) := e.factor * (k + 1)^e.degree

def efficientEncoder (e : CoinsEncoder) : Prop :=
  ∃ f, polyTime f ∧ ∀ m r : Bits, r.length = budget e m.length →
    let pair := e.encode m r
    f (pack [m, r]) = pack [pair.1, pair.2]

def decodeAs {k : ℕ} (d : Bits → Bits) (l r : Bits) (out : Option (Block k)) : Prop :=
  d (pack [ones k, l, r]) =
    match out with
    | none => []
    | some msg => true :: List.ofFn msg

def exactCode (e : CoinsEncoder) (d : Bits → Bits) (k n : ℕ) : Prop :=
  (∀ l r : Block n, ∃ out : Option (Block k), decodeAs d (List.ofFn l) (List.ofFn r) out) ∧
  ∀ (m : Block k) (coins : Block (budget e (List.ofFn m).length)),
    let z := e.encode (List.ofFn m) (List.ofFn coins)
    z.1.length = n ∧ z.2.length = n ∧ decodeAs d z.1 z.2 (some m)

noncomputable section
open Classical

noncomputable def observed {k : ℕ} (e : CoinsEncoder) (d f g : Bits → Bits)
    (m : Block k) (out : Option (Block k)) : ℝ :=
  let b := budget e (List.ofFn m).length
  (∑ coins : Block b,
    let z := e.encode (List.ofFn m) (List.ofFn coins)
    if decodeAs d (f z.1) (g z.2) out then (1 : ℝ) else 0) / (2 : ℝ)^b

-- Outer none means copy the message. Inner none means decoding failure.
def secureAt (e : CoinsEncoder) (d : Bits → Bits) (k n : ℕ) (error : ℝ) : Prop :=
  ∀ f g : Bits → Bits, (∀ x : Bits, x.length = n →
      (f x).length = n ∧ (g x).length = n) →
    ∃ p : Option (Option (Block k)) → ℝ,
      (∀ y, 0 ≤ p y) ∧ (∑ y, p y) = 1 ∧
      ∀ m : Block k,
        (∑ out : Option (Block k), |observed e d f g m out -
          (p (some out) + if out = some m then p none else 0)|) / 2 ≤ error

theorem main :
    ∃ (width : ℕ → ℕ) (e : CoinsEncoder) (d : Bits → Bits) (err : ℕ → ℝ),
      (∃ f, polyTime f ∧ ∀ k, f (ones k) = ones (width k)) ∧
      efficientEncoder e ∧ polyTime d ∧
      (∀ j : ℕ, 1 ≤ j → ∃ n : ℕ, ∀ k ≥ n, err k ≤ 1 / (k : ℝ)^j) ∧
      (∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∀ k ≥ n,
        |(k : ℝ) / (2 * (width k : ℝ)) - 1 / 2| ≤ δ) ∧
      ∀ k : ℕ, 1 ≤ k → exactCode e d k (width k) ∧ secureAt e d k (width k) (err k) := by
  sorry

end
end OMA.S_tcs500_7454_efficient_split_state_non_malleable_code
