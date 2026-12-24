import Mathlib

/-!
# Collision-resistant hashing from one-way functions

Source: https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupB/Circuits.lean#L112
The underlying machine and encodings are specified in GroupB/Models.lean at the same revision.
Credit: @drdedge
-/
namespace OMA.S_tcs500_6547_collision_resistant_hashing_from_one_way

abbrev Bits := List Bool
abbrev Block (n : Nat) := Fin n → Bool
def ones (n : Nat) : Bits := List.replicate n true
def pack (xs : List Bits) : Bits := xs.flatMap fun w => ones w.length ++ [false] ++ w
def budget (c d n : Nat) := c * (n + 1)^d

-- Deterministic slice of the source machine, with the transition coin fixed to false.
-- A missing instruction halts. A displacement code of 0, 1 or 2 moves by -1, 0 or 1.
structure Machine where
  q : Nat
  t : Nat
  b : Nat
  step : Fin (q+1) → (Fin (t+1) → Fin (b+3)) →
    Option (Fin (q+1) × (Fin (t+1) → Fin (b+3)) × (Fin (t+1) → Fin 3) × Option Bool)

structure Snapshot (m : Machine) where
  control : Fin (m.q+1)
  position : Fin (m.t+1) → Int
  tape : Fin (m.t+1) → Int → Fin (m.b+3)
  emitted : Bits

def startState (m : Machine) (x : Bits) : Snapshot m where
  control := 0
  position := fun _ => 0
  tape := fun i j =>
    if i.val = 0 ∧ 0 ≤ j then
      match x[j.toNat]? with
      | some true => 2
      | some false => 1
      | none => 0
    else 0
  emitted := []

def runFor (m : Machine) : Nat → Snapshot m → Option Bits
  | 0, _ => none
  | fuel + 1, s =>
    match m.step s.control (fun i => s.tape i (s.position i)) with
    | none => some s.emitted
    | some (q, write, dir, bit) =>
      runFor m fuel {
        control := q
        position := fun i => s.position i + ((dir i).val : Int) - 1
        tape := fun i j => if s.position i = j then write i else s.tape i j
        emitted := s.emitted ++ bit.toList }

def feasible (f : Bits → Bits) : Prop :=
  ∃ (m : Machine) (c d : Nat), ∀ x,
    runFor m (budget c d x.length) (startState m x) = some (f x)

structure Draw (A B : Type) where
  coeff : Nat
  exponent : Nat
  apply : A → Bits → B

variable {A B : Type}
def coins (s : Draw A B) (e : A → Bits) (a : A) :=
  budget s.coeff s.exponent (e a).length

def fast (s : Draw A B) (e : A → Bits) (o : B → Bits) : Prop :=
  ∃ f, feasible f ∧ ∀ a (r : Bits), r.length = coins s e a →
    f (pack [e a, r]) = o (s.apply a r)

def bounded (h : Nat → Bits) : Prop :=
  ∃ c d, ∀ n, (h n).length ≤ budget c d n

-- Each branch contributes exactly half of the mass. All expectations here are
-- finite rational averages of indicators, so comparison with 1/n^d is exact.
def average : Nat → (Bits → Rat) → Rat
  | 0, g => g []
  | n+1, g => (average n (fun w => g (false :: w)) +
               average n (fun w => g (true :: w))) / 2

def expect (s : Draw A B) (e : A → Bits) (a : A) (g : B → Rat) : Rat :=
  average (coins s e a) (fun r => g (s.apply a r))

def negligible (p : Nat → Rat) : Prop :=
  ∀ d : Nat, 1 ≤ d → ∃ k : Nat, ∀ n ≥ k, p n ≤ 1 / (n : Rat)^d

def oneWayMap (f : Bits → Bits) : Prop :=
  feasible f ∧ ∀ s : Draw Bits Bits, fast s id id →
    ∀ h, bounded h → negligible fun n =>
      average n fun x =>
        expect s id (pack [ones n, f x, h n]) fun z =>
          if z.length = n ∧ f z = f x then 1 else 0

def protectedFamily (keys : Draw Nat Bits) (digest : Nat → Bits → Bits → Bits) : Prop :=
  fast keys ones id ∧
  (∃ f, feasible f ∧ ∀ n k x, f (pack [ones n, k, x]) = digest n k x) ∧
  (∀ n : Nat, 1 ≤ n → ∀ r : Block (coins keys ones n), ∀ x : Block (2*n),
    (digest n (keys.apply n (List.ofFn r)) (List.ofFn x)).length = n) ∧
  ∀ s : Draw Bits (Bits × Bits), fast s id (fun z => pack [z.1, z.2]) →
    ∀ h, bounded h → negligible fun n =>
      expect keys ones n fun k =>
        expect s id (pack [ones n, k, h n]) fun z =>
          if z.1 ≠ z.2 ∧ z.1.length = 2*n ∧ z.2.length = 2*n ∧
              digest n k z.1 = digest n k z.2 then 1 else 0

theorem main : (∃ f, oneWayMap f) → ∃ keys digest, protectedFamily keys digest := by
  sorry

end OMA.S_tcs500_6547_collision_resistant_hashing_from_one_way

