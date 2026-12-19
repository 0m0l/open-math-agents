import Mathlib

namespace OMA.S_mo_71320

/-!
https://mathoverflow.net/questions/71320 asks for a single universal RAM simulating a fixed RAM
with only constant-factor time overhead. We use a unit-cost accumulator RAM on natural words.
It has direct and indirect loads, stores and jumps, addition, truncated subtraction, literal
loads, a zero test and halt. Each instruction takes one step. Falling off the source program
halts. Both machines use this same instruction set. The universal program is finite and fixed.
Its input consists of a finite prefix encoding the source program followed without alteration
by the source data words. Both start with counter and accumulator zero. The theorem includes
divergence and preservation of the accumulator and the entire output data memory at halt.
Joel David Hamkins answered on MathOverflow that time bounds depend on the exact machine model.
Credit: @mjkang-estrella
-/

inductive Ins
  | halt
  | lit (k : ℕ)
  | read (k : ℕ)
  | write (k : ℕ)
  | load (k : ℕ)
  | store (k : ℕ)
  | add (k : ℕ)
  | sub (k : ℕ)
  | jump (k : ℕ)
  | zero (k : ℕ)
  | indirect (k : ℕ)
  deriving DecidableEq

abbrev Mem := ℕ → ℕ
abbrev Code := ℕ → Ins

structure State where
  pc : ℕ
  acc : ℕ
  mem : Mem

def put (m : Mem) (i z : ℕ) : Mem := fun j => if j=i then z else m j

def step (P : Code) (s : State) : State :=
  match P s.pc with
  | .halt => s
  | .lit k => ⟨s.pc+1,k,s.mem⟩
  | .read k => ⟨s.pc+1,s.mem k,s.mem⟩
  | .write k => ⟨s.pc+1,s.acc,put s.mem k s.acc⟩
  | .load k => ⟨s.pc+1,s.mem (s.mem k),s.mem⟩
  | .store k => ⟨s.pc+1,s.acc,put s.mem (s.mem k) s.acc⟩
  | .add k => ⟨s.pc+1,s.acc + s.mem k,s.mem⟩
  | .sub k => ⟨s.pc+1,s.acc - s.mem k,s.mem⟩
  | .jump k => ⟨k,s.acc,s.mem⟩
  | .zero k => ⟨if s.acc=0 then k else s.pc+1,s.acc,s.mem⟩
  | .indirect k => ⟨s.mem k,s.acc,s.mem⟩

def run (P : Code) (s : State) : ℕ → State
  | 0 => s
  | k+1 => step P (run P s k)

def codeOf (p : List Ins) (i : ℕ) : Ins := p[i]?.getD .halt

def paired (e : List ℕ) (x : Mem) (i : ℕ) : ℕ :=
  if h : i < e.length then e[i] else x (i-e.length)

def initial (x : Mem) : State := ⟨0,0,x⟩

def halted (P : Code) (s : State) : Prop := P s.pc = .halt

theorem main : ∃ (U : Code) (N C : ℕ), (∀ i ≥ N, U i = .halt) ∧
    ∀ p : List Ins, ∃ e : List ℕ, ∀ x : Mem,
      let S := run (codeOf p) (initial x)
      let T := run U (initial (paired e x))
      ((∃ i, halted (codeOf p) (S i)) ↔ ∃ j, halted U (T j)) ∧
      ∀ i, halted (codeOf p) (S i) →
        ∃ j ≤ C*(i+1), halted U (T j) ∧ (T j).acc=(S i).acc ∧
          ∀ k, (T j).mem (e.length+k) = (S i).mem k := by
  sorry

end OMA.S_mo_71320

