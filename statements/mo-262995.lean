import Mathlib

/-!
# On decidability of an infinite dimensional dynamic system

Source: https://mathoverflow.net/questions/262995
Credit: @kent234535

We use the effective-index interpretation: infinite integer data are specified by
total programs producing their entries, with no support bound supplied for the second
initial vector. The coordinates are indexed by natural numbers. The Toeplitz
matrix is specified by its integer-indexed diagonals, and the shift by an integer
offset, with zero padding at the boundary. An admissible trajectory has well-defined
integer matrix-vector sums and a first initial vector of finite ℓ¹ norm.
The conclusion answers both questions negatively: neither the prime-power test nor
the norm-one test admits a uniform algorithm on the valid inputs. For an integer
vector, having ℓ¹ norm one also implies having ℓ² norm one.
-/

open Nat.Partrec Encodable

namespace OMA.S_mo_262995

abbrev Vector := ℕ → ℤ
abbrev Input := Code × ℤ × Code × Code × ℕ

def Encodes {α : Type} [Encodable α] (c : Code) (f : α → ℤ) : Prop :=
  ∀ i, Code.eval c (encode i) = Part.some (encode (f i))

def HasNorm (v : Vector) (s : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∑ i ∈ Finset.range n, (v i).natAbs = s

def shift (b : ℤ) (v : Vector) (i : ℕ) : ℤ :=
  if 0 ≤ (i : ℤ) - b then v ((i : ℤ) - b).toNat else 0

noncomputable def trajectory (A : ℤ → ℤ) (b : ℤ) (u v : Vector) :
    ℕ → Vector × Vector
  | 0 => (u, v)
  | k + 1 =>
    let (x, y) := trajectory A b u v k
    let next := shift b y
    (fun i => (∑' j : ℕ, A ((i : ℤ) - j) * x j) + next i, next)

def Valid (data : Input) (A : ℤ → ℤ) (u v : Vector) : Prop :=
  Encodes data.1 A ∧ Encodes data.2.2.1 u ∧ Encodes data.2.2.2.1 v ∧
    data.2.2.2.2.Prime ∧ (∃ s, HasNorm u s) ∧
    ∀ k i, Summable (fun j : ℕ => A ((i : ℤ) - j) * (trajectory A data.2.1 u v k).1 j)

def Decides (test : ℕ → (ℕ → Vector × Vector) → Prop) : Prop :=
  ∃ P : Input →. Bool, Partrec P ∧
    ∀ data A u v, Valid data A u v →
      ∃ answer : Bool, answer ∈ P data ∧
        (answer = true ↔ test data.2.2.2.2 (trajectory A data.2.1 u v))

theorem main :
    (¬ Decides (fun p T => ∃ k t : ℕ, HasNorm (T k).1 (p ^ t))) ∧
    (¬ Decides (fun _ T => ∃ k : ℕ, HasNorm (T k).1 1)) := by
  sorry

end OMA.S_mo_262995
