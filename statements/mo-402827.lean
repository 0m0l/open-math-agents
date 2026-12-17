import Mathlib

/-! # Next smooth number
Source: https://mathoverflow.net/questions/402827

An exact rectangular factor-set algorithm, with its candidate-count complexity
(not bit complexity). Enumerate exponents from zero through floor(log_p U),
where U is a power of two above s, discard products at most s, and take the
minimum, using U as an initial incumbent. This gives a standard exhaustive
algorithm without treating simplex volume as an exact lattice-point count.
-/
namespace OMA.S_mo_402827

def primes (B : ℕ) := (Finset.range (B+1)).filter Nat.Prime
abbrev P (B : ℕ) := ↥(primes B)
def value {B : ℕ} (a : P B → ℕ) : ℕ := ∏ p : P B, (p : ℕ) ^ a p
def cap (s : ℕ) := 2 ^ (Nat.log 2 s + 1)
abbrev Box (s B : ℕ) := (p : P B) → Fin (Nat.log (p : ℕ) (cap s) + 1)
def candidates (s B : ℕ) : Finset ℕ := (Finset.univ : Finset (Box s B)).image (fun a => value (fun p => (a p : ℕ)))
def search (s B : ℕ) : Finset ℕ := insert (cap s) ((candidates s B).filter (s < ·))
def next (s B : ℕ) : ℕ := (search s B).min' (by exact ⟨cap s, Finset.mem_insert_self _ _⟩)

theorem main : ∀ s B, 2 ≤ B →
    s < next s B ∧
    (∃ a : P B → ℕ, value a = next s B) ∧
    (∀ a : P B → ℕ, s < value a → next s B ≤ value a) ∧
    Fintype.card (Box s B) = ∏ p : P B, (Nat.log (p : ℕ) (cap s) + 1) ∧
    (candidates s B).card ≤ ∏ p : P B, (Nat.log (p : ℕ) (cap s) + 1) := by sorry
end OMA.S_mo_402827
