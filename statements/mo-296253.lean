import Mathlib

/-! # Jones-Wenzl-type projectors for Brauer algebras
https://mathoverflow.net/questions/296253 -/
namespace OMA.S_mo_296253

/-- A Brauer diagram is a perfect matching of the two rows of vertices. -/
def Diagram (k : ℕ) := {d : Equiv.Perm (Fin k ⊕ Fin k) //
  Function.Involutive d ∧ ∀ v, d v ≠ v}

/-- The diagram joining vertex `i` of the first row to vertex `p i` of the second. -/
def through {k : ℕ} (p : Equiv.Perm (Fin k)) : Diagram k :=
  ⟨⟨Sum.elim (Sum.inr ∘ p) (Sum.inl ∘ p.symm),
    Sum.elim (Sum.inr ∘ p) (Sum.inl ∘ p.symm),
    by intro x; cases x <;> simp [Function.comp_def],
    by intro x; cases x <;> simp [Function.comp_def]⟩,
   by intro x; cases x <;> simp [Function.comp_def],
   by intro x; cases x <;> simp [Function.comp_def]⟩

/-- At loop parameter `n`, the evaluation of a diagram with boundary colors `a,b`.
A closed loop contributes `n` because its constant color can be chosen freely. -/
def entry {k n : ℕ} (d : Diagram k) (a b : Fin k → Fin n) : ℚ :=
  if ∀ v, Sum.elim a b (d.val v) = Sum.elim a b v then 1 else 0

/-- The Brauer trace pairing, computed by coloring the closed concatenation.
The two common boundaries are summed over, so every resulting loop contributes `n`. -/
def pairing {k : ℕ} (n : ℕ) (d e : Diagram k) : ℚ :=
  ∑ a : Fin k → Fin n, ∑ b : Fin k → Fin n, entry d a b * entry e b a

noncomputable def antisym (k : ℕ) : Diagram k →₀ ℚ := by
  classical
  exact ∑ p : Equiv.Perm (Fin k), Finsupp.single (through p) ((Equiv.Perm.sign p : ℤ) : ℚ)

/-- For every nonnegative integral loop parameter, an explicit nonzero element
of the trace radical exists on every strictly larger number of strands. -/
theorem main : ∀ n k : ℕ, n < k →
    antisym k ≠ 0 ∧ ∀ e : Diagram k, (antisym k).sum (fun d c => c * pairing n d e) = 0 := by sorry

end OMA.S_mo_296253
