import OMAStatements.S_oeis_a385881

/-!
The published ranks concern the minus family y²=x³−nx−n. Separate the analytic
rank assertion, the finite set of algebraic upper bounds, and its matching
algebraic lower bounds. The latter are proved by explicit point and halving
certificates for every entry from n=43 through n=99.
-/

namespace OMA.R_oeis_a385881_R1
open OMA.S_oeis_a385881

def H1 : Prop := ∀ n : ℕ, 43 ≤ n → ∃ L : ℂ → ℂ, Meromorphic L ∧
  (∀ s : ℂ, 3/2 < s.re → L s = (curve n).LSeries s) ∧
  meromorphicOrderAt L 1 = algebraicRank n

def H2 : Prop := ∀ i : Fin publishedTail.length,
  Module.rank ℤ (curve (43+i.val)).Point ≤ ((publishedTail.get i : ℕ) : Cardinal)

def H3 : Prop := ∀ i : Fin publishedTail.length,
  ((publishedTail.get i : ℕ) : Cardinal) ≤ Module.rank ℤ (curve (43+i.val)).Point

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a385881.main := by
  intro analytic upper lower
  refine ⟨analytic,fun i ↦ ?_⟩
  have eqrank := le_antisymm (upper i) (lower i)
  simpa [algebraicRank, Module.finrank] using congrArg Cardinal.toNat eqrank

end OMA.R_oeis_a385881_R1
