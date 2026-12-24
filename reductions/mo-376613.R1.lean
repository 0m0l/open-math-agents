import OMAStatements.S_mo_376613

/-! Credit: @bigdegenenergy.

Only the equal-order branch needs an equality algorithm. The machine
specification below explicitly includes the input guard: count the first unary
header, skip its terminator and the square adjacency block, and count the
second unary header. On a mismatch return `false`. This scan and comparison
use polynomial time in the given encoding; the guard makes no call to a
chromatic equality test outside the equal-order promise.
-/

namespace OMA.R_mo_376613_R1

open OMA.S_mo_376613 (FiniteTree chromaticIn encodePair sameChromaticFunction)
open scoped BigOperators

/-- A single specialization with enough colors distinguishes unequal orders. -/
def H1 : Prop :=
  ∀ A B : FiniteTree, A.n ≠ B.n →
    chromaticIn A (max A.n B.n) ≠ chromaticIn B (max A.n B.n)

/-- An equal-order solver with a size guard, stated as a machine contract.
On equal-order inputs its two outputs are specified by the specialization
identities; on unequal-order inputs the guard simply rejects. -/
def H2 : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
    let Runs := fun (ab : FiniteTree × FiniteTree) (b : Bool) =>
      Nonempty (Turing.TM2OutputsInTime M.tm
        ((encodePair ab).map M.inputAlphabet.invFun)
        (some ((Computability.encodeBool b).map M.outputAlphabet.invFun))
        (p.eval (encodePair ab).length))
    (∀ ab : FiniteTree × FiniteTree, ab.1.n ≠ ab.2.n → Runs ab false) ∧
    (∀ ab : FiniteTree × FiniteTree, ab.1.n = ab.2.n →
      ((∀ k : ℕ, chromaticIn ab.1 k = chromaticIn ab.2 k) → Runs ab true) ∧
      ((∃ k : ℕ, chromaticIn ab.1 k ≠ chromaticIn ab.2 k) → Runs ab false))

/-- Evaluating at a constant gives the number of proper colorings times the
same monomial value for every coloring. There is at least one coloring when
there are enough colors, by using a different color at each vertex. -/
theorem eval_uniform (T : FiniteTree) (k : ℕ) (hk : T.n ≤ k) :
    ∃ c : ℕ, 0 < c ∧ ∀ t : ℕ,
      MvPolynomial.eval (fun _ : Fin k => t) (chromaticIn T k) = c * t ^ T.n := by
  classical
  let s := (Finset.univ : Finset (Fin T.n → Fin k)).filter
    (fun f => ∀ u v, T.graph.Adj u v → f u ≠ f v)
  refine ⟨s.card, Finset.card_pos.mpr ?_, ?_⟩
  · refine ⟨Fin.castLE hk, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro u v huv h
    exact T.graph.ne_of_adj huv (Fin.ext (congrArg (fun w : Fin k => w.val) h))
  · intro t
    change MvPolynomial.eval (fun _ : Fin k => t)
      (∑ f ∈ s, ∏ v : Fin T.n, MvPolynomial.X (f v)) = _
    simp [map_sum, map_prod]

/-- The positive coloring counts agree at one; evaluation at two then
identifies the exponents. -/
theorem unequal_orders : H1 := by
  intro A B hn he
  obtain ⟨a, ha, ea⟩ := eval_uniform A (max A.n B.n) (le_max_left _ _)
  obtain ⟨b, _, eb⟩ := eval_uniform B (max A.n B.n) (le_max_right _ _)
  have eq_at (t : ℕ) : a * t ^ A.n = b * t ^ B.n := by
    rw [← ea, ← eb, he]
  have hab : a = b := by simpa using eq_at 1
  have he₂ := eq_at 2
  rw [← hab] at he₂
  exact hn (Nat.pow_right_injective (show 2 ≤ (2 : ℕ) by rfl)
    (Nat.eq_of_mul_eq_mul_left ha he₂))

theorem main : H1 → H2 → type_of% @OMA.S_mo_376613.main := by
  classical
  intro h₁ h₂
  obtain ⟨M, p, hdiff, hsame⟩ := h₂
  refine ⟨⟨M, p, fun ab => ?_⟩⟩
  by_cases ho : ab.1.n = ab.2.n
  · by_cases he : ∀ k : ℕ, chromaticIn ab.1 k = chromaticIn ab.2 k
    · simpa [sameChromaticFunction, he] using Classical.choice ((hsame ab ho).1 he)
    · have hw : ∃ k : ℕ, chromaticIn ab.1 k ≠ chromaticIn ab.2 k := not_forall.mp he
      simpa [sameChromaticFunction, he] using Classical.choice ((hsame ab ho).2 hw)
  · have he : ¬ ∀ k : ℕ, chromaticIn ab.1 k = chromaticIn ab.2 k :=
      fun h => h₁ ab.1 ab.2 ho (h (max ab.1.n ab.2.n))
    simpa [sameChromaticFunction, he] using Classical.choice (hdiff ab ho)

end OMA.R_mo_376613_R1
