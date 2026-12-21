import OMAReductions.R_mo_376613_R1

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_376613 (FiniteTree chromaticIn)
open scoped BigOperators

private theorem uniformColorEvaluation (T : FiniteTree) (k : ℕ) (hk : T.n ≤ k) :
    ∃ c : ℕ, 0 < c ∧ ∀ t : ℕ,
      MvPolynomial.eval (fun _ : Fin k => t) (chromaticIn T k) = c * t ^ T.n := by
  classical
  let S := (Finset.univ : Finset (Fin T.n → Fin k)).filter
    (fun f => ∀ u v, T.graph.Adj u v → f u ≠ f v)
  refine ⟨S.card, Finset.card_pos.mpr ?_, ?_⟩
  · refine ⟨fun i => Fin.castLE hk i, ?_⟩
    change _ ∈ Finset.univ.filter _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro u v huv heq
    exact T.graph.ne_of_adj huv (Fin.ext (congrArg (fun i : Fin k => i.val) heq))
  · intro t
    change MvPolynomial.eval (fun _ : Fin k => t)
      (∑ f ∈ S, ∏ v : Fin T.n, MvPolynomial.X (f v)) = S.card * t ^ T.n
    simp [Finset.sum_const]

theorem OMA.solution : OMA.R_mo_376613_R1.H1 := by
  intro A B hn heq
  let k := max A.n B.n
  obtain ⟨a, ha, hA⟩ := uniformColorEvaluation A k (le_max_left _ _)
  obtain ⟨b, _, hB⟩ := uniformColorEvaluation B k (le_max_right _ _)
  change chromaticIn A k = chromaticIn B k at heq
  have h (t : ℕ) : a * t ^ A.n = b * t ^ B.n := by
    rw [← hA t, ← hB t, heq]
  have hab : a = b := by simpa using h 1
  have hp : (2 : ℕ) ^ A.n = 2 ^ B.n := by
    apply Nat.eq_of_mul_eq_mul_left ha
    simpa only [← hab] using h 2
  exact hn ((pow_right_strictMono₀ (show (1 : ℕ) < 2 by decide)).injective hp)
