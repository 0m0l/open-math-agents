import OMAStatements.S_mo_288933

open OMA.S_mo_288933 in
lemma OMA.aux_not_counts (n : ℕ) (hn : 5 ≤ n) (d : ℕ) : ¬ Counts (S n) d := by
  rintro ⟨e⟩
  have hfin : (S n).Finite := Set.finite_coe_iff.mp (Finite.of_equiv _ e.symm)
  have hinf : (S n).Infinite := by
    apply Set.infinite_of_injective_forall_mem
      (f := fun i : ℕ => Formula.all i (Formula.eq (Term.var i) (Term.var i)))
    · intro i j h
      simp only [Formula.all.injEq] at h
      exact h.1
    · intro i
      refine ⟨?_, ?_⟩
      · simp [Formula.free, Term.free]
      · simp only [Formula.length, Term.length]
        omega
  exact hinf hfin

theorem OMA.solution : type_of% @OMA.S_mo_288933.main := by
  intro I E n hn
  refine ⟨?_, ?_⟩
  · rintro ⟨x, a, d, _, hd, _⟩
    exact OMA.aux_not_counts n hn d hd
  · rintro ⟨x, a, b, d, _, _, hd, _⟩
    exact OMA.aux_not_counts n hn d hd
