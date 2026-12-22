import OMAReductions.R_mo_291250_R1

open OMA.S_mo_291250

private lemma isSemialgebraic_preimage_comp {ι₁ ι₂ : Type} (φ : ι₁ → ι₂)
    {S : Set (ι₁ → ℝ)} (hS : IsSemialgebraic S) :
    IsSemialgebraic ((fun z : ι₂ → ℝ => z ∘ φ) ⁻¹' S) := by
  induction hS with
  | zero p =>
    have hEq : (fun z : ι₂ → ℝ => z ∘ φ) ⁻¹' {x | p.eval x = 0} =
        {z | (MvPolynomial.rename φ p).eval z = 0} := by
      ext z
      simp [MvPolynomial.eval_rename]
    rw [hEq]
    exact IsSemialgebraic.zero (MvPolynomial.rename φ p)
  | positive p =>
    have hEq : (fun z : ι₂ → ℝ => z ∘ φ) ⁻¹' {x | 0 < p.eval x} =
        {z | 0 < (MvPolynomial.rename φ p).eval z} := by
      ext z
      simp [MvPolynomial.eval_rename]
    rw [hEq]
    exact IsSemialgebraic.positive (MvPolynomial.rename φ p)
  | compl _ ih => exact ih.compl
  | inter _ _ ih₁ ih₂ => exact ih₁.inter ih₂
  | union _ _ ih₁ ih₂ => exact ih₁.union ih₂

private lemma isSemialgebraic_restrictedGraph_add {n : ℕ} (c : Space n)
    {S : Set (Space n)} (hS : IsSemialgebraic S) :
    IsSemialgebraic (restrictedGraph (fun x => x + c) S) := by
  let p : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
    ∑ i : Fin n,
      (MvPolynomial.X (Sum.inr i) - MvPolynomial.X (Sum.inl i) - MvPolynomial.C (c i)) ^ 2
  have hEq : restrictedGraph (fun x => x + c) S =
      ((fun z : (Fin n ⊕ Fin n) → ℝ => z ∘ Sum.inl) ⁻¹' S) ∩ {z | p.eval z = 0} := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, ?_⟩
      · simpa [Function.comp_def] using hx
      · simp only [Set.mem_setOf_eq, p, map_sum, map_pow, map_sub,
          MvPolynomial.eval_X, MvPolynomial.eval_C]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [Sum.elim_inr, Sum.elim_inl, Pi.add_apply]
        ring
    · rintro ⟨hzS, hzp⟩
      refine ⟨z ∘ Sum.inl, hzS, ?_⟩
      have hsum : ∑ i : Fin n, (z (Sum.inr i) - z (Sum.inl i) - c i) ^ 2 = 0 := by
        simpa [p, map_sum, map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] using hzp
      have hterm : ∀ i : Fin n, (z (Sum.inr i) - z (Sum.inl i) - c i) ^ 2 = 0 := by
        intro i
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum i
          (Finset.mem_univ i)
      funext s
      cases s with
      | inl i => rfl
      | inr i =>
        have hi : z (Sum.inr i) - z (Sum.inl i) - c i = 0 := sq_eq_zero_iff.mp (hterm i)
        change z (Sum.inl i) + c i = z (Sum.inr i)
        linarith
  rw [hEq]
  exact (isSemialgebraic_preimage_comp Sum.inl hS).inter (IsSemialgebraic.zero p)

private lemma analyticOnNhd_add_const {n : ℕ} (c : Space n) (S : Set (Space n)) :
    AnalyticOnNhd ℝ (fun x : Space n => x + c) S :=
  fun _ _ => analyticAt_id.add analyticAt_const

theorem OMA.solution : OMA.R_mo_291250_R1.H1 := by
  intro n M N a hsM hsN hN
  refine ⟨fun x => x + a, fun y => y + (-a), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hN]
    exact ⟨x, hx, rfl⟩
  · intro y hy
    rw [hN] at hy
    rcases hy with ⟨x, hx, rfl⟩
    simpa using hx
  · exact ⟨fun x _ => by simp, fun y _ => by simp⟩
  · exact analyticOnNhd_add_const a M
  · exact analyticOnNhd_add_const (-a) N
  · exact isSemialgebraic_restrictedGraph_add a hsM
  · exact isSemialgebraic_restrictedGraph_add (-a) hsN
