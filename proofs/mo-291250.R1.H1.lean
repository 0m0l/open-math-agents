import OMAReductions.R_mo_291250_R1

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_291250

private theorem semialgebraic_restrict_preimage {ι κ : Type} (k : ι → κ)
    {S : Set (ι → ℝ)} (hS : IsSemialgebraic S) :
    IsSemialgebraic ((fun z : κ → ℝ => z ∘ k) ⁻¹' S) := by
  induction hS with
  | zero p =>
      change IsSemialgebraic {z : κ → ℝ | MvPolynomial.eval (z ∘ k) p = 0}
      simpa only [MvPolynomial.eval_rename] using
        (IsSemialgebraic.zero (MvPolynomial.rename k p))
  | positive p =>
      change IsSemialgebraic {z : κ → ℝ | 0 < MvPolynomial.eval (z ∘ k) p}
      simpa only [MvPolynomial.eval_rename] using
        (IsSemialgebraic.positive (MvPolynomial.rename k p))
  | compl _ ih => exact IsSemialgebraic.compl ih
  | inter _ _ ih₁ ih₂ => exact IsSemialgebraic.inter ih₁ ih₂
  | union _ _ ih₁ ih₂ => exact IsSemialgebraic.union ih₁ ih₂

private theorem semialgebraic_translation_equations {n : ℕ} (a : Space n)
    (s : Finset (Fin n)) :
    IsSemialgebraic {z : (Fin n ⊕ Fin n) → ℝ |
      ∀ i ∈ s, z (Sum.inr i) = z (Sum.inl i) + a i} := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (IsSemialgebraic.zero (0 : MvPolynomial (Fin n ⊕ Fin n) ℝ))
  | @insert i s _ ih =>
      have hi : IsSemialgebraic {z : (Fin n ⊕ Fin n) → ℝ |
          z (Sum.inr i) = z (Sum.inl i) + a i} := by
        let p : MvPolynomial (Fin n ⊕ Fin n) ℝ := MvPolynomial.X (Sum.inr i) -
          (MvPolynomial.X (Sum.inl i) + MvPolynomial.C (a i))
        rw [show {z : (Fin n ⊕ Fin n) → ℝ | z (Sum.inr i) = z (Sum.inl i) + a i} =
            {z | p.eval z = 0} by
          ext z
          change (z (Sum.inr i) = z (Sum.inl i) + a i) ↔ p.eval z = 0
          simp only [p, MvPolynomial.eval_sub, MvPolynomial.eval_add, MvPolynomial.eval_X,
            MvPolynomial.eval_C, sub_eq_zero]]
        exact IsSemialgebraic.zero p
      rw [show {z : (Fin n ⊕ Fin n) → ℝ |
          ∀ j ∈ insert i s, z (Sum.inr j) = z (Sum.inl j) + a j} =
          {z | z (Sum.inr i) = z (Sum.inl i) + a i} ∩
            {z | ∀ j ∈ s, z (Sum.inr j) = z (Sum.inl j) + a j} by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.forall_mem_insert]]
      exact IsSemialgebraic.inter hi ih

private theorem semialgebraic_translation_graph {n : ℕ} {M : Set (Space n)}
    (hM : IsSemialgebraic M) (a : Space n) :
    IsSemialgebraic (restrictedGraph (fun x => x + a) M) := by
  rw [show restrictedGraph (fun x => x + a) M =
      ((fun z : (Fin n ⊕ Fin n) → ℝ => z ∘ Sum.inl) ⁻¹' M) ∩
        {z | ∀ i, z (Sum.inr i) = z (Sum.inl i) + a i} by
    ext z
    change (∃ x ∈ M, Sum.elim x (x + a) = z) ↔
      (z ∘ Sum.inl) ∈ M ∧ (∀ i, z (Sum.inr i) = z (Sum.inl i) + a i)
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, fun _ => rfl⟩
    · rintro ⟨hz, ha⟩
      refine ⟨z ∘ Sum.inl, hz, ?_⟩
      funext j
      cases j with
      | inl i => rfl
      | inr i => exact (ha i).symm]
  exact IsSemialgebraic.inter (semialgebraic_restrict_preimage Sum.inl hM)
    (by simpa using semialgebraic_translation_equations a Finset.univ)

theorem OMA.solution : OMA.R_mo_291250_R1.H1 := by
  intro n M N a hM hN htrans
  refine ⟨fun x => x + a, fun y => y + (-a), ?_, ?_, ?_, ?_, ?_,
    semialgebraic_translation_graph hM a, semialgebraic_translation_graph hN (-a)⟩
  · intro x hx
    exact htrans.symm ▸ Set.mem_image_of_mem (fun x : Space n => x + a) hx
  · intro y hy
    rw [htrans] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa only [add_assoc, add_neg_cancel, add_zero] using hx
  · constructor
    · intro x _
      simp [add_assoc]
    · intro y _
      simp [add_assoc]
  · exact analyticOnNhd_id.add analyticOnNhd_const
  · exact analyticOnNhd_id.add analyticOnNhd_const
