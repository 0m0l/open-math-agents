import OMAStatements.S_mo_322350

-- Adapted from the merged proof at upstream commit 4271396052279e720cd947a4f80c161c6a255cda (proofs/mo-322350.lean).

lemma oma322350_sub (L M : Projectivization ℂ ℂ) : L = M := by
  rw [← Projectivization.mk_rep L, ← Projectivization.mk_rep M, Projectivization.mk_eq_mk_iff']
  exact ⟨L.rep / M.rep, by rw [smul_eq_mul, div_mul_cancel₀ _ M.rep_nonzero]⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322350.main) := by
  intro h
  obtain ⟨k, hk⟩ := (h Unit ℂ ⊤ 1).1 (fun a b L M => ⟨1, 1, Subsingleton.elim _ _, oma322350_sub _ _⟩) 0 1
  simp at hk
