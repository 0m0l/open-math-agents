import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R2_H2_R1

-- Reused by lts-wiki: OMA.R_Erdos3_erdos_3_variants_gowers_R2_H2_R1.H2 states the same proposition as OMA.R_Erdos3_erdos_3_variants_gowers_R1.H2,
-- solved in proofs/Erdos3.erdos_3.variants.gowers.R1.H2.lean (LTS 5886597). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5886597c3ec493562a608525c26f00d906f75936/proofs/Erdos3.erdos_3.variants.gowers.R1.H2.lean (via LTS Wiki)

-- Shorter proof (the first solve keeps its credit).
-- The first k terms of a nontrivial l-term progression (d != 0) form a nontrivial k-term progression, so k-AP-free sets are l-AP-free.

theorem OMA.solution : OMA.R_Erdos3_erdos_3_variants_gowers_R2_H2_R1.H2 := by
  intro k l N hk hkl
  refine csSup_le_csSup' ⟨N, ?_⟩ fun _ ⟨S, hS, f, e⟩ => ⟨S, hS, fun T hT ⟨a, d, hc, he⟩ => ?_, e⟩
  · rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  subst he
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [show ∃ x : ℕ, x < l from ⟨0, by omega⟩] at hc
    norm_cast at hc ⊢
    omega
  have h := f ((a + · • d) '' Set.Iio k) (fun x ⟨n, hn, e⟩ => hT ⟨n, by simp at hn; exact_mod_cast (by omega : n < l), e⟩) ⟨a, d, ?_, by ext; simp⟩
  · norm_cast at h
    omega
  rw [ENat.card_coe_set_eq, Set.InjOn.encard_image fun x _ y _ h => by simpa [hd.ne'] using h, ← Finset.coe_range, Set.encard_coe_eq_coe_finsetCard]
  simp
