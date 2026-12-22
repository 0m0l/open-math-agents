import OMAStatements.S_arxiv_1910_11149

open Module OMA.S_arxiv_1910_11149

lemma OMA.memL {m : ℕ} (x : Ambient m) : x ∈ firstLine m ↔ x.2.1 = 0 ∧ x.2.2 = 0 := by
  unfold firstLine
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; simp
  · rintro ⟨h1, h2⟩
    refine ⟨x.1, ?_⟩
    obtain ⟨a, v, b⟩ := x
    simp only at h1 h2
    subst h1 h2
    simp

lemma OMA.finrankL (m : ℕ) : finrank ℝ (firstLine m) = 1 := by
  unfold firstLine
  apply finrank_span_singleton
  intro h
  have := congrArg Prod.fst h
  simp at this

lemma OMA.key {m r : ℕ} (U : Submodule ℝ (Ambient m)) (hL : firstLine m ≤ U)
    (hH : U ≤ lastHyperplane m) :
    finrank ℝ ↥(U ⊓ exchangedFlag m r) = finrank ℝ ↥(U ⊓ oppositeFlag m r) + 1 := by
  have he : ((1 : ℝ), (0 : Fin m → ℝ), (0 : ℝ)) ∈ firstLine m :=
    Submodule.mem_span_singleton_self _
  have heq : U ⊓ exchangedFlag m r = (U ⊓ oppositeFlag m r) ⊔ firstLine m := by
    apply le_antisymm
    · intro x hx
      obtain ⟨hU, hG⟩ := hx
      simp [exchangedFlag] at hG
      rw [Submodule.mem_sup]
      refine ⟨x - x.1 • ((1 : ℝ), (0 : Fin m → ℝ), (0 : ℝ)), ⟨?_, ?_⟩,
        x.1 • ((1 : ℝ), (0 : Fin m → ℝ), (0 : ℝ)), Submodule.smul_mem _ _ he, by abel⟩
      · exact U.sub_mem hU (U.smul_mem _ (hL he))
      · simp [oppositeFlag, hG.1]
    · apply sup_le
      · intro x hx
        obtain ⟨hU, hF⟩ := hx
        refine ⟨hU, ?_⟩
        have hb := hH hU
        simp [oppositeFlag] at hF
        simp [lastHyperplane] at hb
        simp [exchangedFlag, hF.2, hb]
      · intro x hx
        refine ⟨hL hx, ?_⟩
        rw [OMA.memL] at hx
        simp [exchangedFlag, hx.1, hx.2]
  have hdisj : (U ⊓ oppositeFlag m r) ⊓ firstLine m = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨⟨_, hF⟩, hx⟩ := hx
    simp only [SetLike.mem_coe] at hx hF
    rw [OMA.memL] at hx
    simp [oppositeFlag] at hF
    rw [Submodule.mem_bot]
    obtain ⟨a, v, b⟩ := x
    simp only at hx hF
    rw [hF.1, hx.1, hx.2]; rfl
  rw [heq]
  have := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ oppositeFlag m r) (firstLine m)
  rw [hdisj, finrank_bot, OMA.finrankL] at this
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_11149.main := by
  intro m t I
  ext U
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hU, hL, hH, hI⟩
    refine ⟨hU, ?_, fun i => ?_⟩
    · rw [inf_eq_right.mpr hL, OMA.finrankL]
    · rw [OMA.key U hL hH]; have := hI i; omega
  · rintro ⟨hU, hL1, hI⟩
    have hL : firstLine m ≤ U := by
      have h1 : U ⊓ firstLine m = firstLine m :=
        Submodule.eq_of_le_of_finrank_le inf_le_right (by rw [OMA.finrankL]; exact hL1)
      rw [← h1]; exact inf_le_left
    have hH : U ≤ lastHyperplane m := by
      rcases Nat.eq_zero_or_pos t with ht | ht
      · subst ht
        have : firstLine m = U :=
          Submodule.eq_of_le_of_finrank_le hL (by rw [OMA.finrankL, hU])
        rw [← this]
        intro x hx
        rw [OMA.memL] at hx
        simp [lastHyperplane, hx.2]
      · have h := hI ⟨t - 1, by omega⟩
        simp only at h
        have h2 : U ⊓ exchangedFlag m ((I ⟨t - 1, by omega⟩).val + 1) = U :=
          Submodule.eq_of_le_of_finrank_le inf_le_left (by rw [hU]; omega)
        intro x hx
        rw [← h2] at hx
        have := hx.2
        simp [exchangedFlag] at this
        simp [lastHyperplane, this.2]
    refine ⟨hU, hL, hH, fun i => ?_⟩
    have := hI i
    rw [OMA.key U hL hH] at this
    omega
