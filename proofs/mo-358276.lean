import OMAStatements.S_mo_358276

open Set OMA.S_mo_358276

lemma OMA.uncut_eq : uncutInterior 1 1 = openCube 1 1 := by
  ext x
  constructor
  · intro h; exact h.1
  · intro hx
    refine ⟨hx, fun p hp _ hmem => ?_⟩
    have hr : range p = {p 0} := by
      ext y; simp [Fin.exists_fin_one, eq_comm]
    rw [hr, AffineSubspace.mem_affineSpan_singleton] at hmem
    obtain ⟨a, ha, _⟩ := hp 0
    have h0 := (ha 0).2
    have h1 := (ha 0).1
    have hx0 : x 0 ∈ Ioo (0:ℝ) 1 := by
      have := hx 0 (mem_univ _); simpa using this
    rw [hmem, h0] at hx0
    obtain ⟨l, r⟩ := hx0
    have : a 0 = 0 ∨ a 0 = 1 := by omega
    rcases this with h | h <;> simp [h] at l r

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358276.main) := by
  intro H
  have h := H 1 1 le_rfl le_rfl
  have hc : IsConnected (uncutInterior 1 1) := by
    rw [OMA.uncut_eq]
    refine Convex.isConnected (convex_pi fun i _ => convex_Ioo _ _) ⟨fun _ => 1/2, ?_⟩
    intro i _; norm_num
  have := isConnected_iff_connectedSpace.mp hc
  have : regionCount 1 1 = 1 := by
    unfold regionCount
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨inferInstance, inferInstance⟩
  rw [this] at h
  norm_num at h
