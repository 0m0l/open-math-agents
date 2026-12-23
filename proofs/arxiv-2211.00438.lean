import OMAStatements.S_arxiv_2211_00438

open Classical in
theorem OMA.solution : type_of% @OMA.S_arxiv_2211_00438.main := by
  intro G Q D _ _ _ _ _ π φG φ hsurj hcomm hne huniq
  obtain ⟨r0⟩ := hne
  choose cf hcf hcfu using fun x => huniq r0 x
  have r01 : r0.val 1 = 1 := r0.property.2
  have r0π : ∀ q, π (r0.val q) = q := r0.property.1
  -- evaluation lemma for any candidate
  have eval : ∀ ψ' : D →+ D, Function.LeftInverse ψ' φ →
      (∀ g x, π g ≠ 1 → ψ' (g • φ x) = 0) →
      ∀ x (c : Q → D), (∑ q, r0.val q • φ (c q)) = x → ψ' x = c 1 := by
    intro ψ' h1 h2 x c hc
    subst hc
    rw [map_sum, Finset.sum_eq_single 1]
    · rw [r01, one_smul, h1]
    · intro q _ hq
      exact h2 _ _ (by rw [r0π]; exact hq)
    · intro h; exact absurd (Finset.mem_univ _) h
  let ψ : D →+ D :=
    { toFun := fun x => cf x 1
      map_zero' := by
        have := hcfu 0 (fun _ => 0) (by simp)
        rw [← this]
      map_add' := by
        intro x y
        have := hcfu (x + y) (fun q => cf x q + cf y q) (by
          simp only [map_add, smul_add, Finset.sum_add_distrib, hcf])
        rw [← this] }
  have ψdef : ∀ x (c : Q → D), (∑ q, r0.val q • φ (c q)) = x → ψ x = c 1 := by
    intro x c hc
    show cf x 1 = c 1
    rw [hcfu x c hc]
  have P1 : Function.LeftInverse ψ φ := by
    intro y
    rw [ψdef (φ y) (Pi.single 1 y)]
    · simp
    · rw [Finset.sum_eq_single 1]
      · simp [r01]
      · intro q _ hq; simp [hq]
      · intro h; exact absurd (Finset.mem_univ _) h
  have P2 : ∀ g x, π g ≠ 1 → ψ (g • φ x) = 0 := by
    intro g x hg
    obtain ⟨h, hh⟩ := hsurj ((r0.val (π g))⁻¹ * g) (by simp [r0π])
    rw [ψdef _ (Pi.single (π g) (h • x))]
    · simp [Ne.symm hg]
    · rw [Finset.sum_eq_single (π g)]
      · simp [hcomm, hh, smul_smul]
      · intro q _ hq; simp [hq]
      · intro h; exact absurd (Finset.mem_univ _) h
  have L : ∀ g y, φ (ψ (g • φ y)) = if π g = 1 then g • φ y else 0 := by
    intro g y
    split_ifs with hg
    · obtain ⟨h, rfl⟩ := hsurj g hg
      rw [← hcomm, P1]
    · rw [P2 g y hg, map_zero]
  refine ⟨ψ, ⟨P1, P2, ?_, ?_⟩, ?_⟩
  · intro r x
    have key : ∀ q, r.val q • φ (ψ ((r.val q)⁻¹ • x)) = r0.val q • φ (cf x q) := by
      intro q
      conv_lhs => rw [← hcf x]
      rw [Finset.smul_sum, map_sum, map_sum, Finset.smul_sum, Finset.sum_eq_single q]
      · rw [smul_smul, L, if_pos (by simp [r.property.1, r0π]), smul_smul, mul_inv_cancel_left]
      · intro q' _ hq'
        rw [smul_smul, L, if_neg, smul_zero]
        simp only [map_mul, map_inv, r.property.1, r0π]
        intro h
        apply hq'
        rw [inv_mul_eq_one] at h
        exact h.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    simp only [key]
    exact hcf x
  · intro aG a haG ha haφ x
    conv_lhs => rw [← hcf x]
    rw [ψdef x (cf x) (hcf x), map_sum, map_sum, Finset.sum_eq_single 1]
    · rw [ha, r01, map_one, one_smul, haφ, P1]
    · intro q _ hq
      rw [ha, haφ, P2]
      rw [Ne, haG, r0π]; exact hq
    · intro h; exact absurd (Finset.mem_univ _) h
  · rintro ψ' ⟨h1, h2, -, -⟩
    ext x
    rw [eval ψ' h1 h2 x (cf x) (hcf x)]
    rfl
