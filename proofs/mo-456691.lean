import OMAStatements.S_mo_456691

open OMA.S_mo_456691
open Set

theorem OMA.solution : type_of% @OMA.S_mo_456691.main := by
  have he : Set.range (fun p : ℝ × ℝ => (p.1, p.1 * p.2)) =
      {q : ℝ × ℝ | q.1 ≠ 0} ∪ {((0 : ℝ), (0 : ℝ))} := by
    ext q
    constructor
    · rintro ⟨⟨x, y⟩, rfl⟩
      by_cases hx : x = 0
      · right
        simp [hx]
      · exact Or.inl hx
    · rintro (hq | hq)
      · change q.1 ≠ 0 at hq
        exact ⟨(q.1, q.2 / q.1), Prod.ext rfl (mul_div_cancel₀ q.2 hq)⟩
      · rw [Set.mem_singleton_iff] at hq
        subst q
        exact ⟨(0, 0), by simp⟩
  refine ⟨he, ?_⟩
  rw [he]
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ≠ 0} ∪ {((0 : ℝ), (0 : ℝ))}
  change ¬ IsLocallyClosed S
  have hd : Dense S := by
    apply Dense.mono (s₁ := ({(0 : ℝ)}ᶜ : Set ℝ) ×ˢ (Set.univ : Set ℝ))
    · intro q hq
      exact Or.inl (by simpa using hq.1)
    · exact (dense_compl_singleton (0 : ℝ)).prod dense_univ
  rintro ⟨U, Z, hU, hZ, hEZ⟩
  have hsub : S ⊆ Z := by
    rw [hEZ]
    exact inter_subset_right
  have htop : Z = univ := by
    have hh := closure_minimal hsub hZ
    rw [hd.closure_eq] at hh
    exact univ_subset_iff.mp hh
  have hs : IsOpen S := by
    rw [hEZ, htop, inter_univ]
    exact hU
  have hc : Continuous (fun y : ℝ => ((0 : ℝ), y)) :=
    continuous_const.prodMk continuous_id
  have hop := hs.preimage hc
  have hp : (fun y : ℝ => ((0 : ℝ), y)) ⁻¹' S = {(0 : ℝ)} := by
    ext y
    simp [S]
  rw [hp] at hop
  exact (dense_compl_singleton_iff_not_open.mp (dense_compl_singleton (0 : ℝ))) hop
