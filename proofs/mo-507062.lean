import OMAStatements.S_mo_507062

open OMA.S_mo_507062

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507062.main) := by
  intro h
  have key := h 4 ![((0:ℝ), (1:ℝ)), ((0:ℝ), (-1:ℝ)), ((1:ℝ), (1:ℝ)), ((-1:ℝ), (1:ℝ))]
    ![1, 1, 2, 2] {((0:ℝ), (0:ℝ)), ((1:ℝ), (0:ℝ))}
    ⟨((0:ℝ), (0:ℝ)), by intro i; fin_cases i <;> simp [dot]⟩
    (by
      intro i
      fin_cases i
      · refine ⟨((0:ℝ), (3/2:ℝ)), ?_, ?_⟩
        · simp [dot]; norm_num
        · intro j hj; fin_cases j <;> first | exact absurd rfl hj | (simp [dot] <;> norm_num)
      · refine ⟨((0:ℝ), (-2:ℝ)), ?_, ?_⟩
        · simp [dot]
        · intro j hj; fin_cases j <;> first | exact absurd rfl hj | (simp [dot] <;> norm_num)
      · refine ⟨((3:ℝ), (0:ℝ)), ?_, ?_⟩
        · simp [dot]; norm_num
        · intro j hj; fin_cases j <;> first | exact absurd rfl hj | (simp [dot] <;> norm_num)
      · refine ⟨((-3:ℝ), (0:ℝ)), ?_, ?_⟩
        · simp [dot]; norm_num
        · intro j hj; fin_cases j <;> first | exact absurd rfl hj | (simp [dot] <;> norm_num))
    ⟨3, by
      intro p hp
      have h0 := hp 0
      have h1 := hp 1
      have h2 := hp 2
      have h3 := hp 3
      simp [dot] at h0 h1 h2 h3
      constructor <;> rw [abs_le] <;> constructor <;> linarith⟩
    (by
      ext p
      simp only [poly, diff, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hp
        have h0 := hp 0
        have h1 := hp 1
        have h2 := hp 2
        have h3 := hp 3
        simp [dot] at h0 h1 h2 h3
        by_cases hx : 0 ≤ p.1
        · refine ⟨((1:ℝ), (0:ℝ)), Or.inr rfl, p - ((1:ℝ), (0:ℝ)), ?_, by abel⟩
          intro x' hx' i
          rcases hx' with rfl | rfl <;> fin_cases i <;> simp [dot] <;> linarith
        · refine ⟨((0:ℝ), (0:ℝ)), Or.inl rfl, p, ?_, by simp⟩
          intro x' hx' i
          rcases hx' with rfl | rfl <;> fin_cases i <;> simp [dot] <;> linarith
      · rintro ⟨x, hx, s, hs, rfl⟩
        rcases hx with rfl | rfl
        · have := hs _ (Or.inl rfl)
          rwa [add_comm] at this
        · have := hs _ (Or.inr rfl)
          rwa [add_comm] at this)
  obtain ⟨ε, hε, hs⟩ := key
  obtain ⟨δ, hδ0, hδε, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ δ ≤ 1/2 :=
    ⟨min (ε/2) (1/2), lt_min (by linarith) (by norm_num),
      lt_of_le_of_lt (min_le_left _ _) (by linarith), min_le_right _ _⟩
  have hd := hs ![δ, δ, δ/4, δ/4] (by
    intro i
    fin_cases i <;> (constructor <;> simp <;> linarith))
  have hp : ((0:ℝ), 1 + δ) ∈ poly ![((0:ℝ), (1:ℝ)), ((0:ℝ), (-1:ℝ)), ((1:ℝ), (1:ℝ)), ((-1:ℝ), (1:ℝ))]
      (fun i => (![1, 1, 2, 2] : Fin 4 → ℝ) i * (1 + (![δ, δ, δ/4, δ/4] : Fin 4 → ℝ) i)) := by
    intro i
    fin_cases i <;> simp [dot] <;> linarith
  rw [hd] at hp
  obtain ⟨x, hx, s, hs', hpx⟩ := hp
  have e1 := hs' ((0:ℝ), (0:ℝ)) (by simp) 3
  have e2 := hs' ((1:ℝ), (0:ℝ)) (by simp) 2
  have f1 := congrArg Prod.fst hpx
  have f2 := congrArg Prod.snd hpx
  simp [dot] at e1 e2 f1 f2
  rcases hx with rfl | rfl <;> simp at f1 f2 <;> linarith
