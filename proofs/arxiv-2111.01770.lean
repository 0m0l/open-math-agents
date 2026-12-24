import OMAStatements.S_arxiv_2111_01770

open OMA.S_arxiv_2111_01770

lemma rs_one (j : ℕ) : rightSquare (2 * j + 1) 1 = 0 := by
  unfold rightSquare
  rw [if_neg]
  rintro ⟨_, h⟩
  have : 2 * j + 1 - 1 = 2 * j := by omega
  rw [this] at h
  exact Nat.not_odd_iff_even.mpr (even_two_mul j) h

lemma rs_even (j : ℕ) (hj : Even j) : rightSquare (2 * j + 1) j = 1 := by
  obtain ⟨m, rfl⟩ := hj
  unfold rightSquare
  have e : 2 * (m + m) + 1 - (m + m) = (m + m) + 1 := by omega
  rw [e, if_pos ⟨by omega, ⟨m, by omega⟩⟩, Nat.choose_succ_self_right]
  push_cast
  have : ((m : ZMod 2) + m) = 0 := by
    rw [← two_mul]; simp [show (2 : ZMod 2) = 0 from rfl]
  rw [this, zero_add]

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_01770.main := by
  refine ⟨rs_one, fun j _ => ⟨fun c hc => ⟨fun _ => rfl, ?_⟩, fun z hz hd => ?_⟩⟩
  · unfold towerDifferential
    by_cases h : Even j
    · simp [h, hc h]
    · simp [h]
  · rcases z with ⟨a, b⟩
    by_cases h : Even j
    · simp only [towerDifferential, if_pos h, rs_even j h, one_mul] at hd
      have ha : a = 0 := congrArg Prod.snd hd
      refine ⟨0, ⟨fun _ => rfl, b, ?_⟩, fun c ⟨hc, _⟩ => hc h⟩
      simp [towerDifferential, h, rs_even j h, ha]
    · have hb : b = 0 := hz h
      refine ⟨a, ⟨fun h' => absurd h' h, 0, ?_⟩, ?_⟩
      · simp [towerDifferential, h, hb]
      · rintro c ⟨_, x, hx⟩
        simp [towerDifferential, h] at hx
        exact hx.1.symm
