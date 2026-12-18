import OMAStatements.S_arxiv_2610_07102

-- Problem arxiv-2610.07102: the statement claims that for every odd n >= 3 the carousel tournament T_n on Z_n
-- (arcs x -> y when y - x is one of 1, ..., (n-1)/2) has a Hamilton cycle decomposition that is invariant
-- under translation by 1.
-- Upstream: statements/arxiv-2610.07102.lean (declaration OMA.S_arxiv_2610_07102.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Refutation for n = 9: the cycle s through 0 -> 3 has two vertices with equal s x - x, so s commutes with
-- translation by their difference, hence by 3; then {0, 3, 6} is s-invariant and s never reaches 1.


theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2610_07102.main) := by
  intro h
  obtain ⟨F, H, U, C⟩ := h 9 (by decide) (by decide)
  obtain ⟨σ, ⟨hσ, h0⟩, -⟩ := U 0 3 (Finset.mem_Icc.2 (by decide))
  obtain ⟨c, f, a⟩ := H σ hσ
  have hs : ∀ m : ℕ, ∃ ρ ∈ F, ∀ z, ρ (z + m) = σ z + m := fun m => m.rec ⟨σ, hσ, by simp⟩ fun m ⟨ρ, hρ, e⟩ => ⟨_, C ρ hρ, fun z => by simp [← add_assoc, e]⟩
  obtain ⟨y, x, n, d⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x => (⟨_, a x⟩ : Finset.Icc 1 4)) (by decide)
  obtain ⟨ρ, hρ, e⟩ := hs (y - x).val
  have := e x
  simp at e this
  obtain rfl : σ = ρ := (U y (σ y) (a y)).unique ⟨hσ, rfl⟩ ⟨hρ, by linear_combination this - ZMod.val_injective 9 (Subtype.mk.inj d)⟩
  have k : ∀ j : ℕ, ∀ z, σ (z + j * (y - x)) = σ z + j * (y - x) := fun j => j.rec (by simp) fun j ih z => by simp [add_one_mul, ← add_assoc, e, ih]
  obtain ⟨j, -, hj⟩ := (by decide : ∀ k : ZMod 9, k ≠ 0 → ∃ j : ℕ, j < 9 ∧ ↑j * k = 3) _ (sub_ne_zero.2 n)
  have t := hj ▸ k j
  have M : Set.MapsTo σ {0, 0 + 3, 0 + 3 + 3} {0, 0 + 3, 0 + 3 + 3} := by rintro _ (rfl | rfl | rfl) <;> simp only [t, h0] <;> decide
  obtain ⟨i, hi⟩ := c.exists_pow_eq (f 0) (f 1)
  exact absurd (hi ▸ M.perm_pow i (Or.inl rfl)) (by decide)
