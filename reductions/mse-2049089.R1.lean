import OMAStatements.S_mse_2049089

-- Reduction mse-2049089.R1 of Packing squares 1 to 38 in a size 138 square
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mse_2049089_R1

-- Assign a separating direction to each pair of non-unit squares.
def H1 : Prop :=
  ∃ horizontal vertical : Fin 37 → Fin 37 → Prop,
    (∀ i j, i ≠ j →
      horizontal i j ∨ horizontal j i ∨ vertical i j ∨ vertical j i) ∧
    (∀ (v : Fin 37) (rest : List (Fin 37)), (v :: rest).IsChain horizontal →
      ((v :: rest).map (fun i => i.val + 2)).sum ≤ 138) ∧
    (∀ (v : Fin 37) (rest : List (Fin 37)), (v :: rest).IsChain vertical →
      ((v :: rest).map (fun i => i.val + 2)).sum ≤ 138)

-- Convert bounds on directed walks into coordinates along one axis.
def H2 : Prop :=
  ∀ (n limit : ℕ) (w : Fin n → ℕ) (edge : Fin n → Fin n → Prop),
    (∀ (v : Fin n) (rest : List (Fin n)), (v :: rest).IsChain edge →
      ((v :: rest).map w).sum ≤ limit) →
    ∃ p : Fin n → ℕ,
      (∀ i, p i + w i ≤ limit) ∧
      (∀ i j, edge i j → p i + w i ≤ p j)

lemma grid_has_vacancy (n b : ℕ) (x y s : Fin n → ℕ)
    (harea : (∑ i, s i ^ 2) < b ^ 2) :
    ∃ u v : ℕ, u + 1 ≤ b ∧ v + 1 ≤ b ∧
      ∀ i, u + 1 ≤ x i ∨ x i + s i ≤ u ∨ v + 1 ≤ y i ∨ y i + s i ≤ v := by
  classical
  let cells (i : Fin n) :=
    (Finset.Ico (x i) (x i + s i)).product (Finset.Ico (y i) (y i + s i))
  let covered := Finset.univ.biUnion cells
  let board := (Finset.range b).product (Finset.range b)
  have hcount (i : Fin n) : (cells i).card = s i ^ 2 := by
    simp [cells, pow_two]
  have hcovered : covered.card ≤ ∑ i, s i ^ 2 := by
    simpa only [hcount] using (Finset.card_biUnion_le (s := Finset.univ) (t := cells))
  have hlt : covered.card < board.card := by
    simpa [board, pow_two] using lt_of_le_of_lt hcovered harea
  obtain ⟨⟨u,v⟩, hboard, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hb : u < b ∧ v < b := by simpa [board] using hboard
  refine ⟨u, v, by omega, by omega, ?_⟩
  intro i
  have hi : (u,v) ∉ cells i := by
    intro h
    exact hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, h⟩)
  simp [cells] at hi
  omega

lemma completePacking (x y : Fin 37 → ℕ)
    (hx : ∀ i, x i + (i.val + 2) ≤ 138)
    (hy : ∀ i, y i + (i.val + 2) ≤ 138)
    (hs : ∀ i j, i ≠ j →
      x i + (i.val + 2) ≤ x j ∨ x j + (j.val + 2) ≤ x i ∨
      y i + (i.val + 2) ≤ y j ∨ y j + (j.val + 2) ≤ y i)
    (a b : ℕ) (ha : a + 1 ≤ 138) (hb : b + 1 ≤ 138)
    (hf : ∀ i, a + 1 ≤ x i ∨ x i + (i.val + 2) ≤ a ∨
      b + 1 ≤ y i ∨ y i + (i.val + 2) ≤ b) :
    ∃ X Y : Fin 38 → ℝ,
      (∀ i, 0 ≤ X i ∧ X i + OMA.S_mse_2049089.side i ≤ 138 ∧
        0 ≤ Y i ∧ Y i + OMA.S_mse_2049089.side i ≤ 138) ∧
      (∀ i j, i ≠ j →
        X i + OMA.S_mse_2049089.side i ≤ X j ∨ X j + OMA.S_mse_2049089.side j ≤ X i ∨
        Y i + OMA.S_mse_2049089.side i ≤ Y j ∨ Y j + OMA.S_mse_2049089.side j ≤ Y i) := by
  let X : Fin 38 → ℕ := Fin.cons a x
  let Y : Fin 38 → ℕ := Fin.cons b y
  have bounds (i : Fin 38) : X i + (i.val + 1) ≤ 138 ∧ Y i + (i.val + 1) ≤ 138 := by
    cases i using Fin.cases with
    | zero => exact ⟨ha, hb⟩
    | succ i => exact ⟨hx i, hy i⟩
  have sep (i j : Fin 38) (hne : i ≠ j) :
      X i + (i.val + 1) ≤ X j ∨ X j + (j.val + 1) ≤ X i ∨
      Y i + (i.val + 1) ≤ Y j ∨ Y j + (j.val + 1) ≤ Y i := by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hne rfl).elim
      | succ j => exact hf j
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        rcases hf i with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))
      | succ j => exact hs i j (fun e => hne (congrArg Fin.succ e))
  refine ⟨fun i => (X i : ℝ), fun i => (Y i : ℝ), ?_, ?_⟩
  · intro i
    obtain ⟨h₁, h₂⟩ := bounds i
    refine ⟨by positivity, ?_, by positivity, ?_⟩ <;>
      simp only [OMA.S_mse_2049089.side] <;> first | exact_mod_cast h₁ | exact_mod_cast h₂
  · intro i j hne
    simp only [OMA.S_mse_2049089.side]
    exact_mod_cast sep i j hne

theorem main : H1 → H2 → type_of% @OMA.S_mse_2049089.main := by
  intro hOrder hRealize
  obtain ⟨horizontal, vertical, covers, hHorizontal, hVertical⟩ := hOrder
  let size : Fin 37 → ℕ := fun i => i.val + 2
  obtain ⟨x, hx, hxsep⟩ := hRealize 37 138 size horizontal hHorizontal
  obtain ⟨y, hy, hysep⟩ := hRealize 37 138 size vertical hVertical
  have hArea : (∑ i, size i ^ 2) < 138 ^ 2 := by decide
  obtain ⟨u, v, hu, hv, hFree⟩ :=
    grid_has_vacancy 37 138 x y size hArea
  apply completePacking x y hx hy _ u v hu hv hFree
  intro i j hij
  rcases covers i j hij with h | h | h | h
  · exact Or.inl (hxsep _ _ h)
  · exact Or.inr (Or.inl (hxsep _ _ h))
  · exact Or.inr (Or.inr (Or.inl (hysep _ _ h)))
  · exact Or.inr (Or.inr (Or.inr (hysep _ _ h)))

end OMA.R_mse_2049089_R1
