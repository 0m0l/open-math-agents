import FormalConjectures.ErdosProblems.«189»

/-! 9-coloring of ℝ² by unit grid cells modulo 3 in each coordinate:
two same-color points at distance √2 must share the same unit cell in both
coordinates, forcing squared distance < 1 + 1 = 2. -/

theorem OMA.solution : type_of% @Erdos189.erdos_189.variants.square := by
  intro h
  let f (x : EuclideanSpace ℝ (Fin 2)) : ℕ := ((⌊x 0⌋ % 3) * 3 + ⌊x 1⌋ % 3).toNat
  obtain ⟨_, hk⟩ := h 9 (by omega) fun x => ⟨f x, by dsimp [f]; omega⟩
  obtain ⟨a, b, _, _, hm, _, ha, hs⟩ := hk 2 two_pos
  have hc : f a = f b := congrArg Fin.val ((hm (by simp)).trans (hm (by simp)).symm)
  dsimp [f] at hc; dsimp at ha
  rw [← hs.2.2.2, ← sq, EuclideanSpace.dist_sq_eq] at ha
  simp [Fin.sum_univ_two, Real.dist_eq] at ha
  have bd : ∀ i, ⌊a i⌋ % 3 = ⌊b i⌋ % 3 → (a i - b i) ^ 2 ≤ 2 → (a i - b i) ^ 2 < 1 := fun i e u => by
    have := Int.floor_le (a i); have := Int.lt_floor_add_one (a i)
    have := Int.floor_le (b i); have := Int.lt_floor_add_one (b i)
    have : ⌊a i⌋ < ⌊b i⌋ + 3 := by exact_mod_cast (by nlinarith : (⌊a i⌋ : ℝ) < ⌊b i⌋ + 3)
    have : ⌊b i⌋ < ⌊a i⌋ + 3 := by exact_mod_cast (by nlinarith : (⌊b i⌋ : ℝ) < ⌊a i⌋ + 3)
    have : (⌊a i⌋ : ℝ) = ⌊b i⌋ := by exact_mod_cast (by omega : ⌊a i⌋ = ⌊b i⌋)
    nlinarith
  linarith [bd 0 (by omega) (by nlinarith), bd 1 (by omega) (by nlinarith)]
