import OMAStatements.S_mo_495937

/-! Choose two cube families and count their differing coordinates. -/
open OMA.S_mo_495937 in
set_option maxRecDepth 100000 in
open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_495937.main := by
  let x0 : CubeFamily 5 :=
    ![![false, false, false, false, false],
      ![true, false, false, false, false],
      ![false, true, true, false, false],
      ![false, true, false, true, false],
      ![false, false, true, true, false],
      ![false, true, true, true, true]]
  let y0 : CubeFamily 5 :=
    ![![false, false, false, false, false],
      ![true, false, false, false, false],
      ![false, true, true, false, false],
      ![false, true, false, true, false],
      ![false, true, false, false, true],
      ![false, true, true, true, true]]
  have a {n : ℕ} (x : CubeFamily n) : CubeEquivalent x x :=
    ⟨1, 1, fun _ => false, fun i j => by simp⟩
  have b {n : ℕ} {x y : CubeFamily n} (h : CubeEquivalent x y) :
      EuclideanEquivalent x y := by
    obtain ⟨p, q, flip, h⟩ := h
    refine ⟨p, fun i j => ?_⟩
    unfold squareDistance
    rw [← Equiv.sum_comp q (fun k => if x (p i) k = x (p j) k then 0 else 1)]
    refine sum_congr rfl (fun k _ => ?_)
    rw [h i k, h j k]
    cases flip k <;> cases x (p i) (q k) <;> cases x (p j) (q k) <;> simp
  have d {n : ℕ} {x y : CubeFamily n} (h : EuclideanEquivalent x y) :
      EuclideanEquivalent y x := by
    obtain ⟨p, h⟩ := h
    refine ⟨p⁻¹, fun i j => ?_⟩
    have := h (p⁻¹ i) (p⁻¹ j)
    simpa using this.symm
  have e {n : ℕ} {x y z : CubeFamily n} (h1 : EuclideanEquivalent x y)
      (h2 : EuclideanEquivalent y z) : EuclideanEquivalent x z := by
    obtain ⟨p, hp⟩ := h1
    obtain ⟨r, hr⟩ := h2
    exact ⟨p * r, fun i j => by rw [← hr i j, ← hp (r i) (r j)]; rfl⟩
  have f (p : Equiv.Perm (Fin 6)) (c : Fin 6 → Bool) :
      (univ.filter fun i => c (p i) = true).card =
        (univ.filter fun i => c i = true).card := by
    rw [card_filter, card_filter]
    exact Equiv.sum_comp p (fun i => if c i = true then 1 else 0)
  have l : ¬ CubeEquivalent x0 y0 := by
    rintro ⟨p, q, flip, h⟩
    have hy : ∀ j : Fin 5, (univ.filter fun i : Fin 6 => y0 i j = true).card ≠ 3 := by
      decide
    apply hy (q.symm 1)
    have h1 : ∀ i, y0 i (q.symm 1) =
        if flip (q.symm 1) then !(x0 (p i) 1) else x0 (p i) 1 := by
      intro i
      have := h i (q.symm 1)
      simpa using this
    cases hf : flip (q.symm 1)
    · simp only [h1, hf, Bool.false_eq_true, if_false]
      refine (f p (fun i => x0 i 1)).trans ?_
      decide
    · simp only [h1, hf, if_true]
      refine (f p (fun i => !(x0 i 1))).trans ?_
      decide

  have hE : EuclideanEquivalent x0 y0 := ⟨Equiv.refl _, by decide⟩
  have hx : FullDimensional x0 := by unfold FullDimensional; decide
  have hy : FullDimensional y0 := by unfold FullDimensional; decide
  refine ⟨⟨x0, y0, hx, hy, hE, l⟩, ?_⟩
  classical
  let g : Set (CubeFamily 5) → Set (CubeFamily 5) :=
    fun s => {z | ∃ w ∈ s, EuclideanEquivalent w z}
  have hg : ∀ x : CubeFamily 5, g {y | CubeEquivalent x y} = {y | EuclideanEquivalent x y} := by
    intro x
    ext z
    exact ⟨fun ⟨w, hw, hwz⟩ => e (b hw) hwz, fun hz => ⟨x, a x, hz⟩⟩
  have hne : ({y | CubeEquivalent x0 y} : Set (CubeFamily 5)) ≠ {y | CubeEquivalent y0 y} :=
    fun h => l (h ▸ a y0 : y0 ∈ {y | CubeEquivalent x0 y})
  have hEE : ({y | EuclideanEquivalent x0 y} : Set (CubeFamily 5)) =
      {y | EuclideanEquivalent y0 y} := by
    ext z
    exact ⟨fun h => e (d hE) h, fun h => e hE h⟩
  have hB : ∀ x, FullDimensional x → {y | CubeEquivalent x y} ∈ cubeBasisOrbits 5 := fun x hx => by
    unfold cubeBasisOrbits fullDimensionalFamilies
    exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
  have hsub : euclideanTypes 5 ⊆
      ((cubeBasisOrbits 5).erase {y | CubeEquivalent y0 y}).image g := by
    intro s hs
    unfold euclideanTypes fullDimensionalFamilies at hs
    obtain ⟨x, hxF, rfl⟩ := mem_image.mp hs
    rw [mem_image]
    by_cases hc : ({y | CubeEquivalent x y} : Set (CubeFamily 5)) = {y | CubeEquivalent y0 y}
    · refine ⟨_, mem_erase.mpr ⟨hne, hB x0 hx⟩, ?_⟩
      rw [hg, hEE, ← hg y0, ← hc, hg]
    · refine ⟨_, mem_erase.mpr ⟨hc, ?_⟩, hg x⟩
      unfold cubeBasisOrbits fullDimensionalFamilies
      exact mem_image.mpr ⟨x, hxF, rfl⟩
  calc (euclideanTypes 5).card
      ≤ (((cubeBasisOrbits 5).erase {y | CubeEquivalent y0 y}).image g).card :=
        card_le_card hsub
    _ ≤ ((cubeBasisOrbits 5).erase {y | CubeEquivalent y0 y}).card := card_image_le
    _ < (cubeBasisOrbits 5).card := card_erase_lt_of_mem (hB y0 hy)
