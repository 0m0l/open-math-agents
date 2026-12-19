import OMAReductions.R_OpenQuantumProblem35_ame_10_10_open_R2

/-! Short counting proof of `OpenQuantumProblem35.ame_10_10_open.R2.H2`:
any `[10, 5, 6]_{10}` MDS code (size `10^5`, minimum Hamming distance `≥ 6`) yields a
maximally mixed 5-party reduced density matrix under every party permutation. -/

open scoped BigOperators
open OpenQuantumProblem35

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_10_10_open_R2.H2 := by
  classical
  intro C hcard hdist π
  let hm : 10 / 2 ≤ 10 := Nat.div_le_self 10 2
  let amp : ℂ := ((Real.sqrt (10 ^ 5 : ℝ))⁻¹ : ℂ)
  let C' : Finset (Config 10 10) := C.image (permuteConfig π.symm)
  have hperm_inv (x : Config 10 10) : permuteConfig π (permuteConfig π.symm x) = x := by
    funext i; simp [permuteConfig]
  have hperm_inv' (x : Config 10 10) : permuteConfig π.symm (permuteConfig π x) = x := by
    funext i; simp [permuteConfig]
  have hmemC' (x : Config 10 10) : permuteConfig π x ∈ C ↔ x ∈ C' := by
    simp only [C', Finset.mem_image]
    constructor
    · intro hx; exact ⟨permuteConfig π x, hx, hperm_inv' x⟩
    · rintro ⟨y, hy, rfl⟩; simpa [hperm_inv] using hy
  have hcard' : C'.card = 10 ^ 5 := by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      have := congrArg (permuteConfig π) h; simpa [hperm_inv] using this), hcard]
  have hdist' : ∀ a ∈ C', ∀ b ∈ C', a ≠ b →
      6 ≤ (Finset.univ.filter (fun i : Fin 10 => a i ≠ b i)).card := by
    intro a ha b hb hab
    have h1 := hdist (permuteConfig π a) ((hmemC' a).mpr ha)
      (permuteConfig π b) ((hmemC' b).mpr hb) (fun h => hab (by
        have := congrArg (permuteConfig π.symm) h; simpa [hperm_inv'] using this))
    have hcard_eq : (Finset.univ.filter (fun i : Fin 10 => permuteConfig π a i ≠ permuteConfig π b i)).card =
        (Finset.univ.filter (fun i : Fin 10 => a i ≠ b i)).card := by
      refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i _ j _ hij; exact π.injective hij
      · intro j hj
        refine ⟨π.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [permuteConfig] using (Finset.mem_filter.mp hj).2⟩, by simp⟩
    omega
  -- Left and right projections of C' are injective because Hamming distance ≥ 6 > 5
  let projL (c : Config 10 10) : Config (10 / 2) 10 := fun i => c (leftIndex hm i)
  let projR (c : Config 10 10) : Config (10 - 10 / 2) 10 := fun j => c (rightIndex hm j)
  have hcomb (c : Config 10 10) : combineFirst (10 / 2) hm (projL c) (projR c) = c := by
    funext i
    by_cases hi : i.1 < 10 / 2
    · simp [combineFirst, hi, projL, leftIndex]
    · simp only [combineFirst, dif_neg hi, projR, rightIndex]
      exact congrArg c (Fin.ext (by dsimp; omega))
  have hinjL : ∀ a ∈ C', ∀ b ∈ C', projL a = projL b → a = b := by
    intro a ha b hb hL
    by_contra hab
    have hd := hdist' a ha b hb hab
    have hsub : Finset.univ.filter (fun i : Fin 10 => a i ≠ b i) ⊆
        Finset.univ.filter (fun i : Fin 10 => ¬ i.1 < 10 / 2) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro hlt
      exact hi (congrFun hL ⟨i.1, hlt⟩)
    have hle : (Finset.univ.filter (fun i : Fin 10 => ¬ i.1 < 10 / 2)).card = 5 := by decide
    have := Finset.card_le_card hsub
    omega
  have hinjR : ∀ a ∈ C', ∀ b ∈ C', projR a = projR b → a = b := by
    intro a ha b hb hR
    by_contra hab
    have hd := hdist' a ha b hb hab
    have hsub : Finset.univ.filter (fun i : Fin 10 => a i ≠ b i) ⊆
        Finset.univ.filter (fun i : Fin 10 => i.1 < 10 / 2) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hlt
      have h5 := congrFun hR ⟨i.1 - 10 / 2, by omega⟩
      simp only [projR, rightIndex] at h5
      have hi_eq : (⟨10 / 2 + (i.1 - 10 / 2), by omega⟩ : Fin 10) = i := Fin.ext (by dsimp; omega)
      rw [hi_eq] at h5
      exact hi h5
    have hle : (Finset.univ.filter (fun i : Fin 10 => i.1 < 10 / 2)).card = 5 := by decide
    have := Finset.card_le_card hsub
    omega
  -- Since |C'| = 10^5 = |Config 5 10|, projL is surjective onto Config 5 10
  have hsurjL : ∀ x : Config (10 / 2) 10, ∃ z : Config (10 - 10 / 2) 10,
      combineFirst (10 / 2) hm x z ∈ C' := by
    have himg : C'.image projL = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn (fun a ha b hb h => hinjL a ha b hb h), hcard', card_config]
    intro x
    have hx : x ∈ C'.image projL := himg.symm ▸ Finset.mem_univ x
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨projR c, by rwa [hcomb c]⟩
  -- Evaluate the reduced density matrix entrywise
  ext x y
  simp only [reducedDensityFirst, permuteState_apply, hmemC', maximallyMixed_apply, card_config]
  obtain ⟨zx, hzx⟩ := hsurjL x
  rw [Finset.sum_eq_single zx]
  · by_cases hxy : x = y
    · subst hxy
      rw [if_pos hzx, if_pos rfl, OMA.R_OpenQuantumProblem35_ame_10_10_open_R2.sqrt_amp_mul_star]
      norm_num
    · rw [if_pos hzx, if_neg hxy]
      have hny : combineFirst (10 / 2) hm y zx ∉ C' := by
        intro hy
        have heq := hinjR _ hzx _ hy (by funext j; simp [projR])
        exact hxy (by funext i; simpa [combineFirst_leftIndex] using congrFun heq (leftIndex hm i))
      rw [if_neg hny, star_zero, mul_zero]
  · intro z _ hne
    have hnz : combineFirst (10 / 2) hm x z ∉ C' := by
      intro hz
      have heq := hinjL _ hz _ hzx (by funext i; simp [projL])
      exact hne (by funext j; simpa [combineFirst_rightIndex] using congrFun heq (rightIndex hm j))
    rw [if_neg hnz, zero_mul]
  · simp
