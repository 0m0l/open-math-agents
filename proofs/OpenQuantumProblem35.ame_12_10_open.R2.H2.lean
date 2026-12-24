import OMAReductions.R_OpenQuantumProblem35_ame_12_10_open_R2

-- Step OpenQuantumProblem35.ame_12_10_open.R2.H2: hypothesis H2 of reduction OpenQuantumProblem35.ame_12_10_open.R2
-- Credit: @jaltez

open OpenQuantumProblem35

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_12_10_open_R2.H2 := by
  classical
  intro C hcard hdist π
  let hm : 12 / 2 ≤ 12 := Nat.div_le_self 12 2
  let coeff : ℂ := ((Real.sqrt (10 ^ 6 : ℝ))⁻¹ : ℂ)
  let D : Finset (Config 12 10) := C.image (permuteConfig π.symm)
  have hperm_inv_l : ∀ x : Config 12 10, permuteConfig π (permuteConfig π.symm x) = x := by
    intro x; funext i; simp [permuteConfig]
  have hperm_inv_r : ∀ x : Config 12 10, permuteConfig π.symm (permuteConfig π x) = x := by
    intro x; funext i; simp [permuteConfig]
  have hperm_inj : Function.Injective (permuteConfig (n := 12) (d := 10) π) := by
    intro x y h; rw [← hperm_inv_r x, ← hperm_inv_r y, h]
  have hperm_symm_inj : Function.Injective (permuteConfig (n := 12) (d := 10) π.symm) := by
    intro x y h; rw [← hperm_inv_l x, ← hperm_inv_l y, h]
  have hmemD : ∀ x : Config 12 10, x ∈ D ↔ permuteConfig π x ∈ C := by
    intro x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨c, hc, rfl⟩
      rwa [hperm_inv_l]
    · intro hx
      exact Finset.mem_image.mpr ⟨permuteConfig π x, hx, hperm_inv_r x⟩
  have hD_card : D.card = 10 ^ 6 := by
    rw [Finset.card_image_of_injective C hperm_symm_inj, hcard]
  have hD_dist : ∀ x ∈ D, ∀ x' ∈ D, x ≠ x' →
      7 ≤ (Finset.univ.filter (fun i : Fin 12 => x i ≠ x' i)).card := by
    intro x hx x' hx' hne
    have hc : permuteConfig π x ∈ C := (hmemD x).mp hx
    have hc' : permuteConfig π x' ∈ C := (hmemD x').mp hx'
    have hcc' : permuteConfig π x ≠ permuteConfig π x' := fun h => hne (hperm_inj h)
    have h7 := hdist _ hc _ hc' hcc'
    have hcard_eq :
        (Finset.univ.filter (fun i : Fin 12 => permuteConfig π x i ≠ permuteConfig π x' i)).card =
          (Finset.univ.filter (fun j : Fin 12 => x j ≠ x' j)).card := by
      refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h
        exact π.injective h
      · intro j hj
        refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [permuteConfig] using (Finset.mem_filter.mp hj).2
    omega
  let leftProj : Config 12 10 → Config (12 / 2) 10 :=
    fun x i => x (leftIndex hm i)
  let rightProj : Config 12 10 → Config (12 - 12 / 2) 10 :=
    fun x i => x (rightIndex hm i)
  have hcomb : ∀ x : Config 12 10,
      combineFirst (n := 12) (d := 10) (12 / 2) hm (leftProj x) (rightProj x) = x := by
    intro x; funext i
    unfold combineFirst leftProj rightProj leftIndex rightIndex
    split_ifs with hi
    · rfl
    · congr 1; apply Fin.ext; dsimp; omega
  have hleft_comb : ∀ a b,
      leftProj (combineFirst (n := 12) (d := 10) (12 / 2) hm a b) = a := by
    intro a b; funext i; exact combineFirst_leftIndex hm a b i
  have hright_comb : ∀ a b,
      rightProj (combineFirst (n := 12) (d := 10) (12 / 2) hm a b) = b := by
    intro a b; funext i; exact combineFirst_rightIndex hm a b i
  have hleft_inj : Set.InjOn leftProj (D : Set (Config 12 10)) := by
    intro x hx x' hx' heq
    by_contra hne
    have h7 := hD_dist x hx x' hx' hne
    have hsub : Finset.univ.filter (fun i : Fin 12 => x i ≠ x' i) ⊆
        Finset.univ.filter (fun i : Fin 12 => 6 ≤ i.1) := by
      intro i hi
      have hne_i : x i ≠ x' i := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge
      have hlt : i.1 < 6 := by omega
      have hagree : leftProj x ⟨i.1, hlt⟩ = leftProj x' ⟨i.1, hlt⟩ := congrFun heq ⟨i.1, hlt⟩
      exact hne_i hagree
    have h6 : (Finset.univ.filter (fun i : Fin 12 => 6 ≤ i.1)).card = 6 := by decide
    have hle := Finset.card_le_card hsub
    omega
  have hright_inj : Set.InjOn rightProj (D : Set (Config 12 10)) := by
    intro x hx x' hx' heq
    by_contra hne
    have h7 := hD_dist x hx x' hx' hne
    have hsub : Finset.univ.filter (fun i : Fin 12 => x i ≠ x' i) ⊆
        Finset.univ.filter (fun i : Fin 12 => i.1 < 6) := by
      intro i hi
      have hne_i : x i ≠ x' i := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hlt
      have hge : 6 ≤ i.1 := by omega
      have hidx : rightIndex hm ⟨i.1 - 6, by omega⟩ = i := by
        apply Fin.ext; simp only [rightIndex]; omega
      have hagree : rightProj x ⟨i.1 - 6, by omega⟩ = rightProj x' ⟨i.1 - 6, by omega⟩ :=
        congrFun heq ⟨i.1 - 6, by omega⟩
      dsimp only [rightProj] at hagree
      rw [hidx] at hagree
      exact hne_i hagree
    have h6 : (Finset.univ.filter (fun i : Fin 12 => i.1 < 6)).card = 6 := by decide
    have hle := Finset.card_le_card hsub
    omega
  have hleft_img : D.image leftProj = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hleft_inj, hD_card, card_config]
  have hleft_surj : ∀ a : Config (12 / 2) 10, ∃ x ∈ D, leftProj x = a := by
    intro a
    have ha : a ∈ D.image leftProj := by rw [hleft_img]; exact Finset.mem_univ a
    exact Finset.mem_image.mp ha
  let inv : Config (12 / 2) 10 → Config 12 10 := fun a => Classical.choose (hleft_surj a)
  have hinv_mem : ∀ a, inv a ∈ D := fun a => (Classical.choose_spec (hleft_surj a)).1
  have hinv_left : ∀ a, leftProj (inv a) = a := fun a => (Classical.choose_spec (hleft_surj a)).2
  let completion : Config (12 / 2) 10 → Config (12 - 12 / 2) 10 := fun a => rightProj (inv a)
  have hcomp_inj : Function.Injective completion := by
    intro a b hab
    have hinv_eq : inv a = inv b := hright_inj (hinv_mem a) (hinv_mem b) hab
    rw [← hinv_left a, ← hinv_left b, hinv_eq]
  have hgraph : ∀ a b,
      combineFirst (n := 12) (d := 10) (12 / 2) hm a b ∈ D ↔ b = completion a := by
    intro a b
    constructor
    · intro hw
      have hwl : leftProj (combineFirst (n := 12) (d := 10) (12 / 2) hm a b) = leftProj (inv a) := by
        rw [hleft_comb, hinv_left]
      have heq : combineFirst (n := 12) (d := 10) (12 / 2) hm a b = inv a :=
        hleft_inj hw (hinv_mem a) hwl
      calc b = rightProj (combineFirst (n := 12) (d := 10) (12 / 2) hm a b) := (hright_comb a b).symm
        _ = rightProj (inv a) := congrArg rightProj heq
    · rintro rfl
      have hrec : combineFirst (n := 12) (d := 10) (12 / 2) hm a (completion a) = inv a := by
        calc combineFirst (n := 12) (d := 10) (12 / 2) hm a (completion a)
            = combineFirst (n := 12) (d := 10) (12 / 2) hm (leftProj (inv a)) (rightProj (inv a)) := by
                rw [hinv_left a]
          _ = inv a := hcomb (inv a)
      rw [hrec]
      exact hinv_mem a
  refine hasMaximallyMixedFirstReduction_of_completion (n := 12) (d := 10) (m := 12 / 2) hm
    _ completion coeff ?_ hcomp_inj ?_
  · intro a b
    simp only [permuteState_apply]
    by_cases h : b = completion a
    · have hC : permuteConfig π (combineFirst (n := 12) (d := 10) (12 / 2) hm a b) ∈ C :=
        (hmemD _).mp ((hgraph a b).mpr h)
      rw [if_pos hC, if_pos h]
    · have hC : permuteConfig π (combineFirst (n := 12) (d := 10) (12 / 2) hm a b) ∉ C :=
        fun hc => h ((hgraph a b).mp ((hmemD _).mpr hc))
      rw [if_neg hC, if_neg h]
  · have hsq : ((Real.sqrt (10 ^ 6 : ℝ) : ℂ)) * ((Real.sqrt (10 ^ 6 : ℝ) : ℂ)) = (10 ^ 6 : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hstar : star coeff = coeff := by
      simp [coeff]
    rw [hstar]
    dsimp only [coeff]
    rw [← mul_inv, hsq, card_config]
    norm_num
