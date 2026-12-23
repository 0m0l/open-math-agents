import OMAStatements.S_mo_496333

open OMA.S_mo_496333

theorem OMA.solution : type_of% @OMA.S_mo_496333.main := by
  intro G _ _ _ H _ _
  let S : Finset H := Finset.univ.filter (fun h : H => h ≠ 1)
  let P : G → ℝ := fun x => ∏ h ∈ S, dist x (h : G)
  have hPnn : ∀ x, 0 ≤ P x := fun x => Finset.prod_nonneg (fun _ _ => dist_nonneg)
  have hP0 : ∀ x, P x = 0 ↔ ∃ h : H, h ≠ 1 ∧ x = (h : G) := by
    intro x
    simp only [P, S, Finset.prod_eq_zero_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      dist_eq_zero]
  have hPc : Continuous P :=
    continuous_finset_prod _ (fun h _ => continuous_id.dist continuous_const)
  let f : G → ℝ := fun x => P x + P x⁻¹
  have hfnn : ∀ x, 0 ≤ f x := fun x => add_nonneg (hPnn x) (hPnn x⁻¹)
  have hf0 : ∀ x, f x = 0 ↔ ∃ h : H, h ≠ 1 ∧ x = (h : G) := by
    intro x
    constructor
    · intro hx
      have := (add_eq_zero_iff_of_nonneg (hPnn x) (hPnn x⁻¹)).1 hx
      exact (hP0 x).1 this.1
    · rintro ⟨h, h1, rfl⟩
      have a : P (h : G) = 0 := (hP0 _).2 ⟨h, h1, rfl⟩
      have b : P ((h : G)⁻¹) = 0 := (hP0 _).2 ⟨h⁻¹, inv_ne_one.2 h1, by simp⟩
      simp only [f, a, b, add_zero]
  have hEnn : ∀ k : H → G, 0 ≤ energy f k := by
    intro k
    unfold energy
    apply div_nonneg _ (by norm_num)
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hfnn _))
  have hE0 : ∀ k : H → G, energy f k = 0 ↔ ∀ i j, j ≠ i → f (k i * (k j)⁻¹) = 0 := by
    intro k
    unfold energy
    rw [div_eq_zero_iff, Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg (fun j _ => hfnn _))]
    constructor
    · rintro (h | h)
      · intro i j hji
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hfnn _)).1 (h i (Finset.mem_univ _))
          j (Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩)
      · norm_num at h
    · intro h
      left
      intro i _
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hfnn _)).2
        (fun j hj => h i j (Finset.ne_of_mem_erase hj))
  refine ⟨f, hPc.add (hPc.comp continuous_inv), fun x => by simp only [f, inv_inv, add_comm], ?_⟩
  intro g
  constructor
  · intro hmin
    have h0 : energy f g = 0 := by
      refine le_antisymm ?_ (hEnn g)
      calc energy f g ≤ energy f (fun i : H => (i : G)) := hmin _
        _ = 0 := (hE0 _).2 (fun i j hji => (hf0 _).2
          ⟨i * j⁻¹, fun h => hji (mul_inv_eq_one.1 h).symm, by simp⟩)
    have hpair := (hE0 g).1 h0
    have hmem : ∀ i, g i * (g 1)⁻¹ ∈ H := by
      intro i
      by_cases hi : i = 1
      · subst hi; simp
      · obtain ⟨h, _, hh⟩ := (hf0 _).1 (hpair i 1 (Ne.symm hi))
        rw [hh]; exact h.2
    let φ : H → H := fun i => ⟨g i * (g 1)⁻¹, hmem i⟩
    have hφ : Function.Injective φ := by
      intro i j hij
      by_contra hne
      have h2 : g i * (g 1)⁻¹ = g j * (g 1)⁻¹ := congrArg Subtype.val hij
      have hg : g i = g j := mul_right_cancel h2
      obtain ⟨h, h1, hh⟩ := (hf0 _).1 (hpair i j (Ne.symm hne))
      rw [hg, mul_inv_cancel] at hh
      exact h1 (Subtype.ext (by rw [← hh]; rfl))
    refine ⟨g 1, Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ), fun i => ?_⟩
    simp [φ]
  · rintro ⟨a, e, hg⟩ k
    have hz : energy f g = 0 := (hE0 g).2 (fun i j hji => (hf0 _).2
      ⟨e i * (e j)⁻¹, fun h => hji (e.injective (mul_inv_eq_one.1 h).symm),
        by rw [hg i, hg j]; simp [mul_inv_rev, mul_assoc]⟩)
    rw [hz]; exact hEnn k
