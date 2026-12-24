import FormalConjectures.Wikipedia.UnionClosed

-- Credit: @Lamb-Stephen
-- The final finite-support transport is adapted from UnionClosed.union_closed.R2 by @Jauser42.

namespace OMA.R_UnionClosed_union_closed_R3

open Finset

/-- The case where two coordinates meet every nonempty member. -/
def H1 : Prop :=
  ∀ (m : ℕ) (A : Finset (Finset (Fin m))), UnionClosed.IsUnionClosed A →
    ∅ ∈ A → (∃ X ∈ A, X ≠ ∅) →
    (∃ i j : Fin m, ∀ X ∈ A, X ≠ ∅ → i ∈ X ∨ j ∈ X) →
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card

/-- The residual has no two-point transversal and no injective active-coordinate deletion. -/
def H2 : Prop :=
  ∀ (m : ℕ) (A : Finset (Finset (Fin m))), UnionClosed.IsUnionClosed A →
    ∅ ∈ A → (∃ X ∈ A, X ≠ ∅) →
    (∀ i j : Fin m, ∃ X ∈ A, X ≠ ∅ ∧ i ∉ X ∧ j ∉ X) →
    (∀ i ∈ A.sup id, ¬ (A : Set (Finset (Fin m))).InjOn (fun X => X.erase i)) →
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card

lemma two_point_cover : H1 := by
  intro m A huc hempty hex hcover
  obtain ⟨i, j, hij⟩ := hcover
  let C := A.filter (fun X => i ∈ X)
  let D := A.filter (fun X => j ∈ X)
  have hUnion : C ∪ D = A.erase ∅ := by
    ext X
    simp only [C, D, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨hX, hXi⟩ | ⟨hX, hXj⟩)
      · exact ⟨by rintro rfl; exact Finset.notMem_empty i hXi, hX⟩
      · exact ⟨by rintro rfl; exact Finset.notMem_empty j hXj, hX⟩
    · rintro ⟨hne, hX⟩
      rcases hij X hX hne with hi | hj
      · exact Or.inl ⟨hX, hi⟩
      · exact Or.inr ⟨hX, hj⟩
  have hErase : (A.erase ∅).card + 1 = A.card := by
    have hp := Finset.card_pos.mpr ⟨∅, hempty⟩
    rw [Finset.card_erase_of_mem hempty]
    omega
  have hTwo : 2 ≤ A.card := by
    obtain ⟨X, hX, hnX⟩ := hex
    have hpos : 0 < (A.erase ∅).card :=
      Finset.card_pos.mpr ⟨X, Finset.mem_erase.mpr ⟨hnX, hX⟩⟩
    omega
  have hSum : C.card + D.card = (A.erase ∅).card + (C ∩ D).card := by
    rw [← hUnion]
    exact (Finset.card_union_add_card_inter C D).symm
  have hMax : A.card ≤ 2 * C.card ∨ A.card ≤ 2 * D.card := by
    by_cases hC : C.Nonempty
    · by_cases hD : D.Nonempty
      · obtain ⟨X, hX⟩ := hC
        obtain ⟨Y, hY⟩ := hD
        obtain ⟨hXA, hXi⟩ := Finset.mem_filter.mp hX
        obtain ⟨hYA, hYj⟩ := Finset.mem_filter.mp hY
        have hBoth : 0 < (C ∩ D).card := by
          apply Finset.card_pos.mpr
          refine ⟨X ∪ Y, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
          · exact Finset.mem_filter.mpr ⟨huc _ hXA _ hYA, Finset.mem_union_left _ hXi⟩
          · exact Finset.mem_filter.mpr ⟨huc _ hXA _ hYA, Finset.mem_union_right _ hYj⟩
        omega
      · have he : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hD
        rw [he, Finset.union_empty] at hUnion
        have hc := congrArg Finset.card hUnion
        omega
    · have he : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hC
      rw [he, Finset.empty_union] at hUnion
      have hd := congrArg Finset.card hUnion
      omega
  rcases hMax with hi | hj
  · refine ⟨i, ?_⟩
    change (1 / 2 : ℚ) * A.card ≤ C.card
    have hh : (A.card : ℚ) ≤ 2 * (C.card : ℚ) := by exact_mod_cast hi
    linarith
  · refine ⟨j, ?_⟩
    change (1 / 2 : ℚ) * A.card ≤ D.card
    have hh : (A.card : ℚ) ≤ 2 * (D.card : ℚ) := by exact_mod_cast hj
    linarith

lemma fin_case (h1 : H1) (h2 : H2) (m : ℕ) (A : Finset (Finset (Fin m)))
    (huc : UnionClosed.IsUnionClosed A) (hex : ∃ X ∈ A, X ≠ ∅) :
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card := by
  classical
  have go (k : ℕ) : ∀ B : Finset (Finset (Fin m)), (B.sup id).card = k →
      UnionClosed.IsUnionClosed B → ∅ ∈ B → (∃ X ∈ B, X ≠ ∅) →
      ∃ i : Fin m, (1 / 2 : ℚ) * B.card ≤ (B.filter (fun X => i ∈ X)).card := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro B hk hB hempty hnonempty
      by_cases hcover : ∃ i j : Fin m, ∀ X ∈ B, X ≠ ∅ → i ∈ X ∨ j ∈ X
      · exact h1 m B hB hempty hnonempty hcover
      by_cases hcollision : ∀ i ∈ B.sup id, ¬ (B : Set (Finset (Fin m))).InjOn (fun X => X.erase i)
      · apply h2 m B hB hempty hnonempty _ hcollision
        push Not at hcover
        intro i j
        obtain ⟨X, hX, hnX, hiX, hjX⟩ := hcover i j
        exact ⟨X, hX, hnX.ne_empty, hiX, hjX⟩
      push Not at hcollision
      obtain ⟨i, hi, hinj⟩ := hcollision
      let C := B.image (fun X => X.erase i)
      have hC : UnionClosed.IsUnionClosed C := by
        intro X hX Y hY
        obtain ⟨X₀, hX₀, rfl⟩ := Finset.mem_image.mp hX
        obtain ⟨Y₀, hY₀, rfl⟩ := Finset.mem_image.mp hY
        refine Finset.mem_image.mpr ⟨X₀ ∪ Y₀, hB _ hX₀ _ hY₀, ?_⟩
        ext x
        simp only [Finset.mem_erase, Finset.mem_union]
        tauto
      have hcard : C.card = B.card := Finset.card_image_of_injOn hinj
      have hemptyC : ∅ ∈ C := Finset.mem_image.mpr ⟨∅, hempty, by simp⟩
      have hnonemptyC : ∃ X ∈ C, X ≠ ∅ := by
        obtain ⟨X, hX, hnX⟩ := hnonempty
        refine ⟨X.erase i, Finset.mem_image_of_mem _ hX, ?_⟩
        intro heq
        apply hnX
        apply hinj hX hempty
        simpa using heq
      have hs : C.sup id ⊆ (B.sup id).erase i := by
        apply Finset.sup_le_iff.mpr
        intro X hX
        obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hX
        intro x hx
        obtain ⟨hxi, hxY⟩ := Finset.mem_erase.mp hx
        exact Finset.mem_erase.mpr ⟨hxi, Finset.le_sup (f := id) hY hxY⟩
      have hlt : (C.sup id).card < k := by
        have hle := Finset.card_le_card hs
        rw [Finset.card_erase_of_mem hi, hk] at hle
        have hpos := Finset.card_pos.mpr ⟨i, hi⟩
        omega
      obtain ⟨j, hj⟩ := ih _ hlt C rfl hC hemptyC hnonemptyC
      have hfilt : C.filter (fun X => j ∈ X) ⊆
          (B.filter (fun X => j ∈ X)).image (fun X => X.erase i) := by
        intro X hX
        obtain ⟨hXC, hjX⟩ := Finset.mem_filter.mp hX
        obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hXC
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hY, (Finset.mem_erase.mp hjX).2⟩)
      have hf := (Finset.card_le_card hfilt).trans Finset.card_image_le
      rw [hcard] at hj
      exact ⟨j, hj.trans (by exact_mod_cast hf)⟩
  let B := insert ∅ A
  have hB : UnionClosed.IsUnionClosed B := by
    intro X hX Y hY
    rcases Finset.mem_insert.mp hX with rfl | hX
    · simpa using hY
    rcases Finset.mem_insert.mp hY with rfl | hY
    · simpa [B] using (Finset.mem_insert_of_mem hX : X ∈ B)
    exact Finset.mem_insert_of_mem (huc _ hX _ hY)
  obtain ⟨X, hX, hnX⟩ := hex
  obtain ⟨i, hi⟩ := go _ B rfl hB (by simp [B]) ⟨X, Finset.mem_insert_of_mem hX, hnX⟩
  have hfilter : B.filter (fun X => i ∈ X) = A.filter (fun X => i ∈ X) := by
    ext Y
    simp only [B, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hY, hiY⟩
      · exact (Finset.notMem_empty i hiY).elim
      · exact ⟨hY, hiY⟩
    · rintro ⟨hY, hiY⟩
      exact ⟨Or.inr hY, hiY⟩
  rw [hfilter] at hi
  have hcard : A.card ≤ B.card := Finset.card_le_card (Finset.subset_insert _ _)
  exact ⟨i, (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by norm_num)).trans hi⟩

theorem main : H1 → H2 → type_of% @UnionClosed.union_closed := by
  intro h1 h2 n _ A _ hne huc
  by_cases hall : ∀ X ∈ A, X = ∅
  · have hA : A = ∅ := by
      by_contra hA0
      apply hne
      obtain ⟨X, hX⟩ := Finset.nonempty_iff_ne_empty.mpr hA0
      ext Y
      rw [Finset.mem_singleton]
      constructor
      · exact hall Y
      · rintro rfl
        rw [← hall X hX]
        exact hX
    subst hA
    obtain ⟨i⟩ := ‹Nonempty n›
    exact ⟨i, by simp⟩
  push Not at hall
  obtain ⟨X0, hX0, hX0ne⟩ := hall
  have hsub : ∀ X ∈ A, X ⊆ A.sup id := fun X hX => Finset.le_sup (f := id) hX
  obtain ⟨ι, hι⟩ : ∃ ι : Fin (A.sup id).card → n, ∀ a ∈ A.sup id, ∃ i, ι i = a :=
    ⟨fun i => ((A.sup id).equivFin.symm i).1, fun a ha => ⟨(A.sup id).equivFin ⟨a, ha⟩, by simp⟩⟩
  have hφ_union : ∀ X Y : Finset n,
      (Finset.univ.filter (fun i => ι i ∈ X ∪ Y)) =
        (Finset.univ.filter (fun i => ι i ∈ X)) ∪ (Finset.univ.filter (fun i => ι i ∈ Y)) := by
    intro X Y
    ext i
    simp
  have hφ_inj : Set.InjOn (fun X : Finset n => Finset.univ.filter (fun i => ι i ∈ X))
      (A : Set (Finset n)) := by
    intro X hX Y hY h
    rw [Finset.mem_coe] at hX hY
    have h' : ∀ i, ι i ∈ X ↔ ι i ∈ Y := by
      intro i
      have h2 := Finset.ext_iff.mp h i
      simpa using h2
    ext a
    constructor
    · intro ha
      obtain ⟨i, rfl⟩ := hι a (hsub X hX ha)
      exact (h' i).mp ha
    · intro ha
      obtain ⟨i, rfl⟩ := hι a (hsub Y hY ha)
      exact (h' i).mpr ha
  have huc' : UnionClosed.IsUnionClosed
      (A.image (fun X : Finset n => Finset.univ.filter (fun i => ι i ∈ X))) := by
    intro X' hX' Y' hY'
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hY'
    rw [← hφ_union]
    exact Finset.mem_image_of_mem _ (huc X hX Y hY)
  have hcard : (A.image (fun X : Finset n => Finset.univ.filter (fun i => ι i ∈ X))).card = A.card :=
    Finset.card_image_of_injOn hφ_inj
  have hfilt : ∀ i, ((A.image (fun X : Finset n => Finset.univ.filter (fun i => ι i ∈ X))).filter
      (fun X' => i ∈ X')).card = (A.filter (fun X => ι i ∈ X)).card := by
    intro i
    rw [Finset.filter_image]
    have hinj2 : Set.InjOn (fun X : Finset n => Finset.univ.filter (fun i => ι i ∈ X))
        ((A.filter (fun X => i ∈ Finset.univ.filter (fun i => ι i ∈ X)) : Finset (Finset n)) :
          Set (Finset n)) := by
      apply hφ_inj.mono
      intro X hX
      rw [Finset.mem_coe] at hX ⊢
      exact (Finset.mem_filter.mp hX).1
    rw [Finset.card_image_of_injOn hinj2]
    congr 1
    ext X
    simp
  have hX0' : Finset.univ.filter (fun i => ι i ∈ X0) ≠ (∅ : Finset (Fin (A.sup id).card)) := by
    obtain ⟨a, ha⟩ := hX0ne
    obtain ⟨i, rfl⟩ := hι a (hsub X0 hX0 ha)
    intro h
    have hi : i ∈ Finset.univ.filter (fun i => ι i ∈ X0) := by simp [ha]
    rw [h] at hi
    exact absurd hi (Finset.notMem_empty i)
  obtain ⟨i, hi⟩ := fin_case h1 h2 _ _ huc'
    ⟨_, Finset.mem_image_of_mem _ hX0, hX0'⟩
  refine ⟨ι i, ?_⟩
  rw [hcard, hfilt] at hi
  exact hi

end OMA.R_UnionClosed_union_closed_R3
