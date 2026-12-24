import OMAReductions.R_arxiv_2503_10504_R3
import Mathlib

-- Credit: @chaselario

theorem OMA.solution : OMA.R_arxiv_2503_10504_R3.H1 := by
  intro I _ W k u₀ P S R hdim hAffine hBinary hLocal
  classical
  let eval : I → Module.Dual ℚ W := fun i =>
    { toFun := fun w => w.val i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  obtain ⟨J, a, ha, hspan, hlin⟩ := exists_linearIndependent' ℚ eval
  letI : Finite J := Finite.of_injective a ha
  letI : Fintype J := Fintype.ofFinite J
  have hdimJ : Fintype.card J ≤ Module.finrank ℚ W := by
    simpa only [Subspace.dual_finrank_eq] using hlin.fintype_card_le_finrank

  let U := {u : I → ℚ // P u}
  let encode : U → J → Bool := fun u j => decide (u.val (a j) = 1)
  have hInj : Function.Injective encode := by
    intro u u' h
    apply Subtype.ext
    have hdiff : u.val - u'.val ∈ W := by
      have hs := W.sub_mem (hAffine u.val u.property) (hAffine u'.val u'.property)
      convert hs using 1 <;> abel
    let w : W := ⟨u.val - u'.val, hdiff⟩
    let test : Module.Dual ℚ (Module.Dual ℚ W) :=
      { toFun := fun f => f w
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have hap : ∀ j, u.val (a j) = u'.val (a j) := by
      intro j
      have hb := congrFun h j
      change decide (u.val (a j) = 1) = decide (u'.val (a j) = 1) at hb
      rcases hBinary u.val u.property (a j) with hu | hu
      · rcases hBinary u'.val u'.property (a j) with hv | hv
        · exact hu.trans hv.symm
        · norm_num [hu, hv] at hb
      · rcases hBinary u'.val u'.property (a j) with hv | hv
        · norm_num [hu, hv] at hb
        · exact hu.trans hv.symm
    have hker : Submodule.span ℚ (Set.range (eval ∘ a)) ≤ LinearMap.ker test := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      apply LinearMap.mem_ker.mpr
      change u.val (a j) - u'.val (a j) = 0
      exact sub_eq_zero.mpr (hap j)
    funext i
    have hi : eval i ∈ Submodule.span ℚ (Set.range (eval ∘ a)) := by
      rw [hspan]
      exact Submodule.subset_span ⟨i, rfl⟩
    have hz := LinearMap.mem_ker.mp (hker hi)
    change u.val i - u'.val i = 0 at hz
    exact sub_eq_zero.mp hz
  letI : Finite U := Finite.of_injective encode hInj
  letI : Fintype U := Fintype.ofFinite U
  have hcard : Fintype.card U ≤ 2 ^ k := calc
    Fintype.card U ≤ Fintype.card (J → Bool) := Fintype.card_le_of_injective encode hInj
    _ = 2 ^ Fintype.card J := by simp [Fintype.card_fun]
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num : 0 < 2) (hdimJ.trans hdim)

  have hGood : ∃ u, P u ∧ ∀ i ∈ R, u i = 0 → ∃ v ∈ S u, v i ≠ 0 := by
    by_contra hnone
    have hBad : ∀ u : U, ∃ i ∈ R, u.val i = 0 ∧ ¬ (∃ v ∈ S u.val, v i ≠ 0) := by
      intro u
      by_contra hnoBad
      apply hnone
      refine ⟨u.val, u.property, ?_⟩
      intro i hi hz
      by_contra hnoV
      exact hnoBad ⟨i, hi, hz, hnoV⟩
    choose bad hbadR hbadZero hbadNo using hBad
    let T : Finset I := Finset.univ.image bad
    have hsub : T ⊆ R := by
      intro i hi
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
      exact hbadR u
    have hT : T.card ≤ 2 ^ k := calc
      T.card ≤ (Finset.univ : Finset U).card := Finset.card_image_le
      _ = Fintype.card U := Finset.card_univ
      _ ≤ 2 ^ k := hcard
    obtain ⟨u, hu, hTest⟩ := hLocal T hsub hT
    let x : U := ⟨u, hu⟩
    have hbT : bad x ∈ T := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    exact hbadNo x (hTest (bad x) hbT (hbadZero x))

  obtain ⟨u, hu, hgood⟩ := hGood
  let T := R.filter (fun i => u i = 0)
  let ev : (↥T) → Module.Dual ℚ (I → ℚ) := fun i =>
    { toFun := fun v => v i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hav : ∀ i : ↥T, ∃ v ∈ S u, ev i v ≠ 0 := by
    intro i
    obtain ⟨hi, hz⟩ := Finset.mem_filter.mp i.property
    exact hgood i.val hi hz
  obtain ⟨v, hv, h⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists (S u) ev hav
  refine ⟨u, hu, v, hv, ?_⟩
  intro i hi hz
  exact h ⟨i, Finset.mem_filter.mpr ⟨hi, hz⟩⟩
