import OMAStatements.S_mo_220233
import Mathlib
-- Credit: @pankajarm

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_220233.main := by
  classical
  intro F k n _ _ _ _ _ _ ι G A hAG hcomm
  have hinj : Function.Injective (GeneralLinearGroup.map (n := n) ι) := by
    intro a b hab
    ext i j
    have := congrArg (fun z : GL n k => (z : Matrix n n k) i j) hab
    exact ι.injective (by simpa [GeneralLinearGroup.map] using this)
  set H : Subgroup (GL n k) := A.map (GeneralLinearGroup.map ι) with hH
  refine ⟨H, Subgroup.map_le_iff_le_comap.mpr hAG, ?_, Subgroup.comap_map_eq_self_of_injective hinj A, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (hcomm a ha b hb).map _
  · refine ⟨{P | ∀ y ∈ H, MvPolynomial.eval₂ ι
          (fun ij : n × n => (y : Matrix n n k) ij.1 ij.2) P = 0}, ?_⟩
    intro x
    constructor
    · intro hx P hP
      exact hP x hx
    · intro h
      by_contra hx
      have hc : ∀ a : GL n F, a ∈ A → ∃ ij : n × n,
          (x : Matrix n n k) ij.1 ij.2 ≠ ι ((a : Matrix n n F) ij.1 ij.2) := by
        intro a ha
        by_contra hne
        push Not at hne
        apply hx
        refine ⟨a, ha, ?_⟩
        ext i j
        simpa [GeneralLinearGroup.map] using (hne (i, j)).symm
      choose c hc using hc
      have hfin : (A : Set (GL n F)).Finite := Set.toFinite _
      let s := hfin.toFinset
      have hs : ∀ a ∈ s, a ∈ A := fun a ha => hfin.mem_toFinset.mp ha
      let P : MvPolynomial (n × n) F := ∏ a ∈ s.attach,
        (MvPolynomial.X (c a.1 (hs a.1 a.2)) -
          MvPolynomial.C ((a.1 : Matrix n n F) (c a.1 (hs a.1 a.2)).1 (c a.1 (hs a.1 a.2)).2))
      have hP : P ∈ {P : MvPolynomial (n × n) F | ∀ y ∈ H, MvPolynomial.eval₂ ι
          (fun ij : n × n => (y : Matrix n n k) ij.1 ij.2) P = 0} := by
        rintro _ ⟨a, ha, rfl⟩
        simp only [P, MvPolynomial.eval₂_prod]
        apply Finset.prod_eq_zero (i := ⟨a, hfin.mem_toFinset.mpr ha⟩) (Finset.mem_attach _ _)
        simp [GeneralLinearGroup.map]
      have := h P hP
      simp only [P, MvPolynomial.eval₂_prod] at this
      rw [Finset.prod_eq_zero_iff] at this
      obtain ⟨a, _, ha⟩ := this
      apply hc a.1 (hs a.1 a.2)
      simpa [sub_eq_zero] using ha
