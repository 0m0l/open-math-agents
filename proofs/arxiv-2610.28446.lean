import OMAStatements.S_arxiv_2610_28446
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_28446.main := by
  classical
  intro ι reverse T hinv hfix hT
  set N := OMA.S_arxiv_2610_28446.orientationRelations reverse with hN
  have hmem : ∀ i, Finsupp.single i (1 : ℚ) + Finsupp.single (reverse i) 1 ∈ N := fun i =>
    Submodule.subset_span ⟨i, rfl⟩
  have hfix0 : ∀ i, reverse i = i → N.mkQ (Finsupp.single i 1) = 0 := by
    intro i hi
    have h := hmem i
    rw [hi] at h
    have h2 : Finsupp.single i (1 : ℚ) = (1 / 2 : ℚ) • (Finsupp.single i 1 + Finsupp.single i 1) := by
      rw [← two_smul ℚ (Finsupp.single i (1 : ℚ)), smul_smul]
      norm_num
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, h2]
    exact N.smul_mem _ h
  have hpair : ∀ i, N.mkQ (Finsupp.single i 1) = -N.mkQ (Finsupp.single (reverse i) 1) := by
    intro i
    rw [eq_neg_iff_add_eq_zero, ← map_add, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hmem i
  let g : ι → (T →₀ ℚ) := fun i =>
    if h : i ∈ T then Finsupp.single ⟨i, h⟩ 1
    else if h' : reverse i ∈ T then -Finsupp.single ⟨reverse i, h'⟩ 1 else 0
  let φ : (ι →₀ ℚ) →ₗ[ℚ] (T →₀ ℚ) := Finsupp.linearCombination ℚ g
  have hφi : ∀ i, φ (Finsupp.single i 1) = g i := by
    intro i
    simp [φ]
  have hker : N ≤ LinearMap.ker φ := by
    rw [hN, OMA.S_arxiv_2610_28446.orientationRelations, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, hφi, g]
    have hri : reverse (reverse i) = i := hinv i
    by_cases hi : i ∈ T
    · have hne : reverse i ≠ i := fun h => hfix i h hi
      have hr : reverse i ∉ T := (hT i hne).1 hi
      simp only [hi, hr, hri, dif_pos, dif_neg, not_false_eq_true]
      simp
    · by_cases hr : reverse i ∈ T
      · simp only [hi, hr, hri, dif_pos, dif_neg, not_false_eq_true]
        simp
      · have hfx : reverse i = i := by
          by_contra hne
          exact hi ((hT i hne).2 hr)
        simp only [hi, hr, hri, dif_neg, not_false_eq_true]
        simp
  let φbar : ((ι →₀ ℚ) ⧸ N) →ₗ[ℚ] (T →₀ ℚ) := N.liftQ φ hker
  let ψ : (T →₀ ℚ) →ₗ[ℚ] ((ι →₀ ℚ) ⧸ N) :=
    Finsupp.linearCombination ℚ (fun t : T => N.mkQ (Finsupp.single t.val 1))
  have h1 : φbar.comp ψ = LinearMap.id := by
    apply Finsupp.lhom_ext'
    intro t
    apply LinearMap.ext_ring
    simp [φbar, ψ, hφi, g, t.2]
  have h2 : ψ.comp φbar = LinearMap.id := by
    apply Submodule.linearMap_qext
    apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Submodule.mkQ_apply,
      LinearMap.id_apply]
    rw [show φbar (Submodule.Quotient.mk (Finsupp.single i 1)) = φ (Finsupp.single i 1) from
      rfl, hφi]
    simp only [g]
    by_cases hi : i ∈ T
    · simp [hi, ψ]
    · by_cases hr : reverse i ∈ T
      · simp only [hi, hr, dif_pos, dif_neg, not_false_eq_true, map_neg]
        simp only [ψ, Finsupp.linearCombination_single, one_smul]
        rw [show (Submodule.Quotient.mk (Finsupp.single i 1) : (ι →₀ ℚ) ⧸ N) =
          N.mkQ (Finsupp.single i 1) from rfl, hpair i]
      · have hfx : reverse i = i := by
          by_contra hne
          exact hi ((hT i hne).2 hr)
        simp only [hi, hr, dif_neg, not_false_eq_true, map_zero]
        exact (hfix0 i hfx).symm
  refine ⟨LinearEquiv.ofLinear φbar ψ h1 h2, fun t => ?_, hfix0⟩
  show φbar (N.mkQ (Finsupp.single t.val 1)) = _
  simp [φbar, hφi, g, t.2]
