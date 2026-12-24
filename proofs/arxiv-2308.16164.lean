import OMAStatements.S_arxiv_2308_16164
import Mathlib

open OMA.S_arxiv_2308_16164

private lemma twoPieceFilt_antitone (V₁ V₂ : Type) [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] (n : ℤ) {p q : ℤ} (hpq : p ≤ q) :
    twoPieceFilt V₁ V₂ n q ≤ twoPieceFilt V₁ V₂ n p := by
  unfold twoPieceFilt
  split_ifs <;> first | exact le_refl _ | exact le_top | exact bot_le | omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_16164.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro 𝔤 _ _ _ F0 Fm1 hle
    dsimp only
    have hq0 := Submodule.finrank_quotient_add_finrank F0
    have hqm1 := Submodule.finrank_quotient_add_finrank Fm1
    have hqc := Submodule.finrank_quotient_add_finrank (F0.comap Fm1.subtype)
    have hcomap : Module.finrank ℂ (F0.comap Fm1.subtype) = Module.finrank ℂ F0 := by
      let e : (F0.comap Fm1.subtype) ≃ₗ[ℂ] F0 :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun y => ⟨⟨y.1, hle y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.finrank_eq
    have h1 : Module.finrank ℂ (𝔤 ⧸ F0) = Module.finrank ℂ 𝔤 - Module.finrank ℂ F0 := by omega
    have h2 : Module.finrank ℂ (Fm1 ⧸ F0.comap Fm1.subtype) =
        Module.finrank ℂ Fm1 - Module.finrank ℂ F0 := by omega
    have h3 : Module.finrank ℂ (𝔤 ⧸ Fm1) = Module.finrank ℂ 𝔤 - Module.finrank ℂ Fm1 := by omega
    have hF0_le : Module.finrank ℂ F0 ≤ Module.finrank ℂ Fm1 := Submodule.finrank_mono hle
    have hFm1_le : Module.finrank ℂ Fm1 ≤ Module.finrank ℂ 𝔤 := Submodule.finrank_le Fm1
    have h4 : Module.finrank ℂ (𝔤 ⧸ F0) =
        Module.finrank ℂ (Fm1 ⧸ F0.comap Fm1.subtype) + Module.finrank ℂ (𝔤 ⧸ Fm1) := by omega
    have h5 : Module.finrank ℂ (𝔤 ⧸ Fm1) = 0 ↔ Fm1 = ⊤ := by
      constructor
      · intro hz; exact Submodule.eq_top_of_finrank_eq (by omega)
      · intro ht; subst ht; rw [finrank_top] at hqm1; omega
    have h6 : Module.finrank ℂ (Fm1 ⧸ F0.comap Fm1.subtype) = 0 ↔ Fm1 = F0 := by
      constructor
      · intro hz; exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
      · intro heq; subst heq; omega
    refine ⟨h1, h2, h3, h4, h5, h6, fun _ _ hf hk => by omega, fun _ _ h0 hf hk => h5.mp (by omega)⟩
  · intro V₁ V₂ _ _ _ _ _ _
    have htop : endFilt V₁ V₂ 1 (-1) = ⊤ := by
      ext T
      simp only [Submodule.mem_top, iff_true]
      intro p v hv
      unfold twoPieceFilt at hv ⊢
      by_cases hp0 : p ≤ 0
      · simp only [if_pos (by omega : p + -1 ≤ 0)]; trivial
      · by_cases hp1 : p ≤ 1
        · simp only [if_pos (by omega : p + -1 ≤ 0)]; trivial
        · simp only [if_neg hp0, if_neg hp1, Submodule.mem_bot] at hv
          subst hv; simp
    refine ⟨htop, ?_⟩
    rw [htop]
    have hq := Submodule.finrank_quotient_add_finrank (⊤ : Submodule ℂ (Module.End ℂ (V₁ × V₂)))
    rw [finrank_top] at hq
    omega
  · intro V₁ V₂ _ _ _ _ _ _ n Fm1 F0 hn hFm1 hF0
    have heq : Fm1 = F0 := by
      rw [hFm1, hF0]
      apply le_antisymm
      · intro T hT p v hv
        by_cases hp0 : p ≤ 0
        · unfold twoPieceFilt; rw [if_pos (by omega : p + 0 ≤ 0)]; trivial
        · by_cases hpn : p ≤ n
          · have hsub : T v ∈ twoPieceFilt V₁ V₂ n (n + -1) := by
              have hv' : v ∈ twoPieceFilt V₁ V₂ n n := by
                unfold twoPieceFilt at hv ⊢
                simp only [if_neg hp0, if_pos hpn] at hv
                simp only [if_neg (by omega : ¬ n ≤ 0), if_pos (le_refl n)]
                exact hv
              exact hT n v hv'
            unfold twoPieceFilt at hsub ⊢
            simp only [if_neg (by omega : ¬ n + -1 ≤ 0), if_pos (by omega : n + -1 ≤ n)] at hsub
            simp only [if_neg (by omega : ¬ p + 0 ≤ 0), if_pos (by omega : p + 0 ≤ n)]
            exact hsub
          · unfold twoPieceFilt at hv
            simp only [if_neg hp0, if_neg hpn, Submodule.mem_bot] at hv
            subst hv; simp
      · intro T hT p v hv
        exact twoPieceFilt_antitone V₁ V₂ n (by omega : p + -1 ≤ p + 0) (hT p v hv)
    have hcomap_top : F0.comap Fm1.subtype = ⊤ := by
      ext ⟨T, hT⟩
      simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_top, iff_true]
      exact (le_of_eq heq) hT
    refine ⟨heq, hcomap_top, ?_, by rw [heq]⟩
    intro Q _ _ π hsurj hker
    have hker_top : LinearMap.ker π = ⊤ := hker.trans hcomap_top
    have : Subsingleton Q := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨x, rfl⟩ := hsurj a
      obtain ⟨y, rfl⟩ := hsurj b
      have hx : π x = 0 := LinearMap.mem_ker.mp (hker_top.symm ▸ Submodule.mem_top)
      have hy : π y = 0 := LinearMap.mem_ker.mp (hker_top.symm ▸ Submodule.mem_top)
      rw [hx, hy]
    exact Module.finrank_zero_of_subsingleton
