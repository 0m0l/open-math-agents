import OMAStatements.S_arxiv_2103_06223
import Mathlib

open OMA.S_arxiv_2103_06223

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_06223.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R M ι _ _ _ N₁ N₂ W _ _ _ _ _ _ Q₁ Q₂ QW τ₁ τ₂ π₁ π₂ hcomm hsm₁ hinj₁ hsm₂ hinj₂
    have hker : ∀ (N : Type) [AddCommGroup N] [Module R N] (W' : Type) [AddCommGroup W'] [Module R W']
        (Q : Submodule R N) (Q' : Submodule R W') (τ : M →ₗ[R] N) (π : N →ₗ[R] W'),
        Q.map π = Q' ⊓ LinearMap.range π → Function.Injective π →
        Q.comap τ = Q'.comap (π.comp τ) := by
      intro N _ _ W' _ _ Q Q' τ π hsm hinj
      ext x
      simp only [Submodule.mem_comap, LinearMap.comp_apply]
      constructor
      · intro hx
        have hmem : π (τ x) ∈ Q.map π := ⟨τ x, hx, rfl⟩
        rw [hsm] at hmem
        exact hmem.1
      · intro hx
        have hmem : π (τ x) ∈ Q' ⊓ LinearMap.range π := ⟨hx, ⟨τ x, rfl⟩⟩
        rw [← hsm] at hmem
        obtain ⟨y, hyQ, hy⟩ := hmem
        have : y = τ x := hinj hy
        rwa [← this]
    have h1 : ∀ j, (Q₁ j).comap (τ₁ j) = (QW j).comap ((π₁ j).comp (τ₁ j)) := fun j =>
      hker _ _ _ _ _ _ (hsm₁ j) (hinj₁ j)
    have h2 : ∀ j, (Q₂ j).comap (τ₂ j) = (QW j).comap ((π₂ j).comp (τ₂ j)) := fun j =>
      hker _ _ _ _ _ _ (hsm₂ j) (hinj₂ j)
    refine ⟨?_, ?_⟩
    · refine iInf_congr fun j => ?_
      rw [h1 j, h2 j, hcomm j]
    · exact iInf_congr h1
  · intro i j d t s
    constructor <;> omega
  · intro R A Corr V _ _ _ _ _ A_deg dimX dimT w Φ i j a e act hmul he hdimT hw hact y hy
    obtain ⟨hy_deg, hy_sup⟩ := hy
    refine ⟨hmul e y he hy_deg, ?_⟩
    have hmem_map : e * y ∈ (⨆ (Θ : Corr) (_ : dimX - w Θ ≤ (i + dimX - dimT Θ) / 2),
        LinearMap.range (Φ Θ)).map (LinearMap.mulLeft R e) :=
      ⟨y, hy_sup, rfl⟩
    rw [Submodule.map_iSup] at hmem_map
    have hle : (⨆ (Θ : Corr), (⨆ (_ : dimX - w Θ ≤ (i + dimX - dimT Θ) / 2),
        LinearMap.range (Φ Θ)).map (LinearMap.mulLeft R e)) ≤
        ⨆ (Θ' : Corr) (_ : dimX - w Θ' ≤ (i + 2 * j + dimX - dimT Θ') / 2),
          LinearMap.range (Φ Θ') := by
      refine iSup_le fun Θ => ?_
      rw [Submodule.map_iSup]
      refine iSup_le fun hcond => ?_
      have hcond' : dimX - w (act Θ) ≤ (i + 2 * j + dimX - dimT (act Θ)) / 2 := by
        rw [hw Θ, hdimT Θ]; omega
      refine le_trans ?_ (le_iSup_of_le (act Θ) (le_iSup_of_le hcond' le_rfl))
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨x, (hact Θ x).symm⟩
    exact hle hmem_map
  · intro R M N E _ _ _ _ _ _ _ f P0 Ptilde E0
    let K : Submodule R ↥P0 := Ptilde.comap P0.subtype ⊓ LinearMap.ker (f.comp P0.subtype)
    let f' : M × E →ₗ[R] N := f.comp (LinearMap.fst R M E)
    let P0' : Submodule R (M × E) := P0.prod E0
    let K' : Submodule R ↥P0' := (Ptilde.prod E0).comap P0'.subtype ⊓ LinearMap.ker (f'.comp P0'.subtype)
    let proj : ↥P0' →ₗ[R] ↥P0 :=
      { toFun := fun p => ⟨p.1.1, p.2.1⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let incl : ↥P0 →ₗ[R] ↥P0' :=
      { toFun := fun p => ⟨(p.1, 0), ⟨p.2, E0.zero_mem⟩⟩
        map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (by simp))
        map_smul' := fun _ _ => Subtype.ext (Prod.ext rfl (by simp)) }
    have hproj_K : K' ≤ K.comap proj := by
      rintro p ⟨hp1, hp2⟩
      exact ⟨hp1.1, hp2⟩
    have hincl_K : K ≤ K'.comap incl := by
      rintro p ⟨hp1, hp2⟩
      exact ⟨⟨hp1, E0.zero_mem⟩, hp2⟩
    let toFun : (↥P0' ⧸ K') →ₗ[R] (↥P0 ⧸ K) := Submodule.mapQ K' K proj hproj_K
    let invFun : (↥P0 ⧸ K) →ₗ[R] (↥P0' ⧸ K') := Submodule.mapQ K K' incl hincl_K
    have hleft : ∀ x : ↥P0' ⧸ K', invFun (toFun x) = x := by
      intro x
      induction x using Submodule.Quotient.induction_on with
      | H p =>
        change Submodule.Quotient.mk (incl (proj p)) = Submodule.Quotient.mk p
        rw [Submodule.Quotient.eq]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · change (p.1.1 - p.1.1) ∈ Ptilde; simp
        · change (0 - p.1.2) ∈ E0; simpa using E0.neg_mem p.2.2
        · change f (p.1.1 - p.1.1) = 0; simp
    have hright : ∀ y : ↥P0 ⧸ K, toFun (invFun y) = y := by
      intro y
      induction y using Submodule.Quotient.induction_on with
      | H p =>
        change Submodule.Quotient.mk (proj (incl p)) = Submodule.Quotient.mk p
        rfl
    exact ⟨LinearEquiv.ofLinearMap toFun invFun
      (LinearMap.ext hright) (LinearMap.ext hleft)⟩
  · intro ι _ _ d c
    intro s
    constructor
    · intro k
      have hk : 2 * d k - c k ≤ s := Finset.le_sup' (fun k => 2 * d k - c k) (Finset.mem_univ k)
      omega
    · constructor
      · intro hs k
        have hk : 2 * d k - c k ≤ s := Finset.le_sup' (fun k => 2 * d k - c k) (Finset.mem_univ k)
        omega
      · intro hall
        exact Finset.sup'_le Finset.univ_nonempty _ fun k _ => by have := hall k; omega
