import OMAStatements.S_arxiv_2203_13730
import Mathlib

open OMA.S_arxiv_2203_13730

lemma OMA.P2203.regular_single {G : Type} [Group G] [Fintype G] [DecidableEq G] (g h : G) :
    regular g (EuclideanSpace.single h (1 : ℂ)) = EuclideanSpace.single (g * h) 1 := by
  ext k
  simp only [regular, PiLp.single_apply]
  by_cases hk : k = g * h
  · subst hk; simp
  · have : g⁻¹ * k ≠ h := by
      intro e; apply hk; rw [← e]; group
    simp [hk, this]

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_13730.main := by
  intro G _ _ _ V _ _ _ ρ
  constructor
  · rintro ⟨v, hon, hsp⟩
    let b : OrthonormalBasis G ℂ V := OrthonormalBasis.mk hon (by rw [hsp])
    refine ⟨b.repr.symm, fun g f => ?_⟩
    have hb : ∀ i, b i = ρ i v := fun i => by simp [b]
    rw [← b.sum_repr_symm, ← b.sum_repr_symm, map_sum]
    simp only [map_smul, hb]
    have hmul : ∀ k, ρ g (ρ k v) = ρ (g * k) v := fun k => by rw [map_mul]; rfl
    simp only [hmul]
    refine (Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ (fun h => ?_))
    simp [regular]
  · rintro ⟨T, hT⟩
    refine ⟨T (EuclideanSpace.single 1 1), ?_⟩
    have hfam : (fun g => ρ g (T (EuclideanSpace.single 1 1))) =
        ⇑((EuclideanSpace.basisFun G ℂ).map T) := by
      funext g
      rw [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply, ← hT,
        OMA.P2203.regular_single, mul_one]
    rw [hfam]
    refine ⟨OrthonormalBasis.orthonormal _, ?_⟩
    rw [← OrthonormalBasis.coe_toBasis]
    exact Module.Basis.span_eq _
