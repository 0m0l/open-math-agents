import OMAStatements.S_mo_444176

open OMA.S_mo_444176
open scoped OMA.S_mo_444176
open AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace OMA.P_mo_444176

lemma gen {n : ℕ} (w : Fin (n+1) → ℕ) :
    Algebra.adjoin (weightedGrading w 0) (Set.range (coordinate (n := n))) = ⊤ := by
  rw [← top_le_iff]
  intro p hp
  clear hp
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact (Algebra.adjoin (weightedGrading w 0) (Set.range (coordinate (n := n)))).algebraMap_mem
      ⟨MvPolynomial.C c, MvPolynomial.isWeightedHomogeneous_C w c⟩
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

lemma constants {n : ℕ} (w : Fin (n+1) → ℕ) (pos : ∀ i, 0 < w i)
    (p : weightedGrading w 0) :
    ∃ c : ℂ, (p : MvPolynomial (Fin (n+1)) ℂ) = MvPolynomial.C c := by
  classical
  refine ⟨MvPolynomial.coeff 0 p.val, ?_⟩
  ext m
  by_cases hm : m = 0
  · subst m
    simp
  · rw [MvPolynomial.coeff_C_of_ne_zero hm]
    by_contra hc
    have h := p.property hc
    have hz := (MvPolynomial.weightedDegree_eq_zero_iff
      (MvPolynomial.nonTorsionWeight_of (fun i ↦ (pos i).ne'))).mp h
    exact hm (Finsupp.ext fun i ↦ hz i)

lemma genChart {n : ℕ} (w : Fin (n+1) → ℕ) (pos : ∀ i, 0 < w i)
    (i : Fin (n+1)) :
    Subring.closure (Set.range (chartConstant w i) ∪ monomialFractions w i) = ⊤ := by
  have h : Algebra.adjoin (weightedGrading w 0) (monomialFractions w i) = ⊤ :=
    Away.adjoin_mk_prod_pow_eq_top (coordinate_degree w i) (Fin (n+1))
      coordinate (gen w) w (coordinate_degree w)
  have hr : Set.range (chartConstant w i) =
      Set.range (algebraMap (weightedGrading w 0) (Away (weightedGrading w) (coordinate i))) := by
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨⟨MvPolynomial.C c, MvPolynomial.isWeightedHomogeneous_C w c⟩, rfl⟩
    · rintro ⟨p, rfl⟩
      obtain ⟨c, hc⟩ := constants w pos p
      refine ⟨c, ?_⟩
      unfold chartConstant
      congr 1
      exact Subtype.ext hc.symm
  rw [hr, ← Algebra.adjoin_eq_ring_closure, h]
  rfl

lemma surjChart {n : ℕ} (w : Fin (n+1) → ℕ) (pos : ∀ i, 0 < w i)
    {Z : Scheme} (ψ : Z ⟶ weightedProjective w) (i : Fin (n+1)) :
    Function.Surjective ((ψ ∣_ coordinateOpen w i).appTop) ↔
      Subring.closure (chartPullback w i (pos i) ψ ''
        (Set.range (chartConstant w i) ∪ monomialFractions w i)) = ⊤ := by
  rw [← RingHom.map_closure, genChart w pos]
  have hm : (⊤ : Subring (Away (weightedGrading w) (coordinate i))).map
      (chartPullback w i (pos i) ψ) = (chartPullback w i (pos i) ψ).range := by
    ext x
    simp [Subring.mem_map, RingHom.mem_range]
  rw [hm, RingHom.range_eq_top]
  let e := (Proj.basicOpenIsoAway (weightedGrading w) (coordinate i)
      (coordinate_degree w i) (pos i)).trans (coordinateOpen w i).topIso.symm
  have he : Function.Surjective e.hom := e.commRingCatIsoToRingEquiv.surjective
  change Function.Surjective ((ψ ∣_ coordinateOpen w i).appTop) ↔
    Function.Surjective (fun x => (ψ ∣_ coordinateOpen w i).appTop (e.hom x))
  constructor
  · intro h
    exact h.comp he
  · intro h y
    obtain ⟨x, hx⟩ := h y
    exact ⟨e.hom x, hx⟩

end OMA.P_mo_444176

open OMA.P_mo_444176

theorem OMA.solution : type_of% @OMA.S_mo_444176.main := by
  intro n w pos Z ψ
  let U : Fin (n+1) → (weightedProjective w).affineOpens :=
    fun i => ⟨coordinateOpen w i, Proj.isAffineOpen_basicOpen (weightedGrading w)
      (coordinate i) (coordinate_degree w i) (pos i)⟩
  have hc : ⨆ i, (U i : (weightedProjective w).Opens) = ⊤ :=
    Proj.iSup_basicOpen_eq_top' (weightedGrading w) coordinate
      (fun i => ⟨w i, coordinate_degree w i⟩) (gen w)
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion)
    (fun i => (U i : (weightedProjective w).Opens)) hc]
  apply forall_congr'
  intro i
  change IsClosedImmersion (ψ ∣_ coordinateOpen w i) ↔ _
  rw [← surjChart w pos ψ i]
  haveI : IsAffine (coordinateOpen w i).toScheme :=
    (U i).property
  constructor
  · intro h
    exact IsClosedImmersion.isAffine_surjective_of_isAffine _
  · rintro ⟨ha, hs⟩
    exact IsClosedImmersion.of_surjective_of_isAffine _ hs
