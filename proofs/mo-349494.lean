import OMAStatements.S_mo_349494

open OMA.S_mo_349494
open scoped BigOperators

namespace CellularProof

variable {R C : Type} [CommRing R] [PartialOrder C]

private lemma sectionTransfer_comp (L : LocalCoefficients R C) {t u s : C}
    (htu : t ≤ u) (hus : u ≤ s) (y : L.sections s) :
    sectionTransfer L u t (sectionTransfer L s u y) = sectionTransfer L s t y := by
  simp only [sectionTransfer, dif_pos htu, dif_pos hus, dif_pos (htu.trans hus),
    LinearEquiv.coe_coe]
  rw [← L.restriction_trans htu hus, LinearEquiv.symm_trans_apply]

private lemma pointTransfer_eq_eval (L : LocalCoefficients R C) (P : PointFibers L)
    (p : ∀ c, P.points c) (s t : C) (y : L.sections s) :
    P.eval t (p t) (sectionTransfer L s t y) =
      pointTransfer P p s t (P.eval s (p s) y) := by
  by_cases h : t ≤ s
  · simp [sectionTransfer, pointTransfer, h, closedEval, L.restriction_refl]
  · simp [sectionTransfer, pointTransfer, h]

private lemma lineBoundary_const_iff (f : ℤ → R) :
    (∀ i, lineBoundary f i = 0) ↔ ∃ a : R, ∀ i, f i = a := by
  constructor
  · intro h
    refine ⟨f 0, fun i => ?_⟩
    have step : ∀ k : ℤ, f (k - 1) = f k := fun k => sub_eq_zero.mp (h k)
    induction i using Int.induction_on with
    | zero => rfl
    | succ n ih =>
      rw [← ih]
      simpa using (step (n + 1)).symm
    | pred n ih => exact (step (-↑n)).trans ih
  · rintro ⟨a, ha⟩ i
    simp [lineBoundary, ha]

private lemma lineBoundary_finite_eq_zero (f : ℤ → R)
    (hfin : (Function.support f).Finite) (hbound : ∀ i, lineBoundary f i = 0) :
    f = 0 := by
  obtain ⟨a, ha⟩ := (lineBoundary_const_iff f).mp hbound
  by_cases ha0 : a = 0
  · funext i
    exact (ha i).trans ha0
  · have hsupp : Function.support f = Set.univ := by
      ext i
      simp [Function.mem_support, ha i, ha0]
    rw [hsupp] at hfin
    exact (Set.infinite_univ hfin).elim

end CellularProof

open CellularProof

theorem OMA.solution : type_of% @OMA.S_mo_349494.main := by
  intro R C _ _ _ _ K L
  refine ⟨?_, ?_, lineBoundary_const_iff, lineBoundary_finite_eq_zero⟩
  · intro n
    ext x t
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply,
      sectionBoundary, cellularBoundary, LinearMap.pi_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, map_sum, map_zsmul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hterm : ∀ u : Cells K.dim (n + 1),
        (K.sign n u t * K.sign (n + 1) s u) •
          sectionTransfer L u.val t.val (sectionTransfer L s.val u.val (x s)) =
        (K.sign n u t * K.sign (n + 1) s u) • sectionTransfer L s.val t.val (x s) := by
      intro u
      by_cases htu : t.val ≤ u.val
      · by_cases hus : u.val ≤ s.val
        · rw [sectionTransfer_comp L htu hus]
        · simp [K.nonface (n + 1) s u hus]
      · simp [K.nonface n u t htu]
    simp_rw [hterm]
    rw [← Finset.sum_smul, K.cancellation n s t, zero_smul]
  · intro P p n
    ext x t
    change P.eval t.val (p t.val) (sectionBoundary K L n x t) =
      pointBoundary K P p n (fun s => P.eval s.val (p s.val) (x s)) t
    simp only [sectionBoundary, pointBoundary, cellularBoundary, LinearMap.pi_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      map_sum, map_zsmul, pointTransfer_eq_eval]
