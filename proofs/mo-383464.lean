import OMAStatements.S_mo_383464

open Polynomial Set UniformSpace

namespace OMA.X_mo_383464

private theorem dense_algebraic_extension {K L A B : Type*}
    [Field K] [NormedField L] [Field A] [NormedField B] [Algebra K L] [Algebra K A]
    [Algebra K B] [Algebra L B] [Algebra A B] [IsScalarTower K L B] [IsScalarTower K A B]
    [IsAlgClosed A] [Algebra.IsIntegral L B]
    (hKL : DenseRange (algebraMap K L)) (hLB : Isometry (algebraMap L B)) :
    DenseRange (algebraMap A B) := by
  intro b
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  let f := minpoly L b
  have hint : IsIntegral L b := Algebra.IsIntegral.isIntegral b
  have hfm : f.Monic := minpoly.monic hint
  have hd : 0 < f.natDegree := minpoly.natDegree_pos hint
  let r := max ‖b‖ (1 : ℝ)
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let d : ℝ := f.natDegree
  have hd' : 0 < d := by
    change (0 : ℝ) < (f.natDegree : ℝ)
    exact_mod_cast hd
  let ε : ℝ := (δ / r) ^ f.natDegree / (d + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨g, hgm, hdeg, hclose⟩ :=
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hKL hfm hε
  let fB := f.map (algebraMap L B)
  let gA := g.map (algebraMap K A)
  let gB := gA.map (algebraMap A B)
  have hcompat : gB = (g.map (algebraMap K L)).map (algebraMap L B) := by
    simp only [gB, gA, Polynomial.map_map, ← IsScalarTower.algebraMap_eq K A B,
      ← IsScalarTower.algebraMap_eq K L B]
  have hroots : gA.Splits := IsAlgClosed.splits _
  have hb : fB.eval b = 0 := by
    change (f.map (algebraMap L B)).eval b = 0
    rw [eval_map_algebraMap]
    exact minpoly.aeval L b
  have hnorm (x : L) : ‖algebraMap L B x‖ = ‖x‖ := by
    simpa only [dist_zero_right, map_zero] using hLB.dist_eq x 0
  have hcloseB (i : ℕ) : ‖gB.coeff i - fB.coeff i‖ < ε := by
    rw [hcompat]
    simp only [fB, Polynomial.coeff_map, ← map_sub]
    rw [hnorm]
    simpa only [Polynomial.coeff_map] using hclose i
  have hdegB : gB.natDegree = fB.natDegree := by simp [gB, gA, fB, hdeg]
  have hgmB : gB.Monic := (hgm.map _).map _
  obtain ⟨z, hz, hzclose⟩ := exists_roots_norm_sub_lt_of_norm_coeff_sub_lt hε
    hb (hfm.map _) hgmB hdegB hcloseB (hroots.map _)
  have he : (((fB.natDegree : ℝ) + 1) * ε) ^ (fB.natDegree : ℝ)⁻¹ * max ‖b‖ 1 = δ := by
    simp only [fB, Polynomial.natDegree_map]
    change ((d + 1) * ε) ^ d⁻¹ * r = δ
    dsimp only [ε]
    rw [mul_div_cancel₀ _ (show d + 1 ≠ 0 by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (div_pos hδ hr).le]
    change (δ / r) ^ (d * d⁻¹) * r = δ
    rw [mul_inv_cancel₀ hd'.ne', Real.rpow_one, div_mul_cancel₀ _ hr.ne']
  rw [he] at hzclose
  have hz' : z ∈ (gA.roots.map (algebraMap A B)) := by
    rw [← hroots.roots_map (algebraMap A B)]
    exact hz
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hz'
  exact ⟨_, Set.mem_range_self a, by simpa only [dist_eq_norm] using hzclose⟩

end OMA.X_mo_383464

open OMA.X_mo_383464

theorem OMA.solution : type_of% @OMA.S_mo_383464.main := by
  constructor
  · intro K L B _ _ _ _ _ _ _ _ _ _ hKL hLB
    have hd : DenseRange (algebraMap K B) := dense_algebraic_extension (A := K) hKL hLB
    have hsub : range (algebraMap K B) ⊆ range (algebraMap L B) := by
      rintro _ ⟨k, rfl⟩
      exact ⟨algebraMap K L k, IsScalarTower.algebraMap_apply K L B k |>.symm⟩
    have hd' : DenseRange (algebraMap L B) := Dense.mono hsub hd
    have hs : Function.Surjective (algebraMap L B) := Set.range_eq_univ.mp (by
      rw [← hLB.isClosedEmbedding.isClosed_range.closure_eq]
      exact hd'.closure_eq)
    apply IsAlgClosed.of_exists_root
    intro f hfm hfi
    letI : IsAlgClosed B := IsAlgClosure.isAlgClosed L
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (f.map (algebraMap L B)) (by
      rw [Polynomial.degree_map]
      exact (degree_pos_of_irreducible hfi).ne')
    obtain ⟨x, rfl⟩ := hs b
    use x
    apply (algebraMap L B).injective
    simpa [Polynomial.IsRoot, eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval] using hb
  · intro K L A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hKL _ hLB hAB
    letI : IsAlgClosed A := IsAlgClosure.isAlgClosed K
    have hd : DenseRange (algebraMap A B) := dense_algebraic_extension hKL hLB
    refine ⟨hd, ?_⟩
    let f := hAB.mapRingHom
    have hi : Isometry f := hAB.isometry_mapRingHom
    have hd' : DenseRange (fun a : A => (algebraMap A B a : Completion B)) :=
      Completion.denseRange_coe.comp hd (Completion.continuous_coe B)
    have hdf : DenseRange f := Dense.mono (by
      rintro _ ⟨a, rfl⟩
      exact ⟨(a : Completion A), hAB.mapRingHom_coe a⟩) hd'
    have hs : Function.Surjective f := Set.range_eq_univ.mp (by
      rw [← hi.isClosedEmbedding.isClosed_range.closure_eq]
      exact hdf.closure_eq)
    exact ⟨RingEquiv.ofBijective f ⟨hi.injective, hs⟩, hi, hAB.mapRingHom_coe⟩
