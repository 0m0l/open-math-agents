import OMAStatements.S_mo_300205

open OMA.S_mo_300205

namespace OMA.P_mo_300205

open Set Submodule LinearMap Module
open scoped BigOperators

noncomputable def tests {d k : ℕ} (x : ⋀[ℂ]^k (ComplexCharacterSpace d)) :
    Submodule ℂ (Module.Dual ℂ (ComplexCharacterSpace d)) := by
  classical
  exact ⨅ (f : Fin k → Module.Dual ℂ (ComplexCharacterSpace d)) (j : Fin k),
    LinearMap.ker ((Module.Dual.eval ℂ _ x).comp
      ((exteriorPower.alternatingMapToDual ℂ (ComplexCharacterSpace d) k).toMultilinearMap.toLinearMap f j))

lemma test_mem {d k : ℕ} {x : ⋀[ℂ]^k (ComplexCharacterSpace d)}
    {l : Module.Dual ℂ (ComplexCharacterSpace d)} :
    l ∈ tests x ↔ ∀ f j, exteriorPower.alternatingMapToDual ℂ _ k (Function.update f j l) x = 0 := by
  classical
  simp [tests, Submodule.mem_iInf, LinearMap.mem_ker, MultilinearMap.toLinearMap]

lemma wedge_test {d k : ℕ} {ι : Type*} (L : ι → Module.Dual ℂ (ComplexCharacterSpace d))
    (x : ⋀[ℂ]^k (ComplexCharacterSpace d)) :
    x ∈ (exteriorPower.map k (⨅ i, LinearMap.ker (L i)).subtype).range ↔
      ∀ i, L i ∈ tests x := by
  classical
  let U := ⨅ i, LinearMap.ker (L i)
  change x ∈ (exteriorPower.map k U.subtype).range ↔ _
  constructor
  · rintro ⟨y, rfl⟩ i
    rw [test_mem]
    intro f j
    have he : (exteriorPower.alternatingMapToDual ℂ _ k (Function.update f j (L i))).comp
        (exteriorPower.map k U.subtype) = 0 := by
      apply exteriorPower.linearMap_ext
      ext a
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
        exteriorPower.alternatingMapToDual_apply_ιMulti, LinearMap.zero_apply]
      apply Matrix.det_eq_zero_of_column_eq_zero j
      intro t
      simp only [Matrix.of_apply, Function.update_self, Function.comp_apply]
      exact ((Submodule.mem_iInf _).mp (a t).property i)
    exact LinearMap.congr_fun he y
  · intro h
    have hspan : span ℂ (range L) ≤ tests x := span_le.mpr (Set.range_subset_iff.mpr h)
    let c := Module.Free.chooseBasis ℂ U
    let v := U.subtype ∘ c
    have hv : LinearIndependent ℂ v := c.linearIndependent.map' U.subtype U.ker_subtype
    let b := Module.Basis.extend hv.linearIndepOn_id
    letI : LinearOrder ↥(hv.linearIndepOn_id.extend (Set.subset_univ _)) := linearOrderOfSTO WellOrderingRel
    have hb : range v ⊆ range b := by
      rw [Module.Basis.range_extend]
      exact hv.linearIndepOn_id.subset_extend _
    have hs : span ℂ (range v) = U := by
      rw [Set.range_comp, ← Submodule.map_span, c.span_eq, Submodule.map_top, Submodule.range_subtype]
    have hz (i : _) (hi : b i ∉ U) : b.coord i ∈ tests x := by
      apply hspan (FiniteDimensional.mem_span_of_iInf_ker_le_ker ?_)
      change U ≤ LinearMap.ker (b.coord i)
      refine hs.symm.le.trans ?_
      rw [span_le]
      rintro _ ⟨t, rfl⟩
      obtain ⟨j, hj⟩ := hb (mem_range_self t)
      change v t ∈ (b.coord i).ker
      rw [← hj, LinearMap.mem_ker, Module.Basis.coord_apply, Module.Basis.repr_self]
      apply Finsupp.single_eq_of_ne
      intro e
      subst j
      exact hi (by rw [hj]; exact (c t).property)
    let B := b.exteriorPower k
    apply (span_le.mpr ?_) (B.mem_span_repr_support x)
    rintro _ ⟨s, hsupp, rfl⟩
    have hgood (j : Fin k) : b (Set.powersetCard.ofFinEmbEquiv.symm s j) ∈ U := by
      by_contra hn
      let f := b.coord ∘ Set.powersetCard.ofFinEmbEquiv.symm s
      have ht := (test_mem.mp (hz _ hn)) f j
      change exteriorPower.alternatingMapToDual ℂ _ k (Function.update f j (f j)) x = 0 at ht
      rw [Function.update_eq_self] at ht
      have hh : B.repr x s = 0 := by
        rw [exteriorPower.basis_repr_apply]
        simpa [exteriorPower.ιMultiDual, exteriorPower.ιMulti_family, exteriorPower.pairingDual, f] using ht
      exact (Finsupp.mem_support_iff.mp hsupp) hh
    refine ⟨exteriorPower.ιMulti ℂ k (fun j => ⟨_, hgood j⟩), ?_⟩
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.basis_apply]
    rfl

lemma weight_test {d k : ℕ} (A : Set (LatticePoint d)) (m : Character d)
    (x : ⋀[ℂ]^k (ComplexCharacterSpace d)) (hx : x ≠ 0) :
    x ∈ differentialWeight A k m ↔
      (∀ v ∈ A, 0 ≤ pairing m v) ∧ ∀ v ∈ A, pairing m v = 0 → rayEvaluation v ∈ tests x := by
  classical
  unfold differentialWeight
  split_ifs with h
  · rw [zeroWeightAnnihilator, wedge_test]
    simp [h] <;> intro _ <;> exact h
  · simp [h, hx]

lemma lift_combo {d : ℕ} {A : Set (LatticePoint d)} {v : LatticePoint d}
    (hv : realPoint v ∈ latticeHull A) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (z : ι → LatticePoint d),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, z i ∈ A) ∧
      ∀ j, (heightOne v j : ℝ) = ∑ i, w i * (heightOne (z i) j : ℝ) := by
  classical
  obtain ⟨ι, hi, w, r, hw, hw1, hr, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hv
  let z : ι → LatticePoint d := fun i => Classical.choose (hr i)
  have hz (i : ι) : z i ∈ A ∧ realPoint (z i) = r i := Classical.choose_spec (hr i)
  refine ⟨ι, hi, w, z, hw, hw1, fun i => (hz i).1, ?_⟩
  intro j
  refine Fin.cases ?_ (fun t => ?_) j
  · simpa [heightOne] using hw1.symm
  · have he := congrFun hsum t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
    simpa [heightOne, realPoint, ← funext (fun i => (hz i).2)] using he.symm

lemma transfer {d : ℕ} {A : Set (LatticePoint d)} {v : LatticePoint d}
    {m : Character d} (T : Submodule ℂ (Module.Dual ℂ (ComplexCharacterSpace d)))
    (hv : realPoint v ∈ latticeHull A) (hp : ∀ u ∈ A, 0 ≤ pairing m u)
    (ht : ∀ u ∈ A, pairing m u = 0 → rayEvaluation u ∈ T) :
    0 ≤ pairing m v ∧ (pairing m v = 0 → rayEvaluation v ∈ T) := by
  classical
  obtain ⟨ι, hi, w, z, hw, hw1, hz, hh⟩ := lift_combo hv
  have he : (pairing m v : ℝ) = ∑ i, w i * (pairing m (z i) : ℝ) := by
    simp only [pairing, Int.cast_sum, Int.cast_mul, hh, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    ext i
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hnon i : 0 ≤ w i * (pairing m (z i) : ℝ) :=
    mul_nonneg (hw i) (by exact_mod_cast hp _ (hz i))
  refine ⟨by exact_mod_cast (he ▸ Finset.sum_nonneg (fun i _ => hnon i) : 0 ≤ (pairing m v : ℝ)), ?_⟩
  intro hzero
  have hsum : ∑ i, w i * (pairing m (z i) : ℝ) = 0 := by simpa [hzero] using he.symm
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnon i).mp hsum
  have hr : rayEvaluation v = ∑ i, (w i : ℂ) • rayEvaluation (z i) := by
    apply LinearMap.ext
    intro a
    simp only [rayEvaluation, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    have hh' (j : Fin (d+1)) : (heightOne v j : ℂ) =
        ∑ i, (w i : ℂ) * (heightOne (z i) j : ℂ) := by exact_mod_cast congrArg Complex.ofReal (hh j)
    simp only [hh', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    ext i
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hr]
  apply Submodule.sum_mem
  intro i _
  rcases mul_eq_zero.mp (hterm i (Finset.mem_univ i)) with h | h
  · simp [h]
  · exact T.smul_mem _ (ht _ (hz i) (by exact_mod_cast h))

end OMA.P_mo_300205

open OMA.P_mo_300205

theorem OMA.solution : type_of% @OMA.S_mo_300205.main := by
  classical
  intro d k A _ _ cells h m
  ext x
  by_cases hx : x = 0
  · simp [hx]
  rw [pushforwardWeight, Submodule.mem_iInf, weight_test _ _ _ hx]
  simp_rw [weight_test _ _ _ hx]
  constructor
  · intro hc
    have hv (v : LatticePoint d) (hva : v ∈ A) :
        0 ≤ pairing m v ∧ (pairing m v = 0 → rayEvaluation v ∈ tests x) := by
      have hm : realPoint v ∈ latticeHull (↑A) := subset_convexHull ℝ _ ⟨v, hva, rfl⟩
      rw [← h.covers] at hm
      simp only [Set.mem_iUnion] at hm
      obtain ⟨s, hs, hv⟩ := hm
      exact transfer _ hv (hc ⟨s, hs⟩).1 (hc ⟨s, hs⟩).2
    exact ⟨fun v hv' => (hv v hv').1, fun v hv' => (hv v hv').2⟩
  · intro ha s
    have hv (v : LatticePoint d) (hvs : v ∈ Set.range s.val) :
        0 ≤ pairing m v ∧ (pairing m v = 0 → rayEvaluation v ∈ tests x) := by
      apply transfer _ _ ha.1 ha.2
      rw [← h.covers]
      exact Set.mem_iUnion.mpr ⟨s.val, Set.mem_iUnion.mpr
        ⟨s.property, subset_convexHull ℝ _ ⟨v, hvs, rfl⟩⟩⟩
    exact ⟨fun v hv' => (hv v hv').1, fun v hv' => (hv v hv').2⟩
