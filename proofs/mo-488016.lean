import OMAStatements.S_mo_488016
import Mathlib

namespace OMA_H_O
open MeasureTheory OMA.S_mo_488016
open scoped InnerProductSpace lp ComplexConjugate

lemma coreBasis (T : OneBody) (hT : IsSelfAdjoint T) :
    ∃ (J : Type) (_ : DecidableEq J) (b : HilbertBasis J ℂ H) (hb : ∀ i, b i ∈ T.domain),
      (Submodule.span ℂ (Set.range fun j => ((b j, T ⟨b j, hb j⟩) : H × H))).topologicalClosure
        = T.graph := by
  classical
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  haveI : TopologicalSpace.SeparableSpace T.graph := by
    haveI h1 : SecondCountableTopology H := Lp.SecondCountableTopology
    haveI h2 : SecondCountableTopology (H × H) := TopologicalSpace.instSecondCountableTopologyProd
    haveI h3 : SecondCountableTopology T.graph :=
      TopologicalSpace.Subtype.secondCountableTopology (T.graph : Set (H × H))
    exact TopologicalSpace.SecondCountableTopology.to_separableSpace
  let d : ℕ → T.graph := TopologicalSpace.denseSeq T.graph
  let f : ℕ → H := fun n => (d n).1.1
  have hd : ∀ g ∈ T.graph, g ∈ closure (Set.range fun n => ((d n).1 : H × H)) := by
    intro g hg
    have h := image_closure_subset_closure_image (s := Set.range d)
      (continuous_subtype_val (p := fun x => x ∈ T.graph))
      ⟨⟨g, hg⟩, TopologicalSpace.denseRange_denseSeq T.graph ⟨g, hg⟩, rfl⟩
    rw [← Set.range_comp] at h
    exact h
  have hfd : ∀ n, f n ∈ T.domain := by
    intro n
    obtain ⟨y, hy, -⟩ := (T.mem_graph_iff).1 (d n).2
    change (d n).1.1 ∈ T.domain
    rw [← hy]; exact y.2
  let v : {i | InnerProductSpace.gramSchmidtNormed ℂ f i ≠ 0} → H := fun i => InnerProductSpace.gramSchmidtNormed ℂ f i
  have hv : Orthonormal ℂ v := InnerProductSpace.gramSchmidtNormed_orthonormal' f
  have hS : Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range f) := by
    rw [← InnerProductSpace.span_gramSchmidt ℂ f, ← InnerProductSpace.span_gramSchmidtNormed_range]
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases h : InnerProductSpace.gramSchmidtNormed ℂ f i = 0
      · rw [h]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨i, h⟩, rfl⟩
  have hvd : ∀ i, v i ∈ T.domain := by
    intro i
    have h1 : v i ∈ Submodule.span ℂ (Set.range f) := hS ▸ Submodule.subset_span ⟨i, rfl⟩
    exact (Submodule.span_le.2 (by rintro _ ⟨n, rfl⟩; exact hfd n)) h1
  have htop : ⊤ ≤ (Submodule.span ℂ (Set.range v)).topologicalClosure := by
    rw [hS]
    intro x _
    have h1 : (T.domain : Set H) ⊆ closure (Submodule.span ℂ (Set.range f) : Set H) := by
      intro y hy
      have h2 := hd _ (T.mem_graph ⟨y, hy⟩)
      have h3 := image_closure_subset_closure_image (continuous_fst (X := H) (Y := H)) ⟨_, h2, rfl⟩
      refine closure_mono ?_ h3
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨n, rfl⟩
    exact closure_minimal h1 isClosed_closure (hT.dense_domain x)
  let b := HilbertBasis.mk hv htop
  have hbv : ∀ i, b i = v i := fun i => congrFun (HilbertBasis.coe_mk hv htop) i
  have hb : ∀ i, b i ∈ T.domain := fun i => by rw [hbv]; exact hvd i
  refine ⟨_, inferInstance, b, hb, ?_⟩
  set P := Submodule.span ℂ (Set.range fun j => ((b j, T ⟨b j, hb j⟩) : H × H)) with hP
  have hPg : P ≤ T.graph := by
    rw [hP, Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact T.mem_graph ⟨b j, hb j⟩
  apply le_antisymm
  · exact Submodule.topologicalClosure_minimal _ hPg hT.isClosed
  · intro g hg
    refine closure_mono ?_ (hd g hg)
    rintro _ ⟨n, rfl⟩
    have h1 : Submodule.span ℂ (Set.range v) ≤ P.map (LinearMap.fst ℂ H H) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨(b j, T ⟨b j, hb j⟩), Submodule.subset_span ⟨j, rfl⟩, hbv j⟩
    have h2 : f n ∈ Submodule.span ℂ (Set.range v) := hS ▸ Submodule.subset_span ⟨n, rfl⟩
    obtain ⟨p, hp, hpf⟩ := h1 h2
    have h3 : p.2 = (d n).1.2 := by
      obtain ⟨y, hy, hy2⟩ := (T.mem_graph_iff).1 (hPg hp)
      obtain ⟨z, hz, hz2⟩ := (T.mem_graph_iff).1 (d n).2
      rw [← hy2, ← hz2]
      congr 1
      apply Subtype.ext
      rw [hy, hz]; exact hpf
    have : p = (d n).1 := Prod.ext hpf h3
    change (d n).1 ∈ P
    rw [← this]; exact hp

variable {I : Type} [DecidableEq I]

lemma w_sq (k : ℕ) : w k * w k = k := by
  unfold w
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg k)]; simp
lemma w0 : w 0 = 0 := by simp [w]
lemma w1 : w 1 = 1 := by simp [w]
lemma e_same (i : I) : e i i = 1 := by simp [e]
lemma e_ne {i j : I} (h : i ≠ j) : e i j = 0 := by simp [e, h]

lemma ccr (i j : I) (f : Occ I → ℂ) (n : Occ I) :
    (ann i (cre j f) n - cre j (ann i f) n = if i = j then f n else 0) ∧
    ann i (ann j f) n = ann j (ann i f) n ∧
    cre i (cre j f) n = cre j (cre i f) n := by
  by_cases hij : i = j
  · subst hij
    refine ⟨?_, rfl, rfl⟩
    simp only [ann, cre, if_true, Finsupp.add_apply, e_same, add_tsub_cancel_right]
    by_cases h : n i = 0
    · rw [h, w0, w1]; ring
    · have h1 : n - e i + e i = n := by
        ext k
        by_cases hk : i = k
        · subst hk; (simp [e_same] <;> omega)
        · simp [e_ne hk]
      have h2 : (n - e i) i + 1 = n i := by (simp [e_same] <;> omega)
      rw [h1, h2, ← mul_assoc, ← mul_assoc, w_sq, w_sq]; push_cast; ring
  · have hji : j ≠ i := fun h => hij h.symm
    refine ⟨?_, ?_, ?_⟩
    · simp only [ann, cre, if_neg hij, Finsupp.add_apply, Finsupp.tsub_apply, e_ne hij, e_ne hji,
        add_zero, tsub_zero]
      by_cases h : n j = 0
      · rw [h, w0]; ring
      · have h1 : n - e j + e i = n + e i - e j := by
          ext k
          by_cases hk : j = k
          · subst hk; simp [e_same, e_ne hij]
          · simp [e_ne hk]
        rw [h1]; ring
    · simp only [ann, Finsupp.add_apply, e_ne hij, e_ne hji, add_zero]
      rw [add_right_comm n (e i) (e j)]; ring
    · simp only [cre, Finsupp.tsub_apply, e_ne hij, e_ne hji, tsub_zero]
      rw [tsub_right_comm]; ring

/-- matrix element -/
lemma me_zero (i j : I) (n m : Occ I) (hi : i ∈ m.support) (h : n ≠ m - e i + e j) :
    cre i (ann j (ket n)) m = 0 := by
  simp only [cre, ann, ket]
  rw [Finsupp.single_eq_of_ne' h]; simp

lemma sub_add_e (i : I) (m : Occ I) (hi : i ∈ m.support) : m - e i + e i = m := by
  have : m i ≠ 0 := Finsupp.mem_support_iff.1 hi
  ext k
  by_cases hk : i = k
  · subst hk; (simp [e_same] <;> omega)
  · simp [e_ne hk]

lemma me_val (i j : I) (p : Occ I) :
    cre i (ann j (ket (p + e j))) (p + e i) = w (p i + 1) * w (p j + 1) := by
  simp only [cre, ann, ket, add_tsub_cancel_right, Finsupp.add_apply, e_same,
    Finsupp.single_eq_same, mul_one]

lemma w_conj (k : ℕ) : conj (w k) = w k := by simp [w]

lemma me_symm (i j : I) (n m : Occ I) (hi : i ∈ m.support) (hj : j ∈ n.support) :
    cre i (ann j (ket n)) m = conj (cre j (ann i (ket m)) n) := by
  by_cases h : n - e j = m - e i
  · have hn := sub_add_e j n hj
    have hm := sub_add_e i m hi
    rw [h] at hn
    rw [← hn, ← hm]
    simp only [add_tsub_cancel_right]
    rw [me_val, me_val, map_mul, w_conj, w_conj, mul_comm]
  · rw [me_zero i j n m hi, me_zero j i m n hj, map_zero]
    · intro h2; apply h; rw [h2, add_tsub_cancel_right]
    · intro h2; apply h; rw [h2, add_tsub_cancel_right]

lemma memB (A : I → I → ℂ) (hA : ∀ j, Summable fun i => ‖A i j‖ ^ 2) (n : Occ I) :
    Memℓp (fun m : Occ I => ∑ j ∈ n.support, ∑ i ∈ m.support,
      A i j * cre i (ann j (ket n)) m) 2 := by
  have key : ∀ j ∈ n.support, Memℓp (fun m : Occ I => ∑ i ∈ m.support,
      A i j * cre i (ann j (ket n)) m) 2 := by
    intro j hj
    have hn := sub_add_e j n hj
    set p := n - e j
    rw [← hn]
    have hinj : Function.Injective fun i : I => p + e i := by
      intro a b hab
      have := add_left_cancel hab
      by_contra hne
      have h2 := DFunLike.congr_fun this a
      rw [e_same, e_ne (fun h => hne h.symm)] at h2
      exact one_ne_zero h2
    have hval : ∀ k, (∑ i ∈ (p + e k).support, A i j * cre i (ann j (ket (p + e j))) (p + e k))
        = A k j * (w (p k + 1) * w (p j + 1)) := by
      intro k
      rw [Finset.sum_eq_single k, me_val]
      · intro i hi hik
        rw [me_zero i j _ _ hi, mul_zero]
        intro h
        have h1 := add_right_cancel h
        have h2 := sub_add_e i _ hi
        rw [← h1] at h2
        exact hik (hinj h2)
      · intro hk
        exfalso; apply hk
        rw [Finsupp.mem_support_iff, Finsupp.add_apply, e_same]; omega
    have hC : ∃ N : ℕ, ∀ k, p k ≤ N := by
      refine ⟨p.support.sup p, fun k => ?_⟩
      by_cases hk : k ∈ p.support
      · exact Finset.le_sup (f := p) hk
      · rw [Finsupp.notMem_support_iff.1 hk]; exact Nat.zero_le _
    obtain ⟨N, hN⟩ := hC
    have hw : ∀ k, ‖w (p k + 1)‖ ^ 2 ≤ (N : ℝ) + 1 := by
      intro k
      have : ‖w (p k + 1)‖ ^ 2 = (p k : ℝ) + 1 := by
        rw [pow_two, ← norm_mul, w_sq, Complex.norm_natCast]; push_cast; ring
      rw [this]
      have := hN k
      have : (p k : ℝ) ≤ N := by exact_mod_cast this
      linarith
    apply memℓp_gen
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
    rw [← hinj.summable_iff]
    · refine Summable.of_nonneg_of_le (fun _ => by dsimp only [Function.comp]; exact sq_nonneg _) (fun k => ?_)
        ((hA j).mul_right (((N : ℝ) + 1) * ((N : ℝ) + 1)))
      simp only [Function.comp]
      rw [hval, norm_mul, norm_mul, mul_pow, mul_pow]
      have h1 := hw k
      have h2 := hw j
      gcongr
    · intro m hm
      rw [Finset.sum_eq_zero]
      · simp
      · intro i hi
        rw [me_zero i j _ _ hi, mul_zero]
        intro h
        apply hm
        refine ⟨i, ?_⟩
        have h1 := add_right_cancel h
        have h2 := sub_add_e i _ hi
        rw [← h1] at h2
        exact h2
  have := Memℓp.finsetSum n.support key
  exact this

end OMA_H_O

open OMA_H_O OMA.S_mo_488016 in
open scoped InnerProductSpace lp ComplexConjugate in
theorem OMA.solution : type_of% @OMA.S_mo_488016.main := by
  intro T hT
  obtain ⟨J, dJ, b, hb, hcl⟩ := coreBasis T hT
  let A : J → J → ℂ := fun i j => ⟪b i, T ⟨b j, hb j⟩⟫_ℂ
  have hA : ∀ j, Summable fun i => ‖A i j‖ ^ 2 := fun j =>
    b.orthonormal.inner_products_summable (T ⟨b j, hb j⟩)
  have hsym : ∀ i j, A i j = conj (A j i) := by
    intro i j
    have h := LinearPMap.adjoint_isFormalAdjoint hT.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.1 hT] at h
    have h1 := h ⟨b i, hb i⟩ ⟨b j, hb j⟩
    simp only [A]
    rw [inner_conj_symm]
    exact h1.symm
  let B : Core J →ₗ[ℂ] Fock J := Finsupp.linearCombination ℂ
    (fun n => (⟨_, memB A hA n⟩ : Fock J))
  have hB : ∀ n m : Occ J, B (ket n) m = ∑ j ∈ n.support, ∑ i ∈ m.support,
      A i j * cre i (ann j (ket n)) m := by
    intro n m
    have : B (ket n) = (⟨_, memB A hA n⟩ : Fock J) := by
      simp only [B]
      unfold ket
      rw [Finsupp.linearCombination_single, one_smul]
    rw [this]
  have hB1 : ∀ i j, B (ket (e j)) (e i) = A i j := by
    intro i j
    have hs : ∀ k : J, (e k).support = {k} := fun k =>
      Finsupp.support_single_ne_zero k one_ne_zero
    rw [hB, hs, hs, Finset.sum_singleton, Finset.sum_singleton]
    have := me_val i j 0
    simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, w1, mul_one] at this
    rw [this, mul_one]
  have hsum : ∀ j, ∑' i, B (ket (e j)) (e i) • b i = T ⟨b j, hb j⟩ := by
    intro j
    simp only [hB1]
    have := (b.hasSum_repr (T ⟨b j, hb j⟩)).tsum_eq
    simp only [b.repr_apply_apply] at this
    exact this
  refine ⟨J, dJ, b, hb, B, ⟨ccr, hB, hB1, ?_⟩, ?_, ?_⟩
  · intro n m
    rw [hB, hB, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [map_mul, ← hsym, me_symm i j n m hi hj]
  · simp only [hsum]; exact hcl
  · intro a Z _ _ h j
    rw [hsum]; exact h ⟨b j, hb j⟩
