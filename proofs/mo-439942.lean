import OMAStatements.S_mo_439942

/- References:
N. Aronszajn, Theory of Reproducing Kernels, Section 7, 1950, https://doi.org/10.1090/S0002-9947-1950-0051437-7
Athere, RKHS lying in another RKHS, 2023, https://mathoverflow.net/questions/439942
Open Math Agents, proofs/arxiv-2312.14711.lean, https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2312.14711.lean
-/

open OMA.S_mo_439942

namespace RKHS439942

variable {X E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma dense_sections [CompleteSpace E] (a : X → E) (h : ∀ z : E, (∀ x, inner ℝ z (a x) = 0) → z = 0) :
    DenseRange ((Finsupp.linearCombination ℝ a) : (X →₀ ℝ) → E) := by
  change Dense (Set.range (Finsupp.linearCombination ℝ a))
  rw [← LinearMap.coe_range, Finsupp.range_linearCombination,
    Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  apply le_antisymm _ bot_le
  intro z hz
  have hz0 := h z fun x =>
    (Submodule.mem_orthogonal' _ _ |>.mp hz) _ (Submodule.subset_span ⟨x, rfl⟩)
  simp [hz0]

lemma gram_sum {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (a : X → G) (s : Finset X) (c : X → ℝ) :
    (∑ x ∈ s, ∑ y ∈ s, c x * c y * inner ℝ (a x) (a y)) =
      ‖∑ x ∈ s, c x • a x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  apply Finset.sum_congr rfl
  intro x _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]

lemma psd_iff_sums (a : X → E) (b : X → F) (C : ℝ) (hC : 0 ≤ C) :
    IsKernelPSD (fun x y => C ^ 2 * inner ℝ (a x) (a y) - inner ℝ (b x) (b y)) ↔
      ∀ (s : Finset X) (c : X → ℝ), ‖∑ x ∈ s, c x • b x‖ ≤ C * ‖∑ x ∈ s, c x • a x‖ := by
  unfold IsKernelPSD
  have expand (s : Finset X) (c : X → ℝ) :
      (∑ x ∈ s, ∑ y ∈ s, c x * c y *
        (C ^ 2 * inner ℝ (a x) (a y) - inner ℝ (b x) (b y))) =
        (C * ‖∑ x ∈ s, c x • a x‖) ^ 2 - ‖∑ x ∈ s, c x • b x‖ ^ 2 := by
    trans ∑ x ∈ s, ∑ y ∈ s,
      (C ^ 2 * (c x * c y * inner ℝ (a x) (a y)) - c x * c y * inner ℝ (b x) (b y))
    · apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    · simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, gram_sum, mul_pow]
  constructor <;> intro h s c
  · have hs := h s c
    rw [expand, sub_nonneg] at hs
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hs
  · rw [expand, sub_nonneg]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr (h s c)

lemma separating (ev : E →ₗ[ℝ] (X → ℝ)) (hinj : Function.Injective ev)
    (a : X → E) (ha : ∀ x z, inner ℝ z (a x) = ev z x) :
    ∀ z : E, (∀ x, inner ℝ z (a x) = 0) → z = 0 := by
  intro z hz
  apply hinj
  funext x
  simpa [← ha] using hz x

variable [CompleteSpace E] [CompleteSpace F]

lemma kernel_criterion (a : X → E) (b : X → F)
    (ha : ∀ z : E, (∀ x, inner ℝ z (a x) = 0) → z = 0)
    (C : ℝ) (hC : 0 ≤ C) :
    IsKernelPSD (fun x y => C ^ 2 * inner ℝ (a x) (a y) - inner ℝ (b x) (b y)) ↔
      ∃ T : F →L[ℝ] E, (∀ (z : F) x, inner ℝ (T z) (a x) = inner ℝ z (b x)) ∧
        ∀ z, ‖T z‖ ≤ C * ‖z‖ := by
  rw [psd_iff_sums a b C hC]
  constructor
  · intro hs
    classical
    let A := Finsupp.linearCombination ℝ a
    let B := Finsupp.linearCombination ℝ b
    have hb (c : X →₀ ℝ) : ‖B c‖ ≤ C * ‖A c‖ := by
      simpa [A, B, Finsupp.linearCombination_apply, Finsupp.sum] using hs c.support c
    -- The norm bound makes the linear map on finite combinations well defined.
    have hk : A.ker ≤ B.ker := by
      intro c hc
      rw [LinearMap.mem_ker] at hc ⊢
      simpa [hc] using hb c
    let W : A.range →ₗ[ℝ] F := (A.ker.liftQ B hk).comp A.quotKerEquivRange.symm.toLinearMap
    have hw (c : X →₀ ℝ) : W (A.rangeRestrict c) = B c := by
      change (A.ker.liftQ B hk) (A.quotKerEquivRange.symm ⟨A c, _⟩) = B c
      rw [LinearMap.quotKerEquivRange_symm_apply_image]
      exact Submodule.liftQ_apply _ _ _
    have hw_bound (z : A.range) : ‖W z‖ ≤ C * ‖z‖ := by
      obtain ⟨c, hc⟩ := z.property
      have hzc : z = A.rangeRestrict c := Subtype.ext hc.symm
      rw [hzc, hw]
      exact hb c
    let S := W.mkContinuous C hw_bound
    let V := S.extend A.range.subtypeL
    have hd : DenseRange A.range.subtypeL := (dense_sections a ha).of_comp
      (g := A.rangeRestrict) (f := A.range.subtypeL)
    have hi : Isometry A.range.subtypeL := Isometry.of_dist_eq fun _ _ => rfl
    have hv : ‖V‖ ≤ C := by
      have hex := S.opNorm_extend_le (N := 1) hd (fun z => by simp [Submodule.coe_norm])
      exact (by simpa [V] using hex : ‖V‖ ≤ ‖S‖).trans (S.opNorm_le_bound hC hw_bound)
    have hVa (x : X) : V (a x) = b x := by
      have q := S.extend_eq hd hi.isUniformInducing (A.rangeRestrict (Finsupp.single x 1))
      change V (A (Finsupp.single x 1)) = W (A.rangeRestrict (Finsupp.single x 1)) at q
      rw [hw] at q
      simpa [A, B, Finsupp.linearCombination_single] using q
    -- Taking the adjoint turns section matching into equality of evaluations.
    refine ⟨V.adjoint, fun z x => ?_, fun z => ?_⟩
    · rw [V.adjoint_inner_left, hVa]
    · exact (V.adjoint.le_opNorm z).trans
        (mul_le_mul_of_nonneg_right (by rwa [ContinuousLinearMap.adjoint.norm_map]) (norm_nonneg _))
  · rintro ⟨T, hT, hbound⟩ s c
    have hk (x : X) : T.adjoint (a x) = b x := by
      have hz (z : F) : inner ℝ z (T.adjoint (a x)) = inner ℝ z (b x) := by
        rw [T.adjoint_inner_right, hT]
      have hzero : inner ℝ (T.adjoint (a x) - b x) (T.adjoint (a x) - b x) = 0 := by
        rw [inner_sub_right, hz, sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
    rw [← show T.adjoint (∑ x ∈ s, c x • a x) = ∑ x ∈ s, c x • b x by
      simp only [map_sum, map_smul, hk]]
    exact (T.adjoint.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right
        (by rw [ContinuousLinearMap.adjoint.norm_map]; exact T.opNorm_le_bound hC hbound)
        (norm_nonneg _))


lemma inclusion (ev₁ : E →ₗ[ℝ] (X → ℝ)) (ev₂ : F →ₗ[ℝ] (X → ℝ))
    (hinj : Function.Injective ev₂) (a : X → E) (b : X → F)
    (ha : ∀ x z, inner ℝ z (a x) = ev₁ z x) (hb : ∀ x z, inner ℝ z (b x) = ev₂ z x)
    (h : ∀ z : E, ∃ w : F, ev₂ w = ev₁ z) :
    ∃ T : E →L[ℝ] F, ∀ z, ev₂ (T z) = ev₁ z := by
  classical
  choose t ht using h
  let L : E →ₗ[ℝ] F :=
    ⟨⟨t, fun z w => hinj (by simp only [map_add, ht])⟩,
      fun r z => hinj (by simp only [map_smul, RingHom.id_apply, ht])⟩
  refine ⟨⟨L, L.continuous_of_seq_closed_graph fun s z w hs hLs => hinj (funext fun j => ?_)⟩, ht⟩
  have hc₁ : Continuous fun x : E => ev₁ x j := by
    simp only [← ha]
    exact continuous_id.inner continuous_const
  have hc₂ : Continuous fun x : F => ev₂ x j := by
    simp only [← hb]
    exact continuous_id.inner continuous_const
  have h₂ := (hc₂.tendsto w).comp hLs
  change Filter.Tendsto (fun n => ev₂ (t (s n)) j) _ _ at h₂
  simp only [ht] at h₂
  exact (tendsto_nhds_unique h₂ ((hc₁.tendsto z).comp hs)).trans (congrFun (ht z) j).symm

lemma inverse_equiv (T : E →L[ℝ] F) (hi : Function.Injective T) (hs : Function.Surjective T) :
    ∃ V : F →L[ℝ] E, (∀ x, V (T x) = x) ∧ ∀ y, T (V y) = y := by
  let e := ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  exact ⟨e.symm.toContinuousLinearMap, e.symm_apply_apply, e.apply_symm_apply⟩

lemma closed_range_iff (T : E →L[ℝ] F) (hi : Function.Injective T) :
    (∃ C : ℝ, 0 < C ∧ ∀ x, ‖x‖ ≤ C * ‖T x‖) ↔ IsClosed (Set.range T) := by
  constructor
  · rintro ⟨C, hC, hb⟩
    have hanti : AntilipschitzWith ⟨C, hC.le⟩ T := by
      apply AntilipschitzWith.of_le_mul_dist
      intro x y
      change dist x y ≤ C * dist (T x) (T y)
      simpa only [dist_eq_norm, map_sub] using hb (x - y)
    exact hanti.isClosed_range T.uniformContinuous
  · intro hc
    let U := T.rangeRestrict
    have : CompleteSpace ((T : E →ₗ[ℝ] F).range) := hc.completeSpace_coe
    obtain ⟨V, hV, _⟩ := inverse_equiv U (fun x y hxy => hi (congrArg Subtype.val hxy))
      (by rintro ⟨y, x, hx⟩; exact ⟨x, Subtype.ext hx⟩)
    refine ⟨‖V‖ + 1, by positivity, fun x => ?_⟩
    have h := V.le_opNorm (U x)
    rw [hV] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

lemma reverse_criterion (T : E →L[ℝ] F) (hi : Function.Injective T)
    (hs : Function.Surjective T) (a : X → E) (b : X → F)
    (ha : ∀ z : E, (∀ x, inner ℝ z (a x) = 0) → z = 0)
    (hT : ∀ z x, inner ℝ (T z) (b x) = inner ℝ z (a x))
    (C : ℝ) (hC : 0 ≤ C) :
    (∀ z, ‖z‖ ≤ C * ‖T z‖) ↔
      IsKernelPSD (fun x y => C ^ 2 * inner ℝ (a x) (a y) - inner ℝ (b x) (b y)) := by
  rw [kernel_criterion a b ha C hC]
  constructor
  · intro hb
    obtain ⟨V, _, hV⟩ := inverse_equiv T hi hs
    refine ⟨V, ?_, ?_⟩
    · intro w x
      rw [← hT, hV]
    · intro w
      simpa only [hV] using hb (V w)
  · rintro ⟨V, hV, hb⟩ z
    have hz : V (T z) = z := by
      apply sub_eq_zero.mp
      apply ha
      intro x
      rw [inner_sub_left, hV, hT, sub_self]
    simpa only [hz] using hb (T z)

end RKHS439942

open RKHS439942
theorem OMA.solution : type_of% @OMA.S_mo_439942.main := by
  intro X E F _ _ _ _ _ _ ev₁ hi₁ a ha ev₂ hi₂ b hb h
  dsimp only
  obtain ⟨T, hT⟩ := inclusion ev₁ ev₂ hi₂ a b ha hb h
  have hi : Function.Injective T := fun x y hxy => hi₁ (by rw [← hT, hxy, hT])
  have hTa z x : inner ℝ (T z) (b x) = inner ℝ z (a x) := by
    rw [hb, hT, ha]
  have sep₁ := separating ev₁ hi₁ a ha
  have sep₂ := separating ev₂ hi₂ b hb
  simp only [← ha, ← hb]
  refine ⟨T, hT, ?_, closed_range_iff T hi, ?_, ?_, ?_⟩
  · exact (kernel_criterion b a sep₂ ‖T‖ (norm_nonneg _)).mpr ⟨T, hTa, T.le_opNorm⟩
  · intro C hC hpsd
    obtain ⟨V, hV, hbound⟩ := (kernel_criterion a b sep₁ C hC).mp hpsd
    have hev (w : F) : ev₁ (V w) = ev₂ w :=
      funext fun x => by rw [← ha, ← hb, hV]
    refine ⟨Set.Subset.antisymm ?_ ?_, fun z => ?_⟩
    · rintro _ ⟨w, rfl⟩
      exact ⟨V w, hev w⟩
    · rintro _ ⟨z, rfl⟩
      exact ⟨T z, hT z⟩
    · have hz : V (T z) = z := hi₁ ((hev (T z)).trans (hT z))
      simpa only [hz] using hbound (T z)
  · intro heq C hC
    have hs : Function.Surjective T := by
      intro w
      obtain ⟨z, hz⟩ : ev₂ w ∈ Set.range ev₁ := heq.symm ▸ Set.mem_range_self w
      exact ⟨z, hi₂ ((hT z).trans hz)⟩
    exact reverse_criterion T hi hs a b sep₁ hTa C hC
  · intro hc
    let M := (T : E →ₗ[ℝ] F).range
    have : CompleteSpace M := hc.completeSpace_coe
    refine ⟨⟨M.starProjection, fun w => (M.orthogonalProjectionOnto w).property, ?_⟩, ?_⟩
    · intro w z
      exact (Submodule.mem_orthogonal' M _).mp (M.sub_starProjection_mem_orthogonal w)
        _ ⟨z, rfl⟩
    · intro P hP horth C hC
      let U := T.rangeRestrict
      -- Orthogonality makes the projected sections reproduce evaluations on the range.
      let bP (x : X) : M := ⟨P (b x), hP (b x)⟩
      have hU : Function.Injective U := fun x y hxy => hi (congrArg Subtype.val hxy)
      have hUs : Function.Surjective U := by
        rintro ⟨w, z, hz⟩
        exact ⟨z, Subtype.ext hz⟩
      have hrep z x : inner ℝ (U z) (bP x) = inner ℝ z (a x) := by
        change inner ℝ (T z) (P (b x)) = _
        have hh := horth (b x) z
        rw [inner_sub_left, sub_eq_zero] at hh
        rw [real_inner_comm (P (b x)) (T z), ← hh, real_inner_comm (T z) (b x), hTa]
      exact reverse_criterion U hU hUs a bP sep₁ hrep C hC
