import OMAStatements.S_mo_255793

open Set OMA.S_mo_255793

namespace NoncompactnessProof

variable {X : Type} [MetricSpace X] {s : Set X}

private lemma diamExists (hs : Bornology.IsBounded s) :
    {r | 0 ≤ r ∧ DiameterCover s r}.Nonempty := by
  obtain ⟨b, hb⟩ := Metric.isBounded_iff.mp hs
  refine ⟨max 0 b, le_max_left _ _, {s}, finite_singleton _, ?_, ?_⟩
  · exact fun x hx => ⟨s, rfl, hx⟩
  · rintro A (rfl : A = s) x hx y hy
    exact (hb hx hy).trans (le_max_right _ _)

private lemma ballsExist [Nonempty X] (hs : Bornology.IsBounded s) :
    {r | 0 ≤ r ∧ BallCover s r}.Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨b, hb⟩ := (Metric.isBounded_iff_subset_closedBall x).mp hs
  exact ⟨max 0 b, le_max_left _ _, {x}, finite_singleton _, fun y hy =>
    ⟨x, rfl, (Metric.mem_closedBall.mp (hb hy)).trans (le_max_right _ _)⟩⟩

private lemma sepBound (hs : Bornology.IsBounded s) :
    BddAbove ({0} ∪ {r | 0 ≤ r ∧ Separated s r}) := by
  obtain ⟨b, hb⟩ := Metric.isBounded_iff.mp hs
  refine ⟨max 0 b, ?_⟩
  rintro r (hr | ⟨_, f, hf, h⟩)
  · exact (mem_singleton_iff.mp hr).le.trans (le_max_left _ _)
  · exact (h 0 1 zero_ne_one).le.trans ((hb (hf 0) (hf 1)).trans (le_max_right _ _))

private lemma nonneg (φ : MeasureKind) (hs : Bornology.IsBounded s) :
    0 ≤ measure φ s := by
  cases φ with
  | kuratowski => exact Real.sInf_nonneg fun _ h => h.1
  | hausdorff => exact Real.sInf_nonneg fun _ h => h.1
  | istratescu => exact le_csSup (sepBound hs) (Or.inl rfl)

private lemma repeatLabel {α : Type} {C : Set α} (hC : C.Finite) (P : ℕ → α → Prop)
    (h : ∀ i, ∃ a ∈ C, P i a) :
    ∃ i j, i ≠ j ∧ ∃ a ∈ C, P i a ∧ P j a := by
  have : Finite C := hC.to_subtype
  have he : ∀ i, ∃ a : C, P i a.val := by
    intro i
    obtain ⟨a, ha, hp⟩ := h i
    exact ⟨⟨a, ha⟩, hp⟩
  choose c hc using he
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite c
  exact ⟨i, j, hij, c i, (c i).property, hc i, by rw [heq]; exact hc j⟩

private lemma positive [Nonempty X] (φ : MeasureKind) (hs : Bornology.IsBounded s)
    (hnt : ¬ TotallyBounded s) : 0 < measure φ s := by
  rw [Metric.totallyBounded_iff] at hnt
  push Not at hnt
  obtain ⟨ε, hε, hcov⟩ := hnt
  have step : ∀ t : Finset X, (∀ x ∈ t, x ∈ s) →
      ∃ y ∈ s, ∀ x ∈ t, ε ≤ dist x y := by
    intro t _
    by_contra h
    push Not at h
    apply hcov (t : Set X) t.finite_toSet
    intro y hy
    obtain ⟨x, hx, hxy⟩ := h y hy
    exact mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball.mpr (by rwa [dist_comm])⟩
  obtain ⟨f, hf, hd⟩ := exists_seq_of_forall_finset_exists (fun x => x ∈ s)
    (fun x y => ε ≤ dist x y) step
  have sep : ∀ i j, i ≠ j → ε ≤ dist (f i) (f j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hd i j h
    · rw [dist_comm]; exact hd j i h
  cases φ with
  | kuratowski =>
    refine hε.trans_le (le_csInf (diamExists hs) ?_)
    rintro r ⟨_, C, hC, hc, hdiam⟩
    obtain ⟨i, j, hij, A, ha, hi, hj⟩ :=
      repeatLabel hC (fun i A => f i ∈ A) (fun i => hc _ (hf i))
    exact (sep i j hij).trans (hdiam A ha _ hi _ hj)
  | hausdorff =>
    refine (half_pos hε).trans_le (le_csInf (ballsExist hs) ?_)
    rintro r ⟨_, C, hC, hc⟩
    obtain ⟨i, j, hij, c, _, hi, hj⟩ :=
      repeatLabel hC (fun i c => dist (f i) c ≤ r) (fun i => hc _ (hf i))
    have h := (sep i j hij).trans (dist_triangle_right (f i) (f j) c)
    linarith
  | istratescu =>
    exact (half_pos hε).trans_le (le_csSup (sepBound hs)
      (Or.inr ⟨(half_pos hε).le, f, hf, fun i j hij => (half_lt_self hε).trans_le (sep i j hij)⟩))

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {T K : E →L[ℝ] F} {k : ℝ} {u : Set E}

private lemma estimate (hk : ‖T - K‖ ≤ k) (x y : E) (d : F) :
    dist (T x) ((T - K) y + d) ≤ k * dist x y + dist (K x) d := by
  rw [dist_eq_norm, dist_eq_norm x y, dist_eq_norm (K x) d]
  have he : T x - ((T - K) y + d) = (T - K) (x - y) + (K x - d) := by
    simp only [sub_apply, map_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    (((T - K).le_opNorm _).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))) le_rfl)

private lemma pairEstimate (hk : ‖T - K‖ ≤ k) (x y : E) :
    dist (T x) (T y) ≤ k * dist x y + dist (K x) (K y) := by
  simpa only [sub_apply, sub_add_cancel] using estimate hk x y (K y)

private lemma diamEstimate (hk : ‖T - K‖ ≤ k) (hk0 : 0 < k)
    (ht : TotallyBounded (K '' u)) (hu : Bornology.IsBounded u) :
    measure .kuratowski (T '' u) ≤ k * measure .kuratowski u := by
  rw [← div_le_iff₀' hk0]
  refine le_csInf (diamExists hu) ?_
  rintro r ⟨hr, C, hC, hc, hdiam⟩
  rw [div_le_iff₀' hk0]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D, hD, hd⟩ := Metric.totallyBounded_iff.mp ht (ε / 2) (half_pos hε)
  let B : Set E × F → Set F := fun p => T '' (p.1 ∩ K ⁻¹' Metric.ball p.2 (ε / 2))
  refine csInf_le ⟨0, fun _ h => h.1⟩
    ⟨by positivity, B '' (C ×ˢ D), (hC.prod hD).image B, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨A, ha, hxa⟩ := hc x hx
    obtain ⟨d, hdD, hxd⟩ := mem_iUnion₂.mp (hd (mem_image_of_mem K hx))
    exact ⟨B (A, d), ⟨(A, d), ⟨ha, hdD⟩, rfl⟩, x, ⟨hxa, hxd⟩, rfl⟩
  · rintro _ ⟨⟨A, d⟩, ⟨ha, _⟩, rfl⟩ _ ⟨x, ⟨hxa, hxd⟩, rfl⟩ _ ⟨y, ⟨hya, hyd⟩, rfl⟩
    have hxy : dist (K x) (K y) ≤ ε := by
      calc
        _ ≤ dist (K x) d + dist (K y) d := dist_triangle_right _ _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add (Metric.mem_ball.mp hxd).le (Metric.mem_ball.mp hyd).le
        _ = ε := add_halves _
    exact (pairEstimate hk x y).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hdiam A ha x hxa y hya) hk0.le) hxy)

private lemma ballEstimate (hk : ‖T - K‖ ≤ k) (hk0 : 0 < k)
    (ht : TotallyBounded (K '' u)) (hu : Bornology.IsBounded u) :
    measure .hausdorff (T '' u) ≤ k * measure .hausdorff u := by
  rw [← div_le_iff₀' hk0]
  refine le_csInf (ballsExist hu) ?_
  rintro r ⟨hr, C, hC, hc⟩
  rw [div_le_iff₀' hk0]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D, hD, hd⟩ := Metric.totallyBounded_iff.mp ht ε hε
  let b : E × F → F := fun p => (T - K) p.1 + p.2
  refine csInf_le ⟨0, fun _ h => h.1⟩
    ⟨by positivity, b '' (C ×ˢ D), (hC.prod hD).image b, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨c, hcC, hxc⟩ := hc x hx
  obtain ⟨d, hdD, hxd⟩ := mem_iUnion₂.mp (hd (mem_image_of_mem K hx))
  exact ⟨b (c, d), ⟨(c, d), ⟨hcC, hdD⟩, rfl⟩, (estimate hk x c d).trans
    (add_le_add (mul_le_mul_of_nonneg_left hxc hk0.le) (Metric.mem_ball.mp hxd).le)⟩

private lemma sepEstimate (hk : ‖T - K‖ ≤ k) (hk0 : 0 < k)
    (ht : IsCompact (closure (K '' u))) (hu : Bornology.IsBounded u) :
    measure .istratescu (T '' u) ≤ k * measure .istratescu u := by
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro r (hr | ⟨_, f, hf, hsep⟩)
  · rw [mem_singleton_iff.mp hr]
    exact mul_nonneg hk0.le (nonneg _ hu)
  by_contra! h
  obtain ⟨a, ha, har⟩ := exists_between ((lt_div_iff₀' hk0).mpr h)
  have he : 0 < r - k * a := sub_pos.mpr ((lt_div_iff₀' hk0).mp har)
  choose g hg heq using hf
  obtain ⟨z, _, v, hv, hlim⟩ := ht.tendsto_subseq
    (x := fun i => K (g i)) (fun i => subset_closure (mem_image_of_mem K (hg i)))
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq _ he
  apply ha.not_ge
  refine le_csSup (sepBound hu) (Or.inr ⟨(nonneg .istratescu hu).trans ha.le,
    fun i => g (v (N + i)), fun i => hg _, ?_⟩)
  intro i j hij
  have hd : dist (K (g (v (N + i)))) (K (g (v (N + j)))) < r - k * a :=
    hN (N + i) (Nat.le_add_right _ _) (N + j) (Nat.le_add_right _ _)
  have hne : v (N + i) ≠ v (N + j) := hv.injective.ne (by omega)
  have hpair := pairEstimate hk (g (v (N + i))) (g (v (N + j)))
  rw [heq, heq] at hpair
  apply lt_of_mul_lt_mul_left _ hk0.le
  linarith only [hd, hsep _ _ hne, hpair]

private lemma admissibleAbove (φ : MeasureKind) (hK : IsCompactOperator K)
    (hk : ‖T - K‖ < k) : Admissible φ T k := by
  have hk0 := (norm_nonneg _).trans_lt hk
  refine ⟨hk0, fun u hu => ?_⟩
  have ht := hK.isCompact_closure_image_of_bounded hu
  cases φ with
  | kuratowski => exact diamEstimate hk.le hk0 (ht.totallyBounded.subset subset_closure) hu
  | hausdorff => exact ballEstimate hk.le hk0 (ht.totallyBounded.subset subset_closure) hu
  | istratescu => exact sepEstimate hk.le hk0 ht hu

private lemma coeffBound (φ : MeasureKind) (T K : E →L[ℝ] F) (hK : IsCompactOperator K) :
    coefficient φ T ≤ ‖T - K‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  exact csInf_le ⟨0, fun _ h => h.1.le⟩
    (admissibleAbove φ hK (lt_add_of_pos_right _ hε))

private lemma normSet (T : E →L[ℝ] F) :
    {r | ∃ K : E →L[ℝ] F, IsCompactOperator K ∧ r = ‖T - K‖}.Nonempty :=
  ⟨‖T‖, 0, isCompactOperator_zero, by simp⟩

private lemma positiveCoeff [CompleteSpace F] (T : E →L[ℝ] F) (φ : MeasureKind)
    (hn : ¬ IsCompactOperator T) : 0 < coefficient φ T := by
  let B := Metric.closedBall (0 : E) 1
  have hb : Bornology.IsBounded B := Metric.isBounded_closedBall
  have hnt : ¬ TotallyBounded (T '' B) := by
    intro ht
    apply hn
    apply (isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one).mpr
    exact isCompact_iff_totallyBounded_isComplete.mpr ⟨ht.closure, isClosed_closure.isComplete⟩
  have hp := positive φ (T.lipschitz.isBounded_image hb) hnt
  have hd : 0 < measure φ B + 1 := add_pos_of_nonneg_of_pos (nonneg φ hb) zero_lt_one
  have ne : {k | Admissible φ T k}.Nonempty :=
    ⟨‖T - 0‖ + 1, admissibleAbove φ (K := 0) isCompactOperator_zero (lt_add_one _)⟩
  refine (div_pos hp hd).trans_le (le_csInf ne ?_)
  rintro k ⟨hk, h⟩
  exact (div_le_iff₀ hd).mpr ((h B hb).trans
    (mul_le_mul_of_nonneg_left (lt_add_one _).le hk.le))

end NoncompactnessProof

open NoncompactnessProof

theorem OMA.solution : type_of% @OMA.S_mo_255793.main := by
  intro E F _ _ _ _ _ T φ
  refine ⟨Real.sInf_nonneg (fun _ h => h.1.le), le_csInf (normSet T) ?_, ?_, ?_, ?_⟩
  · rintro r ⟨K, hK, rfl⟩
    exact coeffBound φ T K hK
  · refine csInf_le ?_ ⟨0, isCompactOperator_zero, by simp⟩
    refine ⟨0, ?_⟩
    rintro r ⟨K, _, rfl⟩
    exact norm_nonneg _
  · refine ⟨fun hp hT => ?_, positiveCoeff T φ⟩
    have h := coeffBound φ T T hT
    rw [sub_self, norm_zero] at h
    exact hp.not_ge h
  · intro D _ _ S
    have hbound : ∀ K : E →L[ℝ] F, IsCompactOperator K →
        coefficient φ (T.comp S) ≤ ‖T - K‖ * ‖S‖ := by
      intro K hK
      refine (coeffBound φ (T.comp S) (K.comp S) (hK.comp_clm S)).trans ?_
      rw [← ContinuousLinearMap.sub_comp]
      exact ContinuousLinearMap.opNorm_comp_le (T - K) S
    rcases (norm_nonneg S).eq_or_lt with hz | hp
    · have h := hbound 0 isCompactOperator_zero
      rw [← hz, mul_zero] at h ⊢
      exact h
    · rw [← div_le_iff₀ hp]
      refine le_csInf (normSet T) ?_
      rintro r ⟨K, hK, rfl⟩
      exact (div_le_iff₀ hp).mpr (hbound K hK)
