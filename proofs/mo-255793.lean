import OMAStatements.S_mo_255793

open Set Metric OMA.S_mo_255793

namespace OMA.P_mo_255793

lemma dist_le_twice {E : Type} [MetricSpace E] {x y z : E} {r : ℝ}
    (hx : dist x z ≤ r) (hy : dist y z ≤ r) : dist x y ≤ 2 * r := by
  have ht := dist_triangle_right x y z
  linarith

lemma ball_to_diameter {E : Type} [MetricSpace E] {s : Set E} {r : ℝ}
    (h : BallCover s r) : DiameterCover s (2 * r) := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨(fun c => closedBall c r) '' C, hC.image _, ?_, ?_⟩
  · intro x hx
    obtain ⟨c, hcC, hxc⟩ := hc x hx
    exact ⟨closedBall c r, ⟨c, hcC, rfl⟩, hxc⟩
  · rintro A ⟨c, _, rfl⟩ x hx y hy
    exact dist_le_twice hx hy

lemma ball_exists {E : Type} [MetricSpace E] {s : Set E} {c : E}
    (hs : Bornology.IsBounded s) : ∃ r, 0 ≤ r ∧ BallCover s r := by
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall c).mp hs
  refine ⟨max r 0, le_max_right _ _, {c}, finite_singleton c, ?_⟩
  exact fun x hx => ⟨c, rfl, le_trans (hr hx) (le_max_left _ _)⟩

lemma beta_bdd {E : Type} [MetricSpace E] {s : Set E} {c : E}
    (hs : Bornology.IsBounded s) :
    BddAbove (({0} : Set ℝ) ∪ {r | 0 ≤ r ∧ Separated s r}) := by
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall c).mp hs
  refine ⟨2 * max r 0, ?_⟩
  rintro a (ha | ha)
  · rw [mem_singleton_iff.mp ha]
    positivity
  · obtain ⟨_, f, hf, hdist⟩ := ha
    have hbound : dist (f 0) (f 1) ≤ 2 * r := dist_le_twice (hr (hf 0)) (hr (hf 1))
    have hlt := hdist 0 1 (by decide)
    linarith [le_max_left r 0]

lemma measure_nonneg {E : Type} [MetricSpace E] (s : Set E) (φ : MeasureKind) :
    0 ≤ measure φ s := by
  cases φ
  · exact Real.sInf_nonneg fun _ h => h.1
  · exact Real.sSup_nonneg' ⟨0, Or.inl rfl, le_rfl⟩
  · exact Real.sInf_nonneg fun _ h => h.1

lemma diameter_above {E : Type} [MetricSpace E] {s : Set E} {c : E}
    (hs : Bornology.IsBounded s) {r : ℝ} (hr : measure .kuratowski s < r) :
    DiameterCover s r := by
  obtain ⟨b, hb, hbC⟩ := ball_exists (c := c) hs
  have hn : {a | 0 ≤ a ∧ DiameterCover s a}.Nonempty :=
    ⟨2 * b, mul_nonneg (by norm_num) hb, ball_to_diameter hbC⟩
  obtain ⟨a, ⟨_, C, hC, hh, hd⟩, ha⟩ := exists_lt_of_csInf_lt hn hr
  exact ⟨C, hC, hh, fun A hA x hx y hy => (hd A hA x hx y hy).trans ha.le⟩

lemma ball_above {E : Type} [MetricSpace E] {s : Set E} {c : E}
    (hs : Bornology.IsBounded s) {r : ℝ} (hr : measure .hausdorff s < r) :
    BallCover s r := by
  obtain ⟨a, ⟨_, C, hC, hh⟩, ha⟩ :=
    exists_lt_of_csInf_lt (show {a | 0 ≤ a ∧ BallCover s a}.Nonempty from ball_exists (c := c) hs) hr
  refine ⟨C, hC, fun x hx => ?_⟩
  obtain ⟨y, hy, hd⟩ := hh x hx
  exact ⟨y, hy, hd.trans ha.le⟩

lemma measure_le_diameter {E : Type} [MetricSpace E] {s : Set E} {r : ℝ}
    (hr : 0 ≤ r) (h : DiameterCover s r) : measure .kuratowski s ≤ r :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hr, h⟩

lemma measure_le_ball {E : Type} [MetricSpace E] {s : Set E} {r : ℝ}
    (hr : 0 ≤ r) (h : BallCover s r) : measure .hausdorff s ≤ r :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hr, h⟩

lemma separation_le_beta {E : Type} [MetricSpace E] {s : Set E} {c : E}
    (hs : Bornology.IsBounded s) {r : ℝ} (hr : 0 ≤ r) (h : Separated s r) :
    r ≤ measure .istratescu s :=
  le_csSup (beta_bdd (c := c) hs) (Or.inr ⟨hr, h⟩)

lemma positive_of_separated {E : Type} [MetricSpace E] {s : Set E} {c : E}
    (hs : Bornology.IsBounded s) {r : ℝ} (hr : 0 < r) (h : Separated s r)
    (φ : MeasureKind) : 0 < measure φ s := by
  classical
  have hn : ¬ DiameterCover s r := by
    rintro ⟨C, hC, hc, hd⟩
    obtain ⟨f, hf, hsep⟩ := h
    choose A hA hx using fun i => hc (f i) (hf i)
    let : Finite C := hC
    obtain ⟨i, j, hij, he⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => (⟨A i, hA i⟩ : C))
    have he' : A i = A j := congrArg Subtype.val he
    exact (hsep i j hij).not_ge
      (hd (A i) (hA i) (f i) (hx i) (f j) (he'.symm ▸ hx j))
  cases φ
  · exact hr.trans_le (le_of_not_gt fun hlt => hn (diameter_above (c := c) hs hlt))
  · exact hr.trans_le (separation_le_beta (c := c) hs hr.le h)
  · have hlow : r / 2 ≤ measure .hausdorff s := by
      apply le_of_not_gt
      intro hlt
      have hD := ball_to_diameter (ball_above (c := c) hs hlt)
      rw [show 2 * (r / 2) = r by ring] at hD
      exact hn hD
    exact (half_pos hr).trans_le hlow

lemma separated_of_not_totallyBounded {E : Type} [MetricSpace E] {s : Set E}
    (hs : ¬ TotallyBounded s) : ∃ r, 0 < r ∧ Separated s r := by
  classical
  rw [Metric.totallyBounded_iff] at hs
  push Not at hs
  obtain ⟨a, ha, hn⟩ := hs
  refine ⟨a / 2, half_pos ha, ?_⟩
  have hb : ∀ C : Finset E, (∀ x ∈ C, x ∈ s) →
      ∃ y ∈ s, ∀ x ∈ C, a / 2 < dist x y := by
    intro C _
    obtain ⟨y, hy, hyC⟩ := Set.not_subset.mp (hn (C : Set E) C.finite_toSet)
    refine ⟨y, hy, fun x hx => ?_⟩
    have hxy : a ≤ dist y x := by
      apply le_of_not_gt
      intro hd
      exact hyC (mem_iUnion₂.mpr ⟨x, hx, hd⟩)
    rw [dist_comm]
    linarith
  obtain ⟨f, hf, hdist⟩ := exists_seq_of_forall_finset_exists (· ∈ s)
    (fun x y => a / 2 < dist x y) hb
  refine ⟨f, hf, fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hdist i j hlt
  · rw [dist_comm]
    exact hdist j i hgt

section Operator

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma compact_ball_cover {K : E →L[ℝ] F} (hK : IsCompactOperator K) {s : Set E}
    (hs : Bornology.IsBounded s) {δ : ℝ} (hδ : 0 < δ) : BallCover (K '' s) δ := by
  obtain ⟨C, hC, hsub⟩ := hK.image_subset_compact_of_bounded (f := K.toLinearMap) hs
  obtain ⟨D, hD, hd⟩ := Metric.totallyBounded_iff.mp hC.totallyBounded δ hδ
  refine ⟨D, hD, fun x hx => ?_⟩
  obtain ⟨y, hy, hyx⟩ := mem_iUnion₂.mp (hd (hsub hx))
  exact ⟨y, hy, hyx.le⟩

lemma dist_split (T K : E →L[ℝ] F) (x y : E) :
    dist (T x) (T y) ≤ ‖T - K‖ * dist x y + dist (K x) (K y) := by
  have hsplit (z : E) : T z = (T - K) z + K z := by
    simp
  calc
    dist (T x) (T y) = dist ((T - K) x + K x) ((T - K) y + K y) := by
      rw [← hsplit x, ← hsplit y]
    _ ≤ dist ((T - K) x) ((T - K) y) + dist (K x) (K y) := dist_add_add_le _ _ _ _
    _ ≤ _ := add_le_add ((T - K).dist_le_opNorm x y) le_rfl

lemma transfer_diameter (T K : E →L[ℝ] F) {s : Set E} {r δ : ℝ}
    (hin : DiameterCover s r) (hK : BallCover (K '' s) δ) :
    DiameterCover (T '' s) (‖T - K‖ * r + 2 * δ) := by
  obtain ⟨C, hC, hc, hcdiam⟩ := hin
  obtain ⟨D, hD, hd⟩ := hK
  let part (A : Set E) (c : F) := T '' {x ∈ s ∩ A | dist (K x) c ≤ δ}
  refine ⟨image2 part C D, Set.Finite.image2 part hC hD, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨A, hA, hxA⟩ := hc x hx
    obtain ⟨c, hcD, hxc⟩ := hd (K x) ⟨x, hx, rfl⟩
    exact ⟨part A c, mem_image2_of_mem hA hcD, ⟨x, ⟨⟨hx, hxA⟩, hxc⟩, rfl⟩⟩
  · rintro B ⟨A, hA, c, _, rfl⟩ _ ⟨x, ⟨⟨_, hxA⟩, hxc⟩, rfl⟩
      _ ⟨y, ⟨⟨_, hyA⟩, hyc⟩, rfl⟩
    exact (dist_split T K x y).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hcdiam A hA x hxA y hyA) (norm_nonneg _))
        (dist_le_twice hxc hyc))

lemma transfer_ball (T K : E →L[ℝ] F) {s : Set E} {r δ : ℝ}
    (hin : BallCover s r) (hK : BallCover (K '' s) δ) :
    BallCover (T '' s) (‖T - K‖ * r + δ) := by
  obtain ⟨C, hC, hc⟩ := hin
  obtain ⟨D, hD, hd⟩ := hK
  let center (a : E) (b : F) := (T - K) a + b
  refine ⟨image2 center C D, Set.Finite.image2 center hC hD, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, hxa⟩ := hc x hx
  obtain ⟨b, hb, hxb⟩ := hd (K x) ⟨x, hx, rfl⟩
  refine ⟨center a b, mem_image2_of_mem ha hb, ?_⟩
  have he : T x = (T - K) x + K x := by simp
  calc
    dist (T x) (center a b) =
        dist ((T - K) x + K x) ((T - K) a + b) :=
      congrArg (fun z => dist z (center a b)) he
    _ ≤ dist ((T - K) x) ((T - K) a) + dist (K x) b := dist_add_add_le _ _ _ _
    _ ≤ _ := add_le_add (((T - K).dist_le_opNorm x a).trans
      (mul_le_mul_of_nonneg_left hxa (norm_nonneg _))) hxb

lemma transfer_separation (T K : E →L[ℝ] F) {s : Set E} {r δ : ℝ}
    (hK : BallCover (K '' s) δ) (hout : Separated (T '' s) (‖T - K‖ * r + 2 * δ)) :
    Separated s r := by
  classical
  obtain ⟨f, hf, hdist⟩ := hout
  obtain ⟨C, hC, hc⟩ := hK
  choose x hx he using hf
  choose a ha hd using fun i => hc (K (x i)) ⟨x i, hx i, rfl⟩
  let color (i : ℕ) : C := ⟨a i, ha i⟩
  let : Finite C := hC
  obtain ⟨b, hb⟩ := Finite.exists_infinite_fiber color
  let g := hb.natEmbedding _
  refine ⟨fun i => x (g i).val, fun i => hx _, fun i j hij => ?_⟩
  let u := (g i).val
  let v := (g j).val
  have huv : u ≠ v := fun h => hij (g.injective (Subtype.ext h))
  have hsame : a u = a v := by
    have hu : color u = b := (g i).property
    have hv : color v = b := (g j).property
    exact congrArg Subtype.val (hu.trans hv.symm)
  have hk : dist (K (x u)) (K (x v)) ≤ 2 * δ :=
    dist_le_twice (hd u) (hsame ▸ hd v)
  have hbig := hdist u v huv
  rw [← he u, ← he v] at hbig
  change r < dist (x u) (x v)
  apply lt_of_not_ge
  intro hle
  have hm := mul_le_mul_of_nonneg_left hle (norm_nonneg (T - K))
  linarith [dist_split T K (x u) (x v)]

lemma le_of_linear_error {a b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ e > 0, a ≤ c * (b + e) + 2 * e) : a ≤ c * b := by
  apply le_of_forall_pos_le_add
  intro e he
  have hn : 0 < c + 2 := by linarith
  calc
    a ≤ c * (b + e / (c + 2)) + 2 * (e / (c + 2)) :=
      h _ (div_pos he hn)
    _ = c * b + (e / (c + 2)) * (c + 2) := by ring
    _ = c * b + e := by rw [div_mul_cancel₀ _ hn.ne']

lemma measure_image_le (T K : E →L[ℝ] F) (hK : IsCompactOperator K)
    (φ : MeasureKind) {s : Set E} (hs : Bornology.IsBounded s) :
    measure φ (T '' s) ≤ ‖T - K‖ * measure φ s := by
  apply le_of_linear_error (norm_nonneg _)
  intro e he
  have hKcover := compact_ball_cover hK hs he
  have hr : 0 ≤ measure φ s + e := add_nonneg (measure_nonneg s φ) he.le
  have hr' : measure φ s < measure φ s + e := lt_add_of_pos_right _ he
  cases φ
  · exact measure_le_diameter (by positivity)
      (transfer_diameter T K (diameter_above (c := 0) hs hr') hKcover)
  · have ht := T.lipschitz.isBounded_image hs
    apply csSup_le (show (({0} : Set ℝ) ∪ {r | 0 ≤ r ∧ Separated (T '' s) r}).Nonempty
      from ⟨0, Or.inl rfl⟩)
    rintro a (ha | ha)
    · rw [mem_singleton_iff.mp ha]
      positivity
    · apply le_of_not_gt
      intro hlt
      obtain ⟨f, hf, hd⟩ := ha.2
      have hout : Separated (T '' s) (‖T - K‖ * (measure .istratescu s + e) + 2 * e) :=
        ⟨f, hf, fun i j hij => hlt.trans (hd i j hij)⟩
      exact hr'.not_ge (separation_le_beta (c := 0) hs hr (transfer_separation T K hKcover hout))
  · have hb := measure_le_ball (by positivity)
      (transfer_ball T K (ball_above (c := 0) hs hr') hKcover)
    linarith

lemma coefficient_nonneg (T : E →L[ℝ] F) (φ : MeasureKind) : 0 ≤ coefficient φ T :=
  Real.sInf_nonneg fun _ h => h.1.le

lemma admissible_of_gt (T K : E →L[ℝ] F) (hK : IsCompactOperator K)
    (φ : MeasureKind) {k : ℝ} (hk : ‖T - K‖ < k) : Admissible φ T k :=
  ⟨(norm_nonneg _).trans_lt hk, fun s hs => (measure_image_le T K hK φ hs).trans
    (mul_le_mul_of_nonneg_right hk.le (measure_nonneg s φ))⟩

lemma coefficient_le_remainder (T K : E →L[ℝ] F) (hK : IsCompactOperator K)
    (φ : MeasureKind) : coefficient φ T ≤ ‖T - K‖ := by
  apply le_of_forall_pos_le_add
  intro e he
  exact csInf_le ⟨0, fun _ h => h.1.le⟩
    (admissible_of_gt T K hK φ (lt_add_of_pos_right _ he))

lemma essential_norm_nonempty (T : E →L[ℝ] F) :
    {r | ∃ K : E →L[ℝ] F, IsCompactOperator K ∧ r = ‖T - K‖}.Nonempty :=
  ⟨‖T - 0‖, 0, isCompactOperator_zero, rfl⟩

lemma essential_norm_bdd (T : E →L[ℝ] F) :
    BddBelow {r | ∃ K : E →L[ℝ] F, IsCompactOperator K ∧ r = ‖T - K‖} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨K, _, rfl⟩
  exact norm_nonneg _

lemma coefficient_le_essential (T : E →L[ℝ] F) (φ : MeasureKind) :
    coefficient φ T ≤ essentialNorm T := by
  apply le_csInf (essential_norm_nonempty T)
  rintro _ ⟨K, hK, rfl⟩
  exact coefficient_le_remainder T K hK φ

lemma essential_le_norm (T : E →L[ℝ] F) : essentialNorm T ≤ ‖T‖ := by
  apply csInf_le (essential_norm_bdd T)
  exact ⟨0, isCompactOperator_zero, by simp⟩

lemma coefficient_pos_iff [CompleteSpace F] (T : E →L[ℝ] F) (φ : MeasureKind) :
    0 < coefficient φ T ↔ ¬ IsCompactOperator T := by
  constructor
  · intro h hp
    have hz := coefficient_le_remainder T T hp φ
    exact h.not_ge (by simpa using hz)
  · intro h
    let B : Set E := closedBall 0 1
    have hB : Bornology.IsBounded B := isBounded_closedBall
    have hn : ¬ TotallyBounded (T '' B) := by
      intro ht
      exact h ((isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap
        (show (0 : ℝ) < 1 by norm_num)).mpr (ht.closure.isCompact_of_isClosed isClosed_closure))
    obtain ⟨r, hr, hsep⟩ := separated_of_not_totallyBounded hn
    have hpos := positive_of_separated (c := 0) (T.lipschitz.isBounded_image hB) hr hsep φ
    have hadm : {k | Admissible φ T k}.Nonempty := by
      refine ⟨‖T - 0‖ + 1, admissible_of_gt T 0 isCompactOperator_zero φ ?_⟩
      linarith
    obtain ⟨k, hk⟩ := hadm
    have hkBound := hk.2 B hB
    have hm : 0 < measure φ B := by
      by_contra! hm
      have hn := mul_nonpos_of_nonneg_of_nonpos hk.1.le hm
      linarith
    refine (div_pos hpos hm).trans_le (le_csInf ⟨k, hk⟩ ?_)
    intro a ha
    exact (div_le_iff₀ hm).mpr (by simpa [mul_comm] using ha.2 B hB)

lemma coefficient_comp {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (T : E →L[ℝ] F) (S : D →L[ℝ] E) (φ : MeasureKind) :
    coefficient φ (T.comp S) ≤ essentialNorm T * ‖S‖ := by
  rw [mul_comm (essentialNorm T)]
  apply le_of_linear_error (norm_nonneg S)
  intro e he
  obtain ⟨r, ⟨K, hK, hr⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (essential_norm_nonempty T) (lt_add_of_pos_right (essentialNorm T) he)
  have heq : T.comp S - K.comp S = (T - K).comp S := by
    ext x
    simp
  have hbound := coefficient_le_remainder (T.comp S) (K.comp S) (hK.comp_clm S) φ
  rw [heq] at hbound
  calc
    coefficient φ (T.comp S) ≤ ‖(T - K).comp S‖ := hbound
    _ ≤ r * ‖S‖ := hr ▸ (T - K).opNorm_comp_le S
    _ ≤ ‖S‖ * (essentialNorm T + e) + 2 * e := by
      have hd := mul_le_mul_of_nonneg_right hlt.le (norm_nonneg S)
      rw [mul_comm ‖S‖]
      linarith

end Operator

end OMA.P_mo_255793

theorem OMA.solution : type_of% @OMA.S_mo_255793.main := by
  intro E F _ _ _ _ _ T φ
  open OMA.P_mo_255793 in
  exact ⟨coefficient_nonneg T φ, coefficient_le_essential T φ, essential_le_norm T,
    coefficient_pos_iff T φ, fun {_} [_] [_] S => coefficient_comp T S φ⟩
