import OMAStatements.S_mo_360301

namespace OMA.S_mo_360301
open Set Metric

private def leftEnd (t : ℝ) := t^2
private def rightEnd (t : ℝ) := 2*t-t^2
private def moving (t : ℝ) : Set ℝ := Ioo 0 (leftEnd t) ∪ Ioo (rightEnd t) 1
private def solid (t : ℝ) : Set ℝ := Icc 0 (leftEnd t) ∪ Icc (rightEnd t) 1

private lemma bounds {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    0≤leftEnd t ∧ leftEnd t≤t ∧ t≤rightEnd t ∧ rightEnd t≤1 := by
  obtain ⟨h0,h1⟩ := ht
  unfold leftEnd rightEnd
  refine ⟨sq_nonneg _,?_,?_,?_⟩ <;> nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1),sq_nonneg (1-t),sq_nonneg t]

private lemma top_data {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    closure (moving t)=solid t ∧ interior (solid t)=moving t := by
  rcases eq_or_lt_of_le ht.1 with ht0|ht0
  · rw [←ht0]
    norm_num [moving,solid,leftEnd,rightEnd,closure_Ioo,interior_Icc,
      Set.union_eq_right.mpr (show Icc (0:ℝ) 0 ⊆ Icc 0 1 by intro x h; simp at h; simp [h])]
  rcases eq_or_lt_of_le ht.2 with ht1|ht1
  · rw [ht1]
    norm_num [moving,solid,leftEnd,rightEnd,closure_Ioo,interior_Icc,
      Set.union_eq_left.mpr (show Icc (1:ℝ) 1 ⊆ Icc 0 1 by intro x h; simp at h; simp [h])]
  have ha : 0 < leftEnd t := sq_pos_of_pos ht0
  have hb : rightEnd t < 1 := by dsimp [rightEnd]; nlinarith [sq_pos_of_pos (sub_pos.mpr ht1)]
  have hag : leftEnd t < rightEnd t := by
    dsimp [leftEnd,rightEnd]; nlinarith [mul_pos ht0 (sub_pos.mpr ht1)]
  have hd : Disjoint (Icc 0 (leftEnd t)) (Icc (rightEnd t) 1) :=
    Set.disjoint_left.mpr fun z hz hz' => (not_le_of_gt hag) (hz'.1.trans hz.2)
  constructor
  · simp [moving,solid,closure_union,closure_Ioo ha.ne,closure_Ioo hb.ne]
  · unfold moving solid
    rw [interior_union_of_disjoint_closure (by simpa [isClosed_Icc.closure_eq] using hd),
      interior_Icc,interior_Icc]

private lemma family_moving {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : Family (moving t) := by
  have hne : (moving t).Nonempty := by
    by_cases h : t=0
    · subst t; exact ⟨1/2,Or.inr (by norm_num [rightEnd])⟩
    · exact (Set.nonempty_Ioo.mpr (sq_pos_of_pos (lt_of_le_of_ne ht.1 (Ne.symm h)))).mono Set.subset_union_left
  have hb : Bornology.IsBounded (moving t) := (isBounded_Ioo _ _).union (isBounded_Ioo _ _)
  exact ⟨hne,hb,isOpen_Ioo.union isOpen_Ioo,by rw [(top_data ht).1,(top_data ht).2],
    0,leftEnd t,rightEnd t,1,rfl⟩

private lemma close_solid {s t : ℝ} (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
    hausdorffDist (solid s) (solid t) ≤ 2*dist s t := by
  have oneSide {u v : ℝ} (hu : u∈Icc (0:ℝ) 1) (hv : v∈Icc (0:ℝ) 1) (x) (hx : x∈solid u) :
      ∃ y∈solid v,dist x y ≤ 2*dist u v := by
    have ha : |leftEnd u - leftEnd v|≤2*dist u v := by
      rw [Real.dist_eq,show leftEnd u-leftEnd v=(u-v)*(u+v) by dsimp [leftEnd]; ring,abs_mul,
        abs_of_nonneg (add_nonneg hu.1 hv.1),mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [hu.2,hv.2]) (abs_nonneg _)
    have hb : |rightEnd u - rightEnd v|≤2*dist u v := by
      rw [Real.dist_eq,show rightEnd u-rightEnd v=(u-v)*(2-u-v) by dsimp [rightEnd]; ring,
        abs_mul,abs_of_nonneg (by linarith [hu.2,hv.2] : 0≤2-u-v),mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [hu.1,hv.1]) (abs_nonneg _)
    rcases hx with h|h
    · refine ⟨min x (leftEnd v),Or.inl ⟨le_min h.1 (bounds hv).1,min_le_right _ _⟩,?_⟩
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
      rcases le_total x (leftEnd v) with hl|hl
      · rw [min_eq_left hl,sub_self]; positivity
      · rw [min_eq_right hl]; linarith [h.2,le_abs_self (leftEnd u-leftEnd v)]
    · refine ⟨max x (rightEnd v),Or.inr ⟨le_max_right _ _,max_le h.2 (bounds hv).2.2.2⟩,?_⟩
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (le_max_left _ _))]
      rcases le_total x (rightEnd v) with hl|hl
      · rw [max_eq_right hl]; linarith [h.1,neg_le_abs (rightEnd u-rightEnd v)]
      · rw [max_eq_left hl,sub_self,neg_zero]; positivity
  exact hausdorffDist_le_of_mem_dist (by positivity) (oneSide hs ht)
    (fun x hx => by simpa [dist_comm t s] using oneSide ht hs x hx)

private lemma discontinuity (s : Set ℝ → ℝ) (hs : ∀ G, Family G → s G∈G) :
    ∃ G, Family G ∧ ∃ ε : ℝ, 0<ε ∧ ∀ δ : ℝ, 0<δ →
        ∃ H, Family H ∧ hausdorffDist (closure G) (closure H)<δ ∧ ε≤dist (s G) (s H) := by
  by_contra! h
  let f (t : ℝ) := s (moving t)
  have hcon : ContinuousOn f (Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    obtain ⟨δ,hδ,hc⟩ := h _ (family_moving hx) ε hε
    refine ⟨δ/2,by positivity,?_⟩
    intro t ht htx
    rw [dist_comm]
    apply hc (moving t) (family_moving ht)
    rw [(top_data hx).1,(top_data ht).1]
    have hh := close_solid hx ht
    rw [dist_comm x t] at hh
    linarith
  have hf0 : 0<f 0 := by
    have hh := hs _ (family_moving (t:=0) (by constructor <;> norm_num))
    have hi : f 0 ∈ Ioo 0 1 := by simpa [f,moving,leftEnd,rightEnd] using hh
    exact hi.1
  have hf1 : f 1<1 := by
    have hh := hs _ (family_moving (t:=1) (by constructor <;> norm_num))
    have hi : f 1 ∈ Ioo 0 1 := by norm_num [f,moving,leftEnd,rightEnd] at hh ⊢; exact hh
    exact hi.2
  have hco : ContinuousOn (fun t => t-f t) (Icc 0 1) := continuousOn_id.sub hcon
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) hco
    (show (0:ℝ)∈Icc (0-f 0) (1-f 1) by constructor <;> linarith)
  have ht' : t=f t := by simpa using sub_eq_zero.mp he
  have hm := hs _ (family_moving ht)
  change f t ∈ moving t at hm
  rcases hm with hm|hm
  · linarith [hm.2,(bounds ht).2.1]
  · linarith [hm.1,(bounds ht).2.2.1]

end OMA.S_mo_360301

theorem OMA.solution : type_of% @OMA.S_mo_360301.main := by
  intro s hs
  obtain h := OMA.S_mo_360301.discontinuity s hs
  refine ⟨h,?_⟩
  intro C hC
  obtain ⟨G,hG,ε,hε,hbad⟩ := h
  obtain ⟨H,hH,hD,hd⟩ := hbad (ε/(C+1)) (by positivity)
  refine ⟨G,H,hG,hH,?_⟩
  have he := (lt_div_iff₀ (by linarith : 0<C+1)).mp hD
  nlinarith [Metric.hausdorffDist_nonneg (s:=closure G) (t:=closure H)]
