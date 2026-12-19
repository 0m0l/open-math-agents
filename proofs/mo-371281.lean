import OMAStatements.S_mo_371281

open OMA.S_mo_371281

namespace OMA.P_mo_371281

def IsSigmaCompact {X : Type} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ (⋃ n, K n) = s

lemma menger_of_rothberger {X : Type} [TopologicalSpace X] (hR : Rothberger X) : Menger X := by
  intro U hU
  obtain ⟨u, hu1, hu2⟩ := hR U hU
  refine ⟨fun n => {u n}, fun n => ⟨Set.singleton_subset_iff.mpr (hu1 n), Set.finite_singleton _⟩, ?_⟩
  simpa only [Set.sUnion_singleton] using hu2

lemma separable_of_menger {X : Type} [MetricSpace X] (hM : Menger X) :
    TopologicalSpace.SeparableSpace X := by
  have hcover : ∀ k : ℕ, ∃ C : Set X, C.Countable ∧
      ∀ x : X, ∃ y ∈ C, dist x y < 1 / (k + 1 : ℝ) := by
    intro k
    have hr : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    let U : Set (Set X) := { s | ∃ y : X, s = Metric.ball y (1 / (k + 1 : ℝ)) }
    have hU : IsOpenCover U := by
      refine ⟨?_, ?_⟩
      · rintro s ⟨y, rfl⟩
        exact Metric.isOpen_ball
      · ext x
        simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
        exact ⟨Metric.ball x (1 / (k + 1 : ℝ)), ⟨x, rfl⟩, Metric.mem_ball_self hr⟩
    obtain ⟨V, hV, hVcov⟩ := hM (fun _ => U) (fun _ => hU)
    have hVcnt : (⋃ n, V n).Countable := Set.countable_iUnion (fun n => (hV n).2.countable)
    have hVsub : ∀ s ∈ ⋃ n, V n, ∃ y : X, s = Metric.ball y (1 / (k + 1 : ℝ)) := by
      intro s hs
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hs
      exact (hV n).1 hn
    let center : (⋃ n, V n) → X := fun s => (hVsub s.1 s.2).choose
    refine ⟨Set.range center, ?_, ?_⟩
    · have : Countable (⋃ n, V n) := hVcnt.to_subtype
      exact Set.countable_range center
    · intro x
      have hx : x ∈ ⋃ n, ⋃₀ V n := by rw [hVcov]; trivial
      obtain ⟨n, hx⟩ := Set.mem_iUnion.mp hx
      obtain ⟨s, hsV, hxs⟩ := Set.mem_sUnion.mp hx
      have hsU : s ∈ ⋃ m, V m := Set.mem_iUnion.mpr ⟨n, hsV⟩
      refine ⟨center ⟨s, hsU⟩, ⟨⟨s, hsU⟩, rfl⟩, ?_⟩
      have hspec : s = Metric.ball (center ⟨s, hsU⟩) (1 / (k + 1 : ℝ)) :=
        (hVsub s hsU).choose_spec
      rw [hspec] at hxs
      exact hxs
  choose C hCcnt hCcov using hcover
  refine ⟨⟨⋃ k, C k, Set.countable_iUnion hCcnt, ?_⟩⟩
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨y, hyC, hxy⟩ := hCcov k x
  exact ⟨y, by simpa [Metric.mem_ball, dist_comm] using lt_trans hxy hk, Set.mem_iUnion.mpr ⟨k, hyC⟩⟩

lemma hurewicz_of_isSigmaCompact_univ {X : Type} [TopologicalSpace X]
    (hS : IsSigmaCompact (Set.univ : Set X)) : Hurewicz X := by
  obtain ⟨K, hKcomp, hKcov⟩ := hS
  intro U hU
  have hstep : ∀ n : ℕ, ∃ V : Set (Set X), V ⊆ U n ∧ V.Finite ∧
      (⋃ i ∈ Finset.range (n + 1), K i) ⊆ ⋃₀ V := by
    intro n
    have hLcomp : IsCompact (⋃ i ∈ Finset.range (n + 1), K i) :=
      (Finset.finite_toSet _).isCompact_biUnion (fun i _ => hKcomp i)
    have hcov : (⋃ i ∈ Finset.range (n + 1), K i) ⊆ ⋃ s ∈ U n, s := by
      intro x _
      rw [← Set.sUnion_eq_biUnion, (hU n).2]
      trivial
    obtain ⟨t, htU, htfin, htsub⟩ :=
      hLcomp.elim_finite_subcover_image (fun s hs => (hU n).1 s hs) hcov
    refine ⟨t, htU, htfin, ?_⟩
    simpa only [Set.sUnion_eq_biUnion] using htsub
  choose V hVU hVfin hVcov using hstep
  refine ⟨V, fun n => ⟨hVU n, hVfin n⟩, ?_⟩
  intro x
  have hx : x ∈ ⋃ m, K m := by rw [hKcov]; trivial
  obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hx
  rw [Filter.eventually_atTop]
  refine ⟨m, fun n hn => hVcov n ?_⟩
  exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)) hxm

lemma isSigmaCompact_union {X : Type} [TopologicalSpace X] {s t : Set X}
    (hs : IsSigmaCompact s) (ht : IsSigmaCompact t) : IsSigmaCompact (s ∪ t) := by
  obtain ⟨K, hKc, hKu⟩ := hs
  obtain ⟨L, hLc, hLu⟩ := ht
  refine ⟨fun n => K n ∪ L n, fun n => (hKc n).union (hLc n), ?_⟩
  rw [Set.iUnion_union_distrib, hKu, hLu]

lemma isSigmaCompact_inter_isOpen {X : Type} [MetricSpace X] {s U : Set X}
    (hs : IsSigmaCompact s) (hU : IsOpen U) : IsSigmaCompact (s ∩ U) := by
  obtain ⟨K, hKc, hKu⟩ := hs
  let A : ℕ → Set X := fun k => ⋂ y ∈ Uᶜ, { x : X | 1 / (k + 1 : ℝ) ≤ dist x y }
  have hAclosed : ∀ k, IsClosed (A k) := fun k =>
    isClosed_biInter fun y _ => isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hAunion : (⋃ k, A k) = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
      by_contra hxU
      have h1 : 1 / (k + 1 : ℝ) ≤ dist x x := Set.mem_iInter₂.mp hxk x hxU
      rw [dist_self] at h1
      have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      linarith
    · intro hxU
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      refine Set.mem_iUnion.mpr ⟨k, Set.mem_iInter₂.mpr fun y hy => ?_⟩
      have hyb : y ∉ Metric.ball x ε := fun h => hy (hball h)
      rw [Metric.mem_ball, not_lt, dist_comm] at hyb
      exact le_of_lt (lt_of_lt_of_le hk hyb)
  refine ⟨fun n => K (Nat.unpair n).1 ∩ A (Nat.unpair n).2,
    fun n => (hKc _).inter_right (hAclosed _), ?_⟩
  ext x
  simp only [Set.mem_iUnion, Set.mem_inter_iff]
  constructor
  · rintro ⟨n, hx1, hx2⟩
    refine ⟨?_, ?_⟩
    · rw [← hKu]; exact Set.mem_iUnion.mpr ⟨(Nat.unpair n).1, hx1⟩
    · rw [← hAunion]; exact Set.mem_iUnion.mpr ⟨(Nat.unpair n).2, hx2⟩
  · rintro ⟨hxs, hxU⟩
    rw [← hKu] at hxs
    rw [← hAunion] at hxU
    obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hxs
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxU
    exact ⟨Nat.pair m k, by simpa [Nat.unpair_pair] using And.intro hxm hxk⟩

lemma isSigmaCompact_sUnion_countable {X : Type} [TopologicalSpace X] {T : Set (Set X)}
    (hTc : T.Countable) (hT : ∀ s ∈ T, IsSigmaCompact s) : IsSigmaCompact (⋃₀ T) := by
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · exact ⟨fun _ => ∅, fun _ => isCompact_empty, by simp⟩
  · obtain ⟨g, hg⟩ := hTc.exists_eq_range hTne
    have hK : ∀ i : ℕ, ∃ K : ℕ → Set X, (∀ j, IsCompact (K j)) ∧ (⋃ j, K j) = g i := by
      intro i
      apply hT
      rw [hg]
      exact ⟨i, rfl⟩
    choose K hKc hKu using hK
    refine ⟨fun n => K (Nat.unpair n).1 (Nat.unpair n).2, fun n => hKc _ _, ?_⟩
    ext x
    simp only [Set.mem_iUnion, Set.mem_sUnion]
    constructor
    · rintro ⟨n, hx⟩
      refine ⟨g (Nat.unpair n).1, ?_, ?_⟩
      · rw [hg]; exact ⟨(Nat.unpair n).1, rfl⟩
      · rw [← hKu]; exact Set.mem_iUnion.mpr ⟨(Nat.unpair n).2, hx⟩
    · rintro ⟨s, hsT, hxs⟩
      rw [hg] at hsT
      obtain ⟨i, rfl⟩ := hsT
      rw [← hKu i] at hxs
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxs
      exact ⟨Nat.pair i j, by simpa [Nat.unpair_pair] using hxj⟩

lemma exists_closed_nonempty_not_totallyBounded {X : Type} [MetricSpace X] [CompleteSpace X]
    (hM : Menger X) (hNotH : ¬ Hurewicz X) :
    ∃ F : Set X, IsClosed F ∧ F.Nonempty ∧
      ∀ U : Set X, IsOpen U → (U ∩ F).Nonempty → ¬ TotallyBounded (U ∩ F) := by
  have : TopologicalSpace.SeparableSpace X := separable_of_menger hM
  have : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  let S : Set (Set X) := { U | IsOpen U ∧ IsSigmaCompact U }
  let W : Set X := ⋃₀ S
  have hWopen : IsOpen W := isOpen_sUnion fun U hU => hU.1
  have hWsigma : IsSigmaCompact W := by
    obtain ⟨T, hTc, hTS, hTU⟩ := TopologicalSpace.isOpen_sUnion_countable S (fun U hU => hU.1)
    rw [show W = ⋃₀ T from hTU.symm]
    exact isSigmaCompact_sUnion_countable hTc fun U hU => (hTS hU).2
  let F : Set X := Wᶜ
  have hFclosed : IsClosed F := hWopen.isClosed_compl
  have hFne : F.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    rw [h] at hWsigma
    exact hNotH (hurewicz_of_isSigmaCompact_univ hWsigma)
  refine ⟨F, hFclosed, hFne, ?_⟩
  intro U hU hUFne hTB
  have hclComp : IsCompact (closure (U ∩ F)) :=
    isCompact_iff_totallyBounded_isComplete.mpr ⟨hTB.closure, isClosed_closure.isComplete⟩
  have hclSigma : IsSigmaCompact (closure (U ∩ F)) :=
    ⟨fun _ => closure (U ∩ F), fun _ => hclComp, Set.iUnion_const _⟩
  have hUF_eq : closure (U ∩ F) ∩ U = U ∩ F := by
    ext x
    constructor
    · rintro ⟨hxcl, hxU⟩
      have hxF : x ∈ F := by
        have hsub : closure (U ∩ F) ⊆ F :=
          hFclosed.closure_subset_iff.mpr Set.inter_subset_right
        exact hsub hxcl
      exact ⟨hxU, hxF⟩
    · rintro ⟨hxU, hxF⟩
      exact ⟨subset_closure ⟨hxU, hxF⟩, hxU⟩
  have hUFsigma : IsSigmaCompact (U ∩ F) := by
    rw [← hUF_eq]
    exact isSigmaCompact_inter_isOpen hclSigma hU
  have hUWsigma : IsSigmaCompact (U ∩ W) := by
    rw [Set.inter_comm]
    exact isSigmaCompact_inter_isOpen hWsigma hU
  have hUsigma : IsSigmaCompact U := by
    have hEq : U = (U ∩ W) ∪ (U ∩ F) := by
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, F, Set.mem_compl_iff]
      tauto
    rw [hEq]
    exact isSigmaCompact_union hUWsigma hUFsigma
  have hUW : U ⊆ W := Set.subset_sUnion_of_mem ⟨hU, hUsigma⟩
  obtain ⟨x, hxU, hxF⟩ := hUFne
  exact hxF (hUW hxU)

lemma exists_separated_seq {X : Type} [MetricSpace X] {F : Set X}
    (hF : ∀ U : Set X, IsOpen U → (U ∩ F).Nonempty → ¬ TotallyBounded (U ∩ F))
    {x : X} (hx : x ∈ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ y : ℕ → X, (∀ k, y k ∈ F ∧ dist (y k) x < ε / 2) ∧
      ∀ i j, i ≠ j → δ ≤ dist (y i) (y j) := by
  have hntb : ¬ TotallyBounded (Metric.ball x (ε / 2) ∩ F) :=
    hF (Metric.ball x (ε / 2)) Metric.isOpen_ball ⟨x, Metric.mem_ball_self (half_pos hε), hx⟩
  rw [Metric.totallyBounded_iff] at hntb
  push Not at hntb
  obtain ⟨δ, hδ, hncov⟩ := hntb
  have hstep : ∀ t : Set X, t.Finite →
      ∃ z : X, (z ∈ F ∧ dist z x < ε / 2) ∧ ∀ w ∈ t, δ ≤ dist z w := by
    intro t ht
    have hnot := hncov t ht
    rw [Set.not_subset] at hnot
    obtain ⟨z, ⟨hzb, hzF⟩, hznot⟩ := hnot
    refine ⟨z, ⟨hzF, hzb⟩, ?_⟩
    intro w hw
    by_contra hlt
    push Not at hlt
    exact hznot (Set.mem_biUnion hw hlt)
  let g : ℕ → List X := Nat.rec [] fun _ l =>
    (hstep { z | z ∈ l } l.finite_toSet).choose :: l
  let y : ℕ → X := fun k => (hstep { z | z ∈ g k } (g k).finite_toSet).choose
  have hg_succ : ∀ k, g (k + 1) = y k :: g k := fun _ => rfl
  have hy_mem_g : ∀ i j, i < j → y i ∈ g j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      rw [hg_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · exact List.mem_cons_of_mem _ (ih hlt)
      · exact List.mem_cons_self
  refine ⟨δ, hδ, y, fun k => (hstep { z | z ∈ g k } (g k).finite_toSet).choose_spec.1, ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [dist_comm]
    exact (hstep { z | z ∈ g j } (g j).finite_toSet).choose_spec.2 (y i) (hy_mem_g i j hlt)
  · exact (hstep { z | z ∈ g i } (g i).finite_toSet).choose_spec.2 (y j) (hy_mem_g j i hgt)

def pref (α : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => α n :: pref α n

lemma pref_length (α : ℕ → ℕ) (n : ℕ) : (pref α n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pref, ih]

lemma not_menger_of_closed_not_totallyBounded {X : Type} [MetricSpace X] [CompleteSpace X]
    {F : Set X} (hF_ne : F.Nonempty)
    (hF_ntb : ∀ U : Set X, IsOpen U → (U ∩ F).Nonempty → ¬ TotallyBounded (U ∩ F)) :
    ¬ Menger X := by
  obtain ⟨x₀, hx₀⟩ := hF_ne
  let Node := { p : X × ℝ // p.1 ∈ F ∧ 0 < p.2 }
  let step (v : Node) := exists_separated_seq hF_ntb v.2.1 v.2.2
  let sep (v : Node) : ℝ := (step v).choose
  have hsep_pos : ∀ v, 0 < sep v := fun v => (step v).choose_spec.1
  let chPt (v : Node) : ℕ → X := (step v).choose_spec.2.choose
  have hchPt_prop : ∀ v k, chPt v k ∈ F ∧ dist (chPt v k) v.1.1 < v.1.2 / 2 :=
    fun v k => (step v).choose_spec.2.choose_spec.1 k
  have hchPt_sep : ∀ v i j, i ≠ j → sep v ≤ dist (chPt v i) (chPt v j) :=
    fun v => (step v).choose_spec.2.choose_spec.2
  let chRad (v : Node) : ℝ := min (v.1.2 / 3) (sep v / 3)
  have hchRad_pos : ∀ v, 0 < chRad v := fun v =>
    lt_min (by linarith [v.2.2]) (by linarith [hsep_pos v])
  let node : List ℕ → Node :=
    List.rec ⟨(x₀, 1), hx₀, one_pos⟩ fun k _ prev =>
      ⟨(chPt prev k, chRad prev), (hchPt_prop prev k).1, hchRad_pos prev⟩
  have hnode_cons : ∀ k s, node (k :: s) =
      ⟨(chPt (node s) k, chRad (node s)), (hchPt_prop (node s) k).1, hchRad_pos (node s)⟩ :=
    fun _ _ => rfl
  have hrad_le : ∀ s : List ℕ, (node s).1.2 ≤ (1 / 3 : ℝ) ^ s.length := by
    intro s
    induction s with
    | nil => simp [node]
    | cons k s ih =>
      rw [hnode_cons, List.length_cons, pow_succ]
      have h1 : chRad (node s) ≤ (node s).1.2 / 3 := min_le_left _ _
      linarith
  have hcb_sub : ∀ s k,
      Metric.closedBall (node (k :: s)).1.1 (node (k :: s)).1.2 ⊆
        Metric.ball (node s).1.1 (node s).1.2 := by
    intro s k z hz
    rw [Metric.mem_closedBall, hnode_cons] at hz
    rw [Metric.mem_ball]
    have h1 : chRad (node s) ≤ (node s).1.2 / 3 := min_le_left _ _
    have h2 : dist (chPt (node s) k) (node s).1.1 < (node s).1.2 / 2 := (hchPt_prop (node s) k).2
    have h3 := dist_triangle z (chPt (node s) k) (node s).1.1
    linarith [(node s).2.2]
  have hchild_sep : ∀ s i j, i ≠ j →
      ∀ a ∈ Metric.closedBall (node (i :: s)).1.1 (node (i :: s)).1.2,
      ∀ b ∈ Metric.closedBall (node (j :: s)).1.1 (node (j :: s)).1.2,
      sep (node s) / 3 ≤ dist a b := by
    intro s i j hij a ha b hb
    rw [Metric.mem_closedBall, hnode_cons] at ha hb
    have h1 : chRad (node s) ≤ sep (node s) / 3 := min_le_right _ _
    have h2 : sep (node s) ≤ dist (chPt (node s) i) (chPt (node s) j) :=
      hchPt_sep (node s) i j hij
    have h3 := dist_triangle (chPt (node s) i) a (chPt (node s) j)
    have h4 := dist_triangle a b (chPt (node s) j)
    rw [dist_comm (chPt (node s) i) a] at h3
    linarith
  have hdisj : ∀ n (s₁ s₂ : List ℕ), s₁.length = n → s₂.length = n → s₁ ≠ s₂ →
      Disjoint (Metric.ball (node s₁).1.1 (node s₁).1.2)
               (Metric.ball (node s₂).1.1 (node s₂).1.2) := by
    intro n
    induction n with
    | zero =>
      intro s₁ s₂ h1 h2 hne
      rw [List.length_eq_zero_iff] at h1 h2
      exact absurd (h1.trans h2.symm) hne
    | succ n ih =>
      intro s₁ s₂ h1 h2 hne
      cases s₁ with
      | nil => simp at h1
      | cons k₁ t₁ =>
        cases s₂ with
        | nil => simp at h2
        | cons k₂ t₂ =>
          simp only [List.length_cons, Nat.succ.injEq] at h1 h2
          by_cases ht : t₁ = t₂
          · subst ht
            have hk : k₁ ≠ k₂ := fun h => hne (by rw [h])
            rw [Set.disjoint_left]
            intro z hz1 hz2
            have hd := hchild_sep t₁ k₁ k₂ hk z (Metric.ball_subset_closedBall hz1)
              z (Metric.ball_subset_closedBall hz2)
            rw [dist_self] at hd
            linarith [hsep_pos (node t₁)]
          · exact (ih t₁ t₂ h1 h2 ht).mono
              (Metric.ball_subset_closedBall.trans (hcb_sub t₁ k₁))
              (Metric.ball_subset_closedBall.trans (hcb_sub t₂ k₂))
  have hpref_sub : ∀ α n m, n ≤ m →
      Metric.closedBall (node (pref α m)).1.1 (node (pref α m)).1.2 ⊆
        Metric.closedBall (node (pref α n)).1.1 (node (pref α n)).1.2 := by
    intro α n m hnm
    induction m with
    | zero =>
      have : n = 0 := Nat.eq_zero_of_le_zero hnm
      subst this
      exact Set.Subset.rfl
    | succ m ih =>
      rcases Nat.le_succ_iff.mp hnm with hle | rfl
      · exact ((hcb_sub (pref α m) (α m)).trans Metric.ball_subset_closedBall).trans (ih hle)
      · exact Set.Subset.rfl
  have hcauchy : ∀ α : ℕ → ℕ, CauchySeq (fun n => (node (pref α n)).1.1) := by
    intro α
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hpow : Filter.Tendsto (fun n : ℕ => (1 / 3 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [Metric.tendsto_atTop] at hpow
    obtain ⟨N, hN⟩ := hpow (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm k hk => ?_⟩
    have hm' : (node (pref α m)).1.1 ∈
        Metric.closedBall (node (pref α N)).1.1 (node (pref α N)).1.2 :=
      hpref_sub α N m hm (Metric.mem_closedBall_self (le_of_lt (node _).2.2))
    have hk' : (node (pref α k)).1.1 ∈
        Metric.closedBall (node (pref α N)).1.1 (node (pref α N)).1.2 :=
      hpref_sub α N k hk (Metric.mem_closedBall_self (le_of_lt (node _).2.2))
    rw [Metric.mem_closedBall] at hm' hk'
    have hrN : (node (pref α N)).1.2 ≤ (1 / 3 : ℝ) ^ N := by
      simpa [pref_length] using hrad_le (pref α N)
    have hN' : (1 / 3 : ℝ) ^ N < ε / 2 := by
      have h0 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
      exact h0
    have htri := dist_triangle (node (pref α m)).1.1 (node (pref α N)).1.1 (node (pref α k)).1.1
    rw [dist_comm (node (pref α N)).1.1 (node (pref α k)).1.1] at htri
    linarith
  let f : (ℕ → ℕ) → X := fun α => (cauchySeq_tendsto_of_complete (hcauchy α)).choose
  have hf_tendsto : ∀ α, Filter.Tendsto (fun n => (node (pref α n)).1.1) Filter.atTop (nhds (f α)) :=
    fun α => (cauchySeq_tendsto_of_complete (hcauchy α)).choose_spec
  have hf_mem_cb : ∀ α n, f α ∈ Metric.closedBall (node (pref α n)).1.1 (node (pref α n)).1.2 := by
    intro α n
    refine Metric.isClosed_closedBall.mem_of_tendsto (hf_tendsto α) ?_
    rw [Filter.eventually_atTop]
    exact ⟨n, fun m hm => hpref_sub α n m hm (Metric.mem_closedBall_self (le_of_lt (node _).2.2))⟩
  have hf_mem_ball : ∀ α n, f α ∈ Metric.ball (node (pref α n)).1.1 (node (pref α n)).1.2 :=
    fun α n => hcb_sub (pref α n) (α n) (hf_mem_cb α (n + 1))
  have hC_closed : IsClosed (Set.range f) := by
    refine IsSeqClosed.isClosed ?_
    intro u y hu hy
    have hα : ∀ m, ∃ α : ℕ → ℕ, f α = u m := fun m => hu m
    choose α hαeq using hα
    have hy' : Filter.Tendsto (fun m => f (α m)) Filter.atTop (nhds y) := by
      simpa only [hαeq] using hy
    have hstab : ∀ n : ℕ, ∃ s : List ℕ, s.length = n ∧
        ∀ᶠ m in Filter.atTop, pref (α m) n = s := by
      intro n
      induction n with
      | zero => exact ⟨[], rfl, Filter.Eventually.of_forall fun _ => rfl⟩
      | succ n ih =>
        obtain ⟨t, htlen, hteq⟩ := ih
        rw [Filter.eventually_atTop] at hteq
        obtain ⟨N₁, hN₁⟩ := hteq
        have hδ : 0 < sep (node t) / 6 := by linarith [hsep_pos (node t)]
        rw [Metric.tendsto_atTop] at hy'
        obtain ⟨N₂, hN₂⟩ := hy' (sep (node t) / 6) hδ
        let M := max N₁ N₂
        refine ⟨α M n :: t, by simp [htlen], ?_⟩
        rw [Filter.eventually_atTop]
        refine ⟨M, fun m hm => ?_⟩
        have hmt : pref (α m) n = t := hN₁ m (le_trans (le_max_left _ _) hm)
        have hMt : pref (α M) n = t := hN₁ M (le_max_left _ _)
        have hkeq : α m n = α M n := by
          by_contra hne
          have ha : f (α m) ∈ Metric.closedBall (node (α m n :: t)).1.1 (node (α m n :: t)).1.2 := by
            simpa only [pref, hmt] using hf_mem_cb (α m) (n + 1)
          have hb : f (α M) ∈ Metric.closedBall (node (α M n :: t)).1.1 (node (α M n :: t)).1.2 := by
            simpa only [pref, hMt] using hf_mem_cb (α M) (n + 1)
          have hsep_ab : sep (node t) / 3 ≤ dist (f (α m)) (f (α M)) :=
            hchild_sep t (α m n) (α M n) hne _ ha _ hb
          have h1 : dist (f (α m)) y < sep (node t) / 6 := hN₂ m (le_trans (le_max_right _ _) hm)
          have h2 : dist (f (α M)) y < sep (node t) / 6 := hN₂ M (le_max_right _ _)
          have htri := dist_triangle (f (α m)) y (f (α M))
          rw [dist_comm y (f (α M))] at htri
          linarith
        simp only [pref, hmt, hkeq]
    choose S hSlen hSev using hstab
    have hScons : ∀ n, ∃ k, S (n + 1) = k :: S n := by
      intro n
      have hboth := (hSev n).and (hSev (n + 1))
      obtain ⟨m, hm1, hm2⟩ := hboth.exists
      exact ⟨α m n, by rw [← hm2, pref, hm1]⟩
    choose β hβeq using hScons
    have hpref_β : ∀ n, pref β n = S n := by
      intro n
      induction n with
      | zero =>
        exact (List.length_eq_zero_iff.mp (hSlen 0)).symm
      | succ n ih =>
        rw [pref, ih, ← hβeq n]
    have hy_cb : ∀ n, y ∈ Metric.closedBall (node (pref β n)).1.1 (node (pref β n)).1.2 := by
      intro n
      refine Metric.isClosed_closedBall.mem_of_tendsto hy' ?_
      refine (hSev n).mono fun m hm => ?_
      rw [hpref_β n, ← hm]
      exact hf_mem_cb (α m) n
    have hy_eq : y = f β := by
      refine eq_of_forall_dist_le fun ε hε => ?_
      have hpow : Filter.Tendsto (fun n : ℕ => (1 / 3 : ℝ) ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      rw [Metric.tendsto_atTop] at hpow
      obtain ⟨N, hN⟩ := hpow (ε / 2) (half_pos hε)
      have h1 : dist y (node (pref β N)).1.1 ≤ (node (pref β N)).1.2 := hy_cb N
      have h2 : dist (f β) (node (pref β N)).1.1 ≤ (node (pref β N)).1.2 := hf_mem_cb β N
      have hrN : (node (pref β N)).1.2 ≤ (1 / 3 : ℝ) ^ N := by
        simpa [pref_length] using hrad_le (pref β N)
      have hN' : (1 / 3 : ℝ) ^ N < ε / 2 := by
        have h0 := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
        exact h0
      have htri := dist_triangle y (node (pref β N)).1.1 (f β)
      rw [dist_comm (node (pref β N)).1.1 (f β)] at htri
      linarith
    exact ⟨β, hy_eq.symm⟩
  intro hM
  let C : Set X := Set.range f
  let U : ℕ → Set (Set X) := fun n =>
    {Cᶜ} ∪ { s | ∃ l : List ℕ, l.length = n + 1 ∧ s = Metric.ball (node l).1.1 (node l).1.2 }
  have hU : ∀ n, IsOpenCover (U n) := by
    intro n
    refine ⟨?_, ?_⟩
    · rintro s (rfl | ⟨l, _, rfl⟩)
      · exact hC_closed.isOpen_compl
      · exact Metric.isOpen_ball
    · ext x
      simp only [Set.mem_sUnion, Set.mem_univ, iff_true]
      by_cases hx : x ∈ C
      · obtain ⟨α, rfl⟩ := hx
        exact ⟨Metric.ball (node (pref α (n + 1))).1.1 (node (pref α (n + 1))).1.2,
          Or.inr ⟨pref α (n + 1), pref_length α (n + 1), rfl⟩, hf_mem_ball α (n + 1)⟩
      · exact ⟨Cᶜ, Or.inl rfl, hx⟩
  obtain ⟨V, hV, hVcov⟩ := hM U hU
  have havoid : ∀ n (s : List ℕ), s.length = n →
      ∃ k : ℕ, Metric.ball (node (k :: s)).1.1 (node (k :: s)).1.2 ∉ V n := by
    intro n s hs
    let g : ℕ → Set X := fun k => Metric.ball (node (k :: s)).1.1 (node (k :: s)).1.2
    have hginj : Function.Injective g := by
      intro k₁ k₂ hEq
      by_contra hne
      have hd : Disjoint (g k₁) (g k₂) :=
        hdisj (n + 1) (k₁ :: s) (k₂ :: s) (by simp [hs]) (by simp [hs]) (by simp [hne])
      have hmem : (node (k₁ :: s)).1.1 ∈ g k₁ := Metric.mem_ball_self (node (k₁ :: s)).2.2
      exact Set.disjoint_left.mp hd hmem (hEq ▸ hmem)
    have hfin : (g ⁻¹' V n).Finite := (hV n).2.preimage hginj.injOn
    obtain ⟨k, hk⟩ := hfin.exists_notMem
    exact ⟨k, hk⟩
  let L : (n : ℕ) → { s : List ℕ // s.length = n } :=
    Nat.rec ⟨[], rfl⟩ fun n prev =>
      ⟨(havoid n prev.1 prev.2).choose :: prev.1, by simp [prev.2]⟩
  let β : ℕ → ℕ := fun n => (havoid n (L n).1 (L n).2).choose
  have hpref_L : ∀ n, pref β n = (L n).1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [pref, ih]; rfl
  have hfβ_cov : f β ∈ ⋃ n, ⋃₀ V n := by rw [hVcov]; trivial
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hfβ_cov
  obtain ⟨S, hSV, hfβS⟩ := Set.mem_sUnion.mp hn
  rcases (hV n).1 hSV with rfl | ⟨l, hllen, rfl⟩
  · exact hfβS ⟨β, rfl⟩
  · have hmem1 : f β ∈ Metric.ball (node (pref β (n + 1))).1.1 (node (pref β (n + 1))).1.2 :=
      hf_mem_ball β (n + 1)
    have hleq : l = pref β (n + 1) := by
      by_contra hne
      have hd := hdisj (n + 1) l (pref β (n + 1)) hllen (pref_length β (n + 1)) hne
      exact Set.disjoint_left.mp hd hfβS hmem1
    rw [hleq, hpref_L (n + 1)] at hSV
    exact (havoid n (L n).1 (L n).2).choose_spec hSV

end OMA.P_mo_371281

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371281.main) := by
  rintro ⟨X, _, hComp, hRM, hNotH⟩
  have hM : Menger X := hRM.elim OMA.P_mo_371281.menger_of_rothberger id
  obtain ⟨F, _, hFne, hFntb⟩ :=
    OMA.P_mo_371281.exists_closed_nonempty_not_totallyBounded hM hNotH
  exact OMA.P_mo_371281.not_menger_of_closed_not_totallyBounded hFne hFntb hM
