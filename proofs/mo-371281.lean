import OMAStatements.S_mo_371281
import Mathlib

namespace OMA.MO371281
open Set Filter Metric Topology
open OMA.S_mo_371281

variable {X : Type} [MetricSpace X]

lemma rothberger_menger (h : Rothberger X) : Menger X := by
  intro U hU
  obtain ⟨u, hu, hcov⟩ := h U hU
  refine ⟨fun n => {u n}, fun n => ⟨by simpa using hu n, Set.finite_singleton _⟩, ?_⟩
  simpa using hcov

lemma menger_countable_subcover (h : Menger X) (U : Set (Set X)) (hU : IsOpenCover U) :
    ∃ T : Set (Set X), T.Countable ∧ T ⊆ U ∧ ⋃₀ T = univ := by
  obtain ⟨V, hV, hcov⟩ := h (fun _ => U) (fun _ => hU)
  refine ⟨⋃ n, V n, countable_iUnion (fun n => (hV n).2.countable),
    iUnion_subset (fun n => (hV n).1), ?_⟩
  rw [sUnion_iUnion]; exact hcov

lemma menger_secondCountable (h : Menger X) : SecondCountableTopology X := by
  apply Metric.secondCountable_of_almost_dense_set
  intro ε hε
  have hU : IsOpenCover (Set.range (fun x : X => ball x ε)) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩; exact isOpen_ball
    · exact eq_univ_of_forall (fun x => ⟨ball x ε, ⟨x, rfl⟩, mem_ball_self hε⟩)
  obtain ⟨T, hTc, hTU, hT⟩ := menger_countable_subcover h _ hU
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨∅, countable_empty, fun x => (hX.false x).elim⟩
  choose! c hc using (fun t (ht : t ∈ T) => hTU ht)
  refine ⟨c '' T, hTc.image _, fun x => ?_⟩
  have hx : x ∈ ⋃₀ T := by rw [hT]; trivial
  obtain ⟨t, ht, hxt⟩ := hx
  refine ⟨c t, mem_image_of_mem _ ht, ?_⟩
  have h1 := hc t ht
  simp only at h1
  rw [← h1] at hxt
  exact (mem_ball.1 hxt).le

lemma sigmaCompact_hurewicz (h : IsSigmaCompact (univ : Set X)) : Hurewicz X := by
  obtain ⟨K, hK, hKu⟩ := h
  intro U hU
  have key : ∀ n, ∃ V : Set (Set X), V ⊆ U n ∧ V.Finite ∧
      (⋃ i ∈ Finset.range (n + 1), K i) ⊆ ⋃ v ∈ V, v := by
    intro n
    have hc : IsCompact (⋃ i ∈ Finset.range (n + 1), K i) :=
      (Finset.range (n + 1)).isCompact_biUnion (fun i _ => hK i)
    have h2 := hc.elim_finite_subcover_image (b := U n) (c := id) (fun v hv => (hU n).1 v hv) (by
      intro x _
      have h3 : x ∈ ⋃₀ U n := by rw [(hU n).2]; trivial
      rw [sUnion_eq_biUnion] at h3
      exact h3)
    exact h2
  choose V hVU hVf hVc using key
  refine ⟨V, fun n => ⟨hVU n, hVf n⟩, fun x => ?_⟩
  have hx : x ∈ ⋃ n, K n := by rw [hKu]; trivial
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  filter_upwards [eventually_ge_atTop i] with n hn
  have h4 := hVc n (mem_biUnion (Finset.mem_range.2 (Nat.lt_succ_of_le hn)) hi)
  rw [← sUnion_eq_biUnion] at h4
  exact h4

/-- Sets contained in a sigma-compact set. -/
def Small (A : Set X) : Prop := ∃ S, IsSigmaCompact S ∧ A ⊆ S

/-- The union of all small open sets. -/
def Ugood (X : Type) [MetricSpace X] : Set X := ⋃₀ {W : Set X | IsOpen W ∧ Small W}

lemma small_Ugood [SecondCountableTopology X] : Small (Ugood X) := by
  obtain ⟨T, hTc, hTS, hT⟩ := TopologicalSpace.isOpen_sUnion_countable
    {W : Set X | IsOpen W ∧ Small W} (fun s hs => hs.1)
  choose! S hS using (fun W (hW : W ∈ T) => (hTS hW).2)
  refine ⟨⋃ W ∈ T, S W, isSigmaCompact_biUnion hTc (fun W hW => (hS W hW).1), ?_⟩
  unfold Ugood
  rw [← hT]
  rintro x ⟨W, hW, hxW⟩
  exact mem_biUnion hW ((hS W hW).2 hxW)

lemma not_tb [CompleteSpace X] [SecondCountableTopology X] {W : Set X} (hW : IsOpen W)
    (hne : (W ∩ (Ugood X)ᶜ).Nonempty) : ¬ TotallyBounded (W ∩ (Ugood X)ᶜ) := by
  intro htb
  have hK : IsCompact (closure (W ∩ (Ugood X)ᶜ)) :=
    isCompact_iff_totallyBounded_isComplete.2 ⟨htb.closure, isClosed_closure.isComplete⟩
  obtain ⟨S, hS, hUS⟩ := small_Ugood (X := X)
  have hsmall : Small W := by
    refine ⟨S ∪ closure (W ∩ (Ugood X)ᶜ), ?_, ?_⟩
    · rw [union_eq_iUnion]
      refine isSigmaCompact_iUnion _ (fun b => ?_)
      cases b
      · exact hK.isSigmaCompact
      · exact hS
    · intro x hx
      by_cases hxU : x ∈ Ugood X
      · exact Or.inl (hUS hxU)
      · exact Or.inr (subset_closure ⟨hx, hxU⟩)
  obtain ⟨x, hxW, hxU⟩ := hne
  exact hxU ⟨W, ⟨hW, hsmall⟩, hxW⟩

/-- Open sets meeting the complement of `Ugood`. -/
def Good (W : Set X) : Prop := IsOpen W ∧ (W ∩ (Ugood X)ᶜ).Nonempty

lemma split [CompleteSpace X] [SecondCountableTopology X] (W : {W : Set X // Good W})
    (δ : {δ : ℝ // 0 < δ}) :
    ∃ c : ℕ → {W : Set X // Good W},
      (∀ k, closure (c k).1 ⊆ W.1 ∧ ∀ a ∈ (c k).1, ∀ b ∈ (c k).1, dist a b ≤ δ.1) ∧
      ∀ x : X, ∃ N ∈ 𝓝 x, ∀ k k', (N ∩ (c k).1).Nonempty → (N ∩ (c k').1).Nonempty → k = k' := by
  obtain ⟨W, hW, hne⟩ := W
  obtain ⟨δ, hδ⟩ := δ
  have h := not_tb hW hne
  rw [Metric.totallyBounded_iff] at h
  push Not at h
  obtain ⟨ε, hε, hfin⟩ := h
  have hseq : ∃ y : ℕ → X, (∀ n, y n ∈ W ∩ (Ugood X)ᶜ) ∧
      ∀ m n, m < n → ε ≤ dist (y m) (y n) := by
    apply exists_seq_of_forall_finset_exists (fun z => z ∈ W ∩ (Ugood X)ᶜ)
      (fun a b => ε ≤ dist a b)
    intro s _
    have h5 := hfin (↑s) s.finite_toSet
    rw [Set.not_subset] at h5
    obtain ⟨z, hz, hz'⟩ := h5
    refine ⟨z, hz, fun x hx => ?_⟩
    by_contra hlt
    push Not at hlt
    apply hz'
    refine mem_biUnion (Finset.mem_coe.2 hx) ?_
    rw [mem_ball, dist_comm]; exact hlt
  obtain ⟨y, hy, hsep⟩ := hseq
  have hrad : ∀ k, ∃ r > 0, closedBall (y k) r ⊆ W ∧ r ≤ ε / 4 ∧ r ≤ δ / 2 := by
    intro k
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hW (y k) (hy k).1
    refine ⟨min (ρ / 2) (min (ε / 4) (δ / 2)), by positivity, ?_, ?_, ?_⟩
    · exact (closedBall_subset_ball (by
        have := min_le_left (ρ / 2) (min (ε / 4) (δ / 2)); linarith)).trans hball
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  choose r hr0 hrW hrε hrδ using hrad
  refine ⟨fun k => ⟨ball (y k) (r k), isOpen_ball, ⟨y k, mem_ball_self (hr0 k), (hy k).2⟩⟩,
    fun k => ⟨closure_ball_subset_closedBall.trans (hrW k), ?_⟩, ?_⟩
  · intro a ha b hb
    have h6 := dist_triangle_right a b (y k)
    simp only [mem_ball] at ha hb
    linarith [hrδ k]
  · intro x
    refine ⟨ball x (ε / 4), ball_mem_nhds x (by positivity), ?_⟩
    rintro k k' ⟨z, hzx, hzk⟩ ⟨z', hz'x, hz'k⟩
    by_contra hne
    have hsep' : ε ≤ dist (y k) (y k') := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact hsep k k' h
      · rw [dist_comm]; exact hsep k' k h
    simp only [mem_ball] at hzx hzk hz'x hz'k
    have h1 := dist_triangle4 (y k) z x (y k')
    have h2 := dist_triangle x z' (y k')
    rw [dist_comm (y k) z] at h1
    rw [dist_comm x z'] at h2
    linarith [hrε k, hrε k']

section tree
variable [CompleteSpace X] [SecondCountableTopology X]

/-- The chosen children of a good open set. -/
noncomputable def child (W : {W : Set X // Good W}) (δ : {δ : ℝ // 0 < δ}) :
    ℕ → {W : Set X // Good W} :=
  Classical.choose (split W δ)

lemma child_spec (W : {W : Set X // Good W}) (δ : {δ : ℝ // 0 < δ}) :
    (∀ k, closure (child W δ k).1 ⊆ W.1 ∧
      ∀ a ∈ (child W δ k).1, ∀ b ∈ (child W δ k).1, dist a b ≤ δ.1) ∧
    ∀ x : X, ∃ N ∈ 𝓝 x, ∀ k k', (N ∩ (child W δ k).1).Nonempty →
      (N ∩ (child W δ k').1).Nonempty → k = k' :=
  Classical.choose_spec (split W δ)

/-- The tree of good open sets, indexed by finite sequences (latest choice first). -/
noncomputable def node (root : {W : Set X // Good W}) : List ℕ → {W : Set X // Good W}
  | [] => root
  | k :: s => child (node root s) ⟨(1 / 2 : ℝ) ^ s.length, by positivity⟩ k

lemma node_closure (root : {W : Set X // Good W}) (k : ℕ) (s : List ℕ) :
    closure (node root (k :: s)).1 ⊆ (node root s).1 :=
  ((child_spec (node root s) ⟨(1 / 2 : ℝ) ^ s.length, by positivity⟩).1 k).1

lemma node_sub (root : {W : Set X // Good W}) (k : ℕ) (s : List ℕ) :
    (node root (k :: s)).1 ⊆ (node root s).1 :=
  subset_closure.trans (node_closure root k s)

lemma node_dist (root : {W : Set X // Good W}) (k : ℕ) (s : List ℕ) :
    ∀ a ∈ (node root (k :: s)).1, ∀ b ∈ (node root (k :: s)).1,
      dist a b ≤ (1 / 2 : ℝ) ^ s.length :=
  ((child_spec (node root s) ⟨(1 / 2 : ℝ) ^ s.length, by positivity⟩).1 k).2

lemma node_sep (root : {W : Set X // Good W}) (s : List ℕ) (x : X) :
    ∃ N ∈ 𝓝 x, ∀ k k', (N ∩ (node root (k :: s)).1).Nonempty →
      (N ∩ (node root (k' :: s)).1).Nonempty → k = k' :=
  (child_spec (node root s) ⟨(1 / 2 : ℝ) ^ s.length, by positivity⟩).2 x

/-- Each level of the tree is a discrete family. -/
lemma level_discrete (root : {W : Set X // Good W}) (n : ℕ) (x : X) :
    ∃ N ∈ 𝓝 x, ∀ s s' : List ℕ, s.length = n → s'.length = n →
      (N ∩ (node root s).1).Nonempty → (N ∩ (node root s').1).Nonempty → s = s' := by
  induction n with
  | zero =>
    refine ⟨univ, univ_mem, fun s s' hs hs' _ _ => ?_⟩
    rw [List.length_eq_zero_iff.1 hs, List.length_eq_zero_iff.1 hs']
  | succ n ih =>
    obtain ⟨N, hN, hNd⟩ := ih
    by_cases hex : ∃ s : List ℕ, s.length = n ∧ (N ∩ (node root s).1).Nonempty
    · obtain ⟨s, hs, hsN⟩ := hex
      obtain ⟨N', hN', hsep⟩ := node_sep root s x
      refine ⟨N ∩ N', inter_mem hN hN', ?_⟩
      intro t t' ht ht' htN ht'N
      match t, t', ht, ht', htN, ht'N with
      | k :: u, k' :: u', ht, ht', htN, ht'N =>
        have hu : u.length = n := by simpa using ht
        have hu' : u'.length = n := by simpa using ht'
        have e1 : u = s := by
          apply hNd u s hu hs _ hsN
          obtain ⟨z, hz, hz'⟩ := htN
          exact ⟨z, hz.1, node_sub root k u hz'⟩
        have e2 : u' = s := by
          apply hNd u' s hu' hs _ hsN
          obtain ⟨z, hz, hz'⟩ := ht'N
          exact ⟨z, hz.1, node_sub root k' u' hz'⟩
        subst e1
        subst e2
        have e3 : k = k' := by
          apply hsep k k'
          · obtain ⟨z, hz, hz'⟩ := htN
            exact ⟨z, hz.2, hz'⟩
          · obtain ⟨z, hz, hz'⟩ := ht'N
            exact ⟨z, hz.2, hz'⟩
        rw [e3]
    · refine ⟨N, hN, ?_⟩
      intro t t' ht ht' htN ht'N
      exfalso
      match t, ht, htN with
      | k :: u, ht, htN =>
        apply hex
        refine ⟨u, by simpa using ht, ?_⟩
        obtain ⟨z, hz, hz'⟩ := htN
        exact ⟨z, hz, node_sub root k u hz'⟩

/-- The `m`-th member of the `n`-th cover. -/
def cov (root : {W : Set X // Good W}) (n m : ℕ) : Set X :=
  (closure (⋃ (s : List ℕ) (_ : s.length = n) (k : ℕ) (_ : m ≤ k), (node root (k :: s)).1))ᶜ

lemma cov_mono (root : {W : Set X // Good W}) (n : ℕ) {m m' : ℕ} (h : m ≤ m') :
    cov root n m ⊆ cov root n m' := by
  unfold cov
  apply compl_subset_compl.2
  apply closure_mono
  intro x hx
  simp only [mem_iUnion] at hx ⊢
  obtain ⟨s, hs, k, hk, hx⟩ := hx
  exact ⟨s, hs, k, h.trans hk, hx⟩

lemma cov_cover (root : {W : Set X // Good W}) (n : ℕ) :
    IsOpenCover (Set.range (cov root n)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨m, rfl⟩
    exact isClosed_closure.isOpen_compl
  · refine eq_univ_of_forall (fun x => ?_)
    obtain ⟨N, hN, hNd⟩ := level_discrete root (n + 1) x
    by_cases hex : ∃ t : List ℕ, t.length = n + 1 ∧ (N ∩ (node root t).1).Nonempty
    · obtain ⟨t, ht, htN⟩ := hex
      match t, ht, htN with
      | k0 :: s0, ht, htN =>
        refine ⟨cov root n (k0 + 1), ⟨k0 + 1, rfl⟩, ?_⟩
        intro hx
        obtain ⟨z, hzc, hzN⟩ := mem_closure_iff_nhds.1 hx N hN
        simp only [mem_iUnion] at hzN
        obtain ⟨s, hs, k, hk, hzk⟩ := hzN
        have e := hNd (k :: s) (k0 :: s0) (by simp [hs]) ht ⟨z, hzc, hzk⟩ htN
        have e' : k = k0 := (List.cons.inj e).1
        omega
    · refine ⟨cov root n 0, ⟨0, rfl⟩, ?_⟩
      intro hx
      obtain ⟨z, hzc, hzN⟩ := mem_closure_iff_nhds.1 hx N hN
      simp only [mem_iUnion] at hzN
      obtain ⟨s, hs, k, hk, hzk⟩ := hzN
      exact hex ⟨k :: s, by simp [hs], ⟨z, hzc, hzk⟩⟩

/-- The branch of the tree determined by a sequence of choices. -/
def path (m : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => m n :: path m n

lemma path_length (m : ℕ → ℕ) (n : ℕ) : (path m n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [path, ih]

lemma branch_point (root : {W : Set X // Good W}) (m : ℕ → ℕ) :
    ∃ x : X, ∀ n, x ∈ closure (node root (path m (n + 1))).1 := by
  have hanti : ∀ n, closure (node root (path m (n + 2))).1 ⊆
      closure (node root (path m (n + 1))).1 := fun n =>
    (node_closure root (m (n + 1)) (path m (n + 1))).trans subset_closure
  have hanti' : Antitone (fun n => closure (node root (path m (n + 1))).1) :=
    antitone_nat_of_succ_le hanti
  have hdist : ∀ n, ∀ a ∈ (node root (path m (n + 1))).1, ∀ b ∈ (node root (path m (n + 1))).1,
      dist a b ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    have h1 := node_dist root (m n) (path m n)
    rw [path_length] at h1
    exact h1
  have hbdd : ∀ n, Bornology.IsBounded (closure (node root (path m (n + 1))).1) := by
    intro n
    apply Bornology.IsBounded.closure
    exact Metric.isBounded_iff.2 ⟨_, fun a ha b hb => hdist n a ha b hb⟩
  have hdiam : ∀ n, Metric.diam (closure (node root (path m (n + 1))).1) ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    rw [Metric.diam_closure]
    exact Metric.diam_le_of_forall_dist_le (by positivity) (hdist n)
  have hne := Metric.nonempty_iInter_of_nonempty_biInter
    (s := fun n => closure (node root (path m (n + 1))).1)
    (fun n => isClosed_closure) hbdd
    (by
      intro N
      obtain ⟨z, hz, -⟩ := (node root (path m (N + 1))).2.2
      refine ⟨z, ?_⟩
      simp only [mem_iInter]
      intro n hn
      exact hanti' hn (subset_closure hz))
    (by
      apply squeeze_zero (fun n => Metric.diam_nonneg) hdiam
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  obtain ⟨x, hx⟩ := hne
  exact ⟨x, fun n => mem_iInter.1 hx n⟩

/-- In a complete Menger metric space every point has a small open neighbourhood. -/
lemma Ugood_univ (hM : Menger X) : Ugood X = univ := by
  by_contra hne
  obtain ⟨x0, hx0⟩ := (ne_univ_iff_exists_notMem _).1 hne
  let root : {W : Set X // Good W} := ⟨univ, isOpen_univ, ⟨x0, mem_univ _, hx0⟩⟩
  obtain ⟨V, hV, hcov⟩ := hM (fun n => Set.range (cov root n)) (fun n => cov_cover root n)
  have hbound : ∀ n, ∃ m, ⋃₀ (V n) ⊆ cov root n m := by
    intro n
    choose! idx hidx using (fun v (hv : v ∈ V n) => (hV n).1 hv)
    obtain ⟨M, hM'⟩ := ((hV n).2.image idx).bddAbove
    refine ⟨M, ?_⟩
    rintro x ⟨v, hv, hxv⟩
    have h1 : idx v ≤ M := hM' (mem_image_of_mem _ hv)
    have h2 := hidx v hv
    rw [← h2] at hxv
    exact cov_mono root n h1 hxv
  choose m hm using hbound
  obtain ⟨x, hx⟩ := branch_point root m
  have hxc : x ∈ ⋃ n, ⋃₀ (V n) := by rw [hcov]; trivial
  obtain ⟨n, hn⟩ := mem_iUnion.1 hxc
  have h3 := hm n hn
  apply h3
  refine closure_mono ?_ (hx n)
  intro z hz
  simp only [mem_iUnion]
  exact ⟨path m n, path_length m n, m n, le_rfl, hz⟩

end tree

theorem menger_hurewicz [CompleteSpace X] (hM : Menger X) : Hurewicz X := by
  have := menger_secondCountable hM
  apply sigmaCompact_hurewicz
  obtain ⟨S, hS, hUS⟩ := small_Ugood (X := X)
  rw [Ugood_univ hM] at hUS
  rwa [univ_subset_iff.1 hUS] at hS

end OMA.MO371281

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371281.main) := by
  rintro ⟨X, inst, hc, hRM, hH⟩
  apply hH
  rcases hRM with h | h
  · exact OMA.MO371281.menger_hurewicz (OMA.MO371281.rothberger_menger h)
  · exact OMA.MO371281.menger_hurewicz h
