import OMAStatements.S_mo_310647
import Mathlib.Analysis.SpecificLimits.Basic

open Set Filter Topology TopologicalSpace

namespace BlockExample

/-- Finite rows whose sizes increase without bound. -/
abbrev Cell := (n : ℕ) × Fin (n + 1)

noncomputable def portion (s : Set Cell) (n : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun i : Fin (n + 1) => (⟨n, i⟩ : Cell) ∈ s)).card : ℝ) / (n + 1)

private theorem portion_nonneg (s : Set Cell) (n : ℕ) : 0 ≤ portion s n := by
  unfold portion
  positivity

private theorem portion_mono {s t : Set Cell} (hst : s ⊆ t) (n : ℕ) :
    portion s n ≤ portion t n := by
  classical
  unfold portion
  gcongr


private theorem portion_union (s t : Set Cell) (n : ℕ) :
    portion (s ∪ t) n ≤ portion s n + portion t n := by
  classical
  unfold portion
  rw [← add_div]
  gcongr
  simp only [Set.mem_union, Finset.filter_or]
  exact_mod_cast Finset.card_union_le _ _

/-- Neighborhoods of the extra point contain almost all of every sufficiently large row,
in the sense of limiting relative frequency. -/
noncomputable def rowFilter : Filter Cell where
  sets := {s | Tendsto (portion sᶜ) atTop (𝓝 0)}
  univ_sets := by
    change Tendsto (portion (Set.univ : Set Cell)ᶜ) atTop (𝓝 0)
    apply tendsto_const_nhds.congr
    intro n
    simp [portion]
  sets_of_superset := by
    intro s t hs hst
    exact squeeze_zero (portion_nonneg _) (portion_mono (compl_subset_compl.mpr hst)) hs
  inter_sets := by
    intro s t hs ht
    change Tendsto (portion (s ∩ t)ᶜ) atTop (𝓝 0)
    rw [compl_inter]
    apply squeeze_zero (portion_nonneg _) (portion_union _ _)
    simpa using hs.add ht

universe u

inductive Point : Type u where
  | infinity
  | cell (i : Cell)

instance : TopologicalSpace Point where
  IsOpen u := Point.infinity ∈ u → Point.cell ⁻¹' u ∈ rowFilter
  isOpen_univ := fun _ => univ_mem
  isOpen_inter := fun _ _ hu hv hi => inter_mem (hu hi.1) (hv hi.2)
  isOpen_sUnion := by
    intro S hS h
    obtain ⟨u, hu, hx⟩ := h
    exact mem_of_superset (hS u hu hx) (preimage_mono (subset_sUnion_of_mem hu))

private theorem thin_singleton (i : Cell) : {i}ᶜ ∈ rowFilter := by
  change Tendsto (portion ({i}ᶜ)ᶜ) atTop (𝓝 0)
  rw [compl_compl]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i.1] with n hn
  have h (j : Fin (n+1)) : (⟨n,j⟩ : Cell) ≠ i := fun he => hn.ne' (congrArg Sigma.fst he)
  simp [portion, h]

private theorem open_cell (i : Cell) : IsOpen ({Point.cell i} : Set Point) := by
  intro h
  cases h

instance : T1Space Point where
  t1 x := by
    rw [← isOpen_compl_iff]
    cases x with
    | infinity => exact fun h => False.elim (h rfl)
    | cell i =>
      intro _
      exact mem_of_superset (thin_singleton i) (by intro a ha he; exact ha (Point.cell.inj he))

instance : CompletelyRegularSpace Point := by
  apply CompletelyRegularSpace.of_isTopologicalBasis_clopens
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.isOpen)
  intro x u hxu hu
  cases x with
  | infinity =>
    exact ⟨u, ⟨isOpen_compl_iff.mp (fun h => False.elim (h hxu)), hu⟩, hxu, Subset.rfl⟩
  | cell i =>
    exact ⟨{Point.cell i}, ⟨isClosed_singleton, open_cell i⟩, rfl, singleton_subset_iff.mpr hxu⟩

instance : T35Space Point where
private theorem selector_mem (j : (n : ℕ) → Fin (n + 1)) :
    {i : Cell | i.2 ≠ j i.1} ∈ rowFilter := by
  classical
  change Tendsto (portion _) atTop (𝓝 0)
  convert tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) using 1
  funext n
  simp [portion, Finset.filter_eq']

private def tag (j : (n : ℕ) → Fin (n+1)) : Point → ℕ
  | .infinity => 0
  | .cell ⟨n,i⟩ => if i = j n then n+1 else 0

private theorem continuous_tag (j : (n : ℕ) → Fin (n+1)) : Continuous (tag j) := by
  constructor
  intro u _ h
  apply mem_of_superset (selector_mem j)
  intro ⟨n,i⟩ hi
  change i ≠ j n at hi
  simpa [tag, hi] using (show 0 ∈ u from h)

private theorem finite_compact {K : Set Point} (hK : IsCompact K) : K.Finite := by
  classical
  let R := {n : ℕ | ∃ i, Point.cell ⟨n,i⟩ ∈ K}
  let j : (n : ℕ) → Fin (n+1) := fun n => if h : n ∈ R then h.choose else 0
  have hR : R.Finite := by
    have hfin := (hK.image (continuous_tag j)).finite_of_discrete
    apply (hfin.preimage (f := Nat.succ) Nat.succ_injective.injOn).subset
    intro n hn
    have hj : Point.cell ⟨n,j n⟩ ∈ K := by simpa [j, hn] using hn.choose_spec
    exact ⟨Point.cell ⟨n,j n⟩, hj, by simp [tag]⟩
  let row (n : ℕ) := Set.range (fun i : Fin (n+1) => Point.cell ⟨n,i⟩)
  apply ((hR.biUnion (t := row) (fun _ _ => Set.finite_range _)).insert Point.infinity).subset
  intro x hx
  cases x with
  | infinity => exact Or.inl rfl
  | cell i => exact Or.inr (mem_iUnion₂.mpr ⟨i.1, ⟨i.2,hx⟩, i.2, rfl⟩)
private def rowSet (n : ℕ) : Set Point :=
  Set.range fun i : Fin (n+1) => Point.cell ⟨n,i⟩

private theorem rowClopen (n : ℕ) : IsClopen (rowSet n) := by
  refine ⟨(Set.finite_range _).isClosed, ?_⟩
  rintro ⟨i, hi⟩
  cases hi

private def good (N : ℕ) : Set C(Point, ℝ) :=
  {f | ∀ n ≥ N, ∃ i : Fin (n+1), |f (.cell ⟨n,i⟩) - f .infinity| ≤ 1}

private theorem good_closed (N : ℕ) : IsClosed (good N) := by
  change IsClosed {f : C(Point, ℝ) | ∀ n, ∀ _ : n ≥ N, ∃ i : Fin (n+1), _}
  simp only [ofPred_forall, ofPred_exists]
  apply isClosed_iInter
  intro n
  apply isClosed_iInter
  intro _
  apply isClosed_iUnion_of_finite
  intro i
  exact isClosed_le ((continuous_eval_const _).sub
    (continuous_eval_const _)).abs continuous_const

private theorem good_cover : ⋃ N, good N = univ := by
  classical
  apply eq_univ_of_forall
  intro f
  let u := {x : Point | |f x - f .infinity| < 1}
  have hu : IsOpen u := isOpen_lt (f.continuous.sub continuous_const).abs continuous_const
  have hmem := hu (show Point.infinity ∈ u by simp [u])
  change Tendsto (portion (Point.cell ⁻¹' u)ᶜ) atTop (𝓝 0) at hmem
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hmem.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  refine mem_iUnion.mpr ⟨N, ?_⟩
  intro n hn
  by_contra! hbad
  have hall (i : Fin (n+1)) : (⟨n,i⟩ : Cell) ∈ (Point.cell ⁻¹' u)ᶜ :=
    fun hi => (hbad i).not_ge (le_of_lt hi)
  have hone : portion (Point.cell ⁻¹' u)ᶜ n = 1 := by
    simp [portion, hall, Nat.cast_add, Nat.cast_one]
    positivity
  exact (ne_of_lt (hN n hn)) hone

private noncomputable def bump (f : C(Point,ℝ)) (n : ℕ) : C(Point,ℝ) := by
  classical
  exact ⟨(rowSet n).piecewise (fun _ => f .infinity + 2) f,
    Continuous.piecewise (by simp [(rowClopen n).frontier_eq]) continuous_const f.continuous⟩

private theorem bump_tendsto (f : C(Point,ℝ)) :
    Tendsto (bump f) atTop (𝓝 f) := by
  rw [ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK U _ hU
  have hx (x : Point) : ∀ᶠ n : ℕ in atTop, x ∉ rowSet n := by
    cases x with
    | infinity => exact Eventually.of_forall (by rintro _ ⟨_,h⟩; cases h)
    | cell i =>
      filter_upwards [eventually_gt_atTop i.1] with n hn
      rintro ⟨j, h⟩
      exact hn.ne' (congrArg Sigma.fst (Point.cell.inj h))
  filter_upwards [(finite_compact hK).eventually_all.mpr (fun x _ => hx x)] with n hn
  intro x h
  simpa [bump, hn x h] using hU h

private theorem notPolish : ¬ PolishSpace C(Point.{u},ℝ) := by
  classical
  intro hp
  let := upgradeIsCompletelyMetrizable C(Point.{u},ℝ)
  obtain ⟨N,f,hf⟩ := nonempty_interior_of_iUnion_of_closed good_closed.{u} good_cover.{u}
  have he := (bump_tendsto f).eventually (mem_interior_iff_mem_nhds.mp hf)
  obtain ⟨n,hn⟩ := eventually_atTop.mp he
  let m := max n N
  obtain ⟨i,hi⟩ := hn m (le_max_left _ _) m (le_max_right _ _)
  have hin : Point.cell ⟨m,i⟩ ∈ rowSet.{u} m := ⟨i,rfl⟩
  have hout : Point.infinity ∉ rowSet.{u} m := by rintro ⟨_,h⟩; cases h
  simp [bump, hin, hout] at hi

noncomputable section

def Rows := Cell → ℝ

instance : AddCommGroup Rows := inferInstanceAs (AddCommGroup (Cell → ℝ))

private def clip (a b : ℝ) := min 1 |a-b|

private lemma clip_self (a : ℝ) : clip a a = 0 := by simp [clip]
private lemma clip_comm (a b : ℝ) : clip a b = clip b a := by simp [clip, abs_sub_comm]
private lemma clip_nonneg (a b : ℝ) : 0 ≤ clip a b := le_min (by norm_num) (abs_nonneg _)
private lemma clip_triangle (a b c : ℝ) : clip a c ≤ clip a b + clip b c := by
  have h := abs_sub_le a b c
  have h₁ := abs_nonneg (a-b)
  have h₂ := abs_nonneg (b-c)
  unfold clip
  grind

private def avg (n : ℕ) (v : Fin (n+1) → ℝ) : ℝ := (∑ i, v i) / (n+1)
private lemma avg_mono {n : ℕ} {v w : Fin (n+1) → ℝ} (h : ∀ i, v i ≤ w i) :
    avg n v ≤ avg n w := by unfold avg; gcongr with i; exact h i
private lemma avg_const (n : ℕ) (a : ℝ) : avg n (fun _ => a) = a := by
  simp [avg, nsmul_eq_mul]
  field_simp
private lemma avg_add {n : ℕ} (v w : Fin (n+1) → ℝ) :
    avg n (fun i => v i + w i) = avg n v + avg n w := by simp [avg, Finset.sum_add_distrib, add_div]

private def rowDist (a b : Rows) (n : ℕ) :=
  avg n fun i => clip (a ⟨n,i⟩) (b ⟨n,i⟩)

private lemma row_nonneg (a b : Rows) (n : ℕ) : 0 ≤ rowDist a b n := by
  rw [← avg_const n 0]
  exact avg_mono fun _ => clip_nonneg _ _

private lemma row_le_one (a b : Rows) (n : ℕ) : rowDist a b n ≤ 1 := by
  rw [← avg_const n 1]
  exact avg_mono fun _ => min_le_left _ _

private lemma row_tri (a b c : Rows) (n : ℕ) :
    rowDist a c n ≤ rowDist a b n + rowDist b c n := by
  unfold rowDist
  rw [← avg_add]
  exact avg_mono fun _ => clip_triangle _ _ _

private lemma clip_le_row (a b : Rows) (n : ℕ) (i : Fin (n+1)) :
    clip (a ⟨n,i⟩) (b ⟨n,i⟩) ≤ rowDist a b n * (n+1) := by
  unfold rowDist avg
  rw [div_mul_cancel₀ _ (by positivity)]
  exact Finset.single_le_sum (f := fun j : Fin (n+1) => clip (a ⟨n,j⟩) (b ⟨n,j⟩)) (fun _ _ => clip_nonneg _ _) (Finset.mem_univ i)

private def delta (a b : Rows) := ⨆ n, rowDist a b n

private lemma row_le_delta (a b : Rows) (n : ℕ) : rowDist a b n ≤ delta a b :=
  le_ciSup ⟨1, forall_mem_range.mpr (row_le_one a b)⟩ n

private lemma delta_le {a b : Rows} {d : ℝ} (h : ∀ n, rowDist a b n ≤ d) : delta a b ≤ d :=
  ciSup_le h

instance : MetricSpace Rows where
  dist := delta
  dist_self a := by
    apply le_antisymm (delta_le fun n => ?_) ((row_nonneg a a 0).trans (row_le_delta a a 0))
    simp [rowDist, clip_self, avg_const]
  dist_comm a b := by simp only [delta, rowDist, clip_comm]
  dist_triangle a b c := delta_le fun n => (row_tri a b c n).trans
    (add_le_add (row_le_delta _ _ _) (row_le_delta _ _ _))
  eq_of_dist_eq_zero := by
    intro a b h
    change delta a b = 0 at h
    funext ⟨n,i⟩
    have hc := clip_le_row a b n i
    have hd := row_le_delta a b n
    rw [h] at hd
    have hz := mul_nonpos_of_nonpos_of_nonneg hd (by positivity : 0 ≤ (n:ℝ)+1)
    have hmin := hc.trans hz
    unfold clip at hmin
    rcases min_le_iff.mp hmin with h | h
    · norm_num at h
    · exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
private theorem eval_uc (i : Cell) : UniformContinuous (fun a : Rows => a i) := by
  rw [Metric.uniformContinuous_iff]
  intro ε he
  refine ⟨min 1 ε / (i.1+1), by positivity, ?_⟩
  intro a b hab
  change delta a b < _ at hab
  have hclip := (clip_le_row a b i.1 i.2).trans
    (mul_le_mul_of_nonneg_right (row_le_delta a b i.1) (by positivity))
  have hh := hclip.trans_lt ((lt_div_iff₀ (by positivity)).mp hab)
  rcases min_lt_iff.mp hh with h | h
  · exact False.elim ((not_lt_of_ge (min_le_left _ _)) h)
  · exact (h.trans_le (min_le_right _ _) : |a i - b i| < ε)

private lemma row_pointwise_limit (b : Rows) {u : ℕ → Rows} {a : Rows}
    (h : ∀ i, Tendsto (fun j => u j i) atTop (𝓝 (a i))) (n : ℕ) :
    Tendsto (fun j => rowDist b (u j) n) atTop (𝓝 (rowDist b a n)) := by
  unfold rowDist avg
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro i _
  exact tendsto_const_nhds.min ((tendsto_const_nhds.sub (h ⟨n,i⟩)).abs)

instance : CompleteSpace Rows := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  have hc (i : Cell) : CauchySeq (fun j => u j i) := (eval_uc i).comp_cauchySeq hu
  choose a ha using fun i => cauchySeq_tendsto_of_complete (hc i)
  refine ⟨a, Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hu (ε/2) (half_pos he)
  filter_upwards [eventually_ge_atTop N] with m hm
  refine lt_of_le_of_lt (delta_le fun n => ?_) (half_lt_self he)
  apply le_of_tendsto (row_pointwise_limit (u m) ha n)
  filter_upwards [eventually_ge_atTop N] with k hk
  exact (row_le_delta _ _ _).trans (hN m hm k hk).le

private lemma add_dist (a b c d : Rows) :
    dist (a+b) (c+d) ≤ dist a c + dist b d := by
  apply delta_le
  intro n
  refine le_trans ?_ (add_le_add (row_le_delta a c n) (row_le_delta b d n))
  unfold rowDist
  rw [← avg_add]
  apply avg_mono
  intro i
  change clip (a _ + b _) (c _ + d _) ≤ _
  have h := clip_triangle (a ⟨n,i⟩ + b ⟨n,i⟩) (c ⟨n,i⟩ + b ⟨n,i⟩) (c ⟨n,i⟩ + d ⟨n,i⟩)
  simpa [clip] using h

instance : IsTopologicalAddGroup Rows where
  continuous_add := by
    rw [continuous_iff_continuousAt]
    intro p
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have h₁ := Metric.tendsto_nhds.mp (continuous_fst.tendsto p) (ε/2) (half_pos he)
    have h₂ := Metric.tendsto_nhds.mp (continuous_snd.tendsto p) (ε/2) (half_pos he)
    filter_upwards [h₁,h₂] with q hq hr
    exact (add_dist q.1 q.2 p.1 p.2).trans_lt (by linarith)
  continuous_neg := by
    apply Isometry.continuous
    apply Isometry.of_dist_eq
    intro a b
    change delta (-a) (-b) = delta a b
    unfold delta rowDist
    congr 1
    funext n
    congr 1
    funext i
    change clip (-a _) (-b _) = clip (a _) (b _)
    unfold clip
    rw [show -a ⟨n,i⟩ - -b ⟨n,i⟩ = -(a ⟨n,i⟩ - b ⟨n,i⟩) by ring, abs_neg]
private def bad (a : Rows) (t : ℝ) := {i : Cell | t ≤ |a i|}

open scoped Classical in
private lemma portion_avg (s : Set Cell) (n : ℕ) :
    portion s n = avg n (fun i => if (⟨n,i⟩ : Cell) ∈ s then 1 else 0) := by
  classical
  unfold portion avg
  congr 1
  exact (Finset.sum_boole (R := ℝ) (fun i : Fin (n+1) => (⟨n,i⟩ : Cell) ∈ s) Finset.univ).symm

private lemma energy_upper (a : Rows) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    rowDist a 0 n ≤ t + portion (bad a t) n := by
  classical
  rw [portion_avg]
  nth_rw 1 [← avg_const n t]
  rw [← avg_add]
  apply avg_mono
  intro i
  change min 1 |a ⟨n,i⟩ - 0| ≤ t + _
  rw [sub_zero]
  split_ifs with h
  · linarith [min_le_left 1 |a ⟨n,i⟩|]
  · have hh : |a ⟨n,i⟩| < t := lt_of_not_ge h
    linarith [min_le_right 1 |a ⟨n,i⟩|]

private lemma energy_lower (a : Rows) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    portion (bad a t) n ≤ rowDist a 0 n / min 1 t := by
  classical
  have hm : 0 < min 1 t := lt_min (by norm_num) ht
  rw [le_div_iff₀ hm, portion_avg]
  have hscale (v : Fin (n+1) → ℝ) (s : ℝ) :
      avg n v * s = avg n (fun i => v i * s) := by
    simp only [avg, ← Finset.sum_mul]
    ring
  rw [hscale]
  apply avg_mono
  intro i
  change _ ≤ min 1 |a ⟨n,i⟩ - 0|
  rw [sub_zero]
  split_ifs with h
  · simpa using (min_le_min_left 1 (show t ≤ |a ⟨n,i⟩| from h))
  · simp [abs_nonneg]

private lemma coord_convergence (a : Rows) :
    Tendsto (fun i => a i) rowFilter (𝓝 0) ↔ ∀ t > 0, Tendsto (portion (bad a t)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro _
  change Tendsto (portion {i : Cell | dist (a i) 0 < t}ᶜ) atTop (𝓝 0) ↔ _
  have h : {i : Cell | dist (a i) 0 < t}ᶜ = bad a t := by
    ext i
    simp [bad]
  rw [h]

private def Vanishes (a : Rows) := Tendsto (rowDist a 0) atTop (𝓝 0)

private lemma vanishes_iff (a : Rows) : Vanishes a ↔ Tendsto (fun i => a i) rowFilter (𝓝 0) := by
  rw [coord_convergence]
  constructor
  · intro h t ht
    apply squeeze_zero (portion_nonneg _) (energy_lower a ht)
    simpa using (show Tendsto (rowDist a 0) atTop (𝓝 0) from h).div_const (min 1 t)
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε he
    have hh := (h (ε/2) (half_pos he)).eventually (gt_mem_nhds (half_pos he))
    filter_upwards [hh] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (row_nonneg _ _ _)]
    linarith [energy_upper a (le_of_lt (half_pos he)) n]

private lemma vanishes_closed : IsClosed {a : Rows | Vanishes a} := by
  apply IsSeqClosed.isClosed
  intro u a hu ha
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp ha (ε/2) (half_pos he)).exists
  have hv : Tendsto (rowDist (u k) 0) atTop (𝓝 0) := hu k
  filter_upwards [hv.eventually (gt_mem_nhds (half_pos he))] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (row_nonneg _ _ _)]
  have hd : delta a (u k) < ε/2 := by rwa [dist_comm] at hk
  linarith [row_tri a (u k) 0 n, row_le_delta a (u k) n]
private def V : AddSubgroup Rows where
  carrier := {a | Vanishes a}
  zero_mem' := (vanishes_iff _).mpr (tendsto_const_nhds (x := (0:ℝ)))
  add_mem' := by
    intro a b ha hb
    apply (vanishes_iff _).mpr
    change Tendsto (fun i => a i + b i) _ _
    simpa using ((vanishes_iff a).mp ha).add ((vanishes_iff b).mp hb)
  neg_mem' := by
    intro a ha
    apply (vanishes_iff _).mpr
    change Tendsto (fun i => -a i) _ _
    simpa using ((vanishes_iff a).mp ha).neg

private abbrev Table := (N : ℕ) × ((n : Fin N) → Fin (n.val+1) → ℚ)

private def tabulate (s : Table) : Rows := fun ⟨n,i⟩ =>
  if h : n < s.1 then (s.2 ⟨n,h⟩ i : ℝ) else 0

private theorem separable_V : IsSeparable (V : Set Rows) := by
  classical
  refine ⟨range tabulate, countable_range _, ?_⟩
  intro a ha
  apply Metric.mem_closure_iff.mpr
  intro ε he
  have hv : Vanishes a := ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hv.eventually (gt_mem_nhds (half_pos he)))
  choose q hq using fun i : Cell => exists_rat_near (a i) (half_pos he)
  let s : Table := ⟨N, fun n j => q ⟨n,j⟩⟩
  refine ⟨tabulate s, mem_range_self s, lt_of_le_of_lt (delta_le fun n => ?_) (half_lt_self he)⟩
  by_cases hn : n < N
  · rw [← avg_const n (ε/2)]
    apply avg_mono
    intro i
    change min 1 |a ⟨n,i⟩ - tabulate s ⟨n,i⟩| ≤ ε/2
    simpa [tabulate,s,hn] using (min_le_right 1 |a ⟨n,i⟩ - q ⟨n,i⟩|).trans (hq ⟨n,i⟩).le
  · have hzero (i : Fin (n+1)) : tabulate s ⟨n,i⟩ = 0 := by simp [tabulate,s,hn]
    have h₀ (i : Cell) : (0 : Rows) i = 0 := rfl
    simpa only [rowDist, hzero, h₀] using (hN n (by omega)).le

private instance : PolishSpace V := by
  have : CompleteSpace V := vanishes_closed.completeSpace_coe
  have : SeparableSpace V := separable_V.separableSpace
  infer_instance

private lemma continuous_point_iff (f : Point → ℝ) :
    Continuous f ↔ Tendsto (fun i => f (.cell i)) rowFilter (𝓝 (f .infinity)) := by
  constructor
  · intro hf
    apply (nhds_basis_opens _).tendsto_right_iff.mpr
    rintro u ⟨hx,hu⟩
    exact (hu.preimage hf) hx
  · intro h
    constructor
    intro u hu hx
    exact h (hu.mem_nhds hx)

private def centered (f : C(Point,ℝ)) : Rows := fun i => f (.cell i) - f .infinity

private lemma centered_mem (f : C(Point,ℝ)) : centered f ∈ V := by
  apply (vanishes_iff _).mpr
  simpa [centered] using ((continuous_point_iff _).mp f.continuous).sub
    (tendsto_const_nhds (x := f .infinity))

private def assemble (v : ℝ × V) : C(Point,ℝ) where
  toFun
    | .infinity => v.1
    | .cell i => v.2.val i + v.1
  continuous_toFun := by
    apply (continuous_point_iff _).mpr
    simpa using ((vanishes_iff _).mp v.2.prop).add (tendsto_const_nhds (x := v.1))

private def coords : C(Point,ℝ) ≃+ ℝ × V where
  toFun f := (f .infinity, ⟨centered f, centered_mem f⟩)
  invFun := assemble
  left_inv f := by
    ext x
    cases x <;> simp [assemble, centered]
  right_inv := by
    intro ⟨a,v⟩
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    funext i
    simp [assemble,centered]
  map_add' f g := by
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    funext i
    change (f _ + g _) - (f _ + g _) = (f _ - f _) + (g _ - g _)
    ring

private lemma continuous_assemble : Continuous assemble := by
  rw [ContinuousMap.continuous_compactOpen]
  intro K hK U hU
  have h (x : Point) : Continuous (fun v : ℝ × V => assemble v x) := by
    cases x with
    | infinity => exact continuous_fst
    | cell i => exact ((eval_uc i).continuous.comp (continuous_subtype_val.comp continuous_snd)).add continuous_fst
  have heq : {v : ℝ × V | MapsTo (assemble v) K U} =
      ⋂ x ∈ K, {v | assemble v x ∈ U} := by ext v; simp [MapsTo]
  rw [heq]
  exact (finite_compact hK).isOpen_biInter (fun x _ => hU.preimage (h x))

private theorem finer : ∃ τ : TopologicalSpace C(Point.{u},ℝ),
    τ ≤ ContinuousMap.compactOpen ∧ @IsTopologicalAddGroup C(Point,ℝ) τ inferInstance ∧
    @PolishSpace C(Point,ℝ) τ := by
  refine ⟨induced coords inferInstance, ?_, topologicalAddGroup_induced coords, coords.toEquiv.polishSpace_induced⟩
  have h := induced_mono (g := (coords.{u} : C(Point.{u},ℝ) → ℝ × V))
    (continuous_iff_le_induced.mp continuous_assemble.{u})
  simpa only [induced_compose, Function.comp_def, show ∀ f, assemble (coords.{u} f) = f from coords.left_inv,
    induced_fun_id] using h
end
end BlockExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_310647.main) := by
  intro h
  exact BlockExample.notPolish (h BlockExample.Point BlockExample.finer)

