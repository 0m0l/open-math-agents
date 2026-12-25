import OMAStatements.S_mo_107212

/-!
# Finite jet tests and pruning to reconstruct a biholomorphism

Source: https://mathoverflow.net/questions/107212
Credit: @asieke. Question by Ahmed Sulejmani.

On balls of triple radius in a domain we apply the Schwarz lemma
to the map, then to the difference of two translates. This gives a
Lipschitz bound on the whole first jet on the smaller ball. Taylor
remainders and inverse consistency become finite inequalities.

A tree node stores accuracy constraints on every earlier table.
The pruning step uses just the feasibility bits of these finite tests.
A path through the surviving nodes determines the values and first jets.
All inequalities pass to the limit, first for sample points, then on
the whole domains. In particular the output is forced to have a complex
derivative at every point and the two maps are mutually inverse.
The evaluation estimate below gives finite accuracy certificates once
the relevant digits have been obtained.
-/

open Set Metric Filter Topology
open OMA.S_mo_107212
noncomputable section
namespace JetReconstruction

variable {d : ℕ} {a : Grid d} {U V : Set (E d)} {x y z : E d}
variable {P : List ℕ → Prop} {s : List ℕ} {f g : E d → E d}

variable {r L : ℝ} {c : E d}
lemma good_of_survives (h : survives P s) : P s := by
  by_contra hn
  apply h (Order.succ (0:Ordinal.{0}))
  rw [transfiniteIterate_succ _ _ _ (not_isMax _)]
  exact Or.inr (Or.inl hn)

lemma survives_child (h : survives P s) : survives P (s ++ [digit P s]) := by
  apply Nat.sInf_mem (s := {n | survives P (s ++ [n])})
  by_contra he
  have hd (n : ℕ) : ∃ o : Ordinal.{0}, s ++ [n] ∈ transfiniteIterate (prune P) o ∅ := by
    by_contra! hh
    exact he ⟨n,hh⟩
  choose o ho using hd
  apply h (Order.succ (⨆ n, o n))
  rw [transfiniteIterate_succ _ _ _ (not_isMax _)]
  refine Or.inr (Or.inr fun n => ?_)
  exact monotone_transfiniteIterate (prune P) ∅ (fun _ => subset_union_left)
    (Ordinal.le_iSup o n) (ho n)

lemma path_survives {β : ℕ → ℕ} (hβ : ∀ n, P ((List.range n).map β)) :
    survives P [] := by
  have hn (o : Ordinal.{0}) (n : ℕ) :
      (List.range n).map β ∉ transfiniteIterate (prune P) o ∅ := by
    induction o using SuccOrder.limitRecOn generalizing n with
    | isMin o ho => rw [ho.eq_bot,transfiniteIterate_bot]; simp
    | succ o ho ih =>
      rw [transfiniteIterate_succ _ _ _ ho]
      rintro (hs | hh | hh)
      · exact ih n hs
      · exact hh (hβ n)
      · apply ih (n+1)
        simpa only [List.range_succ,List.map_append,List.map_singleton] using hh (β n)
    | isSuccLimit o ho ih =>
      rw [transfiniteIterate_limit _ _ _ ho,iSup_eq_iUnion]
      rintro he
      obtain ⟨⟨j,hj⟩,hj'⟩ := mem_iUnion.1 he
      exact ih j hj n hj'
  exact fun o => hn o 0

lemma walk_succ (P : List ℕ → Prop) (n : ℕ) :
    walk P (n+1) = walk P n ++ [code P n] := by
  rw [walk, Function.iterate_succ_apply']
  rfl

lemma walk_range (P : List ℕ → Prop) (n : ℕ) :
    walk P n = (List.range n).map (code P) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk_succ,ih,List.range_succ,List.map_append,List.map_singleton]

lemma path_choice (h : survives P []) (n : ℕ) : P ((List.range n).map (code P)) := by
  have hs (k : ℕ) : survives P (walk P k) := by
    induction k with
    | zero => exact h
    | succ k ih => rw [walk_succ]; exact survives_child ih
  rw [← walk_range]
  exact good_of_survives (hs n)

lemma grid_exists (d : ℕ) : ∃ a : Grid d, Full a := by
  exact ⟨⟨TopologicalSpace.denseSeq _,fun _ => TopologicalSpace.denseSeq _⟩,
    TopologicalSpace.denseRange_denseSeq _,fun _ => TopologicalSpace.denseRange_denseSeq _⟩

lemma rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity

lemma rad_lim : Tendsto rad atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma near_lim (ha : Full a) (x : E d) :
    Tendsto (fun n => a.p (near a x n)) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [rad_lim.eventually (gt_mem_nhds hε)] with n hn
  rw [dist_comm]
  exact lt_trans (show dist x (a.p (near a x n)) < rad n from
    Nat.sInf_mem (s:={i | dist x (a.p i) < rad n})
      (Metric.denseRange_iff.mp ha.1 x _ (rad_pos n))) hn

lemma chart_open (a : Grid d) (U : Set (E d)) (k : ℕ) : IsOpen (chart a U k) := by
  unfold chart
  by_cases h : closedBall (a.p k.unpair.1) (3 * rad k.unpair.2) ⊆ U
  · simp only [h,and_true]
    exact isOpen_ball
  · simp [h]

lemma tile_closed (a : Grid d) (U : Set (E d)) (k : ℕ) : IsClosed (tile a U k) := by
  unfold tile
  by_cases h : closedBall (a.p k.unpair.1) (3 * rad k.unpair.2) ⊆ U
  · simp only [h,and_true]
    exact isClosed_closedBall
  · simp [h]

lemma chart_cover (ha : Full a) (hU : IsOpen U) (hx : x ∈ U) :
    ∃ k, x ∈ chart a U k := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨n,hn⟩ := (rad_lim.eventually (gt_mem_nhds (show 0 < r/4 by positivity))).exists
  obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp ha.1 x _ (rad_pos n)
  refine ⟨Nat.pair i n,?_⟩
  simp only [chart,mem_ofPred_eq,Nat.unpair_pair]
  refine ⟨hi,fun y hy => hs ?_⟩
  change rad n < r / 4 at hn
  rw [mem_closedBall] at hy
  rw [mem_ball]
  linarith [dist_triangle_right y x (a.p i)]

lemma chart_tile {k : ℕ} (hx : x ∈ chart a U k) : x ∈ tile a U k :=
  ⟨ball_subset_closedBall hx.1,hx.2⟩

lemma tile_sub {k : ℕ} : tile a U k ⊆ U :=
  fun _ hx => hx.2 (closedBall_subset_closedBall (by linarith [rad_pos k.unpair.2]) hx.1)

lemma chart_sub {k : ℕ} : chart a U k ⊆ U :=
  fun _ hx => tile_sub (chart_tile hx)

lemma safe_sub {b : ℕ} : safe a U b ⊆ U := by
  intro x hx
  obtain ⟨k,_,hk⟩ := mem_iUnion₂.mp hx
  exact tile_sub hk

lemma safe_mono {b c : ℕ} (h : b ≤ c) : safe a U b ⊆ safe a U c := by
  intro x hx
  obtain ⟨k,hk,ht⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨k,hk.trans h,ht⟩

lemma safe_closed (a : Grid d) (U : Set (E d)) (b : ℕ) : IsClosed (safe a U b) :=
  (finite_Iic b).isClosed_biUnion fun k _ => tile_closed a U k

lemma safe_cover {K : Set (E d)} (ha : Full a) (hU : IsOpen U) (hK : IsCompact K)
    (hs : K ⊆ U) : ∃ b, K ⊆ safe a U b := by
  have hh : K ⊆ ⋃ k, chart a U k := fun _ hx =>
    mem_iUnion.mpr (chart_cover ha hU (hs hx))
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover _ (chart_open a U) hh
  refine ⟨t.sup id,fun x hx => ?_⟩
  obtain ⟨k,hk,ht'⟩ := mem_iUnion₂.mp (ht hx)
  exact mem_iUnion₂.mpr ⟨k,Finset.le_sup (f:=id) hk,chart_tile ht'⟩


lemma add_small (hx : x ∈ ball c r) (hz : z ∈ ball (0:E d) r) :
    x+z ∈ ball c (2*r) := by
  rw [mem_ball] at *
  have hd : dist (x+z) x = dist z 0 := by simp
  linarith [dist_triangle (x+z) x c]

lemma first_bound (hr : 0 < r) (hf : DifferentiableOn ℂ f U)
    (hu : closedBall c (3*r) ⊆ U) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ ball c (2*r), ∀ y ∈ ball c (2*r),
      dist (f x) (f y) ≤ L * dist x y := by
  obtain ⟨M,hM⟩ := (isCompact_closedBall c (3*r)).exists_bound_of_continuousOn
    (hf.continuousOn.mono hu)
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM c (mem_closedBall_self (by positivity)))
  have sub : ball c (2*r) ⊆ closedBall c (3*r) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hd (x : E d) (hx : x ∈ ball c (2*r)) : DifferentiableAt ℂ f x :=
    hf.differentiableAt (mem_of_superset (isOpen_ball.mem_nhds hx) (sub.trans hu))
  have hb (x : E d) (hx : x ∈ ball c (2*r)) : ‖fderiv ℂ f x‖ ≤ (2*M)/r := by
    have ht : ball x r ⊆ closedBall c (3*r) := by
      intro z hz
      rw [mem_ball] at hx hz
      rw [mem_closedBall]
      linarith [dist_triangle z x c]
    refine Complex.norm_fderiv_le_div_of_mapsTo_ball (hf.mono (ht.trans hu)) ?_ hr
    intro z hz
    rw [mem_closedBall,dist_eq_norm_sub]
    linarith [norm_sub_le (f z) (f x), hM z (ht hz), hM x (sub hx)]
  refine ⟨2*M/r,by positivity,fun x hx y hy => ?_⟩
  rw [dist_eq_norm_sub,dist_eq_norm_sub]
  exact (convex_ball c (2*r)).norm_image_sub_le_of_norm_fderiv_le hd hb hy hx

lemma shift_deriv (hx : x ∈ ball c r) (hz : z ∈ ball (0:E d) r)
    (hf : DifferentiableOn ℂ f U) (hu : closedBall c (3*r) ⊆ U) :
    HasFDerivAt (fun w => f (x+w)) (fderiv ℂ f (x+z)) z := by
  have hr := dist_nonneg.trans_lt (mem_ball.mp hx)
  have sub : ball c (2*r) ⊆ U :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hu)
  have hd := hf.differentiableAt (mem_of_superset (isOpen_ball.mem_nhds (add_small hx hz)) sub)
  simpa only [Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using
    hd.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜:=ℂ) z).const_add x)

lemma second_bound (hr : 0 < r) (hf : DifferentiableOn ℂ f U)
    (hu : closedBall c (3*r) ⊆ U)
    (hb : ∀ x ∈ ball c (2*r), ∀ y ∈ ball c (2*r), dist (f x) (f y) ≤ L * dist x y)
    (hx : x ∈ ball c r) (hy : y ∈ ball c r) :
    dist (fderiv ℂ f x) (fderiv ℂ f y) ≤ (2*L/r) * dist x y := by
  let h := fun z => f (x+z) - f (y+z)
  have hd (z : E d) (hz : z ∈ ball (0:E d) r) :
      HasFDerivAt h (fderiv ℂ f (x+z) - fderiv ℂ f (y+z)) z :=
    (shift_deriv hx hz hf hu).sub (shift_deriv hy hz hf hu)
  have he (z : E d) (hz : z ∈ ball (0:E d) r) : ‖h z‖ ≤ L * dist x y := by
    simpa only [h,← dist_eq_norm_sub,dist_add_right] using
      hb _ (add_small hx hz) _ (add_small hy hz)
  have hm : MapsTo h (ball 0 r) (closedBall (h 0) (2*L*dist x y)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm_sub]
    linarith [norm_sub_le (h z) (h 0),he z hz,he 0 (mem_ball_self hr)]
  have hp := Complex.norm_fderiv_le_div_of_mapsTo_ball
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) hm hr
  rw [(hd 0 (mem_ball_self hr)).fderiv,add_zero,add_zero] at hp
  rw [dist_eq_norm_sub,div_mul_eq_mul_div]
  exact hp


def jet (f : E d → E d) (x : E d) : Jet d := (f x,fderiv ℂ f x)

lemma jet_control (hr : 0 < r) (hf : DifferentiableOn ℂ f U)
    (hu : closedBall c (3*r) ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ ball c r, ∀ y ∈ ball c r,
      dist (jet f x) (jet f y) ≤ C * dist x y := by
  obtain ⟨L,hL,hb⟩ := first_bound hr hf hu
  have sub : ball c r ⊆ ball c (2*r) := ball_subset_ball (by linarith)
  refine ⟨max L (2*L/r),hL.trans (le_max_left _ _),fun x hx y hy => ?_⟩
  rw [Prod.dist_eq]
  exact max_le ((hb x (sub hx) y (sub hy)).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg))
    ((second_bound hr hf hu hb hx hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))

lemma jet_taylor (hr : 0 < r) (hf : DifferentiableOn ℂ f U)
    (hu : closedBall c (3*r) ⊆ U) (hL : 0 ≤ L)
    (hb : ∀ x ∈ ball c r, ∀ y ∈ ball c r, dist (jet f x) (jet f y) ≤ L * dist x y)
    (hx : x ∈ ball c r) (hy : y ∈ ball c r) :
    ‖f y - f x - fderiv ℂ f x (y-x)‖ ≤ L * dist y x ^ 2 := by
  have hseg := (convex_ball c r).segment_subset hx hy
  have hsub : ball c r ⊆ U :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hu)
  have hd (z : E d) (hz : z ∈ segment ℝ x y) : DifferentiableAt ℂ f z :=
    hf.differentiableAt (mem_of_superset (isOpen_ball.mem_nhds (hseg hz)) hsub)
  have hball : segment ℝ x y ⊆ closedBall x (dist y x) :=
    (convex_closedBall x _).segment_subset (mem_closedBall_self dist_nonneg) (mem_closedBall.2 le_rfl)
  have hp (z : E d) (hz : z ∈ segment ℝ x y) :
      ‖fderiv ℂ f z - fderiv ℂ f x‖ ≤ L * dist y x := by
    have h := hb z (hseg hz) x hx
    rw [Prod.dist_eq] at h
    rw [← dist_eq_norm_sub]
    exact (max_le_iff.mp h).2.trans (mul_le_mul_of_nonneg_left (hball hz) hL)
  rw [sq,← mul_assoc,dist_eq_norm_sub]
  exact (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le' hd
    (by simpa only [dist_eq_norm_sub] using hp) (left_mem_segment _ _ _) (right_mem_segment _ _ _)

lemma test_real (ha : Full a) (hV : IsOpen V) (hf : DifferentiableOn ℂ f U)
    (hm : MapsTo f U V) (hinv : LeftInvOn f g V) (k : ℕ) :
    ∃ N : ℕ, ∀ b ≥ N, ∀ i j, test a U V k i j b (jet f (a.p i))
      (jet f (a.p j)) (jet g (a.p j)) := by
  let c := a.p k.unpair.1
  let r := rad k.unpair.2
  have hr : 0 < r := rad_pos _
  by_cases hu : closedBall c (3*r) ⊆ U
  · obtain ⟨L,hL,hb⟩ := jet_control hr hf hu
    obtain ⟨M,hM⟩ := exists_nat_gt L
    obtain ⟨C,hC⟩ := safe_cover ha hV
      ((isCompact_closedBall c (3*r)).image_of_continuousOn (hf.continuousOn.mono hu))
      (image_subset_iff.mpr (fun _ hx => hm (hu hx)))
    refine ⟨max M C,fun b h i j hi => ?_⟩
    have hL' : L ≤ (b:ℝ) :=
      hM.le.trans (Nat.cast_le.mpr ((le_max_left _ _).trans h))
    have hmem : a.p i ∈ closedBall c (3*r) :=
      closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hi.1)
    refine ⟨safe_mono ((le_max_right M C).trans h) (hC (mem_image_of_mem f hmem)),?_,?_⟩
    · intro hj
      exact ⟨(hb _ hi.1 _ hj.1).trans (mul_le_mul_of_nonneg_right hL' dist_nonneg),
        (jet_taylor hr hf hu hL hb hi.1 hj.1).trans
          (mul_le_mul_of_nonneg_right hL' (sq_nonneg _))⟩
    · intro hj hg
      have h' := hb _ hi.1 (g (a.p j)) hg.1
      rw [Prod.dist_eq] at h'
      have hh : dist (f (a.p i)) (f (g (a.p j))) ≤ b * dist (a.p i) (g (a.p j)) :=
        (max_le_iff.mp h').1.trans (mul_le_mul_of_nonneg_right hL' dist_nonneg)
      rw [hinv hj] at hh
      exact hh
  · exact ⟨0,fun _ _ _ _ hi => (hu hi.2).elim⟩

def passes (a : Grid d) (U V : Set (E d)) (β : ℕ → ℕ) (T : ℕ → Row d)
    (k i j : ℕ) : Prop :=
  test a U V k i j (β k).unpair.1 (T i).1 (T j).1 (T j).2 ∧
  test a V U k i j (β k).unpair.1 (T i).2 (T j).2 (T j).1

lemma valid_range (a : Grid d) (U V : Set (E d)) (β : ℕ → ℕ) (n : ℕ) :
    valid a U V ((List.range n).map β) ↔
      ∃ T : Fin n → Row d,
        (∀ k < n, ∀ i ≤ k, dist (atRow T i) (pin a k (β k) i) ≤ rad k) ∧
        ∀ k < n, ∀ i < n, ∀ j < n, passes a U V β (atRow T) k i j := by
  simp only [valid,List.getElem_map,List.getElem_range,passes]
  rw [List.length_map,List.length_range]

lemma pins_exist (ha : Full a) (T : ℕ → Row d) (k : ℕ) :
    ∃ m, ∀ b i : ℕ, i ≤ k → dist (T i) (pin a k (Nat.pair b m) i) ≤ rad k := by
  let F : Fin (k+1) → Row d := fun i => T i
  obtain ⟨m,hm⟩ := Metric.denseRange_iff.mp (ha.2 k) F _ (rad_pos k)
  refine ⟨m,fun b i hi => ?_⟩
  have hi' : i < k+1 := Nat.lt_succ_of_le hi
  simp only [pin,atRow,Nat.unpair_pair,dif_pos hi']
  exact (dist_le_pi_dist F (a.book k m) ⟨i,hi'⟩).trans hm.le

lemma survives_of_biholo (ha : Full a) (hU : IsOpen U) (hV : IsOpen V)
    (h : Biholo U V f g) : survives (valid a U V) [] := by
  obtain ⟨hf,hg,hm,hn,h₁,h₂⟩ := h
  let T (i : ℕ) : Row d := (jet f (a.p i),jet g (a.p i))
  choose b hb using test_real ha hV hf hm h₂
  choose c hc using test_real ha hU hg hn h₁
  choose m hm' using pins_exist ha T
  let β (k : ℕ) := Nat.pair (max (b k) (c k)) (m k)
  apply path_survives (β:=β)
  intro n
  rw [valid_range]
  let S : Fin n → Row d := fun i => T i
  have he (i : ℕ) (hi : i < n) : atRow S i = T i := dif_pos hi
  refine ⟨S,?_,?_⟩
  · intro k hk i hi
    rw [he i (hi.trans_lt hk)]
    exact hm' k _ i hi
  · intro k hk i hi j hj
    simp only [passes,he i hi,he j hj,β,Nat.unpair_pair]
    exact ⟨hb k _ (le_max_left _ _) i j,hc k _ (le_max_right _ _) i j⟩

lemma table_limit {T : ℕ → ℕ → Row d}
    (ht : ∀ n, ∀ k < n, ∀ i ≤ k, dist (T n i) (pin a k (code P k) i) ≤ rad k)
    (i : ℕ) : Tendsto (fun n => T n i) atTop (𝓝 (row a P i)) := by
  have hc : CauchySeq (fun n => T n i) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨k,hki,hk⟩ := ((eventually_ge_atTop i).and
      (rad_lim.eventually (gt_mem_nhds (show 0 < ε/2 by positivity)))).exists
    change rad k < ε/2 at hk
    refine ⟨k+1,fun m hm n hn => ?_⟩
    refine (dist_triangle_right _ _ (pin a k (code P k) i)).trans_lt ?_
    exact (add_le_add (ht m k hm i hki) (ht n k hn i hki)).trans_lt (by linarith)
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hc
  have hd : Tendsto (fun k => pin a k (code P k) i) atTop (𝓝 v) := by
    refine tendsto_of_tendsto_of_dist (hv.comp (tendsto_add_atTop_nat 1)) ?_
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ rad_lim
    filter_upwards [eventually_ge_atTop i] with k hk using ht (k+1) k (by omega) i hk
  rwa [row,hd.limUnder_eq]

lemma feasible_limit (h : survives (valid a U V) []) :
    ∃ T : ℕ → ℕ → Row d,
      (∀ i, Tendsto (fun n => T n i) atTop (𝓝 (row a (valid a U V) i))) ∧
      ∀ k i j, ∀ᶠ n in atTop, passes a U V (code (valid a U V)) (T n) k i j := by
  have hv (n : ℕ) := (valid_range a U V _ n).mp (path_choice h n)
  choose S hS hp using hv
  refine ⟨fun n => atRow (S n),table_limit hS,fun k i j => ?_⟩
  filter_upwards [eventually_gt_atTop k,eventually_gt_atTop i,eventually_gt_atTop j]
    with n hk hi hj using hp n k hk i hi j hj

lemma taylor_limit {s t : ℕ → Jet d} {X Y : ℕ → E d} {u v : Jet d}
    (hs : Tendsto s atTop (𝓝 u)) (ht : Tendsto t atTop (𝓝 v))
    (hX : Tendsto X atTop (𝓝 x)) (hY : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun n => ‖(t n).1 - (s n).1 - (s n).2 (Y n - X n)‖)
      atTop (𝓝 ‖v.1 - u.1 - u.2 (y-x)‖) := by
  have h : Continuous (fun z : Jet d × Jet d × E d × E d =>
      ‖z.2.1.1 - z.1.1 - z.1.2 (z.2.2.2 - z.2.2.1)‖) := by fun_prop
  have hp := (h.tendsto (u,v,x,y)).comp (hs.prodMk_nhds (ht.prodMk_nhds (hX.prodMk_nhds hY)))
  exact hp

lemma pass_limit {k i j b : ℕ} {A B C : ℕ → Jet d} {u v w : Jet d}
    (hA : Tendsto A atTop (𝓝 u)) (hB : Tendsto B atTop (𝓝 v))
    (hC : Tendsto C atTop (𝓝 w))
    (hp : ∀ᶠ n in atTop, test a U V k i j b (A n) (B n) (C n)) :
    test a U V k i j b u v w := by
  intro hi
  refine ⟨(safe_closed a V b).mem_of_tendsto hA.fst_nhds (hp.mono fun _ hn => (hn hi).1),?_,?_⟩
  · intro hj
    refine ⟨le_of_tendsto (hA.dist hB) (hp.mono fun _ hn => ((hn hi).2.1 hj).1),?_⟩
    exact le_of_tendsto (taylor_limit hA hB tendsto_const_nhds tendsto_const_nhds)
      (hp.mono fun _ hn => ((hn hi).2.1 hj).2)
  · intro hj hw
    refine le_of_tendsto_of_tendsto (hA.fst_nhds.dist tendsto_const_nhds)
      ((tendsto_const_nhds.dist hC.fst_nhds).const_mul (b:ℝ)) ?_
    filter_upwards [hp,hC.fst_nhds.eventually ((chart_open _ _ _).mem_nhds hw)]
      with n hn hc using (hn hi).2.2 hj hc

def good (a : Grid d) (U V : Set (E d)) (b : ℕ → ℕ) (F G : ℕ → Jet d) : Prop :=
  ∀ k i j, test a U V k i j (b k) (F i) (F j) (G j)

lemma samples_good (h : survives (valid a U V) []) :
    let P := valid a U V
    let b := fun k => (code P k).unpair.1
    let F := fun i => (row a P i).1
    let G := fun i => (row a P i).2
    good a U V b F G ∧ good a V U b G F := by
  obtain ⟨T,ht,hp⟩ := feasible_limit h
  exact ⟨fun k i j => pass_limit (ht i).fst_nhds (ht j).fst_nhds (ht j).snd_nhds
      ((hp k i j).mono fun _ hn => hn.1),
    fun k i j => pass_limit (ht i).snd_nhds (ht j).snd_nhds (ht j).fst_nhds
      ((hp k i j).mono fun _ hn => hn.2)⟩

variable {b : ℕ → ℕ} {F G : ℕ → Jet d} {k : ℕ}

lemma near_eventually (ha : Full a) (hx : x ∈ chart a U k) :
    ∀ᶠ n in atTop, a.p (near a x n) ∈ chart a U k :=
  (near_lim ha _).eventually ((chart_open a U k).mem_nhds hx)

lemma extend_lim (ha : Full a) (hU : IsOpen U) (hp : good a U V b F G) (hx : x ∈ U) :
    Tendsto (fun n => F (near a x n)) atTop (𝓝 (extend a F x)) := by
  obtain ⟨k,hk⟩ := chart_cover ha hU hx
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.2 fun ε hε => ?_
  have ht : Tendsto (fun n => (b k:ℝ) * dist (a.p (near a x n)) x) atTop (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.mp (near_lim ha x)).const_mul (b k:ℝ)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((near_eventually ha hk).and
    (ht.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))))
  refine ⟨N,fun i hi j hj => ?_⟩
  have h₁ := hN i hi
  have h₂ := hN j hj
  refine (((hp k _ _ h₁.1).2.1 h₂.1).1).trans_lt ?_
  refine (mul_le_mul_of_nonneg_left (dist_triangle_right _ _ x)
    (Nat.cast_nonneg (b k))).trans_lt ?_
  rw [mul_add]
  exact (add_lt_add h₁.2 h₂.2).trans_eq (add_halves ε)

lemma extend_maps (ha : Full a) (hU : IsOpen U) (hp : good a U V b F G) :
    MapsTo (fun x => (extend a F x).1) U V := by
  intro x hx
  obtain ⟨k,hk⟩ := chart_cover ha hU hx
  apply safe_sub (a:=a) (b:=b k)
  apply (safe_closed a V (b k)).mem_of_tendsto (extend_lim ha hU hp hx).fst_nhds
  filter_upwards [near_eventually ha hk] with n hn using (hp k _ 0 hn).1

lemma extend_taylor (ha : Full a) (hU : IsOpen U) (hp : good a U V b F G)
    (hx : x ∈ chart a U k) (hy : y ∈ chart a U k) :
    ‖(extend a F y).1 - (extend a F x).1 - (extend a F x).2 (y-x)‖ ≤
      (b k:ℝ) * dist y x ^ 2 := by
  have hx' := extend_lim ha hU hp (chart_sub hx)
  have hy' := extend_lim ha hU hp (chart_sub hy)
  have h₁ := taylor_limit hx' hy' (near_lim ha x) (near_lim ha y)
  have h₂ := (((near_lim ha y).dist (near_lim ha x)).pow 2).const_mul (b k:ℝ)
  apply le_of_tendsto_of_tendsto h₁ h₂
  filter_upwards [near_eventually ha hx,near_eventually ha hy] with n hi hj
    using ((hp k _ _ hi).2.1 hj).2

lemma extend_diff (ha : Full a) (hU : IsOpen U) (hp : good a U V b F G) :
    DifferentiableOn ℂ (fun x => (extend a F x).1) U := by
  intro x hx
  obtain ⟨k,hk⟩ := chart_cover ha hU hx
  suffices hd : HasFDerivAt (fun y => (extend a F y).1) (extend a F x).2 x from
    hd.differentiableAt.differentiableWithinAt
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have ht : Tendsto (fun y => (b k:ℝ) * dist y x) (𝓝 x) (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.mp (show Tendsto (fun y : E d => y) (𝓝 x) (𝓝 x) from tendsto_id)).const_mul
      (b k:ℝ)
  filter_upwards [(chart_open a U k).mem_nhds hk, ht.eventually (gt_mem_nhds hε)]
    with y hy he
  refine (extend_taylor ha hU hp hk hy).trans ?_
  rw [sq,← mul_assoc,← dist_eq_norm_sub]
  exact mul_le_mul_of_nonneg_right (le_of_lt he) dist_nonneg

lemma extend_left {b : ℕ → ℕ} {F G : ℕ → Jet d}
    (ha : Full a) (hU : IsOpen U) (hV : IsOpen V)
    (hp : good a U V b F G) (hq : good a V U b G F) :
    LeftInvOn (fun x => (extend a F x).1) (fun y => (extend a G y).1) V := by
  intro y hy
  let x := (extend a G y).1
  have hx : x ∈ U := extend_maps ha hV hq hy
  obtain ⟨k,hk⟩ := chart_cover ha hU hx
  have hx' := (extend_lim ha hU hp hx).fst_nhds
  have hy' := (extend_lim ha hV hq hy).fst_nhds
  have he : dist (extend a F x).1 y ≤ b k * dist x x := by
    apply le_of_tendsto_of_tendsto (hx'.dist (near_lim ha y))
      (((near_lim ha x).dist hy').const_mul (b k:ℝ))
    filter_upwards [near_eventually ha hk,(near_lim ha y).eventually (hV.mem_nhds hy),
      hy'.eventually ((chart_open a U k).mem_nhds hk)] with n hi hj hu
      using (hp k _ _ hi).2.2 hj hu
  rw [dist_self,mul_zero,dist_le_zero] at he
  exact he

lemma reconstruction (ha : Full a) (hU : IsOpen U) (hV : IsOpen V)
    (h : Biholo U V f g) : Biholo U V (forward a U V) (backward a U V) := by
  obtain ⟨hp,hq⟩ := samples_good (survives_of_biholo ha hU hV h)
  exact ⟨extend_diff ha hU hp,extend_diff ha hV hq,extend_maps ha hU hp,extend_maps ha hV hq,
    extend_left ha hV hU hq hp,extend_left ha hU hV hp hq⟩

/-- A digit at level k controls the limiting rows at all indices up to k.
Its error is independent of the feasibility witnesses used at deeper levels. -/
lemma row_bound (h : survives (valid a U V) []) {i k : ℕ} (hi : i ≤ k) :
    dist (row a (valid a U V) i) (pin a k (code (valid a U V) k) i) ≤ rad k := by
  have hv (n : ℕ) := (valid_range a U V _ n).mp (path_choice h n)
  choose S hS hp using hv
  have ht := table_limit (T:=fun n => atRow (S n)) hS i
  refine le_of_tendsto (ht.dist tendsto_const_nhds) ?_
  filter_upwards [eventually_gt_atTop k] with n hn using hS n k hn i hi

/-- Evaluate the forward map to certified accuracy using one digit and one
chart bound. The sample i can be arbitrarily close to x and the stage k
can then be made arbitrarily large. -/
lemma evaluate (ha : Full a) (hU : IsOpen U) (hV : IsOpen V)
    (h : Biholo U V f g) {i k m : ℕ} (hi : i ≤ k)
    (hx : x ∈ chart a U m) (hy : a.p i ∈ chart a U m) :
    let β := code (valid a U V)
    dist (forward a U V x) (pin a k (β k) i).1.1 ≤
      ((β m).unpair.1:ℝ) * dist x (a.p i) + rad k := by
  let β := code (valid a U V)
  let F := fun j => (row a (valid a U V) j).1
  have hs := survives_of_biholo ha hU hV h
  have hp := (samples_good hs).1
  have h₁ : dist (extend a F x) (F i) ≤ ((β m).unpair.1:ℝ) * dist x (a.p i) := by
    refine le_of_tendsto_of_tendsto
      ((extend_lim ha hU hp (chart_sub hx)).dist tendsto_const_nhds)
      (((near_lim ha x).dist tendsto_const_nhds).const_mul ((β m).unpair.1:ℝ)) ?_
    filter_upwards [near_eventually ha hx] with n hn using ((hp m _ i hn).2.1 hy).1
  have h₂ := row_bound hs hi
  rw [Prod.dist_eq] at h₁
  rw [Prod.dist_eq,Prod.dist_eq (x:=(row a (valid a U V) i).1)] at h₂
  exact (dist_triangle _ (F i).1 _).trans
    (add_le_add (max_le_iff.mp h₁).1 (max_le_iff.mp (max_le_iff.mp h₂).1).1)

end JetReconstruction
end

open JetReconstruction

theorem OMA.solution : type_of% @OMA.S_mo_107212.main := by
  intro d _
  refine ⟨grid_exists d,?_⟩
  rintro a ha U V hU hV _ _ ⟨f,g,h⟩
  exact reconstruction ha hU hV h
