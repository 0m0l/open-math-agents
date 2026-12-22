import OMAStatements.S_mo_491619

open Set TopologicalSpace Topology Metric Filter Function
namespace ORDCompact
variable {X : Type}

lemma coinit [TopologicalSpace X] [SecondCountableTopology X] (v : X → ℝ) (hv : Continuous v) (s : Set X) (hs : s.Nonempty) : ∃ u : ℕ → s, ∀ x ∈ s, ∃ n, v (u n) ≤ v x := by
  classical
  by_cases h : ∃ z ∈ s, ∀ x ∈ s, v z ≤ v x
  · obtain ⟨z,hz,h⟩ := h
    exact ⟨fun _ => ⟨z,hz⟩, fun x hx => ⟨0,h x hx⟩⟩
  push Not at h
  have : Nonempty s := hs.to_subtype
  obtain ⟨u, hu⟩ := exists_dense_seq s
  refine ⟨u, fun x hx => ?_⟩
  obtain ⟨z,hz,hzx⟩ := h x hx
  have ho : IsOpen ((fun y : s => v y) ⁻¹' Iio (v x)) := isOpen_Iio.preimage (hv.comp continuous_subtype_val)
  obtain ⟨n,hn⟩ := hu.exists_mem_open ho ⟨⟨z,hz⟩,hzx⟩
  exact ⟨n,le_of_lt hn⟩

lemma slices [TopologicalSpace X] [SecondCountableTopology X] (v : X → ℝ) (hv : Continuous v) (s : Set X) (hs : IsLocallyClosed s) : ∃ f : ℕ → Set X, (⋃ n, f n) = s ∧ Pairwise (Disjoint on f) ∧ ∀ i, IsLocallyClosed (f i) ∧ ((f i).Nonempty → ∃ m ∈ f i, ∀ y ∈ f i, v m ≤ v y) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl|hne
  · exact ⟨fun _ => ∅, by simp, fun _ _ _ => by simp, fun _ => ⟨isClosed_empty.isLocallyClosed, by simp⟩⟩
  obtain ⟨u,hu⟩ := coinit v hv s hne
  let c (n : ℕ) := v ⁻¹' Ici (v (u n))
  let f (n : ℕ) := s ∩ (c n \ ⋃ j ∈ Finset.range n, c j)
  have hm {x : X} {n : ℕ} : x ∈ f n ↔ x ∈ s ∧ v (u n) ≤ v x ∧ ∀ j < n, v x < v (u j) := by simp [f,c]
  refine ⟨f, ?_, ?_, fun i => ⟨?_,?_⟩⟩
  · ext x
    simp only [mem_iUnion, hm]
    constructor
    · rintro ⟨_,h,-⟩; exact h
    · intro hx
      have h := hu x hx
      exact ⟨Nat.find h,hx,Nat.find_spec h,fun j hj => lt_of_not_ge (Nat.find_min h hj)⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    obtain hi := hm.mp hxi
    obtain hj := hm.mp hxj
    rcases lt_or_gt_of_ne hij with h|h
    · exact (hj.2.2 i h).not_ge hi.2.1
    · exact (hi.2.2 j h).not_ge hj.2.1
  · have hc (n : ℕ) : IsClosed (c n) := isClosed_Ici.preimage hv
    exact hs.inter ((hc i).isLocallyClosed.inter ((Finset.finite_toSet _).isClosed_biUnion (fun j _ => hc j)).isOpen_compl.isLocallyClosed)
  · rintro ⟨x,hx⟩
    obtain ⟨_,h₁,h₂⟩ := hm.mp hx
    exact ⟨u i, hm.mpr ⟨(u i).2, le_rfl, fun j hj => h₁.trans_lt (h₂ j hj)⟩, fun y hy => (hm.mp hy).2.1⟩

section
variable [MetricSpace X]
lemma smallClosed [SecondCountableTopology X] [Nonempty X] (s : Set X) (hs : IsLocallyClosed s) (r : ℝ) (hr : 0 < r) : ∃ c : ℕ → Set X, (⋃ i, c i) = s ∧ (∀ i, IsClosed (c i)) ∧ ∀ i, ∀ x ∈ c i, ∀ y ∈ c i, dist x y ≤ r := by
  classical
  obtain ⟨U,Z,hU,hZ,rfl⟩ := hs
  obtain ⟨g,hg,he⟩ := hU.isClosed_compl.isGδ.eq_iInter_nat
  obtain ⟨u,hu⟩ := exists_dense_seq X
  let c (n : ℕ) := ((g n.unpair.1)ᶜ ∩ Z) ∩ closedBall (u n.unpair.2) (r/2)
  refine ⟨c, ?_, fun i => (((hg _).isClosed_compl.inter hZ).inter isClosed_closedBall), ?_⟩
  · have he' (x : X) : x ∈ U ↔ ∃ n, x ∉ g n := by simpa using (show x ∉ Uᶜ ↔ x ∉ ⋂ n, g n by rw [he])
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨(he' x).mpr ⟨_,hi.1.1⟩,hi.1.2⟩
    · rintro ⟨hx,hz⟩
      obtain ⟨n, hn⟩ := (he' x).mp hx
      obtain ⟨j,hj⟩ := hu.exists_mem_open (isOpen_ball : IsOpen (ball x (r/2))) ⟨x, mem_ball_self (by positivity)⟩
      refine ⟨Nat.pair n j, ?_⟩
      simpa [c, dist_comm] using (show (x ∉ g n ∧ x ∈ Z) ∧ dist (u j) x ≤ r / 2 from ⟨⟨hn,hz⟩,le_of_lt hj⟩)
  · intro i x hx y hy
    exact (dist_triangle_right x y (u i.unpair.2)).trans ((add_le_add hx.2 hy.2).trans (by linarith))

lemma disjClosed (c : ℕ → Set X) (hc : ∀ i, IsClosed (c i)) : ∃ f : ℕ → Set X, (⋃ i, f i) = ⋃ i, c i ∧ Pairwise (Disjoint on f) ∧ ∀ i, IsLocallyClosed (f i) ∧ f i ⊆ c i := by
  classical
  let f (n : ℕ) := c n \ ⋃ j ∈ Finset.range n, c j
  have hm {x : X} {n : ℕ} : x ∈ f n ↔ x ∈ c n ∧ ∀ j < n, x ∉ c j := by simp [f]
  refine ⟨f, ?_, ?_, fun i => ⟨(hc i).isLocallyClosed.inter ((Finset.finite_toSet _).isClosed_biUnion (fun j _ => hc j)).isOpen_compl.isLocallyClosed, sdiff_subset⟩⟩
  · ext x
    simp only [mem_iUnion,hm]
    exact ⟨fun ⟨i,h,_⟩ => ⟨i,h⟩,fun h => ⟨Nat.find h, Nat.find_spec h, fun _ => Nat.find_min h⟩⟩
  · intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    rcases lt_or_gt_of_ne hij with h|h
    · exact (hm.mp hj).2 _ h (hm.mp hi).1
    · exact (hm.mp hi).2 _ h (hm.mp hj).1

structure Piece (v : X → ℝ) where
  s : Set X
  m : X
  lc : IsLocallyClosed s
  mem : s.Nonempty → m ∈ s
  low : ∀ x ∈ s, v m ≤ v x

abbrev Batch (v : X → ℝ) (s : Set X) (r : ℝ) (f : ℕ → Piece v) :=
  (∀ x, x ∈ s ↔ ∃ i, x ∈ (f i).s) ∧ Pairwise (fun i j => Disjoint (f i).s (f j).s) ∧ (∀ i, closure (f i).s ⊆ s) ∧ ∀ i, ∀ x ∈ (f i).s, ∀ y ∈ (f i).s, dist x y ≤ r

lemma makeBatch [SecondCountableTopology X] [Nonempty X] (v : X → ℝ) (hv : Continuous v) (s : Set X) (hs : IsLocallyClosed s) (r : ℝ) (hr : 0 < r) : ∃ f, Batch v s r f := by
  classical
  obtain ⟨c,cs,cc,cd⟩ := smallClosed s hs r hr
  obtain ⟨d,de,dd,dh⟩ := disjClosed c cc
  choose f fe fd fh using fun i => slices v hv (d i) (dh i).1
  have sub (i j : ℕ) : f i j ⊆ d i := fe i ▸ subset_iUnion (f i) j
  have m (i j : ℕ) : ∃ z : X, ((f i j).Nonempty → z ∈ f i j) ∧ ∀ y ∈ f i j, v z ≤ v y := by
    rcases (f i j).eq_empty_or_nonempty with h|h
    · simp [h]
    · obtain ⟨z,hz,hl⟩ := (fh i j).2 h; exact ⟨z, fun _ => hz,hl⟩
  choose z zm zl using m
  let g (n : ℕ) : Piece v := ⟨f n.unpair.1 n.unpair.2, z _ _, (fh _ _).1,zm _ _,zl _ _⟩
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [← cs, ← de]
    simp only [mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩; rw [← fe i, mem_iUnion] at hi; obtain ⟨j,hj⟩ := hi; exact ⟨Nat.pair i j,by simpa [g] using hj⟩
    · rintro ⟨n,hn⟩; exact ⟨_,sub _ _ hn⟩
  · intro i j hij
    by_cases h : i.unpair.1 = j.unpair.1
    · have h' : i.unpair.2 ≠ j.unpair.2 := fun e => hij (by simpa using congrArg (fun p : ℕ × ℕ => Nat.pair p.1 p.2) (Prod.ext h e))
      simpa [g,h] using (fd j.unpair.1 h')
    · exact (dd h).mono (sub _ _) (sub _ _)
  · intro i
    exact (closure_minimal ((sub _ _).trans (dh _).2) (cc _)).trans (cs ▸ subset_iUnion c _)
  · intro i x hx y hy
    exact cd _ x ((dh _).2 (sub _ _ hx)) y ((dh _).2 (sub _ _ hy))

structure Tree (v : X → ℝ) where
  S : ℕ → ℕ → Set X
  m : ℕ → ℕ → X
  low : ∀ n i x, x ∈ S n i → v (m n i) ≤ v x
  mem : ∀ n i, (S n i).Nonempty → m n i ∈ S n i
  disj : ∀ n, Pairwise (fun i j => Disjoint (S n i) (S n j))
  cover : ∀ x, ∃ i, x ∈ S 0 i
  par : ∀ n j, closure (S (n+1) j) ⊆ S n j.unpair.1 \ {m n j.unpair.1}
  stop : ∀ n i x, x ∈ S n i → (∀ j, x ∉ S (n+1) j) → x = m n i
  small : ∀ ε > 0, ∃ n, ∀ i x, x ∈ S n i → ∀ y ∈ S n i, dist x y < ε

lemma grow (v : X → ℝ) (make : ∀ s : Set X, IsLocallyClosed s → ∀ r > 0, ∃ f, Batch v s r f) : Nonempty (Tree v) := by
  classical
  let r (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)
  have hr n : 0 < r n := by dsimp [r]; positivity
  obtain ⟨root,hroot⟩ := make univ isClosed_univ.isLocallyClosed (r 0) (hr 0)
  choose ch hch using fun n (p : Piece v) => make (p.s \ {p.m}) (p.lc.inter (isClosed_singleton (X := X)).isOpen_compl.isLocallyClosed) (r (n+1)) (hr (n+1))
  let f : ℕ → ℕ → Piece v := Nat.rec root (fun n f i => ch n (f i.unpair.1) i.unpair.2)
  have step (n j : ℕ) : f (n+1) j = ch n (f n j.unpair.1) j.unpair.2 := rfl
  have par n j : closure (f (n+1) j).s ⊆ (f n j.unpair.1).s \ {(f n j.unpair.1).m} := (hch n _).2.2.1 _
  refine ⟨⟨fun n i => (f n i).s, fun n i => (f n i).m, fun n i => (f n i).low, fun n i => (f n i).mem, ?_, fun x => (hroot.1 x).mp trivial,par,?_,?_⟩⟩
  · intro n; induction n with
    | zero => exact hroot.2.1
    | succ n ih =>
      intro i j hij
      by_cases h : i.unpair.1 = j.unpair.1
      · have h' : i.unpair.2 ≠ j.unpair.2 := fun e => hij (by simpa using congrArg (fun p : ℕ × ℕ => Nat.pair p.1 p.2) (Prod.ext h e))
        simpa only [step,h] using (hch n (f n j.unpair.1)).2.1 h'
      · exact (ih h).mono (subset_closure.trans ((par n i).trans sdiff_subset)) (subset_closure.trans ((par n j).trans sdiff_subset))
  · intro n i x hx hn
    by_contra e
    obtain ⟨j,hj⟩ := ((hch n (f n i)).1 x).mp ⟨hx,e⟩
    exact hn (Nat.pair i j) (by simpa [step] using hj)
  · intro ε hε
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
    refine ⟨n,fun i x hx y hy => lt_of_le_of_lt ?_ hn⟩
    cases n with
    | zero => exact hroot.2.2.2 i x hx y hy
    | succ n => exact (hch n _).2.2.2 _ x hx y hy

namespace Tree
variable {v : X → ℝ} (T : Tree v)
lemma anc {n k : ℕ} (h : n ≤ k) (j : ℕ) : ∃ i, T.S k j ⊆ T.S n i := by
  induction k,h using Nat.le_induction generalizing j with
  | base => exact ⟨j,Subset.rfl⟩
  | succ k _ ih =>
    obtain ⟨i,hi⟩ := ih j.unpair.1
    exact ⟨i,subset_closure.trans ((T.par k j).trans (sdiff_subset.trans hi))⟩

lemma same {n i j} (h : (T.S n i ∩ T.S n j).Nonempty) : i=j := by
  by_contra e
  exact (Set.disjoint_iff_inter_eq_empty.mp (T.disj n e) ▸ h : (∅ : Set X).Nonempty).ne_empty rfl

lemma either_all {P : ℕ → Prop} (h : P 0) : (∀ n, P n) ∨ ∃ n, P n ∧ ¬P (n+1) := by
  classical
  by_contra! H
  exact H.1.elim fun n hn => hn (Nat.rec h (fun i => H.2 i) n)

lemma rays (hv : Continuous v) (a : ℝ) (x : X) (hx : a < v x) : ∃ n i, x ∈ T.S n i ∧ T.S n i ⊆ v ⁻¹' Ioi a := by
  rcases either_all (P := fun n => ∃ i, x ∈ T.S n i) (T.cover x) with h|⟨n,⟨i,hi⟩,hd⟩
  · obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp ((isOpen_Ioi.preimage hv).mem_nhds hx)
    obtain ⟨n,hn⟩ := T.small ε hε
    obtain ⟨i,hi⟩ := h n
    exact ⟨n,i,hi,fun y hy => he (hn i y hy x hi)⟩
  · have eq := T.stop n i x hi (fun j hj => hd ⟨j,hj⟩)
    exact ⟨n,i,hi,fun y hy => hx.trans_le (eq ▸ T.low n i y hy)⟩

lemma realize [CompleteSpace X] (F : Filter X) [F.NeBot] (h₀ : ∃ i, T.S 0 i ∈ F) : ∃ x, ∀ n i, T.S n i ∈ F ↔ x ∈ T.S n i := by
  classical
  have agree {n i x} (hf : T.S n i ∈ F) (hx : x ∈ T.S n i) (j : ℕ) : T.S n j ∈ F ↔ x ∈ T.S n j := by
    constructor
    · intro h; exact T.same (nonempty_of_mem (inter_mem hf h)) ▸ hx
    · intro h; exact T.same ⟨x,hx,h⟩ ▸ hf
  rcases either_all (P := fun n => ∃ i, T.S n i ∈ F) h₀ with h|⟨n,⟨i,hi⟩,hn⟩
  · choose i hi using h
    have hc : Cauchy F := by
      refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
      obtain ⟨n,hn⟩ := T.small ε hε
      exact ⟨_,hi n, hn (i n)⟩
    obtain ⟨x,hx⟩ := CompleteSpace.complete hc
    refine ⟨x,fun n => agree (hi n) ?_⟩
    have ht : Tendsto id F (𝓝 x) := by simpa [Tendsto] using hx
    have hc : x ∈ closure (T.S (n+1) (i (n+1))) := mem_closure_of_tendsto (f := id) ht (hi (n+1))
    have hs := (T.par n _ hc).1
    have hp : T.S n (i (n+1)).unpair.1 ∈ F := mem_of_superset (hi (n+1)) (subset_closure.trans ((T.par n _).trans sdiff_subset))
    exact (T.same (nonempty_of_mem (inter_mem hp (hi n)))) ▸ hs
  · let x := T.m n i
    have hx : x ∈ T.S n i := T.mem n i (nonempty_of_mem hi)
    refine ⟨x,fun k j => ?_⟩
    rcases le_or_gt k n with hk|hk
    · obtain ⟨l,hl⟩ := T.anc hk i
      exact agree (mem_of_superset hi hl) (hl hx) j
    · obtain ⟨l,hl⟩ := T.anc hk j
      refine iff_of_false (fun h => hn ⟨l,mem_of_superset h hl⟩) (fun h => ?_)
      have hh := T.par n l (subset_closure (hl h))
      have eq : l.unpair.1 = i := T.same ⟨x,hh.1,hx⟩
      exact hh.2 (by simp [eq,x])
end Tree
end

lemma fromCells (v : X → ℝ) (vi : Injective v) (S : ℕ → ℕ → Set X)
  (cover : ∀ x, ∃ i, x ∈ S 0 i)
  (rays : ∀ a x, a < v x → ∃ n i, x ∈ S n i ∧ S n i ⊆ v ⁻¹' Ioi a)
  (realize : ∀ F : Ultrafilter X, (∃ i, S 0 i ∈ F) → ∃ x, ∀ n i, S n i ∈ F ↔ x ∈ S n i) :
  ∃ τ : TopologicalSpace X, @SecondCountableTopology X τ ∧ @LocallyCompactSpace X τ ∧ @T2Space X τ ∧ ∀ a : ℝ, @IsOpen X τ (v ⁻¹' Ioi a) := by
  classical
  let e (x : X) (p : ℕ × ℕ) : Bool := decide (x ∈ S p.1 p.2)
  have inj : Injective e := by
    intro x y h
    have h' n i : x ∈ S n i ↔ y ∈ S n i := by simpa [e] using congrFun h (n,i)
    apply vi
    rcases lt_trichotomy (v x) (v y) with hl|he|hl
    · obtain ⟨n,i,hy,hs⟩ := rays _ _ hl; exact ((lt_irrefl (v x)) (hs ((h' n i).mpr hy))).elim
    · exact he
    · obtain ⟨n,i,hx,hs⟩ := rays _ _ hl; exact ((lt_irrefl (v y)) (hs ((h' n i).mp hx))).elim
  let : TopologicalSpace X := induced e inferInstance
  have emb : IsEmbedding e := ⟨⟨rfl⟩,inj⟩
  have : T2Space X := emb.t2Space
  have hop (n i : ℕ) : IsOpen (S n i) := by
    have hc : Continuous (fun x => e x (n,i)) := (continuous_apply (n,i)).comp emb.continuous
    simpa [e,preimage] using hc.isOpen_preimage {true} (isOpen_discrete _)
  have compact (i : ℕ) : IsCompact (S 0 i) := by
    refine isCompact_iff_ultrafilter_le_nhds'.mpr (fun F hF => ?_)
    obtain ⟨x,hx⟩ := realize F ⟨i,hF⟩
    refine ⟨x,(hx 0 i).mp hF,?_⟩
    rw [emb.isInducing.nhds_eq_comap, ← map_le_iff_le_comap]
    apply tendsto_pi_nhds.mpr
    intro p
    apply tendsto_nhds_of_eventually_eq
    by_cases h : x ∈ S p.1 p.2
    · filter_upwards [(hx _ _).mpr h] with y hy; simp [e,h,hy]
    · filter_upwards [F.compl_mem_iff_notMem.mpr (fun hh => h ((hx _ _).mp hh))] with y hy
      have hy' : y ∉ S p.1 p.2 := hy
      simp [e,h,hy']
  have : WeaklyLocallyCompactSpace X := ⟨fun x => by obtain ⟨i,hi⟩ := cover x; exact ⟨_,compact i,(hop 0 i).mem_nhds hi⟩⟩
  refine ⟨_,emb.isInducing.secondCountableTopology,inferInstance,inferInstance,fun a => isOpen_iff_mem_nhds.mpr (fun x hx => ?_)⟩
  obtain ⟨n,i,hm,hs⟩ := rays a x hx
  exact mem_of_superset ((hop n i).mem_nhds hm) hs

lemma construct [TopologicalSpace X] [PolishSpace X] [Nonempty X] (v : X → ℝ) (hv : Continuous v) (vi : Injective v) : ∃ τ : TopologicalSpace X, @SecondCountableTopology X τ ∧ @LocallyCompactSpace X τ ∧ @T2Space X τ ∧ ∀ a : ℝ, @IsOpen X τ (v ⁻¹' Ioi a) := by
  let := upgradeIsCompletelyMetrizable X
  obtain ⟨T⟩ := grow v (makeBatch v hv)
  exact fromCells v vi T.S T.cover (T.rays hv) (fun F => T.realize (F : Filter X))

lemma refineRays (A : Set ℝ) (τ : TopologicalSpace A)
    (h : ∀ a : ℝ, @IsOpen A τ ((fun x : A => (x : ℝ)) ⁻¹' Ioi a)) :
    τ ≤ OMA.S_mo_491619.rightOrderTop A := by
  unfold OMA.S_mo_491619.rightOrderTop
  apply le_generateFrom_iff_subset_isOpen.mpr
  rintro U ⟨a, rfl⟩
  exact h a.val
end ORDCompact

theorem OMA.solution : type_of% @OMA.S_mo_491619.main := by
  intro A hA
  cases isEmpty_or_nonempty A with
  | inl h =>
    refine ⟨inferInstance, ORDCompact.refineRays A _ ?_, inferInstance, inferInstance, inferInstance⟩
    intro a
    have he : ((fun x : A => (x : ℝ)) ⁻¹' Ioi a) = ∅ := by
      ext x
      exact isEmptyElim x
    rw [he]
    exact isOpen_empty
  | inr h =>
    let std : TopologicalSpace ℝ := inferInstance
    obtain ⟨t, ht, hp, hc, ho⟩ := hA.isClopenable
    let : TopologicalSpace A := TopologicalSpace.induced Subtype.val t
    have : PolishSpace A := @IsClosed.polishSpace ℝ t hp A hc
    let : TopologicalSpace ℝ := std
    have hv : Continuous (fun x : A => (x : ℝ)) := ⟨fun U hU => ⟨U,ht U hU,rfl⟩⟩
    obtain ⟨τ,hs,hl,hh,ho⟩ := ORDCompact.construct (fun x : A => (x : ℝ)) hv Subtype.val_injective
    exact ⟨τ, ORDCompact.refineRays A τ ho, hs,hl,hh⟩