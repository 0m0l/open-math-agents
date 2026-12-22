import OMAStatements.S_mo_352788

/-!
The core of complete Erdős space: negative answer to Question 1.
Source: D. S. Lipham, MathOverflow 352788.
Credit: @damred.
Based on the informal clopen refinement argument in the PLAN and DONE
notes 2556511 and 2557489 by @Cameron-Lyons on Left to Solve, 13 December 2026.

Assume that the proposed copy X has zero-dimensional remainder. Both
candidate spaces carry a rational-valued continuous tag varying on every
open set, and have a nonempty open region containing no nonempty clopen
set. Separate a point of that region from the outside of a small ball
using the zero-dimensional remainder. This gives an open subset V of X
whose frontier F is bounded and relatively closed in complete Erdős space.

Each clopen piece meeting V meets F, and can be refined to avoid any
given tag before intersecting F. On the bounded set F, finite coordinate
cuts near the supremum of the norm yield arbitrarily thin pieces by the
parallelogram law. They can simultaneously keep a specified coordinate
away from a specified rational. Nested refinement therefore gives a
point of F avoiding every rational tag, a contradiction.

We prove the needed cohesion property of both Erdős spaces directly by
freezing finitely many coordinates in each round of the same shrinking
argument; completeness of the rational-coordinate space is not assumed.
No assertion on the separate rim-completeness question is needed.
-/

open Set Filter OMA.S_mo_352788
open scoped Topology
noncomputable section
namespace CoreCuts

/- Near-maximal norm forces small norm diameter after finitely many coordinate cuts. -/
section

lemma evCont (i : ℕ) : Continuous (fun x : L2 => x i) :=
  (lp.lipschitzWith_one_eval (E := fun _ : ℕ => ℝ) 2 i).continuous

def Thin (A : Set L2) (ε : ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, dist x y < ε

lemma Thin.mono {A B : Set L2} {ε : ℝ} (h : Thin A ε) (hB : B ⊆ A) : Thin B ε :=
  fun x hx y hy => h x (hB hx) y (hB hy)

lemma near_cut {A : Set L2} (hne : A.Nonempty) {R : ℝ} (hb : ∀ x ∈ A, ‖x‖ ≤ R)
    {ε : ℝ} (he : 0 < ε) :
    ∃ x ∈ A, ∃ s : Finset ℕ, ∃ δ > 0,
      Thin {y ∈ A | ∀ i ∈ s, dist (y i) (x i) < δ} ε := by
  let T := (fun x : L2 => ‖x‖ ^ 2) '' A
  let u := sSup T
  have b : BddAbove T := by
    refine ⟨R ^ 2, ?_⟩
    rintro z ⟨x,hx,rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (hb x hx) 2
  have h : ∀ x ∈ A, ‖x‖ ^ 2 ≤ u := fun x hx => le_csSup b ⟨x,hx,rfl⟩
  have he2 := sq_pos_of_pos he
  obtain ⟨_,⟨x,hx,rfl⟩,hx'⟩ := exists_lt_of_lt_csSup (hne.image (fun x : L2 => ‖x‖ ^ 2))
    (show u - ε^2 / 32 < u by linarith)
  have hs : HasSum (fun i => ‖(x + x) i‖ ^ 2) (‖x + x‖ ^ 2) := by
    simpa using (lp.hasSum_norm (p := 2) (by norm_num) (x+x))
  have hl : 4 * u - ε^2 / 4 < ‖x + x‖ ^ 2 := by
    have := parallelogram_law_with_norm ℝ x x
    rw [sub_self, norm_zero] at this
    linarith
  obtain ⟨s,hs'⟩ := (hs.eventually (lt_mem_nhds hl)).exists
  let f (z : s → ℝ) := ∑ i : s, ‖x i.val + z i‖ ^ 2
  have hf : Continuous f := by unfold f; fun_prop
  have hfx : 4*u - ε^2/4 < f (fun i => x i.val) := by
    change _ < ∑ i ∈ s, ‖(x + x) i‖ ^ 2 at hs'
    rw [← Finset.sum_attach] at hs'
    simpa [f, lp.coeFn_add] using hs'
  obtain ⟨δ,hd,hδ⟩ := Metric.continuous_iff.mp hf _ _ (sub_pos.mpr hfx)
  have small : ∀ y ∈ A, (∀ i ∈ s, dist (y i) (x i) < δ) → dist x y < ε / 2 := by
    intro y hy hy'
    have hfy := hδ (a := fun i : s => y i.val) ((dist_pi_lt_iff hd).mpr fun i => hy' i i.prop)
    rw [Real.dist_eq] at hfy
    have le : f (fun i => y i.val) ≤ ‖x + y‖ ^ 2 := by
      have hsum := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) (x+y) s
      rw [← Finset.sum_attach] at hsum
      simpa [f, lp.coeFn_add] using hsum
    rw [dist_eq_norm]
    have := (abs_lt.mp hfy).1
    nlinarith [h x hx, h y hy, parallelogram_law_with_norm ℝ x y]
  refine ⟨x,hx,s,δ,hd,?_⟩
  rintro y ⟨hy,hy'⟩ z ⟨hz,hz'⟩
  linarith [dist_triangle_left y z x, small y hy hy', small z hz hz']

end

/- Fusion in the ambient Hilbert space. -/
section

def gap (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)

lemma gap_pos (n : ℕ) : 0 < gap n := by unfold gap; positivity

lemma gap_lim : Tendsto gap atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma fusion {D : Type} (K : D → Set L2) (Q : ℕ → D → Prop)
    (start : D) (hne : ∀ d, (K d).Nonempty)
    (step : ∀ (n : ℕ) (d : D), ∃ e, K e ⊆ K d ∧ Q n e ∧ Thin (K e) (gap n)) :
    ∃ x : L2, ∀ n : ℕ, ∃ d, Q n d ∧ x ∈ closure (K d) ∧ Thin (K d) (gap n) := by
  choose refineD spec using step
  let seq : ℕ → D := Nat.rec start refineD
  have next (n : ℕ) : K (seq (n+1)) ⊆ K (seq n) ∧ Q n (seq (n+1)) ∧
      Thin (K (seq (n+1))) (gap n) := spec n (seq n)
  have ant : Antitone (fun n => K (seq n)) := antitone_nat_of_succ_le (fun n => (next n).1)
  choose p hp using fun n : ℕ => hne (seq (n+1))
  have hs : CauchySeq p := by
    refine cauchySeq_of_le_tendsto_0 gap ?_ gap_lim
    intro n m N hn hm
    exact ((next N).2.2 _ (ant (Nat.add_le_add_right hn 1) (hp n))
      _ (ant (Nat.add_le_add_right hm 1) (hp m))).le
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hs
  refine ⟨x, fun n => ⟨seq (n+1), (next n).2.1, ?_, (next n).2.2⟩⟩
  apply mem_closure_of_tendsto hx
  filter_upwards [eventually_ge_atTop n] with m hm
  exact ant (Nat.add_le_add_right hm 1) (hp m)

end

/- Neither Erdős space admits a nonempty bounded clopen subset. -/
section

def box (K : Set ℝ) : Set L2 := {x | ∀ i, x i ∈ K}

def Stable (K : Set ℝ) : Prop := ∀ t ∈ K, ∀ q : ℚ, t + (q : ℝ) ∈ K

def spike (i : ℕ) (q : ℚ) : L2 := lp.single 2 i (q : ℝ)

lemma spike_norm (i : ℕ) (q : ℚ) : ‖spike i q‖ = |(q : ℝ)| := by
  rw [spike, lp.norm_single (by norm_num), Real.norm_eq_abs]

lemma spike_coords {i j : ℕ} (h : j ≠ i) (q : ℚ) : spike i q j = 0 :=
  lp.single_apply_ne 2 i _ h

lemma translate {K : Set ℝ} (hK : Stable K) (x : box K) (i : ℕ) (q : ℚ) :
    (x.val + spike i q) ∈ box K := by
  intro j
  by_cases h : j = i
  · subst j
    simpa [lp.coeFn_add, spike, lp.single_apply_self] using hK _ (x.prop i) q
  · simpa [lp.coeFn_add, spike_coords h] using x.prop j

structure Lock (A : Set L2) where
  center : L2
  mem : center ∈ A
  indices : Finset ℕ

def locked {A : Set L2} (d : Lock A) : Set L2 :=
  {y ∈ A | ∀ i ∈ d.indices, y i = d.center i}

lemma lockRefine {A : Set L2} {R : ℝ} (hb : ∀ x ∈ A, ‖x‖ ≤ R)
    (n : ℕ) (d : Lock A) :
    ∃ e : Lock A, locked e ⊆ locked d ∧ n ∈ e.indices ∧ Thin (locked e) (gap n) := by
  have hn : (locked d).Nonempty := ⟨d.center,d.mem,fun _ _ => rfl⟩
  obtain ⟨x,hx,s,δ,hd,hs⟩ := near_cut hn (fun y hy => hb y hy.1) (gap_pos n)
  let e : Lock A := ⟨x,hx.1,insert n (d.indices ∪ s)⟩
  have h : locked e ⊆ locked d := by
    rintro y ⟨hy,hiy⟩
    exact ⟨hy, fun i hi => (hiy i (by simp [e, hi])).trans (hx.2 i hi)⟩
  refine ⟨e,h,by simp [e],hs.mono ?_⟩
  intro y hy
  refine ⟨h hy, fun i hi => ?_⟩
  have eq : y i = x i := hy.2 i (by simp [e,hi])
  rwa [eq, dist_self]

lemma indivisible {K : Set ℝ} (hK : Stable K) (U : Set (box K)) (h : IsClopen U)
    (hne : U.Nonempty) {R : ℝ} (hb : ∀ x ∈ U, ‖x.val‖ ≤ R) : False := by
  let A := Subtype.val '' U
  obtain ⟨a,ha⟩ := hne
  have hA : ∀ x ∈ A, ‖x‖ ≤ R := by
    rintro x ⟨z,hz,rfl⟩
    exact hb z hz
  obtain ⟨x,spec⟩ := fusion (locked (A := A)) (fun n d => n ∈ d.indices)
    ⟨a.val,⟨a,ha,rfl⟩,∅⟩ (fun d => ⟨d.center,d.mem,fun _ _ => rfl⟩) (lockRefine hA)
  have heq : ∀ d : Lock A, x ∈ closure (locked d) →
      ∀ i ∈ d.indices, x i = d.center i := by
    intro d hx i hi
    exact closure_minimal (s := locked d)
      (fun z hz => hz.2 i hi) (isClosed_eq (evCont i) continuous_const) hx
  have hx : x ∈ box K := by
    intro i
    obtain ⟨d,hd,hc,_⟩ := spec i
    rw [heq d hc i hd]
    obtain ⟨z,_,hz⟩ := d.mem
    rw [← hz]
    exact z.prop i
  let z : box K := ⟨x,hx⟩
  have hz : z ∈ U := by
    rw [← h.isClosed.closure_eq, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    obtain ⟨d,_,hc,_⟩ := spec 0
    exact closure_mono (show locked d ⊆ A from fun _ hy => hy.1) hc
  obtain ⟨δ,hd,hδ⟩ := Metric.isOpen_iff.mp h.isOpen z hz
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hd
  obtain ⟨n,hn⟩ := (gap_lim.eventually (gt_mem_nhds hq)).exists
  obtain ⟨d,_,hc,ht⟩ := spec n
  obtain ⟨j,hj⟩ := Infinite.exists_notMem_finset d.indices
  let y : box K := ⟨x + spike j q,translate hK z j q⟩
  have dist' : dist y z = (q : ℝ) := by
    change dist (x + spike j q) x = _
    rw [dist_eq_norm,add_sub_cancel_left,spike_norm,abs_of_pos hq]
  have hy : y ∈ U := hδ (Metric.mem_ball.mpr (dist'.trans_lt hq'))
  have hx' : x ∈ locked d := ⟨⟨z,hz,rfl⟩,heq d hc⟩
  have hy' : y.val ∈ locked d := by
    refine ⟨⟨y,hy,rfl⟩,fun i hi => ?_⟩
    change (x + spike j q) i = d.center i
    have hij : i ≠ j := by rintro rfl; contradiction
    simp [spike_coords hij,heq d hc i hi]
  have hxy : dist y z < gap n := ht _ hy' _ hx'
  exact (not_lt_of_ge hn.le) (dist'.symm.trans_lt hxy)

end

/- A varying rational label and an open region admitting no clopen subset. -/
section

def RatSet : Set ℝ := {x | ∃ q : ℚ, x = q}

def IrrSet : Set ℝ := {x | ∀ q : ℚ, x ≠ q}

lemma ratStable : Stable RatSet := by
  rintro _ ⟨q,rfl⟩ r
  exact ⟨q+r,(Rat.cast_add q r).symm⟩

lemma irrStable : Stable IrrSet := by
  intro t ht r q hq
  exact ht (q-r) (by rw [Rat.cast_sub]; linarith)

lemma inhabit : (box IrrSet).Nonempty := by
  let f (i : ℕ) := Real.sqrt 2 * (1/2 : ℝ)^i
  have sm : Summable (fun i => ‖f i‖ ^ (2 : ENNReal).toReal) := by
    have h := (summable_geometric_of_lt_one
      (show 0 ≤ (1/2:ℝ)^2 by norm_num) (by norm_num)).mul_left (Real.sqrt 2 ^ 2)
    simpa [f,Real.norm_eq_abs,mul_pow,← pow_mul,Nat.mul_comm] using h
  refine ⟨⟨f,memℓp_gen sm⟩,?_⟩
  intro i q
  change f i ≠ (q:ℝ)
  have hi := irrational_sqrt_two.mul_ratCast
    (show (1/2 : ℚ)^i ≠ 0 by positivity)
  simpa [f] using hi.ne_rat q

structure Marked (Y : Type) [TopologicalSpace Y] where
  region : Set Y
  op : IsOpen region
  ne : region.Nonempty
  large : ∀ D : Set Y, IsClopen D → D ⊆ region → D.Nonempty → False
  tag : Y → ℝ
  tags : ∀ x, tag x ∈ RatSet
  cont : Continuous tag
  varies : ∀ V : Set Y, IsOpen V → V.Nonempty → ∀ q : ℚ, ∃ y ∈ V, tag y ≠ q

def markedE : Marked erdos where
  region := {x | ‖x.val‖ < 1}
  op := isOpen_lt continuous_subtype_val.norm continuous_const
  ne := by
    have hz : (0:L2) ∈ erdos := by intro i; exact ⟨0,by simp⟩
    exact ⟨⟨0,hz⟩,show ‖(0:L2)‖ < 1 by simp⟩
  large := fun D h E hne => indivisible ratStable D h hne
    (R := 1) (fun _ hx => (E hx).le)
  tag := fun x => x.val 0
  tags := fun x => x.prop 0
  cont := (evCont 0).comp continuous_subtype_val
  varies := by
    rintro V ho ⟨x,hx⟩ q
    by_cases h : x.val 0 = (q:ℝ)
    · obtain ⟨δ,hd,hδ⟩ := Metric.isOpen_iff.mp ho x hx
      obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hd
      let y : erdos := ⟨x.val + spike 0 r,translate ratStable x 0 r⟩
      refine ⟨y,hδ (Metric.mem_ball.mpr ?_),?_⟩
      · change dist (x.val + spike 0 r) x.val < δ
        rwa [dist_eq_norm,add_sub_cancel_left,spike_norm,abs_of_pos hr]
      · change (x.val + spike 0 r) 0 ≠ _
        simp [spike,h]
        exact_mod_cast hr.ne'
    · exact ⟨x,hx,h⟩

def markedProd : Marked (ℚ × completeErdos) := by
  let a := inhabit.choose
  have ha : a ∈ box IrrSet := inhabit.choose_spec
  let R := ‖a‖ + 1
  refine { region := {x | ‖x.2.val‖ < R}
           op := isOpen_lt (continuous_subtype_val.comp continuous_snd).norm continuous_const
           ne := ⟨(0,⟨a,ha⟩), show ‖a‖ < R from lt_add_one _⟩
           large := ?_
           tag := fun x => x.1
           tags := fun x => ⟨x.1,rfl⟩
           cont := Rat.continuous_coe_real.comp continuous_fst
           varies := ?_ }
  · rintro D hD h ⟨⟨q,x⟩,hx⟩
    let V := (fun z : completeErdos => (q,z)) ⁻¹' D
    apply indivisible irrStable V (hD.preimage (by fun_prop)) ⟨x,hx⟩ (R := R)
    intro z hz
    exact (h (show (q,z) ∈ D from hz)).le
  · rintro V ho ⟨⟨r,x⟩,h⟩ q
    by_cases hq : r = q
    · subst r
      obtain ⟨δ,hδ,ball⟩ := Metric.isOpen_iff.mp
        (ho.preimage (show Continuous (fun t : ℚ => (t,x)) by fun_prop)) q h
      obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hδ
      refine ⟨(q+r,x),ball (Metric.mem_ball.mpr ?_),?_⟩
      · rwa [Rat.dist_eq, Rat.cast_add,add_sub_cancel_left,abs_of_pos hr]
      · simp
        exact_mod_cast hr.ne'
    · exact ⟨(r,x),h,by exact_mod_cast hq⟩

end

/- A countable clopen cover can be disjointified. -/
section

open TopologicalSpace

lemma smallTopology : SeparableSpace L2 := by
  let f (s : Finset ℕ) (u : ℕ → ℝ) : L2 := ∑ i ∈ s, lp.single 2 i (u i)
  have hc : ∀ s, Continuous (f s) := by
    intro s
    exact continuous_finsetSum s fun i _ =>
      (lp.isometry_single (E := fun _ : ℕ => ℝ) (p := 2) i).continuous.comp (continuous_apply i)
  have hd : Dense (⋃ s, Set.range (f s)) := by
    intro x
    apply mem_closure_of_tendsto (lp.hasSum_single (p := 2) (by norm_num) x)
    exact Eventually.of_forall (fun s => mem_iUnion.mpr ⟨s,x,rfl⟩)
  exact hd.isSeparable_iff.mp (IsSeparable.iUnion fun s => isSeparable_range (hc s))

lemma disjointify {Y : Type} [TopologicalSpace Y] (C : ℕ → Set Y)
    (hc : ∀ n, IsClopen (C n)) (cover : ∀ y, ∃ n, y ∈ C n) {A B : Set Y}
    (sub : ∀ n, C n ⊆ A ∨ C n ⊆ B) :
    ∃ U : Set Y, IsClopen U ∧ Bᶜ ⊆ U ∧ U ⊆ A := by
  classical
  let D (n : ℕ) := C n \ ⋃ k ∈ Finset.range n, C k
  have hd (n : ℕ) : IsOpen (D n) :=
    (hc n).isOpen.sdiff (isClosed_biUnion_finset (fun k _ => (hc k).isClosed))
  have cov (y : Y) : ∃ n, y ∈ D n := by
    refine ⟨Nat.find (cover y),Nat.find_spec (cover y),?_⟩
    rintro hh
    obtain ⟨k,hk⟩ := mem_iUnion.mp hh
    obtain ⟨hjk,hyk⟩ := mem_iUnion.mp hk
    exact Nat.find_min (cover y) (Finset.mem_range.mp hjk) hyk
  have uniq {i j : ℕ} {y : Y} (hi : y ∈ D i) (hj : y ∈ D j) : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · exact (hj.2 (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr h,hi.1⟩)).elim
    · exact h
    · exact (hi.2 (mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr h,hj.1⟩)).elim
  let U := ⋃ i, ⋃ (_ : C i ⊆ A), D i
  have e : Uᶜ = ⋃ i, ⋃ (_ : ¬ C i ⊆ A), D i := by
    ext y
    constructor
    · intro hy
      obtain ⟨n,hn⟩ := cov y
      exact mem_iUnion₂.mpr ⟨n,fun h => hy (mem_iUnion₂.mpr ⟨n,h,hn⟩),hn⟩
    · intro hy hx
      obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp hy
      obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp hx
      exact hi ((uniq hy hx).symm ▸ hj)
  refine ⟨U,⟨by rw [← isOpen_compl_iff,e]; exact isOpen_iUnion fun i => isOpen_iUnion fun _ => hd i,
    isOpen_iUnion fun i => isOpen_iUnion fun _ => hd i⟩,?_,?_⟩
  · intro y hy
    obtain ⟨i,hi⟩ := cov y
    exact mem_iUnion₂.mpr ⟨i, (sub i).resolve_right (fun h => hy (h hi.1)),hi⟩
  · intro y hy
    obtain ⟨i,h,hi⟩ := mem_iUnion₂.mp hy
    exact h hi.1

end

/- Surround a point by a small neighborhood avoiding the remainder on its boundary. -/
section

open TopologicalSpace

lemma dualCut {Y : Type} [MetricSpace Y] [SecondCountableTopology Y]
    {R : Set Y} (hz : TopologicalSpace.IsTopologicalBasis {U : Set R | IsClopen U}) (A B : Set R) (ha : IsOpen A) (hb : IsOpen B)
    (all : ∀ x, x ∈ A ∨ x ∈ B) :
    ∃ U : Set R, IsClopen U ∧ Bᶜ ⊆ U ∧ U ⊆ A := by
  let S := {V : Set R | IsClopen V ∧ (V ⊆ A ∨ V ⊆ B)}
  have fill : ∀ x : R, x ∈ ⋃₀ S := by
    intro x
    rcases all x with h|h
    · obtain ⟨V,hv,hx,hsub⟩ := hz.exists_subset_of_mem_open h ha
      exact mem_sUnion.mpr ⟨V,⟨hv,Or.inl hsub⟩,hx⟩
    · obtain ⟨V,hv,hx,hsub⟩ := hz.exists_subset_of_mem_open h hb
      exact mem_sUnion.mpr ⟨V,⟨hv,Or.inr hsub⟩,hx⟩
  obtain ⟨T,ht,hsub,hcov⟩ := isOpen_sUnion_countable S
    (fun V h => h.1.isOpen)
  obtain ⟨C,hC⟩ := (ht.insert ∅).exists_eq_range (Set.insert_nonempty _ _)
  have hc : ∀ n, C n ∈ S := by
    intro n
    have H : C n ∈ insert ∅ T := by rw [hC]; exact mem_range_self n
    rcases Set.mem_insert_iff.mp H with he|ht'
    · rw [he]
      exact ⟨isClopen_empty,Or.inl (empty_subset _)⟩
    · exact hsub ht'
  refine disjointify C (fun n => (hc n).1) ?_ (fun n => (hc n).2)
  intro x
  obtain ⟨V,hv,hx⟩ := mem_sUnion.mp (show x ∈ ⋃₀ T by rw [hcov]; exact fill x)
  obtain ⟨n,rfl⟩ : V ∈ Set.range C := hC ▸ (mem_insert_of_mem _ hv)
  exact ⟨n,hx⟩

lemma separator {Y : Type} [MetricSpace Y] [SecondCountableTopology Y]
    {R : Set Y} (hz : TopologicalSpace.IsTopologicalBasis {U : Set R | IsClopen U}) {x : Y} (hx : x ∉ R) {r : ℝ} (hr : 0 < r) :
    ∃ W : Set Y, IsOpen W ∧ x ∈ W ∧ W ⊆ Metric.ball x r ∧
      ∀ y ∈ R, y ∈ closure W → y ∈ W := by
  let A : Set R := Subtype.val ⁻¹' Metric.ball x r
  let B : Set R := Subtype.val ⁻¹' (Metric.closedBall x (r/2))ᶜ
  have all : ∀ a : R, a ∈ A ∨ a ∈ B := by
    intro a
    change dist a.val x < r ∨ ¬ dist a.val x ≤ r/2
    by_cases h : dist a.val x < r
    · exact Or.inl h
    · exact Or.inr (by linarith)
  obtain ⟨U,hu,hbu,hua⟩ := dualCut hz A B
    (Metric.isOpen_ball.preimage continuous_subtype_val)
    (Metric.isClosed_closedBall.isOpen_compl.preimage continuous_subtype_val) all
  let S := Subtype.val '' U
  let T := Subtype.val '' Uᶜ
  have hs : ∀ y : R, y.val ∈ closure S → y ∈ U := by
    intro y hy
    rw [← hu.isClosed.closure_eq,Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    exact hy
  have ht : ∀ y : R, y.val ∈ closure T → y ∈ Uᶜ := by
    intro y hy
    rw [← hu.compl.isClosed.closure_eq,Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    exact hy
  have hxt : x ∉ closure T := by
    have sub : T ⊆ (Metric.ball x (r/2))ᶜ := by
      rintro y ⟨a,ha,rfl⟩ h
      exact ha (hbu fun hB => hB (Metric.ball_subset_closedBall h))
    exact fun h => closure_minimal sub Metric.isOpen_ball.isClosed_compl h
      (Metric.mem_ball_self (half_pos hr))
  have ds : Disjoint (closure (insert x S)) T := by
    rw [← singleton_union,closure_union,isClosed_singleton.closure_eq,singleton_union]
    apply Set.disjoint_left.mpr
    rintro y hy ⟨a,ha,rfl⟩
    rcases Set.mem_insert_iff.mp hy with h|h
    · exact hx (h ▸ a.prop)
    · exact ha (hs a h)
  have dt : Disjoint (insert x S) (closure T) := by
    apply Set.disjoint_left.mpr
    intro y hy hc
    rcases Set.mem_insert_iff.mp hy with h|⟨a,ha,rfl⟩
    · exact hxt (h ▸ hc)
    · exact ht a hc ha
  obtain ⟨O,P,ho,hp,hso,htp,hdis⟩ := separatedNhds_iff_disjoint.mpr (completely_normal ds dt)
  refine ⟨O ∩ Metric.ball x r,ho.inter Metric.isOpen_ball,
    ⟨hso (mem_insert _ _),Metric.mem_ball_self hr⟩,inter_subset_right,?_⟩
  intro y hy hc
  let a : R := ⟨y,hy⟩
  have h : a ∈ U := by
    by_contra hn
    have hs' : O ∩ Metric.ball x r ⊆ Pᶜ := fun _ h h' => Set.disjoint_left.mp hdis h.1 h'
    exact closure_minimal hs' hp.isClosed_compl hc (htp ⟨a,hn,rfl⟩)
  exact ⟨hso (mem_insert_of_mem x ⟨a,h,rfl⟩),hua h⟩

end

/- Clopen cuts for the rational tag and the irrational ambient coordinates. -/
section

lemma ltCut {Y : Type} [TopologicalSpace Y] {f : Y → ℝ} (hf : Continuous f)
    {r : ℝ} (hne : ∀ x, f x ≠ r) : IsClopen {x | f x < r} := by
  refine ⟨?_, isOpen_lt hf continuous_const⟩
  have E : {x | f x < r} = {x | f x ≤ r} := Set.ext fun x => show f x < r ↔ f x ≤ r from ⟨fun h => h.le,fun h => lt_of_le_of_ne h (hne x)⟩
  rw [E]
  exact isClosed_le hf continuous_const

lemma gtCut {Y : Type} [TopologicalSpace Y] {f : Y → ℝ} (hf : Continuous f)
    {r : ℝ} (hne : ∀ x, f x ≠ r) : IsClopen {x | r < f x} := by
  refine ⟨?_, isOpen_lt continuous_const hf⟩
  have E : {x | r < f x} = {x | r ≤ f x} := Set.ext fun x => show r < f x ↔ r ≤ f x from ⟨fun h => h.le,fun h => lt_of_le_of_ne h (hne x).symm⟩
  rw [E]
  exact isClosed_le continuous_const hf

variable {X : Set L2}

lemma Marked.skip (M : Marked X) {V : Set X} (hv : IsOpen V) (hne : V.Nonempty) (q : ℚ) :
    ∃ C : Set X, IsClopen C ∧ (V ∩ C).Nonempty ∧ ∀ z ∈ C, M.tag z ≠ (q:ℝ) := by
  obtain ⟨x,hx,h⟩ := M.varies V hv hne q
  have ha : ∀ r : ℝ, Irrational r → ∀ y, M.tag y ≠ r := by
    intro r hr y hy
    obtain ⟨t,ht⟩ := M.tags y
    exact hr.ne_rat t (hy.symm.trans ht)
  rcases h.lt_or_gt with h|h
  · obtain ⟨r,hr,h1,h2⟩ := exists_irrational_btwn h
    exact ⟨_,ltCut M.cont (ha r hr),⟨x,hx,h1⟩,fun _ hy => (lt_trans hy h2).ne⟩
  · obtain ⟨r,hr,h1,h2⟩ := exists_irrational_btwn h
    exact ⟨_,gtCut M.cont (ha r hr),⟨x,hx,h2⟩,fun _ hy => (lt_trans h1 hy).ne'⟩

lemma oneCut (hX : X ⊆ completeErdos) (z : X) (i : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : Set X, IsClopen C ∧ z ∈ C ∧ ∀ y ∈ C, dist (y.val i) (z.val i) < δ := by
  let f (y : X) := y.val i
  have hf : Continuous f := (evCont i).comp continuous_subtype_val
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (sub_lt_self (f z) hd)
  obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (lt_add_of_pos_right (f z) hd)
  refine ⟨_, (gtCut hf (fun y => hX y.prop i a)).inter
    (ltCut hf (fun y => hX y.prop i b)), ⟨ha',hb⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  change (a:ℝ) < f y at hy
  change f y < (b:ℝ) at hy'
  change dist (f y) (f z) < δ
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

lemma finiteCut (hX : X ⊆ completeErdos) (z : X) (s : Finset ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : Set X, IsClopen C ∧ z ∈ C ∧ ∀ y ∈ C, ∀ i ∈ s, dist (y.val i) (z.val i) < δ := by
  choose D hD hz hd' using fun i => oneCut hX z i hd
  refine ⟨⋂ i ∈ s, D i, isClopen_biInter_finset (fun i _ => hD i),
    mem_iInter₂.mpr (fun i _ => hz i),?_⟩
  intro y hy i hi
  exact hd' i y (mem_iInter₂.mp hy i hi)

lemma avoid (hX : X ⊆ completeErdos) (z : X) (i : ℕ) (q : ℚ) :
    ∃ C : Set X, IsClopen C ∧ z ∈ C ∧ ∀ x ∈ closure (Subtype.val '' C), x i ≠ (q:ℝ) := by
  let f (y : X) := y.val i
  have hf : Continuous f := (evCont i).comp continuous_subtype_val
  rcases (hX z.prop i q).lt_or_gt with h|h
  · obtain ⟨b,hb,hb'⟩ := exists_rat_btwn h
    refine ⟨_,ltCut hf (fun y => hX y.prop i b),hb,?_⟩
    intro x hx
    apply (lt_of_le_of_lt ?_ hb').ne
    refine closure_minimal ?_ (isClosed_le (evCont i) continuous_const) hx
    rintro y ⟨a,ha,rfl⟩
    exact (Set.mem_ofPred.mp ha).le
  · obtain ⟨b,hb,hb'⟩ := exists_rat_btwn h
    refine ⟨_,gtCut hf (fun y => hX y.prop i b),hb',?_⟩
    intro x hx
    apply (lt_of_lt_of_le hb ?_).ne'
    refine closure_minimal ?_ (isClosed_le continuous_const (evCont i)) hx
    rintro y ⟨a,ha,rfl⟩
    exact (Set.mem_ofPred.mp ha).le

end

/- Every clopen set that meets the chosen open set also meets its frontier. -/
section

variable {X : Set L2}

def pullMark {Y : Type} [TopologicalSpace Y] (e : X ≃ₜ Y) (M : Marked Y) : Marked X where
  region := e ⁻¹' M.region
  op := M.op.preimage e.continuous
  ne := by
    obtain ⟨y,hy⟩ := M.ne
    exact ⟨e.symm y, show e (e.symm y) ∈ M.region by rwa [e.apply_symm_apply]⟩
  large := by
    intro D hD h hne
    obtain ⟨x,hx⟩ := hne
    refine M.large (e.symm ⁻¹' D) (hD.preimage e.symm.continuous) ?_
      ⟨e x, show e.symm (e x) ∈ D by rwa [e.symm_apply_apply]⟩
    intro y hy
    simpa using (show e (e.symm y) ∈ M.region from h hy)
  tag := M.tag ∘ e
  tags := fun x => M.tags (e x)
  cont := M.cont.comp e.continuous
  varies := by
    rintro V ho ⟨x,hx⟩ q
    obtain ⟨y,hy,ht⟩ := M.varies (e.symm ⁻¹' V) (ho.preimage e.symm.continuous)
      ⟨e x, show e.symm (e x) ∈ V by rwa [e.symm_apply_apply]⟩ q
    exact ⟨e.symm y,hy,by simpa using ht⟩

structure Arena (M : Marked X) where
  V : Set X
  op : IsOpen V
  ne : V.Nonempty
  sub : V ⊆ M.region
  cap : ℝ
  bdd : ∀ x ∈ frontier V, ‖x.val‖ ≤ cap
  safe : ∀ y ∈ closure (Subtype.val '' frontier V), y ∈ completeErdos → y ∈ X

variable {M : Marked X} (A : Arena M)

def witness (C : Set X) (A : Arena M) := Subtype.val '' (C ∩ frontier A.V)

lemma Arena.touch {C : Set X} (hc : IsClopen C) (h : (A.V ∩ C).Nonempty) :
    (witness C A).Nonempty := by
  by_contra hn
  have E : A.V ∩ C = closure A.V ∩ C := by
    refine Set.Subset.antisymm (fun y hy => ⟨subset_closure hy.1,hy.2⟩) ?_
    rintro x ⟨hx,hxc⟩
    refine ⟨?_,hxc⟩
    by_contra h'
    have hfr : x ∈ frontier A.V := by rw [A.op.frontier_eq]; exact ⟨hx,h'⟩
    exact hn ⟨x.val,x,⟨hxc,hfr⟩,rfl⟩
  apply M.large _ ⟨?_,A.op.inter hc.isOpen⟩ (inter_subset_left.trans A.sub) h
  rw [E]
  exact isClosed_closure.inter hc.isClosed

lemma Arena.hit {C : Set X} (hc : IsOpen C) {y : X}
    (hy : y ∈ C) (hf : y ∈ frontier A.V) : (A.V ∩ C).Nonempty := by
  obtain ⟨x,hx,ht⟩ := mem_closure_iff.mp (frontier_subset_closure hf) C hc hy
  exact ⟨x,ht,hx⟩

end

/- The frontier in the copy is relatively closed in complete Erdős space. -/
section

variable {X : Set L2}

lemma arenaExists (M : Marked X) (hz : ZeroDim (completeErdos \ X)) :
    Nonempty (Arena M) := by
  let : TopologicalSpace.SeparableSpace L2 := smallTopology
  obtain ⟨x,hx⟩ := M.ne
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp M.op x hx
  obtain ⟨W,hw,hxw,hsub,hs⟩ := separator hz
    (x := x.val) (fun h => h.2 x.prop) hr
  let V : Set X := Subtype.val ⁻¹' W
  have sub : V ⊆ M.region := fun y hy => hball (show dist y.val x.val < r from hsub hy)
  have ho : IsOpen V := hw.preimage continuous_subtype_val
  have bound : Subtype.val '' frontier V ⊆ closure W \ W := by
    rintro y ⟨z,hz',rfl⟩
    rw [ho.frontier_eq] at hz'
    have hc := hz'.1
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image] at hc
    exact ⟨closure_mono (image_preimage_subset _ _) hc,hz'.2⟩
  refine ⟨⟨V,ho,⟨x,hxw⟩,sub,r + ‖x.val‖,?_,?_⟩⟩
  · intro y hy
    have ball : y.val ∈ Metric.closedBall x.val r :=
      closure_minimal (hsub.trans Metric.ball_subset_closedBall)
        Metric.isClosed_closedBall (bound ⟨y,hy,rfl⟩).1
    have h := Metric.mem_closedBall.mp ball
    linarith [norm_sub_norm_le y.val x.val, dist_eq_norm y.val x.val]
  · intro y hy he
    have h := closure_minimal bound (isClosed_closure.sdiff hw) hy
    by_contra hn
    exact h.2 (hs y ⟨he,hn⟩ h.1)

end

/- A single refinement step: avoid a tag and a coordinate value, and shrink. -/
section

variable {X : Set L2} {M : Marked X} (A : Arena M)

abbrev Piece (A : Arena M) := {C : Set X // IsClopen C ∧ (A.V ∩ C).Nonempty}

def traceSet {A : Arena M} (C : Piece A) := witness C.val A

lemma traceMon {C D : Set X} (h : C ⊆ D) : witness C A ⊆ witness D A := by
  rintro _ ⟨y,⟨hc,hy⟩,rfl⟩
  exact ⟨y,⟨h hc,hy⟩,rfl⟩

lemma traceClosed (C : Piece A) {x : X} (hx : x.val ∈ closure (traceSet C)) :
    x ∈ C.val := by
  have hc : x ∈ closure (C.val ∩ frontier A.V) := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    exact hx
  exact (closure_minimal inter_subset_left C.prop.1.isClosed hc)

lemma refined (hX : X ⊆ completeErdos) (i : ℕ) (q : ℚ) (C : Piece A)
    {ε : ℝ} (he : 0 < ε) :
    ∃ D : Piece A, traceSet D ⊆ traceSet C ∧
      ((∀ x ∈ D.val, M.tag x ≠ (q:ℝ)) ∧ (∀ y ∈ closure (traceSet D), y i ≠ (q:ℝ))) ∧
      Thin (traceSet D) ε := by
  obtain ⟨J,hj,hmeet,hs⟩ := M.skip (A.op.inter C.prop.1.isOpen) C.prop.2 q
  let G := C.val ∩ J
  have hg : IsClopen G := C.prop.1.inter hj
  have hne : (witness G A).Nonempty := A.touch hg (by simpa [G,inter_assoc] using hmeet)
  have hb : ∀ x ∈ witness G A, ‖x‖ ≤ A.cap := by
    rintro _ ⟨z,⟨_,hz⟩,rfl⟩
    exact A.bdd z hz
  obtain ⟨_,⟨z,⟨hzg,hzf⟩,rfl⟩,s,δ,hd,hthin⟩ := near_cut hne hb he
  obtain ⟨U,hu,hzu,near⟩ := finiteCut hX z s hd
  obtain ⟨W,hw,hzw,away⟩ := avoid hX z i q
  let D := G ∩ (U ∩ W)
  have hc : IsClopen D := hg.inter (hu.inter hw)
  have nd : (A.V ∩ D).Nonempty := A.hit hc.isOpen ⟨hzg,hzu,hzw⟩ hzf
  refine ⟨⟨D,hc,nd⟩,traceMon A (show D ⊆ C.val from fun _ h => h.1.1),
    ⟨fun _ h => hs _ h.1.2,?_⟩,hthin.mono ?_⟩
  · intro y hy
    refine away y (closure_mono ?_ hy)
    rintro _ ⟨x,⟨hx,_⟩,rfl⟩
    exact ⟨x,hx.2.2,rfl⟩
  · rintro _ ⟨x,⟨hx,hf⟩,rfl⟩
    exact ⟨⟨x,⟨hx.1,hf⟩,rfl⟩,near x hx.2.1⟩

end

/- Diagonalize over all coordinates and rational numbers. -/
section

lemma impossible {X : Set L2} (hX : X ⊆ completeErdos)
    (hz : ZeroDim (completeErdos \ X)) (M : Marked X) : False := by
  obtain ⟨A⟩ := arenaExists M hz
  obtain ⟨e,he⟩ := exists_surjective_nat (ℕ × ℚ)
  let Q : ℕ → Piece A → Prop := fun n D =>
    (∀ x ∈ D.val, M.tag x ≠ ((e n).2:ℝ)) ∧
    (∀ y ∈ closure (traceSet D), y (e n).1 ≠ ((e n).2:ℝ))
  have start : (A.V ∩ univ).Nonempty := by simpa using A.ne
  obtain ⟨x,hx⟩ := fusion traceSet Q ⟨univ,isClopen_univ,start⟩
    (fun d => A.touch d.prop.1 d.prop.2)
    (fun n C => refined A hX (e n).1 (e n).2 C (gap_pos n))
  have h : ∀ i : ℕ, ∀ q : ℚ, ∃ d : Piece A,
      (∀ y ∈ d.val, M.tag y ≠ (q:ℝ)) ∧ x i ≠ (q:ℝ) ∧ x ∈ closure (traceSet d) := by
    intro i q
    obtain ⟨n,hn⟩ := he (i,q)
    obtain ⟨d,hq,hc,_⟩ := hx n
    exact ⟨d,by simpa [hn] using hq.1,by simpa [hn] using hq.2 x hc,hc⟩
  have hec : x ∈ completeErdos := by
    intro i q
    obtain ⟨_,_,hi,_⟩ := h i q
    exact hi
  have hx' : x ∈ X := by
    obtain ⟨d,_,_,hc⟩ := h 0 0
    exact A.safe _ (closure_mono (image_mono inter_subset_right) hc) hec
  let z : X := ⟨x,hx'⟩
  obtain ⟨q,hq⟩ := M.tags z
  obtain ⟨d,hd,_,hc⟩ := h 0 q
  exact hd z (traceClosed A d hc) hq

end

end CoreCuts
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352788.main) := by
  rintro ⟨X,hX,hz,h⟩
  rcases h with e | e
  · exact CoreCuts.impossible hX hz (CoreCuts.pullMark (Classical.choice e) CoreCuts.markedE)
  · exact CoreCuts.impossible hX hz (CoreCuts.pullMark (Classical.choice e) CoreCuts.markedProd)
