import OMAStatements.S_mo_120508

open OMA.S_mo_120508
open Set Function Filter TopologicalSpace
open scoped Topology

namespace OMA.P_mo_120508

noncomputable instance : AddSemigroup (Ultrafilter ℕ) := Ultrafilter.addSemigroup

noncomputable def act {X : Type*} [TopologicalSpace X] (T : X → X)
    (p : Ultrafilter ℕ) (x : X) : X := Ultrafilter.extend (fun n => T^[n] x) p

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {T : X → X}

lemma act_cont (x : X) : Continuous (fun p => act T p x) :=
  continuous_ultrafilter_extend _

lemma act_lim (p : Ultrafilter ℕ) (x : X) :
    Tendsto (fun n => T^[n] x) (↑p : Filter ℕ) (𝓝 (act T p x)) := by
  unfold Filter.Tendsto
  rw [← Ultrafilter.coe_map]
  exact ultrafilter_extend_eq_iff.mp (rfl : act T p x = act T p x)

lemma act_pure (n : ℕ) (x : X) : act T (pure n) x = T^[n] x :=
  ultrafilter_extend_pure _ _

lemma act_add (hT : Continuous T) (p q : Ultrafilter ℕ) (x : X) :
    act T (p + q) x = act T p (act T q x) := by
  apply ultrafilter_extend_eq_iff.mpr
  rw [Ultrafilter.coe_map]
  intro U hU
  change ∀ᶠ n in (↑(p + q) : Filter ℕ), T^[n] x ∈ U
  rw [Ultrafilter.eventually_add]
  obtain ⟨V,hVU,ho,hv⟩ := mem_nhds_iff.mp hU
  have hev : ∀ᶠ n in (↑p : Filter ℕ), T^[n] (act T q x) ∈ V :=
    act_lim p (act T q x) (ho.mem_nhds hv)
  filter_upwards [hev] with n hn
  have hh := (hT.iterate n).continuousAt.tendsto.comp (act_lim (T := T) q x)
  have hev2 : ∀ᶠ m in (↑q : Filter ℕ), T^[n] (T^[m] x) ∈ V := hh (ho.mem_nhds hn)
  filter_upwards [hev2] with m hm
  exact hVU (by simpa only [iterate_add_apply] using hm)

lemma closed_min_ideal (K : Set (Ultrafilter ℕ)) (hc : IsClosed K) (hn : K.Nonempty)
    (hi : ∀ p q, q ∈ K → p + q ∈ K) :
    ∃ I : Set (Ultrafilter ℕ), IsClosed I ∧ I.Nonempty ∧ I ⊆ K ∧
      (∀ p q, q ∈ I → p + q ∈ I) ∧
      ∀ p q, p ∈ I → q ∈ I → ∃ r, r + q = p := by
  let S : Set (Set (Ultrafilter ℕ)) :=
    {I | IsClosed I ∧ I.Nonempty ∧ I ⊆ K ∧ ∀ p q, q ∈ I → p + q ∈ I}
  have hmin : ∃ I, Minimal (· ∈ S) I := by
    refine zorn_superset S fun c hcs hc' => ?_
    obtain rfl | hne := c.eq_empty_or_nonempty
    · exact ⟨K, ⟨hc, hn, Subset.rfl, hi⟩, by simp⟩
    refine ⟨⋂₀ c, ⟨isClosed_sInter fun s hs => (hcs hs).1, ?_, ?_, ?_⟩,
      fun s hs => sInter_subset_of_mem hs⟩
    · convert! @IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        _ _ _ hne.coe_sort ((↑) : c → Set (Ultrafilter ℕ)) ?_ ?_ ?_ ?_
      · exact sInter_eq_iInter
      · exact DirectedOn.directed_val (IsChain.directedOn hc'.symm)
      · exact fun i => (hcs i.prop).2.1
      · exact fun i => (hcs i.prop).1.isCompact
      · exact fun i => (hcs i.prop).1
    · obtain ⟨s, hs⟩ := hne
      exact (sInter_subset_of_mem hs).trans (hcs hs).2.2.1
    · intro p q hq
      exact mem_sInter.mpr fun s hs => (hcs hs).2.2.2 p q (mem_sInter.mp hq s hs)
  obtain ⟨I, hI⟩ := hmin
  obtain ⟨hcI, hnI, hsI, hiI⟩ := hI.prop
  refine ⟨I, hcI, hnI, hsI, hiI, fun p q hp hq => ?_⟩
  let J : Set (Ultrafilter ℕ) := range (fun r => r + q)
  have hJI : J ⊆ I := by rintro _ ⟨r, rfl⟩; exact hiI r q hq
  have eq : J = I := hI.eq_of_subset
    ⟨isCompact_range (Ultrafilter.continuous_add_left q) |>.isClosed, range_nonempty _,
      hJI.trans hsI, by
        rintro a _ ⟨b, rfl⟩
        exact ⟨a + b, add_assoc _ _ _⟩⟩ hJI
  exact show p ∈ J from eq ▸ hp

lemma acts_equal_of_prox (h : Proximal T (x := x) (y := y)) :
    ∃ p : Ultrafilter ℕ, act T p x = act T p y := by
  obtain ⟨w, hw⟩ := h
  let f : Ultrafilter ℕ → X × X := fun p => (act T p x, act T p y)
  have hc : IsClosed (range f) :=
    (isCompact_range ((act_cont x).prodMk (act_cont y))).isClosed
  have hs : range (fun n : ℕ => (T^[n] x, T^[n] y)) ⊆ range f := by
    rintro _ ⟨n, rfl⟩
    exact ⟨pure n, by simp [f, act_pure]⟩
  obtain ⟨p, hp⟩ := closure_minimal hs hc hw
  exact ⟨p, congrArg Prod.fst hp |>.trans (congrArg Prod.snd hp).symm⟩

lemma fix_in_ideal (hT : Continuous T) (hy : UniformRec T y)
    {I : Set (Ultrafilter ℕ)} (hc : IsClosed I) (hn : I.Nonempty)
    (hi : ∀ p q, q ∈ I → p + q ∈ I) :
    ∃ p ∈ I, act T p y = y := by
  obtain ⟨q, hq⟩ := hn
  have hcl : IsClosed ((fun p => act T p y) '' I) :=
    (hc.isCompact.image (act_cont y)).isClosed
  have hmem : y ∈ closure ((fun p => act T p y) '' I) := by
    apply mem_closure_iff.mpr
    intro U ho hyU
    obtain ⟨V, hv, hvc, hvs⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds hyU)
    obtain ⟨L, hL⟩ := hy (interior V) isOpen_interior (mem_interior_iff_mem_nhds.mpr hv)
    have hbig : ∀ᶠ m in (↑q : Filter ℕ), ∃ k : Fin (L+1), T^[↑k + m] y ∈ V := by
      filter_upwards [] with m
      obtain ⟨k,hk,hm⟩ := hL m
      exact ⟨⟨k, by omega⟩, interior_subset (by simpa [Nat.add_comm] using hm)⟩
    obtain ⟨k,hk⟩ := Ultrafilter.eventually_exists_iff.mp hbig
    have hh := (hT.iterate (k : ℕ)).continuousAt.tendsto.comp (act_lim (T := T) q y)
    have hv' : T^[↑k] (act T q y) ∈ V := hvc.mem_of_tendsto hh
      (by simpa only [Function.comp_apply, iterate_add_apply] using hk)
    refine ⟨act T (pure (↑k : ℕ) + q) y, ?_, ⟨_, hi _ _ hq, rfl⟩⟩
    rw [act_add hT, act_pure]
    exact hvs hv'
  rw [hcl.closure_eq] at hmem
  exact hmem

lemma rec_of_ideal (hT : Continuous T) {I : Set (Ultrafilter ℕ)} (hc : IsClosed I)
    (hi : ∀ p q, q ∈ I → p + q ∈ I)
    (hm : ∀ p q, p ∈ I → q ∈ I → ∃ r, r + q = p)
    {p : Ultrafilter ℕ} (hp : p ∈ I) (x : X) : UniformRec T (act T p x) := by
  intro U ho hu
  let V : ℕ → Set (Ultrafilter ℕ) := fun k => {q | T^[k] (act T q x) ∈ U}
  have hcov : I ⊆ ⋃ k, V k := by
    intro q hq
    obtain ⟨r, hr⟩ := hm p q hp hq
    have h : act T r (act T q x) ∈ U := by rwa [← act_add hT, hr]
    have hev : ∀ᶠ k in (↑r : Filter ℕ), T^[k] (act T q x) ∈ U :=
      act_lim r (act T q x) (ho.mem_nhds h)
    obtain ⟨k,hk⟩ := hev.exists
    exact mem_iUnion.mpr ⟨k,hk⟩
  obtain ⟨s,hs⟩ := hc.isCompact.elim_finite_subcover V
    (fun k => ho.preimage ((hT.iterate k).comp (act_cont x))) hcov
  refine ⟨s.sup id, fun m => ?_⟩
  have h := hs (hi (pure m) p hp)
  obtain ⟨k,hk⟩ := mem_iUnion.mp h
  obtain ⟨hks,hv⟩ := mem_iUnion.mp hk
  refine ⟨k, Finset.le_sup (f := id) hks, ?_⟩
  change T^[k] (act T (pure m + p) x) ∈ U at hv
  simpa only [act_add hT, act_pure, ← iterate_add_apply, Nat.add_comm k m] using hv

lemma prox_of_idem (hT : Continuous T) (p : Ultrafilter ℕ) (hp : p+p=p) (x : X) :
    Proximal T x (act T p x) := by
  refine ⟨act T p x, ?_⟩
  have h := (act_lim (T := T) p x).prodMk (act_lim (T := T) p (act T p x))
  rw [← act_add hT, hp] at h
  rw [← nhds_prod_eq] at h
  exact mem_closure_of_tendsto h (Eventually.of_forall fun n => mem_range_self n)

lemma shift_iter (n : ℕ) (a : X × (ℕ → Bool)) (k : ℕ) :
    ((fun v : X × (ℕ → Bool) => (v.1, fun i => v.2 (i+1)))^[n] a).2 k = a.2 (k+n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply']; simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (k+1)

end OMA.P_mo_120508

open OMA.P_mo_120508

theorem OMA.solution : type_of% @OMA.S_mo_120508.main := by
  classical
  intro S q B hS hB
  obtain ⟨D,x,y,U,ho,hy,hr,hprox,rfl⟩ := hS
  obtain ⟨p,hp⟩ := acts_equal_of_prox hprox
  let K : Set (Ultrafilter ℕ) := {p | act D.step p x = act D.step p y}
  obtain ⟨I,hc,hn,hs,hi,hm⟩ := closed_min_ideal K
    (isClosed_eq (act_cont x) (act_cont y)) ⟨p,hp⟩
    (by intro a b hb; change act D.step (a+b) x = act D.step (a+b) y
        simp only [act_add D.continuous_step, show act D.step b x = act D.step b y from hb])
  let J : Set (Ultrafilter ℕ) := I ∩ {p | act D.step p y = y}
  obtain ⟨a,ha,hay⟩ := fix_in_ideal D.continuous_step hr hc hn hi
  obtain ⟨p,hp,he⟩ := exists_idempotent_in_compact_add_subsemigroup
    Ultrafilter.continuous_add_left J ⟨a,ha,hay⟩
    ((hc.inter (isClosed_eq (act_cont y) continuous_const)).isCompact)
    (by intro a ha b hb
        exact ⟨hi a b hb.1, by change act D.step (a+b) y = y
                               rw [act_add D.continuous_step, hb.2, ha.2]⟩)
  have hpy : act D.step p x = y := (show act D.step p x = act D.step p y from hs hp.1).trans hp.2
  have hlarge : ∀ᶠ n in (↑p : Filter ℕ), D.step^[n] x ∈ U :=
    act_lim p x (ho.mem_nhds (hpy.symm ▸ hy))
  have hb : ∀ᶠ n in (↑p : Filter ℕ), ∃ j, n ∈ B j :=
    hlarge.mono fun n hn => hB n hn
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp hb
  let z : D.X × (ℕ → Bool) := (x, fun n => decide (n ∈ B j))
  let T : D.X × (ℕ → Bool) → D.X × (ℕ → Bool) := fun v => (v.1, fun i => v.2 (i+1))
  have hT : Continuous T := continuous_fst.prodMk (continuous_pi fun i => (continuous_apply (i+1)).comp continuous_snd)
  let W : Set (D.X × (ℕ → Bool)) := {v | v.2 0 = true}
  have hev : Continuous (fun v : D.X × (ℕ → Bool) => v.2 0) :=
    (continuous_apply 0).comp continuous_snd
  have hw : IsOpen W := IsOpen.preimage hev (isOpen_discrete ({true} : Set Bool))
  have hret (n : ℕ) : T^[n] z ∈ W ↔ n ∈ B j := by
    change _ = true ↔ _
    rw [shift_iter]
    simp [z]
  have hwy : act T p z ∈ W := by
    have hcw : IsClosed W := IsClosed.preimage hev (isClosed_discrete ({true} : Set Bool))
    apply hcw.mem_of_tendsto (act_lim (T := T) p z)
    exact hj.mono fun n hn => (hret n).mpr hn
  refine ⟨j, B j, Subset.rfl, ⟨⟨D.X × (ℕ → Bool), T, hT⟩, z, act T p z, W, hw,
    hwy, rec_of_ideal hT hc hi hm hp.1 z, prox_of_idem hT p he z, ?_⟩⟩
  ext n
  exact (hret n).symm
