import OMAStatements.S_mo_445258

namespace OMA.X_mo_445258

open Set Filter Topology TopologicalSpace
open OMA.S_mo_445258

abbrev Code := ℕ → Fin 3

noncomputable instance : MetricSpace Code := PiNat.metricSpace

noncomputable def midpoint (I : ℝ × ℝ) : ℝ := (I.1 + I.2) / 2

noncomputable def cut (I : ℝ × ℝ) (a : Fin 3) : ℝ × ℝ :=
  if a = 0 then I else if a = 1 then (midpoint I, I.2) else (I.1, midpoint I)

noncomputable def interval (c : Code) : ℕ → ℝ × ℝ
  | 0 => (-1, 1)
  | n + 1 => cut (interval c n) (c n)

def sectionAt (c : Code) (n : ℕ) : Set ℝ := Icc (interval c n).1 (interval c n).2

theorem cut_valid (I : ℝ × ℝ) (h : I.1 ≤ I.2) (a : Fin 3) :
    (cut I a).1 ≤ (cut I a).2 ∧ Icc (cut I a).1 (cut I a).2 ⊆ Icc I.1 I.2 := by
  unfold cut
  split_ifs <;> try dsimp [midpoint]
  · exact ⟨h, Subset.rfl⟩
  · exact ⟨by linarith, Icc_subset_Icc (by linarith) le_rfl⟩
  · exact ⟨by linarith, Icc_subset_Icc le_rfl (by linarith)⟩

theorem interval_valid (c : Code) : ∀ n, (interval c n).1 ≤ (interval c n).2
  | 0 => by norm_num [interval]
  | n + 1 => (cut_valid _ (interval_valid c n) _).1

theorem section_anti (c : Code) : Antitone (sectionAt c) := by
  apply antitone_nat_of_succ_le
  intro n
  exact (cut_valid _ (interval_valid c n) _).2

theorem interval_congr {c d : Code} {n : ℕ} (h : d ∈ PiNat.cylinder c n) :
    interval d n = interval c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [interval, interval, ih (PiNat.cylinder_anti c n.le_succ h),
      PiNat.mem_cylinder_iff.1 h n n.lt_succ_self]

theorem cylinder_clopen (c : Code) (n : ℕ) : IsClopen (PiNat.cylinder c n) := by
  refine ⟨?_, PiNat.isOpen_cylinder (fun _ => Fin 3) _ _⟩
  rw [PiNat.cylinder_eq_pi]
  exact isClosed_set_pi fun _ _ => isClosed_singleton

theorem continuous_interval (n : ℕ) : Continuous (fun c : Code => interval c n) := by
  rw [continuous_iff_continuousAt]
  intro c
  apply continuousAt_const.congr
  filter_upwards [(cylinder_clopen c n).isOpen.mem_nhds (PiNat.self_mem_cylinder c n)] with d hd
  exact (interval_congr hd).symm

def finiteCode (c : Code) : Prop := ∃ n, ∀ i, n ≤ i → c i = 0

theorem finiteCode_countable : {c : Code | finiteCode c}.Countable := by
  classical
  let ext : (n : ℕ) → (Fin n → Fin 3) → Code := fun n digits i =>
    if hi : i < n then digits ⟨i, hi⟩ else 0
  refine (countable_iUnion fun n : ℕ => countable_range (ext n)).mono ?_
  rintro c ⟨n, hn⟩
  refine mem_iUnion.2 ⟨n, ?_⟩
  refine ⟨fun i => c i, funext fun i => ?_⟩
  by_cases hi : i < n
  · simp [ext, hi]
  · simp [ext, hi, hn i (le_of_not_gt hi)]

theorem stable_interval {c : Code} {n m : ℕ} (hn : ∀ i, n ≤ i → c i = 0)
    (hnm : n ≤ m) : interval c m = interval c n := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => rw [interval, hn m hm, ih]; simp [cut]

def envelope : Set (Code × ℝ) := {p | ∀ n, p.2 ∈ sectionAt p.1 n}

theorem envelope_closed : IsClosed envelope := by
  rw [show envelope = ⋂ n : ℕ,
      {p : Code × ℝ | (interval p.1 n).1 ≤ p.2} ∩ {p | p.2 ≤ (interval p.1 n).2} by
    ext p; simp [envelope, sectionAt, forall_and]]
  exact isClosed_iInter fun n => (isClosed_le ((continuous_interval n).comp continuous_fst).fst
    continuous_snd).inter (isClosed_le continuous_snd ((continuous_interval n).comp continuous_fst).snd)

theorem envelope_compact : IsCompact envelope := by
  refine (isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := (1 : ℝ)))).of_isClosed_subset envelope_closed ?_
  intro p hp
  exact ⟨mem_univ _, hp 0⟩

theorem envelope_finite_iff {c : Code} {y : ℝ} {n : ℕ}
    (hn : ∀ i, n ≤ i → c i = 0) : (c, y) ∈ envelope ↔ y ∈ sectionAt c n := by
  refine ⟨fun h => h n, fun h m => ?_⟩
  rcases le_total m n with hmn | hnm
  · exact section_anti c hmn h
  · rwa [sectionAt, stable_interval hn hnm]

def graphSet : Set (Code × ℝ) :=
  {p | p ∈ envelope ∧ ∀ n, (∀ i, n ≤ i → p.1 i = 0) → p.2 = midpoint (interval p.1 n)}

abbrev Curve := graphSet

theorem finite_graph {c : Code} {n : ℕ} (hn : ∀ i, n ≤ i → c i = 0) :
    (c, midpoint (interval c n)) ∈ graphSet := by
  have hv := interval_valid c n
  refine ⟨(envelope_finite_iff hn).2 ⟨by dsimp [midpoint]; linarith, by dsimp [midpoint]; linarith⟩,
    fun m hm => ?_⟩
  rcases le_total n m with h | h
  · rw [stable_interval hn h]
  · rw [stable_interval hm h]


theorem width_bound {c : Code} (h : ¬ finiteCode c) (k : ℕ) :
    ∃ n, (interval c n).2 - (interval c n).1 ≤ 2 * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => exact ⟨0, by norm_num [interval]⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨i, hni, hi⟩ : ∃ i, n ≤ i ∧ c i ≠ 0 := by
      by_contra! hnone
      exact h ⟨n, hnone⟩
    have hsub := section_anti c hni
    obtain ⟨hlo, hhi⟩ := (Icc_subset_Icc_iff (interval_valid c i)).1 hsub
    refine ⟨i + 1, ?_⟩
    rw [interval, pow_succ]
    unfold cut
    rw [if_neg hi]
    split_ifs <;> simp only [midpoint] <;> linarith

theorem narrow_interval {c : Code} (h : ¬ finiteCode c) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, (interval c n).2 - (interval c n).1 < ε := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (1 / 2 : ℝ) ^ k < ε / 2 :=
    exists_pow_lt_of_lt_one (by linarith) (by norm_num)
  obtain ⟨n, hn⟩ := width_bound h k
  exact ⟨n, by linarith⟩

def LocalZero {X : Type*} [TopologicalSpace X] (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → ∃ V, IsClopen V ∧ x ∈ V ∧ V ⊆ U

theorem cylinder_within {U : Set Code} {c : Code} (hU : IsOpen U) (hc : c ∈ U) :
    ∃ n, PiNat.cylinder c n ⊆ U := by
  obtain ⟨_, ⟨d, n, rfl⟩, hd, hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Fin 3)).exists_subset_of_mem_open hc hU
  exact ⟨n, fun z hz => hsub ((PiNat.mem_cylinder_iff_eq.1 hd) ▸ hz)⟩

theorem localZero_code (c : Code) : LocalZero c := by
  intro U hU hc
  obtain ⟨n, hn⟩ := cylinder_within hU hc
  exact ⟨_, cylinder_clopen c n, PiNat.self_mem_cylinder c n, hn⟩

theorem prod_open_rect {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {U : Set (A × B)} (hU : IsOpen U) {a : A} {b : B} (h : (a, b) ∈ U) :
    ∃ V W, IsOpen V ∧ IsOpen W ∧ a ∈ V ∧ b ∈ W ∧ V ×ˢ W ⊆ U := by
  have hh := hU.mem_nhds h
  rw [nhds_prod_eq] at hh
  obtain ⟨V, hV, W, hW, hsub⟩ := mem_prod_iff.1 hh
  obtain ⟨V', hVsub, hVo, haV⟩ := mem_nhds_iff.1 hV
  obtain ⟨W', hWsub, hWo, hbW⟩ := mem_nhds_iff.1 hW
  exact ⟨V', W', hVo, hWo, haV, hbW, (prod_mono hVsub hWsub).trans hsub⟩

theorem localZero_embedding {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : IsInducing f) {x : A} (hx : LocalZero (f x)) : LocalZero x := by
  intro U hU h
  obtain ⟨V, hV, rfl⟩ := hf.isOpen_iff.1 hU
  obtain ⟨W, hW, hxW, hWV⟩ := hx V hV h
  exact ⟨f ⁻¹' W, hW.preimage hf.continuous, hxW, preimage_mono hWV⟩

theorem localZero_prod {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {a : A} {b : B}
    (ha : LocalZero a) (hb : LocalZero b) : LocalZero (a, b) := by
  intro U hU hx
  obtain ⟨V, W, hV, hW, haV, hbW, hsub⟩ := prod_open_rect hU hx
  obtain ⟨Vc, hVc, haVc, hVcV⟩ := ha V hV haV
  obtain ⟨Wc, hWc, hbWc, hWcW⟩ := hb W hW hbW
  exact ⟨Vc ×ˢ Wc, ⟨hVc.isClosed.prod hWc.isClosed, hVc.isOpen.prod hWc.isOpen⟩,
    ⟨haVc, hbWc⟩, (prod_mono hVcV hWcW).trans hsub⟩

theorem localZero_open {A : Type*} [TopologicalSpace A] [RegularSpace A]
    {U : Set A} (hU : IsOpen U) {x : U} (hx : LocalZero x) : LocalZero x.val := by
  intro V hV hxV
  obtain ⟨J, hJ, hJc, hJU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds x.property)
  obtain ⟨K, hKJ, hKo, hxK⟩ := mem_nhds_iff.1 hJ
  obtain ⟨W, hW, hxW, hWV⟩ := hx (Subtype.val ⁻¹' (K ∩ V))
    ((hKo.inter hV).preimage continuous_subtype_val) ⟨hxK, hxV⟩
  let f : J → U := fun j => ⟨j.val, hJU j.property⟩
  have hpre : Subtype.val '' W = Subtype.val '' (f ⁻¹' W) := by
    ext a
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w.val, hKJ (hWV hw).1⟩, hw, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨f j, hj, rfl⟩
  refine ⟨Subtype.val '' W, ⟨?_, hU.isOpenEmbedding_subtypeVal.isOpenMap _ hW.isOpen⟩,
    mem_image_of_mem _ hxW, ?_⟩
  · rw [hpre]
    exact hJc.isClosedMap_subtype_val _ (hW.isClosed.preimage
      (continuous_subtype_val.subtype_mk _))
  · rintro a ⟨w, hw, rfl⟩
    exact (hWV hw).2

theorem half_fibre {c : Code} {y : ℝ} {n : ℕ}
    (hn : ∀ i, n ≤ i → c i = 0) (hy : y ∈ sectionAt c n) :
    ∃ a : Fin 3, a ≠ 0 ∧ ∀ m, n ≤ m →
      let d := Function.update c m a
      (d, y) ∈ envelope ∧ (d, midpoint (interval c n)) ∈ envelope := by
  let t := midpoint (interval c n)
  let a : Fin 3 := if t ≤ y then 1 else 2
  have ha : a ≠ 0 := by dsimp [a]; split_ifs <;> decide
  refine ⟨a, ha, fun m hnm => ?_⟩
  let d := Function.update c m a
  have hd : ∀ i, m + 1 ≤ i → d i = 0 := by
    intro i hi
    have him : i ≠ m := by omega
    simp [d, him, hn i (by omega)]
  have hdI : interval d (m + 1) = cut (interval c n) a := by
    rw [interval, interval_congr (PiNat.update_mem_cylinder c m a), stable_interval hn hnm]
    simp [d]
  have hmid := interval_valid c n
  have hlo := hy.1
  have hhi := hy.2
  change (d, y) ∈ envelope ∧ (d, midpoint (interval c n)) ∈ envelope
  rw [envelope_finite_iff hd, envelope_finite_iff hd]
  unfold sectionAt
  rw [hdI]
  unfold cut
  rw [if_neg ha]
  by_cases h : t ≤ y
  · simp only [a, if_pos h]
    exact ⟨⟨h, hhi⟩, ⟨le_rfl, by change (interval c n).1 ≤ (interval c n).2 at hmid; dsimp [midpoint]; linarith⟩⟩
  · simp only [a, if_neg h, if_neg (show (2 : Fin 3) ≠ 1 by decide)]
    exact ⟨⟨hlo, le_of_not_ge h⟩, ⟨by dsimp [midpoint]; linarith, le_rfl⟩⟩

def splitCodes (U V : Set (Code × ℝ)) : Set Code :=
  {c | ∃ s t : ℝ, (c, s) ∈ U ∩ envelope ∧ (c, t) ∈ V ∩ envelope}

theorem splitCodes_subset {U V : Set (Code × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    (hd : Disjoint U V) : splitCodes U V ⊆ Prod.fst '' (envelope \ (U ∪ V)) := by
  rintro c ⟨a, b, ha, hb⟩
  by_contra hc
  let f : ℝ → Code × ℝ := fun z => (c, z)
  let T : Set ℝ := {z | (c, z) ∈ envelope}
  have hT : T = Icc (sSup (Set.range fun n => (interval c n).1))
      (sInf (Set.range fun n => (interval c n).2)) := by
    have hbelow : BddAbove (Set.range fun n => (interval c n).1) := ⟨a, by
      rintro _ ⟨n, rfl⟩
      exact (ha.2 n).1⟩
    have habove : BddBelow (Set.range fun n => (interval c n).2) := ⟨a, by
      rintro _ ⟨n, rfl⟩
      exact (ha.2 n).2⟩
    ext z
    change (∀ n, (interval c n).1 ≤ z ∧ z ≤ (interval c n).2) ↔ _
    rw [mem_Icc, csSup_le_iff hbelow (range_nonempty _), le_csInf_iff habove (range_nonempty _)]
    simp [forall_and]
  have hconn : IsPreconnected (f '' T) := by
    rw [hT]
    exact isPreconnected_Icc.image f (continuous_const.prodMk continuous_id).continuousOn
  have hcov : f '' T ⊆ U ∪ V := by
    rintro _ ⟨z, hz, rfl⟩
    by_contra hy
    exact hc ⟨(c, z), ⟨hz, hy⟩, rfl⟩
  obtain ⟨z, _, hz⟩ := hconn U V hU hV hcov
    ⟨(c, a), ⟨a, ha.2, rfl⟩, ha.1⟩ ⟨(c, b), ⟨b, hb.2, rfl⟩, hb.1⟩
  exact Set.disjoint_left.1 hd hz.1 hz.2

theorem neighbors_split {U V : Set (Code × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    {c : Code} {n : ℕ} (hn : ∀ i, n ≤ i → c i = 0)
    (hc : (c, midpoint (interval c n)) ∈ U) {y : ℝ} (hy : (c, y) ∈ V ∩ envelope)
    {O : Set Code} (hO : IsOpen O) (hOc : c ∈ O) :
    ∃ d, d ∈ O ∩ splitCodes U V ∧ d ≠ c := by
  obtain ⟨U', _, hU', _, hcu, hmu, hzU⟩ := prod_open_rect hU hc
  obtain ⟨V', _, hV', _, hcv, hyv, hzV⟩ := prod_open_rect hV hy.1
  obtain ⟨m, hm⟩ := cylinder_within ((hU'.inter hV').inter hO) ⟨⟨hcu, hcv⟩, hOc⟩
  obtain ⟨a, ha, hhalf⟩ := half_fibre hn (hy.2 n)
  let d := Function.update c (max n m) a
  have hmem : d ∈ U' ∩ V' ∩ O := hm (PiNat.cylinder_anti c (le_max_right n m)
    (PiNat.update_mem_cylinder c (max n m) a))
  have hd := hhalf (max n m) (le_max_left n m)
  refine ⟨d, ⟨hmem.2, midpoint (interval c n), y,
    ⟨hzU ⟨hmem.1.1, hmu⟩, hd.2⟩, ⟨hzV ⟨hmem.1.2, hyv⟩, hd.1⟩⟩, ?_⟩
  intro h
  have he := congrFun h (max n m)
  exact ha (by simpa [d, hn (max n m) (le_max_left n m)] using he)

theorem no_split {U V : Set (Code × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    (hd : Disjoint U V) (hgraph : graphSet ⊆ U ∪ V) : splitCodes U V = ∅ := by
  let P := Prod.fst '' (envelope \ (U ∪ V))
  have hP : IsClosed P := ((envelope_compact.diff (hU.union hV)).image continuous_fst).isClosed
  have hfin : P ⊆ {c | finiteCode c} := by
    rintro _ ⟨⟨c, z⟩, hz, rfl⟩
    by_contra hf
    exact hz.2 (hgraph ⟨hz.1, fun n hn => (hf ⟨n, hn⟩).elim⟩)
  have hS : splitCodes U V ⊆ P := splitCodes_subset hU hV hd
  have hp : Preperfect (splitCodes U V) := by
    rw [preperfect_iff_nhds]
    intro c hc O hO
    obtain ⟨O', ho', hOo, hcO⟩ := mem_nhds_iff.1 hO
    obtain ⟨n, hn⟩ := hfin (hS hc)
    obtain ⟨a, b, ha, hb⟩ := hc
    obtain h | h := hgraph (finite_graph hn)
    · obtain ⟨d, hd, hne⟩ := neighbors_split hU hV hn h hb hOo hcO
      exact ⟨d, ⟨ho' hd.1, hd.2⟩, hne⟩
    · obtain ⟨d, hd, hne⟩ := neighbors_split hV hU hn h ha hOo hcO
      obtain ⟨y, z, hy, hz⟩ := hd.2
      exact ⟨d, ⟨ho' hd.1, z, y, hz, hy⟩, hne⟩
  by_contra h
  obtain ⟨f, hf, _, hfi⟩ := hp.perfect_closure.exists_nat_bool_injection
    ((nonempty_iff_ne_empty.2 h).mono subset_closure)
  have hc := (finiteCode_countable.mono (hP.closure_subset_iff.2 hS |>.trans hfin)).mono hf
  let := hc.to_subtype
  let fn : (ℕ → Bool) → Set.range f := fun x => ⟨f x, mem_range_self x⟩
  have hfn : Function.Injective fn := fun x y h => hfi (congrArg Subtype.val h)
  let := hfn.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨k, hk⟩ := hg (fun i => !(g i i))
  have hflip := congrFun hk k
  cases hh : g k k <;> simp [hh] at hflip


def zeroCode : Code := fun _ => 0

noncomputable def origin : Curve := ⟨(zeroCode, 0), by
  have h := finite_graph (c := zeroCode) (n := 0) (fun _ _ => rfl)
  simpa [interval, midpoint] using h⟩

theorem origin_bad : ¬ LocalZero origin := by
  intro h
  let N : Set Curve := {p | p.val.2 < 1 / 2}
  have hN : IsOpen N := isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const
  have hg : origin ∈ N := by change (0 : ℝ) < 1 / 2; norm_num
  obtain ⟨J, hJ, hgJ, hJN⟩ := h N hN hg
  let q : Code × ℝ := (zeroCode, 1)
  have hq : q ∈ envelope := (envelope_finite_iff (n := 0) (fun _ _ => rfl)).2
    (by norm_num [sectionAt, interval])
  let A : Set (Code × ℝ) := Subtype.val '' J
  let B : Set (Code × ℝ) := Subtype.val '' Jᶜ
  have hAheight : closure A ⊆ {p | p.2 ≤ 1 / 2} :=
    (isClosed_le continuous_snd continuous_const).closure_subset_iff.2 (by
      rintro _ ⟨p, hp, rfl⟩
      exact le_of_lt (show p.val.2 < 1 / 2 from hJN hp))
  have hqA : q ∉ closure A := fun hh => by
    have he : (1 : ℝ) ≤ 1 / 2 := hAheight hh
    norm_num at he
  have hAB : Disjoint (closure A) (insert q B) := by
    apply Set.disjoint_left.2
    intro p hpA hpB
    rcases hpB with rfl | ⟨x, hx, rfl⟩
    · exact hqA hpA
    · have hh : x ∈ closure J := by
        rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
        exact hpA
      exact hx (hJ.isClosed.closure_eq ▸ hh)
  have hBA : Disjoint A (closure (insert q B)) := by
    apply Set.disjoint_left.2
    rintro _ ⟨x, hx, rfl⟩ h
    change x.val ∈ closure ({q} ∪ B) at h
    rw [closure_union, closure_singleton] at h
    rcases h with hq' | hb
    · exact hqA (hq' ▸ subset_closure (mem_image_of_mem _ hx : x.val ∈ A))
    · have hh : x ∈ closure Jᶜ := by
        rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
        exact hb
      exact (hJ.isOpen.isClosed_compl.closure_eq ▸ hh) hx
  obtain ⟨U, V, hU, hV, hAU, hBV, huv⟩ :=
    separatedNhds_iff_disjoint.2 (completely_normal hAB hBA)
  have hcover : graphSet ⊆ U ∪ V := by
    intro p hp
    let x : Curve := ⟨p, hp⟩
    by_cases hh : x ∈ J
    · exact Or.inl (hAU ⟨x, hh, rfl⟩)
    · exact Or.inr (hBV (Or.inr ⟨x, hh, rfl⟩))
  have hs : zeroCode ∈ splitCodes U V :=
    ⟨0, 1, ⟨hAU ⟨origin, hgJ, rfl⟩, origin.property.1⟩, ⟨hBV (Or.inl rfl), hq⟩⟩
  rw [no_split hU hV huv hcover] at hs
  exact hs

theorem curve_good {x : Curve} (hx : ¬ finiteCode x.val.1) : LocalZero x := by
  intro U hU hxu
  obtain ⟨V, hV, rfl⟩ := IsEmbedding.subtypeVal.isInducing.isOpen_iff.1 hU
  obtain ⟨C, O, hC, hO, hc, ho, hsub⟩ := prod_open_rect hV hxu
  obtain ⟨m, hm⟩ := cylinder_within hC hc
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO _ ho
  obtain ⟨n, hn⟩ := narrow_interval hx hε
  let f : Curve → Code := fun p => p.val.1
  refine ⟨f ⁻¹' PiNat.cylinder x.val.1 (max m n), (cylinder_clopen _ _).preimage
    (continuous_fst.comp continuous_subtype_val), PiNat.self_mem_cylinder _ _, ?_⟩
  intro z hz
  apply hsub
  refine ⟨hm (PiNat.cylinder_anti _ (le_max_left m n) hz), hball ?_⟩
  have hzn := PiNat.cylinder_anti x.val.1 (le_max_right m n) hz
  have hzI := z.property.1 n
  change z.val.2 ∈ Icc (interval z.val.1 n).1 (interval z.val.1 n).2 at hzI
  rw [interval_congr hzn] at hzI
  have hxI := x.property.1 n
  change x.val.2 ∈ Icc (interval x.val.1 n).1 (interval x.val.1 n).2 at hxI
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hzI.1, hxI.2], by linarith [hzI.2, hxI.1]⟩

def badCurve : Set Curve := {x | ¬ LocalZero x}

theorem badCurve_countable : badCurve.Countable := by
  let F : badCurve → {c : Code | finiteCode c} := fun x =>
    ⟨x.val.val.1, by by_contra h; exact x.property (curve_good h)⟩
  let := finiteCode_countable.to_subtype
  apply Set.countable_coe_iff.1
  apply Function.Injective.countable (f := F)
  intro x y he
  have hec : x.val.val.1 = y.val.val.1 := congrArg Subtype.val he
  obtain ⟨n, hn⟩ := (F x).property
  have hn' : ∀ i, n ≤ i → y.val.val.1 i = 0 := by simpa only [← hec] using hn
  apply Subtype.ext
  apply Subtype.ext
  refine Prod.ext hec ?_
  calc
    x.val.val.2 = midpoint (interval x.val.val.1 n) := x.val.property.2 n hn
    _ = midpoint (interval y.val.val.1 n) := by rw [hec]
    _ = y.val.val.2 := (y.val.property.2 n hn').symm

theorem exists_avoid {s : Set ℝ} (hs : s.Countable) {a b : ℝ} (hab : a < b) :
    ∃ t, a < t ∧ t < b ∧ t ∉ s := by
  obtain ⟨t, ht, htc⟩ := (hs.dense_compl ℝ).inter_open_nonempty (Ioo a b) isOpen_Ioo
    (nonempty_Ioo.2 hab)
  exact ⟨t, ht.1, ht.2, htc⟩

theorem countable_localZero {X : Type*} [MetricSpace X] [Countable X] (x : X) : LocalZero x := by
  intro U hU hx
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hU x hx
  obtain ⟨r, hr, hre, hrneq⟩ := exists_avoid (countable_range (fun y : X => dist y x)) hε
  have hball : Metric.ball x r = Metric.closedBall x r := by
    ext y
    change dist y x < r ↔ dist y x ≤ r
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (fun he => hrneq ⟨y, he⟩)⟩
  refine ⟨Metric.ball x r, ⟨hball ▸ Metric.isClosed_closedBall, Metric.isOpen_ball⟩,
    Metric.mem_ball_self hr, (Metric.ball_subset_ball (le_of_lt hre)).trans hsub⟩


theorem zero_basis {X : Type*} [TopologicalSpace X] (h : ∀ x : X, LocalZero x) :
    HasSmallInductiveDimensionLT X 1 := by
  apply hasSmallInductiveDimensionLT_one_iff.2
  exact isTopologicalBasis_of_isOpen_of_nhds (fun _ ho => ho.isOpen)
    (fun x U hx hU => h x U hU hx)

theorem zero_of_basis {X : Type*} [TopologicalSpace X] (h : HasSmallInductiveDimensionLT X 1)
    (x : X) : LocalZero x := fun _ hU hx =>
  (hasSmallInductiveDimensionLT_one_iff.1 h).exists_subset_of_mem_open hx hU

def LocalOne {X : Type*} [TopologicalSpace X] (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U →
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∀ z : frontier V, LocalZero z

theorem one_basis {X : Type*} [TopologicalSpace X] (h : ∀ x : X, LocalOne x) :
    HasSmallInductiveDimensionLE X 1 := by
  let b : Set (Set X) := {V | IsOpen V ∧ ∀ z : frontier V, LocalZero z}
  refine HasSmallInductiveDimensionLT.succ 1 b
    (isTopologicalBasis_of_isOpen_of_nhds (fun _ hV => hV.1) ?_) (fun _ hV => zero_basis hV.2)
  intro x U hx hU
  obtain ⟨V, hV, hxV, hVU, hbound⟩ := h x U hU hx
  exact ⟨V, ⟨hV, hbound⟩, hxV, hVU⟩

theorem induced_factor {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {f : A → B} {g : B → C} {e : A → C}
    (he : IsInducing e) (hf : Continuous f) (hg : Continuous g) (h : ∀ x, g (f x) = e x) :
    IsInducing f := by
  apply IsInducing.of_comp hf hg
  rwa [show g ∘ f = e from funext h]

theorem localOne_embedding {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : IsInducing f) {x : A} (hx : LocalOne (f x)) : LocalOne x := by
  intro U hU hxu
  obtain ⟨V, hV, rfl⟩ := hf.isOpen_iff.1 hU
  obtain ⟨W, hW, hxW, hWV, hbound⟩ := hx V hV hxu
  refine ⟨f ⁻¹' W, hW.preimage hf.continuous, hxW, preimage_mono hWV, ?_⟩
  let g : frontier (f ⁻¹' W) → frontier W := fun z =>
    ⟨f z.val, hf.continuous.frontier_preimage_subset W z.property⟩
  have hg : IsInducing g := IsInducing.subtypeVal.of_comp_iff.1 (hf.comp IsInducing.subtypeVal)
  intro z
  exact localZero_embedding hg (hbound (g z))

theorem kernel_iff {X : Type*} [TopologicalSpace X] {s : Set X} (h : ∀ x : s, LocalOne x)
    (x : s) : x.val ∈ dimensionalKernel 1 s ↔ ¬ LocalZero x := by
  have hzero : hasSmallInductiveDimensionAtMost s x 0 ↔ LocalZero x := by
    constructor
    · intro hx U hU hxU
      obtain ⟨V, hV, hxV, hVU, hd⟩ := hx U ⟨hU, hxU⟩
      have hd' : HasSmallInductiveDimensionLT (frontier V) 0 := smallInductiveDimension_lt_iff.1 hd
      have he := hasSmallInductiveDimensionLT_zero_iff.1 hd'
      exact ⟨V, isClopen_iff_frontier_eq_empty.2 (isEmpty_coe_sort.1 he), hxV, hVU⟩
    · intro hx U hU
      obtain ⟨V, hV, hxV, hVU⟩ := hx U hU.1 hU.2
      refine ⟨V, hV.isOpen, hxV, hVU, ?_⟩
      apply smallInductiveDimension_lt_iff.2
      exact hasSmallInductiveDimensionLT_zero_iff.2 (isEmpty_coe_sort.2 hV.frontier_eq)
  have hone : hasSmallInductiveDimensionAtMost s x 1 := by
    intro U hU
    obtain ⟨V, hV, hxV, hVU, hbound⟩ := h x U hU.1 hU.2
    exact ⟨V, hV, hxV, hVU, smallInductiveDimension_lt_iff.2 (zero_basis hbound)⟩
  constructor
  · rintro ⟨y, hy, heq⟩ hx
    have hxy : y = x := Subtype.ext heq
    subst y
    exact hy.2 ⟨0, by omega, hzero.2 hx⟩
  · intro hx
    refine ⟨x, ⟨hone, ?_⟩, rfl⟩
    rintro ⟨k, hk, hdim⟩
    have : k = 0 := by omega
    subst k
    exact hx (hzero.1 hdim)

theorem kernel_subset {X : Type*} [TopologicalSpace X] (n : ℕ) (s : Set X) :
    dimensionalKernel n s ⊆ s := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property


abbrev doubleSet (D : Set Curve) : Set (Curve × Curve) := {p | p.2 = origin ∨ p.1 ∈ D}

abbrev Double (D : Set Curve) := doubleSet D

abbrev height (p : Curve) : ℝ := p.val.2

abbrev code (p : Curve) : Code := p.val.1

theorem height_continuous : Continuous height := continuous_snd.comp continuous_subtype_val

theorem code_continuous : Continuous code := continuous_fst.comp continuous_subtype_val

def box (c : Code) (n : ℕ) (a b : ℝ) : Set Curve :=
  code ⁻¹' PiNat.cylinder c n ∩ height ⁻¹' Ioo a b

theorem box_open (c : Code) (n : ℕ) (a b : ℝ) : IsOpen (box c n a b) :=
  ((cylinder_clopen c n).isOpen.preimage code_continuous).inter
    (isOpen_Ioo.preimage height_continuous)

theorem box_frontier {c : Code} {n : ℕ} {a b : ℝ} (hab : a < b) :
    frontier (box c n a b) ⊆ height ⁻¹' ({a, b} : Set ℝ) := by
  have h₀ := (cylinder_clopen c n).preimage code_continuous
  have h := (frontier_inter_subset (code ⁻¹' PiNat.cylinder c n) (height ⁻¹' Ioo a b))
  rw [h₀.frontier_eq, empty_inter, empty_union] at h
  apply (h.trans (inter_subset_right (s := closure (code ⁻¹' PiNat.cylinder c n)))).trans
  rw [← frontier_Ioo hab]
  exact height_continuous.frontier_preimage_subset _

theorem box_within {U : Set Curve} (hU : IsOpen U) {x : Curve} (hx : x ∈ U)
    {S : Set ℝ} (hS : S.Countable) :
    ∃ n a b, a < height x ∧ height x < b ∧ a ∉ S ∧ b ∉ S ∧
      x ∈ box (code x) n a b ∧ box (code x) n a b ⊆ U := by
  obtain ⟨V, hV, rfl⟩ := IsEmbedding.subtypeVal.isInducing.isOpen_iff.1 hU
  obtain ⟨C, J, hC, hJ, hc, hj, hsub⟩ := prod_open_rect hV hx
  obtain ⟨n, hn⟩ := cylinder_within hC hc
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hJ _ hj
  obtain ⟨a, haδ, hax, haS⟩ := exists_avoid hS (show height x - δ < height x by linarith)
  obtain ⟨b, hxb, hbδ, hbS⟩ := exists_avoid hS (show height x < height x + δ by linarith)
  refine ⟨n, a, b, hax, hxb, haS, hbS, ⟨PiNat.self_mem_cylinder _ _, hax, hxb⟩, ?_⟩
  rintro p ⟨hp₁, hp₂⟩
  refine hsub ⟨hn hp₁, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hp₂.1], by linarith [hp₂.2]⟩

theorem zero_closed_pair {X : Type*} [MetricSpace X] {s t : Set X}
    (hs : IsClosed s) (ht : IsClosed t) (hd : Disjoint s t)
    (hc : ∀ x, x ∈ s ∨ x ∈ t) (hzs : ∀ x : s, LocalZero x) (hzt : ∀ x : t, LocalZero x) :
    ∀ x : X, LocalZero x := by
  have hc' : ∀ {a b : Set X}, Disjoint a b → (∀ x, x ∈ a ∨ x ∈ b) → a = bᶜ := by
    intro a b hab hab'
    ext x
    exact ⟨fun ha hb => Set.disjoint_left.1 hab ha hb,
      fun he => (hab' x).resolve_right he⟩
  have hso : IsOpen s := by rw [hc' hd hc]; exact ht.isOpen_compl
  have hto : IsOpen t := by
    rw [hc' hd.symm (fun x => (hc x).symm)]
    exact hs.isOpen_compl
  intro x
  rcases hc x with hx | hx
  · exact localZero_open hso (hzs ⟨x, hx⟩)
  · exact localZero_open hto (hzt ⟨x, hx⟩)

theorem zero_two_levels {X : Type*} [MetricSpace X] {f : X → ℝ} (hf : Continuous f)
    {a b : ℝ} (hab : a ≠ b) (hc : ∀ x, f x ∈ ({a, b} : Set ℝ))
    (ha : ∀ x : f ⁻¹' ({a} : Set ℝ), LocalZero x)
    (hb : ∀ x : f ⁻¹' ({b} : Set ℝ), LocalZero x) : ∀ x : X, LocalZero x := by
  refine zero_closed_pair (isClosed_singleton.preimage hf) (isClosed_singleton.preimage hf)
    (disjoint_iff_inf_le.2 ?_) (fun x => hc x) ha hb
  rintro x ⟨hx, hy⟩
  exact (hab ((Set.mem_singleton_iff.1 hx).symm.trans (Set.mem_singleton_iff.1 hy))).elim

theorem double_frontier_zero {D : Set Curve} (hD : D.Countable) {T : Set (Double D)}
    {a b u v : ℝ} (hab : a < b) (huv : u < v) (haD : a ∉ height '' D) (hbD : b ∉ height '' D)
    (hu : u ≠ height origin) (hv : v ≠ height origin)
    (hc : ∀ x : T, height x.val.val.1 ∈ ({a, b} : Set ℝ) ∨
      height x.val.val.2 ∈ ({u, v} : Set ℝ)) :
    ∀ x : T, LocalZero x := by
  let px : T → Curve := fun x => x.val.val.1
  let py : T → Curve := fun x => x.val.val.2
  have hval : Continuous (fun x : T => x.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hpx : Continuous px := continuous_fst.comp hval
  have hpy : Continuous py := continuous_snd.comp hval
  let H : Set T := (height ∘ px) ⁻¹' {a, b}
  let V : Set T := (height ∘ py) ⁻¹' {u, v}
  have hH0 : ∀ x : H, py x.val = origin := by
    intro x
    rcases x.val.val.property with he | hd
    · exact he
    · have hF : height (px x.val) = a ∨ height (px x.val) = b := x.property
      rcases hF with hh | hh
      · exact (haD ⟨_, hd, hh⟩).elim
      · exact (hbD ⟨_, hd, hh⟩).elim
  have hVD : ∀ x : V, px x.val ∈ D := by
    intro x
    rcases x.val.val.property with h | hd
    · have hh : height (py x.val) = u ∨ height (py x.val) = v := x.property
      have hheight : height (py x.val) = height origin := congrArg height h
      exact (hh.elim (fun he => hu (he.symm.trans hheight))
        (fun he => hv (he.symm.trans hheight))).elim
    · exact hd
  have hdis : Disjoint H V := by
    apply Set.disjoint_left.2
    intro x hx hy
    have hs := hH0 ⟨x, hx⟩
    have hy' : height (py x) = u ∨ height (py x) = v := hy
    rw [hs] at hy'
    exact hy'.elim (fun he => hu he.symm) (fun he => hv he.symm)
  have he : IsInducing (fun x : T => (px x, py x)) :=
    IsInducing.subtypeVal.comp IsInducing.subtypeVal
  let := hD.to_subtype
  have hc2 (r s : ℝ) : IsClosed ({r, s} : Set ℝ) :=
    isClosed_singleton.union isClosed_singleton
  refine zero_closed_pair ((hc2 a b).preimage (height_continuous.comp hpx))
    ((hc2 u v).preimage (height_continuous.comp hpy)) hdis hc ?_ ?_
  · have hlevel : ∀ t : ℝ, ∀ x : {z : H | height (px z.val) = t}, LocalZero x := by
      intro t x
      let f : {z : H | height (px z.val) = t} → Code := fun z => code (px z.val.val)
      have hproj : Continuous f :=
        code_continuous.comp (hpx.comp (continuous_subtype_val.comp continuous_subtype_val))
      have hrec : IsInducing (fun z : {w : H | height (px w.val) = t} =>
          ((px z.val.val).val, (py z.val.val).val)) :=
        (IsInducing.subtypeVal.prodMap IsInducing.subtypeVal).comp
          (he.comp (IsInducing.subtypeVal.comp IsInducing.subtypeVal))
      apply localZero_embedding (x := x) (f := f) ?_ (localZero_code _)
      refine induced_factor (g := fun c : Code => ((c, t), origin.val)) hrec hproj ?_ ?_
      · exact (continuous_id.prodMk continuous_const).prodMk continuous_const
      · intro z
        change ((code (px z.val.val), _), origin.val) = ((px z.val.val).val, (py z.val.val).val)
        have hh := hH0 z.val
        change py z.val.val = origin at hh
        rw [hh]
        exact Prod.ext (Prod.ext rfl z.property.symm) rfl
    exact zero_two_levels (height_continuous.comp (hpx.comp continuous_subtype_val)) hab.ne
      (fun x : H => x.property) (hlevel a) (hlevel b)
  · have hlevel : ∀ t : ℝ, ∀ x : {z : V | height (py z.val) = t}, LocalZero x := by
      intro t x
      let f : {z : V | height (py z.val) = t} → D × Code := fun z =>
        (⟨px z.val.val, hVD z.val⟩, code (py z.val.val))
      have hproj : Continuous f := by
        unfold f
        exact ((hpx.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prodMk
          (code_continuous.comp (hpy.comp (continuous_subtype_val.comp continuous_subtype_val)))
      have hrec : IsInducing (fun z : {w : V | height (py w.val) = t} =>
          ((px z.val.val).val, (py z.val.val).val)) :=
        (IsInducing.subtypeVal.prodMap IsInducing.subtypeVal).comp
          (he.comp (IsInducing.subtypeVal.comp IsInducing.subtypeVal))
      apply localZero_embedding (x := x) (f := f) ?_
        (localZero_prod (countable_localZero _) (localZero_code _))
      refine induced_factor (g := fun p : D × Code => (p.1.val.val, (p.2, t))) hrec hproj ?_ ?_
      · exact (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          (continuous_snd.prodMk continuous_const)
      · intro z
        change ((px z.val.val).val, (code (py z.val.val), _)) = ((px z.val.val).val, (py z.val.val).val)
        exact Prod.ext rfl (Prod.ext rfl z.property.symm)
    exact zero_two_levels (height_continuous.comp (hpy.comp continuous_subtype_val)) huv.ne
      (fun x : V => x.property) (hlevel u) (hlevel v)

theorem double_one {D : Set Curve} (hD : D.Countable) (x : Double D) : LocalOne x := by
  intro U hU hx
  obtain ⟨J, hJ, rfl⟩ := IsInducing.subtypeVal.isOpen_iff.1 hU
  obtain ⟨A, B, hA, hB, hxA, hxB, hAB⟩ := prod_open_rect hJ hx
  obtain ⟨i, a, b, ha, hb, haD, hbD, hxA', hA'⟩ := box_within hA hxA (hD.image height)
  obtain ⟨j, u, v, hu, hv, huG, hvG, hxB', hB'⟩ := box_within hB hxB
    (countable_singleton (height origin))
  let A' := box (code x.val.1) i a b
  let B' := box (code x.val.2) j u v
  let V : Set (Double D) := Subtype.val ⁻¹' (A' ×ˢ B')
  have hvopen : IsOpen V := ((box_open _ _ _ _).prod (box_open _ _ _ _)).preimage continuous_subtype_val
  refine ⟨V, hvopen, ⟨hxA', hxB'⟩, (preimage_mono ((prod_mono hA' hB').trans hAB)), ?_⟩
  refine double_frontier_zero hD (ha.trans hb) (hu.trans hv) haD hbD huG hvG ?_
  intro z
  have hF := continuous_subtype_val.frontier_preimage_subset (A' ×ˢ B') z.property
  change z.val.val ∈ frontier (Prod.fst ⁻¹' A' ∩ Prod.snd ⁻¹' B') at hF
  rcases frontier_inter_subset _ _ hF with h | h
  · exact Or.inl (box_frontier (ha.trans hb) (continuous_fst.frontier_preimage_subset A' h.1))
  · exact Or.inr (box_frontier (hu.trans hv) (continuous_snd.frontier_preimage_subset B' h.2))

noncomputable def spine (D : Set Curve) (x : Curve) : Double D := ⟨(x, origin), Or.inl rfl⟩

noncomputable def fibre (D : Set Curve) (x : D) (y : Curve) : Double D := ⟨(x.val, y), Or.inr x.property⟩

theorem spine_continuous (D : Set Curve) : Continuous (spine D) :=
  (continuous_id.prodMk continuous_const).subtype_mk _

theorem fibre_continuous {D : Set Curve} (x : D) : Continuous (fibre D x) :=
  (continuous_const.prodMk continuous_id).subtype_mk _

theorem spine_bad {D : Set Curve} (hD : Dense D) (x : Curve) : ¬ LocalZero (spine D x) := by
  intro h
  apply origin_bad
  intro U hU h0
  let V : Set (Double D) := {p | p.val.2 ∈ U}
  have hV : IsOpen V := hU.preimage (continuous_snd.comp continuous_subtype_val)
  obtain ⟨W, hW, hxW, hWV⟩ := h V hV h0
  let J : Set Curve := spine D ⁻¹' W
  have hJ : IsOpen J := hW.isOpen.preimage (spine_continuous D)
  obtain ⟨d, hdJ, hdD⟩ := hD.inter_open_nonempty J hJ ⟨x, hxW⟩
  let f := fibre D (⟨d, hdD⟩ : D)
  exact ⟨f ⁻¹' W, hW.preimage (fibre_continuous _), hdJ, fun y hy => hWV hy⟩

theorem offspine_good {D : Set Curve} (hD : D.Countable) {p : Double D}
    (hp : p.val.2 ≠ origin) (hy : LocalZero p.val.2) : LocalZero p := by
  let J : Set (Double D) := {x | x.val.2 ≠ origin}
  have hJ : IsOpen J := (isClosed_singleton.preimage
      (continuous_snd.comp continuous_subtype_val)).isOpen_compl
  let f : J → D × Curve := fun x =>
    (⟨x.val.val.1, x.val.property.resolve_left x.property⟩, x.val.val.2)
  let := hD.to_subtype
  have hf : Continuous f := ((continuous_fst.comp (continuous_subtype_val.comp
    continuous_subtype_val)).subtype_mk _).prodMk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
  have hrec : IsInducing f := induced_factor (IsInducing.subtypeVal.comp IsInducing.subtypeVal) hf
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) (fun _ => rfl)
  exact localZero_open hJ (localZero_embedding hrec (x := ⟨p, hp⟩)
    (localZero_prod (countable_localZero _) hy))


def firstKernel (D : Set Curve) : Set (Double D) := dimensionalKernel 1 univ

def secondKernel (D : Set Curve) : Set (Double D) := dimensionalKernel 1 (firstKernel D)

theorem first_iff {D : Set Curve} (hD : D.Countable) (x : Double D) :
    x ∈ firstKernel D ↔ ¬ LocalZero x := by
  let xu : (univ : Set (Double D)) := ⟨x, mem_univ x⟩
  change xu.val ∈ dimensionalKernel 1 univ ↔ _
  rw [kernel_iff (fun z => localOne_embedding IsInducing.subtypeVal (double_one hD z.val))]
  exact not_congr ⟨localZero_open isOpen_univ,
    fun hx => localZero_embedding IsInducing.subtypeVal (x := xu) hx⟩

theorem first_bad_snd {D : Set Curve} (hD : D.Countable) (p : firstKernel D) :
    p.val.val.2 ∈ badCurve := by
  intro hy
  have hp := (first_iff hD p.val).1 p.property
  by_cases he : p.val.val.2 = origin
  · rw [he] at hy
    exact origin_bad hy
  · exact hp (offspine_good hD he hy)

theorem spine_in_first {D : Set Curve} (hD : D.Countable) (hd : Dense D) (x : Curve) :
    spine D x ∈ firstKernel D := (first_iff hD _).2 (spine_bad hd x)

theorem first_offspine_good {D : Set Curve} (hD : D.Countable) {p : firstKernel D}
    (hp : p.val.val.2 ≠ origin) : LocalZero p := by
  let J : Set (firstKernel D) := {x | x.val.val.2 ≠ origin}
  have hval : Continuous (fun x : firstKernel D => x.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hJ : IsOpen J := (isClosed_singleton.preimage (continuous_snd.comp hval)).isOpen_compl
  let f : J → D × badCurve := fun x =>
    (⟨x.val.val.val.1, x.val.val.property.resolve_left x.property⟩,
      ⟨x.val.val.val.2, first_bad_snd hD x.val⟩)
  let := hD.to_subtype
  let := badCurve_countable.to_subtype
  have hz := hval.comp (continuous_subtype_val : Continuous (Subtype.val : J → firstKernel D))
  have hf : Continuous f := ((continuous_fst.comp hz).subtype_mk _).prodMk
    ((continuous_snd.comp hz).subtype_mk _)
  have hrec : IsInducing f :=
    induced_factor (IsInducing.subtypeVal.comp (IsInducing.subtypeVal.comp IsInducing.subtypeVal)) hf
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
      (fun _ => rfl)
  exact localZero_open hJ (localZero_embedding hrec (x := ⟨p, hp⟩)
    (localZero_prod (countable_localZero _) (countable_localZero _)))

theorem first_good_fst {D : Set Curve} (hD : D.Countable) {p : firstKernel D}
    (hp : LocalZero p.val.val.1) : LocalZero p := by
  let f : firstKernel D → Curve × badCurve := fun x =>
    (x.val.val.1, ⟨x.val.val.2, first_bad_snd hD x⟩)
  let := badCurve_countable.to_subtype
  have hz : Continuous (fun x : firstKernel D => x.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hf : Continuous f := (continuous_fst.comp hz).prodMk
    ((continuous_snd.comp hz).subtype_mk _)
  have hrec : IsInducing f := induced_factor (IsInducing.subtypeVal.comp IsInducing.subtypeVal) hf
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)) (fun _ => rfl)
  exact localZero_embedding hrec (localZero_prod hp (countable_localZero _))

theorem second_countable {D : Set Curve} (hD : D.Countable) : (secondKernel D).Countable := by
  refine (badCurve_countable.image (spine D)).mono ?_
  intro x hx
  let p : firstKernel D := ⟨x, kernel_subset 1 (firstKernel D) hx⟩
  have hN : ¬ LocalZero p := (kernel_iff
    (fun z => localOne_embedding IsInducing.subtypeVal (double_one hD z.val)) p).1 hx
  have hsnd : x.val.2 = origin := by
    by_contra hh
    exact hN (first_offspine_good hD hh)
  have hfst : x.val.1 ∈ badCurve := fun hh => hN (first_good_fst hD hh)
  exact ⟨x.val.1, hfst, Subtype.ext (Prod.ext rfl hsnd.symm)⟩

theorem second_nonempty {D : Set Curve} (hD : D.Countable) (hd : Dense D) :
    (secondKernel D).Nonempty := by
  let p : firstKernel D := ⟨spine D origin, spine_in_first hD hd origin⟩
  refine ⟨p.val, (kernel_iff (fun z => localOne_embedding IsInducing.subtypeVal
    (double_one hD z.val)) p).2 ?_⟩
  intro hp
  let f : Curve → firstKernel D := fun x => ⟨spine D x, spine_in_first hD hd x⟩
  have hf : Continuous f := (spine_continuous D).subtype_mk _
  have hind : IsInducing f := induced_factor IsInducing.id hf
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) (fun _ => rfl)
  exact origin_bad (localZero_embedding hind (x := origin) hp)

theorem third_empty {D : Set Curve} (hD : D.Countable) :
    dimensionalKernel 1 (secondKernel D) = ∅ := by
  let := (second_countable hD).to_subtype
  apply Set.eq_empty_iff_forall_notMem.2
  intro x hx
  let p : secondKernel D := ⟨x, kernel_subset 1 (secondKernel D) hx⟩
  exact (kernel_iff (fun z => localOne_embedding IsInducing.subtypeVal (double_one hD z.val)) p).1
    hx (countable_localZero p)

theorem double_dimension {D : Set Curve} (hD : D.Countable) (hd : Dense D) :
    smallInductiveDimension (Double D) = (1 : WithBot ℕ∞) := by
  apply smallInductiveDimension_eq 1 (one_basis (double_one hD))
  intro h
  exact spine_bad hd origin (zero_of_basis h _)


theorem kernel_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : Y ≃ₜ X) (hX : ∀ x : X, LocalOne x) (s : Set X) :
    dimensionalKernel 1 (e ⁻¹' s) = e ⁻¹' dimensionalKernel 1 s := by
  let f : (e ⁻¹' s) → s := fun x => ⟨e x.val, x.property⟩
  let g : s → (e ⁻¹' s) := fun x => ⟨e.symm x.val, by change e (e.symm x.val) ∈ s; simp [x.property]⟩
  have hf : IsInducing f := IsInducing.subtypeVal.of_comp_iff.1
    (e.isInducing.comp IsInducing.subtypeVal)
  have hg : IsInducing g := IsInducing.subtypeVal.of_comp_iff.1
    (e.symm.isInducing.comp IsInducing.subtypeVal)
  have hgf : ∀ x, g (f x) = x := fun x => Subtype.ext (e.symm_apply_apply x.val)
  have hs : ∀ x : s, LocalOne x := fun x => localOne_embedding IsInducing.subtypeVal (hX x.val)
  ext y
  by_cases hy : e y ∈ s
  · let z : (e ⁻¹' s) := ⟨y, hy⟩
    change z.val ∈ dimensionalKernel 1 (e ⁻¹' s) ↔ (f z).val ∈ dimensionalKernel 1 s
    rw [kernel_iff (fun x => localOne_embedding hf (hs (f x))) z, kernel_iff hs (f z)]
    apply not_congr
    refine ⟨?_, localZero_embedding hf (x := z)⟩
    intro hz
    apply localZero_embedding hg (x := f z)
    rwa [hgf z]
  · exact ⟨fun h => (hy (kernel_subset 1 (e ⁻¹' s) h)).elim,
      fun h => (hy (kernel_subset 1 s h)).elim⟩

universe u

theorem lifted_counterexample {D : Set Curve} (hD : D.Countable) (hd : Dense D) :
    let Y := ULift.{u} (Double D)
    smallInductiveDimension Y = (1 : WithBot ℕ∞) ∧
      dimensionalKernel 1 (dimensionalKernel 1 (dimensionalKernel 1 (univ : Set Y))) ≠
        dimensionalKernel 1 (dimensionalKernel 1 (univ : Set Y)) := by
  dsimp only
  let e : ULift.{u} (Double D) ≃ₜ Double D := Homeomorph.ulift
  have hOne := double_one hD
  refine ⟨smallInductiveDimension_eq 1 (one_basis (fun y => localOne_embedding e.isInducing
    (hOne (e y)))) ?_, ?_⟩
  · intro hzero
    have hz := zero_of_basis hzero (e.symm (spine D origin))
    exact spine_bad hd origin (localZero_embedding e.symm.isInducing hz)
  · rw [← show e ⁻¹' (univ : Set (Double D)) = univ from preimage_univ,
      kernel_preimage e hOne, kernel_preimage e hOne, kernel_preimage e hOne]
    change e ⁻¹' dimensionalKernel 1 (secondKernel D) ≠ e ⁻¹' secondKernel D
    rw [third_empty hD, preimage_empty]
    obtain ⟨x, hx⟩ := second_nonempty hD hd
    intro he
    have hy : e.symm x ∈ e ⁻¹' secondKernel D := by simpa using hx
    exact (he.symm ▸ hy).elim

end OMA.X_mo_445258

open OMA.S_mo_445258 OMA.X_mo_445258 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_445258.main) := by
  intro h
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense Curve
  have he := @h 1 (ULift (Double D)) inferInstance
    Homeomorph.ulift.isOpenEmbedding.separableSpace (lifted_counterexample hD hd).1
  exact (lifted_counterexample hD hd).2 he
