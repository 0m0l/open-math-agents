import OMAStatements.S_mo_487516
import Mathlib.Analysis.SpecificLimits.Basic

open OMA.S_mo_487516 TopologicalSpace Set Filter Topology

namespace JoinProof

variable {G : Type}

lemma onto (G : Type) (n : ℕ) : Function.Surjective (stageQuotMap G n) := by
  rintro ⟨z, hz⟩
  obtain ⟨r, rfl⟩ := Quot.exists_rep z
  have hs : ∑ j : Fin (n + 2), (r.t j.val : ℝ) = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (r.t i : ℝ)) (n + 2)]
    have h₁ : ∑ i ∈ Finset.range (n + 2), (r.t i : ℝ) =
        ∑ i ∈ Finset.range (max (n + 2) (r.bound + 1)), (r.t i : ℝ) :=
      Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi => by
        rw [Finset.mem_range, not_lt] at hi
        exact hz i (by omega)
    have h₂ : ∑ i ∈ Finset.range (r.bound + 1), (r.t i : ℝ) =
        ∑ i ∈ Finset.range (max (n + 2) (r.bound + 1)), (r.t i : ℝ) :=
      Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hi => by
        rw [Finset.mem_range, not_lt] at hi
        exact r.supp i (by omega)
    rw [h₁, ← h₂, r.sum_eq_one]
  refine ⟨⟨(fun j => r.t j.val, fun j => r.g j.val), hs⟩, Subtype.ext ?_⟩
  apply Quot.sound
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · by_cases h : i < n + 2
    · simp [h]
    · have h0 : (r.t i : ℝ) = 0 := hz i (by omega)
      simp [h]
      exact Subtype.ext h0.symm
  · by_cases h : i < n + 2
    · simp [h]
    · simp [h] at hi

def cyl (i : ℕ) (U : Set G) : Set (MilnorEG G) :=
  {x | ∃ h : 0 < (coordT x i : ℝ), coordG x i h ∈ U}

variable [TopologicalSpace G]

lemma weight (G : Type) [TopologicalSpace G] (i : ℕ) :
    @Continuous _ _ (milnorStrongTop G) _ (fun x => coordT x i) :=
  continuous_def.mpr fun V hV => isOpen_generateFrom_of_mem (Or.inl ⟨i,V,hV,rfl⟩)

lemma cylinder (i : ℕ) (U : Set G) (hU : IsOpen U) :
    @IsOpen _ (milnorStrongTop G) (cyl i U) :=
  isOpen_generateFrom_of_mem (Or.inr ⟨i,U,hU,rfl⟩)

lemma haus (G : Type) [TopologicalSpace G] [T2Space G] :
    @T2Space (MilnorEG G) (milnorStrongTop G) := by
  let := milnorStrongTop G
  constructor
  intro x y h
  obtain ⟨a, rfl⟩ := Quot.exists_rep x
  obtain ⟨b, rfl⟩ := Quot.exists_rep y
  by_cases ht : ∀ i, a.t i = b.t i
  · have hg : ¬ ∀ i, 0 < (a.t i : ℝ) → a.g i = b.g i :=
      fun he => h (Quot.sound ⟨ht, he⟩)
    push Not at hg
    obtain ⟨i, hi, hne⟩ := hg
    obtain ⟨U,V,hU,hV,hu,hv,hd⟩ := t2_separation hne
    have hj : 0 < (b.t i : ℝ) := ht i ▸ hi
    refine ⟨_,_,cylinder i U hU, cylinder i V hV, ⟨hi,hu⟩, ⟨hj,hv⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro z ⟨hz,hu'⟩ ⟨_,hv'⟩
    exact Set.disjoint_left.mp hd hu' hv'
  · obtain ⟨i, hi⟩ := not_forall.mp ht
    obtain ⟨U,V,hU,hV,hu,hv,hd⟩ := t2_separation hi
    exact ⟨_,_,hU.preimage (weight G i),hV.preimage (weight G i),hu,hv,hd.preimage _⟩

noncomputable local instance stageTop (G : Type) [TopologicalSpace G] (n : ℕ) :
    TopologicalSpace (EGStage G n) := stageJoinTop G n

local instance stageCompact (G : Type) [TopologicalSpace G] [CompactSpace G] (n : ℕ) :
    CompactSpace (EGStage G n) := by
  have h : IsClosed {p : (Fin (n + 2) → unitInterval) × (Fin (n + 2) → G) |
      ∑ j : Fin (n + 2), (p.1 j : ℝ) = 1} := by
    refine isClosed_eq ?_ continuous_const
    exact continuous_finsetSum _ fun j _ =>
      continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)
  let : CompactSpace (StageParam G n) := isCompact_iff_compactSpace.mp h.isCompact
  have hc : Continuous (stageQuotMap G n) := continuous_coinduced_rng
  rw [← isCompact_univ_iff, ← (onto G n).range_eq]
  exact isCompact_range hc

lemma strongIncl (G : Type) [TopologicalSpace G] (n : ℕ) :
    @Continuous _ _ (stageJoinTop G n) (milnorStrongTop G) (stageIncl G n) := by
  rw [continuous_coinduced_dom, continuous_generateFrom_iff]
  rintro S (⟨i,V,hV,rfl⟩ | ⟨i,U,hU,rfl⟩)
  · apply hV.preimage (f := fun p : StageParam G n =>
      coordT (stageIncl G n (stageQuotMap G n p)) i)
    change Continuous (fun p : StageParam G n =>
      if h : i < n + 2 then p.1.1 ⟨i,h⟩ else (0 : unitInterval))
    by_cases h : i < n + 2
    · simp only [dif_pos h]
      exact (continuous_apply _).comp (continuous_fst.comp continuous_subtype_val)
    · simp only [dif_neg h]
      exact continuous_const
  · by_cases h : i < n + 2
    · let j : Fin (n + 2) := ⟨i,h⟩
      have he : (stageIncl G n ∘ stageQuotMap G n) ⁻¹' cyl i U =
          {p : StageParam G n | 0 < (p.1.1 j : ℝ)} ∩ {p | p.1.2 j ∈ U} := by
        ext p
        change (∃ _ : 0 < ((if h : i < n + 2 then p.1.1 ⟨i,h⟩ else 0 : unitInterval) : ℝ),
          (if h : i < n + 2 then p.1.2 ⟨i,h⟩ else p.1.2 0) ∈ U) ↔ _
        simp [h,j]
      change IsOpen ((stageIncl G n ∘ stageQuotMap G n) ⁻¹' cyl i U)
      rw [he]
      exact (isOpen_lt continuous_const (continuous_subtype_val.comp
        ((continuous_apply j).comp (continuous_fst.comp continuous_subtype_val)))).inter
        (hU.preimage ((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)))
    · have he : (stageIncl G n ∘ stageQuotMap G n) ⁻¹' cyl i U = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro p ⟨hp,_⟩
        exact (ne_of_gt hp) ((stageQuotMap G n p).2 i (by omega))
      change IsOpen ((stageIncl G n ∘ stageQuotMap G n) ⁻¹' cyl i U)
      rw [he]
      exact isOpen_empty

lemma directIncl (G : Type) [TopologicalSpace G] (n : ℕ) :
    @Continuous _ _ (stageJoinTop G n) (milnorDirectLimitTop G) (stageIncl G n) :=
  continuous_iff_coinduced_le.mpr (le_iSup (fun k =>
    coinduced (stageIncl G k) (stageJoinTop G k)) n)

lemma finer (G : Type) [TopologicalSpace G] : milnorDirectLimitTop G ≤ milnorStrongTop G :=
  iSup_le fun n => continuous_iff_coinduced_le.mp (strongIncl G n)

lemma directHaus (G : Type) [TopologicalSpace G] [T2Space G] :
    @T2Space (MilnorEG G) (milnorDirectLimitTop G) := by
  exact @T2Space.of_injective_continuous _ _ (milnorDirectLimitTop G) (milnorStrongTop G)
    (haus G) id Function.injective_id (continuous_id_iff_le.mpr (finer G))

lemma inclInj (G : Type) (n : ℕ) : Function.Injective (stageIncl G n) :=
  fun _ _ h => Subtype.ext h

variable [CompactSpace G] [T2Space G]

local instance stageHaus (G : Type) [TopologicalSpace G] [T2Space G] (n : ℕ) :
    T2Space (EGStage G n) := by
  let := milnorStrongTop G
  have := haus G
  exact T2Space.of_injective_continuous (inclInj G n) (strongIncl G n)

lemma embS (G : Type) [TopologicalSpace G] [CompactSpace G] [T2Space G] (n : ℕ) :
    @IsClosedEmbedding _ _ (stageJoinTop G n) (milnorStrongTop G) (stageIncl G n) := by
  let := milnorStrongTop G
  have := haus G
  exact (strongIncl G n).isClosedEmbedding (inclInj G n)

lemma embD (G : Type) [TopologicalSpace G] [CompactSpace G] [T2Space G] (n : ℕ) :
    @IsClosedEmbedding _ _ (stageJoinTop G n) (milnorDirectLimitTop G) (stageIncl G n) := by
  let := milnorDirectLimitTop G
  have := directHaus G
  exact (directIncl G n).isClosedEmbedding (inclInj G n)

lemma stepEmb (G : Type) [TopologicalSpace G] [CompactSpace G] [T2Space G] (n : ℕ) :
    IsClosedEmbedding (stageStep G n) := by
  let := milnorStrongTop G
  have hc : Continuous (stageStep G n) :=
    (embS G (n+1)).isEmbedding.isInducing.continuous_iff.mpr (strongIncl G n)
  exact hc.isClosedEmbedding fun _ _ h => inclInj G n (congrArg (stageIncl G (n+1)) h)

omit [TopologicalSpace G] [CompactSpace G] [T2Space G] in
lemma cover (x : MilnorEG G) : ∃ n, x ∈ range (stageIncl G n) := by
  obtain ⟨r,rfl⟩ := Quot.exists_rep x
  exact ⟨r.bound, ⟨milnorMk r, fun i hi => r.supp i (by omega)⟩, rfl⟩

omit [T2Space G] in
lemma sigmaC {τ : TopologicalSpace (MilnorEG G)}
    (hc : ∀ n, @Continuous _ _ (stageJoinTop G n) τ (stageIncl G n)) :
    @SigmaCompactSpace (MilnorEG G) τ := by
  refine ⟨⟨fun n => range (stageIncl G n), fun n => isCompact_range (hc n), ?_⟩⟩
  exact eq_univ_of_forall fun x => mem_iUnion.mpr (cover x)

omit [CompactSpace G] in
lemma strict (hG : Nonempty G) : milnorDirectLimitTop G ≠ milnorStrongTop G := by
  obtain ⟨g⟩ := hG
  let w : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hw (k : ℕ) : 0 < w k := by unfold w; positivity
  have hw' (k : ℕ) : w k ≤ 1 := by
    unfold w
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg k)
  let u (k : ℕ) : unitInterval := ⟨w k, (hw k).le, hw' k⟩
  let v (k : ℕ) : unitInterval :=
    ⟨1 - w k, sub_nonneg.mpr (hw' k), sub_le_self _ (hw k).le⟩
  let e : MilnorRep G :=
    { t := fun i => if i = 0 then 1 else 0
      g := fun _ => g
      bound := 0
      supp := fun i hi => by simp [hi.ne']
      sum_eq_one := by simp }
  let a (k : ℕ) : MilnorRep G :=
    { t := fun i => if i = k+1 then u k else if i = 0 then v k else 0
      g := fun _ => g
      bound := k+1
      supp := fun i hi => by simp [hi.ne', show i ≠ 0 by omega]
      sum_eq_one := by
        rw [Finset.sum_range_succ, Finset.sum_eq_single_of_mem 0
          (Finset.mem_range.mpr (Nat.zero_lt_succ k))]
        · simp [u,v]
        · intro i hi hne
          simp [hne, (Finset.mem_range.mp hi).ne] }
  let f (k : ℕ) := milnorMk (a k)
  have spike (k : ℕ) : 0 < (coordT (f k) (k+1) : ℝ) := by
    change 0 < ((a k).t (k+1) : ℝ)
    simpa [a,u] using hw k
  have hc : @IsClosed _ (milnorDirectLimitTop G) (range f) := by
    rw [isClosed_iSup_iff]
    intro m
    rw [isClosed_coinduced]
    apply Set.Finite.isClosed
    have hs : stageIncl G m '' (stageIncl G m ⁻¹' range f) ⊆ f '' Set.Iic m := by
      rintro _ ⟨x, ⟨k,hk⟩, rfl⟩
      refine ⟨k, ?_, hk⟩
      change k ≤ m
      by_contra! h
      have hp := spike k
      rw [hk] at hp
      exact hp.ne' (x.2 (k+1) (by omega))
    exact (((Set.finite_Iic m).image f).subset hs).of_finite_image (inclInj G m).injOn
  have ht (i : ℕ) : Tendsto (fun k => (a k).t i) atTop (𝓝 (e.t i)) := by
    by_cases h : i = 0
    · subst i
      have hw0 : Tendsto w atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      rw [tendsto_subtype_rng]
      simpa [a,e,v,Function.comp_def] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub hw0
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop i] with k hk
      simp [a,e,h,show i ≠ k+1 by omega]
  have hf : Tendsto f atTop (@nhds _ (milnorStrongTop G) (milnorMk e)) := by
    rw [tendsto_nhds_generateFrom_iff]
    rintro S (⟨i,V,hV,rfl⟩ | ⟨i,U,_,rfl⟩) he
    · exact ht i (hV.mem_nhds he)
    · obtain ⟨hp,hg⟩ := he
      have ho : IsOpen {t : unitInterval | 0 < (t : ℝ)} :=
        isOpen_lt continuous_const continuous_subtype_val
      filter_upwards [ht i (ho.mem_nhds hp)] with k hk
      exact ⟨hk,hg⟩
  intro heq
  rw [heq] at hc
  let _ := milnorStrongTop G
  obtain ⟨k,hk⟩ := hc.mem_of_tendsto hf (Eventually.of_forall fun k => mem_range_self k)
  have hp := spike k
  rw [hk] at hp
  change 0 < (e.t (k+1) : ℝ) at hp
  simp [e] at hp

lemma separate {X : Type} [TopologicalSpace X] [NormalSpace X] {K L : Set X}
    (hK : IsClosed K) (hL : IsClosed L) (hd : Disjoint K L) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ K ⊆ U ∧ L ⊆ V ∧ Disjoint (closure U) (closure V) := by
  obtain ⟨S,T,hS,hT,hs,ht,hst⟩ := normal_separation hK hL hd
  obtain ⟨U,hu,hku,hus⟩ := normal_exists_closure_subset hK hS hs
  obtain ⟨V,hv,hlv,hvt⟩ := normal_exists_closure_subset hL hT ht
  exact ⟨U,V,hu,hv,hku,hlv,hst.mono hus hvt⟩

structure Pair (A B : Set (MilnorEG G)) (n : ℕ) where
  U : Set (EGStage G n)
  V : Set (EGStage G n)
  ou : IsOpen U
  ov : IsOpen V
  su : stageIncl G n ⁻¹' A ⊆ U
  sv : stageIncl G n ⁻¹' B ⊆ V
  dis : Disjoint (closure U) (closure V)

def shift {m n : ℕ} (h : m ≤ n) (x : EGStage G m) : EGStage G n :=
  ⟨x.1, fun i hi => x.2 i (by omega)⟩

omit [TopologicalSpace G] [CompactSpace G] [T2Space G] in
lemma grow (W : ∀ n, Set (EGStage G n))
    (hs : ∀ n, stageStep G n '' W n ⊆ W (n+1)) {m n : ℕ} (h : m ≤ n)
    {x : EGStage G m} (hx : x ∈ W m) : shift h x ∈ W n := by
  induction h with
  | refl => exact hx
  | @step k hk ih => exact hs k ⟨shift hk x, ih, rfl⟩

lemma unionOpen (W : ∀ n, Set (EGStage G n))
    (ho : ∀ n, IsOpen (W n)) (hs : ∀ n, stageStep G n '' W n ⊆ W (n+1)) :
    @IsOpen _ (milnorDirectLimitTop G) (⋃ n, stageIncl G n '' W n) := by
  rw [isOpen_iSup_iff]
  intro m
  rw [isOpen_coinduced]
  have he : stageIncl G m ⁻¹' (⋃ n, stageIncl G n '' W n) =
      ⋃ (n : ℕ) (h : m ≤ n), shift h ⁻¹' W n := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_image]
    constructor
    · rintro ⟨k,y,hy,hyx⟩
      have eq : shift (le_max_left m k) x = shift (le_max_right m k) y := Subtype.ext hyx.symm
      exact ⟨max m k, le_max_left m k, eq.symm ▸ grow W hs (le_max_right m k) hy⟩
    · rintro ⟨n,h,hx⟩
      exact ⟨n,shift h x,hx,rfl⟩
  rw [he]
  let _ := milnorStrongTop G
  refine isOpen_iUnion fun n => isOpen_iUnion fun h => (ho n).preimage ?_
  exact (embS G n).isEmbedding.isInducing.continuous_iff.mpr (strongIncl G m)

lemma normal (G : Type) [TopologicalSpace G] [CompactSpace G] [T2Space G] :
    @NormalSpace (MilnorEG G) (milnorDirectLimitTop G) := by
  let _ := milnorDirectLimitTop G
  constructor
  intro A B hA hB hd
  have ha (n : ℕ) := hA.preimage (directIncl G n)
  have hb (n : ℕ) := hB.preimage (directIncl G n)
  obtain ⟨U,V,hu,hv,hau,hbv,hd₀⟩ := separate (ha 0) (hb 0) (hd.preimage _)
  let p₀ : Pair A B 0 := ⟨U,V,hu,hv,hau,hbv,hd₀⟩
  have step (n : ℕ) (p : Pair A B n) : ∃ q : Pair A B (n+1),
      stageStep G n '' p.U ⊆ q.U ∧ stageStep G n '' p.V ⊆ q.V := by
    have e := stepEmb G n
    have hk := (ha (n+1)).union (e.isClosedMap (closure p.U) isClosed_closure)
    have hl := (hb (n+1)).union (e.isClosedMap (closure p.V) isClosed_closure)
    have d : Disjoint ((stageIncl G (n+1) ⁻¹' A) ∪ stageStep G n '' closure p.U)
        ((stageIncl G (n+1) ⁻¹' B) ∪ stageStep G n '' closure p.V) := by
      rw [Set.disjoint_left]
      rintro y (ya | ⟨x,hx,rfl⟩) (yb | ⟨z,hz,hzy⟩)
      · exact Set.disjoint_left.mp hd ya yb
      · subst y
        exact Set.disjoint_left.mp p.dis (subset_closure (p.su ya)) hz
      · exact Set.disjoint_left.mp p.dis hx (subset_closure (p.sv yb))
      · have : z = x := e.injective hzy
        subst z
        exact Set.disjoint_left.mp p.dis hx hz
    obtain ⟨S,T,hS,hT,hs,ht,hst⟩ := separate hk hl d
    exact ⟨⟨S,T,hS,hT,subset_union_left.trans hs,subset_union_left.trans ht,hst⟩,
      (image_mono subset_closure).trans (subset_union_right.trans hs),
      (image_mono subset_closure).trans (subset_union_right.trans ht)⟩
  let p : ∀ n, Pair A B n := Nat.rec p₀ (fun n q => (step n q).choose)
  have su (n : ℕ) : stageStep G n '' (p n).U ⊆ (p (n+1)).U := (step n (p n)).choose_spec.1
  have sv (n : ℕ) : stageStep G n '' (p n).V ⊆ (p (n+1)).V := (step n (p n)).choose_spec.2
  refine ⟨_,_,unionOpen (fun n => (p n).U) (fun n => (p n).ou) su,
    unionOpen (fun n => (p n).V) (fun n => (p n).ov) sv, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨n,y,rfl⟩ := cover x
    exact mem_iUnion.mpr ⟨n,y,(p n).su hx,rfl⟩
  · intro x hx
    obtain ⟨n,y,rfl⟩ := cover x
    exact mem_iUnion.mpr ⟨n,y,(p n).sv hx,rfl⟩
  · rw [Set.disjoint_left]
    intro x hx hy
    obtain ⟨m,y,hu',rfl⟩ := mem_iUnion.mp hx
    obtain ⟨n,z,hv',hz⟩ := mem_iUnion.mp hy
    have h₁ := grow (fun k => (p k).U) su (le_max_left m n) hu'
    have h₂ := grow (fun k => (p k).V) sv (le_max_right m n) hv'
    have eq : shift (le_max_left m n) y = shift (le_max_right m n) z := Subtype.ext hz.symm
    rw [eq] at h₁
    exact Set.disjoint_left.mp (p (max m n)).dis (subset_closure h₁) (subset_closure h₂)

section Action
variable [Group G]

omit [TopologicalSpace G] [CompactSpace G] [T2Space G] in
lemma free (x : MilnorEG G) (h : G) (hx : milnorAct x h = x) : h = 1 := by
  obtain ⟨r,rfl⟩ := Quot.exists_rep x
  have hex : ∃ i, 0 < (r.t i : ℝ) := by
    by_contra! hle
    have hz : ∑ i ∈ Finset.range (r.bound+1), (r.t i : ℝ) = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (hle i) (r.t i).2.1
    exact one_ne_zero (r.sum_eq_one.symm.trans hz)
  obtain ⟨i,hi⟩ := hex
  have he : (⟨milnorAct (milnorMk r) h,hi⟩ :
      {z : MilnorEG G // 0 < (coordT z i : ℝ)}) = ⟨milnorMk r,hi⟩ := Subtype.ext hx
  have hm : r.g i * h = r.g i := by
    exact congrArg (fun z : {z : MilnorEG G // 0 < (coordT z i : ℝ)} => coordG z.1 i z.2) he
  exact mul_eq_left.mp hm

omit [CompactSpace G] [T2Space G] in
lemma joint (hm : Continuous (fun p : G × G => p.1 * p.2)) :
    @Continuous _ _ (@instTopologicalSpaceProd _ _ (milnorStrongTop G) inferInstance)
      (milnorStrongTop G) (fun p : MilnorEG G × G => milnorAct p.1 p.2) := by
  let _ := milnorStrongTop G
  rw [continuous_generateFrom_iff]
  rintro S (⟨i,V,hV,rfl⟩ | ⟨i,U,hU,rfl⟩)
  · have he : (fun p : MilnorEG G × G => coordT (milnorAct p.1 p.2) i) =
        (fun p => coordT p.1 i) := by
      funext ⟨x,h⟩
      obtain ⟨r,rfl⟩ := Quot.exists_rep x
      rfl
    apply hV.preimage (f := fun p : MilnorEG G × G => coordT (milnorAct p.1 p.2) i)
    rw [he]
    exact (weight G i).comp continuous_fst
  · rw [isOpen_prod_iff]
    intro x h hx
    obtain ⟨r,rfl⟩ := Quot.exists_rep x
    obtain ⟨hi,hg⟩ := hx
    obtain ⟨V,W,hV,hW,hv,hw,hs⟩ := isOpen_prod_iff.mp (hU.preimage hm) (r.g i) h hg
    refine ⟨_,_,cylinder i V hV,hW,⟨hi,hv⟩,hw,?_⟩
    rintro ⟨y,k⟩ ⟨⟨hy,hy'⟩,hk⟩
    obtain ⟨s,rfl⟩ := Quot.exists_rep y
    exact ⟨hy,hs (show (s.g i,k) ∈ V ×ˢ W from ⟨hy',hk⟩)⟩

lemma stageJoint (hm : Continuous (fun p : G × G => p.1 * p.2)) (n : ℕ) :
    Continuous (fun p : EGStage G n × G => stageAct n p.1 p.2) := by
  let _ := milnorStrongTop G
  apply (embS G n).isEmbedding.isInducing.continuous_iff.mpr
  exact (joint hm).comp (((strongIncl G n).comp continuous_fst).prodMk continuous_snd)

lemma directAct (hm : Continuous (fun p : G × G => p.1 * p.2)) (h : G) :
    @Continuous _ _ (milnorDirectLimitTop G) (milnorDirectLimitTop G) (fun x => milnorAct x h) := by
  let _ := milnorDirectLimitTop G
  rw [continuous_iSup_dom]
  intro n
  rw [continuous_coinduced_dom]
  exact (directIncl G n).comp ((stageJoint hm n).comp (continuous_id.prodMk (continuous_const (y := h))))

end Action

end JoinProof

open JoinProof

theorem OMA.solution : type_of% @OMA.S_mo_487516.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G _ _ _ n
    let _ := stageJoinTop G n
    let _ := stageJoinTop G (n+1)
    have e := stepEmb G n
    exact ⟨stageCompact G n, stageHaus G n, e.continuous, e.injective,
      e.isClosed_range, e.isEmbedding.isInducing.eq_induced.symm⟩
  · intro G _ _ _
    refine ⟨?_, weight G, cylinder, finer G, ?_, strict⟩
    · intro τ ht hg
      apply le_generateFrom
      rintro S (⟨i,V,hV,rfl⟩ | ⟨i,U,hU,rfl⟩)
      · exact hV.preimage (ht i)
      · exact hg i U hU
    · intro n
      let _ := stageJoinTop G n
      constructor
      · let _ := milnorStrongTop G
        exact (embS G n).isEmbedding.isInducing.eq_induced.symm
      · let _ := milnorDirectLimitTop G
        exact (embD G n).isEmbedding.isInducing.eq_induced.symm
  · intro G _ _ _
    let _ := milnorDirectLimitTop G
    have h₂ := directHaus G
    have hn := JoinProof.normal G
    exact ⟨h₂, sigmaC (directIncl G), hn, inferInstance, haus G, sigmaC (strongIncl G)⟩
  · intro G _ _ _ _ hm
    refine ⟨?_, ?_, free, ?_, stageJoint hm⟩
    · intro x
      obtain ⟨r,rfl⟩ := Quot.exists_rep x
      exact Quot.sound ⟨fun _ => rfl, fun i _ => mul_one (r.g i)⟩
    · intro x h k
      obtain ⟨r,rfl⟩ := Quot.exists_rep x
      exact Quot.sound ⟨fun _ => rfl, fun i _ => mul_assoc (r.g i) h k⟩
    · intro h
      let _ := milnorStrongTop G
      exact ⟨(joint hm).comp (continuous_id.prodMk (continuous_const (y := h))), directAct hm h⟩
