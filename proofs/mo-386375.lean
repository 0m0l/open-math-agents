import OMAStatements.S_mo_386375

-- Problem: Function of two sets
-- Credit: @zianyan233

/-!
Put a short window immediately to the right of each rational, with total length
at most r = 1/100000. For the common claim C, write m for its length outside
the windows. Select up to 2r from C. From each exclusive claim select up to
max(0, (r - m)/2) in whichever single window contains most of that claim.

A voter who hides common cake outside the windows loses it outright. The
resulting increase in exclusive quota is at most this loss. Inside a window
the truthful report already maximizes the exclusive gain at its own quota.

We work with finite unions of half-open intervals for the set operations
and return a finite union of closed intervals equal almost everywhere.
-/

open Set MeasureTheory Filter
open scoped ENNReal Topology
open OMA.S_mo_386375

namespace CakeSharing

noncomputable section

private abbrev unitSet := Icc (0 : ℝ) 1
private abbrev μ : Measure ℝ := volume.restrict unitSet
private abbrev len (S : Set ℝ) : ℝ := μ.real S

private instance : IsFiniteMeasure μ := ⟨by simp [Real.volume_Icc]⟩

private lemma monoLen {S T : Set ℝ} (h : S ⊆ T) : len S ≤ len T :=
  measureReal_mono h

private inductive Pieces : Set ℝ → Prop
  | empty : Pieces ∅
  | interval (a b : ℝ) : Pieces (Ioc a b)
  | join {S T : Set ℝ} : Pieces S → Pieces T → Pieces (S ∪ T)

private lemma Pieces.meas {S} (h : Pieces S) : MeasurableSet S := by
  induction h with
  | empty => exact MeasurableSet.empty
  | interval => exact measurableSet_Ioc
  | join _ _ h k => exact h.union k

private lemma Pieces.inter {S T} (h : Pieces S) (k : Pieces T) : Pieces (S ∩ T) := by
  induction h with
  | empty => simpa using Pieces.empty
  | interval a b =>
    induction k with
    | empty => simpa using Pieces.empty
    | interval => rw [Ioc_inter_Ioc]; exact .interval _ _
    | join _ _ ih ik => rw [inter_union_distrib_left]; exact .join ih ik
  | join _ _ ih ik => rw [union_inter_distrib_right]; exact .join ih ik

private lemma Pieces.removeInterval {S} (h : Pieces S) (c d : ℝ) :
    Pieces (S \ Ioc c d) := by
  induction h with
  | empty => simpa using Pieces.empty
  | interval a b =>
    have e : Ioc a b \ Ioc c d = Ioc a (min b c) ∪ Ioc (max a d) b := by
      ext x
      simp only [Set.mem_sdiff, mem_Ioc, mem_union, le_min_iff, max_lt_iff]
      grind
    rw [e]
    exact .join (.interval _ _) (.interval _ _)
  | join _ _ ih ik => rw [union_sdiff_distrib]; exact .join ih ik

private lemma Pieces.diff {S T} (h : Pieces S) (k : Pieces T) : Pieces (S \ T) := by
  induction k generalizing S with
  | empty => simpa using h
  | interval c d => exact h.removeInterval c d
  | join _ _ ih ik => rw [← sdiff_sdiff]; exact ik (ih h)

private lemma Pieces.biUnion {ι : Type*} (s : Finset ι) (F : ι → Set ℝ)
    (h : ∀ i ∈ s, Pieces (F i)) : Pieces (⋃ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Pieces.empty
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact .join (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

private lemma u_union {S T : Set ℝ} (hs : IsU S) (ht : IsU T) : IsU (S ∪ T) := by
  classical
  obtain ⟨s, hsn, hsl, hsb, rfl⟩ := hs
  obtain ⟨t, htn, htl, htb, rfl⟩ := ht
  refine ⟨s ∪ t, hsn.mono Finset.subset_union_left, ?_, ?_, ?_⟩
  · intro p hp
    exact (Finset.mem_union.mp hp).elim (hsl p) (htl p)
  · intro p hp
    exact (Finset.mem_union.mp hp).elim (hsb p) (htb p)
  · exact (Finset.set_biUnion_union _ _ _).symm

private lemma u_Icc {a b : ℝ} (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1) : IsU (Icc a b) := by
  refine ⟨{(a,b)}, by simp, ?_, ?_, by simp⟩
  · simpa using hab
  · simpa using And.intro ha hb

private abbrev ZeroU (S : Set ℝ) := S = ∅ ∨ IsU S

private lemma zu_union {S T} (hs : ZeroU S) (ht : ZeroU T) : ZeroU (S ∪ T) := by
  rcases hs with rfl | hs
  · simpa using ht
  rcases ht with rfl | ht
  · exact Or.inr (by simpa using hs)
  exact Or.inr (u_union hs ht)

private lemma Pieces.closedRep {S} (h : Pieces S) (hS : S ⊆ unitSet) :
    ∃ C, ZeroU C ∧ C =ᵐ[volume] S := by
  induction h with
  | empty => exact ⟨∅, Or.inl rfl, .rfl⟩
  | interval a b =>
    by_cases hab : a < b
    · have hs : Icc a b ⊆ unitSet := by
        have hh := closure_minimal hS (isClosed_Icc : IsClosed unitSet)
        rwa [closure_Ioc hab.ne] at hh
      exact ⟨Icc a b, Or.inr (u_Icc hab (hs (left_mem_Icc.mpr hab.le)).1
        (hs (right_mem_Icc.mpr hab.le)).2), Ioc_ae_eq_Icc.symm⟩
    · exact ⟨∅, Or.inl rfl, by rw [Ioc_eq_empty hab]; rfl⟩
  | join _ _ ih ik =>
    obtain ⟨C,hC,eC⟩ := ih (subset_union_left.trans hS)
    obtain ⟨D,hD,eD⟩ := ik (subset_union_right.trans hS)
    exact ⟨C ∪ D, zu_union hC hD, eC.union eD⟩

private lemma u_raw {A} (h : IsU A) :
    ∃ S, Pieces S ∧ S ⊆ Ioc 0 1 ∧ S.Nonempty ∧ S =ᵐ[volume] A := by
  classical
  obtain ⟨s,hs,hl,hb,rfl⟩ := h
  let S := ⋃ p ∈ s, Ioc p.1 p.2
  refine ⟨S, Pieces.biUnion s _ (fun p _ => .interval _ _), ?_, ?_, ?_⟩
  · refine iUnion_subset fun p => iUnion_subset fun hp => ?_
    exact Ioc_subset_Ioc (hb p hp).1 (hb p hp).2
  · obtain ⟨p,hp⟩ := hs
    refine ⟨p.2, mem_iUnion₂.mpr ⟨p,hp,hl p hp,le_rfl⟩⟩
  · exact Filter.EventuallyEq.biUnion s.finite_toSet (fun p _ => Ioc_ae_eq_Icc)

private lemma Pieces.hasInterval {S} (h : Pieces S) (hn : S.Nonempty) :
    ∃ a b : ℝ, a < b ∧ Ioc a b ⊆ S := by
  induction h with
  | empty => simp at hn
  | interval a b => exact ⟨a,b,nonempty_Ioc.mp hn,Subset.rfl⟩
  | join _ _ ih ik =>
    rcases union_nonempty.mp hn with hn | hn
    · obtain ⟨a,b,hab,hsub⟩ := ih hn
      exact ⟨a,b,hab,hsub.trans subset_union_left⟩
    · obtain ⟨a,b,hab,hsub⟩ := ik hn
      exact ⟨a,b,hab,hsub.trans subset_union_right⟩

private lemma len_Ioc_le (a b : ℝ) : len (Ioc a b) ≤ max (b-a) 0 := by
  unfold len μ
  rw [measureReal_restrict_apply measurableSet_Ioc, ← Real.volume_real_Ioc]
  exact measureReal_mono inter_subset_left (by simp [Real.volume_Ioc])

private lemma len_Ioc_pos {a b : ℝ} (hab : a < b) (hs : Ioc a b ⊆ unitSet) :
    0 < len (Ioc a b) := by
  unfold len μ
  rw [measureReal_restrict_apply measurableSet_Ioc, inter_eq_left.mpr hs, Real.volume_real_Ioc]
  exact lt_max_of_lt_left (sub_pos.mpr hab)

private lemma slice_exists {S : Set ℝ} (hs : S ⊆ Ioc 0 1) {t : ℝ} (h0 : 0 ≤ t)
    (ht : t ≤ len S) : ∃ x : ℝ, len (S ∩ Ioc 0 x) = t := by
  let g := fun x : ℝ => len (S ∩ Ioc 0 x)
  have hinc (a b : ℝ) (h : a ≤ b) : g b ≤ g a + (b-a) := by
    have sub : S ∩ Ioc 0 b ⊆ (S ∩ Ioc 0 a) ∪ Ioc a b := by
      intro x hx
      by_cases hh : x ≤ a
      · exact Or.inl ⟨hx.1,hx.2.1,hh⟩
      · exact Or.inr ⟨lt_of_not_ge hh,hx.2.2⟩
    exact (monoLen sub).trans ((measureReal_union_le _ _).trans
      (add_le_add_right ((len_Ioc_le a b).trans_eq (max_eq_left (sub_nonneg.mpr h))) _))
  have hg : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_le_iff]
    have hm : Monotone g := fun a b h => monoLen (inter_subset_inter_right _ (Ioc_subset_Ioc_right h))
    rcases le_total x y with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      constructor <;> linarith [hinc x y h, hm h]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      constructor <;> linarith [hinc y x h, hm h]
  have hstart : g 0 = 0 := by simp [g]
  have hend : g 1 = len S := by rw [show g 1 = len (S ∩ Ioc 0 1) from rfl, inter_eq_left.mpr hs]
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1) hg.continuous.continuousOn
    (show t ∈ Icc (g 0) (g 1) by simpa [hstart,hend] using And.intro h0 ht)
  exact ⟨x,hx⟩

private def slice (S : Set ℝ) (t : ℝ) : Set ℝ :=
  S ∩ Ioc 0 (Classical.epsilon fun x : ℝ => len (S ∩ Ioc 0 x) = t)

private lemma slice_len {S : Set ℝ} (hs : S ⊆ Ioc 0 1) {t : ℝ} (h0 : 0 ≤ t)
    (ht : t ≤ len S) : len (slice S t) = t := Classical.epsilon_spec (slice_exists hs h0 ht)

private lemma slice_sub (S : Set ℝ) (t : ℝ) : slice S t ⊆ S := inter_subset_left

private lemma Pieces.slice {S} (h : Pieces S) (t : ℝ) : Pieces (slice S t) := h.inter (.interval _ _)

private abbrev reserve : ℝ := 1 / 100000
private abbrev cap : ℝ := 2 * reserve

private def center (n : ℕ) : ℝ := ((Classical.choose (exists_surjective_nat ℚ) n : ℚ) : ℝ)
private def width (n : ℕ) : ℝ := reserve / 2 / 2 ^ n
private def window (n : ℕ) := Ioc (center n) (center n + width n)
private def pool := ⋃ n : ℕ, window n

private lemma width_pos (n : ℕ) : 0 < width n := by unfold width reserve; positivity
private lemma pool_meas : MeasurableSet pool := MeasurableSet.iUnion (fun _ => measurableSet_Ioc)
private lemma pool_len : len pool ≤ reserve := by
  have hv : volume pool ≤ ENNReal.ofReal reserve := calc
    _ ≤ ∑' n, volume (window n) := measure_iUnion_le _
    _ = ∑' n, ENNReal.ofReal (width n) := by simp [window,Real.volume_Ioc]
    _ = ENNReal.ofReal reserve := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (width_pos n).le)
        (summable_geometric_two' reserve)]
      exact congrArg ENNReal.ofReal (tsum_geometric_two' reserve)
  have hμ := (Measure.restrict_apply_le (μ := (volume : Measure ℝ)) unitSet pool).trans hv
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ).trans_eq (ENNReal.toReal_ofReal (by norm_num))

private lemma window_len (n : ℕ) : len (window n) ≤ width n := by
  simpa [window, (width_pos n).le] using len_Ioc_le (center n) (center n + width n)

private lemma window_max (S : Set ℝ) : ∃ i, ∀ n, len (S ∩ window n) ≤ len (S ∩ window i) := by
  let g := fun n => len (S ∩ window n)
  by_cases h : ∃ j, 0 < g j
  · obtain ⟨j,hj⟩ := h
    have hev : ∀ᶠ n in atTop, width n < g j :=
      (summable_geometric_two' reserve).tendsto_atTop_zero.eventually_lt_const hj
    obtain ⟨N,hN⟩ := eventually_atTop.mp hev
    let s := Finset.range (max N j + 1)
    have hj' : j ∈ s := Finset.mem_range.mpr (by omega)
    obtain ⟨i,hi,hmax⟩ := s.exists_max_image g ⟨j,hj'⟩
    refine ⟨i,fun n => ?_⟩
    by_cases hn : n ∈ s
    · exact hmax n hn
    · have hn' : max N j + 1 ≤ n := Nat.le_of_not_gt (fun hh => hn (Finset.mem_range.mpr hh))
      exact (monoLen inter_subset_right).trans ((window_len n).trans
        ((hN n (by omega)).le.trans (hmax j hj')))
  · refine ⟨0,fun n => ?_⟩
    exact (le_of_not_gt (fun hn => h ⟨n,hn⟩)).trans measureReal_nonneg

private def best (S : Set ℝ) : ℕ := Classical.choose (window_max S)
private def value (S : Set ℝ) := len (S ∩ window (best S))
private lemma le_value (S : Set ℝ) (n : ℕ) : len (S ∩ window n) ≤ value S :=
  Classical.choose_spec (window_max S) n

private lemma value_pos {S} (h : Pieces S) (hs : S ⊆ unitSet) (hn : S.Nonempty) : 0 < value S := by
  obtain ⟨a,b,hab,hsub⟩ := h.hasInterval hn
  obtain ⟨q,haq,hqb⟩ := exists_rat_btwn hab
  obtain ⟨n,hnq⟩ := Classical.choose_spec (exists_surjective_nat ℚ) q
  have hc : center n = (q:ℝ) := congrArg (fun v : ℚ => (v:ℝ)) hnq
  let t := min b (center n + width n)
  have hct : center n < t := lt_min (hc ▸ hqb) (lt_add_of_pos_right _ (width_pos n))
  have hi : Ioc (center n) t ⊆ S ∩ window n := by
    intro x hx
    exact ⟨hsub ⟨(hc ▸ haq).trans hx.1, hx.2.trans (min_le_left _ _)⟩,
      hx.1,hx.2.trans (min_le_right _ _)⟩
  exact (len_Ioc_pos hct (hi.trans (inter_subset_left.trans hs))).trans_le
    ((monoLen hi).trans (le_value S n))

-- The part of the common claim outside the windows determines the exclusive quota.
private def mass (C : Set ℝ) := len (C \ pool)
private def quota (C : Set ℝ) := max 0 ((reserve - mass C) / 2)

private def shared (C : Set ℝ) := slice C (min cap (len C))
private def gift (S C : Set ℝ) := slice (S ∩ window (best S)) (min (value S) (quota C))

private lemma shared_len {C} (hC : C ⊆ Ioc 0 1) :
    len (shared C) = min cap (len C) :=
  slice_len hC (le_min (by norm_num) measureReal_nonneg) (min_le_right _ _)

private lemma gift_len {S} (hS : S ⊆ Ioc 0 1) (C : Set ℝ) :
    len (gift S C) = min (value S) (quota C) :=
  slice_len (inter_subset_left.trans hS) (le_min measureReal_nonneg (le_max_left _ _)) (min_le_left _ _)

private lemma gift_sub (S C : Set ℝ) : gift S C ⊆ S ∩ window (best S) := slice_sub _ _
private lemma gift_pool (S C : Set ℝ) : gift S C ⊆ pool :=
  (gift_sub S C).trans (inter_subset_right.trans (subset_iUnion window (best S)))

private lemma gift_pieces {S} (h : Pieces S) (C : Set ℝ) : Pieces (gift S C) :=
  (h.inter (.interval _ _)).slice _

private def outcome (A B : Set ℝ) : Set ℝ :=
  shared (A ∩ B) ∪ (gift (A \ B) (A ∩ B) ∪ gift (B \ A) (A ∩ B))

private lemma outcome_symm (A B : Set ℝ) : outcome A B = outcome B A := by
  unfold outcome
  rw [inter_comm B A, union_comm (gift (B \ A) _) (gift (A \ B) _)]

private lemma outcome_pieces {A B} (ha : Pieces A) (hb : Pieces B) : Pieces (outcome A B) :=
  .join ((ha.inter hb).slice _) (.join (gift_pieces (ha.diff hb) _) (gift_pieces (hb.diff ha) _))

private lemma outcome_sub (A B : Set ℝ) : outcome A B ⊆ (A ∩ B) ∪ pool := by
  refine union_subset ((slice_sub _ _).trans subset_union_left) ?_
  exact (union_subset (gift_pool _ _) (gift_pool _ _)).trans subset_union_right

private lemma outcome_unit {A B : Set ℝ} (ha : A ⊆ Ioc 0 1) (hb : B ⊆ Ioc 0 1) :
    outcome A B ⊆ Ioc 0 1 :=
  union_subset ((slice_sub _ _).trans (inter_subset_left.trans ha)) <|
    union_subset ((gift_sub _ _).trans (inter_subset_left.trans (sdiff_subset.trans ha)))
      ((gift_sub _ _).trans (inter_subset_left.trans (sdiff_subset.trans hb)))

private lemma common_bound (C : Set ℝ) : len C ≤ mass C + reserve := by
  have h := measureReal_inter_add_sdiff (μ := μ) (s := C) pool_meas
  have h' : len (C ∩ pool) ≤ reserve := (monoLen inter_subset_right).trans pool_len
  unfold mass
  linarith

private lemma outcome_bound {A B : Set ℝ} (ha : A ⊆ Ioc 0 1) (hb : B ⊆ Ioc 0 1) :
    len (outcome A B) ≤ cap := by
  let C := A ∩ B
  have h : len (outcome A B) ≤ min cap (len C) + (quota C + quota C) := calc
    _ ≤ len (shared C) + len (gift (A \ B) C ∪ gift (B \ A) C) := measureReal_union_le _ _
    _ ≤ len (shared C) + (len (gift (A \ B) C) + len (gift (B \ A) C)) :=
      add_le_add_right (measureReal_union_le _ _) _
    _ ≤ _ := by
      rw [shared_len (inter_subset_left.trans ha), gift_len (sdiff_subset.trans ha),
        gift_len (sdiff_subset.trans hb)]
      exact add_le_add_right (add_le_add (min_le_right _ _) (min_le_right _ _)) _
  by_cases hm : reserve ≤ mass C
  · have hq : quota C = 0 := max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) (by norm_num))
    rw [hq, add_zero, add_zero] at h
    exact h.trans (min_le_left _ _)
  · have hq : quota C = (reserve - mass C) / 2 :=
      max_eq_right (div_nonneg (sub_nonneg.mpr (le_of_not_ge hm)) (by norm_num))
    calc
      _ ≤ _ := h
      _ ≤ (mass C + reserve) + (quota C + quota C) :=
        add_le_add_left ((min_le_right _ _).trans (common_bound C)) _
      _ = cap := by rw [hq]; unfold cap; ring

private lemma truth_lower {A B : Set ℝ} (hA : Pieces A) (hB : Pieces B)
    (ha : A ⊆ Ioc 0 1) :
    min cap (len (A ∩ B)) + min (value (A \ B)) (quota (A ∩ B)) ≤
      len (outcome A B ∩ A) := by
  let C := A ∩ B
  let G := gift (A \ B) C
  have hc : shared C ⊆ A ∩ B := slice_sub _ _
  have hg : G ⊆ A \ B := (gift_sub _ _).trans inter_subset_left
  have hd : Disjoint (shared C) G :=
    Set.disjoint_left.mpr (fun _ h₁ h₂ => (hg h₂).2 (hc h₁).2)
  have hs : shared C ∪ G ⊆ outcome A B ∩ A := by
    rintro x (hx | hx)
    · exact ⟨Or.inl hx,(hc hx).1⟩
    · exact ⟨Or.inr (Or.inl hx),(hg hx).1⟩
  have hm := monoLen hs
  rw [show len (shared C ∪ G) = len (shared C) + len G from
    measureReal_union hd (gift_pieces (hA.diff hB) C).meas] at hm
  simpa only [G, shared_len (inter_subset_left.trans ha), gift_len (sdiff_subset.trans ha), C] using hm

-- Against a fixed B, the loss on the common claim pays for any increase in quota.
private lemma truthful {A B X : Set ℝ} (hA : Pieces A) (hB : Pieces B) (hX : Pieces X)
    (ha : A ⊆ Ioc 0 1) (hb : B ⊆ Ioc 0 1) (hx : X ⊆ Ioc 0 1) :
    len (outcome X B ∩ A) ≤ len (outcome A B ∩ A) := by
  let C := A ∩ B
  let D := X ∩ B
  let Y := outcome X B
  have low := truth_lower hA hB ha
  change min cap (len C) + min (value (A \ B)) (quota C) ≤ _ at low
  have hn : 0 ≤ min (value (A \ B)) (quota C) :=
    le_min measureReal_nonneg (le_max_left _ _)
  by_cases large : cap ≤ len C
  · rw [min_eq_left large] at low
    have hle : len (Y ∩ A) ≤ cap := (monoLen inter_subset_left).trans (outcome_bound hx hb)
    change len (Y ∩ A) ≤ _
    linarith
  rw [min_eq_right (le_of_not_ge large)] at low
  let K := (C \ pool) \ D
  have hK : MeasurableSet K := ((hA.inter hB).meas.diff pool_meas).diff (hX.inter hB).meas
  have kh : K ⊆ C := sdiff_subset.trans sdiff_subset
  have hmass : mass C ≤ mass D + len K := by
    have sub : C \ pool ⊆ (D \ pool) ∪ K := by
      intro x hx'
      by_cases hxd : x ∈ D
      · exact Or.inl ⟨hxd,hx'.2⟩
      · exact Or.inr ⟨hx',hxd⟩
    exact (monoLen sub).trans (measureReal_union_le _ _)
  have hq : quota D ≤ quota C + len K := by
    have hp : 0 ≤ len K := measureReal_nonneg
    unfold quota
    apply max_le
    · exact add_nonneg (le_max_left _ _) hp
    · linarith [le_max_right 0 ((reserve - mass C) / 2)]
  have hcommon : len (Y ∩ C) ≤ len C - len K := by
    have sub : Y ∩ C ⊆ C \ K := by
      intro x h
      refine ⟨h.2,fun hk => ?_⟩
      exact (outcome_sub X B h.1).elim hk.2 hk.1.2
    exact (monoLen sub).trans_eq (measureReal_sdiff kh hK)
  let E := Y ∩ (A \ B)
  have subG : E ⊆ gift (X \ B) D := by
    intro x he
    rcases he.1 with h | h | h
    · exact False.elim (he.2.2 ((slice_sub _ _ h).2))
    · exact h
    · exact False.elim (he.2.2 ((gift_sub _ _ h).1.1))
  have hbudget : len E ≤ quota D :=
    (monoLen subG).trans ((gift_len (sdiff_subset.trans hx) D).le.trans (min_le_right _ _))
  have hval : len E ≤ value (A \ B) := by
    apply le_trans _ (le_value (A \ B) (best (X \ B)))
    exact monoLen (fun x he => ⟨he.2,(gift_sub _ _ (subG he)).2⟩)
  have hex : len E ≤ min (value (A \ B)) (quota C) + len K := by
    rcases le_total (value (A \ B)) (quota C) with h | h
    · rw [min_eq_left h]
      linarith [show 0 ≤ len K from measureReal_nonneg]
    · rw [min_eq_right h]
      exact hbudget.trans hq
  have hsub : Y ∩ A ⊆ (Y ∩ C) ∪ E := by
    intro x he
    by_cases h : x ∈ B
    · exact Or.inl ⟨he.1,he.2,h⟩
    · exact Or.inr ⟨he.1,he.2,h⟩
  have hh := (monoLen hsub).trans (measureReal_union_le _ _)
  change len (Y ∩ A) ≤ _
  linarith

private lemma positive_payoff {A B : Set ℝ} (hA : Pieces A) (hB : Pieces B)
    (ha : A ⊆ Ioc 0 1) (hn : A.Nonempty) : 0 < len (outcome A B ∩ A) := by
  have hl := truth_lower hA hB ha
  have hnn : 0 ≤ min (value (A \ B)) (quota (A ∩ B)) :=
    le_min measureReal_nonneg (le_max_left _ _)
  by_cases hc : 0 < len (A ∩ B)
  · exact (add_pos_of_pos_of_nonneg (lt_min (by norm_num : 0 < cap) hc) hnn).trans_le hl
  · have hz : len (A ∩ B) = 0 := le_antisymm (le_of_not_gt hc) measureReal_nonneg
    have hm : mass (A ∩ B) = 0 :=
      le_antisymm ((monoLen sdiff_subset).trans hz.le) measureReal_nonneg
    have hq : 0 < quota (A ∩ B) := by unfold quota; rw [hm]; norm_num
    have hsub := ha.trans Ioc_subset_Icc_self
    have hp : 0 < len A :=
      (value_pos hA hsub hn).trans_le (monoLen inter_subset_left)
    have hd : (A \ B).Nonempty := by
      by_contra! he
      have hsplit := measureReal_inter_add_sdiff (μ := μ) (s := A) hB.meas
      change len (A ∩ B) + len (A \ B) = len A at hsplit
      rw [hz, he, show len ∅ = 0 from measureReal_empty, add_zero] at hsplit
      exact hp.ne' hsplit.symm
    have hv := value_pos (hA.diff hB) (sdiff_subset.trans hsub) hd
    exact (add_pos_of_nonneg_of_pos (le_min (by norm_num) measureReal_nonneg) (lt_min hv hq)).trans_le hl

private def raw (A : Set ℝ) : Set ℝ := Classical.epsilon fun S =>
  Pieces S ∧ S ⊆ Ioc 0 1 ∧ S.Nonempty ∧ S =ᵐ[volume] A
private lemma raw_spec {A} (h : IsU A) :
    Pieces (raw A) ∧ raw A ⊆ Ioc 0 1 ∧ (raw A).Nonempty ∧ raw A =ᵐ[volume] A :=
  Classical.epsilon_spec (u_raw h)

private def closedVersion (S : Set ℝ) := Classical.epsilon fun C =>
  ZeroU C ∧ C =ᵐ[volume] S
private lemma closed_spec {S} (h : Pieces S) (hu : S ⊆ unitSet) :
    ZeroU (closedVersion S) ∧ closedVersion S =ᵐ[volume] S :=
  Classical.epsilon_spec (h.closedRep hu)

private def rule (A B : Set ℝ) := closedVersion (outcome (raw A) (raw B))
private lemma rule_spec {A B} (h : IsU A) (k : IsU B) :
    ZeroU (rule A B) ∧ rule A B =ᵐ[volume] outcome (raw A) (raw B) :=
  closed_spec (outcome_pieces (raw_spec h).1 (raw_spec k).1)
    ((outcome_unit (raw_spec h).2.1 (raw_spec k).2.1).trans Ioc_subset_Icc_self)

private lemma vol_len {S : Set ℝ} (hs : S ⊆ unitSet) :
    volume S = ENNReal.ofReal (len S) := by
  unfold len μ
  rw [ofReal_measureReal, Measure.restrict_apply' measurableSet_Icc, inter_eq_left.mpr hs]

private lemma payoff_eq {X B A} (hx : IsU X) (hb : IsU B) (ha : IsU A) :
    volume (rule X B ∩ A) = ENNReal.ofReal (len (outcome (raw X) (raw B) ∩ raw A)) := by
  rw [measure_congr ((rule_spec hx hb).2.inter (raw_spec ha).2.2.2.symm)]
  exact vol_len (inter_subset_right.trans ((raw_spec ha).2.1.trans Ioc_subset_Icc_self))

private lemma rule_pos {A B} (ha : IsU A) (hb : IsU B) :
    0 < volume (rule A B ∩ A) := by
  rw [payoff_eq ha hb ha, ENNReal.ofReal_pos]
  exact positive_payoff (raw_spec ha).1 (raw_spec hb).1 (raw_spec ha).2.1 (raw_spec ha).2.2.1

end

end CakeSharing

open CakeSharing

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386375.main) := by
  intro h
  apply h
  refine ⟨rule, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B ha hb
    rcases (rule_spec ha hb).1 with he | hu
    · have hp := rule_pos ha hb
      simp [he] at hp
    · exact hu
  · intro A B _ _
    exact congrArg closedVersion (outcome_symm _ _)
  · intro A B ha hb
    have hs := outcome_unit (raw_spec ha).2.1 (raw_spec hb).2.1
    rw [measure_congr (rule_spec ha hb).2, vol_len (hs.trans Ioc_subset_Icc_self)]
    apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg measureReal_nonneg |>.mpr
    exact (outcome_bound (raw_spec ha).2.1 (raw_spec hb).2.1).trans_lt (by norm_num)
  · intro A B ha hb
    exact rule_pos ha hb
  · intro A B ha hb X hx
    rw [payoff_eq hx hb ha, payoff_eq ha hb ha]
    exact ENNReal.ofReal_le_ofReal (truthful (raw_spec ha).1 (raw_spec hb).1 (raw_spec hx).1
      (raw_spec ha).2.1 (raw_spec hb).2.1 (raw_spec hx).2.1)
