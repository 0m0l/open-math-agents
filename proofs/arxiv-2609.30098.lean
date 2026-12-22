import OMAStatements.S_arxiv_2609_30098
open Bool renaming false_eq_true → 𝔑
open Finset renaming univ → 𝒜,mem_filter → 𝒞,mem_univ → 𝒥,sum_congr → 𝒦,sum_le_sum → 𝒩,sum_const → 𝒬,mem_erase → 𝒯,sum_le_sum_of_subset_of_nonneg → 𝒰,mul_sum → 𝒱,mem_of_mem_erase → 𝒲,mem_image → 𝒳,card_univ → 𝒴,mem_sdiff → 𝒵,sum_add_distrib → 𝒶,orderEmbOfFin_mem → 𝒷,disjoint_left → 𝒸,sum_nonneg → 𝒹,Icc → 𝒻,sum_div → 𝒽,sum_comm → 𝒾,mem_biUnion → 𝓁,mem_Icc → 𝓆,sum_image → 𝓇,sum_biUnion → 𝓈,range → 𝓍,single_le_sum → 𝓑,exists_mem_eq_sup → 𝓒,card_erase_of_mem → 𝓓,filter_subset → 𝓘,card_pos → 𝓙,card_le_card → 𝓚,card_biUnion → 𝓛,sum_mul → 𝓜,mem_product → 𝓠,mem_range → 𝓥,exists_min_image → 𝓦,sum_sub_distrib → 𝓨,mem_union_left → 𝓩,sup'_le → 𝓫,le_sup' → 𝓬,prod_le_prod' → 𝓭,sum_subtype → 𝓰,subset_univ → 𝓱,prod_const → 𝓶,inter_univ → 𝓷,card_sdiff → 𝓸,card_range → 𝓹,sum_le_sum_of_subset → 𝓼,range_orderEmbOfFin → 𝓽,le_sup → 𝓾,mem_powersetCard → 𝓿,mem_union_right → 𝔀,card_biUnion_le → 𝔁,mul_prod_erase → 𝔃,card_union_le → 𝔄,add_sum_erase → 𝔅,insert_erase → 𝔉,card_filter → 𝔊,prod_congr → 𝔎,card_bij → 𝔓,sum_bij → 𝔖,sup_le → 𝔘,card → 𝔞,sum_range_succ' → 𝔧,sum_range_succ → 𝔨,sum_range_id_mul_two → 𝔩,sum_product' → 𝔪,sum_pos → 𝔫,sum_ite → 𝔬,sum_filter_add_sum_filter_not → 𝔭,ssubset_iff_subset_ne → 𝔮,prod_eq_single → 𝔯,not_nonempty_iff_eq_empty → 𝔰,notMem_erase → 𝔱,notMem_empty → 𝔲,nonempty_iff_ne_empty → 𝔳,mem_union → 𝔴,mem_singleton → 𝔵,mem_powerset → 𝔶,mem_insert_self → 𝔷,mem_insert → 𝔸,erase_insert → 𝔹,card_singleton → 𝔾,card_product → 𝕀,card_powersetCard → 𝕁,card_lt_card → 𝕂,card_le_univ → 𝕃,card_insert_of_notMem → 𝕄,card_filter_add_card_filter_not → 𝕆,card_erase_add_one → 𝕊
open Fintype renaming card → 𝓀,card_fin → 𝓂,sum_prod_type → 𝓋,card_subtype → 𝓪,card_congr → 𝓮,sum_equiv → 𝓴,card_prod → 𝓵,card_pi → 𝔐,sum_bool → 𝔥,prod_sum → 𝔦
open List renaming mem_toFinset → 𝔒,mem_append → 𝔗,toFinset_card_le → 𝕎,nodup_cons → 𝕏,nodup_append → 𝕐,mem_reverse → 𝕒,mem_of_mem_tail → 𝕓,mem_append_left → 𝕔
open Nat renaming strong_induction_on → 𝒪,factorial_succ → 𝓉,choose_mul_factorial_mul_factorial → 𝓊,factorial_pos → 𝓌,descFactorial_eq_factorial_mul_choose → 𝓏,floor → 𝓖,descFactorial_eq_prod_range → 𝓗,sub_le → 𝓢,add_sub_cancel → 𝓣,factorial → 𝔂,cast_sub → 𝔇,card_Icc → 𝔈,mul_le_mul_right → 𝔍,add_le_add_left → 𝔏,choose_self → 𝔙,cast_nonneg → 𝔚,choose_pos → 𝔜,succ_pos → 𝔟,le_floor → 𝔡,floor_le → 𝔢,zero_le → 𝔣
open Real renaming sqrt → 𝒢,sq_sqrt → 𝒿,sqrt_nonneg → 𝓃,sqrt_pos → 𝓎,sqrt_le_sqrt → 𝓐,sqrt_mul → 𝓔,sqrt_le_one → 𝓧,sqrt_one → 𝓲,sqrt_div → 𝓳,dist_eq → 𝓺,rpow_natCast → 𝓻,rpow_nonneg → 𝔔,rpow_mul → 𝔛,sqrt_sq → 𝕌,rpow_le_rpow_of_exponent_le → 𝕍
open Set renaming PairwiseDisjoint → 𝓅,InjOn → 𝓯,range → 𝔤


-- Disproof of Conjecture 1.1 of arXiv:2609.30098 (largest common subtree of uniform attachment trees).
-- Credit: @mattk7
-- Thanks to @kenja-b (rooted p-moment contraction strategy, note #460597)
-- and @perturbedmuffin (unrooted-to-rooted path-cutting & fringe-moment bridge, note #480921).

namespace Disproof2609

open OMA.S_arxiv_2609_30098
open Finset Filter
open scoped BigOperators Topology

/-! ## Section 1: Basic tree structure on AttachmentChoices -/

/-- Parent of a vertex in an attachment tree (root 0 maps to itself). -/
def parent {n : ℕ} (a : AttachmentChoices n) (v : Fin n) : Fin n :=
  if h : 0 < v.val then
    ⟨(a ⟨v.val - 1, by omega⟩).val, by have := (a ⟨v.val - 1, by omega⟩).isLt; omega⟩
  else v

lemma parent_zero {n : ℕ} (a : AttachmentChoices n) (hn : 0 < n) :
    parent a ⟨0, hn⟩ = ⟨0, hn⟩ := by
  simp [parent]

lemma parent_lt {n : ℕ} (a : AttachmentChoices n) (v : Fin n) (hv : 0 < v.val) :
    (parent a v).val < v.val := by
  simp only [parent, dif_pos hv]
  have hlt : (a ⟨v.val - 1, by omega⟩).val < (⟨v.val - 1, by omega⟩ : Fin (n - 1)).val + 1 :=
    (a ⟨v.val - 1, by omega⟩).isLt
  simp only at hlt
  omega

lemma parent_le {n : ℕ} (a : AttachmentChoices n) (v : Fin n) :
    (parent a v).val ≤ v.val := by
  by_cases hv : 0 < v.val
  · exact (parent_lt a v hv).le
  · simp [parent, hv]

lemma attachmentChoices_val_congr {n : ℕ} (a : AttachmentChoices n) {i j : Fin (n - 1)}
    (h : i = j) : (a i).val = (a j).val := by
  subst h; rfl

lemma childOf_iff_parent {n : ℕ} (a : AttachmentChoices n) (u v : Fin n) :
    ChildOf a u v ↔ 0 < u.val ∧ parent a u = v := by
  constructor
  · rintro ⟨i, hu, hv⟩
    have hpos : 0 < u.val := by omega
    refine ⟨hpos, ?_⟩
    apply Fin.ext
    simp only [parent, dif_pos hpos]
    have hi : (⟨u.val - 1, by omega⟩ : Fin (n - 1)) = i := by
      apply Fin.ext; simp; omega
    have hval := attachmentChoices_val_congr a hi
    omega
  · rintro ⟨hpos, rfl⟩
    refine ⟨⟨u.val - 1, by omega⟩, by simp; omega, ?_⟩
    simp [parent, dif_pos hpos]

lemma adjacent_iff_parent {n : ℕ} (a : AttachmentChoices n) (u v : Fin n) :
    Adjacent a u v ↔ (0 < u.val ∧ parent a u = v) ∨ (0 < v.val ∧ parent a v = u) := by
  simp only [Adjacent, childOf_iff_parent]

/-- Depth of a vertex in an attachment tree. -/
def depth {n : ℕ} (a : AttachmentChoices n) (v : Fin n) : ℕ :=
  if h : 0 < v.val then depth a (parent a v) + 1 else 0
termination_by v.val
decreasing_by exact parent_lt a v h

lemma depth_zero {n : ℕ} (a : AttachmentChoices n) (hn : 0 < n) :
    depth a ⟨0, hn⟩ = 0 := by
  rw [depth]; simp

lemma depth_pos {n : ℕ} (a : AttachmentChoices n) (v : Fin n) (hv : 0 < v.val) :
    depth a v = depth a (parent a v) + 1 := by
  rw [depth]; simp [hv]

/-- Maximum depth of any vertex in the tree. -/
def height {n : ℕ} (a : AttachmentChoices n) : ℕ :=
  𝒜.sup           (depth a)

lemma depth_le_height {n : ℕ} (a : AttachmentChoices n) (v : Fin n) :
    depth a v ≤ height a :=
  𝓾             (f := depth a) (𝒥               v)

/-- Boolean test: is u an ancestor of v in a? -/
def isAnc {n : ℕ} (a : AttachmentChoices n) (u v : Fin n) : Bool :=
  if u = v then true
  else if h : 0 < v.val then isAnc a u (parent a v)
  else false
termination_by v.val
decreasing_by exact parent_lt a v h

lemma isAnc_refl {n : ℕ} (a : AttachmentChoices n) (u : Fin n) :
    isAnc a u u = true := by
  rw [isAnc]; simp

lemma isAnc_of_ne {n : ℕ} (a : AttachmentChoices n) {u v : Fin n} (hne : u ≠ v) :
    isAnc a u v = if _h : 0 < v.val then isAnc a u (parent a v) else false := by
  rw [isAnc]; simp [hne]

lemma isAnc_le {n : ℕ} (a : AttachmentChoices n) (u v : Fin n) :
    isAnc a u v = true → u.val ≤ v.val := by
  induction hv : v.val using 𝒪                       generalizing v with
  | _ k ih =>
    intro h
    by_cases huv : u = v
    · subst huv; exact le_of_eq hv
    · rw [isAnc_of_ne a huv] at h
      by_cases hpos : 0 < v.val
      · simp only [dif_pos hpos] at h
        have hlt := parent_lt a v hpos
        have := ih (parent a v).val (by omega) (parent a v) rfl h
        omega
      · simp only [dif_neg hpos] at h
        cases h

lemma isAnc_step {n : ℕ} (a : AttachmentChoices n) {u v : Fin n}
    (h : isAnc a u v = true) (hne : u ≠ v) :
    0 < v.val ∧ isAnc a u (parent a v) = true := by
  rw [isAnc_of_ne a hne] at h
  by_cases hpos : 0 < v.val
  · simp only [dif_pos hpos] at h
    exact ⟨hpos, h⟩
  · simp only [dif_neg hpos] at h
    cases h

lemma isAnc_parent_of_isAnc {n : ℕ} (a : AttachmentChoices n) {u v : Fin n}
    (hv : 0 < v.val) (h : isAnc a u (parent a v) = true) :
    isAnc a u v = true := by
  by_cases huv : u = v
  · subst huv; exact isAnc_refl a u
  · rw [isAnc_of_ne a huv, dif_pos hv]; exact h

lemma isAnc_trans {n : ℕ} (a : AttachmentChoices n) {u v w : Fin n}
    (h1 : isAnc a u v = true) (h2 : isAnc a v w = true) :
    isAnc a u w = true := by
  induction hw : w.val using 𝒪                       generalizing w with
  | _ k ih =>
    by_cases hvw : v = w
    · subst hvw; exact h1
    · obtain ⟨hpos, hp⟩ := isAnc_step a h2 hvw
      have hlt := parent_lt a w hpos
      exact isAnc_parent_of_isAnc a hpos (ih (parent a w).val (by omega) hp rfl)

lemma isAnc_zero {n : ℕ} (a : AttachmentChoices n) (hn : 0 < n) (v : Fin n) :
    isAnc a ⟨0, hn⟩ v = true := by
  induction hv : v.val using 𝒪                       generalizing v with
  | _ k ih =>
    by_cases h0 : v.val = 0
    · have : v = ⟨0, hn⟩ := Fin.ext h0
      subst this; exact isAnc_refl a _
    · have hpos : 0 < v.val := by omega
      have hlt := parent_lt a v hpos
      exact isAnc_parent_of_isAnc a hpos (ih (parent a v).val (by omega) (parent a v) rfl)

lemma isAnc_antisymm {n : ℕ} (a : AttachmentChoices n) {u v : Fin n}
    (h1 : isAnc a u v = true) (h2 : isAnc a v u = true) : u = v := by
  apply Fin.ext
  have := isAnc_le a u v h1
  have := isAnc_le a v u h2
  omega

/-- Fringe subtree rooted at u: all descendants of u in a (including u). -/
def fringe {n : ℕ} (a : AttachmentChoices n) (u : Fin n) : Finset (Fin n) :=
  𝒜.filter           fun v => isAnc a u v = true

lemma mem_fringe {n : ℕ} (a : AttachmentChoices n) (u v : Fin n) :
    v ∈ fringe a u ↔ isAnc a u v = true := by
  simp [fringe]

lemma self_mem_fringe {n : ℕ} (a : AttachmentChoices n) (u : Fin n) :
    u ∈ fringe a u := by
  rw [mem_fringe]; exact isAnc_refl a u

lemma fringe_card_pos {n : ℕ} (a : AttachmentChoices n) (u : Fin n) :
    0 < (fringe a u).card :=
  𝓙.mpr               ⟨u, self_mem_fringe a u⟩

lemma fringe_zero {n : ℕ} (a : AttachmentChoices n) (hn : 0 < n) :
    fringe a ⟨0, hn⟩ = 𝒜           := by
  ext v; simp [mem_fringe, isAnc_zero a hn v]

/-- Root branch of a nonzero vertex v: the unique child of root 0 that is an ancestor of v. -/
def rootBranch {n : ℕ} (a : AttachmentChoices n) (v : Fin n) : Fin n :=
  if h : 0 < v.val then
    if (parent a v).val = 0 then v else rootBranch a (parent a v)
  else v
termination_by v.val
decreasing_by exact parent_lt a v h

lemma rootBranch_zero {n : ℕ} (a : AttachmentChoices n) (hn : 0 < n) :
    rootBranch a ⟨0, hn⟩ = ⟨0, hn⟩ := by
  rw [rootBranch]; simp

lemma rootBranch_pos_spec {n : ℕ} (a : AttachmentChoices n) (v : Fin n) (hv : 0 < v.val) :
    0 < (rootBranch a v).val ∧ (parent a (rootBranch a v)).val = 0 ∧
      isAnc a (rootBranch a v) v = true := by
  induction hk : v.val using 𝒪                       generalizing v with
  | _ k ih =>
    rw [rootBranch, dif_pos hv]
    split_ifs with hp0
    · exact ⟨hv, hp0, isAnc_refl a v⟩
    · have hp_pos : 0 < (parent a v).val := by omega
      have hlt := parent_lt a v hv
      obtain ⟨h1, h2, h3⟩ := ih (parent a v).val (by omega) (parent a v) hp_pos rfl
      exact ⟨h1, h2, isAnc_parent_of_isAnc a hv h3⟩

lemma rootBranch_eq_of_isAnc {n : ℕ} (a : AttachmentChoices n) {r v : Fin n}
    (hr : 0 < r.val) (hpr : (parent a r).val = 0) (hanc : isAnc a r v = true) :
    rootBranch a v = r := by
  induction hk : v.val using 𝒪                       generalizing v with
  | _ k ih =>
    have hv : 0 < v.val := by have := isAnc_le a r v hanc; omega
    by_cases hrv : r = v
    · subst hrv; rw [rootBranch, dif_pos hr, if_pos hpr]
    · obtain ⟨_, hp_anc⟩ := isAnc_step a hanc hrv
      have hlt := parent_lt a v hv
      have hp_pos : 0 < (parent a v).val := by have := isAnc_le a r (parent a v) hp_anc; omega
      rw [rootBranch, dif_pos hv, if_neg (by omega)]
      exact ih (parent a v).val (by omega) hp_anc rfl

/-- Children of the root 0 in a. -/
def rootChildren {n : ℕ} (a : AttachmentChoices n) : Finset (Fin n) :=
  𝒜.filter           fun v => 0 < v.val ∧ (parent a v).val = 0

lemma mem_rootChildren {n : ℕ} (a : AttachmentChoices n) (v : Fin n) :
    v ∈ rootChildren a ↔ 0 < v.val ∧ (parent a v).val = 0 := by
  simp [rootChildren]

lemma rootBranch_mem_rootChildren {n : ℕ} (a : AttachmentChoices n) (v : Fin n) (hv : 0 < v.val) :
    rootBranch a v ∈ rootChildren a := by
  obtain ⟨h1, h2, _⟩ := rootBranch_pos_spec a v hv
  exact (mem_rootChildren a _).mpr ⟨h1, h2⟩

lemma mem_fringe_rootChild_iff {n : ℕ} (a : AttachmentChoices n) {r : Fin n}
    (hr : r ∈ rootChildren a) (v : Fin n) :
    v ∈ fringe a r ↔ 0 < v.val ∧ rootBranch a v = r := by
  rw [mem_rootChildren] at hr
  rw [mem_fringe]
  constructor
  · intro h
    have hv : 0 < v.val := by have := isAnc_le a r v h; omega
    exact ⟨hv, rootBranch_eq_of_isAnc a hr.1 hr.2 h⟩
  · rintro ⟨hv, rfl⟩
    exact (rootBranch_pos_spec a v hv).2.2

lemma fringe_rootChild_card_lt {n : ℕ} (a : AttachmentChoices n) {r : Fin n}
    (hr : r ∈ rootChildren a) : (fringe a r).card < n := by
  rw [mem_rootChildren] at hr
  have hn : 0 < n := by omega
  have h0 : (⟨0, hn⟩ : Fin n) ∉ fringe a r := by
    rw [mem_fringe]
    intro h
    have hle := isAnc_le a r ⟨0, hn⟩ h
    simp only at hle
    omega
  have hsub : fringe a r ⊂ 𝒜           :=
    𝔮.mpr                            ⟨𝓱                  _, fun heq => h0 (heq ▸ 𝒥               _)⟩
  simpa using 𝕂                   hsub

lemma sum_rootChild_fringe_card {n : ℕ} (a : AttachmentChoices n) (hn : 0 < n) :
    ∑ r ∈ rootChildren a, (fringe a r).card = n - 1 := by
  have hpart : (𝒜.filter           fun v : Fin n => 0 < v.val) =
      (rootChildren a).biUnion (fun r => fringe a r) := by
    ext v
    simp only [𝒞                , 𝒥              , true_and, 𝓁                 ]
    constructor
    · intro hv
      exact ⟨rootBranch a v, rootBranch_mem_rootChildren a v hv,
        (mem_fringe_rootChild_iff a (rootBranch_mem_rootChildren a v hv) v).mpr ⟨hv, rfl⟩⟩
    · rintro ⟨r, hr, hv⟩
      exact ((mem_fringe_rootChild_iff a hr v).mp hv).1
  have hdisj : 𝓅                    (rootChildren a : Set (Fin n)) (fun r => fringe a r) := by
    intro r1 hr1 r2 hr2 hne
    change Disjoint (fringe a r1) (fringe a r2)
    rw [𝒸                   ]
    intro v hv1 hv2
    have e1 := ((mem_fringe_rootChild_iff a hr1 v).mp hv1).2
    have e2 := ((mem_fringe_rootChild_iff a hr2 v).mp hv2).2
    exact hne (e1.symm.trans e2)
  rw [← 𝓛                   hdisj, ← hpart]
  have hfilt : (𝒜.filter           fun v : Fin n => 0 < v.val) = 𝒜.erase           ⟨0, hn⟩ := by
    ext v
    simp only [𝒞                , 𝒥              , true_and, 𝒯               , ne_eq, Fin.ext_iff,
      and_true]
    have h0 : (⟨0, hn⟩ : Fin n).val = 0 := rfl
    omega
  rw [hfilt, 𝓓                        (𝒥               _), 𝒴               , 𝓂               ]

/-! ## Section 2: Cardinality, snocEquiv, Height Moment, and Polya Urn Binomial Moment -/

lemma card_attachmentChoices (n : ℕ) :
    𝓀            (AttachmentChoices n) = 𝔂             (n - 1) := by
  unfold AttachmentChoices
  rw [𝔐              ]
  simp only [𝓂               ]
  generalize n - 1 = m
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, 𝓉                 , mul_comm]

instance instNonemptyAttachmentChoices (n : ℕ) : Nonempty (AttachmentChoices n) :=
  ⟨fun _ => ⟨0, by omega⟩⟩

/-- Split off the last vertex attachment choice from AttachmentChoices (n + 1). -/
def snocEquiv (n : ℕ) (hn : 1 ≤ n) :
    AttachmentChoices (n + 1) ≃ AttachmentChoices n × Fin n where
  toFun a :=
    (fun i => a ⟨i.val, by omega⟩,
     ⟨(a ⟨n - 1, by omega⟩).val, by
       have hlt := (a ⟨n - 1, by omega⟩).isLt
       simp only at hlt
       omega⟩)
  invFun p i :=
    if h : i.val < n - 1 then p.1 ⟨i.val, h⟩
    else ⟨p.2.val, by have := p.2.isLt; omega⟩
  left_inv a := by
    funext i
    apply Fin.ext
    by_cases h : i.val < n - 1
    · simp [h]
    · simp only [dif_neg h]
      have hi : (⟨n - 1, by omega⟩ : Fin (n + 1 - 1)) = i := by
        apply Fin.ext; simp; omega
      exact attachmentChoices_val_congr a hi
  right_inv p := by
    rcases p with ⟨a, q⟩
    ext i
    · simp [i.isLt]
    · simp

lemma snocEquiv_symm_parent_castSucc {n : ℕ} (hn : 1 ≤ n) (a : AttachmentChoices n) (q : Fin n)
    (v : Fin n) :
    parent ((snocEquiv n hn).symm (a, q)) v.castSucc = (parent a v).castSucc := by
  apply Fin.ext
  by_cases hv : 0 < v.val
  · simp only [parent, dif_pos hv, Fin.val_castSucc, snocEquiv, Equiv.coe_fn_symm_mk]
    have hlt : v.val - 1 < n - 1 := by omega
    simp [hlt]
  · simp [parent, hv]

lemma snocEquiv_symm_parent_last {n : ℕ} (hn : 1 ≤ n) (a : AttachmentChoices n) (q : Fin n) :
    parent ((snocEquiv n hn).symm (a, q)) (Fin.last n) = q.castSucc := by
  apply Fin.ext
  have hnot : ¬ (n - 1 < n - 1) := lt_irrefl _
  simp only [parent, Fin.val_last, show 0 < n by omega, ↓reduceDIte, snocEquiv,
    Equiv.coe_fn_symm_mk, hnot, Fin.val_castSucc]

lemma snocEquiv_symm_depth_castSucc {n : ℕ} (hn : 1 ≤ n) (a : AttachmentChoices n) (q : Fin n)
    (v : Fin n) :
    depth ((snocEquiv n hn).symm (a, q)) v.castSucc = depth a v := by
  induction hk : v.val using 𝒪                       generalizing v with
  | _ k ih =>
    by_cases hv : 0 < v.val
    · rw [depth_pos _ v.castSucc hv, depth_pos _ v hv, snocEquiv_symm_parent_castSucc]
      have hlt := parent_lt a v hv
      rw [ih (parent a v).val (by omega) (parent a v) rfl]
    · have hv0 : v = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
      rw [hv0]
      have hc : (⟨0, by omega⟩ : Fin n).castSucc = ⟨0, by omega⟩ := rfl
      rw [hc, depth_zero, depth_zero]

lemma snocEquiv_symm_depth_last {n : ℕ} (hn : 1 ≤ n) (a : AttachmentChoices n) (q : Fin n) :
    depth ((snocEquiv n hn).symm (a, q)) (Fin.last n) = depth a q + 1 := by
  have hv : 0 < (Fin.last n).val := by simp; omega
  rw [depth_pos _ (Fin.last n) hv, snocEquiv_symm_parent_last, snocEquiv_symm_depth_castSucc]

lemma snocEquiv_symm_isAnc_castSucc {n : ℕ} (hn : 1 ≤ n) (a : AttachmentChoices n) (q : Fin n)
    (u v : Fin n) :
    isAnc ((snocEquiv n hn).symm (a, q)) u.castSucc v.castSucc = isAnc a u v := by
  induction hk : v.val using 𝒪                       generalizing v with
  | _ k ih =>
    by_cases huv : u = v
    · subst huv; simp [isAnc_refl]
    · have huv' : u.castSucc ≠ v.castSucc := fun h => huv (Fin.castSucc_injective n h)
      rw [isAnc_of_ne _ huv', isAnc_of_ne _ huv]
      by_cases hv : 0 < v.val
      · have hv' : 0 < v.castSucc.val := hv
        rw [dif_pos hv', dif_pos hv, snocEquiv_symm_parent_castSucc]
        have hlt := parent_lt a v hv
        exact ih (parent a v).val (by omega) (parent a v) rfl
      · have hv' : ¬ (0 < v.castSucc.val) := hv
        rw [dif_neg hv', dif_neg hv]

lemma snocEquiv_symm_isAnc_last {n : ℕ} (hn : 1 ≤ n) (a : AttachmentChoices n) (q : Fin n)
    (u : Fin n) :
    isAnc ((snocEquiv n hn).symm (a, q)) u.castSucc (Fin.last n) = isAnc a u q := by
  have hne : u.castSucc ≠ Fin.last n := Fin.castSucc_ne_last u
  have hv : 0 < (Fin.last n).val := by simp; omega
  rw [isAnc_of_ne _ hne, dif_pos hv, snocEquiv_symm_parent_last, snocEquiv_symm_isAnc_castSucc]

lemma snocEquiv_symm_fringe_card_castSucc {n : ℕ} (hn : 1 ≤ n) (a : AttachmentChoices n)
    (q : Fin n) (u : Fin n) :
    (fringe ((snocEquiv n hn).symm (a, q)) u.castSucc).card =
      (fringe a u).card + if q ∈ fringe a u then 1 else 0 := by
  have hsplit : ∀ f : Fin (n + 1) → Bool,
      (𝒜.filter           fun v : Fin (n + 1) => f v = true).card =
        (𝒜.filter           fun v : Fin n => f v.castSucc = true).card +
          if f (Fin.last n) = true then 1 else 0 := by
    intro f
    rw [𝔊                 , 𝔊                 ]
    exact Fin.sum_univ_castSucc (fun v : Fin (n + 1) => if f v = true then (1 : ℕ) else 0)
  unfold fringe
  rw [hsplit]
  simp only [snocEquiv_symm_isAnc_castSucc, snocEquiv_symm_isAnc_last, 𝒞                ,
    𝒥              , true_and]

lemma snocEquiv_symm_fringe_card_last {n : ℕ} (hn : 1 ≤ n) (a : AttachmentChoices n) (q : Fin n) :
    (fringe ((snocEquiv n hn).symm (a, q)) (Fin.last n)).card = 1 := by
  have hEq : fringe ((snocEquiv n hn).symm (a, q)) (Fin.last n) = {Fin.last n} := by
    ext v
    simp only [mem_fringe, 𝔵                   ]
    constructor
    · intro h
      have hle := isAnc_le _ (Fin.last n) v h
      apply Fin.ext
      have hvlt := v.isLt
      simp only [Fin.val_last] at hle ⊢
      omega
    · rintro rfl; exact isAnc_refl _ _
  rw [hEq, 𝔾                    ]

/-- Height exponential weight W(a) = sum_v 2^(depth a v). -/
def heightWeight {n : ℕ} (a : AttachmentChoices n) : ℕ :=
  ∑ v : Fin n, 2 ^ depth a v

lemma two_pow_height_le_heightWeight {n : ℕ} (hn : 0 < n) (a : AttachmentChoices n) :
    2 ^ height a ≤ heightWeight a := by
  have hne : (𝒜           : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, 𝒥               _⟩
  obtain ⟨v, _, hv⟩ := 𝓒                        𝒜           hne (depth a)
  calc 2 ^ height a = 2 ^ depth a v := by rw [height, hv]
    _ ≤ ∑ w : Fin n, 2 ^ depth a w :=
      𝓑                    (f := fun w => 2 ^ depth a w) (fun _ _ => 𝔣           _) (𝒥               v)

lemma sum_heightWeight (n : ℕ) (hn : 1 ≤ n) :
    2 * (∑ a : AttachmentChoices n, heightWeight a) = n * (n + 1) * 𝔂             (n - 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have h1 : ∀ a : AttachmentChoices 1, heightWeight a = 1 := by
        intro a
        simp only [heightWeight, Fin.sum_univ_one]
        have : (0 : Fin 1) = ⟨0, by omega⟩ := rfl
        rw [this, depth_zero]
        norm_num
      simp [h1]
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      have hih := ih hm
      rw [← Equiv.sum_comp (snocEquiv (m + 1) hm).symm, 𝓋                    ]
      have hinner : ∀ a : AttachmentChoices (m + 1),
          ∑ q : Fin (m + 1), heightWeight ((snocEquiv (m + 1) hm).symm (a, q)) =
            (m + 3) * heightWeight a := by
        intro a
        have hstep : ∀ q : Fin (m + 1),
            heightWeight ((snocEquiv (m + 1) hm).symm (a, q)) =
              heightWeight a + 2 * 2 ^ depth a q := by
          intro q
          unfold heightWeight
          rw [Fin.sum_univ_castSucc]
          simp only [snocEquiv_symm_depth_castSucc, snocEquiv_symm_depth_last, pow_succ]
          ring
        simp_rw [hstep]
        rw [𝒶                     , 𝒬               , 𝒴               , 𝓂               ,
          ← 𝒱             ]
        change (m + 1) * heightWeight a + 2 * heightWeight a = (m + 3) * heightWeight a
        ring
      simp_rw [hinner, ← 𝒱             ]
      have hfac : (m + 1).factorial = (m + 1) * m.factorial := 𝓉                  m
      have hcalc : 2 * ((m + 3) * ∑ a : AttachmentChoices (m + 1), heightWeight a) =
          (m + 3) * (2 * ∑ a : AttachmentChoices (m + 1), heightWeight a) := by ring
      rw [hcalc, hih]
      simp only [𝓣                 ] at hih ⊢
      rw [hfac]
      ring

/-- Cleaner binomial step without division. -/
lemma nat_choose_polya_recurrence (a b : ℕ) :
    a * (a + b).choose b = (a + b) * (a + b - 1).choose b := by
  cases a with
  | zero =>
    cases b with
    | zero => simp
    | succ b' => simp
  | succ a' =>
    have hpos : 0 < b.factorial * (a' + 1).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    have h1 := 𝓊                                      (by omega : b ≤ a' + 1 + b)
    have h2 := 𝓊                                      (by omega : b ≤ a' + b)
    have hs1 : a' + 1 + b - b = a' + 1 := by omega
    have hs2 : a' + b - b = a' := by omega
    have hs3 : a' + 1 + b - 1 = a' + b := by omega
    rw [hs1] at h1
    rw [hs2] at h2
    rw [hs3]
    calc ((a' + 1) * (a' + 1 + b).choose b) * (b.factorial * (a' + 1).factorial)
        = (a' + 1) * ((a' + 1 + b).choose b * b.factorial * (a' + 1).factorial) := by ring
      _ = (a' + 1) * (a' + 1 + b).factorial := by rw [h1]
      _ = (a' + 1) * ((a' + b + 1) * (a' + b).factorial) := by
          have : a' + 1 + b = (a' + b) + 1 := by omega
          rw [this, 𝓉                 ]
      _ = (a' + 1 + b) * ((a' + 1) * (a' + b).factorial) := by ring
      _ = (a' + 1 + b) * ((a' + 1) * ((a' + b).choose b * b.factorial * a'.factorial)) := by rw [← h2]
      _ = ((a' + 1 + b) * (a' + b).choose b) * (b.factorial * ((a' + 1) * a'.factorial)) := by ring
      _ = ((a' + 1 + b) * (a' + b).choose b) * (b.factorial * (a' + 1).factorial) := by
          rw [← 𝓉                 ]

lemma nat_choose_polya_step (W r : ℕ) :
    W * (W + r).choose r = (W + r) * (W + r - 1).choose r :=
  nat_choose_polya_recurrence W r

lemma sum_fringe_choose (r : ℕ) (hr : 1 ≤ r) (n : ℕ) (hn : 1 ≤ n) (u : Fin n) :
    (u.val + r).choose r * (∑ a : AttachmentChoices n, ((fringe a u).card + r - 1).choose r) =
      (n - 1 + r).choose r * 𝔂             (n - 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hu : u = ⟨0, by omega⟩ := Fin.ext (by simp)
      subst hu
      have hcard : ∀ a : AttachmentChoices 1, (fringe a ⟨0, by omega⟩).card = 1 := by
        intro a; rw [fringe_zero]; simp
      have h1 : 1 + r - 1 = r := by omega
      simp only [hcard, h1, 𝔙              , 𝒬               , 𝒴               ,
        card_attachmentChoices, smul_eq_mul, mul_one, zero_add]
      norm_num
    | succ m =>
      have hm : 1 ≤ m + 1 := by omega
      refine Fin.lastCases ?_ ?_ u
      · rw [← Equiv.sum_comp (snocEquiv (m + 1) hm).symm, 𝓋                    ]
        simp only [snocEquiv_symm_fringe_card_last, Fin.val_last, 𝓣                 ]
        have h1 : (1 + r - 1).choose r = 1 := by
          have : 1 + r - 1 = r := by omega
          rw [this, 𝔙              ]
        simp only [h1, 𝒬               , 𝒴               , 𝓂               ,
          card_attachmentChoices, smul_eq_mul, mul_one, 𝓣                 ]
        rw [𝓉                 ]
        ring
      · intro u0
        rw [← Equiv.sum_comp (snocEquiv (m + 1) hm).symm, 𝓋                    ]
        have hinner : ∀ a : AttachmentChoices (m + 1),
            ∑ q : Fin (m + 1), ((fringe ((snocEquiv (m + 1) hm).symm (a, q)) u0.castSucc).card + r - 1).choose r =
              (m + 1 + r) * ((fringe a u0).card + r - 1).choose r := by
          intro a
          set W := (fringe a u0).card
          have hW : 1 ≤ W := fringe_card_pos a u0
          have hterm : ∀ q : Fin (m + 1),
              ((fringe ((snocEquiv (m + 1) hm).symm (a, q)) u0.castSucc).card + r - 1).choose r =
                if q ∈ fringe a u0 then (W + r).choose r else (W + r - 1).choose r := by
            intro q
            rw [snocEquiv_symm_fringe_card_castSucc]
            split_ifs
            · congr 1; omega
            · rfl
          simp_rw [hterm]
          rw [𝔬             , 𝒬               , 𝒬               , smul_eq_mul, smul_eq_mul]
          have hc1 : (𝒜.filter           fun q => q ∈ fringe a u0).card = W := by
            simp [W]
          have hc2 : (𝒜.filter           fun q => q ∉ fringe a u0).card = (m + 1) - W := by
            have htot := 𝕆                                      (s := 𝒜          )
              (p := fun q => q ∈ fringe a u0)
            rw [hc1, 𝒴               , 𝓂               ] at htot
            omega
          have hWle : W ≤ m + 1 := by
            simpa using 𝕃                   (fringe a u0)
          rw [hc1, hc2]
          have hstep := nat_choose_polya_step W r
          have hsub : (m + 1 - W) * (W + r - 1).choose r + W * (W + r - 1).choose r =
              (m + 1) * (W + r - 1).choose r := by
            rw [← add_mul, Nat.sub_add_cancel hWle]
          linarith
        simp_rw [hinner, ← 𝒱             ]
        have hih := ih hm u0
        simp only [Fin.val_castSucc, 𝓣                 ] at hih ⊢
        have hstep_bin : (m + 1) * (m + 1 + r).choose r = (m + 1 + r) * (m + r).choose r := by
          have h := nat_choose_polya_recurrence (m + 1) r
          have hs : m + 1 + r - 1 = m + r := by omega
          rw [hs] at h
          exact h
        calc (u0.val + r).choose r * ((m + 1 + r) * ∑ a : AttachmentChoices (m + 1),
                ((fringe a u0).card + r - 1).choose r)
            = (m + 1 + r) * ((u0.val + r).choose r * ∑ a : AttachmentChoices (m + 1),
                ((fringe a u0).card + r - 1).choose r) := by ring
          _ = (m + 1 + r) * ((m + r).choose r * m.factorial) := by rw [hih]
          _ = ((m + 1 + r) * (m + r).choose r) * m.factorial := by ring
          _ = ((m + 1) * (m + 1 + r).choose r) * m.factorial := by rw [← hstep_bin]
          _ = (m + 1 + r).choose r * ((m + 1) * m.factorial) := by ring
          _ = (m + 1 + r).choose r * (m + 1).factorial := by rw [← 𝓉                 ]

/-! ## Section 3: Subset Restriction and Conditioning Bijections -/

/-- The preimage index of a member v ∈ F under F.orderEmbOfFin rfl. -/
noncomputable def embIdx {n : ℕ} (F : Finset (Fin n)) (v : Fin n) (hv : v ∈ F) : Fin F.card :=
  Classical.choose ((𝓽                          F rfl ▸ hv : v ∈ 𝔤         (F.orderEmbOfFin rfl)))

lemma orderEmb_embIdx {n : ℕ} (F : Finset (Fin n)) {v : Fin n} (hv : v ∈ F) :
    F.orderEmbOfFin rfl (embIdx F v hv) = v :=
  Classical.choose_spec ((𝓽                          F rfl ▸ hv : v ∈ 𝔤         (F.orderEmbOfFin rfl)))

lemma embIdx_orderEmb {n : ℕ} (F : Finset (Fin n)) (j : Fin F.card) :
    embIdx F (F.orderEmbOfFin rfl j) (𝒷                        F rfl j) = j :=
  (F.orderEmbOfFin rfl).injective (orderEmb_embIdx F _)

lemma orderEmb_zero_eq_of_min {n : ℕ} (F : Finset (Fin n)) {u : Fin n}
    (hu : u ∈ F) (hmin : ∀ v ∈ F, u ≤ v) (hpos : 0 < F.card) :
    F.orderEmbOfFin rfl ⟨0, hpos⟩ = u := by
  apply le_antisymm
  · have h0 : (⟨0, hpos⟩ : Fin F.card) ≤ embIdx F u hu := by simp [Fin.le_def]
    calc F.orderEmbOfFin rfl ⟨0, hpos⟩ ≤ F.orderEmbOfFin rfl (embIdx F u hu) :=
          (F.orderEmbOfFin rfl).monotone h0
      _ = u := orderEmb_embIdx F hu
  · exact hmin _ (𝒷                        F rfl _)

/-- Downward-closedness of a nonempty subset F under parent in a. -/
def IsDownwardClosed {n : ℕ} (a : AttachmentChoices n) (F : Finset (Fin n)) : Prop :=
  ∀ hpos : 0 < F.card, ∀ v ∈ F, F.orderEmbOfFin rfl ⟨0, hpos⟩ < v → parent a v ∈ F

lemma fringe_isDownwardClosed {n : ℕ} (a : AttachmentChoices n) (u : Fin n) :
    IsDownwardClosed a (fringe a u) := by
  intro hpos v hv hlt
  have hmin : ∀ w ∈ fringe a u, u ≤ w := fun w hw => isAnc_le a u w ((mem_fringe a u w).mp hw)
  have h0 := orderEmb_zero_eq_of_min (fringe a u) (self_mem_fringe a u) hmin hpos
  rw [h0] at hlt
  have hne : u ≠ v := ne_of_lt hlt
  rw [mem_fringe] at hv ⊢
  exact (isAnc_step a hv hne).2

/-- Restrict an attachment tree a to a downward-closed subset F, relabeled in increasing order. -/
noncomputable def restrictTree {n : ℕ} (a : AttachmentChoices n) (F : Finset (Fin n))
    (hclosed : IsDownwardClosed a F) : AttachmentChoices F.card :=
  fun i =>
    have hpos : 0 < F.card := by have := i.isLt; omega
    have hi1 : i.val + 1 < F.card := by have := i.isLt; omega
    let e := F.orderEmbOfFin rfl
    let v := e ⟨i.val + 1, hi1⟩
    have hvF : v ∈ F := 𝒷                        F rfl _
    have hgt : e ⟨0, hpos⟩ < v := e.strictMono (show (⟨0, hpos⟩ : Fin F.card) < ⟨i.val + 1, hi1⟩ by simp [Fin.lt_def])
    have hvpos : 0 < v.val := by
      have : (e ⟨0, hpos⟩).val < v.val := hgt
      omega
    have hpF : parent a v ∈ F := hclosed hpos v hvF hgt
    let j := embIdx F (parent a v) hpF
    have hjlt : j.val < i.val + 1 := by
      have hej : e j < e ⟨i.val + 1, hi1⟩ := by
        rw [orderEmb_embIdx F hpF]
        exact parent_lt a v hvpos
      exact e.strictMono.lt_iff_lt.mp hej
    ⟨j.val, hjlt⟩

lemma restrictTree_parent {n : ℕ} (a : AttachmentChoices n) (F : Finset (Fin n))
    (hclosed : IsDownwardClosed a F) (j : Fin F.card) (hj : 0 < j.val) :
    F.orderEmbOfFin rfl (parent (restrictTree a F hclosed) j) =
      parent a (F.orderEmbOfFin rfl j) := by
  have heq : (⟨j.val - 1 + 1, by omega⟩ : Fin F.card) = j := Fin.ext (by simp; omega)
  have hpos : 0 < F.card := by omega
  have hgt : F.orderEmbOfFin rfl ⟨0, hpos⟩ < F.orderEmbOfFin rfl ⟨j.val - 1 + 1, by omega⟩ :=
    (F.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def])
  have hpF : parent a (F.orderEmbOfFin rfl ⟨j.val - 1 + 1, by omega⟩) ∈ F :=
    hclosed hpos _ (𝒷                        F rfl _) hgt
  have h1 : parent (restrictTree a F hclosed) j = embIdx F (parent a (F.orderEmbOfFin rfl ⟨j.val - 1 + 1, by omega⟩)) hpF := by
    apply Fin.ext
    simp only [parent, dif_pos hj, restrictTree]
  rw [h1, orderEmb_embIdx, heq]

lemma restrictTree_isAnc {n : ℕ} (a : AttachmentChoices n) (F : Finset (Fin n))
    (hclosed : IsDownwardClosed a F) (j1 j2 : Fin F.card) :
    isAnc (restrictTree a F hclosed) j1 j2 =
      isAnc a (F.orderEmbOfFin rfl j1) (F.orderEmbOfFin rfl j2) := by
  induction hk : j2.val using 𝒪                       generalizing j2 with
  | _ k ih =>
    by_cases heq : j1 = j2
    · subst heq; simp [isAnc_refl]
    · have hne : F.orderEmbOfFin rfl j1 ≠ F.orderEmbOfFin rfl j2 :=
        fun h => heq ((F.orderEmbOfFin rfl).injective h)
      rw [isAnc_of_ne _ heq, isAnc_of_ne _ hne]
      by_cases hj2 : 0 < j2.val
      · have hpos : 0 < (F.orderEmbOfFin rfl j2).val := by
          have h0 : 0 < F.card := by omega
          have hlt : F.orderEmbOfFin rfl ⟨0, h0⟩ < F.orderEmbOfFin rfl j2 :=
            (F.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def, hj2])
          have : (F.orderEmbOfFin rfl ⟨0, h0⟩).val < (F.orderEmbOfFin rfl j2).val := hlt
          omega
        rw [dif_pos hj2, dif_pos hpos, ← restrictTree_parent a F hclosed j2 hj2]
        have hlt := parent_lt (restrictTree a F hclosed) j2 hj2
        exact ih (parent (restrictTree a F hclosed) j2).val (by omega) _ rfl
      · rw [dif_neg hj2]
        have hj20 : j2 = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
        have hgt : F.orderEmbOfFin rfl j2 < F.orderEmbOfFin rfl j1 :=
          (F.orderEmbOfFin rfl).strictMono (by
            rw [Fin.lt_def, hj20]; simp; by_contra h; exact heq (Fin.ext (by rw [hj20]; simp; omega)))
        symm
        by_cases hpos : 0 < (F.orderEmbOfFin rfl j2).val
        · rw [dif_pos hpos]
          cases h : isAnc a (F.orderEmbOfFin rfl j1) (parent a (F.orderEmbOfFin rfl j2))
          · rfl
          · exfalso
            have h1 := isAnc_le a _ _ h
            have h2 := parent_lt a (F.orderEmbOfFin rfl j2) hpos
            have h3 : (F.orderEmbOfFin rfl j2).val < (F.orderEmbOfFin rfl j1).val := hgt
            omega
        · rw [dif_neg hpos]

lemma restrictTree_adjacent {n : ℕ} (a : AttachmentChoices n) (F : Finset (Fin n))
    (hclosed : IsDownwardClosed a F) (j1 j2 : Fin F.card) :
    Adjacent (restrictTree a F hclosed) j1 j2 ↔
      Adjacent a (F.orderEmbOfFin rfl j1) (F.orderEmbOfFin rfl j2) := by
  simp only [adjacent_iff_parent]
  have aux : ∀ x y : Fin F.card,
      (0 < x.val ∧ parent (restrictTree a F hclosed) x = y) ↔
        (0 < (F.orderEmbOfFin rfl x).val ∧ parent a (F.orderEmbOfFin rfl x) = F.orderEmbOfFin rfl y) := by
    intro x y
    constructor
    · rintro ⟨hx, rfl⟩
      have h0 : 0 < F.card := by omega
      have hgt : F.orderEmbOfFin rfl ⟨0, h0⟩ < F.orderEmbOfFin rfl x :=
        (F.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def, hx])
      have hxpos : 0 < (F.orderEmbOfFin rfl x).val := by
        have : (F.orderEmbOfFin rfl ⟨0, h0⟩).val < (F.orderEmbOfFin rfl x).val := hgt
        omega
      exact ⟨hxpos, (restrictTree_parent a F hclosed x hx).symm⟩
    · rintro ⟨hxpos, hp⟩
      have hx : 0 < x.val := by
        by_contra h
        have hx0 : x = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
        have hle : F.orderEmbOfFin rfl x ≤ F.orderEmbOfFin rfl y :=
          (F.orderEmbOfFin rfl).monotone (by rw [hx0]; simp [Fin.le_def])
        have hlt := parent_lt a (F.orderEmbOfFin rfl x) hxpos
        rw [hp] at hlt
        have : (F.orderEmbOfFin rfl x).val ≤ (F.orderEmbOfFin rfl y).val := hle
        omega
      refine ⟨hx, (F.orderEmbOfFin rfl).injective ?_⟩
      rw [restrictTree_parent a F hclosed x hx, hp]
  rw [aux j1 j2, aux j2 j1]

/-- Canonical fringe tree of a at vertex u. -/
noncomputable def fringeTree {n : ℕ} (a : AttachmentChoices n) (u : Fin n) :
    AttachmentChoices (fringe a u).card :=
  restrictTree a (fringe a u) (fringe_isDownwardClosed a u)

/-- Characterization of when a has fringe a u = F. -/
lemma fringe_eq_iff {n : ℕ} (a : AttachmentChoices n) (u : Fin n) (F : Finset (Fin n))
    (hu : u ∈ F) (hmin : ∀ v ∈ F, u ≤ v) :
    fringe a u = F ↔
      (∀ v ∈ F, u < v → parent a v ∈ F) ∧
      (∀ v, v ∉ F → 0 < v.val → parent a v ∉ F) := by
  constructor
  · rintro rfl
    refine ⟨?_, ?_⟩
    · intro v hv hlt
      rw [mem_fringe] at hv ⊢
      exact (isAnc_step a hv (ne_of_lt hlt)).2
    · intro v hv hvpos hp
      apply hv
      rw [mem_fringe] at hp ⊢
      exact isAnc_parent_of_isAnc a hvpos hp
  · rintro ⟨hin, hout⟩
    ext v
    rw [mem_fringe]
    induction hk : v.val using 𝒪                       generalizing v with
    | _ k ih =>
      by_cases huv : u = v
      · subst huv; simp [isAnc_refl, hu]
      · rw [isAnc_of_ne a huv]
        by_cases hvpos : 0 < v.val
        · rw [dif_pos hvpos]
          have hlt := parent_lt a v hvpos
          rw [ih (parent a v).val (by omega) (parent a v) rfl]
          constructor
          · intro hp
            by_contra hvnot
            exact hout v hvnot hvpos hp
          · intro hvF
            have hule : u ≤ v := hmin v hvF
            exact hin v hvF (lt_of_le_of_ne hule huv)
        · rw [dif_neg hvpos]
          simp only [𝔑                 , false_iff]
          intro hvF
          have hule : u ≤ v := hmin v hvF
          have hv0 : v.val = 0 := by omega
          have hu0 : u.val = 0 := by have : u.val ≤ v.val := hule; omega
          exact huv (Fin.ext (by omega))

/-- Outside attachment choices for vertices not in F.erase u (i.e. v = u or v ∉ F). -/
abbrev OutsideChoices (n : ℕ) (u : Fin n) (F : Finset (Fin n)) :=
  (i : {i : Fin (n - 1) // (⟨i.val + 1, by omega⟩ : Fin n) ∉ F.erase u}) →
    {w : Fin (i.val.val + 1) // (⟨w.val, by have := w.isLt; omega⟩ : Fin n) ∉ F}

/-- Helper: reconstruct attachment choice inside a downward-closed subset F from a smaller tree t. -/
noncomputable def liftChoice {n : ℕ} (F : Finset (Fin n)) (u : Fin n)
    (hu : u ∈ F) (hmin : ∀ w ∈ F, u ≤ w) (t : AttachmentChoices F.card)
    (i : Fin (n - 1)) (hv : (⟨i.val + 1, by omega⟩ : Fin n) ∈ F.erase u) :
    Fin (i.val + 1) :=
  let v : Fin n := ⟨i.val + 1, by omega⟩
  have hvF : v ∈ F := 𝒲                       hv
  have hvne : v ≠ u := (𝒯.mp                hv).1
  have hpos : 0 < F.card := 𝓙.mpr               ⟨u, hu⟩
  let e := F.orderEmbOfFin rfl
  let j := embIdx F v hvF
  have hjpos : 0 < j.val := by
    by_contra h0
    have hj0 : j = ⟨0, hpos⟩ := Fin.ext (by simp; omega)
    have hev : e j = v := orderEmb_embIdx F hvF
    rw [hj0, orderEmb_zero_eq_of_min F hu hmin hpos] at hev
    exact hvne hev.symm
  let k : Fin (j.val - 1 + 1) := t ⟨j.val - 1, by omega⟩
  have hklt : (⟨k.val, by have := k.isLt; omega⟩ : Fin F.card) < j := by
    simp only [Fin.lt_def]; have := k.isLt; omega
  have heltv : e ⟨k.val, by have := k.isLt; omega⟩ < v := by
    calc e ⟨k.val, by have := k.isLt; omega⟩ < e j := e.strictMono hklt
      _ = v := orderEmb_embIdx F hvF
  ⟨(e ⟨k.val, by have := k.isLt; omega⟩).val, heltv⟩

lemma liftChoice_mem {n : ℕ} (F : Finset (Fin n)) (u : Fin n)
    (hu : u ∈ F) (hmin : ∀ w ∈ F, u ≤ w) (t : AttachmentChoices F.card)
    (i : Fin (n - 1)) (hv : (⟨i.val + 1, by omega⟩ : Fin n) ∈ F.erase u) :
    (⟨(liftChoice F u hu hmin t i hv).val, by have := (liftChoice F u hu hmin t i hv).isLt; omega⟩ : Fin n) ∈ F := by
  simp only [liftChoice]
  exact 𝒷                        F rfl _

lemma liftChoice_restrictTree {n : ℕ} (a : AttachmentChoices n) (F : Finset (Fin n)) (u : Fin n)
    (hu : u ∈ F) (hmin : ∀ w ∈ F, u ≤ w) (hclosed : IsDownwardClosed a F)
    (i : Fin (n - 1)) (hv : (⟨i.val + 1, by omega⟩ : Fin n) ∈ F.erase u) :
    liftChoice F u hu hmin (restrictTree a F hclosed) i hv = a i := by
  apply Fin.ext
  let v : Fin n := ⟨i.val + 1, by omega⟩
  have hvF : v ∈ F := 𝒲                       hv
  have hvne : v ≠ u := (𝒯.mp                hv).1
  have hpos : 0 < F.card := 𝓙.mpr               ⟨u, hu⟩
  have hjpos : 0 < (embIdx F v hvF).val := by
    by_contra h0
    have hj0 : embIdx F v hvF = ⟨0, hpos⟩ := Fin.ext (by simp; omega)
    have hev : F.orderEmbOfFin rfl (embIdx F v hvF) = v := orderEmb_embIdx F hvF
    rw [hj0, orderEmb_zero_eq_of_min F hu hmin hpos] at hev
    exact hvne hev.symm
  have h1 : (⟨(embIdx F v hvF).val - 1 + 1, by omega⟩ : Fin F.card) = embIdx F v hvF :=
    Fin.ext (by simp; omega)
  have hgt : F.orderEmbOfFin rfl ⟨0, hpos⟩ < F.orderEmbOfFin rfl ⟨(embIdx F v hvF).val - 1 + 1, by omega⟩ :=
    (F.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def])
  have hpF : parent a (F.orderEmbOfFin rfl ⟨(embIdx F v hvF).val - 1 + 1, by omega⟩) ∈ F :=
    hclosed hpos _ (𝒷                        F rfl _) hgt
  have hfin : (⟨(restrictTree a F hclosed ⟨(embIdx F v hvF).val - 1, by omega⟩).val,
      by have := (restrictTree a F hclosed ⟨(embIdx F v hvF).val - 1, by omega⟩).isLt; omega⟩ : Fin F.card) =
      embIdx F (parent a (F.orderEmbOfFin rfl ⟨(embIdx F v hvF).val - 1 + 1, by omega⟩)) hpF := by
    apply Fin.ext; simp only [restrictTree]
  simp only [liftChoice]
  rw [hfin, orderEmb_embIdx, h1, orderEmb_embIdx]
  have hvpos : 0 < v.val := by simp [v]
  simp only [parent, dif_pos hvpos]
  have hidx : (⟨v.val - 1, by omega⟩ : Fin (n - 1)) = i := Fin.ext (by simp [v])
  exact attachmentChoices_val_congr a hidx

lemma restrictTree_of_liftChoice {n : ℕ} (a : AttachmentChoices n) (F : Finset (Fin n)) (u : Fin n)
    (hu : u ∈ F) (hmin : ∀ w ∈ F, u ≤ w) (t : AttachmentChoices F.card)
    (hclosed : IsDownwardClosed a F)
    (hmatch : ∀ (i : Fin (n - 1)) (hv : (⟨i.val + 1, by omega⟩ : Fin n) ∈ F.erase u),
      a i = liftChoice F u hu hmin t i hv) :
    restrictTree a F hclosed = t := by
  funext j
  apply Fin.ext
  have hpos : 0 < F.card := 𝓙.mpr               ⟨u, hu⟩
  let v := F.orderEmbOfFin rfl ⟨j.val + 1, by omega⟩
  have hvF : v ∈ F := 𝒷                        F rfl _
  have hgt : u < v := by
    rw [← orderEmb_zero_eq_of_min F hu hmin hpos]
    exact (F.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def])
  have hvpos : 0 < v.val := by have : u.val < v.val := hgt; omega
  have hveq : (⟨v.val - 1 + 1, by omega⟩ : Fin n) = v := Fin.ext (by simp; omega)
  have hvErase : (⟨(v.val - 1) + 1, by omega⟩ : Fin n) ∈ F.erase u := by
    rw [hveq]
    exact 𝒯.mpr                ⟨ne_of_gt hgt, hvF⟩
  have hp : parent a v = F.orderEmbOfFin rfl ⟨(t j).val, by have := (t j).isLt; omega⟩ := by
    apply Fin.ext
    simp only [parent, dif_pos hvpos]
    rw [hmatch ⟨v.val - 1, by omega⟩ hvErase]
    simp only [liftChoice]
    have hemb : embIdx F (⟨v.val - 1 + 1, by omega⟩ : Fin n) (𝒲                       hvErase) =
        ⟨j.val + 1, by omega⟩ := by
      apply (F.orderEmbOfFin rfl).injective
      rw [orderEmb_embIdx, hveq]
    have hjlt_card : (embIdx F (⟨v.val - 1 + 1, by omega⟩ : Fin n)
        (𝒲                       hvErase)).val - 1 < F.card - 1 := by
      rw [hemb]; simp
    have hidx : (⟨(embIdx F (⟨v.val - 1 + 1, by omega⟩ : Fin n)
        (𝒲                       hvErase)).val - 1, hjlt_card⟩ : Fin (F.card - 1)) = j := by
      apply Fin.ext; simp [hemb]
    have htval : (t ⟨(embIdx F (⟨v.val - 1 + 1, by omega⟩ : Fin n)
        (𝒲                       hvErase)).val - 1, hjlt_card⟩).val = (t j).val :=
      attachmentChoices_val_congr t hidx
    exact congrArg (fun x => (F.orderEmbOfFin rfl x).val) (Fin.ext htval)
  have hgt' : F.orderEmbOfFin rfl ⟨0, hpos⟩ < v := by
    rw [orderEmb_zero_eq_of_min F hu hmin hpos]; exact hgt
  have hpF : parent a v ∈ F := hclosed hpos v hvF hgt'
  have hembp : embIdx F (parent a v) hpF = ⟨(t j).val, by have := (t j).isLt; omega⟩ := by
    apply (F.orderEmbOfFin rfl).injective
    rw [orderEmb_embIdx, hp]
  simp only [restrictTree]
  exact congrArg Fin.val hembp

/-- Bijection between {a | fringe a u = F} and AttachmentChoices F.card × OutsideChoices n u F. -/
noncomputable def fringeFiberEquiv {n : ℕ} (u : Fin n) (F : Finset (Fin n))
    (hu : u ∈ F) (hmin : ∀ v ∈ F, u ≤ v) :
    {a : AttachmentChoices n // fringe a u = F} ≃
      AttachmentChoices F.card × OutsideChoices n u F where
  toFun := fun ⟨a, ha⟩ =>
    let hclosed : IsDownwardClosed a F := by
      intro hpos v hv hlt
      rw [orderEmb_zero_eq_of_min F hu hmin hpos] at hlt
      exact ((fringe_eq_iff a u F hu hmin).mp ha).1 v hv hlt
    (restrictTree a F hclosed,
     fun ⟨i, hi⟩ =>
       ⟨a i, by
         let v : Fin n := ⟨i.val + 1, by omega⟩
         have hvpos : 0 < v.val := by simp [v]
         have hpeq : parent a v = ⟨(a i).val, by have := (a i).isLt; omega⟩ := by
           apply Fin.ext
           simp only [parent, dif_pos hvpos]
           have hidx : (⟨v.val - 1, by omega⟩ : Fin (n - 1)) = i := Fin.ext (by simp [v])
           exact attachmentChoices_val_congr a hidx
         by_cases hvu : v = u
         · intro hmem
           have hle : u.val ≤ (a i).val := hmin _ hmem
           have hlt : (a i).val < i.val + 1 := (a i).isLt
           have hvval : i.val + 1 = u.val := congrArg Fin.val hvu
           omega
         · have hvnot : v ∉ F := fun hF => hi (𝒯.mpr                ⟨hvu, hF⟩)
           have hout := ((fringe_eq_iff a u F hu hmin).mp ha).2 v hvnot hvpos
           rwa [hpeq] at hout⟩)
  invFun := fun ⟨t, o⟩ =>
    let a : AttachmentChoices n := fun i =>
      if hv : (⟨i.val + 1, by omega⟩ : Fin n) ∈ F.erase u then
        liftChoice F u hu hmin t i hv
      else (o ⟨i, hv⟩).val
    ⟨a, by
      rw [fringe_eq_iff a u F hu hmin]
      refine ⟨?_, ?_⟩
      · intro v hv hlt
        have hvpos : 0 < v.val := by have : u.val < v.val := hlt; omega
        have hvErase : (⟨v.val - 1 + 1, by omega⟩ : Fin n) ∈ F.erase u := by
          have hveq : (⟨v.val - 1 + 1, by omega⟩ : Fin n) = v := Fin.ext (by simp; omega)
          rw [hveq]; exact 𝒯.mpr                ⟨ne_of_gt hlt, hv⟩
        simp only [parent, dif_pos hvpos, a, dif_pos hvErase]
        exact liftChoice_mem F u hu hmin t ⟨v.val - 1, by omega⟩ hvErase
      · intro v hv hvpos
        have hvErase : (⟨v.val - 1 + 1, by omega⟩ : Fin n) ∉ F.erase u := by
          have hveq : (⟨v.val - 1 + 1, by omega⟩ : Fin n) = v := Fin.ext (by simp; omega)
          rw [hveq]; intro h; exact hv (𝒲                       h)
        simp only [parent, dif_pos hvpos, a, dif_neg hvErase]
        exact (o ⟨⟨v.val - 1, by omega⟩, hvErase⟩).property⟩
  left_inv := by
    rintro ⟨a, ha⟩
    apply Subtype.ext
    funext i
    by_cases hv : (⟨i.val + 1, by omega⟩ : Fin n) ∈ F.erase u
    · simp only [dif_pos hv]
      exact liftChoice_restrictTree a F u hu hmin _ i hv
    · simp only [dif_neg hv]
  right_inv := by
    rintro ⟨t, o⟩
    apply Prod.ext
    · dsimp only
      apply restrictTree_of_liftChoice _ F u hu hmin t
      intro i hv; simp only [dif_pos hv]
    · funext ⟨i, hi⟩
      apply Subtype.ext
      simp only [dif_neg hi]

/-- Marginal uniformity of fringeTree a u conditioned on fringe a u = F. -/
lemma sum_fringe_fiber {n : ℕ} (u : Fin n) (F : Finset (Fin n))
    (hu : u ∈ F) (hmin : ∀ v ∈ F, u ≤ v)
    (g : ∀ k : ℕ, AttachmentChoices k → ℝ) :
    ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => fringe a u = F),
        g (fringe a u).card (fringeTree a u) =
      (𝓀            (OutsideChoices n u F) : ℝ) *
        ∑ t : AttachmentChoices F.card, g F.card t := by
  have h1 : ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => fringe a u = F),
      g (fringe a u).card (fringeTree a u) =
      ∑ a : {a : AttachmentChoices n // fringe a u = F},
        g F.card (fringeFiberEquiv u F hu hmin a).1 := by
    rw [𝓰                  (p := fun a : AttachmentChoices n => fringe a u = F)
      (𝒜.filter           (fun a : AttachmentChoices n => fringe a u = F))
      (fun _ => by simp)]
    refine 𝒦                rfl fun ⟨a, ha⟩ _ => ?_
    subst ha
    rfl
  rw [h1, 𝓴                 (fringeFiberEquiv u F hu hmin) _ (fun p => g F.card p.1) (fun _ => rfl)]
  rw [𝓋                    ]
  dsimp only
  simp only [𝒬               , 𝒴               , nsmul_eq_mul]
  rw [← 𝒱             ]

lemma card_fringe_fiber {n : ℕ} (u : Fin n) (F : Finset (Fin n))
    (hu : u ∈ F) (hmin : ∀ v ∈ F, u ≤ v) :
    (𝒜.filter           (fun a : AttachmentChoices n => fringe a u = F)).card =
      (F.card - 1).factorial * 𝓀            (OutsideChoices n u F) := by
  have h1 : (𝒜.filter           (fun a : AttachmentChoices n => fringe a u = F)).card =
      𝓀            {a : AttachmentChoices n // fringe a u = F} := by
    rw [𝓪                   ]
  rw [h1, 𝓮                  (fringeFiberEquiv u F hu hmin), 𝓵                , card_attachmentChoices]

/-- Complement of fringe a 1 is downward closed when n ≥ 2. -/
lemma compl_fringe_one_isDownwardClosed {n : ℕ} (hn : 1 < n) (a : AttachmentChoices n) :
    IsDownwardClosed a (𝒜           \ fringe a ⟨1, hn⟩) := by
  intro hpos v hv hlt
  have h0not : (⟨0, by omega⟩ : Fin n) ∉ fringe a ⟨1, hn⟩ := by
    intro hmem
    have hle := isAnc_le a ⟨1, hn⟩ ⟨0, by omega⟩ ((mem_fringe a _ _).mp hmem)
    exact absurd hle (by simp)
  have h0mem : (⟨0, by omega⟩ : Fin n) ∈ 𝒜           \ fringe a ⟨1, hn⟩ :=
    𝒵.mpr                ⟨𝒥               _, h0not⟩
  have hmin : ∀ w ∈ 𝒜           \ fringe a ⟨1, hn⟩, (⟨0, by omega⟩ : Fin n) ≤ w :=
    fun w _ => by simp [Fin.le_def]
  rw [orderEmb_zero_eq_of_min _ h0mem hmin hpos] at hlt
  have hvpos : 0 < v.val := hlt
  have hvnot : v ∉ fringe a ⟨1, hn⟩ := (𝒵.mp                hv).2
  refine 𝒵.mpr                ⟨𝒥               _, ?_⟩
  have h1min : ∀ w ∈ fringe a ⟨1, hn⟩, (⟨1, hn⟩ : Fin n) ≤ w :=
    fun w hw => isAnc_le a _ _ ((mem_fringe a _ _).mp hw)
  exact ((fringe_eq_iff a ⟨1, hn⟩ (fringe a ⟨1, hn⟩) (self_mem_fringe a _) h1min).mp rfl).2 v hvnot hvpos

/-- The complement tree after peeling branch 1 (for n ≥ 2). -/
noncomputable def compTreeOne {n : ℕ} (hn : 1 < n) (a : AttachmentChoices n) :
    AttachmentChoices (𝒜           \ fringe a ⟨1, hn⟩).card :=
  restrictTree a (𝒜           \ fringe a ⟨1, hn⟩) (compl_fringe_one_isDownwardClosed hn a)

/-- Branch-1 peeling bijection: {a | fringe a 1 = F} ≃ AttachmentChoices F.card × AttachmentChoices (univ \ F).card. -/
noncomputable def branchOneFiberEquiv {n : ℕ} (hn : 1 < n) (F : Finset (Fin n))
    (h0 : (⟨0, by omega⟩ : Fin n) ∉ F) (h1 : (⟨1, hn⟩ : Fin n) ∈ F) :
    {a : AttachmentChoices n // fringe a ⟨1, hn⟩ = F} ≃
      AttachmentChoices F.card × AttachmentChoices (𝒜           \ F).card where
  toFun := fun ⟨a, ha⟩ =>
    have hmin1 : ∀ v ∈ F, (⟨1, hn⟩ : Fin n) ≤ v := by
      intro v hv
      by_contra hlt
      have hv0 : v = ⟨0, by omega⟩ := Fin.ext (by simp [Fin.le_def] at hlt; omega)
      exact h0 (hv0 ▸ hv)
    have hclosed1 : IsDownwardClosed a F := by
      intro hpos v hv hlt
      rw [orderEmb_zero_eq_of_min F h1 hmin1 hpos] at hlt
      exact ((fringe_eq_iff a ⟨1, hn⟩ F h1 hmin1).mp ha).1 v hv hlt
    have hclosed0 : IsDownwardClosed a (𝒜           \ F) := by
      rw [← ha]; exact compl_fringe_one_isDownwardClosed hn a
    (restrictTree a F hclosed1, restrictTree a (𝒜           \ F) hclosed0)
  invFun := fun ⟨t1, t2⟩ =>
    have hmin1 : ∀ v ∈ F, (⟨1, hn⟩ : Fin n) ≤ v := by
      intro v hv
      by_contra hlt
      have hv0 : v = ⟨0, by omega⟩ := Fin.ext (by simp [Fin.le_def] at hlt; omega)
      exact h0 (hv0 ▸ hv)
    have h0mem : (⟨0, by omega⟩ : Fin n) ∈ 𝒜           \ F :=
      𝒵.mpr                ⟨𝒥               _, h0⟩
    have hmin0 : ∀ v ∈ 𝒜           \ F, (⟨0, by omega⟩ : Fin n) ≤ v :=
      fun v _ => by simp [Fin.le_def]
    let a : AttachmentChoices n := fun i =>
      if h1e : (⟨i.val + 1, by omega⟩ : Fin n) ∈ F.erase ⟨1, hn⟩ then
        liftChoice F ⟨1, hn⟩ h1 hmin1 t1 i h1e
      else if h0e : (⟨i.val + 1, by omega⟩ : Fin n) ∈ (𝒜           \ F).erase ⟨0, by omega⟩ then
        liftChoice (𝒜           \ F) ⟨0, by omega⟩ h0mem hmin0 t2 i h0e
      else ⟨0, by omega⟩
    ⟨a, by
      rw [fringe_eq_iff a ⟨1, hn⟩ F h1 hmin1]
      refine ⟨?_, ?_⟩
      · intro v hv hlt
        have hvpos : 0 < v.val := by have : 1 < v.val := hlt; omega
        have hv1 : (⟨v.val - 1 + 1, by omega⟩ : Fin n) ∈ F.erase ⟨1, hn⟩ := by
          have hveq : (⟨v.val - 1 + 1, by omega⟩ : Fin n) = v := Fin.ext (by simp; omega)
          rw [hveq]; exact 𝒯.mpr                ⟨ne_of_gt hlt, hv⟩
        simp only [parent, dif_pos hvpos, a, dif_pos hv1]
        exact liftChoice_mem F ⟨1, hn⟩ h1 hmin1 t1 ⟨v.val - 1, by omega⟩ hv1
      · intro v hv hvpos
        have hveq : (⟨v.val - 1 + 1, by omega⟩ : Fin n) = v := Fin.ext (by simp; omega)
        have hv1 : (⟨v.val - 1 + 1, by omega⟩ : Fin n) ∉ F.erase ⟨1, hn⟩ := by
          rw [hveq]; intro h; exact hv (𝒲                       h)
        have hv0 : (⟨v.val - 1 + 1, by omega⟩ : Fin n) ∈ (𝒜           \ F).erase ⟨0, by omega⟩ := by
          rw [hveq]
          refine 𝒯.mpr                ⟨?_, 𝒵.mpr                ⟨𝒥               _, hv⟩⟩
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp only [parent, dif_pos hvpos, a, dif_neg hv1, dif_pos hv0]
        exact (𝒵.mp                (liftChoice_mem (𝒜           \ F) ⟨0, by omega⟩ h0mem hmin0 t2
          ⟨v.val - 1, by omega⟩ hv0)).2⟩
  left_inv := by
    rintro ⟨a, ha⟩
    apply Subtype.ext
    funext i
    by_cases h1e : (⟨i.val + 1, by omega⟩ : Fin n) ∈ F.erase ⟨1, hn⟩
    · simp only [dif_pos h1e]
      exact liftChoice_restrictTree a F ⟨1, hn⟩ h1 _ _ i h1e
    · by_cases h0e : (⟨i.val + 1, by omega⟩ : Fin n) ∈ (𝒜           \ F).erase ⟨0, by omega⟩
      · simp only [dif_neg h1e, dif_pos h0e]
        exact liftChoice_restrictTree a (𝒜           \ F) ⟨0, by omega⟩ _ _ _ i h0e
      · simp only [dif_neg h1e, dif_neg h0e]
        have hv1 : (⟨i.val + 1, by omega⟩ : Fin n) = ⟨1, hn⟩ := by
          by_cases hvF : (⟨i.val + 1, by omega⟩ : Fin n) ∈ F
          · by_contra hne; exact h1e (𝒯.mpr                ⟨hne, hvF⟩)
          · exfalso; apply h0e
            refine 𝒯.mpr                ⟨?_, 𝒵.mpr                ⟨𝒥               _, hvF⟩⟩
            intro h; have := congrArg Fin.val h; simp at this
        have hi0 : i.val = 0 := by have := congrArg Fin.val hv1; simp at this; omega
        apply Fin.ext; simp; have := (a i).isLt; omega
  right_inv := by
    rintro ⟨t1, t2⟩
    apply Prod.ext
    · dsimp only
      have hmin1 : ∀ v ∈ F, (⟨1, hn⟩ : Fin n) ≤ v := by
        intro v hv
        by_contra hlt
        have hv0 : v = ⟨0, by omega⟩ := Fin.ext (by simp [Fin.le_def] at hlt; omega)
        exact h0 (hv0 ▸ hv)
      apply restrictTree_of_liftChoice _ F ⟨1, hn⟩ h1 hmin1 t1
      intro i hv; simp only [dif_pos hv]
    · dsimp only
      apply restrictTree_of_liftChoice _ (𝒜           \ F) ⟨0, by omega⟩
        (𝒵.mpr                ⟨𝒥               _, h0⟩) (fun v _ => by simp [Fin.le_def]) t2
      intro i hv
      have hvnot : (⟨i.val + 1, by omega⟩ : Fin n) ∉ F.erase ⟨1, hn⟩ := by
        intro h1e
        have hF := 𝒲                       h1e
        have hnotF := (𝒵.mp                (𝒲                       hv)).2
        exact hnotF hF
      simp only [dif_neg hvnot, dif_pos hv]

/-- Cardinality of {F : Finset (Fin n) | 0 ∉ F ∧ 1 ∈ F ∧ F.card = k} = (n - 2).choose (k - 1). -/
lemma card_branchOne_subsets {n : ℕ} (hn : 1 < n) (k : ℕ) (hk1 : 1 ≤ k) :
    (𝒜.filter           (fun F : Finset (Fin n) =>
        (⟨0, by omega⟩ : Fin n) ∉ F ∧ (⟨1, hn⟩ : Fin n) ∈ F ∧ F.card = k)).card =
      (n - 2).choose (k - 1) := by
  let S : Finset (Fin n) := (𝒜.erase           ⟨0, by omega⟩).erase ⟨1, hn⟩
  have hScard : S.card = n - 2 := by
    have h1mem : (⟨1, hn⟩ : Fin n) ∈ 𝒜.erase           ⟨0, by omega⟩ := by
      refine 𝒯.mpr                ⟨?_, 𝒥               _⟩
      intro h; have := congrArg Fin.val h; simp at this
    rw [𝓓                        h1mem, 𝓓                        (𝒥               _),
      𝒴               , 𝓂               ]
    omega
  have hbij : (𝒜.filter           (fun F : Finset (Fin n) =>
      (⟨0, by omega⟩ : Fin n) ∉ F ∧ (⟨1, hn⟩ : Fin n) ∈ F ∧ F.card = k)).card =
      (S.powersetCard (k - 1)).card := by
    refine 𝔓               (fun F _ => F.erase ⟨1, hn⟩) ?_ ?_ ?_
    · intro F hF
      simp only [𝒞                , 𝒥              , true_and] at hF
      rcases hF with ⟨h0, h1, hcard⟩
      rw [𝓿                      ]
      refine ⟨?_, by rw [𝓓                        h1, hcard]⟩
      intro x hx
      rw [𝒯               ] at hx
      refine 𝒯.mpr                ⟨hx.1, 𝒯.mpr                ⟨?_, 𝒥               _⟩⟩
      intro hx0; exact h0 (hx0 ▸ hx.2)
    · intro F1 hF1 F2 hF2 heq
      simp only [𝒞                , 𝒥              , true_and] at hF1 hF2
      rw [← 𝔉                   hF1.2.1, ← 𝔉                   hF2.2.1, heq]
    · intro T hT
      rw [𝓿                      ] at hT
      refine ⟨insert ⟨1, hn⟩ T, ?_, ?_⟩
      · simp only [𝒞                , 𝒥              , true_and]
        have h0T : (⟨0, by omega⟩ : Fin n) ∉ T := fun h => by
          have := hT.1 h
          simp [S] at this
        have h1T : (⟨1, hn⟩ : Fin n) ∉ T := fun h => by
          have := hT.1 h
          simp [S] at this
        refine ⟨?_, 𝔷                      _ _, ?_⟩
        · simp only [𝔸                , not_or]
          exact ⟨fun h => by have := congrArg Fin.val h; simp at this, h0T⟩
        · rw [𝕄                            h1T, hT.2]; omega
      · have h1T : (⟨1, hn⟩ : Fin n) ∉ T := fun h => by
          have := hT.1 h
          simp [S] at this
        exact 𝔹                   h1T
  rw [hbij, 𝕁                       , hScard]

/-- Exact distribution of (fringe a 1).card: uniform on {1, ..., n - 1}. -/
lemma card_fringe_one_eq {n : ℕ} (hn : 1 < n) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (𝒜.filter           (fun a : AttachmentChoices n => (fringe a ⟨1, hn⟩).card = k)).card =
      (n - 2).factorial := by
  let Fs := 𝒜.filter           (fun F : Finset (Fin n) =>
    (⟨0, by omega⟩ : Fin n) ∉ F ∧ (⟨1, hn⟩ : Fin n) ∈ F ∧ F.card = k)
  have hpart : 𝒜.filter           (fun a : AttachmentChoices n => (fringe a ⟨1, hn⟩).card = k) =
      Fs.biUnion (fun F => 𝒜.filter           (fun a : AttachmentChoices n => fringe a ⟨1, hn⟩ = F)) := by
    ext a
    simp only [𝒞                , 𝒥              , true_and, 𝓁                 , Fs]
    constructor
    · intro hcard
      refine ⟨fringe a ⟨1, hn⟩, ⟨?_, self_mem_fringe a _, hcard⟩, rfl⟩
      intro h0
      have hle := isAnc_le a ⟨1, hn⟩ ⟨0, by omega⟩ ((mem_fringe a _ _).mp h0)
      exact absurd hle (by simp)
    · rintro ⟨F, ⟨_, _, hcard⟩, rfl⟩; exact hcard
  rw [hpart, 𝓛                  ]
  · have hterm : ∀ F ∈ Fs,
        (𝒜.filter           (fun a : AttachmentChoices n => fringe a ⟨1, hn⟩ = F)).card =
          (k - 1).factorial * (n - k - 1).factorial := by
      intro F hF
      simp only [Fs, 𝒞                , 𝒥              , true_and] at hF
      rcases hF with ⟨h0, h1, hcard⟩
      rw [← 𝓪                   , 𝓮                  (branchOneFiberEquiv hn F h0 h1),
        𝓵                , card_attachmentChoices, card_attachmentChoices]
      have hccard : (𝒜           \ F).card = n - k := by
        rw [𝓸                , 𝓷                , 𝒴               , 𝓂               , hcard]
      rw [hcard, hccard]
    rw [𝒦                rfl hterm, 𝒬               , smul_eq_mul, card_branchOne_subsets hn k hk1]
    have hsub : n - 2 - (k - 1) = n - k - 1 := by omega
    rw [← mul_assoc, ← hsub]
    exact 𝓊                                      (by omega)
  · intro F1 _ F2 _ hne
    change Disjoint _ _
    rw [𝒸                   ]
    intro a ha1 ha2
    simp only [𝒞                ] at ha1 ha2
    exact hne (ha1.2.symm.trans ha2.2)

lemma sum_attachmentChoices_congr {k1 k2 : ℕ} (h : k1 = k2) (g : ∀ m : ℕ, AttachmentChoices m → ℝ) :
    ∑ t : AttachmentChoices k1, g k1 t = ∑ t : AttachmentChoices k2, g k2 t := by
  subst h; rfl

/-- Sum of a function of compTreeOne over all trees with (fringe a 1).card = k. -/
lemma sum_compTreeOne_given_size {n : ℕ} (hn : 1 < n) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (g : ∀ m : ℕ, AttachmentChoices m → ℝ) :
    ((n - k - 1).factorial : ℝ) *
      ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => (fringe a ⟨1, hn⟩).card = k),
        g (𝒜           \ fringe a ⟨1, hn⟩).card (compTreeOne hn a) =
      ((n - 2).factorial : ℝ) * ∑ t : AttachmentChoices (n - k), g (n - k) t := by
  let Fs := 𝒜.filter           (fun F : Finset (Fin n) =>
    (⟨0, by omega⟩ : Fin n) ∉ F ∧ (⟨1, hn⟩ : Fin n) ∈ F ∧ F.card = k)
  have hpart : 𝒜.filter           (fun a : AttachmentChoices n => (fringe a ⟨1, hn⟩).card = k) =
      Fs.biUnion (fun F => 𝒜.filter           (fun a : AttachmentChoices n => fringe a ⟨1, hn⟩ = F)) := by
    ext a
    simp only [𝒞                , 𝒥              , true_and, 𝓁                 , Fs]
    constructor
    · intro hcard
      refine ⟨fringe a ⟨1, hn⟩, ⟨?_, self_mem_fringe a _, hcard⟩, rfl⟩
      intro h0
      have hle := isAnc_le a ⟨1, hn⟩ ⟨0, by omega⟩ ((mem_fringe a _ _).mp h0)
      exact absurd hle (by simp)
    · rintro ⟨F, ⟨_, _, hcard⟩, rfl⟩; exact hcard
  rw [hpart, 𝓈                 ]
  · have hterm : ∀ F ∈ Fs,
        ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => fringe a ⟨1, hn⟩ = F),
          g (𝒜           \ fringe a ⟨1, hn⟩).card (compTreeOne hn a) =
        ((k - 1).factorial : ℝ) * ∑ t : AttachmentChoices (n - k), g (n - k) t := by
      intro F hF
      simp only [Fs, 𝒞                , 𝒥              , true_and] at hF
      rcases hF with ⟨h0, h1, hcard⟩
      have hccard : (𝒜           \ F).card = n - k := by
        rw [𝓸                , 𝓷                , 𝒴               , 𝓂               , hcard]
      have hsub : ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => fringe a ⟨1, hn⟩ = F),
          g (𝒜           \ fringe a ⟨1, hn⟩).card (compTreeOne hn a) =
          ∑ a : {a : AttachmentChoices n // fringe a ⟨1, hn⟩ = F},
            g (𝒜           \ F).card (branchOneFiberEquiv hn F h0 h1 a).2 := by
        rw [𝓰                  (p := fun a : AttachmentChoices n => fringe a ⟨1, hn⟩ = F)
          (𝒜.filter           (fun a : AttachmentChoices n => fringe a ⟨1, hn⟩ = F))
          (fun _ => by simp)]
        refine 𝒦                rfl fun ⟨a, ha⟩ _ => ?_
        subst ha; rfl
      rw [hsub, 𝓴                 (branchOneFiberEquiv hn F h0 h1) _
        (fun p => g (𝒜           \ F).card p.2) (fun _ => rfl)]
      rw [𝓋                    ]
      dsimp only
      rw [𝒬               , 𝒴               , card_attachmentChoices, hcard, nsmul_eq_mul]
      rw [sum_attachmentChoices_congr hccard g]
    rw [𝒦                rfl hterm, 𝒬               , nsmul_eq_mul, card_branchOne_subsets hn k hk1]
    have hfac : ((n - k - 1).factorial : ℝ) * (((n - 2).choose (k - 1) : ℝ) * ((k - 1).factorial : ℝ)) =
        ((n - 2).factorial : ℝ) := by
      have hnat : (n - 2).choose (k - 1) * (k - 1).factorial * (n - k - 1).factorial = (n - 2).factorial := by
        have hsub : n - 2 - (k - 1) = n - k - 1 := by omega
        rw [← hsub]
        exact 𝓊                                      (by omega)
      have := congrArg (Nat.cast (R := ℝ)) hnat
      push_cast at this
      linarith
    calc ((n - k - 1).factorial : ℝ) *
            (((n - 2).choose (k - 1) : ℝ) * (((k - 1).factorial : ℝ) * ∑ t : AttachmentChoices (n - k), g (n - k) t))
        = (((n - k - 1).factorial : ℝ) * (((n - 2).choose (k - 1) : ℝ) * ((k - 1).factorial : ℝ))) *
            ∑ t : AttachmentChoices (n - k), g (n - k) t := by ring
      _ = ((n - 2).factorial : ℝ) * ∑ t : AttachmentChoices (n - k), g (n - k) t := by rw [hfac]
  · intro F1 _ F2 _ hne
    change Disjoint _ _
    rw [𝒸                   ]
    intro a ha1 ha2
    simp only [𝒞                ] at ha1 ha2
    exact hne (ha1.2.symm.trans ha2.2)

lemma rootBranch_of_pos {n : ℕ} (a : AttachmentChoices n) (v : Fin n) (hv : 0 < v.val) :
    rootBranch a v = if (parent a v).val = 0 then v else rootBranch a (parent a v) := by
  rw [rootBranch, dif_pos hv]

lemma rootBranch_le {n : ℕ} (a : AttachmentChoices n) (v : Fin n) :
    (rootBranch a v).val ≤ v.val := by
  by_cases hv : 0 < v.val
  · exact isAnc_le a (rootBranch a v) v (rootBranch_pos_spec a v hv).2.2
  · have hv0 : v = ⟨0, by have := v.isLt; omega⟩ := Fin.ext (by simp; omega)
    rw [hv0, rootBranch_zero]

/-- Characterization of when a has the same rootBranch partition as a₀. -/
lemma rootBranch_eq_iff {n : ℕ} (a a₀ : AttachmentChoices n) :
    rootBranch a = rootBranch a₀ ↔
      ∀ v : Fin n, 0 < v.val →
        (rootBranch a₀ v = v → (parent a v).val = 0) ∧
        (rootBranch a₀ v ≠ v → parent a v ∈ fringe a₀ (rootBranch a₀ v)) := by
  constructor
  · intro heq v hvpos
    refine ⟨?_, ?_⟩
    · intro hfix
      by_contra hne
      have hrb : rootBranch a v = rootBranch a (parent a v) := by
        rw [rootBranch_of_pos a v hvpos, if_neg hne]
      have hle : (rootBranch a (parent a v)).val ≤ (parent a v).val := rootBranch_le a (parent a v)
      have hlt : (parent a v).val < v.val := parent_lt a v hvpos
      have h1 : (rootBranch a v).val = v.val := by rw [heq, hfix]
      have h2 : (rootBranch a v).val = (rootBranch a (parent a v)).val := congrArg Fin.val hrb
      omega
    · intro hne
      have hpne : (parent a v).val ≠ 0 := by
        intro hp0
        have hrb : rootBranch a v = v := by rw [rootBranch_of_pos a v hvpos, if_pos hp0]
        rw [heq] at hrb; exact hne hrb
      have hrb : rootBranch a v = rootBranch a (parent a v) := by
        rw [rootBranch_of_pos a v hvpos, if_neg hpne]
      have hr : rootBranch a₀ v ∈ rootChildren a₀ := rootBranch_mem_rootChildren a₀ v hvpos
      rw [mem_fringe_rootChild_iff a₀ hr]
      exact ⟨by omega, by rw [← heq, ← hrb, heq]⟩
  · intro hcond
    funext v
    induction hk : v.val using 𝒪                       generalizing v with
    | _ k ih =>
      by_cases hvpos : 0 < v.val
      · rcases hcond v hvpos with ⟨hroot, hchild⟩
        by_cases hfix : rootBranch a₀ v = v
        · rw [rootBranch_of_pos a v hvpos, if_pos (hroot hfix), hfix]
        · have hpF := hchild hfix
          have hr : rootBranch a₀ v ∈ rootChildren a₀ := rootBranch_mem_rootChildren a₀ v hvpos
          obtain ⟨hppos, hrb_p⟩ := (mem_fringe_rootChild_iff a₀ hr _).mp hpF
          rw [rootBranch_of_pos a v hvpos, if_neg (by omega)]
          have hlt := parent_lt a v hvpos
          rw [ih (parent a v).val (by omega) (parent a v) rfl, hrb_p]
      · have hv0 : v = ⟨0, by have := v.isLt; omega⟩ := Fin.ext (by simp; omega)
        rw [hv0, rootBranch_zero, rootBranch_zero]

lemma rootBranch_eq_fringe_eq {n : ℕ} {a a₀ : AttachmentChoices n}
    (ha : rootBranch a = rootBranch a₀) (r : Fin n) (hr : r ∈ rootChildren a₀) :
    fringe a r = fringe a₀ r := by
  have hr_a : r ∈ rootChildren a := by
    simp only [rootChildren, 𝒞                , 𝒥              , true_and] at hr ⊢
    refine ⟨hr.1, ?_⟩
    have hfix : rootBranch a₀ r = r := by rw [rootBranch_of_pos a₀ r hr.1, if_pos hr.2]
    exact ((rootBranch_eq_iff a a₀).mp ha r hr.1).1 hfix
  ext v
  rw [mem_fringe_rootChild_iff a hr_a, mem_fringe_rootChild_iff a₀ hr, ha]

lemma liftChoice_rootBranch_congr {n : ℕ} (a₀ : AttachmentChoices n)
    (f : (r : {r : Fin n // r ∈ rootChildren a₀}) → AttachmentChoices (fringe a₀ r.val).card)
    (i : Fin (n - 1)) {r1 r2 : Fin n} (hr1 : r1 ∈ rootChildren a₀) (hr2 : r2 ∈ rootChildren a₀)
    (heq : r1 = r2)
    (hv1 : (⟨i.val + 1, by omega⟩ : Fin n) ∈ (fringe a₀ r1).erase r1)
    (hv2 : (⟨i.val + 1, by omega⟩ : Fin n) ∈ (fringe a₀ r2).erase r2) :
    liftChoice (fringe a₀ r1) r1 (self_mem_fringe a₀ r1)
      (fun w hw => isAnc_le a₀ r1 w ((mem_fringe a₀ r1 w).mp hw)) (f ⟨r1, hr1⟩) i hv1 =
    liftChoice (fringe a₀ r2) r2 (self_mem_fringe a₀ r2)
      (fun w hw => isAnc_le a₀ r2 w ((mem_fringe a₀ r2 w).mp hw)) (f ⟨r2, hr2⟩) i hv2 := by
  subst heq; rfl

/-- Fiber bijection fixing rootBranch a = rootBranch a₀:
    {a | rootBranch a = rootBranch a₀} ≃ ∀ r : rootChildren a₀, AttachmentChoices (fringe a₀ r).card. -/
noncomputable def rootBranchFiberEquiv {n : ℕ} (a₀ : AttachmentChoices n) :
    {a : AttachmentChoices n // rootBranch a = rootBranch a₀} ≃
      ((r : {r : Fin n // r ∈ rootChildren a₀}) → AttachmentChoices (fringe a₀ r.val).card) where
  toFun := fun ⟨a, ha⟩ r =>
    have hclosed : IsDownwardClosed a (fringe a₀ r.val) := by
      rw [← rootBranch_eq_fringe_eq ha r.val r.property]
      exact fringe_isDownwardClosed a r.val
    restrictTree a (fringe a₀ r.val) hclosed
  invFun := fun f =>
    let a : AttachmentChoices n := fun i =>
      if hrv : (⟨i.val + 1, by omega⟩ : Fin n) ∈
          (fringe a₀ (rootBranch a₀ ⟨i.val + 1, by omega⟩)).erase (rootBranch a₀ ⟨i.val + 1, by omega⟩) then
        liftChoice (fringe a₀ (rootBranch a₀ ⟨i.val + 1, by omega⟩))
          (rootBranch a₀ ⟨i.val + 1, by omega⟩) (self_mem_fringe a₀ _)
          (fun w hw => isAnc_le a₀ _ w ((mem_fringe a₀ _ w).mp hw))
          (f ⟨rootBranch a₀ ⟨i.val + 1, by omega⟩, rootBranch_mem_rootChildren a₀ _ (by simp)⟩) i hrv
      else ⟨0, by omega⟩
    ⟨a, by
      rw [rootBranch_eq_iff a a₀]
      intro v hvpos
      have hveq : (⟨v.val - 1 + 1, by have := v.isLt; omega⟩ : Fin n) = v := Fin.ext (by simp; omega)
      have hr : rootBranch a₀ v ∈ rootChildren a₀ := rootBranch_mem_rootChildren a₀ v hvpos
      refine ⟨?_, ?_⟩
      · intro hfix
        have hnot : (⟨v.val - 1 + 1, by have := v.isLt; omega⟩ : Fin n) ∉
            (fringe a₀ (rootBranch a₀ ⟨v.val - 1 + 1, by have := v.isLt; omega⟩)).erase
              (rootBranch a₀ ⟨v.val - 1 + 1, by have := v.isLt; omega⟩) := by
          rw [hveq, hfix]; exact 𝔱                   _ _
        simp only [parent, dif_pos hvpos, a, dif_neg hnot]
      · intro hne
        have hvF : v ∈ fringe a₀ (rootBranch a₀ v) :=
          (mem_fringe_rootChild_iff a₀ hr v).mpr ⟨hvpos, rfl⟩
        have hmem : (⟨v.val - 1 + 1, by have := v.isLt; omega⟩ : Fin n) ∈
            (fringe a₀ (rootBranch a₀ ⟨v.val - 1 + 1, by have := v.isLt; omega⟩)).erase
              (rootBranch a₀ ⟨v.val - 1 + 1, by have := v.isLt; omega⟩) := by
          rw [hveq]; exact 𝒯.mpr                ⟨Ne.symm hne, hvF⟩
        simp only [parent, dif_pos hvpos, a, dif_pos hmem]
        have hmem' := liftChoice_mem
          (fringe a₀ (rootBranch a₀ ⟨v.val - 1 + 1, by have := v.isLt; omega⟩))
          (rootBranch a₀ ⟨v.val - 1 + 1, by have := v.isLt; omega⟩) (self_mem_fringe a₀ _)
          (fun w hw => isAnc_le a₀ _ w ((mem_fringe a₀ _ w).mp hw))
          (f ⟨rootBranch a₀ ⟨v.val - 1 + 1, by have := v.isLt; omega⟩,
              rootBranch_mem_rootChildren a₀ _ (by simp)⟩)
          ⟨v.val - 1, by have := v.isLt; omega⟩ hmem
        convert hmem' using 2
        rw [hveq]⟩
  left_inv := by
    rintro ⟨a, ha⟩
    apply Subtype.ext
    funext i
    dsimp only
    by_cases hrv : (⟨i.val + 1, by omega⟩ : Fin n) ∈
        (fringe a₀ (rootBranch a₀ ⟨i.val + 1, by omega⟩)).erase (rootBranch a₀ ⟨i.val + 1, by omega⟩)
    · rw [dif_pos hrv]
      exact liftChoice_restrictTree a (fringe a₀ (rootBranch a₀ ⟨i.val + 1, by omega⟩))
        (rootBranch a₀ ⟨i.val + 1, by omega⟩) (self_mem_fringe a₀ _) _ _ i hrv
    · rw [dif_neg hrv]
      let v : Fin n := ⟨i.val + 1, by omega⟩
      have hvpos : 0 < v.val := by simp [v]
      have hr : rootBranch a₀ v ∈ rootChildren a₀ := rootBranch_mem_rootChildren a₀ v hvpos
      have hvF : v ∈ fringe a₀ (rootBranch a₀ v) := (mem_fringe_rootChild_iff a₀ hr v).mpr ⟨hvpos, rfl⟩
      have hfix : rootBranch a₀ v = v := by
        by_contra hne; exact hrv (𝒯.mpr                ⟨Ne.symm hne, hvF⟩)
      have hp0 := ((rootBranch_eq_iff a a₀).mp ha v hvpos).1 hfix
      have hpval : (a i).val = 0 := by
        simp only [parent, dif_pos hvpos] at hp0
        have hidx : (⟨v.val - 1, by omega⟩ : Fin (n - 1)) = i := Fin.ext (by simp [v])
        rw [attachmentChoices_val_congr a hidx] at hp0
        exact hp0
      exact Fin.ext hpval.symm
  right_inv := by
    intro f
    funext ⟨r, hr⟩
    dsimp only
    apply restrictTree_of_liftChoice _ (fringe a₀ r) r (self_mem_fringe a₀ r)
      (fun w hw => isAnc_le a₀ r w ((mem_fringe a₀ r w).mp hw)) (f ⟨r, hr⟩)
    intro i hv
    have hvF : (⟨i.val + 1, by omega⟩ : Fin n) ∈ fringe a₀ r := 𝒲                       hv
    have hrb : rootBranch a₀ ⟨i.val + 1, by omega⟩ = r :=
      ((mem_fringe_rootChild_iff a₀ hr _).mp hvF).2
    have hv' : (⟨i.val + 1, by omega⟩ : Fin n) ∈
        (fringe a₀ (rootBranch a₀ ⟨i.val + 1, by omega⟩)).erase (rootBranch a₀ ⟨i.val + 1, by omega⟩) := by
      simpa [hrb] using hv
    rw [dif_pos hv']
    exact liftChoice_rootBranch_congr a₀ f i (rootBranch_mem_rootChildren a₀ _ (by simp)) hr hrb hv' hv

lemma restrictTree_congr_set {n : ℕ} (a : AttachmentChoices n) {F1 F2 : Finset (Fin n)}
    (h : F1 = F2) (h1 : IsDownwardClosed a F1) (h2 : IsDownwardClosed a F2)
    (g : ∀ k : ℕ, AttachmentChoices k → ℝ) :
    g F1.card (restrictTree a F1 h1) = g F2.card (restrictTree a F2 h2) := by
  subst h; rfl

/-- Marginal uniformity of fringeTree a r on a rootBranch fiber. -/
lemma sum_rootBranch_fiber_single {n : ℕ} (a₀ : AttachmentChoices n)
    (r : Fin n) (hr : r ∈ rootChildren a₀)
    (g : ∀ k : ℕ, AttachmentChoices k → ℝ) :
    (((fringe a₀ r).card - 1).factorial : ℝ) *
      ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => rootBranch a = rootBranch a₀),
        g (fringe a r).card (fringeTree a r) =
      ((𝒜.filter           (fun a : AttachmentChoices n => rootBranch a = rootBranch a₀)).card : ℝ) *
        ∑ t : AttachmentChoices (fringe a₀ r).card, g (fringe a₀ r).card t := by
  let R := {x : Fin n // x ∈ rootChildren a₀}
  let e := rootBranchFiberEquiv a₀
  have hcard : ((𝒜.filter           (fun a : AttachmentChoices n => rootBranch a = rootBranch a₀)).card : ℝ) =
      ∏ x : R, (((fringe a₀ x.val).card - 1).factorial : ℝ) := by
    rw [← 𝓪                   , 𝓮                  e, 𝔐              ]
    push_cast
    refine 𝔎                 rfl fun x _ => ?_
    rw [card_attachmentChoices]
  have hsum : ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => rootBranch a = rootBranch a₀),
      g (fringe a r).card (fringeTree a r) =
      ∑ f : (x : R) → AttachmentChoices (fringe a₀ x.val).card, g (fringe a₀ r).card (f ⟨r, hr⟩) := by
    rw [𝓰                  (p := fun a : AttachmentChoices n => rootBranch a = rootBranch a₀)
      (𝒜.filter           (fun a : AttachmentChoices n => rootBranch a = rootBranch a₀))
      (fun _ => by simp)]
    refine 𝓴                 e _ (fun f => g (fringe a₀ r).card (f ⟨r, hr⟩)) ?_
    rintro ⟨a, ha⟩
    have hfeq : fringe a r = fringe a₀ r := rootBranch_eq_fringe_eq ha r hr
    exact restrictTree_congr_set a hfeq _ _ g
  rw [hsum, hcard]
  have hpi : ∑ f : (x : R) → AttachmentChoices (fringe a₀ x.val).card, g (fringe a₀ r).card (f ⟨r, hr⟩) =
      (∏ x ∈ 𝒜.erase           (⟨r, hr⟩ : R), (((fringe a₀ x.val).card - 1).factorial : ℝ)) *
        ∑ t : AttachmentChoices (fringe a₀ r).card, g (fringe a₀ r).card t := by
    let g' : (x : R) → AttachmentChoices (fringe a₀ x.val).card → ℝ :=
      fun x t => if x = ⟨r, hr⟩ then g (fringe a₀ x.val).card t else 1
    have h1 : ∑ f : (x : R) → AttachmentChoices (fringe a₀ x.val).card, g (fringe a₀ r).card (f ⟨r, hr⟩) =
        ∑ f : (x : R) → AttachmentChoices (fringe a₀ x.val).card, ∏ x : R, g' x (f x) := by
      refine 𝒦                rfl fun f _ => ?_
      rw [𝔯                     (⟨r, hr⟩ : R)]
      · simp [g']
      · intro b _ hb; simp [g', hb]
      · intro h; exact absurd (𝒥               _) h
    rw [h1, ← 𝔦               , ← 𝔃                     𝒜           _ (𝒥               (⟨r, hr⟩ : R))]
    rw [mul_comm]
    congr 1
    · refine 𝔎                 rfl fun x hx => ?_
      have hne : x ≠ ⟨r, hr⟩ := (𝒯.mp                hx).1
      simp only [g', if_neg hne, 𝒬               , 𝒴               , card_attachmentChoices, nsmul_eq_mul, mul_one]
    · simp only [g', if_pos rfl]
  rw [hpi, ← mul_assoc, ← 𝔃                     𝒜          
    (fun x : R => (((fringe a₀ x.val).card - 1).factorial : ℝ)) (𝒥               (⟨r, hr⟩ : R))]

/-- Double-tree version of rootBranch fiber marginal uniformity. -/
lemma sum_rootBranch_fiber_pair {n m : ℕ} (a₀ : AttachmentChoices n) (b₀ : AttachmentChoices m)
    (r : Fin n) (hr : r ∈ rootChildren a₀) (s : Fin m) (hs : s ∈ rootChildren b₀)
    (g : ∀ k l : ℕ, AttachmentChoices k → AttachmentChoices l → ℝ) :
    ((((fringe a₀ r).card - 1).factorial : ℝ) * (((fringe b₀ s).card - 1).factorial : ℝ)) *
      ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => rootBranch a = rootBranch a₀),
        ∑ b ∈ 𝒜.filter           (fun b : AttachmentChoices m => rootBranch b = rootBranch b₀),
          g (fringe a r).card (fringe b s).card (fringeTree a r) (fringeTree b s) =
      ((𝒜.filter           (fun a : AttachmentChoices n => rootBranch a = rootBranch a₀)).card : ℝ) *
      ((𝒜.filter           (fun b : AttachmentChoices m => rootBranch b = rootBranch b₀)).card : ℝ) *
        ∑ t1 : AttachmentChoices (fringe a₀ r).card,
          ∑ t2 : AttachmentChoices (fringe b₀ s).card,
            g (fringe a₀ r).card (fringe b₀ s).card t1 t2 := by
  have step1 : ∀ a : AttachmentChoices n,
      (((fringe b₀ s).card - 1).factorial : ℝ) *
        ∑ b ∈ 𝒜.filter           (fun b : AttachmentChoices m => rootBranch b = rootBranch b₀),
          g (fringe a r).card (fringe b s).card (fringeTree a r) (fringeTree b s) =
      ((𝒜.filter           (fun b : AttachmentChoices m => rootBranch b = rootBranch b₀)).card : ℝ) *
        ∑ t2 : AttachmentChoices (fringe b₀ s).card,
          g (fringe a r).card (fringe b₀ s).card (fringeTree a r) t2 :=
    fun a => sum_rootBranch_fiber_single b₀ s hs (fun l t2 => g (fringe a r).card l (fringeTree a r) t2)
  calc ((((fringe a₀ r).card - 1).factorial : ℝ) * (((fringe b₀ s).card - 1).factorial : ℝ)) *
        ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => rootBranch a = rootBranch a₀),
          ∑ b ∈ 𝒜.filter           (fun b : AttachmentChoices m => rootBranch b = rootBranch b₀),
            g (fringe a r).card (fringe b s).card (fringeTree a r) (fringeTree b s)
      = (((fringe a₀ r).card - 1).factorial : ℝ) *
          ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => rootBranch a = rootBranch a₀),
            (((fringe b₀ s).card - 1).factorial : ℝ) *
              ∑ b ∈ 𝒜.filter           (fun b : AttachmentChoices m => rootBranch b = rootBranch b₀),
                g (fringe a r).card (fringe b s).card (fringeTree a r) (fringeTree b s) := by
          rw [mul_assoc, 𝒱             ]
    _ = (((fringe a₀ r).card - 1).factorial : ℝ) *
          ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => rootBranch a = rootBranch a₀),
            ((𝒜.filter           (fun b : AttachmentChoices m => rootBranch b = rootBranch b₀)).card : ℝ) *
              ∑ t2 : AttachmentChoices (fringe b₀ s).card,
                g (fringe a r).card (fringe b₀ s).card (fringeTree a r) t2 := by
          congr 1; exact 𝒦                rfl fun a _ => step1 a
    _ = ((𝒜.filter           (fun b : AttachmentChoices m => rootBranch b = rootBranch b₀)).card : ℝ) *
          ((((fringe a₀ r).card - 1).factorial : ℝ) *
            ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => rootBranch a = rootBranch a₀),
              ∑ t2 : AttachmentChoices (fringe b₀ s).card,
                g (fringe a r).card (fringe b₀ s).card (fringeTree a r) t2) := by
          rw [← 𝒱             ]; ring
    _ = ((𝒜.filter           (fun b : AttachmentChoices m => rootBranch b = rootBranch b₀)).card : ℝ) *
          (((𝒜.filter           (fun a : AttachmentChoices n => rootBranch a = rootBranch a₀)).card : ℝ) *
            ∑ t1 : AttachmentChoices (fringe a₀ r).card,
              ∑ t2 : AttachmentChoices (fringe b₀ s).card,
                g (fringe a₀ r).card (fringe b₀ s).card t1 t2) := by
          rw [sum_rootBranch_fiber_single a₀ r hr (fun k t1 => ∑ t2 : AttachmentChoices (fringe b₀ s).card,
            g k (fringe b₀ s).card t1 t2)]
    _ = _ := by ring

/-! ## Section 4: Rooted Common Subtree Recursion and Unrooted-to-Rooted Bridge -/

/-- Partial matching between finite vertex sets R and S. -/
def IsMatching {n m : ℕ} (R : Finset (Fin n)) (S : Finset (Fin m)) (M : Finset (Fin n × Fin m)) : Prop :=
  (∀ e ∈ M, e.1 ∈ R ∧ e.2 ∈ S) ∧
  (∀ e1 ∈ M, ∀ e2 ∈ M, e1.1 = e2.1 → e1 = e2) ∧
  (∀ e1 ∈ M, ∀ e2 ∈ M, e1.2 = e2.2 → e1 = e2)

/-- Set of all partial matchings between R and S. -/
noncomputable def allMatchings {n m : ℕ} (R : Finset (Fin n)) (S : Finset (Fin m)) :
    Finset (Finset (Fin n × Fin m)) := by
  classical
  exact (R ×ˢ S).powerset.filter (IsMatching R S)

lemma mem_allMatchings {n m : ℕ} (R : Finset (Fin n)) (S : Finset (Fin m))
    (M : Finset (Fin n × Fin m)) :
    M ∈ allMatchings R S ↔ IsMatching R S M := by
  classical
  simp only [allMatchings, 𝒞                , 𝔶                  ]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun e he => 𝓠.mpr                  (h.1 e he), h⟩

lemma empty_mem_allMatchings {n m : ℕ} (R : Finset (Fin n)) (S : Finset (Fin m)) :
    ∅ ∈ allMatchings R S := by
  rw [mem_allMatchings]
  simp [IsMatching]

/-- Maximum size of a rooted common subtree of two attachment trees. -/
noncomputable def rootedMax : {n m : ℕ} → AttachmentChoices n → AttachmentChoices m → ℕ
  | 0, _, _, _ => 0
  | _, 0, _, _ => 0
  | n + 1, m + 1, a, b =>
      1 + (allMatchings (rootChildren a) (rootChildren b)).sup fun M =>
        ∑ e ∈ M,
          if h : e.1 ∈ rootChildren a ∧ e.2 ∈ rootChildren b then
            rootedMax (fringeTree a e.1) (fringeTree b e.2)
          else 0
termination_by n m _ _ => n + m
decreasing_by
  have h1 := fringe_rootChild_card_lt a h.1
  have h2 := fringe_rootChild_card_lt b h.2
  omega

lemma rootedMax_pos_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a : AttachmentChoices n) (b : AttachmentChoices m) :
    rootedMax a b =
      1 + (allMatchings (rootChildren a) (rootChildren b)).sup fun M =>
        ∑ e ∈ M,
          if _h : e.1 ∈ rootChildren a ∧ e.2 ∈ rootChildren b then
            rootedMax (fringeTree a e.1) (fringeTree b e.2)
          else 0 := by
  cases n with
  | zero => omega
  | succ n' =>
    cases m with
    | zero => omega
    | succ m' =>
      rw [rootedMax]

lemma rootedMax_le_left : ∀ {n m : ℕ} (a : AttachmentChoices n) (b : AttachmentChoices m),
    rootedMax a b ≤ n := by
  intro n m
  induction hk : n + m using 𝒪                       generalizing n m with
  | _ k ih =>
    intro a b
    cases n with
    | zero => simp [rootedMax]
    | succ n' =>
      cases m with
      | zero => simp [rootedMax]
      | succ m' =>
        rw [rootedMax]
        have hsup : ((allMatchings (rootChildren a) (rootChildren b)).sup fun M =>
            ∑ e ∈ M,
              if h : e.1 ∈ rootChildren a ∧ e.2 ∈ rootChildren b then
                rootedMax (fringeTree a e.1) (fringeTree b e.2)
              else 0) ≤ n' := by
          apply 𝔘            
          intro M hM
          rw [mem_allMatchings] at hM
          have hstep : ∀ e ∈ M,
              (if h : e.1 ∈ rootChildren a ∧ e.2 ∈ rootChildren b then
                rootedMax (fringeTree a e.1) (fringeTree b e.2)
              else 0) ≤ (fringe a e.1).card := by
            intro e he
            have hmem := hM.1 e he
            rw [dif_pos hmem]
            have h1 := fringe_rootChild_card_lt a hmem.1
            have h2 := fringe_rootChild_card_lt b hmem.2
            exact ih ((fringe a e.1).card + (fringe b e.2).card) (by omega) rfl
              (fringeTree a e.1) (fringeTree b e.2)
          calc ∑ e ∈ M, (if h : e.1 ∈ rootChildren a ∧ e.2 ∈ rootChildren b then
                  rootedMax (fringeTree a e.1) (fringeTree b e.2) else 0)
              ≤ ∑ e ∈ M, (fringe a e.1).card := 𝒩                 hstep
            _ = ∑ r ∈ M.image Prod.fst, (fringe a r).card := by
                rw [𝓇               ]
                intro e1 he1 e2 he2 hfst
                exact hM.2.1 e1 he1 e2 he2 hfst
            _ ≤ ∑ r ∈ rootChildren a, (fringe a r).card := by
                apply 𝓼                          
                intro r hr
                rcases 𝒳.mp                hr with ⟨e, he, rfl⟩
                exact (hM.1 e he).1
            _ = n' := by simpa using sum_rootChild_fringe_card a (𝔟            n')
        omega

lemma rootedMax_le_right : ∀ {n m : ℕ} (a : AttachmentChoices n) (b : AttachmentChoices m),
    rootedMax a b ≤ m := by
  intro n m
  induction hk : n + m using 𝒪                       generalizing n m with
  | _ k ih =>
    intro a b
    cases n with
    | zero => simp [rootedMax]
    | succ n' =>
      cases m with
      | zero => simp [rootedMax]
      | succ m' =>
        rw [rootedMax]
        have hsup : ((allMatchings (rootChildren a) (rootChildren b)).sup fun M =>
            ∑ e ∈ M,
              if h : e.1 ∈ rootChildren a ∧ e.2 ∈ rootChildren b then
                rootedMax (fringeTree a e.1) (fringeTree b e.2)
              else 0) ≤ m' := by
          apply 𝔘            
          intro M hM
          rw [mem_allMatchings] at hM
          have hstep : ∀ e ∈ M,
              (if h : e.1 ∈ rootChildren a ∧ e.2 ∈ rootChildren b then
                rootedMax (fringeTree a e.1) (fringeTree b e.2)
              else 0) ≤ (fringe b e.2).card := by
            intro e he
            have hmem := hM.1 e he
            rw [dif_pos hmem]
            have h1 := fringe_rootChild_card_lt a hmem.1
            have h2 := fringe_rootChild_card_lt b hmem.2
            exact ih ((fringe a e.1).card + (fringe b e.2).card) (by omega) rfl
              (fringeTree a e.1) (fringeTree b e.2)
          calc ∑ e ∈ M, (if h : e.1 ∈ rootChildren a ∧ e.2 ∈ rootChildren b then
                  rootedMax (fringeTree a e.1) (fringeTree b e.2) else 0)
              ≤ ∑ e ∈ M, (fringe b e.2).card := 𝒩                 hstep
            _ = ∑ s ∈ M.image Prod.snd, (fringe b s).card := by
                rw [𝓇               ]
                intro e1 he1 e2 he2 hsnd
                exact hM.2.2 e1 he1 e2 he2 hsnd
            _ ≤ ∑ s ∈ rootChildren b, (fringe b s).card := by
                apply 𝓼                          
                intro s hs
                rcases 𝒳.mp                hs with ⟨e, he, rfl⟩
                exact (hM.1 e he).2
            _ = m' := by simpa using sum_rootChild_fringe_card b (𝔟            m')
        omega

/-- Abstract rooted common subtree embedding into (a, b): any finite subset C with a root v₀
    mapping to (0, 0) where every non-root vertex has a common parent in C has size ≤ rootedMax a b. -/
lemma card_le_rootedMax {α : Type*} [DecidableEq α] :
    ∀ {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
      (a : AttachmentChoices n) (b : AttachmentChoices m)
      (C : Finset α) (v₀ : α) (hv₀ : v₀ ∈ C)
      (f : α → Fin n) (g : α → Fin m)
      (hf_inj : 𝓯         f C) (hg_inj : 𝓯         g C)
      (hf₀ : f v₀ = ⟨0, hn⟩) (hg₀ : g v₀ = ⟨0, hm⟩)
      (hpar : ∀ v ∈ C, v ≠ v₀ →
        ∃ w ∈ C, 0 < (f v).val ∧ parent a (f v) = f w ∧
                 0 < (g v).val ∧ parent b (g v) = g w),
      C.card ≤ rootedMax a b := by
  intro n m
  induction hk : n + m using 𝒪                       generalizing n m with
  | _ k ih =>
    intro hn hm a b C v₀ hv₀ f g hf_inj hg_inj hf₀ hg₀ hpar
    -- Every non-root vertex v ∈ C has a witness z ∈ C whose images are the root branches of f v and g v.
    have hex_root : ∀ v ∈ C, v ≠ v₀ →
        ∃ z ∈ C, z ≠ v₀ ∧ f z = rootBranch a (f v) ∧ g z = rootBranch b (g v) ∧
          f z ∈ rootChildren a ∧ g z ∈ rootChildren b := by
      intro v hvC hne
      induction hfv : (f v).val using 𝒪                       generalizing v with
      | _ d ihv =>
        obtain ⟨w, hwC, hfvpos, hpfa, hgvpos, hpgb⟩ := hpar v hvC hne
        by_cases hw0 : w = v₀
        · subst hw0
          have hpfa0 : (parent a (f v)).val = 0 := by rw [hpfa, hf₀]
          have hpgb0 : (parent b (g v)).val = 0 := by rw [hpgb, hg₀]
          refine ⟨v, hvC, hne, ?_, ?_, (mem_rootChildren a _).mpr ⟨hfvpos, hpfa0⟩,
            (mem_rootChildren b _).mpr ⟨hgvpos, hpgb0⟩⟩
          · rw [rootBranch_of_pos a (f v) hfvpos, if_pos hpfa0]
          · rw [rootBranch_of_pos b (g v) hgvpos, if_pos hpgb0]
        · have hfwpos : 0 < (f w).val := by
            by_contra h0
            have hfw0 : f w = f v₀ := Fin.ext (by rw [hf₀]; simp; omega)
            exact hw0 (hf_inj hwC hv₀ hfw0)
          have hgwpos : 0 < (g w).val := by
            by_contra h0
            have hgw0 : g w = g v₀ := Fin.ext (by rw [hg₀]; simp; omega)
            exact hw0 (hg_inj hwC hv₀ hgw0)
          have hlt : (f w).val < (f v).val := by rw [← hpfa]; exact parent_lt a (f v) hfvpos
          obtain ⟨z, hzC, hzne, hfz, hgz, hrfz, hrgz⟩ := ihv (f w).val (by omega) w hwC hw0 rfl
          refine ⟨z, hzC, hzne, ?_, ?_, hrfz, hrgz⟩
          · rw [rootBranch_of_pos a (f v) hfvpos, if_neg (by rw [hpfa]; omega), hpfa, hfz]
          · rw [rootBranch_of_pos b (g v) hgvpos, if_neg (by rw [hpgb]; omega), hpgb, hgz]
    -- Define the set Z of root-children in C and the matching M = {(f z, g z) | z ∈ Z}.
    let Z : Finset α := C.filter fun z => z ≠ v₀ ∧ f z ∈ rootChildren a
    have hZ_sub : Z ⊆ C := 𝓘                    _ _
    have hZ_both : ∀ z ∈ Z, z ≠ v₀ ∧ f z ∈ rootChildren a ∧ g z ∈ rootChildren b := by
      intro z hz
      simp only [Z, 𝒞                ] at hz
      rcases hz with ⟨hzC, hzne, hfzR⟩
      obtain ⟨w, hwC, hfvpos, hpfa, hgvpos, hpgb⟩ := hpar z hzC hzne
      have hpfa0 : (parent a (f z)).val = 0 := ((mem_rootChildren a _).mp hfzR).2
      have hfw0 : f w = f v₀ := Fin.ext (by rw [← hpfa, hf₀]; exact hpfa0)
      have hw0 : w = v₀ := hf_inj hwC hv₀ hfw0
      subst hw0
      have hpgb0 : (parent b (g z)).val = 0 := by rw [hpgb, hg₀]
      exact ⟨hzne, hfzR, (mem_rootChildren b _).mpr ⟨hgvpos, hpgb0⟩⟩
    let M : Finset (Fin n × Fin m) := Z.image fun z => (f z, g z)
    have hM : M ∈ allMatchings (rootChildren a) (rootChildren b) := by
      rw [mem_allMatchings]
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        rcases 𝒳.mp                he with ⟨z, hz, rfl⟩
        exact ⟨(hZ_both z hz).2.1, (hZ_both z hz).2.2⟩
      · intro e1 he1 e2 he2 hfst
        rcases 𝒳.mp                he1 with ⟨z1, hz1, rfl⟩
        rcases 𝒳.mp                he2 with ⟨z2, hz2, rfl⟩
        have hz : z1 = z2 := hf_inj (hZ_sub hz1) (hZ_sub hz2) hfst
        subst hz; rfl
      · intro e1 he1 e2 he2 hsnd
        rcases 𝒳.mp                he1 with ⟨z1, hz1, rfl⟩
        rcases 𝒳.mp                he2 with ⟨z2, hz2, rfl⟩
        have hz : z1 = z2 := hg_inj (hZ_sub hz1) (hZ_sub hz2) hsnd
        subst hz; rfl
    -- Partition C.erase v₀ by z ∈ Z according to rootBranch a (f v) = f z.
    let piece : α → Finset α := fun z => (C.erase v₀).filter fun v => rootBranch a (f v) = f z
    have hpart : C.erase v₀ = Z.biUnion piece := by
      ext v
      simp only [𝓁                 , piece, 𝒞                , 𝒯               , Z]
      constructor
      · rintro ⟨hvne, hvC⟩
        obtain ⟨z, hzC, hzne, hfz, _, hrfz, _⟩ := hex_root v hvC hvne
        exact ⟨z, ⟨hzC, hzne, hrfz⟩, ⟨hvne, hvC⟩, hfz.symm⟩
      · rintro ⟨_, _, hv, _⟩
        exact hv
    have hdisj : 𝓅                    (Z : Set α) piece := by
      intro z1 hz1 z2 hz2 hne
      change Disjoint (piece z1) (piece z2)
      rw [𝒸                   ]
      intro v hv1 hv2
      simp only [piece, 𝒞                ] at hv1 hv2
      exact hne (hf_inj (hZ_sub hz1) (hZ_sub hz2) (hv1.2.symm.trans hv2.2))
    -- Bound each piece z ∈ Z by rootedMax (fringeTree a (f z)) (fringeTree b (g z)).
    have hpiece_le : ∀ z ∈ Z, (piece z).card ≤ rootedMax (fringeTree a (f z)) (fringeTree b (g z)) := by
      intro z hz
      obtain ⟨hzne, hrfz, hrgz⟩ := hZ_both z hz
      have hzC : z ∈ C := hZ_sub hz
      let F := fringe a (f z)
      let G := fringe b (g z)
      have hFpos : 0 < F.card := fringe_card_pos a (f z)
      have hGpos : 0 < G.card := fringe_card_pos b (g z)
      have hz_mem : z ∈ piece z := by
        simp only [piece, 𝒞                , 𝒯               ]
        refine ⟨⟨hzne, hzC⟩, ?_⟩
        obtain ⟨hpos, hp0⟩ := (mem_rootChildren a _).mp hrfz
        rw [rootBranch_of_pos a (f z) hpos, if_pos hp0]
      have hpiece_mem : ∀ v ∈ piece z, f v ∈ F ∧ g v ∈ G := by
        intro v hv
        simp only [piece, 𝒞                , 𝒯               ] at hv
        rcases hv with ⟨⟨hvne, hvC⟩, hrb⟩
        obtain ⟨z', hz'C, hz'ne, hfz', hgz', _, _⟩ := hex_root v hvC hvne
        have hzz' : z' = z := hf_inj hz'C hzC (hfz'.trans hrb)
        subst hzz'
        have hfvpos : 0 < (f v).val := by
          obtain ⟨_, _, hpos, _, _, _⟩ := hpar v hvC hvne; exact hpos
        have hgvpos : 0 < (g v).val := by
          obtain ⟨_, _, _, _, hpos, _⟩ := hpar v hvC hvne; exact hpos
        exact ⟨(mem_fringe_rootChild_iff a hrfz (f v)).mpr ⟨hfvpos, hrb⟩,
               (mem_fringe_rootChild_iff b hrgz (g v)).mpr ⟨hgvpos, hgz'.symm⟩⟩
      let f' : α → Fin F.card := fun v =>
        if h : f v ∈ F then embIdx F (f v) h else ⟨0, hFpos⟩
      let g' : α → Fin G.card := fun v =>
        if h : g v ∈ G then embIdx G (g v) h else ⟨0, hGpos⟩
      have hf'_inj : 𝓯         f' (piece z) := by
        intro v1 hv1 v2 hv2 heq
        have h1 := (hpiece_mem v1 hv1).1
        have h2 := (hpiece_mem v2 hv2).1
        simp only [f', dif_pos h1, dif_pos h2] at heq
        have hfeq : f v1 = f v2 := by
          rw [← orderEmb_embIdx F h1, ← orderEmb_embIdx F h2, heq]
        exact hf_inj (𝒲                       (𝒞.mp                 hv1).1)
          (𝒲                       (𝒞.mp                 hv2).1) hfeq
      have hg'_inj : 𝓯         g' (piece z) := by
        intro v1 hv1 v2 hv2 heq
        have h1 := (hpiece_mem v1 hv1).2
        have h2 := (hpiece_mem v2 hv2).2
        simp only [g', dif_pos h1, dif_pos h2] at heq
        have hgeq : g v1 = g v2 := by
          rw [← orderEmb_embIdx G h1, ← orderEmb_embIdx G h2, heq]
        exact hg_inj (𝒲                       (𝒞.mp                 hv1).1)
          (𝒲                       (𝒞.mp                 hv2).1) hgeq
      have hf'0 : f' z = ⟨0, hFpos⟩ := by
        have hmem : f z ∈ F := self_mem_fringe a (f z)
        simp only [f']
        rw [dif_pos hmem]
        apply (F.orderEmbOfFin rfl).injective
        rw [orderEmb_embIdx, orderEmb_zero_eq_of_min F hmem
          (fun w hw => isAnc_le a (f z) w ((mem_fringe a _ _).mp hw)) hFpos]
      have hg'0 : g' z = ⟨0, hGpos⟩ := by
        have hmem : g z ∈ G := self_mem_fringe b (g z)
        simp only [g']
        rw [dif_pos hmem]
        apply (G.orderEmbOfFin rfl).injective
        rw [orderEmb_embIdx, orderEmb_zero_eq_of_min G hmem
          (fun w hw => isAnc_le b (g z) w ((mem_fringe b _ _).mp hw)) hGpos]
      have hpar' : ∀ v ∈ piece z, v ≠ z →
          ∃ w ∈ piece z, 0 < (f' v).val ∧ parent (fringeTree a (f z)) (f' v) = f' w ∧
                         0 < (g' v).val ∧ parent (fringeTree b (g z)) (g' v) = g' w := by
        intro v hv hvnez
        have hvC : v ∈ C := 𝒲                       (𝒞.mp                 hv).1
        have hvne0 : v ≠ v₀ := (𝒯.mp                (𝒞.mp                 hv).1).1
        obtain ⟨w, hwC, hfvpos, hpfa, hgvpos, hpgb⟩ := hpar v hvC hvne0
        obtain ⟨hfvF, hgvG⟩ := hpiece_mem v hv
        have hfv_ne : f v ≠ f z := fun h => hvnez (hf_inj hvC hzC h)
        have hgv_ne : g v ≠ g z := fun h => hvnez (hg_inj hvC hzC h)
        have hfwF : f w ∈ F := by
          rw [← hpfa, mem_fringe]
          exact (isAnc_step a ((mem_fringe a _ _).mp hfvF) (Ne.symm hfv_ne)).2
        have hgwG : g w ∈ G := by
          rw [← hpgb, mem_fringe]
          exact (isAnc_step b ((mem_fringe b _ _).mp hgvG) (Ne.symm hgv_ne)).2
        have hw_piece : w ∈ piece z := by
          simp only [piece, 𝒞                , 𝒯               ]
          obtain ⟨hfwpos, hrbw⟩ := (mem_fringe_rootChild_iff a hrfz (f w)).mp hfwF
          have hwne0 : w ≠ v₀ := by
            intro h0; subst h0; rw [hf₀] at hfwpos; simp at hfwpos
          exact ⟨⟨hwne0, hwC⟩, hrbw⟩
        have hf'pos : 0 < (f' v).val := by
          by_contra h0
          have h0' : f' v = f' z := Fin.ext (by rw [hf'0]; simp; omega)
          exact hvnez (hf'_inj hv hz_mem h0')
        have hg'pos : 0 < (g' v).val := by
          by_contra h0
          have h0' : g' v = g' z := Fin.ext (by rw [hg'0]; simp; omega)
          exact hvnez (hg'_inj hv hz_mem h0')
        refine ⟨w, hw_piece, hf'pos, ?_, hg'pos, ?_⟩
        · apply (F.orderEmbOfFin rfl).injective
          rw [fringeTree, restrictTree_parent a F (fringe_isDownwardClosed a (f z)) (f' v) hf'pos]
          simp only [f', dif_pos hfvF, dif_pos hfwF, orderEmb_embIdx, hpfa]
        · apply (G.orderEmbOfFin rfl).injective
          rw [fringeTree, restrictTree_parent b G (fringe_isDownwardClosed b (g z)) (g' v) hg'pos]
          simp only [g', dif_pos hgvG, dif_pos hgwG, orderEmb_embIdx, hpgb]
      have hlt1 : F.card < n := fringe_rootChild_card_lt a hrfz
      have hlt2 : G.card < m := fringe_rootChild_card_lt b hrgz
      exact ih (F.card + G.card) (by omega) rfl hFpos hGpos
        (fringeTree a (f z)) (fringeTree b (g z)) (piece z) z hz_mem f' g' hf'_inj hg'_inj
        hf'0 hg'0 hpar'
    -- Assemble C.card ≤ 1 + ∑_{e ∈ M} rootedMax ... ≤ rootedMax a b.
    have hcard : C.card = 1 + (C.erase v₀).card := by
      have := 𝕊                         hv₀; omega
    rw [hcard, hpart, 𝓛                   hdisj, rootedMax_pos_eq hn hm a b]
    apply 𝔏                  
    have hsum_eq : ∑ z ∈ Z, rootedMax (fringeTree a (f z)) (fringeTree b (g z)) =
        ∑ e ∈ M, if _h : e.1 ∈ rootChildren a ∧ e.2 ∈ rootChildren b then
          rootedMax (fringeTree a e.1) (fringeTree b e.2) else 0 := by
      rw [𝓇               ]
      · refine 𝒦                rfl fun z hz => ?_
        rw [dif_pos ⟨(hZ_both z hz).2.1, (hZ_both z hz).2.2⟩]
      · intro z1 hz1 z2 hz2 heq
        exact hf_inj (hZ_sub hz1) (hZ_sub hz2) (congrArg Prod.fst heq)
    calc ∑ z ∈ Z, (piece z).card
        ≤ ∑ z ∈ Z, rootedMax (fringeTree a (f z)) (fringeTree b (g z)) := 𝒩                 hpiece_le
      _ = ∑ e ∈ M, if _h : e.1 ∈ rootChildren a ∧ e.2 ∈ rootChildren b then
            rootedMax (fringeTree a e.1) (fringeTree b e.2) else 0 := hsum_eq
      _ ≤ (allMatchings (rootChildren a) (rootChildren b)).sup
            (fun M => ∑ e ∈ M, if _h : e.1 ∈ rootChildren a ∧ e.2 ∈ rootChildren b then
              rootedMax (fringeTree a e.1) (fringeTree b e.2) else 0) :=
          𝓾             (f := fun M => ∑ e ∈ M, if _h : e.1 ∈ rootChildren a ∧ e.2 ∈ rootChildren b then
              rootedMax (fringeTree a e.1) (fringeTree b e.2) else 0) hM

/-- Orientation of any path in an embedded subtree starting from the minimum-label vertex. -/
lemma orient_from_min {n size : ℕ} (a : AttachmentChoices n) (T : SimpleGraph (Fin size))
    (left : Fin size ↪ Fin n) (hadj : ∀ i j, T.Adj i j ↔ Adjacent a (left i) (left j))
    (v₁ : Fin size) (hmin : ∀ w, (left v₁).val ≤ (left w).val) :
    ∀ {v : Fin size} (p : T.Walk v₁ v), p.IsPath →
      depth a (left v) = depth a (left v₁) + p.length ∧
      isAnc a (left v₁) (left v) = true ∧
      (v ≠ v₁ → ∃ w ∈ p.support, w ≠ v ∧ T.Adj w v ∧ 0 < (left v).val ∧ parent a (left v) = left w) := by
  intro v p
  induction p using SimpleGraph.Walk.concatRec with
  | Hnil =>
    intro _
    exact ⟨by simp, isAnc_refl a _, fun hne => absurd rfl hne⟩
  | Hconcat q h ih =>
    rename_i v₀ u w
    intro hp
    rw [SimpleGraph.Walk.concat_isPath_iff] at hp
    rcases hp with ⟨hq, hw_not_mem⟩
    obtain ⟨ih_dep, ih_anc, ih_pred⟩ := ih hmin hq
    have hadj_uw : Adjacent a (left u) (left w) := (hadj u w).mp h
    rw [adjacent_iff_parent] at hadj_uw
    have hstep : 0 < (left w).val ∧ parent a (left w) = left u := by
      rcases hadj_uw with ⟨hupos, hpu⟩ | hgood
      · exfalso
        by_cases hu1 : u = v₀
        · rw [hu1] at hupos hpu
          have hlt := parent_lt a (left v₀) hupos
          rw [hpu] at hlt
          have := hmin w
          omega
        · obtain ⟨x, hx_mem, _, _, _, hpx⟩ := ih_pred hu1
          have hwx : w = x := left.injective (hpu.symm.trans hpx)
          exact hw_not_mem (hwx ▸ hx_mem)
      · exact hgood
    have hu_mem : u ∈ (q.concat h).support := by
      rw [SimpleGraph.Walk.support_concat]
      exact 𝕔                    _ (SimpleGraph.Walk.end_mem_support q)
    have hu_ne : u ≠ w := fun heq => hw_not_mem (heq ▸ SimpleGraph.Walk.end_mem_support q)
    refine ⟨?_, ?_, fun _ => ⟨u, hu_mem, hu_ne, h, hstep.1, hstep.2⟩⟩
    · rw [depth_pos a (left w) hstep.1, hstep.2, ih_dep, SimpleGraph.Walk.length_concat]
      omega
    · exact isAnc_parent_of_isAnc a hstep.1 (hstep.2 ▸ ih_anc)

lemma orient_concat_last {n size : ℕ} (a : AttachmentChoices n) (T : SimpleGraph (Fin size))
    (left : Fin size ↪ Fin n) (hadj : ∀ i j, T.Adj i j ↔ Adjacent a (left i) (left j))
    (v₁ : Fin size) (hmin : ∀ w, (left v₁).val ≤ (left w).val)
    {u w : Fin size} (q : T.Walk v₁ u) (h : T.Adj u w) (hp : (q.concat h).IsPath) :
    0 < (left w).val ∧ parent a (left w) = left u := by
  rw [SimpleGraph.Walk.concat_isPath_iff] at hp
  rcases hp with ⟨hq, hw_not_mem⟩
  obtain ⟨_, _, ih_pred⟩ := orient_from_min a T left hadj v₁ hmin q hq
  have hadj_uw : Adjacent a (left u) (left w) := (hadj u w).mp h
  rw [adjacent_iff_parent] at hadj_uw
  rcases hadj_uw with ⟨hupos, hpu⟩ | hgood
  · exfalso
    by_cases hu1 : u = v₁
    · rw [hu1] at hupos hpu
      have hlt := parent_lt a (left v₁) hupos
      rw [hpu] at hlt
      have := hmin w
      omega
    · obtain ⟨x, hx_mem, _, _, _, hpx⟩ := ih_pred hu1
      have hwx : w = x := left.injective (hpu.symm.trans hpx)
      exact hw_not_mem (hwx ▸ hx_mem)
  · exact hgood

/-- Maximum rooted common subtree over all pairs of fringe subtrees of (a, b). -/
noncomputable def maxRootedFringe {n : ℕ} (a b : AttachmentChoices n) : ℕ :=
  (𝒜           ×ˢ 𝒜          ).sup fun p : Fin n × Fin n =>
    rootedMax (fringeTree a p.1) (fringeTree b p.2)

lemma rootedMax_fringeTree_le_maxRootedFringe {n : ℕ} (a b : AttachmentChoices n) (u v : Fin n) :
    rootedMax (fringeTree a u) (fringeTree b v) ≤ maxRootedFringe a b := by
  unfold maxRootedFringe
  have hmem : (u, v) ∈ (𝒜           : Finset (Fin n)) ×ˢ (𝒜           : Finset (Fin n)) :=
    𝓠.mpr                  ⟨𝒥               u, 𝒥               v⟩
  exact 𝓾             (f := fun p : Fin n × Fin n => rootedMax (fringeTree a p.1) (fringeTree b p.2)) hmem

lemma walk_append_concat {V : Type*} {G : SimpleGraph V} {u v w x : V}
    (p : G.Walk u v) (q : G.Walk v w) (h : G.Adj w x) :
    p.append (q.concat h) = (p.append q).concat h := by
  simp [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.append_assoc]

/-- Follow a rank-decreasing predecessor function until hitting a target list S. -/
noncomputable def followPred {α : Type*} [DecidableEq α] (S : List α) (rank : α → ℕ)
    (pred : ∀ v : α, v ∉ S → α) (hdec : ∀ v (hv : v ∉ S), rank (pred v hv) < rank v)
    (v : α) : α :=
  if hv : v ∈ S then v else followPred S rank pred hdec (pred v hv)
termination_by rank v
decreasing_by exact hdec v hv

lemma followPred_mem {α : Type*} [DecidableEq α] (S : List α) (rank : α → ℕ)
    (pred : ∀ v : α, v ∉ S → α) (hdec : ∀ v (hv : v ∉ S), rank (pred v hv) < rank v)
    (v : α) : followPred S rank pred hdec v ∈ S := by
  induction hk : rank v using 𝒪                       generalizing v with
  | _ k ih =>
    rw [followPred]
    split_ifs with hv
    · exact hv
    · exact ih (rank (pred v hv)) (by have := hdec v hv; omega) (pred v hv) rfl

lemma followPred_of_mem {α : Type*} [DecidableEq α] (S : List α) (rank : α → ℕ)
    (pred : ∀ v : α, v ∉ S → α) (hdec : ∀ v (hv : v ∉ S), rank (pred v hv) < rank v)
    {v : α} (hv : v ∈ S) : followPred S rank pred hdec v = v := by
  rw [followPred, dif_pos hv]

lemma followPred_of_notMem {α : Type*} [DecidableEq α] (S : List α) (rank : α → ℕ)
    (pred : ∀ v : α, v ∉ S → α) (hdec : ∀ v (hv : v ∉ S), rank (pred v hv) < rank v)
    {v : α} (hv : v ∉ S) :
    followPred S rank pred hdec v = followPred S rank pred hdec (pred v hv) := by
  rw [followPred, dif_neg hv]

/-- Unrooted-to-rooted path-cutting bridge:
    if a and b share an unrooted common subtree of size s, then s ≤ (height a + 1) * maxRootedFringe a b. -/
theorem unrooted_le_height_mul_maxRootedFringe {n size : ℕ} {a b : AttachmentChoices n}
    (hn : 0 < n) (hsub : HasCommonSubtree a b size) :
    size ≤ (height a + 1) * maxRootedFringe a b := by
  by_cases hs : size = 0
  · subst hs; simp
  have hspos : 0 < size := by omega
  rcases hsub with ⟨T, hconn, _, left, right, hleft, hright⟩
  have hne_univ : (𝒜           : Finset (Fin size)).Nonempty :=
    ⟨⟨0, hspos⟩, 𝒥               _⟩
  obtain ⟨v₁, _, hv₁_min⟩ := 𝓦                       𝒜           (fun v : Fin size => (left v).val) hne_univ
  obtain ⟨v₂, _, hv₂_min⟩ := 𝓦                       𝒜           (fun v : Fin size => (right v).val) hne_univ
  have hmin1 : ∀ w, (left v₁).val ≤ (left w).val := fun w => hv₁_min w (𝒥               w)
  have hmin2 : ∀ w, (right v₂).val ≤ (right w).val := fun w => hv₂_min w (𝒥               w)
  -- Take a simple path P from v₁ to v₂ in T.
  let Ppath := (hconn v₁ v₂).some.toPath
  let P : T.Walk v₁ v₂ := Ppath.val
  have hP : P.IsPath := Ppath.property
  have hP_len : P.length ≤ height a := by
    have hdep := (orient_from_min a T left hleft v₁ hmin1 P hP).1
    have hle := depth_le_height a (left v₂)
    omega
  -- Every v ≠ v₁ has an a-parent pred1 v in T.
  have hex_pred : ∀ v : Fin size, v ≠ v₁ →
      ∃ w : Fin size, T.Adj w v ∧ 0 < (left v).val ∧ parent a (left v) = left w := by
    intro v hvne
    let pv := (hconn v₁ v).some.toPath
    obtain ⟨w, _, _, hadj, hpos, hp⟩ := (orient_from_min a T left hleft v₁ hmin1 pv.val pv.property).2.2 hvne
    exact ⟨w, hadj, hpos, hp⟩
  let pred1 : ∀ v : Fin size, v ≠ v₁ → Fin size := fun v hv => Classical.choose (hex_pred v hv)
  have hpred1_spec : ∀ v (hv : v ≠ v₁),
      T.Adj (pred1 v hv) v ∧ 0 < (left v).val ∧ parent a (left v) = left (pred1 v hv) :=
    fun v hv => Classical.choose_spec (hex_pred v hv)
  have hpred1_lt : ∀ v (hv : v ≠ v₁), (left (pred1 v hv)).val < (left v).val := by
    intro v hv
    obtain ⟨_, hpos, hp⟩ := hpred1_spec v hv
    rw [← hp]
    exact parent_lt a (left v) hpos
  -- Project each vertex v along pred1 until hitting P.support, recording the path Q v : T.Walk (proj v) v.
  have hex_proj_aux : ∀ k : ℕ, ∀ v : Fin size, (left v).val = k →
      ∃ (s : Fin size) (hs : s ∈ P.support) (Q : T.Walk s v),
        Q.IsPath ∧
        (∀ x ∈ Q.support, (left x).val ≤ (left v).val) ∧
        (∀ x ∈ Q.support, x ∈ P.support → x = s) ∧
        isAnc a (left s) (left v) = true ∧
        isAnc b (right s) (right v) = true ∧
        (∀ hvnot : v ∉ P.support, ∃ w : Fin size,
          w = pred1 v (fun h => hvnot (h ▸ SimpleGraph.Walk.start_mem_support P)) ∧
          0 < (right v).val ∧ parent b (right v) = right w) := by
    intro k
    induction k using 𝒪                       with
    | _ k ih =>
      intro v hk
      by_cases hvP : v ∈ P.support
      · exact ⟨v, hvP, .nil, SimpleGraph.Walk.IsPath.nil,
          fun x hx => by simp at hx; subst hx; exact le_rfl,
          fun x hx _ => by simp at hx; exact hx,
          isAnc_refl a _, isAnc_refl b _, fun h => absurd hvP h⟩
      · have hvne1 : v ≠ v₁ := fun h => hvP (h ▸ SimpleGraph.Walk.start_mem_support P)
        let w := pred1 v hvne1
        obtain ⟨hadj_wv, hlvpos, hpa⟩ := hpred1_spec v hvne1
        have hlt : (left w).val < (left v).val := hpred1_lt v hvne1
        obtain ⟨s, hsP, Qw, hQw_path, hQw_le, hQw_inter, hQw_anca, hQw_ancb, _⟩ :=
          ih (left w).val (by omega) w rfl
        let Qv : T.Walk s v := Qw.concat hadj_wv
        have hv_not_Qw : v ∉ Qw.support := by
          intro hmem
          have := hQw_le v hmem
          omega
        have hQv_path : Qv.IsPath := (SimpleGraph.Walk.concat_isPath_iff hadj_wv).mpr ⟨hQw_path, hv_not_Qw⟩
        have hQv_le : ∀ x ∈ Qv.support, (left x).val ≤ (left v).val := by
          intro x hx
          rw [SimpleGraph.Walk.support_concat, 𝔗              ] at hx
          rcases hx with hx | hx
          · exact le_trans (hQw_le x hx) (le_of_lt hlt)
          · simp at hx; subst hx; exact le_rfl
        have hQv_inter : ∀ x ∈ Qv.support, x ∈ P.support → x = s := by
          intro x hx hxP
          rw [SimpleGraph.Walk.support_concat, 𝔗              ] at hx
          rcases hx with hx | hx
          · exact hQw_inter x hx hxP
          · simp at hx; subst hx; exact absurd hxP hvP
        -- Build the simple path W from v₂ to v via s: (P.dropUntil s hsP).reverse.append Qv.
        let R : T.Walk v₂ s := (P.dropUntil s hsP).reverse
        have hR_path : R.IsPath := (hP.dropUntil hsP).reverse
        have hR_sub : ∀ x ∈ R.support, x ∈ P.support := by
          intro x hx
          rw [SimpleGraph.Walk.support_reverse, 𝕒               ] at hx
          exact SimpleGraph.Walk.support_dropUntil_subset_support P hsP hx
        have hW_path : (R.append Qv).IsPath := by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, 𝕐                ]
          refine ⟨hR_path.support_nodup, hQv_path.support_nodup.tail, ?_⟩
          intro x hxR y hyQ hxy
          subst hxy
          have hxP : x ∈ P.support := hR_sub x hxR
          have hxQv : x ∈ Qv.support := 𝕓                    hyQ
          have hxs : x = s := hQv_inter x hxQv hxP
          subst hxs
          have hnodup := hQv_path.support_nodup
          have hcons : Qv.support = x :: Qv.support.tail := by cases Qv <;> rfl
          rw [hcons, 𝕏              ] at hnodup
          exact hnodup.1 hyQ
        have hWeq : R.append Qv = (R.append Qw).concat hadj_wv := walk_append_concat R Qw hadj_wv
        rw [hWeq] at hW_path
        obtain ⟨hrvpos, hpb⟩ := orient_concat_last b T right hright v₂ hmin2 (R.append Qw) hadj_wv hW_path
        refine ⟨s, hsP, Qv, hQv_path, hQv_le, hQv_inter, ?_, ?_, fun _ => ⟨w, rfl, hrvpos, hpb⟩⟩
        · exact isAnc_parent_of_isAnc a hlvpos (hpa ▸ hQw_anca)
        · exact isAnc_parent_of_isAnc b hrvpos (hpb ▸ hQw_ancb)
  have hex_proj := fun v => hex_proj_aux (left v).val v rfl
  -- Deterministic projection π : Fin size → Fin size defined via followPred.
  let predP : ∀ v : Fin size, v ∉ P.support → Fin size :=
    fun v hv => pred1 v (fun h => hv (h ▸ SimpleGraph.Walk.start_mem_support P))
  have hdecP : ∀ v (hv : v ∉ P.support), (left (predP v hv)).val < (left v).val := by
    intro v hv
    exact hpred1_lt v (fun h => hv (h ▸ SimpleGraph.Walk.start_mem_support P))
  let π : Fin size → Fin size := followPred P.support (fun v => (left v).val) predP hdecP
  have hπ_mem : ∀ v, π v ∈ P.support := followPred_mem P.support _ predP hdecP
  have hπ_onP : ∀ v ∈ P.support, π v = v := fun _ hv => followPred_of_mem P.support _ predP hdecP hv
  have hπ_step : ∀ v (hv : v ∉ P.support), π v = π (predP v hv) :=
    fun _ hv => followPred_of_notMem P.support _ predP hdecP hv
  have hπ_anc : ∀ v : Fin size,
      isAnc a (left (π v)) (left v) = true ∧ isAnc b (right (π v)) (right v) = true := by
    intro v
    induction hk : (left v).val using 𝒪                       generalizing v with
    | _ k ih =>
      by_cases hvP : v ∈ P.support
      · rw [hπ_onP v hvP]; exact ⟨isAnc_refl a _, isAnc_refl b _⟩
      · have hvne1 : v ≠ v₁ := fun h => hvP (h ▸ SimpleGraph.Walk.start_mem_support P)
        let w := pred1 v hvne1
        obtain ⟨_, hlvpos, hpa⟩ := hpred1_spec v hvne1
        have hlt : (left w).val < (left v).val := hpred1_lt v hvne1
        have hpb_ex : 0 < (right v).val ∧ parent b (right v) = right w := by
          obtain ⟨_, _, _, _, _, _, _, _, hb⟩ := hex_proj v
          obtain ⟨w', hw', hpos, hpb⟩ := hb hvP
          rw [hw'] at hpb
          exact ⟨hpos, hpb⟩
        obtain ⟨iha, ihb⟩ := ih (left w).val (by omega) w rfl
        rw [hπ_step v hvP]
        exact ⟨isAnc_parent_of_isAnc a hlvpos (hpa ▸ iha),
               isAnc_parent_of_isAnc b hpb_ex.1 (hpb_ex.2 ▸ ihb)⟩
  -- Now bound each fiber C_s = {v | π v = s} for s ∈ P.support.toFinset by maxRootedFringe a b.
  have hfiber_le : ∀ s ∈ P.support.toFinset,
      (𝒜.filter           (fun v : Fin size => π v = s)).card ≤ maxRootedFringe a b := by
    intro s hs
    have hsP : s ∈ P.support := 𝔒.mp                 hs
    let C := 𝒜.filter           (fun v : Fin size => π v = s)
    let F := fringe a (left s)
    let G := fringe b (right s)
    have hFpos : 0 < F.card := fringe_card_pos a (left s)
    have hGpos : 0 < G.card := fringe_card_pos b (right s)
    have hsC : s ∈ C := by simp [C, hπ_onP s hsP]
    have hC_mem : ∀ v ∈ C, left v ∈ F ∧ right v ∈ G := by
      intro v hv
      have hπv : π v = s := (𝒞.mp                 hv).2
      obtain ⟨ha, hb⟩ := hπ_anc v
      rw [hπv] at ha hb
      exact ⟨(mem_fringe a _ _).mpr ha, (mem_fringe b _ _).mpr hb⟩
    let f' : Fin size → Fin F.card := fun v =>
      if h : left v ∈ F then embIdx F (left v) h else ⟨0, hFpos⟩
    let g' : Fin size → Fin G.card := fun v =>
      if h : right v ∈ G then embIdx G (right v) h else ⟨0, hGpos⟩
    have hf'_inj : 𝓯         f' C := by
      intro v1 hv1 v2 hv2 heq
      have h1 := (hC_mem v1 hv1).1
      have h2 := (hC_mem v2 hv2).1
      simp only [f', dif_pos h1, dif_pos h2] at heq
      exact left.injective (by rw [← orderEmb_embIdx F h1, ← orderEmb_embIdx F h2, heq])
    have hg'_inj : 𝓯         g' C := by
      intro v1 hv1 v2 hv2 heq
      have h1 := (hC_mem v1 hv1).2
      have h2 := (hC_mem v2 hv2).2
      simp only [g', dif_pos h1, dif_pos h2] at heq
      exact right.injective (by rw [← orderEmb_embIdx G h1, ← orderEmb_embIdx G h2, heq])
    have hf'0 : f' s = ⟨0, hFpos⟩ := by
      have hmem : left s ∈ F := self_mem_fringe a (left s)
      simp only [f']
      rw [dif_pos hmem]
      apply (F.orderEmbOfFin rfl).injective
      rw [orderEmb_embIdx, orderEmb_zero_eq_of_min F hmem
        (fun w hw => isAnc_le a (left s) w ((mem_fringe a _ _).mp hw)) hFpos]
    have hg'0 : g' s = ⟨0, hGpos⟩ := by
      have hmem : right s ∈ G := self_mem_fringe b (right s)
      simp only [g']
      rw [dif_pos hmem]
      apply (G.orderEmbOfFin rfl).injective
      rw [orderEmb_embIdx, orderEmb_zero_eq_of_min G hmem
        (fun w hw => isAnc_le b (right s) w ((mem_fringe b _ _).mp hw)) hGpos]
    have hpar' : ∀ v ∈ C, v ≠ s →
        ∃ w ∈ C, 0 < (f' v).val ∧ parent (fringeTree a (left s)) (f' v) = f' w ∧
                 0 < (g' v).val ∧ parent (fringeTree b (right s)) (g' v) = g' w := by
      intro v hv hvnes
      have hπv : π v = s := (𝒞.mp                 hv).2
      have hvnotP : v ∉ P.support := fun hvP => hvnes ((hπ_onP v hvP).symm.trans hπv)
      have hvne1 : v ≠ v₁ := fun h => hvnotP (h ▸ SimpleGraph.Walk.start_mem_support P)
      let w := pred1 v hvne1
      obtain ⟨_, _, hpa⟩ := hpred1_spec v hvne1
      have hpb_ex : 0 < (right v).val ∧ parent b (right v) = right w := by
        obtain ⟨_, _, _, _, _, _, _, _, hb⟩ := hex_proj v
        obtain ⟨w', hw', hpos, hpb⟩ := hb hvnotP
        rw [hw'] at hpb
        exact ⟨hpos, hpb⟩
      have hwC : w ∈ C := by
        simp only [C, 𝒞                , 𝒥              , true_and]
        rw [← hπ_step v hvnotP, hπv]
      have hf'pos : 0 < (f' v).val := by
        by_contra h0
        exact hvnes (hf'_inj hv hsC (Fin.ext (by rw [hf'0]; simp; omega)))
      have hg'pos : 0 < (g' v).val := by
        by_contra h0
        exact hvnes (hg'_inj hv hsC (Fin.ext (by rw [hg'0]; simp; omega)))
      refine ⟨w, hwC, hf'pos, ?_, hg'pos, ?_⟩
      · apply (F.orderEmbOfFin rfl).injective
        rw [fringeTree, restrictTree_parent a F (fringe_isDownwardClosed a (left s)) (f' v) hf'pos]
        simp only [f', dif_pos (hC_mem v hv).1, dif_pos (hC_mem w hwC).1, orderEmb_embIdx, hpa]
        rfl
      · apply (G.orderEmbOfFin rfl).injective
        rw [fringeTree, restrictTree_parent b G (fringe_isDownwardClosed b (right s)) (g' v) hg'pos]
        simp only [g', dif_pos (hC_mem v hv).2, dif_pos (hC_mem w hwC).2, orderEmb_embIdx, hpb_ex.2]
    exact le_trans (card_le_rootedMax hFpos hGpos (fringeTree a (left s)) (fringeTree b (right s))
      C s hsC f' g' hf'_inj hg'_inj hf'0 hg'0 hpar')
      (rootedMax_fringeTree_le_maxRootedFringe a b (left s) (right s))
  -- Sum over all s ∈ P.support.toFinset.
  have hpart_univ : (𝒜           : Finset (Fin size)) =
      P.support.toFinset.biUnion (fun s => 𝒜.filter           fun v : Fin size => π v = s) := by
    ext v
    simp only [𝒥              , 𝓁                 , 𝔒                , 𝒞                ,
      true_and, true_iff]
    exact ⟨π v, hπ_mem v, rfl⟩
  have hdisj_univ : 𝓅                    (P.support.toFinset : Set (Fin size))
      (fun s => 𝒜.filter           fun v : Fin size => π v = s) := by
    intro s1 _ s2 _ hne
    change Disjoint _ _
    rw [𝒸                   ]
    intro v hv1 hv2
    simp only [𝒞                ] at hv1 hv2
    exact hne (hv1.2.symm.trans hv2.2)
  have hPcard : P.support.toFinset.card ≤ height a + 1 := by
    calc P.support.toFinset.card ≤ P.support.length := 𝕎                     P.support
      _ = P.length + 1 := SimpleGraph.Walk.length_support P
      _ ≤ height a + 1 := Nat.add_le_add_right hP_len 1
  calc size = (𝒜           : Finset (Fin size)).card := (𝓂                size).symm
    _ = ∑ s ∈ P.support.toFinset, (𝒜.filter           (fun v : Fin size => π v = s)).card := by
        conv_lhs => rw [hpart_univ, 𝓛                   hdisj_univ]
    _ ≤ ∑ _s ∈ P.support.toFinset, maxRootedFringe a b := 𝒩                 hfiber_le
    _ = P.support.toFinset.card * maxRootedFringe a b := by rw [𝒬               , smul_eq_mul]
    _ ≤ (height a + 1) * maxRootedFringe a b := 𝔍                    _ hPcard

/-! ## Section 5: L2 Bound, Anti-Concentration, and Rooted Moment Contraction -/

/-- Fourth root on ℝ using iterated Real.sqrt (avoids Real.rpow). -/
noncomputable def qroot (x : ℝ) : ℝ := 𝒢         (𝒢         x)

lemma qroot_nonneg (x : ℝ) : 0 ≤ qroot x := 𝓃                _

lemma qroot_pos {x : ℝ} (hx : 0 < x) : 0 < qroot x :=
  𝓎.mpr             (𝓎.mpr             hx)

lemma qroot_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    qroot (x * y) = qroot x * qroot y := by
  unfold qroot
  rw [𝓔             hx, 𝓔             (𝓃                x)]

lemma qroot_div {x y : ℝ} (hx : 0 ≤ x) :
    qroot (x / y) = qroot x / qroot y := by
  unfold qroot
  rw [𝓳             hx, 𝓳             (𝓃                x)]

lemma qroot_sq {x : ℝ} (hx : 0 ≤ x) : (qroot x) ^ 2 = 𝒢         x :=
  𝒿            (𝓃                x)

lemma qroot_pow_four {x : ℝ} (hx : 0 ≤ x) : (qroot x) ^ 4 = x := by
  have h1 : (qroot x) ^ 4 = ((qroot x) ^ 2) ^ 2 := by ring
  rw [h1, qroot_sq hx, 𝒿            hx]

lemma qroot_le_one {x : ℝ} (hx : x ≤ 1) : qroot x ≤ 1 := by
  unfold qroot
  have h1 : 𝒢         x ≤ 1 := 𝓧.mpr                hx
  exact 𝓧.mpr                h1

lemma qroot_one : qroot 1 = 1 := by simp [qroot]

/-- Scaling function x^(r - 1/4) for x ≥ 0 and r ≥ 1, expressed via pow and sqrt. -/
noncomputable def scalePow (r : ℕ) (x : ℝ) : ℝ :=
  x ^ (r - 1) * 𝒢         x * qroot x

lemma scalePow_nonneg (r : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ scalePow r x :=
  mul_nonneg (mul_nonneg (pow_nonneg hx _) (𝓃                _)) (qroot_nonneg _)

lemma scalePow_pos (r : ℕ) {x : ℝ} (hx : 0 < x) : 0 < scalePow r x :=
  mul_pos (mul_pos (pow_pos hx _) (𝓎.mpr             hx)) (qroot_pos hx)

lemma one_le_scalePow (r : ℕ) {x : ℝ} (hx : 1 ≤ x) : 1 ≤ scalePow r x := by
  unfold scalePow
  have h1 : (1 : ℝ) ≤ x ^ (r - 1) := one_le_pow₀ hx
  have h2 : (1 : ℝ) ≤ 𝒢         x := by rw [← 𝓲            ]; exact 𝓐                 hx
  have h3 : (1 : ℝ) ≤ qroot x := by unfold qroot; rw [← 𝓲            ]; exact 𝓐                 h2
  have h12 : (1 : ℝ) ≤ x ^ (r - 1) * 𝒢         x := by nlinarith
  nlinarith

lemma scalePow_mul (r : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    scalePow r (x * y) = scalePow r x * scalePow r y := by
  unfold scalePow
  rw [mul_pow, 𝓔             hx, qroot_mul hx hy]
  ring

lemma scalePow_div (r : ℕ) {x y : ℝ} (hx : 0 ≤ x) :
    scalePow r (x / y) = scalePow r x / scalePow r y := by
  unfold scalePow
  rw [div_pow, 𝓳             hx, qroot_div hx]
  ring

/-- Key weight cancellation for even exponent p = 2*r:
    scalePow r (ni * mj) / (√((ni/n)*(mj/m)))^(2*r - 1) = scalePow r (n * m) * q(ni/n) * q(mj/m). -/
lemma scalePow_div_weight_pow {r : ℕ} (hr : 1 ≤ r) {n m ni mj : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hni : 0 < ni) (hmj : 0 < mj) :
    scalePow r (ni * mj) / (𝒢         ((ni / n) * (mj / m))) ^ (2 * r - 1) =
      scalePow r (n * m) * qroot (ni / n) * qroot (mj / m) := by
  have hw_pos : 0 < 𝒢         ((ni / n) * (mj / m)) :=
    𝓎.mpr             (mul_pos (div_pos hni hn) (div_pos hmj hm))
  rw [div_eq_iff (pow_ne_zero _ hw_pos.ne')]
  have hpow : 2 * r - 1 = 2 * (r - 1) + 1 := by omega
  rw [hpow, pow_succ, pow_mul, 𝒿            (mul_nonneg (div_pos hni hn).le (div_pos hmj hm).le)]
  have hfrac : (ni / n) * (mj / m) = (ni * mj) / (n * m) := by ring
  rw [hfrac, 𝓳             (mul_pos hni hmj).le]
  have hq : qroot (n * m) * qroot (ni / n) * qroot (mj / m) = qroot (ni * mj) := by
    rw [← qroot_mul (mul_pos hn hm).le (div_pos hni hn).le,
        ← qroot_mul (mul_nonneg (mul_pos hn hm).le (div_pos hni hn).le) (div_pos hmj hm).le]
    congr 1
    field_simp
  unfold scalePow
  have hnm : n * m ≠ 0 := (mul_pos hn hm).ne'
  have hsqrt_nm : 𝒢         (n * m) ≠ 0 := (𝓎.mpr             (mul_pos hn hm)).ne'
  calc (ni * mj) ^ (r - 1) * 𝒢         (ni * mj) * qroot (ni * mj)
      = (ni * mj) ^ (r - 1) * 𝒢         (ni * mj) * (qroot (n * m) * qroot (ni / n) * qroot (mj / m)) := by
          rw [hq]
    _ = (n * m) ^ (r - 1) * 𝒢         (n * m) * qroot (n * m) * qroot (ni / n) * qroot (mj / m) *
          (((ni * mj) / (n * m)) ^ (r - 1) * (𝒢         (ni * mj) / 𝒢         (n * m))) := by
          rw [div_pow]
          field_simp

/-- Discrete Cauchy-Schwarz: (∑ x ∈ s, f x)^2 ≤ s.card * ∑ x ∈ s, (f x)^2. -/
lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have hnonneg : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    𝒹                 fun x _ => 𝒹                 fun y _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    have h1 : ∀ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
        (s.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, (f y) ^ 2 := by
      intro x _
      have hsub : ∀ y : ι, (f x - f y) ^ 2 = (f x) ^ 2 - 2 * f x * f y + (f y) ^ 2 := fun y => by ring
      simp_rw [hsub, 𝒶                     , 𝓨                     , 𝒬               , nsmul_eq_mul,
        ← 𝒱             ]
    rw [𝒦                rfl h1, 𝒶                     , 𝓨                     ,
      ← 𝒱             , 𝒬               , nsmul_eq_mul]
    have h2 : ∑ x ∈ s, 2 * f x * ∑ y ∈ s, f y = 2 * (∑ x ∈ s, f x) ^ 2 := by
      rw [← 𝓜             , ← 𝒱             ]; ring
    rw [h2]; ring
  linarith

/-- Weighted Jensen inequality for power p ≥ 1:
    (∑ i ∈ I, x i)^p ≤ (∑ i ∈ I, w i)^(p - 1) * ∑ i ∈ I, (x i)^p / (w i)^(p - 1). -/
lemma weighted_jensen_pow {ι : Type*} (I : Finset ι) (p : ℕ) (hp : 1 ≤ p)
    (w x : ι → ℝ) (hw : ∀ i ∈ I, 0 < w i) (hx : ∀ i ∈ I, 0 ≤ x i) :
    (∑ i ∈ I, x i) ^ p ≤ (∑ i ∈ I, w i) ^ (p - 1) * ∑ i ∈ I, (x i) ^ p / (w i) ^ (p - 1) := by
  by_cases hI : I = ∅
  · subst hI
    have hp0 : p ≠ 0 := by omega
    simp [zero_pow hp0]
  have hne : I.Nonempty := 𝔳.mpr                            hI
  have hW : 0 < ∑ i ∈ I, w i := 𝔫              hw hne
  let W := ∑ i ∈ I, w i
  have hconv := (convexOn_pow p).map_sum_le (t := I)
    (w := fun i => w i / W) (p := fun i => x i / w i)
    (fun i hi => div_nonneg (hw i hi).le hW.le)
    (by rw [← 𝒽             , div_self hW.ne'])
    (fun i hi => Set.mem_Ici.mpr (div_nonneg (hx i hi) (hw i hi).le))
  simp only [smul_eq_mul] at hconv
  have hlhs : ∑ i ∈ I, (w i / W) * (x i / w i) = (∑ i ∈ I, x i) / W := by
    rw [𝒽             ]
    refine 𝒦                rfl fun i hi => ?_
    have hwi : w i ≠ 0 := (hw i hi).ne'
    field_simp
  have hrhs : ∑ i ∈ I, (w i / W) * (x i / w i) ^ p =
      (1 / W) * ∑ i ∈ I, (x i) ^ p / (w i) ^ (p - 1) := by
    rw [𝒱             ]
    refine 𝒦                rfl fun i hi => ?_
    have hwi : w i ≠ 0 := (hw i hi).ne'
    have hW_ne : W ≠ 0 := hW.ne'
    have hp1 : p = (p - 1) + 1 := by omega
    rw [div_pow]
    have hwp : w i ^ p = w i ^ (p - 1) * w i := by conv_lhs => rw [hp1, pow_succ]
    rw [hwp]
    field_simp
  rw [hlhs, hrhs, div_pow] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (pow_nonneg hW.le p)
  have hW_ne : W ≠ 0 := hW.ne'
  have hWp : W ^ p = W * W ^ (p - 1) := by
    have hp1 : p = (p - 1) + 1 := by omega
    conv_lhs => rw [hp1, pow_succ]
    ring
  have h1 : W ^ p * ((∑ i ∈ I, x i) ^ p / W ^ p) = (∑ i ∈ I, x i) ^ p := by
    field_simp
  have h2 : W ^ p * ((1 / W) * ∑ i ∈ I, (x i) ^ p / (w i) ^ (p - 1)) =
      W ^ (p - 1) * ∑ i ∈ I, (x i) ^ p / (w i) ^ (p - 1) := by
    rw [hWp]; field_simp
  linarith

/-- Bernoulli's inequality: 1 - k*δ ≤ (1 - δ)^k for 0 ≤ δ ≤ 1. -/
lemma bernoulli_sub {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℝ) * δ ≤ (1 - δ) ^ k
  | 0 => by simp
  | k + 1 => by
    have ih := bernoulli_sub h0 h1 k
    rw [pow_succ]
    have h2 : (1 - (k : ℝ) * δ) * (1 - δ) ≤ (1 - δ) ^ k * (1 - δ) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    push_cast
    nlinarith [sq_nonneg δ]

/-- Elementary inequality (1 + z)^p ≤ (3/2) * z^p + (3*p)^(p - 1) for z ≥ 0 and p ≥ 1. -/
lemma one_add_pow_le {p : ℕ} (hp : 1 ≤ p) {z : ℝ} (hz : 0 ≤ z) :
    (1 + z) ^ p ≤ (3 / 2 : ℝ) * z ^ p + (3 * (p : ℝ)) ^ (p - 1) := by
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  let δ : ℝ := 1 / (3 * (p : ℝ))
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    dsimp [δ]
    rw [div_lt_one (by linarith)]
    linarith
  have h2 := weighted_jensen_pow (𝒜           : Finset Bool) p hp
    (fun b => if b then δ else 1 - δ)
    (fun b => if b then 1 else z)
    (fun b _ => by cases b <;> simp <;> linarith)
    (fun b _ => by cases b <;> simp [hz])
  simp only [𝔥               , ite_true, 𝔑                 , ite_false] at h2
  have hsumw : δ + (1 - δ) = 1 := by ring
  rw [hsumw, one_pow, one_mul, one_pow] at h2
  have hbern : (2 / 3 : ℝ) ≤ (1 - δ) ^ (p - 1) := by
    have hb := bernoulli_sub hδ0.le hδ1.le (p - 1)
    have hle : ((p - 1 : ℕ) : ℝ) * δ ≤ 1 / 3 := by
      have hp1 : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast 𝓢          p 1
      dsimp [δ]
      calc ((p - 1 : ℕ) : ℝ) * (1 / (3 * (p : ℝ)))
          ≤ (p : ℝ) * (1 / (3 * (p : ℝ))) := mul_le_mul_of_nonneg_right hp1 (by positivity)
        _ = 1 / 3 := by field_simp
    linarith
  have h1 : 1 / δ ^ (p - 1) = (3 * (p : ℝ)) ^ (p - 1) := by
    dsimp [δ]
    rw [one_div, one_div, inv_pow, inv_inv]
  have h3 : z ^ p / (1 - δ) ^ (p - 1) ≤ (3 / 2 : ℝ) * z ^ p := by
    have hpos_den : 0 < (1 - δ) ^ (p - 1) := pow_pos (by linarith) _
    rw [div_le_iff₀ hpos_den]
    have hzp : 0 ≤ z ^ p := pow_nonneg hz p
    nlinarith
  linarith

/-- Root-branch 1/4-moment sum S(a) = ∑_{r ∈ rootChildren a} ((fringe a r).card / n)^(1/4). -/
noncomputable def branchSum {n : ℕ} (a : AttachmentChoices n) : ℝ :=
  ∑ r ∈ rootChildren a, qroot (((fringe a r).card : ℝ) / (n : ℝ))

lemma branchSum_nonneg {n : ℕ} (a : AttachmentChoices n) : 0 ≤ branchSum a :=
  𝒹                 fun _ _ => qroot_nonneg _

lemma branchSum_one (a : AttachmentChoices 1) : branchSum a = 0 := by
  have hempty : rootChildren a = ∅ := by
    ext v
    simp only [mem_rootChildren, 𝔲                  , iff_false, not_and]
    intro hpos
    have := v.isLt
    omega
  simp [branchSum, hempty]

lemma one_mem_rootChildren {n : ℕ} (hn : 1 < n) (a : AttachmentChoices n) :
    (⟨1, hn⟩ : Fin n) ∈ rootChildren a := by
  rw [mem_rootChildren]
  refine ⟨by simp, ?_⟩
  simp only [parent, dif_pos (show 0 < (⟨1, hn⟩ : Fin n).val by simp)]
  have hlt := (a ⟨0, by omega⟩).isLt
  omega

/-- Exact decomposition of branchSum under Branch-1 peeling for n ≥ 2. -/
lemma branchSum_peel_one {n : ℕ} (hn : 1 < n) (a : AttachmentChoices n) :
    branchSum a =
      qroot (((fringe a ⟨1, hn⟩).card : ℝ) / (n : ℝ)) +
      qroot ((((𝒜           \ fringe a ⟨1, hn⟩).card : ℕ) : ℝ) / (n : ℝ)) *
        branchSum (compTreeOne hn a) := by
  let Fc := 𝒜           \ fringe a ⟨1, hn⟩
  have h0not : (⟨0, by omega⟩ : Fin n) ∉ fringe a ⟨1, hn⟩ := by
    intro h0
    have hle := isAnc_le a ⟨1, hn⟩ ⟨0, by omega⟩ ((mem_fringe a _ _).mp h0)
    exact absurd hle (by simp)
  have h0mem : (⟨0, by omega⟩ : Fin n) ∈ Fc := 𝒵.mpr                ⟨𝒥               _, h0not⟩
  have hFcpos : 0 < Fc.card := 𝓙.mpr               ⟨_, h0mem⟩
  have he0 : Fc.orderEmbOfFin rfl ⟨0, hFcpos⟩ = ⟨0, by omega⟩ :=
    orderEmb_zero_eq_of_min Fc h0mem (fun w _ => by simp [Fin.le_def]) hFcpos
  have h1mem : (⟨1, hn⟩ : Fin n) ∈ rootChildren a := one_mem_rootChildren hn a
  unfold branchSum
  rw [← 𝔅                    _ _ h1mem]
  congr 1
  rw [𝒱             ]
  -- Bijection between rootChildren (compTreeOne hn a) and (rootChildren a).erase ⟨1, hn⟩ via Fc.orderEmbOfFin rfl.
  symm
  refine 𝔖              (fun j _ => Fc.orderEmbOfFin rfl j) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_rootChildren] at hj
    have hgt : Fc.orderEmbOfFin rfl ⟨0, hFcpos⟩ < Fc.orderEmbOfFin rfl j :=
      (Fc.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def, hj.1])
    rw [he0] at hgt
    have hp : parent a (Fc.orderEmbOfFin rfl j) = ⟨0, by omega⟩ := by
      rw [← restrictTree_parent a Fc (compl_fringe_one_isDownwardClosed hn a) j hj.1]
      have hp0 : parent (compTreeOne hn a) j = ⟨0, hFcpos⟩ := Fin.ext hj.2
      rw [compTreeOne] at hp0
      rw [hp0, he0]
    have hne1 : Fc.orderEmbOfFin rfl j ≠ ⟨1, hn⟩ := by
      intro h1
      have hmem := 𝒷                        Fc rfl j
      rw [h1] at hmem
      exact (𝒵.mp                hmem).2 (self_mem_fringe a _)
    exact 𝒯.mpr                ⟨hne1, (mem_rootChildren a _).mpr ⟨hgt, by rw [hp]⟩⟩
  · intro j1 _ j2 _ heq
    exact (Fc.orderEmbOfFin rfl).injective heq
  · intro r hr
    rcases 𝒯.mp                hr with ⟨hrne1, hrR⟩
    have hr_notF : r ∉ fringe a ⟨1, hn⟩ := by
      intro hmem
      have hrb1 := ((mem_fringe_rootChild_iff a h1mem r).mp hmem).2
      obtain ⟨hrpos, hpr0⟩ := (mem_rootChildren a r).mp hrR
      have hrb2 : rootBranch a r = r := by rw [rootBranch_of_pos a r hrpos, if_pos hpr0]
      exact hrne1 (hrb2.symm.trans hrb1)
    have hrFc : r ∈ Fc := 𝒵.mpr                ⟨𝒥               _, hr_notF⟩
    refine ⟨embIdx Fc r hrFc, ?_, orderEmb_embIdx Fc hrFc⟩
    rw [mem_rootChildren]
    have hrpos : 0 < r.val := ((mem_rootChildren a r).mp hrR).1
    have hjpos : 0 < (embIdx Fc r hrFc).val := by
      by_contra h0
      have hj0 : embIdx Fc r hrFc = ⟨0, hFcpos⟩ := Fin.ext (by simp; omega)
      have heq := orderEmb_embIdx Fc hrFc
      rw [hj0, he0] at heq
      have := congrArg Fin.val heq; simp at this; omega
    refine ⟨hjpos, ?_⟩
    have hp := restrictTree_parent a Fc (compl_fringe_one_isDownwardClosed hn a) (embIdx Fc r hrFc) hjpos
    rw [orderEmb_embIdx] at hp
    have hpr : parent a r = ⟨0, by omega⟩ := Fin.ext ((mem_rootChildren a r).mp hrR).2
    rw [hpr, ← he0] at hp
    have hp0 := (Fc.orderEmbOfFin rfl).injective hp
    exact congrArg Fin.val hp0
  · intro j hj
    -- Show (fringe (compTreeOne hn a) j).card = (fringe a (Fc.orderEmbOfFin rfl j)).card.
    have hcard_eq : (fringe (compTreeOne hn a) j).card = (fringe a (Fc.orderEmbOfFin rfl j)).card := by
      refine 𝔓               (fun w _ => Fc.orderEmbOfFin rfl w) ?_ ?_ ?_
      · intro w hw
        rw [mem_fringe] at hw ⊢
        rw [compTreeOne, restrictTree_isAnc] at hw
        exact hw
      · intro w1 _ w2 _ heq
        exact (Fc.orderEmbOfFin rfl).injective heq
      · intro x hx
        have hr_mem : Fc.orderEmbOfFin rfl j ∈ (rootChildren a).erase ⟨1, hn⟩ := by
          rw [mem_rootChildren] at hj
          have hgt : Fc.orderEmbOfFin rfl ⟨0, hFcpos⟩ < Fc.orderEmbOfFin rfl j :=
            (Fc.orderEmbOfFin rfl).strictMono (by simp [Fin.lt_def, hj.1])
          rw [he0] at hgt
          have hp : parent a (Fc.orderEmbOfFin rfl j) = ⟨0, by omega⟩ := by
            rw [← restrictTree_parent a Fc (compl_fringe_one_isDownwardClosed hn a) j hj.1]
            have hp0 : parent (compTreeOne hn a) j = ⟨0, hFcpos⟩ := Fin.ext hj.2
            rw [compTreeOne] at hp0
            rw [hp0, he0]
          have hne1 : Fc.orderEmbOfFin rfl j ≠ ⟨1, hn⟩ := by
            intro h1
            have hmem := 𝒷                        Fc rfl j
            rw [h1] at hmem
            exact (𝒵.mp                hmem).2 (self_mem_fringe a _)
          exact 𝒯.mpr                ⟨hne1, (mem_rootChildren a _).mpr ⟨hgt, by rw [hp]⟩⟩
        have hx_notF : x ∉ fringe a ⟨1, hn⟩ := by
          intro hx1
          have hrb1 := ((mem_fringe_rootChild_iff a h1mem x).mp hx1).2
          have hrb2 := ((mem_fringe_rootChild_iff a (𝒲                       hr_mem) x).mp hx).2
          exact (𝒯.mp                hr_mem).1 (hrb2.symm.trans hrb1)
        have hxFc : x ∈ Fc := 𝒵.mpr                ⟨𝒥               _, hx_notF⟩
        refine ⟨embIdx Fc x hxFc, ?_, orderEmb_embIdx Fc hxFc⟩
        rw [mem_fringe, compTreeOne, restrictTree_isAnc, orderEmb_embIdx]
        exact (mem_fringe a _ _).mp hx
    rw [hcard_eq, ← qroot_mul (by positivity) (by positivity)]
    congr 1
    have hFc_pos_r : ((𝒜           \ fringe a ⟨1, hn⟩).card : ℝ) ≠ 0 := by exact_mod_cast hFcpos.ne'
    field_simp

/-- Linear upper bound on √x: √x ≤ (3/4)*x + 1/3 for all x ≥ 0. -/
lemma sqrt_le_linear {x : ℝ} (hx : 0 ≤ x) : 𝒢         x ≤ (3 / 4 : ℝ) * x + 1 / 3 := by
  have h1 : 0 ≤ (3 / 4 : ℝ) * x + 1 / 3 := by linarith
  rw [← 𝕌            h1]
  apply 𝓐                
  nlinarith [sq_nonneg ((3 / 4 : ℝ) * x - 1 / 3)]

/-- Uniform L2 bound on branchSum: ∑ a : AttachmentChoices n, (branchSum a)^2 ≤ 49 * (n - 1)!. -/
theorem sum_branchSum_sq_le :
    ∀ n : ℕ, 1 ≤ n →
      ∑ a : AttachmentChoices n, (branchSum a) ^ 2 ≤ 49 * ((n - 1).factorial : ℝ) := by
  intro n
  induction n using 𝒪                       with
  | _ n ih =>
    intro hn1
    by_cases h1 : n = 1
    · subst h1
      simp [branchSum_one]
    have hn : 1 < n := by omega
    -- Partition AttachmentChoices n by k = (fringe a 1).card ∈ Icc 1 (n - 1).
    have hpart : (𝒜           : Finset (AttachmentChoices n)) =
        (𝒻          1 (n - 1)).biUnion fun k =>
          𝒜.filter           fun a : AttachmentChoices n => (fringe a ⟨1, hn⟩).card = k := by
      ext a
      simp only [𝒥              , 𝓁                 , 𝓆             , 𝒞                ,
        true_and, true_iff]
      have hpos : 1 ≤ (fringe a ⟨1, hn⟩).card := fringe_card_pos a ⟨1, hn⟩
      have hlt : (fringe a ⟨1, hn⟩).card < n := fringe_rootChild_card_lt a (one_mem_rootChildren hn a)
      exact ⟨(fringe a ⟨1, hn⟩).card, ⟨hpos, by omega⟩, rfl⟩
    have hdisj : 𝓅                    (𝒻          1 (n - 1) : Set ℕ)
        (fun k => 𝒜.filter           fun a : AttachmentChoices n => (fringe a ⟨1, hn⟩).card = k) := by
      intro k1 _ k2 _ hne
      change Disjoint _ _
      rw [𝒸                   ]
      intro a ha1 ha2
      simp only [𝒞                ] at ha1 ha2
      exact hne (ha1.2.symm.trans ha2.2)
    -- Bound each k-slice using (u + v)^2 ≤ 5*u^2 + (5/4)*v^2.
    have hslice : ∀ k ∈ 𝒻          1 (n - 1),
        ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => (fringe a ⟨1, hn⟩).card = k),
          (branchSum a) ^ 2 ≤
          ((n - 2).factorial : ℝ) * (5 + (5 / 4 : ℝ) * 49 * ((3 / 4 : ℝ) * (((n - k : ℕ) : ℝ) / (n : ℝ)) + 1 / 3)) := by
      intro k hk
      rw [𝓆             ] at hk
      have hterm : ∀ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => (fringe a ⟨1, hn⟩).card = k),
          (branchSum a) ^ 2 ≤
            5 + (5 / 4 : ℝ) * 𝒢         (((n - k : ℕ) : ℝ) / (n : ℝ)) *
              (branchSum (compTreeOne hn a)) ^ 2 := by
        intro a ha
        have hka : (fringe a ⟨1, hn⟩).card = k := (𝒞.mp                 ha).2
        have hccard : (𝒜           \ fringe a ⟨1, hn⟩).card = n - k := by
          rw [𝓸                , 𝓷                , 𝒴               , 𝓂               , hka]
        have hqcc : qroot ((((𝒜           \ fringe a ⟨1, hn⟩).card : ℕ) : ℝ) / (n : ℝ)) =
            qroot (((n - k : ℕ) : ℝ) / (n : ℝ)) := by rw [hccard]
        rw [branchSum_peel_one hn a, hka, hqcc]
        let u := qroot ((k : ℝ) / (n : ℝ))
        let v := qroot (((n - k : ℕ) : ℝ) / (n : ℝ)) * branchSum (compTreeOne hn a)
        have hu1 : u ≤ 1 := qroot_le_one (by rw [div_le_one (by positivity)]; exact_mod_cast (by omega : k ≤ n))
        have hu0 : 0 ≤ u := qroot_nonneg _
        have husq : u ^ 2 ≤ 1 := by nlinarith
        have hqsq : (qroot (((n - k : ℕ) : ℝ) / (n : ℝ))) ^ 2 = 𝒢         (((n - k : ℕ) : ℝ) / (n : ℝ)) :=
          qroot_sq (by positivity)
        have hvsq : v ^ 2 = 𝒢         (((n - k : ℕ) : ℝ) / (n : ℝ)) * (branchSum (compTreeOne hn a)) ^ 2 := by
          dsimp [v]; rw [mul_pow, hqsq]
        have ham : (u + v) ^ 2 ≤ 5 * u ^ 2 + (5 / 4 : ℝ) * v ^ 2 := by
          nlinarith [sq_nonneg (2 * u - v / 2)]
        calc (u + v) ^ 2 ≤ 5 * u ^ 2 + (5 / 4 : ℝ) * v ^ 2 := ham
          _ ≤ 5 + (5 / 4 : ℝ) * (𝒢         (((n - k : ℕ) : ℝ) / (n : ℝ)) * (branchSum (compTreeOne hn a)) ^ 2) := by
              rw [hvsq]; linarith
          _ = _ := by ring
      have hsum_comp : ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => (fringe a ⟨1, hn⟩).card = k),
          (branchSum (compTreeOne hn a)) ^ 2 ≤ 49 * ((n - 2).factorial : ℝ) := by
        have hfac_pos : (0 : ℝ) < ((n - k - 1).factorial : ℝ) := by exact_mod_cast 𝓌                 _
        have hcomp := sum_compTreeOne_given_size hn k hk.1 hk.2 (fun _ t => (branchSum t) ^ 2)
        have hih := ih (n - k) (by omega) (by omega)
        have hmul : ((n - k - 1).factorial : ℝ) *
            ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => (fringe a ⟨1, hn⟩).card = k),
              (branchSum (compTreeOne hn a)) ^ 2 ≤
            ((n - k - 1).factorial : ℝ) * (49 * ((n - 2).factorial : ℝ)) := by
          rw [hcomp]
          calc ((n - 2).factorial : ℝ) * ∑ t : AttachmentChoices (n - k), (branchSum t) ^ 2
              ≤ ((n - 2).factorial : ℝ) * (49 * ((n - k - 1).factorial : ℝ)) :=
                mul_le_mul_of_nonneg_left hih (by positivity)
            _ = _ := by ring
        exact le_of_mul_le_mul_left hmul hfac_pos
      have hcard_k := card_fringe_one_eq hn k hk.1 hk.2
      have hsqrt_le := sqrt_le_linear (show (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) / (n : ℝ) by positivity)
      calc ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => (fringe a ⟨1, hn⟩).card = k), (branchSum a) ^ 2
          ≤ ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => (fringe a ⟨1, hn⟩).card = k),
              (5 + (5 / 4 : ℝ) * 𝒢         (((n - k : ℕ) : ℝ) / (n : ℝ)) * (branchSum (compTreeOne hn a)) ^ 2) :=
            𝒩                 hterm
        _ = 5 * ((n - 2).factorial : ℝ) +
            (5 / 4 : ℝ) * 𝒢         (((n - k : ℕ) : ℝ) / (n : ℝ)) *
              ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => (fringe a ⟨1, hn⟩).card = k),
                (branchSum (compTreeOne hn a)) ^ 2 := by
            rw [𝒶                     , 𝒬               , hcard_k, nsmul_eq_mul, ← 𝒱             ]; ring
        _ ≤ 5 * ((n - 2).factorial : ℝ) +
            (5 / 4 : ℝ) * 𝒢         (((n - k : ℕ) : ℝ) / (n : ℝ)) * (49 * ((n - 2).factorial : ℝ)) := by
            gcongr
        _ ≤ 5 * ((n - 2).factorial : ℝ) +
            (5 / 4 : ℝ) * ((3 / 4 : ℝ) * (((n - k : ℕ) : ℝ) / (n : ℝ)) + 1 / 3) * (49 * ((n - 2).factorial : ℝ)) := by
            gcongr
        _ = _ := by ring
    -- Sum hslice over k ∈ Icc 1 (n - 1).
    have hsum_nk : ∑ k ∈ 𝒻          1 (n - 1), (((n - k : ℕ) : ℝ) / (n : ℝ)) = ((n - 1 : ℕ) : ℝ) / 2 := by
      have hnat : 2 * ∑ k ∈ 𝒻          1 (n - 1), (n - k) = (n - 1) * n := by
        have hbij : ∑ k ∈ 𝒻          1 (n - 1), (n - k) = ∑ j ∈ 𝓍            n, j := by
          have hn_succ : n = (n - 1) + 1 := by omega
          conv_rhs => rw [hn_succ, 𝔧                     , add_zero]
          refine 𝔖              (fun k _ => n - 1 - k) ?_ ?_ ?_ ?_
          · intro k hk; rw [𝓆             ] at hk; rw [𝓥               ]; omega
          · intro k1 hk1 k2 hk2 heq; rw [𝓆             ] at hk1 hk2; omega
          · intro j hj; rw [𝓥               ] at hj
            refine ⟨n - 1 - j, 𝓆.mpr              ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; rw [𝓆             ] at hk; omega
        rw [hbij]
        have h2 := 𝔩                           n
        linarith
      have hcast : 2 * ∑ k ∈ 𝒻          1 (n - 1), ((n - k : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) * (n : ℝ) := by
        exact_mod_cast hnat
      rw [← 𝒽             ]
      have hn_pos : (n : ℝ) ≠ 0 := by positivity
      field_simp
      linarith
    have hcard_Icc : (𝒻          1 (n - 1)).card = n - 1 := by
      rw [𝔈           ]; omega
    have hfac_step : ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) = ((n - 1).factorial : ℝ) := by
      have hnat : (n - 1) * (n - 2).factorial = (n - 1).factorial := by
        have heq : n - 1 = (n - 2) + 1 := by omega
        conv_rhs => rw [heq, 𝓉                 ]
        rw [← heq]
      exact_mod_cast hnat
    calc ∑ a : AttachmentChoices n, (branchSum a) ^ 2
        = ∑ k ∈ 𝒻          1 (n - 1),
            ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => (fringe a ⟨1, hn⟩).card = k),
              (branchSum a) ^ 2 := by
          conv_lhs => rw [hpart, 𝓈                  hdisj]
      _ ≤ ∑ k ∈ 𝒻          1 (n - 1),
            ((n - 2).factorial : ℝ) * (5 + (5 / 4 : ℝ) * 49 * ((3 / 4 : ℝ) * (((n - k : ℕ) : ℝ) / (n : ℝ)) + 1 / 3)) :=
          𝒩                 hslice
      _ = ((n - 2).factorial : ℝ) *
            ((5 + (5 / 4 : ℝ) * 49 * (1 / 3)) * ((n - 1 : ℕ) : ℝ) +
             (5 / 4 : ℝ) * 49 * (3 / 4 : ℝ) * ∑ k ∈ 𝒻          1 (n - 1), (((n - k : ℕ) : ℝ) / (n : ℝ))) := by
          rw [← 𝒱             ]
          congr 1
          have hlin : ∀ k : ℕ,
              5 + (5 / 4 : ℝ) * 49 * ((3 / 4 : ℝ) * (((n - k : ℕ) : ℝ) / (n : ℝ)) + 1 / 3) =
              (5 + (5 / 4 : ℝ) * 49 * (1 / 3)) +
                (5 / 4 : ℝ) * 49 * (3 / 4 : ℝ) * (((n - k : ℕ) : ℝ) / (n : ℝ)) := fun k => by ring
          simp_rw [hlin, 𝒶                     , 𝒬               , hcard_Icc, nsmul_eq_mul,
            ← 𝒱             ]
          ring
      _ = ((n - 2).factorial : ℝ) * ((5 + (5 / 4 : ℝ) * 49 * (17 / 24 : ℝ)) * ((n - 1 : ℕ) : ℝ)) := by
          rw [hsum_nk]; ring
      _ = (5 + (5 / 4 : ℝ) * 49 * (17 / 24 : ℝ)) * ((n - 1).factorial : ℝ) := by
          rw [← hfac_step]; ring
      _ ≤ 49 * ((n - 1).factorial : ℝ) := by
          have hfac0 : (0 : ℝ) ≤ ((n - 1).factorial : ℝ) := by positivity
          nlinarith

lemma sum_branchSum_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ a : AttachmentChoices n, branchSum a ≤ 7 * ((n - 1).factorial : ℝ) := by
  have hsq := sq_sum_le_card_mul_sum_sq (𝒜           : Finset (AttachmentChoices n)) branchSum
  rw [𝒴               , card_attachmentChoices] at hsq
  have hl2 := sum_branchSum_sq_le n hn
  have h1 : (∑ a : AttachmentChoices n, branchSum a) ^ 2 ≤ (7 * ((n - 1).factorial : ℝ)) ^ 2 := by
    calc (∑ a : AttachmentChoices n, branchSum a) ^ 2
        ≤ ((n - 1).factorial : ℝ) * ∑ a : AttachmentChoices n, (branchSum a) ^ 2 := hsq
      _ ≤ ((n - 1).factorial : ℝ) * (49 * ((n - 1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hl2 (by positivity)
      _ = (7 * ((n - 1).factorial : ℝ)) ^ 2 := by ring
  have hnn : 0 ≤ ∑ a : AttachmentChoices n, branchSum a :=
    𝒹                 fun a _ => branchSum_nonneg a
  nlinarith

/-- Weight of a partial matching M between root children of a and b. -/
noncomputable def matchWeight {n m : ℕ} (a : AttachmentChoices n) (b : AttachmentChoices m)
    (M : Finset (Fin n × Fin m)) : ℝ :=
  ∑ e ∈ M, 𝒢         ((((fringe a e.1).card : ℝ) / (n : ℝ)) * (((fringe b e.2).card : ℝ) / (m : ℝ)))

/-- Maximum matching weight A(a, b). -/
noncomputable def maxMatchWeight {n m : ℕ} (a : AttachmentChoices n) (b : AttachmentChoices m) : ℝ :=
  (allMatchings (rootChildren a) (rootChildren b)).sup'
    ⟨∅, empty_mem_allMatchings _ _⟩ (matchWeight a b)

lemma maxMatchWeight_nonneg {n m : ℕ} (a : AttachmentChoices n) (b : AttachmentChoices m) :
    0 ≤ maxMatchWeight a b := by
  have h0 : matchWeight a b ∅ = 0 := by simp [matchWeight]
  rw [← h0]
  exact 𝓬              (matchWeight a b) (empty_mem_allMatchings _ _)

lemma matchWeight_le_one {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a : AttachmentChoices n) (b : AttachmentChoices m)
    {M : Finset (Fin n × Fin m)} (hM : M ∈ allMatchings (rootChildren a) (rootChildren b)) :
    matchWeight a b M ≤ 1 := by
  rw [mem_allMatchings] at hM
  have ham : ∀ e ∈ M,
      𝒢         ((((fringe a e.1).card : ℝ) / (n : ℝ)) * (((fringe b e.2).card : ℝ) / (m : ℝ))) ≤
        (((fringe a e.1).card : ℝ) / (n : ℝ) + ((fringe b e.2).card : ℝ) / (m : ℝ)) / 2 := by
    intro e _
    have hx : 0 ≤ ((fringe a e.1).card : ℝ) / (n : ℝ) := by positivity
    have hy : 0 ≤ ((fringe b e.2).card : ℝ) / (m : ℝ) := by positivity
    rw [𝓔             hx]
    nlinarith [sq_nonneg (𝒢         (((fringe a e.1).card : ℝ) / (n : ℝ)) -
      𝒢         (((fringe b e.2).card : ℝ) / (m : ℝ))), 𝒿            hx, 𝒿            hy]
  have hsum1 : ∑ e ∈ M, (((fringe a e.1).card : ℝ) / (n : ℝ)) ≤ 1 := by
    calc ∑ e ∈ M, (((fringe a e.1).card : ℝ) / (n : ℝ))
        = ∑ r ∈ M.image Prod.fst, (((fringe a r).card : ℝ) / (n : ℝ)) := by
          rw [𝓇               ]
          intro e1 he1 e2 he2 hfst; exact hM.2.1 e1 he1 e2 he2 hfst
      _ ≤ ∑ r ∈ rootChildren a, (((fringe a r).card : ℝ) / (n : ℝ)) := by
          apply 𝒰                                    
          · intro r hr; rcases 𝒳.mp                hr with ⟨e, he, rfl⟩; exact (hM.1 e he).1
          · intro _ _ _; positivity
      _ = ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
          rw [← 𝒽             ]
          congr 1
          exact_mod_cast sum_rootChild_fringe_card a hn
      _ ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast 𝓢          n 1
  have hsum2 : ∑ e ∈ M, (((fringe b e.2).card : ℝ) / (m : ℝ)) ≤ 1 := by
    calc ∑ e ∈ M, (((fringe b e.2).card : ℝ) / (m : ℝ))
        = ∑ s ∈ M.image Prod.snd, (((fringe b s).card : ℝ) / (m : ℝ)) := by
          rw [𝓇               ]
          intro e1 he1 e2 he2 hsnd; exact hM.2.2 e1 he1 e2 he2 hsnd
      _ ≤ ∑ s ∈ rootChildren b, (((fringe b s).card : ℝ) / (m : ℝ)) := by
          apply 𝒰                                    
          · intro s hs; rcases 𝒳.mp                hs with ⟨e, he, rfl⟩; exact (hM.1 e he).2
          · intro _ _ _; positivity
      _ = ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
          rw [← 𝒽             ]
          congr 1
          exact_mod_cast sum_rootChild_fringe_card b hm
      _ ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast 𝓢          m 1
  calc matchWeight a b M
      ≤ ∑ e ∈ M, (((fringe a e.1).card : ℝ) / (n : ℝ) + ((fringe b e.2).card : ℝ) / (m : ℝ)) / 2 :=
        𝒩                 ham
    _ = (∑ e ∈ M, (((fringe a e.1).card : ℝ) / (n : ℝ)) +
         ∑ e ∈ M, (((fringe b e.2).card : ℝ) / (m : ℝ))) / 2 := by
        rw [← 𝒽             , 𝒶                     ]
    _ ≤ (1 + 1) / 2 := by linarith
    _ = 1 := by norm_num

lemma maxMatchWeight_le_one {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a : AttachmentChoices n) (b : AttachmentChoices m) :
    maxMatchWeight a b ≤ 1 :=
  𝓫              _ _ fun _ hM => matchWeight_le_one hn hm a b hM

lemma maxMatchWeight_symm {n m : ℕ} (a : AttachmentChoices n) (b : AttachmentChoices m) :
    maxMatchWeight a b = maxMatchWeight b a := by
  have hle : ∀ {n1 m1 : ℕ} (a1 : AttachmentChoices n1) (b1 : AttachmentChoices m1),
      maxMatchWeight a1 b1 ≤ maxMatchWeight b1 a1 := by
    intro n1 m1 a1 b1
    apply 𝓫             
    intro M hM
    rw [mem_allMatchings] at hM
    let M' : Finset (Fin m1 × Fin n1) := M.image Prod.swap
    have hM' : M' ∈ allMatchings (rootChildren b1) (rootChildren a1) := by
      rw [mem_allMatchings]
      refine ⟨?_, ?_, ?_⟩
      · intro e he; rcases 𝒳.mp                he with ⟨e0, he0, rfl⟩
        exact ⟨(hM.1 e0 he0).2, (hM.1 e0 he0).1⟩
      · intro e1 he1 e2 he2 hfst
        rcases 𝒳.mp                he1 with ⟨a', ha', rfl⟩
        rcases 𝒳.mp                he2 with ⟨b', hb', rfl⟩
        exact congrArg Prod.swap (hM.2.2 a' ha' b' hb' hfst)
      · intro e1 he1 e2 he2 hsnd
        rcases 𝒳.mp                he1 with ⟨a', ha', rfl⟩
        rcases 𝒳.mp                he2 with ⟨b', hb', rfl⟩
        exact congrArg Prod.swap (hM.2.1 a' ha' b' hb' hsnd)
    have hweq : matchWeight a1 b1 M = matchWeight b1 a1 M' := by
      unfold matchWeight
      rw [𝓇                (fun x _ y _ h => Prod.swap_injective h)]
      refine 𝒦                rfl fun e _ => ?_
      simp [mul_comm]
    rw [hweq]
    exact 𝓬              (matchWeight b1 a1) hM'
  exact le_antisymm (hle a b) (hle b a)

lemma sum_matching_left_le {n m : ℕ} (hn : 0 < n) (a : AttachmentChoices n) (b : AttachmentChoices m)
    {M : Finset (Fin n × Fin m)} (hM : IsMatching (rootChildren a) (rootChildren b) M) :
    ∑ e ∈ M, (((fringe a e.1).card : ℝ) / (n : ℝ)) ≤ 1 := by
  calc ∑ e ∈ M, (((fringe a e.1).card : ℝ) / (n : ℝ))
      = ∑ r ∈ M.image Prod.fst, (((fringe a r).card : ℝ) / (n : ℝ)) := by
        rw [𝓇               ]; intro e1 he1 e2 he2 hfst; exact hM.2.1 e1 he1 e2 he2 hfst
    _ ≤ ∑ r ∈ rootChildren a, (((fringe a r).card : ℝ) / (n : ℝ)) := by
        apply 𝒰                                    
        · intro r hr; rcases 𝒳.mp                hr with ⟨e, he, rfl⟩; exact (hM.1 e he).1
        · intro _ _ _; positivity
    _ = ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
        rw [← 𝒽             ]; congr 1; exact_mod_cast sum_rootChild_fringe_card a hn
    _ ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast 𝓢          n 1

lemma sum_matching_right_le {n m : ℕ} (hm : 0 < m) (a : AttachmentChoices n) (b : AttachmentChoices m)
    {M : Finset (Fin n × Fin m)} (hM : IsMatching (rootChildren a) (rootChildren b) M) :
    ∑ e ∈ M, (((fringe b e.2).card : ℝ) / (m : ℝ)) ≤ 1 := by
  calc ∑ e ∈ M, (((fringe b e.2).card : ℝ) / (m : ℝ))
      = ∑ s' ∈ M.image Prod.snd, (((fringe b s').card : ℝ) / (m : ℝ)) := by
        rw [𝓇               ]; intro e1 he1 e2 he2 hsnd; exact hM.2.2 e1 he1 e2 he2 hsnd
    _ ≤ ∑ s' ∈ rootChildren b, (((fringe b s').card : ℝ) / (m : ℝ)) := by
        apply 𝒰                                    
        · intro s' hs'; rcases 𝒳.mp                hs' with ⟨e, he, rfl⟩; exact (hM.1 e he).2
        · intro _ _ _; positivity
    _ = ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
        rw [← 𝒽             ]; congr 1; exact_mod_cast sum_rootChild_fringe_card b hm
    _ ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast 𝓢          m 1

/-- If A(a, b) > 1 - t^4/8, then branch-1 fraction K/n lies within t^2 of 0 or some y_s of b. -/
lemma matchWeight_near_one_implies_close {n m : ℕ} (hn : 1 < n) (hm : 0 < m)
    (a : AttachmentChoices n) (b : AttachmentChoices m) {t : ℝ} (ht : 0 < t)
    (hA : 1 - t ^ 4 / 8 < maxMatchWeight a b) :
    let K := ((fringe a ⟨1, hn⟩).card : ℝ) / (n : ℝ)
    K < t ^ 2 ∨ ∃ s ∈ rootChildren b, |K - ((fringe b s).card : ℝ) / (m : ℝ)| < t ^ 2 := by
  intro K
  obtain ⟨M, hM, hM_gt⟩ : ∃ M ∈ allMatchings (rootChildren a) (rootChildren b),
      1 - t ^ 4 / 8 < matchWeight a b M := by
    by_contra h
    have hall : ∀ M ∈ allMatchings (rootChildren a) (rootChildren b), matchWeight a b M ≤ 1 - t ^ 4 / 8 :=
      fun M hM => le_of_not_gt fun hgt => h ⟨M, hM, hgt⟩
    have hle : maxMatchWeight a b ≤ 1 - t ^ 4 / 8 := 𝓫              _ _ hall
    linarith
  rw [mem_allMatchings] at hM
  have h1mem : (⟨1, hn⟩ : Fin n) ∈ rootChildren a := one_mem_rootChildren hn a
  have hK0 : 0 ≤ K := by positivity
  have hK1 : K ≤ 1 := by
    dsimp [K]; rw [div_le_one (by positivity)]
    exact_mod_cast (fringe_rootChild_card_lt a h1mem).le
  have hsum2 : ∑ e ∈ M, (((fringe b e.2).card : ℝ) / (m : ℝ)) ≤ 1 := sum_matching_right_le hm a b hM
  by_cases hmatched : ∃ s ∈ rootChildren b, (⟨1, hn⟩, s) ∈ M
  · rcases hmatched with ⟨s, hs, heM⟩
    right
    refine ⟨s, hs, ?_⟩
    let ys := ((fringe b s).card : ℝ) / (m : ℝ)
    have hys0 : 0 ≤ ys := by positivity
    have hys1 : ys ≤ 1 := by
      dsimp [ys]; rw [div_le_one (by positivity)]
      exact_mod_cast (fringe_rootChild_card_lt b hs).le
    have hsum1 : ∑ e ∈ M, (((fringe a e.1).card : ℝ) / (n : ℝ)) ≤ 1 := sum_matching_left_le (by omega) a b hM
    have hdiff_sq : (𝒢         K - 𝒢         ys) ^ 2 / 2 ≤ 1 - matchWeight a b M := by
      let g : Fin n × Fin m → ℝ := fun e =>
        (𝒢         (((fringe a e.1).card : ℝ) / (n : ℝ)) -
          𝒢         (((fringe b e.2).card : ℝ) / (m : ℝ))) ^ 2 / 2
      have hid : ∀ e ∈ M,
          𝒢         ((((fringe a e.1).card : ℝ) / (n : ℝ)) * (((fringe b e.2).card : ℝ) / (m : ℝ))) =
            (((fringe a e.1).card : ℝ) / (n : ℝ) + ((fringe b e.2).card : ℝ) / (m : ℝ)) / 2 - g e := by
        intro e _
        dsimp only [g]
        have hx : 0 ≤ ((fringe a e.1).card : ℝ) / (n : ℝ) := by positivity
        have hy : 0 ≤ ((fringe b e.2).card : ℝ) / (m : ℝ) := by positivity
        rw [𝓔             hx]
        nlinarith [𝒿            hx, 𝒿            hy]
      have hterm_le : g (⟨1, hn⟩, s) ≤ ∑ e ∈ M, g e :=
        𝓑                    (fun e _ => div_nonneg (sq_nonneg _) zero_le_two) heM
      have hm_eq : matchWeight a b M =
          (∑ e ∈ M, (((fringe a e.1).card : ℝ) / (n : ℝ)) +
           ∑ e ∈ M, (((fringe b e.2).card : ℝ) / (m : ℝ))) / 2 - ∑ e ∈ M, g e := by
        unfold matchWeight
        rw [𝒦                rfl hid, 𝓨                     , ← 𝒽             , 𝒶                     ]
      change g (⟨1, hn⟩, s) ≤ 1 - matchWeight a b M
      linarith
    have hsq_lt : (𝒢         K - 𝒢         ys) ^ 2 < t ^ 4 / 4 := by linarith
    have hsum_le2 : 𝒢         K + 𝒢         ys ≤ 2 := by
      have := 𝓧.mpr                hK1
      have := 𝓧.mpr                hys1
      linarith
    have hdiff_eq : K - ys = (𝒢         K - 𝒢         ys) * (𝒢         K + 𝒢         ys) := by
      nlinarith [𝒿            hK0, 𝒿            hys0]
    have hsq_diff : (K - ys) ^ 2 < (t ^ 2) ^ 2 := by
      rw [hdiff_eq, mul_pow]
      have hsum_sq : (𝒢         K + 𝒢         ys) ^ 2 ≤ 4 := by
        have hnn : 0 ≤ 𝒢         K + 𝒢         ys := add_nonneg (𝓃                _) (𝓃                _)
        nlinarith
      calc (𝒢         K - 𝒢         ys) ^ 2 * (𝒢         K + 𝒢         ys) ^ 2
          ≤ (𝒢         K - 𝒢         ys) ^ 2 * 4 := mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)
        _ < (t ^ 4 / 4) * 4 := by linarith
        _ = (t ^ 2) ^ 2 := by ring
    exact abs_lt_of_sq_lt_sq hsq_diff (by positivity)
  · -- Branch 1 is unmatched in M, so ∑_{e ∈ M} x_e ≤ 1 - K, giving matchWeight ≤ 1 - K/2.
    left
    have hnot1 : (⟨1, hn⟩ : Fin n) ∉ M.image Prod.fst := by
      intro hmem
      rcases 𝒳.mp                hmem with ⟨e, heM, he1⟩
      have heeq : e = (⟨1, hn⟩, e.2) := Prod.ext he1 rfl
      rw [heeq] at heM
      exact hmatched ⟨e.2, (hM.1 _ heM).2, heM⟩
    have hsum1 : ∑ e ∈ M, (((fringe a e.1).card : ℝ) / (n : ℝ)) ≤ 1 - K := by
      have hsub : M.image Prod.fst ⊆ (rootChildren a).erase ⟨1, hn⟩ := by
        intro r hr
        rcases 𝒳.mp                hr with ⟨e, heM, rfl⟩
        refine 𝒯.mpr                ⟨fun heq => hnot1 (heq ▸ hr), (hM.1 e heM).1⟩
      calc ∑ e ∈ M, (((fringe a e.1).card : ℝ) / (n : ℝ))
          = ∑ r ∈ M.image Prod.fst, (((fringe a r).card : ℝ) / (n : ℝ)) := by
            rw [𝓇               ]; intro e1 he1 e2 he2 hfst; exact hM.2.1 e1 he1 e2 he2 hfst
        _ ≤ ∑ r ∈ (rootChildren a).erase ⟨1, hn⟩, (((fringe a r).card : ℝ) / (n : ℝ)) :=
            𝒰                                     hsub (fun _ _ _ => by positivity)
        _ = (∑ r ∈ rootChildren a, (((fringe a r).card : ℝ) / (n : ℝ))) - K := by
            rw [← 𝔅                    _ _ h1mem]; ring
        _ = ((n - 1 : ℕ) : ℝ) / (n : ℝ) - K := by
            rw [← 𝒽             ]; congr 2; exact_mod_cast sum_rootChild_fringe_card a (by omega)
        _ ≤ 1 - K := by
            have : ((n - 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
              rw [div_le_one (by positivity)]; exact_mod_cast 𝓢          n 1
            linarith
    have ham : ∀ e ∈ M,
        𝒢         ((((fringe a e.1).card : ℝ) / (n : ℝ)) * (((fringe b e.2).card : ℝ) / (m : ℝ))) ≤
          (((fringe a e.1).card : ℝ) / (n : ℝ) + ((fringe b e.2).card : ℝ) / (m : ℝ)) / 2 := by
      intro e _
      have hx : 0 ≤ ((fringe a e.1).card : ℝ) / (n : ℝ) := by positivity
      have hy : 0 ≤ ((fringe b e.2).card : ℝ) / (m : ℝ) := by positivity
      rw [𝓔             hx]
      nlinarith [sq_nonneg (𝒢         (((fringe a e.1).card : ℝ) / (n : ℝ)) -
        𝒢         (((fringe b e.2).card : ℝ) / (m : ℝ))), 𝒿            hx, 𝒿            hy]
    have hMle : matchWeight a b M ≤ 1 - K / 2 := by
      calc matchWeight a b M
          ≤ ∑ e ∈ M, (((fringe a e.1).card : ℝ) / (n : ℝ) + ((fringe b e.2).card : ℝ) / (m : ℝ)) / 2 :=
            𝒩                 ham
        _ = (∑ e ∈ M, (((fringe a e.1).card : ℝ) / (n : ℝ)) +
             ∑ e ∈ M, (((fringe b e.2).card : ℝ) / (m : ℝ))) / 2 := by
            rw [← 𝒽             , 𝒶                     ]
        _ ≤ ((1 - K) + 1) / 2 := by linarith
        _ = 1 - K / 2 := by ring
    have hKlt : K < t ^ 4 / 4 := by linarith
    by_cases ht1 : t ≤ 1
    · have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith
      have ht4 : t ^ 4 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
      linarith
    · have : 1 < t ^ 2 := by nlinarith
      linarith

/-- Number of integers k in a finite set within radius R of a center c is at most 2*R + 1. -/
lemma card_nat_interval_le (S : Finset ℕ) (c R : ℝ) (hR : 0 ≤ R)
    (hS : ∀ k ∈ S, |(k : ℝ) - c| < R) : (S.card : ℝ) ≤ 2 * R + 1 := by
  by_cases hne : S.Nonempty
  · obtain ⟨kmin, hkmin, hmin_le⟩ := 𝓦                       S id hne
    have hsub : S ⊆ 𝒻          kmin (kmin + 𝓖         (2 * R)) := by
      intro k hk
      rw [𝓆             ]
      have hle : kmin ≤ k := hmin_le k hk
      refine ⟨hle, ?_⟩
      have h1 := hS k hk
      have h2 := hS kmin hkmin
      have hdiff : ((k - kmin : ℕ) : ℝ) < 2 * R := by
        rw [𝔇            hle]
        rw [abs_lt] at h1 h2
        linarith
      have hle_fl : k - kmin ≤ 𝓖         (2 * R) := 𝔡            hdiff.le
      omega
    have hcard : S.card ≤ 𝓖         (2 * R) + 1 := by
      calc S.card ≤ (𝒻          kmin (kmin + 𝓖         (2 * R))).card := 𝓚                   hsub
        _ = 𝓖         (2 * R) + 1 := by rw [𝔈           ]; omega
    calc (S.card : ℝ) ≤ (𝓖         (2 * R) : ℝ) + 1 := by exact_mod_cast hcard
      _ ≤ 2 * R + 1 := by linarith [𝔢            (show 0 ≤ 2 * R by linarith)]
  · rw [𝔰.mp                                hne]
    simp; linarith

/-- Anti-concentration count: for fixed b and 0 < t < 1/4, at most (4*n*t + 1/t) * (n - 2)!
    trees a : AttachmentChoices n satisfy A(a, b) > 1 - t^4/8. -/
lemma card_bad_maxMatchWeight_le {n m : ℕ} (hn : 1 < n) (hm : 0 < m)
    (b : AttachmentChoices m) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 4) :
    ((𝒜.filter           fun a : AttachmentChoices n =>
        1 - t ^ 4 / 8 < maxMatchWeight a b).card : ℝ) ≤
      (4 * (n : ℝ) * t + 1 / t) * ((n - 2).factorial : ℝ) := by
  let Sbig : Finset (Fin m) := (rootChildren b).filter fun s => t ≤ ((fringe b s).card : ℝ) / (m : ℝ)
  have hSbig_card : (Sbig.card : ℝ) ≤ 1 / t := by
    rw [le_div_iff₀ ht0]
    calc (Sbig.card : ℝ) * t
        = ∑ _s ∈ Sbig, t := by rw [𝒬               , nsmul_eq_mul]
      _ ≤ ∑ s ∈ Sbig, (((fringe b s).card : ℝ) / (m : ℝ)) :=
          𝒩                 fun s hs => (𝒞.mp                 hs).2
      _ ≤ ∑ s ∈ rootChildren b, (((fringe b s).card : ℝ) / (m : ℝ)) :=
          𝒰                                     (𝓘                    _ _) (fun _ _ _ => by positivity)
      _ = ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
          rw [← 𝒽             ]; congr 1; exact_mod_cast sum_rootChild_fringe_card b hm
      _ ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast 𝓢          m 1
  -- Bad integer values of k = (fringe a 1).card ∈ Icc 1 (n - 1).
  let Ksmall : Finset ℕ := (𝒻          1 (n - 1)).filter fun k => (k : ℝ) < 2 * (n : ℝ) * t
  let Knear : Fin m → Finset ℕ := fun s =>
    (𝒻          1 (n - 1)).filter fun k =>
      |(k : ℝ) - (n : ℝ) * (((fringe b s).card : ℝ) / (m : ℝ))| < (n : ℝ) * t ^ 2
  let Kbad : Finset ℕ := Ksmall ∪ Sbig.biUnion Knear
  have hKsmall_card : (Ksmall.card : ℝ) ≤ 2 * (n : ℝ) * t := by
    have hsub : Ksmall ⊆ 𝒻          1 (𝓖         (2 * (n : ℝ) * t)) := by
      intro k hk
      simp only [Ksmall, 𝒞                , 𝓆             ] at hk
      rw [𝓆             ]
      exact ⟨hk.1.1, 𝔡            hk.2.le⟩
    have hcard : Ksmall.card ≤ 𝓖         (2 * (n : ℝ) * t) := by
      calc Ksmall.card ≤ (𝒻          1 (𝓖         (2 * (n : ℝ) * t))).card := 𝓚                   hsub
        _ = 𝓖         (2 * (n : ℝ) * t) := by rw [𝔈           ]; omega
    exact le_trans (by exact_mod_cast hcard) (𝔢            (by positivity))
  have hKnear_card : ∀ s ∈ Sbig, ((Knear s).card : ℝ) ≤ 2 * (n : ℝ) * t ^ 2 + 1 := by
    intro s _
    have h := card_nat_interval_le (Knear s) ((n : ℝ) * (((fringe b s).card : ℝ) / (m : ℝ)))
      ((n : ℝ) * t ^ 2) (by positivity) (fun k hk => (𝒞.mp                 hk).2)
    linarith
  have hKbad_card : (Kbad.card : ℝ) ≤ 4 * (n : ℝ) * t + 1 / t := by
    have h1 : (Kbad.card : ℝ) ≤ (Ksmall.card : ℝ) + ∑ s ∈ Sbig, ((Knear s).card : ℝ) := by
      have hnat : Kbad.card ≤ Ksmall.card + ∑ s ∈ Sbig, (Knear s).card :=
        le_trans (𝔄                    _ _) (𝔏                   𝔁                      _)
      exact_mod_cast hnat
    have h2 : ∑ s ∈ Sbig, ((Knear s).card : ℝ) ≤ (Sbig.card : ℝ) * (2 * (n : ℝ) * t ^ 2 + 1) := by
      calc ∑ s ∈ Sbig, ((Knear s).card : ℝ)
          ≤ ∑ _s ∈ Sbig, (2 * (n : ℝ) * t ^ 2 + 1) := 𝒩                 hKnear_card
        _ = (Sbig.card : ℝ) * (2 * (n : ℝ) * t ^ 2 + 1) := by rw [𝒬               , nsmul_eq_mul]
    have h3 : (Sbig.card : ℝ) * (2 * (n : ℝ) * t ^ 2 + 1) ≤ (1 / t) * (2 * (n : ℝ) * t ^ 2 + 1) :=
      mul_le_mul_of_nonneg_right hSbig_card (by positivity)
    have h4 : (1 / t) * (2 * (n : ℝ) * t ^ 2 + 1) = 2 * (n : ℝ) * t + 1 / t := by field_simp
    linarith
  -- Every bad tree a has (fringe a 1).card ∈ Kbad.
  have hsub_trees : (𝒜.filter           fun a : AttachmentChoices n =>
      1 - t ^ 4 / 8 < maxMatchWeight a b) ⊆
      Kbad.biUnion fun k => 𝒜.filter           fun a : AttachmentChoices n => (fringe a ⟨1, hn⟩).card = k := by
    intro a ha
    have hA : 1 - t ^ 4 / 8 < maxMatchWeight a b := (𝒞.mp                 ha).2
    rw [𝓁                 ]
    refine ⟨(fringe a ⟨1, hn⟩).card, ?_, 𝒞.mpr                 ⟨𝒥               _, rfl⟩⟩
    have hk_mem : (fringe a ⟨1, hn⟩).card ∈ 𝒻          1 (n - 1) := by
      rw [𝓆             ]
      have hpos := fringe_card_pos a ⟨1, hn⟩
      have hlt := fringe_rootChild_card_lt a (one_mem_rootChildren hn a)
      omega
    have hclose := matchWeight_near_one_implies_close hn hm a b ht0 hA
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rcases hclose with hlt | ⟨s, hs, hdist⟩
    · apply 𝓩                    
      refine 𝒞.mpr                 ⟨hk_mem, ?_⟩
      rw [div_lt_iff₀ hn_pos] at hlt
      have ht2 : t ^ 2 < 2 * t := by nlinarith
      nlinarith
    · by_cases hsbig : t ≤ ((fringe b s).card : ℝ) / (m : ℝ)
      · apply 𝔀                     
        rw [𝓁                 ]
        refine ⟨s, 𝒞.mpr                 ⟨hs, hsbig⟩, 𝒞.mpr                 ⟨hk_mem, ?_⟩⟩
        have hmul := mul_lt_mul_of_pos_left hdist hn_pos
        have habs : |(n : ℝ) * (((fringe a ⟨1, hn⟩).card : ℝ) / (n : ℝ) - ((fringe b s).card : ℝ) / (m : ℝ))| =
            (n : ℝ) * |((fringe a ⟨1, hn⟩).card : ℝ) / (n : ℝ) - ((fringe b s).card : ℝ) / (m : ℝ)| := by
          rw [abs_mul, abs_of_pos hn_pos]
        have hrew : (n : ℝ) * (((fringe a ⟨1, hn⟩).card : ℝ) / (n : ℝ) - ((fringe b s).card : ℝ) / (m : ℝ)) =
            ((fringe a ⟨1, hn⟩).card : ℝ) - (n : ℝ) * (((fringe b s).card : ℝ) / (m : ℝ)) := by field_simp
        rw [← hrew, habs]
        exact hmul
      · have hsbig' : ((fringe b s).card : ℝ) / (m : ℝ) < t := lt_of_not_ge hsbig
        apply 𝓩                    
        refine 𝒞.mpr                 ⟨hk_mem, ?_⟩
        rw [abs_lt] at hdist
        have hkdiv : ((fringe a ⟨1, hn⟩).card : ℝ) / (n : ℝ) < 2 * t := by
          have : t ^ 2 < t := by nlinarith
          linarith
        have hlt2 := (div_lt_iff₀ hn_pos).mp hkdiv
        linarith
  have hKbad_sub : Kbad ⊆ 𝒻          1 (n - 1) := by
    intro k hk
    rcases 𝔴.mp                hk with hk1 | hk2
    · exact (𝒞.mp                 hk1).1
    · rcases 𝓁.mp                  hk2 with ⟨_, _, hk'⟩
      exact (𝒞.mp                 hk').1
  have hcard_le : (𝒜.filter           fun a : AttachmentChoices n =>
      1 - t ^ 4 / 8 < maxMatchWeight a b).card ≤ Kbad.card * (n - 2).factorial := by
    calc (𝒜.filter           fun a : AttachmentChoices n => 1 - t ^ 4 / 8 < maxMatchWeight a b).card
        ≤ (Kbad.biUnion fun k => 𝒜.filter           fun a : AttachmentChoices n =>
            (fringe a ⟨1, hn⟩).card = k).card := 𝓚                   hsub_trees
      _ ≤ ∑ k ∈ Kbad, (𝒜.filter           fun a : AttachmentChoices n =>
            (fringe a ⟨1, hn⟩).card = k).card := 𝔁                     
      _ = ∑ _k ∈ Kbad, (n - 2).factorial := by
          refine 𝒦                rfl fun k hk => ?_
          have hI := 𝓆.mp              (hKbad_sub hk)
          exact card_fringe_one_eq hn k hI.1 hI.2
      _ = Kbad.card * (n - 2).factorial := by rw [𝒬               , smul_eq_mul]
  calc ((𝒜.filter           fun a : AttachmentChoices n => 1 - t ^ 4 / 8 < maxMatchWeight a b).card : ℝ)
      ≤ (Kbad.card : ℝ) * ((n - 2).factorial : ℝ) := by exact_mod_cast hcard_le
    _ ≤ (4 * (n : ℝ) * t + 1 / t) * ((n - 2).factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hKbad_card (by positivity)

/-- Contraction parameter choice: there exist N₀ ≥ 2 and r ≥ 3 such that whenever n, m ≥ 2
    and (n ≥ N₀ ∨ m ≥ N₀), ∑ a, ∑ b, A(a, b)^(2r - 1) * S(a) * S(b) ≤ (1/2) * (n-1)! * (m-1)!. -/
lemma exists_contraction_params :
    ∃ (N₀ r : ℕ), 2 ≤ N₀ ∧ 3 ≤ r ∧
      ∀ {n m : ℕ}, 2 ≤ n → 2 ≤ m → (N₀ ≤ n ∨ N₀ ≤ m) →
        ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices m,
          (maxMatchWeight a b) ^ (2 * r - 1) * branchSum a * branchSum b ≤
          (1 / 2 : ℝ) * ((n - 1).factorial : ℝ) * ((m - 1).factorial : ℝ) := by
  classical
  let t : ℝ := 1 / (400000 : ℝ)
  have ht0 : 0 < t := by norm_num [t]
  have ht1 : t < 1 / 4 := by norm_num [t]
  let N₀ : ℕ := 400000 * 400000 + 2
  have hbase_pos : 0 ≤ 1 - t ^ 4 / 8 := by norm_num [t]
  have hbase_lt1 : 1 - t ^ 4 / 8 < 1 := by norm_num [t]
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one hbase_pos hbase_lt1
  have hev := (Metric.tendsto_atTop.mp htend) (1 / (200 : ℝ)) (by norm_num)
  rcases hev with ⟨k0, hk0⟩
  let r : ℕ := max 3 (k0 + 1)
  have hr3 : 3 ≤ r := le_max_left _ _
  have hgood_const : (1 - t ^ 4 / 8) ^ (2 * r - 1) * 49 ≤ 1 / 4 := by
    have hk_ge : k0 ≤ 2 * r - 1 := by omega
    have hdist := hk0 (2 * r - 1) hk_ge
    rw [𝓺           , sub_zero, abs_of_nonneg (pow_nonneg hbase_pos _)] at hdist
    linarith
  have hbad_const : 49 * 𝒢         (10 * t) ≤ 1 / 4 := by
    have hsq : (49 * 𝒢         (10 * t)) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [mul_pow, 𝒿            (by positivity)]
      norm_num [t]
    nlinarith [𝓃                (10 * t)]
  -- Core asymmetric bound when n ≥ N₀ and m ≥ 2.
  have hcore : ∀ {n m : ℕ}, N₀ ≤ n → 2 ≤ m →
      ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices m,
        (maxMatchWeight a b) ^ (2 * r - 1) * branchSum a * branchSum b ≤
        (1 / 2 : ℝ) * ((n - 1).factorial : ℝ) * ((m - 1).factorial : ℝ) := by
    intro n m hnN hm2
    have hn2 : 1 < n := by omega
    have hm0 : 0 < m := by omega
    -- For each fixed b, split a into good (A ≤ 1 - t^4/8) and bad (A > 1 - t^4/8).
    have hinner : ∀ b : AttachmentChoices m,
        ∑ a : AttachmentChoices n, (maxMatchWeight a b) ^ (2 * r - 1) * branchSum a ≤
          ((1 - t ^ 4 / 8) ^ (2 * r - 1) * 7 + 7 * 𝒢         (10 * t)) * ((n - 1).factorial : ℝ) := by
      intro b
      let Good := 𝒜.filter           fun a : AttachmentChoices n => maxMatchWeight a b ≤ 1 - t ^ 4 / 8
      let Bad := 𝒜.filter           fun a : AttachmentChoices n => ¬ maxMatchWeight a b ≤ 1 - t ^ 4 / 8
      have hsplit : ∑ a : AttachmentChoices n, (maxMatchWeight a b) ^ (2 * r - 1) * branchSum a =
          (∑ a ∈ Good, (maxMatchWeight a b) ^ (2 * r - 1) * branchSum a) +
          (∑ a ∈ Bad, (maxMatchWeight a b) ^ (2 * r - 1) * branchSum a) := by
        symm
        exact 𝔭                                    (𝒜           : Finset (AttachmentChoices n))
          (fun a : AttachmentChoices n => maxMatchWeight a b ≤ 1 - t ^ 4 / 8)
          (fun a : AttachmentChoices n => (maxMatchWeight a b) ^ (2 * r - 1) * branchSum a)
      rw [hsplit]
      have hG : ∑ a ∈ Good, (maxMatchWeight a b) ^ (2 * r - 1) * branchSum a ≤
          (1 - t ^ 4 / 8) ^ (2 * r - 1) * 7 * ((n - 1).factorial : ℝ) := by
        calc ∑ a ∈ Good, (maxMatchWeight a b) ^ (2 * r - 1) * branchSum a
            ≤ ∑ a ∈ Good, (1 - t ^ 4 / 8) ^ (2 * r - 1) * branchSum a := by
              refine 𝒩                 fun a ha => ?_
              have hle := (𝒞.mp                 ha).2
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (maxMatchWeight_nonneg a b) hle _) (branchSum_nonneg a)
          _ = (1 - t ^ 4 / 8) ^ (2 * r - 1) * ∑ a ∈ Good, branchSum a := by rw [← 𝒱             ]
          _ ≤ (1 - t ^ 4 / 8) ^ (2 * r - 1) * ∑ a : AttachmentChoices n, branchSum a :=
              mul_le_mul_of_nonneg_left
                (𝒰                                     (𝓱                  _)
                  (fun a _ _ => branchSum_nonneg a))
                (pow_nonneg hbase_pos _)
          _ ≤ (1 - t ^ 4 / 8) ^ (2 * r - 1) * (7 * ((n - 1).factorial : ℝ)) := by
              gcongr; exact sum_branchSum_le n (by omega)
          _ = (1 - t ^ 4 / 8) ^ (2 * r - 1) * 7 * ((n - 1).factorial : ℝ) := by ring
      have hB : ∑ a ∈ Bad, (maxMatchWeight a b) ^ (2 * r - 1) * branchSum a ≤
          7 * 𝒢         (10 * t) * ((n - 1).factorial : ℝ) := by
        have hBad_eq : Bad = 𝒜.filter           (fun a : AttachmentChoices n => 1 - t ^ 4 / 8 < maxMatchWeight a b) := by
          ext a; simp [Bad]
        have hB1 : ∑ a ∈ Bad, (maxMatchWeight a b) ^ (2 * r - 1) * branchSum a ≤
            ∑ a ∈ Bad, branchSum a := by
          refine 𝒩                 fun a _ => ?_
          have h1 : (maxMatchWeight a b) ^ (2 * r - 1) ≤ 1 :=
            pow_le_one₀ (maxMatchWeight_nonneg a b) (maxMatchWeight_le_one (by omega) hm0 a b)
          nlinarith [branchSum_nonneg a]
        have hcs := sq_sum_le_card_mul_sum_sq Bad branchSum
        have hBcard : (Bad.card : ℝ) ≤ (4 * (n : ℝ) * t + 1 / t) * ((n - 2).factorial : ℝ) := by
          rw [hBad_eq]; exact card_bad_maxMatchWeight_le hn2 hm0 b ht0 ht1
        have hratio : 4 * (n : ℝ) * t + 1 / t ≤ 10 * t * ((n - 1 : ℕ) : ℝ) := by
          have hn_ge_nat : 160000000002 ≤ n := by omega
          have hn_ge : (160000000002 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_nat
          have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [𝔇            (by omega)]; simp
          rw [hn1]
          dsimp [t]
          linarith
        have hfac_step : ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) = ((n - 1).factorial : ℝ) := by
          have hnat : (n - 1) * (n - 2).factorial = (n - 1).factorial := by
            have heq : n - 1 = (n - 2) + 1 := by omega
            conv_rhs => rw [heq, 𝓉                 ]
            rw [← heq]
          exact_mod_cast hnat
        have hBcard2 : (Bad.card : ℝ) ≤ 10 * t * ((n - 1).factorial : ℝ) := by
          calc (Bad.card : ℝ) ≤ (4 * (n : ℝ) * t + 1 / t) * ((n - 2).factorial : ℝ) := hBcard
            _ ≤ (10 * t * ((n - 1 : ℕ) : ℝ)) * ((n - 2).factorial : ℝ) :=
                mul_le_mul_of_nonneg_right hratio (by positivity)
            _ = 10 * t * (((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ)) := by ring
            _ = 10 * t * ((n - 1).factorial : ℝ) := by rw [hfac_step]
        have hsum_sq : ∑ a ∈ Bad, (branchSum a) ^ 2 ≤ 49 * ((n - 1).factorial : ℝ) :=
          le_trans (𝒰                                     (𝓘                    _ _)
            (fun _ _ _ => sq_nonneg _)) (sum_branchSum_sq_le n (by omega))
        have hsq_le : (∑ a ∈ Bad, branchSum a) ^ 2 ≤
            (7 * 𝒢         (10 * t) * ((n - 1).factorial : ℝ)) ^ 2 := by
          calc (∑ a ∈ Bad, branchSum a) ^ 2
              ≤ (Bad.card : ℝ) * ∑ a ∈ Bad, (branchSum a) ^ 2 := hcs
            _ ≤ (10 * t * ((n - 1).factorial : ℝ)) * (49 * ((n - 1).factorial : ℝ)) :=
                mul_le_mul hBcard2 hsum_sq (𝒹                 fun _ _ => sq_nonneg _) (by positivity)
            _ = (7 * 𝒢         (10 * t) * ((n - 1).factorial : ℝ)) ^ 2 := by
                rw [mul_pow, mul_pow, 𝒿            (by positivity)]; ring
        have hsum_nn : 0 ≤ ∑ a ∈ Bad, branchSum a := 𝒹                 fun a _ => branchSum_nonneg a
        have hrhs_nn : 0 ≤ 7 * 𝒢         (10 * t) * ((n - 1).factorial : ℝ) := by positivity
        have hB2 : ∑ a ∈ Bad, branchSum a ≤ 7 * 𝒢         (10 * t) * ((n - 1).factorial : ℝ) := by
          nlinarith
        linarith
      calc (∑ a ∈ Good, (maxMatchWeight a b) ^ (2 * r - 1) * branchSum a) +
           (∑ a ∈ Bad, (maxMatchWeight a b) ^ (2 * r - 1) * branchSum a)
          ≤ (1 - t ^ 4 / 8) ^ (2 * r - 1) * 7 * ((n - 1).factorial : ℝ) +
            7 * 𝒢         (10 * t) * ((n - 1).factorial : ℝ) := add_le_add hG hB
        _ = ((1 - t ^ 4 / 8) ^ (2 * r - 1) * 7 + 7 * 𝒢         (10 * t)) * ((n - 1).factorial : ℝ) := by ring
    calc ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices m,
            (maxMatchWeight a b) ^ (2 * r - 1) * branchSum a * branchSum b
        = ∑ b : AttachmentChoices m,
            (∑ a : AttachmentChoices n, (maxMatchWeight a b) ^ (2 * r - 1) * branchSum a) * branchSum b := by
          rw [𝒾              ]
          refine 𝒦                rfl fun b _ => ?_
          rw [𝓜             ]
      _ ≤ ∑ b : AttachmentChoices m,
            (((1 - t ^ 4 / 8) ^ (2 * r - 1) * 7 + 7 * 𝒢         (10 * t)) * ((n - 1).factorial : ℝ)) *
              branchSum b :=
          𝒩                 fun b _ => mul_le_mul_of_nonneg_right (hinner b) (branchSum_nonneg b)
      _ = (((1 - t ^ 4 / 8) ^ (2 * r - 1) * 7 + 7 * 𝒢         (10 * t)) * ((n - 1).factorial : ℝ)) *
            ∑ b : AttachmentChoices m, branchSum b := by rw [← 𝒱             ]
      _ ≤ (((1 - t ^ 4 / 8) ^ (2 * r - 1) * 7 + 7 * 𝒢         (10 * t)) * ((n - 1).factorial : ℝ)) *
            (7 * ((m - 1).factorial : ℝ)) := by
          gcongr; exact sum_branchSum_le m (by omega)
      _ = ((1 - t ^ 4 / 8) ^ (2 * r - 1) * 49 + 49 * 𝒢         (10 * t)) *
            ((n - 1).factorial : ℝ) * ((m - 1).factorial : ℝ) := by ring
      _ ≤ (1 / 4 + 1 / 4 : ℝ) * ((n - 1).factorial : ℝ) * ((m - 1).factorial : ℝ) := by
          have hfac : 0 ≤ ((n - 1).factorial : ℝ) * ((m - 1).factorial : ℝ) := by positivity
          nlinarith
      _ = (1 / 2 : ℝ) * ((n - 1).factorial : ℝ) * ((m - 1).factorial : ℝ) := by ring
  refine ⟨N₀, r, by omega, hr3, ?_⟩
  intro n m hn2 hm2 hlarge
  rcases hlarge with hnN | hmN
  · exact hcore hnN hm2
  · have hsym := hcore hmN hn2
    rw [𝒾              ] at hsym
    have hrew : ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices m,
          (maxMatchWeight a b) ^ (2 * r - 1) * branchSum a * branchSum b =
        ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices m,
          (maxMatchWeight b a) ^ (2 * r - 1) * branchSum b * branchSum a := by
      refine 𝒦                rfl fun a _ => 𝒦                rfl fun b _ => ?_
      rw [maxMatchWeight_symm a b]; ring
    rw [hrew]
    linarith

lemma rootBranch_eq_rootChildren_eq {n : ℕ} {a a₀ : AttachmentChoices n}
    (ha : rootBranch a = rootBranch a₀) : rootChildren a = rootChildren a₀ := by
  ext r
  simp only [mem_rootChildren]
  constructor
  · rintro ⟨hrpos, hpr0⟩
    refine ⟨hrpos, ?_⟩
    have hfix : rootBranch a r = r := by rw [rootBranch_of_pos a r hrpos, if_pos hpr0]
    rw [ha] at hfix
    exact ((rootBranch_eq_iff a₀ a).mp ha.symm r hrpos).1 (by rw [ha]; exact hfix)
  · rintro ⟨hrpos, hpr0⟩
    refine ⟨hrpos, ?_⟩
    have hfix : rootBranch a₀ r = r := by rw [rootBranch_of_pos a₀ r hrpos, if_pos hpr0]
    exact ((rootBranch_eq_iff a a₀).mp ha r hrpos).1 hfix

lemma rootBranch_eq_branchSum_eq {n : ℕ} {a a₀ : AttachmentChoices n}
    (ha : rootBranch a = rootBranch a₀) : branchSum a = branchSum a₀ := by
  unfold branchSum
  rw [rootBranch_eq_rootChildren_eq ha]
  refine 𝒦                rfl fun r hr => ?_
  rw [rootBranch_eq_fringe_eq ha r hr]

lemma rootBranch_eq_maxMatchWeight_eq {n m : ℕ} {a a₀ : AttachmentChoices n} {b b₀ : AttachmentChoices m}
    (ha : rootBranch a = rootBranch a₀) (hb : rootBranch b = rootBranch b₀) :
    maxMatchWeight a b = maxMatchWeight a₀ b₀ := by
  have hRa := rootBranch_eq_rootChildren_eq ha
  have hRb := rootBranch_eq_rootChildren_eq hb
  have hle : ∀ {a1 a2 : AttachmentChoices n} {b1 b2 : AttachmentChoices m},
      rootBranch a1 = rootBranch a2 → rootBranch b1 = rootBranch b2 →
      maxMatchWeight a1 b1 ≤ maxMatchWeight a2 b2 := by
    intro a1 a2 b1 b2 ha' hb'
    apply 𝓫             
    intro M hM
    have hM2 : M ∈ allMatchings (rootChildren a2) (rootChildren b2) := by
      rwa [← rootBranch_eq_rootChildren_eq ha', ← rootBranch_eq_rootChildren_eq hb']
    have hmw : matchWeight a1 b1 M = matchWeight a2 b2 M := by
      unfold matchWeight
      refine 𝒦                rfl fun e he => ?_
      have he' := (mem_allMatchings _ _ _).mp hM2 |>.1 e he
      rw [rootBranch_eq_fringe_eq ha' e.1 he'.1, rootBranch_eq_fringe_eq hb' e.2 he'.2]
    rw [hmw]
    exact 𝓬              (matchWeight a2 b2) hM2
  exact le_antisymm (hle ha hb) (hle ha.symm hb.symm)

/-- Main rooted p-moment bound: there exist r ≥ 3 and C > 0 such that for all n, m ≥ 1,
    ∑ a, ∑ b, (rootedMax a b)^(2*r) ≤ C * scalePow r (n * m) * (n - 1)! * (m - 1)!. -/
theorem exists_rootedMax_moment_bound :
    ∃ (r : ℕ) (C : ℝ), 3 ≤ r ∧ 0 < C ∧
      ∀ {n m : ℕ}, 1 ≤ n → 1 ≤ m →
        ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices m, (rootedMax a b : ℝ) ^ (2 * r) ≤
          C * scalePow r ((n : ℝ) * (m : ℝ)) * ((n - 1).factorial : ℝ) * ((m - 1).factorial : ℝ) := by
  obtain ⟨N₀, r, hN₀2, hr3, hcontract⟩ := exists_contraction_params
  let p : ℕ := 2 * r
  let D : ℝ := (3 * (p : ℝ)) ^ (p - 1)
  let C : ℝ := max ((N₀ : ℝ) ^ p) (4 * D)
  have hp1 : 1 ≤ p := by omega
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hC_pos : 0 < C := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hCN0 : (N₀ : ℝ) ^ p ≤ C := le_max_left _ _
  have hCD : 4 * D ≤ C := le_max_right _ _
  refine ⟨r, C, hr3, hC_pos, ?_⟩
  intro n m
  induction hk : n + m using 𝒪                       generalizing n m with
  | _ k ih =>
    intro hn1 hm1
    have hnm1 : (1 : ℝ) ≤ (n : ℝ) * (m : ℝ) := by
      have : 1 ≤ n * m := Nat.mul_pos hn1 hm1
      exact_mod_cast this
    have hsc1 : 1 ≤ scalePow r ((n : ℝ) * (m : ℝ)) := one_le_scalePow r hnm1
    -- Base case 1: n = 1 ∨ m = 1 (rootedMax ≤ 1).
    by_cases hsmall1 : n = 1 ∨ m = 1
    · have hle1 : ∀ (a : AttachmentChoices n) (b : AttachmentChoices m),
          (rootedMax a b : ℝ) ^ p ≤ C * scalePow r ((n : ℝ) * (m : ℝ)) := by
        intro a b
        have hrm : rootedMax a b ≤ 1 := by
          rcases hsmall1 with rfl | rfl
          · exact rootedMax_le_left a b
          · exact rootedMax_le_right a b
        have hrm1 : (rootedMax a b : ℝ) ^ p ≤ 1 := by
          have : (rootedMax a b : ℝ) ≤ 1 := by exact_mod_cast hrm
          exact pow_le_one₀ (by positivity) this
        have h1C : 1 ≤ C := by
          have : (1 : ℝ) ≤ (N₀ : ℝ) ^ p := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ N₀))
          exact le_trans this hCN0
        nlinarith
      calc ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices m, (rootedMax a b : ℝ) ^ p
          ≤ ∑ _a : AttachmentChoices n, ∑ _b : AttachmentChoices m, C * scalePow r ((n : ℝ) * (m : ℝ)) :=
            𝒩                 fun a _ => 𝒩                 fun b _ => hle1 a b
        _ = C * scalePow r ((n : ℝ) * (m : ℝ)) * ((n - 1).factorial : ℝ) * ((m - 1).factorial : ℝ) := by
            simp only [𝒬               , 𝒴               , card_attachmentChoices, nsmul_eq_mul]; ring
    -- Base case 2: n < N₀ ∧ m < N₀ (rootedMax ≤ n < N₀).
    by_cases hsmall2 : n < N₀ ∧ m < N₀
    · have hleN : ∀ (a : AttachmentChoices n) (b : AttachmentChoices m),
          (rootedMax a b : ℝ) ^ p ≤ C * scalePow r ((n : ℝ) * (m : ℝ)) := by
        intro a b
        have hrm : (rootedMax a b : ℝ) ≤ (N₀ : ℝ) := by
          exact_mod_cast le_trans (rootedMax_le_left a b) hsmall2.1.le
        have hpow : (rootedMax a b : ℝ) ^ p ≤ (N₀ : ℝ) ^ p := pow_le_pow_left₀ (by positivity) hrm p
        nlinarith
      calc ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices m, (rootedMax a b : ℝ) ^ p
          ≤ ∑ _a : AttachmentChoices n, ∑ _b : AttachmentChoices m, C * scalePow r ((n : ℝ) * (m : ℝ)) :=
            𝒩                 fun a _ => 𝒩                 fun b _ => hleN a b
        _ = C * scalePow r ((n : ℝ) * (m : ℝ)) * ((n - 1).factorial : ℝ) * ((m - 1).factorial : ℝ) := by
            simp only [𝒬               , 𝒴               , card_attachmentChoices, nsmul_eq_mul]; ring
    -- Inductive step: n ≥ 2, m ≥ 2, and (N₀ ≤ n ∨ N₀ ≤ m).
    have hn2 : 2 ≤ n := by omega
    have hm2 : 2 ≤ m := by omega
    have hlarge : N₀ ≤ n ∨ N₀ ≤ m := by omega
    -- Define the matching child-sum Z a b so rootedMax a b = 1 + Z a b.
    let Z : AttachmentChoices n → AttachmentChoices m → ℕ := fun a b =>
      (allMatchings (rootChildren a) (rootChildren b)).sup fun M =>
        ∑ e ∈ M, if _h : e.1 ∈ rootChildren a ∧ e.2 ∈ rootChildren b then
          rootedMax (fringeTree a e.1) (fringeTree b e.2) else 0
    have hrm_eq : ∀ a b, rootedMax a b = 1 + Z a b := fun a b =>
      rootedMax_pos_eq (by omega) (by omega) a b
    -- Step A: Pointwise weighted Jensen bound on (Z a b)^p.
    have hZ_jensen : ∀ (a : AttachmentChoices n) (b : AttachmentChoices m),
        (Z a b : ℝ) ^ p ≤
          (maxMatchWeight a b) ^ (p - 1) *
            ∑ r' ∈ rootChildren a, ∑ s' ∈ rootChildren b,
              (rootedMax (fringeTree a r') (fringeTree b s') : ℝ) ^ p /
                (𝒢         ((((fringe a r').card : ℝ) / (n : ℝ)) *
                  (((fringe b s').card : ℝ) / (m : ℝ)))) ^ (p - 1) := by
      intro a b
      obtain ⟨M, hM, hZM⟩ : ∃ M ∈ allMatchings (rootChildren a) (rootChildren b),
          Z a b = ∑ e ∈ M, if _h : e.1 ∈ rootChildren a ∧ e.2 ∈ rootChildren b then
            rootedMax (fringeTree a e.1) (fringeTree b e.2) else 0 := by
        obtain ⟨M, hM, hsup⟩ := 𝓒                        (allMatchings (rootChildren a) (rootChildren b))
          ⟨∅, empty_mem_allMatchings _ _⟩
          (fun M => ∑ e ∈ M, if _h : e.1 ∈ rootChildren a ∧ e.2 ∈ rootChildren b then
            rootedMax (fringeTree a e.1) (fringeTree b e.2) else 0)
        exact ⟨M, hM, hsup⟩
      have hM_spec := (mem_allMatchings _ _ _).mp hM
      have hZM_real : (Z a b : ℝ) = ∑ e ∈ M, (rootedMax (fringeTree a e.1) (fringeTree b e.2) : ℝ) := by
        rw [hZM]; push_cast
        refine 𝒦                rfl fun e he => ?_
        rw [dif_pos (hM_spec.1 e he)]
      rw [hZM_real]
      let w : Fin n × Fin m → ℝ := fun e =>
        𝒢         ((((fringe a e.1).card : ℝ) / (n : ℝ)) * (((fringe b e.2).card : ℝ) / (m : ℝ)))
      have hw_pos : ∀ e ∈ M, 0 < w e := by
        intro e _
        dsimp [w]
        apply 𝓎.mpr            
        apply mul_pos
        · exact div_pos (by exact_mod_cast fringe_card_pos a e.1) (by positivity)
        · exact div_pos (by exact_mod_cast fringe_card_pos b e.2) (by positivity)
      have hj := weighted_jensen_pow M p hp1 w
        (fun e => (rootedMax (fringeTree a e.1) (fringeTree b e.2) : ℝ))
        hw_pos (fun _ _ => by positivity)
      have hMw : ∑ e ∈ M, w e = matchWeight a b M := rfl
      rw [hMw] at hj
      have hA_ge : (matchWeight a b M) ^ (p - 1) ≤ (maxMatchWeight a b) ^ (p - 1) :=
        pow_le_pow_left₀ (𝒹                 fun e he => (hw_pos e he).le)
          (𝓬              (matchWeight a b) hM) (p - 1)
      have hM_sub : M ⊆ rootChildren a ×ˢ rootChildren b := fun e he =>
        𝓠.mpr                  (hM_spec.1 e he)
      have hsum_le : ∑ e ∈ M, (rootedMax (fringeTree a e.1) (fringeTree b e.2) : ℝ) ^ p / (w e) ^ (p - 1) ≤
          ∑ r' ∈ rootChildren a, ∑ s' ∈ rootChildren b,
            (rootedMax (fringeTree a r') (fringeTree b s') : ℝ) ^ p / (w (r', s')) ^ (p - 1) := by
        rw [← 𝔪                  ]
        exact 𝒰                                     hM_sub (fun _ _ _ => by positivity)
      calc (∑ e ∈ M, (rootedMax (fringeTree a e.1) (fringeTree b e.2) : ℝ)) ^ p
          ≤ (matchWeight a b M) ^ (p - 1) *
              ∑ e ∈ M, (rootedMax (fringeTree a e.1) (fringeTree b e.2) : ℝ) ^ p / (w e) ^ (p - 1) := hj
        _ ≤ (maxMatchWeight a b) ^ (p - 1) *
              ∑ r' ∈ rootChildren a, ∑ s' ∈ rootChildren b,
                (rootedMax (fringeTree a r') (fringeTree b s') : ℝ) ^ p / (w (r', s')) ^ (p - 1) :=
            mul_le_mul hA_ge hsum_le (𝒹                 fun _ _ => by positivity)
              (pow_nonneg (maxMatchWeight_nonneg a b) _)
    -- Step B: Fiber-level sum bound fixing (rootBranch a, rootBranch b) = (rootBranch a₀, rootBranch b₀).
    have hfiber_Z : ∀ (a₀ : AttachmentChoices n) (b₀ : AttachmentChoices m),
        ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => rootBranch a = rootBranch a₀),
          ∑ b ∈ 𝒜.filter           (fun b : AttachmentChoices m => rootBranch b = rootBranch b₀),
            (Z a b : ℝ) ^ p ≤
        ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => rootBranch a = rootBranch a₀),
          ∑ b ∈ 𝒜.filter           (fun b : AttachmentChoices m => rootBranch b = rootBranch b₀),
            C * scalePow r ((n : ℝ) * (m : ℝ)) * (maxMatchWeight a b) ^ (p - 1) * branchSum a * branchSum b := by
      intro a₀ b₀
      let Fa := 𝒜.filter           (fun a : AttachmentChoices n => rootBranch a = rootBranch a₀)
      let Fb := 𝒜.filter           (fun b : AttachmentChoices m => rootBranch b = rootBranch b₀)
      -- First rewrite the pointwise Jensen bound using constant a₀, b₀ geometry on Fa × Fb.
      have h1 : ∑ a ∈ Fa, ∑ b ∈ Fb, (Z a b : ℝ) ^ p ≤
          (maxMatchWeight a₀ b₀) ^ (p - 1) *
            ∑ r' ∈ rootChildren a₀, ∑ s' ∈ rootChildren b₀,
              (1 / (𝒢         ((((fringe a₀ r').card : ℝ) / (n : ℝ)) *
                (((fringe b₀ s').card : ℝ) / (m : ℝ)))) ^ (p - 1)) *
              ∑ a ∈ Fa, ∑ b ∈ Fb, (rootedMax (fringeTree a r') (fringeTree b s') : ℝ) ^ p := by
        have hpt : ∀ a ∈ Fa, ∀ b ∈ Fb,
            (Z a b : ℝ) ^ p ≤
              (maxMatchWeight a₀ b₀) ^ (p - 1) *
                ∑ r' ∈ rootChildren a₀, ∑ s' ∈ rootChildren b₀,
                  (1 / (𝒢         ((((fringe a₀ r').card : ℝ) / (n : ℝ)) *
                    (((fringe b₀ s').card : ℝ) / (m : ℝ)))) ^ (p - 1)) *
                  (rootedMax (fringeTree a r') (fringeTree b s') : ℝ) ^ p := by
          intro a ha b hb
          have hra : rootBranch a = rootBranch a₀ := (𝒞.mp                 ha).2
          have hrb : rootBranch b = rootBranch b₀ := (𝒞.mp                 hb).2
          have hj := hZ_jensen a b
          rw [rootBranch_eq_maxMatchWeight_eq hra hrb,
              rootBranch_eq_rootChildren_eq hra, rootBranch_eq_rootChildren_eq hrb] at hj
          refine le_trans hj (le_of_eq ?_)
          congr 1
          refine 𝒦                rfl fun r' hr' => 𝒦                rfl fun s' hs' => ?_
          have hfr : (fringe a r').card = (fringe a₀ r').card :=
            congrArg 𝔞           (rootBranch_eq_fringe_eq hra r' hr')
          have hfs : (fringe b s').card = (fringe b₀ s').card :=
            congrArg 𝔞           (rootBranch_eq_fringe_eq hrb s' hs')
          have hden : 𝒢         ((((fringe a r').card : ℝ) / (n : ℝ)) * (((fringe b s').card : ℝ) / (m : ℝ))) =
              𝒢         ((((fringe a₀ r').card : ℝ) / (n : ℝ)) * (((fringe b₀ s').card : ℝ) / (m : ℝ))) := by
            rw [hfr, hfs]
          rw [hden]
          ring
        calc ∑ a ∈ Fa, ∑ b ∈ Fb, (Z a b : ℝ) ^ p
            ≤ ∑ a ∈ Fa, ∑ b ∈ Fb,
                (maxMatchWeight a₀ b₀) ^ (p - 1) *
                  ∑ r' ∈ rootChildren a₀, ∑ s' ∈ rootChildren b₀,
                    (1 / (𝒢         ((((fringe a₀ r').card : ℝ) / (n : ℝ)) *
                      (((fringe b₀ s').card : ℝ) / (m : ℝ)))) ^ (p - 1)) *
                    (rootedMax (fringeTree a r') (fringeTree b s') : ℝ) ^ p :=
              𝒩                 fun a ha => 𝒩                 fun b hb => hpt a ha b hb
          _ = (maxMatchWeight a₀ b₀) ^ (p - 1) *
                ∑ r' ∈ rootChildren a₀, ∑ s' ∈ rootChildren b₀,
                  (1 / (𝒢         ((((fringe a₀ r').card : ℝ) / (n : ℝ)) *
                    (((fringe b₀ s').card : ℝ) / (m : ℝ)))) ^ (p - 1)) *
                  ∑ a ∈ Fa, ∑ b ∈ Fb, (rootedMax (fringeTree a r') (fringeTree b s') : ℝ) ^ p := by
              simp_rw [← 𝒱             ]
              congr 1
              trans (∑ r' ∈ rootChildren a₀, ∑ a ∈ Fa, ∑ b ∈ Fb, ∑ s' ∈ rootChildren b₀,
                (1 / (𝒢         ((((fringe a₀ r').card : ℝ) / (n : ℝ)) *
                  (((fringe b₀ s').card : ℝ) / (m : ℝ)))) ^ (p - 1)) *
                (rootedMax (fringeTree a r') (fringeTree b s') : ℝ) ^ p)
              · trans (∑ a ∈ Fa, ∑ r' ∈ rootChildren a₀, ∑ b ∈ Fb, ∑ s' ∈ rootChildren b₀,
                  (1 / (𝒢         ((((fringe a₀ r').card : ℝ) / (n : ℝ)) *
                    (((fringe b₀ s').card : ℝ) / (m : ℝ)))) ^ (p - 1)) *
                  (rootedMax (fringeTree a r') (fringeTree b s') : ℝ) ^ p)
                · refine 𝒦                rfl fun a _ => 𝒾              
                · exact 𝒾              
              · refine 𝒦                rfl fun r' _ => ?_
                trans (∑ a ∈ Fa, ∑ s' ∈ rootChildren b₀, ∑ b ∈ Fb,
                  (1 / (𝒢         ((((fringe a₀ r').card : ℝ) / (n : ℝ)) *
                    (((fringe b₀ s').card : ℝ) / (m : ℝ)))) ^ (p - 1)) *
                  (rootedMax (fringeTree a r') (fringeTree b s') : ℝ) ^ p)
                · refine 𝒦                rfl fun a _ => 𝒾              
                · rw [𝒾              ]
                  refine 𝒦                rfl fun s' _ => ?_
                  simp_rw [← 𝒱             ]
      -- Bound each (r', s') fiber double sum using sum_rootBranch_fiber_pair + IH.
      have h2 : ∀ r' ∈ rootChildren a₀, ∀ s' ∈ rootChildren b₀,
          ∑ a ∈ Fa, ∑ b ∈ Fb, (rootedMax (fringeTree a r') (fringeTree b s') : ℝ) ^ p ≤
            (Fa.card : ℝ) * (Fb.card : ℝ) * C *
              scalePow r (((fringe a₀ r').card : ℝ) * ((fringe b₀ s').card : ℝ)) := by
        intro r' hr' s' hs'
        have hlt1 := fringe_rootChild_card_lt a₀ hr'
        have hlt2 := fringe_rootChild_card_lt b₀ hs'
        have hpos1 := fringe_card_pos a₀ r'
        have hpos2 := fringe_card_pos b₀ s'
        have hih := ih ((fringe a₀ r').card + (fringe b₀ s').card) (by omega) rfl hpos1 hpos2
        have hpair := sum_rootBranch_fiber_pair a₀ b₀ r' hr' s' hs'
          (fun _ _ t1 t2 => (rootedMax t1 t2 : ℝ) ^ p)
        have hfac_pos : (0 : ℝ) <
            ((((fringe a₀ r').card - 1).factorial : ℝ) * (((fringe b₀ s').card - 1).factorial : ℝ)) := by
          positivity
        have hmul : ((((fringe a₀ r').card - 1).factorial : ℝ) * (((fringe b₀ s').card - 1).factorial : ℝ)) *
            ∑ a ∈ Fa, ∑ b ∈ Fb, (rootedMax (fringeTree a r') (fringeTree b s') : ℝ) ^ p ≤
            ((((fringe a₀ r').card - 1).factorial : ℝ) * (((fringe b₀ s').card - 1).factorial : ℝ)) *
              ((Fa.card : ℝ) * (Fb.card : ℝ) * C *
                scalePow r (((fringe a₀ r').card : ℝ) * ((fringe b₀ s').card : ℝ))) := by
          rw [hpair]
          calc (Fa.card : ℝ) * (Fb.card : ℝ) *
                ∑ t1 : AttachmentChoices (fringe a₀ r').card,
                  ∑ t2 : AttachmentChoices (fringe b₀ s').card, (rootedMax t1 t2 : ℝ) ^ p
              ≤ (Fa.card : ℝ) * (Fb.card : ℝ) *
                  (C * scalePow r (((fringe a₀ r').card : ℝ) * ((fringe b₀ s').card : ℝ)) *
                    (((fringe a₀ r').card - 1).factorial : ℝ) * (((fringe b₀ s').card - 1).factorial : ℝ)) :=
                mul_le_mul_of_nonneg_left hih (by positivity)
            _ = _ := by ring
        exact le_of_mul_le_mul_left hmul hfac_pos
      have h3 : (maxMatchWeight a₀ b₀) ^ (p - 1) *
            ∑ r' ∈ rootChildren a₀, ∑ s' ∈ rootChildren b₀,
              (1 / (𝒢         ((((fringe a₀ r').card : ℝ) / (n : ℝ)) *
                (((fringe b₀ s').card : ℝ) / (m : ℝ)))) ^ (p - 1)) *
              ∑ a ∈ Fa, ∑ b ∈ Fb, (rootedMax (fringeTree a r') (fringeTree b s') : ℝ) ^ p ≤
          (Fa.card : ℝ) * (Fb.card : ℝ) * C * scalePow r ((n : ℝ) * (m : ℝ)) *
            (maxMatchWeight a₀ b₀) ^ (p - 1) * branchSum a₀ * branchSum b₀ := by
        calc (maxMatchWeight a₀ b₀) ^ (p - 1) *
              ∑ r' ∈ rootChildren a₀, ∑ s' ∈ rootChildren b₀,
                (1 / (𝒢         ((((fringe a₀ r').card : ℝ) / (n : ℝ)) *
                  (((fringe b₀ s').card : ℝ) / (m : ℝ)))) ^ (p - 1)) *
                ∑ a ∈ Fa, ∑ b ∈ Fb, (rootedMax (fringeTree a r') (fringeTree b s') : ℝ) ^ p
            ≤ (maxMatchWeight a₀ b₀) ^ (p - 1) *
              ∑ r' ∈ rootChildren a₀, ∑ s' ∈ rootChildren b₀,
                (1 / (𝒢         ((((fringe a₀ r').card : ℝ) / (n : ℝ)) *
                  (((fringe b₀ s').card : ℝ) / (m : ℝ)))) ^ (p - 1)) *
                ((Fa.card : ℝ) * (Fb.card : ℝ) * C *
                  scalePow r (((fringe a₀ r').card : ℝ) * ((fringe b₀ s').card : ℝ))) := by
              refine mul_le_mul_of_nonneg_left (𝒩                 fun r' hr' =>
                𝒩                 fun s' hs' =>
                  mul_le_mul_of_nonneg_left (h2 r' hr' s' hs') (by positivity))
                (pow_nonneg (maxMatchWeight_nonneg a₀ b₀) _)
          _ = (Fa.card : ℝ) * (Fb.card : ℝ) * C * scalePow r ((n : ℝ) * (m : ℝ)) *
                (maxMatchWeight a₀ b₀) ^ (p - 1) * branchSum a₀ * branchSum b₀ := by
              have hterm_eq : ∀ r' ∈ rootChildren a₀, ∀ s' ∈ rootChildren b₀,
                  (1 / (𝒢         ((((fringe a₀ r').card : ℝ) / (n : ℝ)) *
                    (((fringe b₀ s').card : ℝ) / (m : ℝ)))) ^ (p - 1)) *
                  ((Fa.card : ℝ) * (Fb.card : ℝ) * C *
                    scalePow r (((fringe a₀ r').card : ℝ) * ((fringe b₀ s').card : ℝ))) =
                  ((Fa.card : ℝ) * (Fb.card : ℝ) * C * scalePow r ((n : ℝ) * (m : ℝ))) *
                    (qroot (((fringe a₀ r').card : ℝ) / (n : ℝ)) *
                     qroot (((fringe b₀ s').card : ℝ) / (m : ℝ))) := by
                intro r' _ s' _
                have hcan := scalePow_div_weight_pow (show 1 ≤ r by omega)
                  (show (0 : ℝ) < (n : ℝ) by positivity)
                  (show (0 : ℝ) < (m : ℝ) by positivity)
                  (show (0 : ℝ) < ((fringe a₀ r').card : ℝ) by exact_mod_cast fringe_card_pos a₀ r')
                  (show (0 : ℝ) < ((fringe b₀ s').card : ℝ) by exact_mod_cast fringe_card_pos b₀ s')
                have hdiv : (1 / (𝒢         ((((fringe a₀ r').card : ℝ) / (n : ℝ)) *
                    (((fringe b₀ s').card : ℝ) / (m : ℝ)))) ^ (p - 1)) *
                    ((Fa.card : ℝ) * (Fb.card : ℝ) * C *
                      scalePow r (((fringe a₀ r').card : ℝ) * ((fringe b₀ s').card : ℝ))) =
                    (Fa.card : ℝ) * (Fb.card : ℝ) * C *
                      (scalePow r (((fringe a₀ r').card : ℝ) * ((fringe b₀ s').card : ℝ)) /
                        (𝒢         ((((fringe a₀ r').card : ℝ) / (n : ℝ)) *
                          (((fringe b₀ s').card : ℝ) / (m : ℝ)))) ^ (2 * r - 1)) := by ring
                rw [hdiv, hcan]; ring
              rw [𝒦                rfl fun r' hr' => 𝒦                rfl fun s' hs' => hterm_eq r' hr' s' hs']
              simp_rw [← 𝒱             ]
              unfold branchSum
              rw [← 𝓜             ]
              ring
      have hconst : (Fa.card : ℝ) * (Fb.card : ℝ) * C * scalePow r ((n : ℝ) * (m : ℝ)) *
            (maxMatchWeight a₀ b₀) ^ (p - 1) * branchSum a₀ * branchSum b₀ =
          ∑ a ∈ Fa, ∑ b ∈ Fb,
            C * scalePow r ((n : ℝ) * (m : ℝ)) * (maxMatchWeight a b) ^ (p - 1) * branchSum a * branchSum b := by
        symm
        calc ∑ a ∈ Fa, ∑ b ∈ Fb,
              C * scalePow r ((n : ℝ) * (m : ℝ)) * (maxMatchWeight a b) ^ (p - 1) * branchSum a * branchSum b
            = ∑ _a ∈ Fa, ∑ _b ∈ Fb,
                C * scalePow r ((n : ℝ) * (m : ℝ)) * (maxMatchWeight a₀ b₀) ^ (p - 1) * branchSum a₀ * branchSum b₀ := by
              refine 𝒦                rfl fun a ha => 𝒦                rfl fun b hb => ?_
              have hra : rootBranch a = rootBranch a₀ := (𝒞.mp                 ha).2
              have hrb : rootBranch b = rootBranch b₀ := (𝒞.mp                 hb).2
              rw [rootBranch_eq_maxMatchWeight_eq hra hrb,
                  rootBranch_eq_branchSum_eq hra, rootBranch_eq_branchSum_eq hrb]
          _ = _ := by simp only [𝒬               , nsmul_eq_mul]; ring
      exact le_trans (le_trans h1 h3) (le_of_eq hconst)
    -- Step C: Sum hfiber_Z over all rootBranch fibers of a and b.
    have hZ_sum : ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices m, (Z a b : ℝ) ^ p ≤
        C * scalePow r ((n : ℝ) * (m : ℝ)) *
          ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices m,
            (maxMatchWeight a b) ^ (p - 1) * branchSum a * branchSum b := by
      let RBa := (𝒜           : Finset (AttachmentChoices n)).image rootBranch
      let RBb := (𝒜           : Finset (AttachmentChoices m)).image rootBranch
      have hpart_a : (𝒜           : Finset (AttachmentChoices n)) =
          RBa.biUnion fun rb => 𝒜.filter           fun a : AttachmentChoices n => rootBranch a = rb := by
        ext a; simp [RBa]
      have hpart_b : (𝒜           : Finset (AttachmentChoices m)) =
          RBb.biUnion fun rb => 𝒜.filter           fun b : AttachmentChoices m => rootBranch b = rb := by
        ext b; simp [RBb]
      have hdisj_a : 𝓅                    (RBa : Set (Fin n → Fin n))
          (fun rb => 𝒜.filter           fun a : AttachmentChoices n => rootBranch a = rb) := by
        intro r1 _ r2 _ hne; change Disjoint _ _; rw [𝒸                   ]
        intro a h1 h2; exact hne ((𝒞.mp                 h1).2.symm.trans (𝒞.mp                 h2).2)
      have hdisj_b : 𝓅                    (RBb : Set (Fin m → Fin m))
          (fun rb => 𝒜.filter           fun b : AttachmentChoices m => rootBranch b = rb) := by
        intro r1 _ r2 _ hne; change Disjoint _ _; rw [𝒸                   ]
        intro b h1 h2; exact hne ((𝒞.mp                 h1).2.symm.trans (𝒞.mp                 h2).2)
      have hstep : ∑ rba ∈ RBa, ∑ rbb ∈ RBb,
            ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => rootBranch a = rba),
              ∑ b ∈ 𝒜.filter           (fun b : AttachmentChoices m => rootBranch b = rbb),
                (Z a b : ℝ) ^ p ≤
          ∑ rba ∈ RBa, ∑ rbb ∈ RBb,
            ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => rootBranch a = rba),
              ∑ b ∈ 𝒜.filter           (fun b : AttachmentChoices m => rootBranch b = rbb),
                C * scalePow r ((n : ℝ) * (m : ℝ)) * (maxMatchWeight a b) ^ (p - 1) * branchSum a * branchSum b := by
        refine 𝒩                 fun rba hrba => 𝒩                 fun rbb hrbb => ?_
        rcases 𝒳.mp                hrba with ⟨a₀, _, rfl⟩
        rcases 𝒳.mp                hrbb with ⟨b₀, _, rfl⟩
        exact hfiber_Z a₀ b₀
      have hrew_gen : ∀ F : AttachmentChoices n → AttachmentChoices m → ℝ,
          ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices m, F a b =
          ∑ rba ∈ RBa, ∑ rbb ∈ RBb,
            ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => rootBranch a = rba),
              ∑ b ∈ 𝒜.filter           (fun b : AttachmentChoices m => rootBranch b = rbb), F a b := by
        intro F
        conv_lhs => rw [hpart_a, 𝓈                  hdisj_a]
        refine 𝒦                rfl fun rba _ => ?_
        trans (∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => rootBranch a = rba),
          ∑ rbb ∈ RBb, ∑ b ∈ 𝒜.filter           (fun b : AttachmentChoices m => rootBranch b = rbb), F a b)
        · refine 𝒦                rfl fun a _ => ?_
          conv_lhs => rw [hpart_b, 𝓈                  hdisj_b]
        · exact 𝒾              
      rw [hrew_gen (fun a b => (Z a b : ℝ) ^ p)]
      calc _ ≤ ∑ rba ∈ RBa, ∑ rbb ∈ RBb,
                ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => rootBranch a = rba),
                  ∑ b ∈ 𝒜.filter           (fun b : AttachmentChoices m => rootBranch b = rbb),
                    C * scalePow r ((n : ℝ) * (m : ℝ)) * (maxMatchWeight a b) ^ (p - 1) * branchSum a * branchSum b :=
              hstep
        _ = ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices m,
              C * scalePow r ((n : ℝ) * (m : ℝ)) * (maxMatchWeight a b) ^ (p - 1) * branchSum a * branchSum b :=
              (hrew_gen _).symm
        _ = C * scalePow r ((n : ℝ) * (m : ℝ)) *
              ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices m,
                (maxMatchWeight a b) ^ (p - 1) * branchSum a * branchSum b := by
              simp_rw [mul_assoc, ← 𝒱             ]
    -- Step D: Combine (1 + Z)^p ≤ (3/2)*Z^p + D with contraction hcontract!
    have hZ_contract : ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices m, (Z a b : ℝ) ^ p ≤
        (1 / 2 : ℝ) * C * scalePow r ((n : ℝ) * (m : ℝ)) *
          ((n - 1).factorial : ℝ) * ((m - 1).factorial : ℝ) := by
      have hc := hcontract hn2 hm2 hlarge
      calc ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices m, (Z a b : ℝ) ^ p
          ≤ C * scalePow r ((n : ℝ) * (m : ℝ)) *
              ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices m,
                (maxMatchWeight a b) ^ (p - 1) * branchSum a * branchSum b := hZ_sum
        _ ≤ C * scalePow r ((n : ℝ) * (m : ℝ)) *
              ((1 / 2 : ℝ) * ((n - 1).factorial : ℝ) * ((m - 1).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hc (mul_nonneg hC_pos.le (scalePow_nonneg r (by positivity)))
        _ = _ := by ring
    calc ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices m, (rootedMax a b : ℝ) ^ p
        ≤ ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices m, ((3 / 2 : ℝ) * (Z a b : ℝ) ^ p + D) := by
          refine 𝒩                 fun a _ => 𝒩                 fun b _ => ?_
          rw [hrm_eq a b]; push_cast
          exact one_add_pow_le hp1 (by positivity)
      _ = (3 / 2 : ℝ) * (∑ a : AttachmentChoices n, ∑ b : AttachmentChoices m, (Z a b : ℝ) ^ p) +
            D * ((n - 1).factorial : ℝ) * ((m - 1).factorial : ℝ) := by
          simp_rw [𝒶                     , ← 𝒱             , 𝒬               , 𝒴               ,
            card_attachmentChoices, nsmul_eq_mul]
          ring
      _ ≤ (3 / 2 : ℝ) * ((1 / 2 : ℝ) * C * scalePow r ((n : ℝ) * (m : ℝ)) *
            ((n - 1).factorial : ℝ) * ((m - 1).factorial : ℝ)) +
            (C / 4) * scalePow r ((n : ℝ) * (m : ℝ)) *
              ((n - 1).factorial : ℝ) * ((m - 1).factorial : ℝ) := by
          have hDle : D ≤ (C / 4) * scalePow r ((n : ℝ) * (m : ℝ)) := by nlinarith
          have hfac_nn : 0 ≤ ((n - 1).factorial : ℝ) * ((m - 1).factorial : ℝ) := by positivity
          have hterm2 : D * ((n - 1).factorial : ℝ) * ((m - 1).factorial : ℝ) ≤
              (C / 4) * scalePow r ((n : ℝ) * (m : ℝ)) *
                ((n - 1).factorial : ℝ) * ((m - 1).factorial : ℝ) := by
            have := mul_le_mul_of_nonneg_right hDle hfac_nn
            linarith
          linarith
      _ = C * scalePow r ((n : ℝ) * (m : ℝ)) * ((n - 1).factorial : ℝ) * ((m - 1).factorial : ℝ) := by ring

/-! ## Section 6: Fringe Moment Bound, Height Tail, and Disproof -/

/-- Elementary telescoping bound: ∑ k ∈ range n, 1 / (k + 1)^2 ≤ 2. -/
lemma sum_inv_sq_range_le :
    ∀ n : ℕ, 1 ≤ n → ∑ k ∈ 𝓍            n, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; norm_num
    have hm1 : 1 ≤ m := by omega
    have hih := ih hm1
    rw [𝔨                    ]
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hdiff : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
        field_simp; ring
      rw [hdiff]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith

lemma sum_inv_sq_fin_le_two (n : ℕ) :
    ∑ u : Fin n, (1 : ℝ) / ((u.val + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
  by_cases hn : n = 0
  · subst hn; norm_num
  have h1 := sum_inv_sq_range_le n (by omega)
  have h2 : ∑ u : Fin n, (1 : ℝ) / ((u.val + 1 : ℕ) : ℝ) ^ 2 =
      ∑ k ∈ 𝓍            n, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)]
  rw [h2]
  have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  linarith

/-- Polynomial Young inequality for scalePow: for r ≥ 1, W ≥ 0, L > 0,
    scalePow r W ≤ scalePow r L * (W^r / L^r + 1). -/
lemma scalePow_le_of_div {r : ℕ} (hr : 1 ≤ r) {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L) :
    scalePow r W ≤ scalePow r L * (W ^ r / L ^ r + 1) := by
  let s : ℝ := qroot (W / L)
  have hs0 : 0 ≤ s := qroot_nonneg _
  have hs4 : s ^ 4 = W / L := qroot_pow_four (div_nonneg hW hL.le)
  have hs2 : s ^ 2 = 𝒢         (W / L) := qroot_sq (div_nonneg hW hL.le)
  have hsc_div : scalePow r (W / L) = s ^ (4 * r - 1) := by
    unfold scalePow
    have hq : qroot (W / L) = s := rfl
    rw [hq, ← hs2]
    have h1 : (W / L) ^ (r - 1) = (s ^ 4) ^ (r - 1) := by rw [hs4]
    rw [h1, ← pow_mul, ← pow_add, ← pow_succ]
    congr 1; omega
  have hpow_div : W ^ r / L ^ r = s ^ (4 * r) := by
    rw [← div_pow, ← hs4, ← pow_mul]
  have hle_s : s ^ (4 * r - 1) ≤ s ^ (4 * r) + 1 := by
    by_cases hs1 : s ≤ 1
    · have h1 : s ^ (4 * r - 1) ≤ 1 := pow_le_one₀ hs0 hs1
      have h2 : 0 ≤ s ^ (4 * r) := pow_nonneg hs0 _
      linarith
    · have hs1' : 1 < s := lt_of_not_ge hs1
      have h1 : s ^ (4 * r - 1) ≤ s ^ (4 * r) :=
        pow_le_pow_right₀ hs1'.le (by omega)
      linarith
  have hmul : scalePow r W = scalePow r L * scalePow r (W / L) := by
    rw [scalePow_div r hW]
    have hLp : scalePow r L ≠ 0 := (scalePow_pos r hL).ne'
    field_simp
  rw [hmul, hsc_div, hpow_div]
  exact mul_le_mul_of_nonneg_left hle_s (scalePow_pos r hL).le

/-- Elementary binomial bounds from descending factorials. -/
lemma pow_le_factorial_mul_choose (W r : ℕ) (hW : 1 ≤ W) :
    W ^ r ≤ r.factorial * (W + r - 1).choose r := by
  rw [← 𝓏                                        , 𝓗                              ]
  calc W ^ r = ∏ _i ∈ 𝓍            r, W := by rw [𝓶                , 𝓹                ]
    _ ≤ ∏ i ∈ 𝓍            r, (W + r - 1 - i) := by
        apply 𝓭                   
        intro i hi
        rw [𝓥               ] at hi
        omega

lemma choose_ratio_le_pow (n u r : ℕ) (hn : 1 ≤ n) :
    ((n - 1 + r).choose r : ℝ) / ((u + r).choose r : ℝ) ≤
      (((n + r : ℕ) : ℝ) / ((u + 1 : ℕ) : ℝ)) ^ r := by
  have hden_pos_nat : 0 < (u + r).choose r := 𝔜              (by omega)
  have hden_pos : (0 : ℝ) < ((u + r).choose r : ℝ) := by exact_mod_cast hden_pos_nat
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast 𝓌                 r
  have hu_pos : (0 : ℝ) < ((u + 1 : ℕ) : ℝ) ^ r := by positivity
  rw [div_pow, div_le_div_iff₀ hden_pos hu_pos]
  have hnat : (n - 1 + r).choose r * (u + 1) ^ r ≤ (n + r) ^ r * (u + r).choose r := by
    apply Nat.le_of_mul_le_mul_left _ (𝓌                 r)
    have h1 : r.factorial * (n - 1 + r).choose r ≤ (n + r) ^ r := by
      rw [← 𝓏                                        , 𝓗                              ]
      calc ∏ i ∈ 𝓍            r, (n - 1 + r - i)
          ≤ ∏ _i ∈ 𝓍            r, (n + r) := by
            apply 𝓭                   ; intro i _; omega
        _ = (n + r) ^ r := by rw [𝓶                , 𝓹                ]
    have h2 : (u + 1) ^ r ≤ r.factorial * (u + r).choose r := by
      rw [← 𝓏                                        , 𝓗                              ]
      calc (u + 1) ^ r = ∏ _i ∈ 𝓍            r, (u + 1) := by rw [𝓶                , 𝓹                ]
        _ ≤ ∏ i ∈ 𝓍            r, (u + r - i) := by
            apply 𝓭                   ; intro i hi; rw [𝓥               ] at hi; omega
    calc r.factorial * ((n - 1 + r).choose r * (u + 1) ^ r)
        = (r.factorial * (n - 1 + r).choose r) * (u + 1) ^ r := by ring
      _ ≤ (n + r) ^ r * (r.factorial * (u + r).choose r) := Nat.mul_le_mul h1 h2
      _ = r.factorial * ((n + r) ^ r * (u + r).choose r) := by ring
  exact_mod_cast hnat

/-- Bound on ∑ u : Fin n, ∑ a : AttachmentChoices n, scalePow r (fringe a u).card for r ≥ 3. -/
lemma sum_fringe_scalePow_le {n r : ℕ} (hn : 1 ≤ n) (hr : 3 ≤ r) :
    ∑ u : Fin n, ∑ a : AttachmentChoices n, scalePow r ((fringe a u).card : ℝ) ≤
      4 * scalePow r (r.factorial : ℝ) * scalePow r ((n + r : ℕ) : ℝ) * ((n - 1).factorial : ℝ) := by
  have hu_bound : ∀ u : Fin n,
      ∑ a : AttachmentChoices n, scalePow r ((fringe a u).card : ℝ) ≤
        2 * scalePow r (r.factorial : ℝ) * scalePow r ((n + r : ℕ) : ℝ) *
          ((1 : ℝ) / ((u.val + 1 : ℕ) : ℝ) ^ 2) * ((n - 1).factorial : ℝ) := by
    intro u
    -- Step 1: r-th moment bound from sum_fringe_choose.
    have hpow_r : ∑ a : AttachmentChoices n, ((fringe a u).card : ℝ) ^ r ≤
        (r.factorial : ℝ) * (((n + r : ℕ) : ℝ) / ((u.val + 1 : ℕ) : ℝ)) ^ r * ((n - 1).factorial : ℝ) := by
      have hpolya := sum_fringe_choose r (by omega) n hn u
      have hpolya_r : ((u.val + r).choose r : ℝ) *
          ∑ a : AttachmentChoices n, (((fringe a u).card + r - 1).choose r : ℝ) =
          ((n - 1 + r).choose r : ℝ) * ((n - 1).factorial : ℝ) := by exact_mod_cast hpolya
      have hden_pos : (0 : ℝ) < ((u.val + r).choose r : ℝ) := by
        exact_mod_cast 𝔜              (show r ≤ u.val + r by omega)
      have hchoose_sum : ∑ a : AttachmentChoices n, (((fringe a u).card + r - 1).choose r : ℝ) =
          (((n - 1 + r).choose r : ℝ) / ((u.val + r).choose r : ℝ)) * ((n - 1).factorial : ℝ) := by
        field_simp [hden_pos.ne']
        linarith
      calc ∑ a : AttachmentChoices n, ((fringe a u).card : ℝ) ^ r
          ≤ ∑ a : AttachmentChoices n, (r.factorial : ℝ) * (((fringe a u).card + r - 1).choose r : ℝ) := by
            refine 𝒩                 fun a _ => ?_
            exact_mod_cast pow_le_factorial_mul_choose (fringe a u).card r (fringe_card_pos a u)
        _ = (r.factorial : ℝ) * ∑ a : AttachmentChoices n, (((fringe a u).card + r - 1).choose r : ℝ) := by
            rw [← 𝒱             ]
        _ = (r.factorial : ℝ) * ((((n - 1 + r).choose r : ℝ) / ((u.val + r).choose r : ℝ)) *
              ((n - 1).factorial : ℝ)) := by rw [hchoose_sum]
        _ ≤ (r.factorial : ℝ) * ((((n + r : ℕ) : ℝ) / ((u.val + 1 : ℕ) : ℝ)) ^ r *
              ((n - 1).factorial : ℝ)) := by
            gcongr; exact choose_ratio_le_pow n u.val r hn
        _ = _ := by ring
    -- Step 2: Apply scalePow_le_of_div with L = r! * ((n + r) / (u + 1)).
    let L : ℝ := (r.factorial : ℝ) * (((n + r : ℕ) : ℝ) / ((u.val + 1 : ℕ) : ℝ))
    have hL_pos : 0 < L := by
      dsimp [L]
      have : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast 𝓌                 r
      positivity
    have hfac_pow : (r.factorial : ℝ) ≤ (r.factorial : ℝ) ^ r := by
      have h1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by exact_mod_cast 𝓌                 r
      exact le_self_pow₀ h1 (by omega)
    have hdiv_sum : ∑ a : AttachmentChoices n, ((fringe a u).card : ℝ) ^ r / L ^ r ≤
        ((n - 1).factorial : ℝ) := by
      rw [← 𝒽             , div_le_iff₀ (pow_pos hL_pos r)]
      have hLr : L ^ r = (r.factorial : ℝ) ^ r * (((n + r : ℕ) : ℝ) / ((u.val + 1 : ℕ) : ℝ)) ^ r := by
        dsimp [L]; rw [mul_pow]
      rw [hLr]
      calc ∑ a : AttachmentChoices n, ((fringe a u).card : ℝ) ^ r
          ≤ (r.factorial : ℝ) * (((n + r : ℕ) : ℝ) / ((u.val + 1 : ℕ) : ℝ)) ^ r * ((n - 1).factorial : ℝ) :=
            hpow_r
        _ ≤ (r.factorial : ℝ) ^ r * (((n + r : ℕ) : ℝ) / ((u.val + 1 : ℕ) : ℝ)) ^ r * ((n - 1).factorial : ℝ) := by
            gcongr
        _ = _ := by ring
    have hsum_sc : ∑ a : AttachmentChoices n, scalePow r ((fringe a u).card : ℝ) ≤
        2 * scalePow r L * ((n - 1).factorial : ℝ) := by
      calc ∑ a : AttachmentChoices n, scalePow r ((fringe a u).card : ℝ)
          ≤ ∑ a : AttachmentChoices n, scalePow r L * (((fringe a u).card : ℝ) ^ r / L ^ r + 1) :=
            𝒩                 fun a _ => scalePow_le_of_div (by omega) (by positivity) hL_pos
        _ = scalePow r L * ((∑ a : AttachmentChoices n, ((fringe a u).card : ℝ) ^ r / L ^ r) +
              ((n - 1).factorial : ℝ)) := by
            rw [← 𝒱             , 𝒶                     , 𝒬               , 𝒴               ,
              card_attachmentChoices, nsmul_eq_mul, mul_one]
        _ ≤ scalePow r L * (((n - 1).factorial : ℝ) + ((n - 1).factorial : ℝ)) := by
            exact mul_le_mul_of_nonneg_left (add_le_add hdiv_sum le_rfl) (scalePow_pos r hL_pos).le
        _ = 2 * scalePow r L * ((n - 1).factorial : ℝ) := by ring
    -- Step 3: Simplify scalePow r L and bound 1 / scalePow r (u + 1) ≤ 1 / (u + 1)^2.
    have hscL : scalePow r L =
        scalePow r (r.factorial : ℝ) * (scalePow r ((n + r : ℕ) : ℝ) / scalePow r ((u.val + 1 : ℕ) : ℝ)) := by
      dsimp [L]
      rw [scalePow_mul r (by positivity) (by positivity), scalePow_div r (by positivity)]
    have hu_sq_le : ((u.val + 1 : ℕ) : ℝ) ^ 2 ≤ scalePow r ((u.val + 1 : ℕ) : ℝ) := by
      unfold scalePow
      have hu1 : (1 : ℝ) ≤ ((u.val + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ u.val + 1 by omega)
      have hpow : ((u.val + 1 : ℕ) : ℝ) ^ 2 ≤ ((u.val + 1 : ℕ) : ℝ) ^ (r - 1) :=
        pow_le_pow_right₀ hu1 (by omega)
      have hsq : (1 : ℝ) ≤ 𝒢         ((u.val + 1 : ℕ) : ℝ) := by
        rw [← 𝓲            ]; exact 𝓐                 hu1
      have hq : (1 : ℝ) ≤ qroot ((u.val + 1 : ℕ) : ℝ) := by
        unfold qroot; rw [← 𝓲            ]; exact 𝓐                 hsq
      have h12 : ((u.val + 1 : ℕ) : ℝ) ^ 2 ≤ ((u.val + 1 : ℕ) : ℝ) ^ (r - 1) * 𝒢         ((u.val + 1 : ℕ) : ℝ) := by
        nlinarith
      nlinarith
    have hinv_le : 1 / scalePow r ((u.val + 1 : ℕ) : ℝ) ≤ 1 / ((u.val + 1 : ℕ) : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) hu_sq_le
    have hL_le : scalePow r L ≤
        scalePow r (r.factorial : ℝ) * scalePow r ((n + r : ℕ) : ℝ) *
          ((1 : ℝ) / ((u.val + 1 : ℕ) : ℝ) ^ 2) := by
      rw [hscL]
      have hrew : scalePow r (r.factorial : ℝ) * (scalePow r ((n + r : ℕ) : ℝ) / scalePow r ((u.val + 1 : ℕ) : ℝ)) =
          scalePow r (r.factorial : ℝ) * scalePow r ((n + r : ℕ) : ℝ) * (1 / scalePow r ((u.val + 1 : ℕ) : ℝ)) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hinv_le
        (mul_nonneg (scalePow_nonneg r (by positivity)) (scalePow_nonneg r (by positivity)))
    calc ∑ a : AttachmentChoices n, scalePow r ((fringe a u).card : ℝ)
        ≤ 2 * scalePow r L * ((n - 1).factorial : ℝ) := hsum_sc
      _ ≤ 2 * (scalePow r (r.factorial : ℝ) * scalePow r ((n + r : ℕ) : ℝ) *
            ((1 : ℝ) / ((u.val + 1 : ℕ) : ℝ) ^ 2)) * ((n - 1).factorial : ℝ) := by gcongr
      _ = _ := by ring
  calc ∑ u : Fin n, ∑ a : AttachmentChoices n, scalePow r ((fringe a u).card : ℝ)
      ≤ ∑ u : Fin n, 2 * scalePow r (r.factorial : ℝ) * scalePow r ((n + r : ℕ) : ℝ) *
          ((1 : ℝ) / ((u.val + 1 : ℕ) : ℝ) ^ 2) * ((n - 1).factorial : ℝ) :=
        𝒩                 fun u _ => hu_bound u
    _ = 2 * scalePow r (r.factorial : ℝ) * scalePow r ((n + r : ℕ) : ℝ) * ((n - 1).factorial : ℝ) *
          ∑ u : Fin n, (1 : ℝ) / ((u.val + 1 : ℕ) : ℝ) ^ 2 := by
        rw [𝒱             ]
        refine 𝒦                rfl fun u _ => by ring
    _ ≤ 2 * scalePow r (r.factorial : ℝ) * scalePow r ((n + r : ℕ) : ℝ) * ((n - 1).factorial : ℝ) * 2 := by
        exact mul_le_mul_of_nonneg_left (sum_inv_sq_fin_le_two n)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (scalePow_nonneg r (by positivity)))
            (scalePow_nonneg r (by positivity))) (by positivity))
    _ = 4 * scalePow r (r.factorial : ℝ) * scalePow r ((n + r : ℕ) : ℝ) * ((n - 1).factorial : ℝ) := by ring

/-- Moment bound on maxRootedFringe: there exist r ≥ 3 and K > 0 such that for all n ≥ r,
    ∑ a, ∑ b, (maxRootedFringe a b)^(2*r) ≤ K * n^(2*r - 1) * √n * (n - 1)!^2. -/
theorem exists_maxRootedFringe_moment_bound :
    ∃ (r : ℕ) (K : ℝ), 3 ≤ r ∧ 0 < K ∧
      ∀ n : ℕ, r ≤ n →
        ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices n, (maxRootedFringe a b : ℝ) ^ (2 * r) ≤
          K * (n : ℝ) ^ (2 * r - 1) * 𝒢         (n : ℝ) * ((n - 1).factorial : ℝ) ^ 2 := by
  obtain ⟨r, C, hr3, hC_pos, hrooted⟩ := exists_rootedMax_moment_bound
  let p : ℕ := 2 * r
  let K : ℝ := C * (4 * scalePow r (r.factorial : ℝ)) ^ 2 * ((2 : ℝ) ^ (2 * r - 1) * 𝒢         2)
  have hK_pos : 0 < K := by
    dsimp [K]
    have h1 : 0 < scalePow r (r.factorial : ℝ) := scalePow_pos r (by exact_mod_cast 𝓌                 r)
    have h2 : 0 < 𝒢         2 := 𝓎.mpr             (by norm_num)
    positivity
  refine ⟨r, K, hr3, hK_pos, ?_⟩
  intro n hnr
  have hn1 : 1 ≤ n := by omega
  -- Step 1: Pointwise max^p ≤ ∑ u, ∑ v, rootedMax(fringe u, fringe v)^p.
  have hpt : ∀ a b : AttachmentChoices n,
      (maxRootedFringe a b : ℝ) ^ p ≤
        ∑ u : Fin n, ∑ v : Fin n, (rootedMax (fringeTree a u) (fringeTree b v) : ℝ) ^ p := by
    intro a b
    have hne : ((𝒜           : Finset (Fin n)) ×ˢ (𝒜           : Finset (Fin n))).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), 𝓠.mpr                  ⟨𝒥               _, 𝒥               _⟩⟩
    obtain ⟨⟨u, v⟩, _, hsup⟩ := 𝓒                       
      ((𝒜           : Finset (Fin n)) ×ˢ (𝒜           : Finset (Fin n))) hne
      (fun q : Fin n × Fin n => rootedMax (fringeTree a q.1) (fringeTree b q.2))
    have hmeq : maxRootedFringe a b = rootedMax (fringeTree a u) (fringeTree b v) := hsup
    rw [hmeq]
    have h1 : (rootedMax (fringeTree a u) (fringeTree b v) : ℝ) ^ p ≤
        ∑ v' : Fin n, (rootedMax (fringeTree a u) (fringeTree b v') : ℝ) ^ p :=
      𝓑                    (f := fun v' : Fin n => (rootedMax (fringeTree a u) (fringeTree b v') : ℝ) ^ p)
        (fun _ _ => by positivity) (𝒥               v)
    have h2 : (∑ v' : Fin n, (rootedMax (fringeTree a u) (fringeTree b v') : ℝ) ^ p) ≤
        ∑ u' : Fin n, ∑ v' : Fin n, (rootedMax (fringeTree a u') (fringeTree b v') : ℝ) ^ p :=
      𝓑                   
        (f := fun u' : Fin n => ∑ v' : Fin n, (rootedMax (fringeTree a u') (fringeTree b v') : ℝ) ^ p)
        (fun _ _ => 𝒹                 fun _ _ => by positivity) (𝒥               u)
    exact le_trans h1 h2
  -- Step 2: For fixed u, v : Fin n, bound ∑ a, ∑ b, rootedMax(fringeTree a u, fringeTree b v)^p
  -- by C * (∑ a, scalePow r (fringe a u).card) * (∑ b, scalePow r (fringe b v).card).
  have huv_bound : ∀ u v : Fin n,
      ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices n,
        (rootedMax (fringeTree a u) (fringeTree b v) : ℝ) ^ p ≤
        C * (∑ a : AttachmentChoices n, scalePow r ((fringe a u).card : ℝ)) *
            (∑ b : AttachmentChoices n, scalePow r ((fringe b v).card : ℝ)) := by
    intro u v
    let Fu := (𝒜           : Finset (AttachmentChoices n)).image (fun a => fringe a u)
    let Gv := (𝒜           : Finset (AttachmentChoices n)).image (fun b => fringe b v)
    have hpart_u : (𝒜           : Finset (AttachmentChoices n)) =
        Fu.biUnion fun F => 𝒜.filter           fun a : AttachmentChoices n => fringe a u = F := by
      ext a; simp [Fu]
    have hpart_v : (𝒜           : Finset (AttachmentChoices n)) =
        Gv.biUnion fun G => 𝒜.filter           fun b : AttachmentChoices n => fringe b v = G := by
      ext b; simp [Gv]
    have hdisj_u : 𝓅                    (Fu : Set (Finset (Fin n)))
        (fun F => 𝒜.filter           fun a : AttachmentChoices n => fringe a u = F) := by
      intro F1 _ F2 _ hne; change Disjoint _ _; rw [𝒸                   ]
      intro a h1 h2; exact hne ((𝒞.mp                 h1).2.symm.trans (𝒞.mp                 h2).2)
    have hdisj_v : 𝓅                    (Gv : Set (Finset (Fin n)))
        (fun G => 𝒜.filter           fun b : AttachmentChoices n => fringe b v = G) := by
      intro G1 _ G2 _ hne; change Disjoint _ _; rw [𝒸                   ]
      intro b h1 h2; exact hne ((𝒞.mp                 h1).2.symm.trans (𝒞.mp                 h2).2)
    have hFG : ∀ F ∈ Fu, ∀ G ∈ Gv,
        ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => fringe a u = F),
          ∑ b ∈ 𝒜.filter           (fun b : AttachmentChoices n => fringe b v = G),
            (rootedMax (fringeTree a u) (fringeTree b v) : ℝ) ^ p ≤
        C * ((𝒜.filter           (fun a : AttachmentChoices n => fringe a u = F)).card : ℝ) *
            scalePow r (F.card : ℝ) *
            ((𝒜.filter           (fun b : AttachmentChoices n => fringe b v = G)).card : ℝ) *
            scalePow r (G.card : ℝ) := by
      intro F hF G hG
      rcases 𝒳.mp                hF with ⟨a₀, _, rfl⟩
      rcases 𝒳.mp                hG with ⟨b₀, _, rfl⟩
      have huF : u ∈ fringe a₀ u := self_mem_fringe a₀ u
      have hminF : ∀ w ∈ fringe a₀ u, u ≤ w := fun w hw => isAnc_le a₀ u w ((mem_fringe a₀ u w).mp hw)
      have hvG : v ∈ fringe b₀ v := self_mem_fringe b₀ v
      have hminG : ∀ w ∈ fringe b₀ v, v ≤ w := fun w hw => isAnc_le b₀ v w ((mem_fringe b₀ v w).mp hw)
      have hinner : ∀ a : AttachmentChoices n,
          ∑ b ∈ 𝒜.filter           (fun b : AttachmentChoices n => fringe b v = fringe b₀ v),
            (rootedMax (fringeTree a u) (fringeTree b v) : ℝ) ^ p =
          (𝓀            (OutsideChoices n v (fringe b₀ v)) : ℝ) *
            ∑ t2 : AttachmentChoices (fringe b₀ v).card,
              (rootedMax (fringeTree a u) t2 : ℝ) ^ p :=
        fun a => sum_fringe_fiber v (fringe b₀ v) hvG hminG (fun _ t2 => (rootedMax (fringeTree a u) t2 : ℝ) ^ p)
      have hdouble :
          ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => fringe a u = fringe a₀ u),
            ∑ b ∈ 𝒜.filter           (fun b : AttachmentChoices n => fringe b v = fringe b₀ v),
              (rootedMax (fringeTree a u) (fringeTree b v) : ℝ) ^ p =
          (𝓀            (OutsideChoices n u (fringe a₀ u)) : ℝ) *
          (𝓀            (OutsideChoices n v (fringe b₀ v)) : ℝ) *
            ∑ t1 : AttachmentChoices (fringe a₀ u).card,
              ∑ t2 : AttachmentChoices (fringe b₀ v).card,
                (rootedMax t1 t2 : ℝ) ^ p := by
        rw [𝒦                rfl fun a _ => hinner a, ← 𝒱             ]
        rw [sum_fringe_fiber u (fringe a₀ u) huF hminF
          (fun _ t1 => ∑ t2 : AttachmentChoices (fringe b₀ v).card, (rootedMax t1 t2 : ℝ) ^ p)]
        ring
      have hrm := hrooted (fringe_card_pos a₀ u) (fringe_card_pos b₀ v)
      have hcardF : ((𝒜.filter           (fun a : AttachmentChoices n => fringe a u = fringe a₀ u)).card : ℝ) =
          (((fringe a₀ u).card - 1).factorial : ℝ) * (𝓀            (OutsideChoices n u (fringe a₀ u)) : ℝ) := by
        exact_mod_cast card_fringe_fiber u (fringe a₀ u) huF hminF
      have hcardG : ((𝒜.filter           (fun b : AttachmentChoices n => fringe b v = fringe b₀ v)).card : ℝ) =
          (((fringe b₀ v).card - 1).factorial : ℝ) * (𝓀            (OutsideChoices n v (fringe b₀ v)) : ℝ) := by
        exact_mod_cast card_fringe_fiber v (fringe b₀ v) hvG hminG
      rw [hdouble, hcardF, hcardG]
      calc (𝓀            (OutsideChoices n u (fringe a₀ u)) : ℝ) *
            (𝓀            (OutsideChoices n v (fringe b₀ v)) : ℝ) *
              ∑ t1 : AttachmentChoices (fringe a₀ u).card,
                ∑ t2 : AttachmentChoices (fringe b₀ v).card, (rootedMax t1 t2 : ℝ) ^ p
          ≤ (𝓀            (OutsideChoices n u (fringe a₀ u)) : ℝ) *
            (𝓀            (OutsideChoices n v (fringe b₀ v)) : ℝ) *
              (C * scalePow r (((fringe a₀ u).card : ℝ) * ((fringe b₀ v).card : ℝ)) *
                (((fringe a₀ u).card - 1).factorial : ℝ) * (((fringe b₀ v).card - 1).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hrm (by positivity)
        _ = _ := by
            rw [scalePow_mul r (𝔚               _) (𝔚               _)]
            ring
    have hsum_u : ∑ F ∈ Fu, ((𝒜.filter           (fun a : AttachmentChoices n => fringe a u = F)).card : ℝ) *
          scalePow r (F.card : ℝ) =
        ∑ a : AttachmentChoices n, scalePow r ((fringe a u).card : ℝ) := by
      conv_rhs => arg 1; rw [hpart_u]
      rw [𝓈                  hdisj_u]
      refine 𝒦                rfl fun F _ => ?_
      have hconst : ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => fringe a u = F),
          scalePow r ((fringe a u).card : ℝ) =
          ∑ _a ∈ 𝒜.filter           (fun a : AttachmentChoices n => fringe a u = F),
            scalePow r (F.card : ℝ) :=
        𝒦                rfl fun a ha => by rw [(𝒞.mp                 ha).2]
      rw [hconst, 𝒬               , nsmul_eq_mul]
    have hsum_v : ∑ G ∈ Gv, ((𝒜.filter           (fun b : AttachmentChoices n => fringe b v = G)).card : ℝ) *
          scalePow r (G.card : ℝ) =
        ∑ b : AttachmentChoices n, scalePow r ((fringe b v).card : ℝ) := by
      conv_rhs => arg 1; rw [hpart_v]
      rw [𝓈                  hdisj_v]
      refine 𝒦                rfl fun G _ => ?_
      have hconst : ∑ b ∈ 𝒜.filter           (fun b : AttachmentChoices n => fringe b v = G),
          scalePow r ((fringe b v).card : ℝ) =
          ∑ _b ∈ 𝒜.filter           (fun b : AttachmentChoices n => fringe b v = G),
            scalePow r (G.card : ℝ) :=
        𝒦                rfl fun b hb => by rw [(𝒞.mp                 hb).2]
      rw [hconst, 𝒬               , nsmul_eq_mul]
    have hrew : ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices n,
          (rootedMax (fringeTree a u) (fringeTree b v) : ℝ) ^ p =
        ∑ F ∈ Fu, ∑ G ∈ Gv,
          ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => fringe a u = F),
            ∑ b ∈ 𝒜.filter           (fun b : AttachmentChoices n => fringe b v = G),
              (rootedMax (fringeTree a u) (fringeTree b v) : ℝ) ^ p := by
      conv_lhs => arg 1; rw [hpart_u]
      rw [𝓈                  hdisj_u]
      refine 𝒦                rfl fun F _ => ?_
      trans (∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => fringe a u = F),
        ∑ G ∈ Gv, ∑ b ∈ 𝒜.filter           (fun b : AttachmentChoices n => fringe b v = G),
          (rootedMax (fringeTree a u) (fringeTree b v) : ℝ) ^ p)
      · refine 𝒦                rfl fun a _ => ?_
        conv_lhs => arg 1; rw [hpart_v]
        rw [𝓈                  hdisj_v]
      · exact 𝒾              
    rw [hrew]
    calc ∑ F ∈ Fu, ∑ G ∈ Gv,
            ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => fringe a u = F),
              ∑ b ∈ 𝒜.filter           (fun b : AttachmentChoices n => fringe b v = G),
                (rootedMax (fringeTree a u) (fringeTree b v) : ℝ) ^ p
        ≤ ∑ F ∈ Fu, ∑ G ∈ Gv,
            C * ((𝒜.filter           (fun a : AttachmentChoices n => fringe a u = F)).card : ℝ) *
              scalePow r (F.card : ℝ) *
              ((𝒜.filter           (fun b : AttachmentChoices n => fringe b v = G)).card : ℝ) *
              scalePow r (G.card : ℝ) :=
          𝒩                 fun F hF => 𝒩                 fun G hG => hFG F hF G hG
      _ = C * (∑ F ∈ Fu, ((𝒜.filter           (fun a : AttachmentChoices n => fringe a u = F)).card : ℝ) *
                scalePow r (F.card : ℝ)) *
              (∑ G ∈ Gv, ((𝒜.filter           (fun b : AttachmentChoices n => fringe b v = G)).card : ℝ) *
                scalePow r (G.card : ℝ)) := by
          have hlin : ∀ F G : Finset (Fin n),
              C * ((𝒜.filter           (fun a : AttachmentChoices n => fringe a u = F)).card : ℝ) *
                scalePow r (F.card : ℝ) *
                ((𝒜.filter           (fun b : AttachmentChoices n => fringe b v = G)).card : ℝ) *
                scalePow r (G.card : ℝ) =
              C * (((𝒜.filter           (fun a : AttachmentChoices n => fringe a u = F)).card : ℝ) *
                scalePow r (F.card : ℝ)) *
                (((𝒜.filter           (fun b : AttachmentChoices n => fringe b v = G)).card : ℝ) *
                scalePow r (G.card : ℝ)) := fun F G => by ring
          simp_rw [hlin, ← 𝒱             , ← 𝓜             ]
          have hpull : ∑ x ∈ Fu, C * (((𝒜.filter           (fun a : AttachmentChoices n => fringe a u = x)).card : ℝ) *
              scalePow r (x.card : ℝ)) =
              C * ∑ x ∈ Fu, ((𝒜.filter           (fun a : AttachmentChoices n => fringe a u = x)).card : ℝ) *
                scalePow r (x.card : ℝ) := by rw [𝒱             ]
          rw [hpull]
      _ = C * (∑ a : AttachmentChoices n, scalePow r ((fringe a u).card : ℝ)) *
              (∑ b : AttachmentChoices n, scalePow r ((fringe b v).card : ℝ)) := by
          rw [hsum_u, hsum_v]
  -- Step 3: Sum over u, v and use sum_fringe_scalePow_le + n + r ≤ 2*n.
  have hswap : ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices n,
        ∑ u : Fin n, ∑ v : Fin n, (rootedMax (fringeTree a u) (fringeTree b v) : ℝ) ^ p =
      ∑ u : Fin n, ∑ v : Fin n, ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices n,
        (rootedMax (fringeTree a u) (fringeTree b v) : ℝ) ^ p := by
    trans (∑ a : AttachmentChoices n, ∑ u : Fin n, ∑ b : AttachmentChoices n, ∑ v : Fin n,
      (rootedMax (fringeTree a u) (fringeTree b v) : ℝ) ^ p)
    · refine 𝒦                rfl fun a _ => 𝒾              
    · rw [𝒾              ]
      refine 𝒦                rfl fun u _ => ?_
      trans (∑ a : AttachmentChoices n, ∑ v : Fin n, ∑ b : AttachmentChoices n,
        (rootedMax (fringeTree a u) (fringeTree b v) : ℝ) ^ p)
      · refine 𝒦                rfl fun a _ => 𝒾              
      · exact 𝒾              
  have hsc_sq : (scalePow r ((n + r : ℕ) : ℝ)) ^ 2 ≤
      ((2 : ℝ) ^ (2 * r - 1) * 𝒢         2) * (n : ℝ) ^ (2 * r - 1) * 𝒢         (n : ℝ) := by
    have hnr_le : ((n + r : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
      have : n + r ≤ 2 * n := by omega
      exact_mod_cast this
    have hnn : (0 : ℝ) ≤ ((n + r : ℕ) : ℝ) := by positivity
    have hsq_eq : (scalePow r ((n + r : ℕ) : ℝ)) ^ 2 =
        ((n + r : ℕ) : ℝ) ^ (2 * r - 1) * 𝒢         ((n + r : ℕ) : ℝ) := by
      unfold scalePow
      have hq2 : (qroot ((n + r : ℕ) : ℝ)) ^ 2 = 𝒢         ((n + r : ℕ) : ℝ) := qroot_sq hnn
      have hs2 : (𝒢         ((n + r : ℕ) : ℝ)) ^ 2 = ((n + r : ℕ) : ℝ) := 𝒿            hnn
      have hpow : 2 * r - 1 = 2 * (r - 1) + 1 := by omega
      conv_rhs => rw [hpow, pow_succ, pow_mul]
      calc (((n + r : ℕ) : ℝ) ^ (r - 1) * 𝒢         ((n + r : ℕ) : ℝ) * qroot ((n + r : ℕ) : ℝ)) ^ 2
          = (((n + r : ℕ) : ℝ) ^ (r - 1)) ^ 2 * (𝒢         ((n + r : ℕ) : ℝ)) ^ 2 *
              (qroot ((n + r : ℕ) : ℝ)) ^ 2 := by ring
        _ = (((n + r : ℕ) : ℝ) ^ 2) ^ (r - 1) * ((n + r : ℕ) : ℝ) * 𝒢         ((n + r : ℕ) : ℝ) := by
            rw [← pow_mul, mul_comm (r - 1) 2, pow_mul, hs2, hq2]
    rw [hsq_eq]
    have h1 : ((n + r : ℕ) : ℝ) ^ (2 * r - 1) ≤ (2 * (n : ℝ)) ^ (2 * r - 1) :=
      pow_le_pow_left₀ hnn hnr_le _
    have h2 : 𝒢         ((n + r : ℕ) : ℝ) ≤ 𝒢         (2 * (n : ℝ)) := 𝓐                 hnr_le
    calc ((n + r : ℕ) : ℝ) ^ (2 * r - 1) * 𝒢         ((n + r : ℕ) : ℝ)
        ≤ (2 * (n : ℝ)) ^ (2 * r - 1) * 𝒢         (2 * (n : ℝ)) :=
          mul_le_mul h1 h2 (𝓃                _) (by positivity)
      _ = ((2 : ℝ) ^ (2 * r - 1) * 𝒢         2) * (n : ℝ) ^ (2 * r - 1) * 𝒢         (n : ℝ) := by
          rw [mul_pow, 𝓔             (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hfringe := sum_fringe_scalePow_le hn1 hr3
  have hfringe_nn : 0 ≤ ∑ u : Fin n, ∑ a : AttachmentChoices n, scalePow r ((fringe a u).card : ℝ) :=
    𝒹                 fun _ _ => 𝒹                 fun _ _ => scalePow_nonneg r (by positivity)
  calc ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices n, (maxRootedFringe a b : ℝ) ^ p
      ≤ ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices n,
          ∑ u : Fin n, ∑ v : Fin n, (rootedMax (fringeTree a u) (fringeTree b v) : ℝ) ^ p :=
        𝒩                 fun a _ => 𝒩                 fun b _ => hpt a b
    _ = ∑ u : Fin n, ∑ v : Fin n, ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices n,
          (rootedMax (fringeTree a u) (fringeTree b v) : ℝ) ^ p := hswap
    _ ≤ ∑ u : Fin n, ∑ v : Fin n,
          C * (∑ a : AttachmentChoices n, scalePow r ((fringe a u).card : ℝ)) *
              (∑ b : AttachmentChoices n, scalePow r ((fringe b v).card : ℝ)) :=
        𝒩                 fun u _ => 𝒩                 fun v _ => huv_bound u v
    _ = C * (∑ u : Fin n, ∑ a : AttachmentChoices n, scalePow r ((fringe a u).card : ℝ)) ^ 2 := by
        simp_rw [← 𝒱             , ← 𝓜             , ← 𝒱             ]
        ring
    _ ≤ C * (4 * scalePow r (r.factorial : ℝ) * scalePow r ((n + r : ℕ) : ℝ) * ((n - 1).factorial : ℝ)) ^ 2 := by
        gcongr
    _ = C * (4 * scalePow r (r.factorial : ℝ)) ^ 2 * (scalePow r ((n + r : ℕ) : ℝ)) ^ 2 *
          ((n - 1).factorial : ℝ) ^ 2 := by ring
    _ ≤ C * (4 * scalePow r (r.factorial : ℝ)) ^ 2 *
          (((2 : ℝ) ^ (2 * r - 1) * 𝒢         2) * (n : ℝ) ^ (2 * r - 1) * 𝒢         (n : ℝ)) *
          ((n - 1).factorial : ℝ) ^ 2 := by
        gcongr
    _ = K * (n : ℝ) ^ (2 * r - 1) * 𝒢         (n : ℝ) * ((n - 1).factorial : ℝ) ^ 2 := by
        dsimp [K]; ring

/-- Refutation of Conjecture 1.1 of arXiv:2609.30098. -/
theorem not_conjecture_2609_30098 :
    ¬ (∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧
        Tendsto (fun n : ℕ => probabilityOfLargeSubtree n (1 - ε n)) atTop (nhds 1)) := by
  classical
  rintro ⟨ε, hε, hprob⟩
  obtain ⟨r, K, hr3, hK_pos, hmax_mom⟩ := exists_maxRootedFringe_moment_bound
  let p : ℕ := 2 * r
  have hp_pos : 0 < p := by omega
  -- 1. Eventually |ε n| ≤ 1 / (4 * p), so p * (1 - ε n) ≥ p - 1/4.
  have hε_ev := (Metric.tendsto_atTop.mp hε) (1 / (4 * (p : ℝ))) (by positivity)
  rcases hε_ev with ⟨N1, hN1⟩
  -- 2. Eventually probabilityOfLargeSubtree n (1 - ε n) > 1/2.
  have hprob_ev := (Metric.tendsto_atTop.mp hprob) (1 / 2) (by norm_num)
  rcases hprob_ev with ⟨N2, hN2⟩
  -- 3. Eventually (6 * K)^4 * (3 * L + 5)^(4 * p) < 2^L for L = Nat.log 2 n.
  have hpoly_exp := tendsto_pow_const_div_const_pow_of_one_lt (4 * p) (by norm_num : (1 : ℝ) < 2)
  have hpoly_ev := (Metric.tendsto_atTop.mp hpoly_exp)
    (1 / ((6 * K) ^ 4 * (8 : ℝ) ^ (4 * p))) (by positivity)
  rcases hpoly_ev with ⟨L0, hL0⟩
  -- Pick a single sufficiently large n.
  let n : ℕ := max (max N1 N2) (max (max r 8) (2 ^ (max L0 1)))
  have hnN1 : N1 ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hnN2 : N2 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have hnr : r ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hn8 : 8 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hnPow : 2 ^ (max L0 1) ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have hn_pos : 0 < n := by omega
  -- From hN2: probabilityOfLargeSubtree n (1 - ε n) > 1 / 2.
  have hprob_gt : (1 / 2 : ℝ) < probabilityOfLargeSubtree n (1 - ε n) := by
    have hd := hN2 n hnN2
    rw [𝓺           , abs_lt] at hd
    linarith
  -- From hN1: ε n < 1 / (4 * p), so 1 - ε n > 0 and p * (1 - ε n) ≥ p - 1/4.
  have hε_small : ε n < 1 / (4 * (p : ℝ)) := by
    have hd := hN1 n hnN1
    rw [𝓺           , sub_zero, abs_lt] at hd
    exact hd.2
  have hexp_ge : (p : ℝ) - 1 / 4 ≤ (p : ℝ) * (1 - ε n) := by
    have hmul : (p : ℝ) * ε n < (p : ℝ) * (1 / (4 * (p : ℝ))) :=
      mul_lt_mul_of_pos_left hε_small (by positivity)
    have hsimp : (p : ℝ) * (1 / (4 * (p : ℝ))) = 1 / 4 := by
      have hpne : (p : ℝ) ≠ 0 := by positivity
      field_simp
    linarith
  -- Height threshold H := 3 * Nat.log 2 n + 4.
  let L : ℕ := Nat.log 2 n
  let H : ℕ := 3 * L + 4
  have hL_ge : max L0 1 ≤ L := by
    dsimp [L]
    exact Nat.le_log_of_pow_le (by norm_num) hnPow
  have hL_ge_L0 : L0 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_ge_1 : 1 ≤ L := le_trans (le_max_right _ _) hL_ge
  -- Bound 1: Height tail #{a | H ≤ height a} ≤ (1/12) * (n - 1)!.
  have hheight_tail :
      ((𝒜.filter           fun a : AttachmentChoices n => H ≤ height a).card : ℝ) ≤
        (1 / 12 : ℝ) * ((n - 1).factorial : ℝ) := by
    have hpow2_gt : 6 * (n * (n + 1)) ≤ 2 ^ H := by
      have hlog : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
      have hH : H = (L + 1) * 3 + 1 := by omega
      have h3 : n ^ 3 < (2 ^ (L + 1)) ^ 3 := Nat.pow_lt_pow_left hlog (by norm_num)
      have h2H : 2 ^ H = 2 * (2 ^ (L + 1)) ^ 3 := by
        rw [hH, pow_succ, pow_mul, mul_comm]
      have hn2 : 8 * n ≤ n ^ 2 := by nlinarith
      have hn3 : 8 * n ^ 2 ≤ n ^ 3 := by nlinarith
      have hcub : 6 * (n * (n + 1)) ≤ 2 * n ^ 3 := by nlinarith
      omega
    have hmarkov : (2 ^ H : ℝ) *
        ((𝒜.filter           fun a : AttachmentChoices n => H ≤ height a).card : ℝ) ≤
        ∑ a : AttachmentChoices n, ((2 ^ height a : ℕ) : ℝ) := by
      calc (2 ^ H : ℝ) * ((𝒜.filter           fun a : AttachmentChoices n => H ≤ height a).card : ℝ)
          = ∑ _a ∈ 𝒜.filter           (fun a : AttachmentChoices n => H ≤ height a), (2 ^ H : ℝ) := by
            rw [𝒬               , nsmul_eq_mul, mul_comm]
        _ ≤ ∑ a ∈ 𝒜.filter           (fun a : AttachmentChoices n => H ≤ height a), ((2 ^ height a : ℕ) : ℝ) := by
            refine 𝒩                 fun a ha => ?_
            have hle : H ≤ height a := (𝒞.mp                 ha).2
            exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hle
        _ ≤ ∑ a : AttachmentChoices n, ((2 ^ height a : ℕ) : ℝ) :=
            𝒰                                     (𝓘                    _ _) (fun _ _ _ => by positivity)
    have hhw : ∑ a : AttachmentChoices n, ((2 ^ height a : ℕ) : ℝ) ≤
        ((n * (n + 1) : ℕ) : ℝ) / 2 * ((n - 1).factorial : ℝ) := by
      have h1 : 2 * ∑ a : AttachmentChoices n, 2 ^ height a ≤ n * (n + 1) * (n - 1).factorial := by
        have hsum_hw := sum_heightWeight n hn_pos
        have hle_hw : ∀ a : AttachmentChoices n, 2 ^ height a ≤ heightWeight a := by
          intro a
          have hne : (𝒜           : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, 𝒥               _⟩
          obtain ⟨v, _, hv⟩ := 𝓒                        (𝒜           : Finset (Fin n)) hne (depth a)
          have hheq : height a = depth a v := hv
          rw [hheq]
          exact 𝓑                    (f := fun w : Fin n => 2 ^ depth a w) (fun _ _ => 𝔣           _) (𝒥               v)
        have h2 : ∑ a : AttachmentChoices n, 2 ^ height a ≤ ∑ a : AttachmentChoices n, heightWeight a :=
          𝒩                 fun a _ => hle_hw a
        omega
      have h1r : 2 * ∑ a : AttachmentChoices n, ((2 ^ height a : ℕ) : ℝ) ≤
          ((n * (n + 1) : ℕ) : ℝ) * ((n - 1).factorial : ℝ) := by exact_mod_cast h1
      linarith
    have h2H_pos : (0 : ℝ) < (2 ^ H : ℝ) := by positivity
    have hpow2_r : 6 * ((n * (n + 1) : ℕ) : ℝ) ≤ (2 ^ H : ℝ) := by exact_mod_cast hpow2_gt
    have hcomb : (2 ^ H : ℝ) * ((𝒜.filter           fun a : AttachmentChoices n => H ≤ height a).card : ℝ) ≤
        (2 ^ H : ℝ) * ((1 / 12 : ℝ) * ((n - 1).factorial : ℝ)) := by
      have hfac0 : (0 : ℝ) ≤ ((n - 1).factorial : ℝ) := by positivity
      calc (2 ^ H : ℝ) * ((𝒜.filter           fun a : AttachmentChoices n => H ≤ height a).card : ℝ)
          ≤ ((n * (n + 1) : ℕ) : ℝ) / 2 * ((n - 1).factorial : ℝ) := le_trans hmarkov hhw
        _ ≤ ((2 ^ H : ℝ) / 12) * ((n - 1).factorial : ℝ) := by nlinarith
        _ = (2 ^ H : ℝ) * ((1 / 12 : ℝ) * ((n - 1).factorial : ℝ)) := by ring
    exact le_of_mul_le_mul_left hcomb h2H_pos
  -- Bound 2: Polynomial-over-exponential threshold: K * (H + 1)^p / qroot n ≤ 1 / 6.
  have hpoly_small : K * ((H + 1 : ℕ) : ℝ) ^ p ≤ (1 / 6 : ℝ) * qroot (n : ℝ) := by
    have hdist := hL0 L hL_ge_L0
    rw [𝓺           , sub_zero, abs_of_nonneg (by positivity)] at hdist
    have hH1_le : ((H + 1 : ℕ) : ℝ) ≤ 8 * (L : ℝ) := by
      have : H + 1 ≤ 8 * L := by omega
      exact_mod_cast this
    have h2L_le_n : ((2 : ℝ) ^ L) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have h4 : (6 * K * ((H + 1 : ℕ) : ℝ) ^ p) ^ 4 ≤ (n : ℝ) := by
      have hL_bound : ((L : ℝ) ^ (4 * p)) / ((2 : ℝ) ^ L) < 1 / ((6 * K) ^ 4 * (8 : ℝ) ^ (4 * p)) := hdist
      have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
      have hden_pos : (0 : ℝ) < (6 * K) ^ 4 * (8 : ℝ) ^ (4 * p) := by positivity
      rw [div_lt_div_iff₀ h2L_pos hden_pos, one_mul] at hL_bound
      have hH4 : ((H + 1 : ℕ) : ℝ) ^ (4 * p) ≤ (8 : ℝ) ^ (4 * p) * (L : ℝ) ^ (4 * p) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hH1_le (4 * p)
      calc (6 * K * ((H + 1 : ℕ) : ℝ) ^ p) ^ 4
          = (6 * K) ^ 4 * (((H + 1 : ℕ) : ℝ) ^ p) ^ 4 := by rw [mul_pow]
        _ = (6 * K) ^ 4 * ((H + 1 : ℕ) : ℝ) ^ (4 * p) := by rw [← pow_mul, mul_comm p 4]
        _ ≤ (6 * K) ^ 4 * ((8 : ℝ) ^ (4 * p) * (L : ℝ) ^ (4 * p)) :=
            mul_le_mul_of_nonneg_left hH4 (by positivity)
        _ = (L : ℝ) ^ (4 * p) * ((6 * K) ^ 4 * (8 : ℝ) ^ (4 * p)) := by ring
        _ ≤ (2 : ℝ) ^ L := hL_bound.le
        _ ≤ (n : ℝ) := h2L_le_n
    have hq4 : (qroot (n : ℝ)) ^ 4 = (n : ℝ) := qroot_pow_four (by positivity)
    have h6K_le : 6 * K * ((H + 1 : ℕ) : ℝ) ^ p ≤ qroot (n : ℝ) := by
      by_contra hlt
      have hlt' : qroot (n : ℝ) < 6 * K * ((H + 1 : ℕ) : ℝ) ^ p := lt_of_not_ge hlt
      have hlt4 : (qroot (n : ℝ)) ^ 4 < (6 * K * ((H + 1 : ℕ) : ℝ) ^ p) ^ 4 :=
        pow_lt_pow_left₀ hlt' (qroot_nonneg _) (by norm_num)
      linarith
    linarith
  -- Bound 3: Favorable pairs split into (height a ≥ H) and (height a < H ∧ favorable).
  let Fav := 𝒜.filter           fun choices : AttachmentChoices n × AttachmentChoices n =>
    ∃ size : ℕ, (n : ℝ) ^ (1 - ε n) ≤ (size : ℝ) ∧ HasCommonSubtree choices.1 choices.2 size
  let HighH := 𝒜.filter           fun choices : AttachmentChoices n × AttachmentChoices n =>
    H ≤ height choices.1
  let LowFav := Fav.filter fun choices : AttachmentChoices n × AttachmentChoices n =>
    height choices.1 < H
  have hFav_sub : Fav ⊆ HighH ∪ LowFav := by
    intro c hc
    by_cases hh : H ≤ height c.1
    · exact 𝓩                     _ (𝒞.mpr                 ⟨𝒥               _, hh⟩)
    · exact 𝔀                      _ (𝒞.mpr                 ⟨hc, by omega⟩)
  -- Bound HighH.card ≤ (1/12) * (n - 1)!^2.
  have hHighH_card : (HighH.card : ℝ) ≤ (1 / 12 : ℝ) * ((n - 1).factorial : ℝ) ^ 2 := by
    have hprod : HighH = (𝒜.filter           fun a : AttachmentChoices n => H ≤ height a) ×ˢ
        (𝒜           : Finset (AttachmentChoices n)) := by
      ext ⟨a, b⟩; simp [HighH]
    rw [hprod, 𝕀                  , 𝒴               , card_attachmentChoices]
    push_cast
    calc ((𝒜.filter           fun a : AttachmentChoices n => H ≤ height a).card : ℝ) * ((n - 1).factorial : ℝ)
        ≤ ((1 / 12 : ℝ) * ((n - 1).factorial : ℝ)) * ((n - 1).factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hheight_tail (by positivity)
      _ = (1 / 12 : ℝ) * ((n - 1).factorial : ℝ) ^ 2 := by ring
  -- Bound LowFav.card ≤ (1/6) * (n - 1)!^2 using Markov on (maxRootedFringe a b)^p.
  have hLowFav_card : (LowFav.card : ℝ) ≤ (1 / 6 : ℝ) * ((n - 1).factorial : ℝ) ^ 2 := by
    -- For every (a, b) ∈ LowFav, n^(p - 1/4) ≤ (H + 1)^p * (maxRootedFringe a b)^p.
    have hlow_pt : ∀ c ∈ LowFav,
        (n : ℝ) ^ (p - 1) * 𝒢         (n : ℝ) * qroot (n : ℝ) ≤
          ((H + 1 : ℕ) : ℝ) ^ p * (maxRootedFringe c.1 c.2 : ℝ) ^ p := by
      intro c hc
      rcases 𝒞.mp                 hc with ⟨hfav, hltH⟩
      rcases (𝒞.mp                 hfav).2 with ⟨size, hsize_ge, hsub⟩
      have hbridge : size ≤ (height c.1 + 1) * maxRootedFringe c.1 c.2 :=
        unrooted_le_height_mul_maxRootedFringe hn_pos hsub
      have hbridge2 : (size : ℝ) ≤ ((H + 1 : ℕ) : ℝ) * (maxRootedFringe c.1 c.2 : ℝ) := by
        have hnat : size ≤ (H + 1) * maxRootedFringe c.1 c.2 :=
          le_trans hbridge (𝔍                    _ (by omega))
        exact_mod_cast hnat
      have hbase_le : (n : ℝ) ^ (1 - ε n) ≤ ((H + 1 : ℕ) : ℝ) * (maxRootedFringe c.1 c.2 : ℝ) :=
        le_trans hsize_ge hbridge2
      have hpow_le : ((n : ℝ) ^ (1 - ε n)) ^ p ≤ (((H + 1 : ℕ) : ℝ) * (maxRootedFringe c.1 c.2 : ℝ)) ^ p :=
        pow_le_pow_left₀ (𝔔                (by positivity) _) hbase_le p
      rw [mul_pow] at hpow_le
      have hrpow_mul : ((n : ℝ) ^ (1 - ε n)) ^ p = (n : ℝ) ^ ((p : ℝ) * (1 - ε n)) := by
        rw [← 𝓻                 ((n : ℝ) ^ (1 - ε n)) p, ← 𝔛             (by positivity), mul_comm]
      rw [hrpow_mul] at hpow_le
      have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have hlow_exp : (n : ℝ) ^ ((p : ℝ) - 1 / 4) ≤ (n : ℝ) ^ ((p : ℝ) * (1 - ε n)) :=
        𝕍                                hn1_r hexp_ge
      have hscale_eq : (n : ℝ) ^ ((p : ℝ) - 1 / 4) =
          (n : ℝ) ^ (p - 1) * 𝒢         (n : ℝ) * qroot (n : ℝ) := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
        have h4 : ((n : ℝ) ^ ((p : ℝ) - 1 / 4)) ^ 4 =
            ((n : ℝ) ^ (p - 1) * 𝒢         (n : ℝ) * qroot (n : ℝ)) ^ 4 := by
          rw [← 𝓻                 ((n : ℝ) ^ ((p : ℝ) - 1 / 4)) 4, ← 𝔛             hn0]
          have hexp4 : ((p : ℝ) - 1 / 4) * (4 : ℕ) = ((4 * p - 1 : ℕ) : ℝ) := by
            push_cast
            have : 1 ≤ 4 * p := by omega
            rw [𝔇            this]; push_cast; ring
          rw [hexp4, 𝓻                ]
          have hq4 : (qroot (n : ℝ)) ^ 4 = (n : ℝ) := qroot_pow_four hn0
          have hs4 : (𝒢         (n : ℝ)) ^ 4 = (n : ℝ) ^ 2 := by
            have : (𝒢         (n : ℝ)) ^ 4 = ((𝒢         (n : ℝ)) ^ 2) ^ 2 := by ring
            rw [this, 𝒿            hn0]
          calc (n : ℝ) ^ (4 * p - 1)
              = (n : ℝ) ^ (4 * (p - 1)) * (n : ℝ) ^ 2 * (n : ℝ) := by
                rw [← pow_add, ← pow_succ]; congr 1; omega
            _ = ((n : ℝ) ^ (p - 1)) ^ 4 * (𝒢         (n : ℝ)) ^ 4 * (qroot (n : ℝ)) ^ 4 := by
                rw [← pow_mul, mul_comm (p - 1) 4, hs4, hq4]
            _ = ((n : ℝ) ^ (p - 1) * 𝒢         (n : ℝ) * qroot (n : ℝ)) ^ 4 := by ring
        have hnn1 : 0 ≤ (n : ℝ) ^ ((p : ℝ) - 1 / 4) := 𝔔                hn0 _
        have hnn2 : 0 ≤ (n : ℝ) ^ (p - 1) * 𝒢         (n : ℝ) * qroot (n : ℝ) :=
          mul_nonneg (mul_nonneg (pow_nonneg hn0 _) (𝓃                _)) (qroot_nonneg _)
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd (pow_lt_pow_left₀ hlt hnn1 (by norm_num : 4 ≠ 0)) (not_lt_of_ge h4.ge)
        · exact absurd (pow_lt_pow_left₀ hgt hnn2 (by norm_num : 4 ≠ 0)) (not_lt_of_ge h4.le)
      linarith
    have hmarkov2 : (LowFav.card : ℝ) * ((n : ℝ) ^ (p - 1) * 𝒢         (n : ℝ) * qroot (n : ℝ)) ≤
        ((H + 1 : ℕ) : ℝ) ^ p *
          ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices n, (maxRootedFringe a b : ℝ) ^ p := by
      calc (LowFav.card : ℝ) * ((n : ℝ) ^ (p - 1) * 𝒢         (n : ℝ) * qroot (n : ℝ))
          = ∑ _c ∈ LowFav, ((n : ℝ) ^ (p - 1) * 𝒢         (n : ℝ) * qroot (n : ℝ)) := by
            rw [𝒬               , nsmul_eq_mul]
        _ ≤ ∑ c ∈ LowFav, ((H + 1 : ℕ) : ℝ) ^ p * (maxRootedFringe c.1 c.2 : ℝ) ^ p :=
            𝒩                 hlow_pt
        _ = ((H + 1 : ℕ) : ℝ) ^ p * ∑ c ∈ LowFav, (maxRootedFringe c.1 c.2 : ℝ) ^ p := by
            rw [← 𝒱             ]
        _ ≤ ((H + 1 : ℕ) : ℝ) ^ p *
              ∑ c : AttachmentChoices n × AttachmentChoices n, (maxRootedFringe c.1 c.2 : ℝ) ^ p := by
            exact mul_le_mul_of_nonneg_left
              (𝒰                                     (𝓱                  _) (fun _ _ _ => by positivity))
              (by positivity)
        _ = ((H + 1 : ℕ) : ℝ) ^ p *
              ∑ a : AttachmentChoices n, ∑ b : AttachmentChoices n, (maxRootedFringe a b : ℝ) ^ p := by
            rw [𝓋                    ]
    have hmom := hmax_mom n hnr
    have hscale_pos : 0 < (n : ℝ) ^ (p - 1) * 𝒢         (n : ℝ) * qroot (n : ℝ) :=
      mul_pos (mul_pos (pow_pos (by positivity) _) (𝓎.mpr             (by positivity)))
        (qroot_pos (by positivity))
    have hmul_le : (LowFav.card : ℝ) * ((n : ℝ) ^ (p - 1) * 𝒢         (n : ℝ) * qroot (n : ℝ)) ≤
        ((1 / 6 : ℝ) * ((n - 1).factorial : ℝ) ^ 2) *
          ((n : ℝ) ^ (p - 1) * 𝒢         (n : ℝ) * qroot (n : ℝ)) := by
      calc (LowFav.card : ℝ) * ((n : ℝ) ^ (p - 1) * 𝒢         (n : ℝ) * qroot (n : ℝ))
          ≤ ((H + 1 : ℕ) : ℝ) ^ p *
              (K * (n : ℝ) ^ (2 * r - 1) * 𝒢         (n : ℝ) * ((n - 1).factorial : ℝ) ^ 2) :=
            le_trans hmarkov2 (mul_le_mul_of_nonneg_left hmom (by positivity))
        _ = (K * ((H + 1 : ℕ) : ℝ) ^ p) *
              ((n : ℝ) ^ (p - 1) * 𝒢         (n : ℝ) * ((n - 1).factorial : ℝ) ^ 2) := by ring
        _ ≤ ((1 / 6 : ℝ) * qroot (n : ℝ)) *
              ((n : ℝ) ^ (p - 1) * 𝒢         (n : ℝ) * ((n - 1).factorial : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hpoly_small (by positivity)
        _ = ((1 / 6 : ℝ) * ((n - 1).factorial : ℝ) ^ 2) *
              ((n : ℝ) ^ (p - 1) * 𝒢         (n : ℝ) * qroot (n : ℝ)) := by ring
    exact le_of_mul_le_mul_right hmul_le hscale_pos
  -- Combine: probabilityOfLargeSubtree n (1 - ε n) ≤ 1/12 + 1/6 = 1/4 < 1/2, contradiction!
  have hFav_card : (Fav.card : ℝ) ≤ (1 / 4 : ℝ) * ((n - 1).factorial : ℝ) ^ 2 := by
    have hnat : Fav.card ≤ HighH.card + LowFav.card :=
      le_trans (𝓚                   hFav_sub) (𝔄                    _ _)
    have hr : (Fav.card : ℝ) ≤ (HighH.card : ℝ) + (LowFav.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hprob_le : probabilityOfLargeSubtree n (1 - ε n) ≤ 1 / 4 := by
    unfold probabilityOfLargeSubtree
    have hden : (𝓀            (AttachmentChoices n × AttachmentChoices n) : ℝ) =
        ((n - 1).factorial : ℝ) ^ 2 := by
      rw [𝓵                , card_attachmentChoices]
      push_cast; ring
    have hden_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) ^ 2 := by
      have : (0 : ℝ) < ((n - 1).factorial : ℝ) := by exact_mod_cast 𝓌                 _
      positivity
    rw [hden, div_le_iff₀ hden_pos]
    convert hFav_card using 1
  linarith

end Disproof2609

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2609_30098.main) :=
  Disproof2609.not_conjecture_2609_30098
