import OMAStatements.S_arxiv_2610_19119
open Finite renaming of_injective → 𝓵
open Finset renaming univ → 𝒜,mem_filter → 𝒞,mem_univ → 𝒢,sum_congr → 𝒦,sum_add_distrib → 𝒰,disjoint_left → 𝒱,sum_filter → 𝒳,add_sum_erase → 𝒵,mem_powersetCard → 𝒹,card_eq_sum_ones → 𝒻,mem_erase → 𝒽,single_le_sum → 𝒿,card_insert_of_notMem → 𝓀,mem_insert → 𝓁,notMem_empty → 𝓂,sum_const → 𝓃,card_univ → 𝓅,sum_biUnion → 𝓆,mem_biUnion → 𝓇,mem_union → 𝓉,mem_insert_of_mem → 𝓍,card_erase_of_mem → 𝓎,mem_insert_self → 𝓏,sum_erase_add → 𝓑,powersetCard → 𝓓,range → 𝓔,sum_bij → 𝓖,mem_singleton_self → 𝓗,card_powersetCard → 𝓙,sum_union → 𝓚,sum_empty → 𝓛,mem_image → 𝓜,card_fin → 𝓢,sum_coe_sort → 𝓥,sum_eq_zero → 𝓧,sum_le_univ_sum_of_nonneg → 𝓨,mem_range → 𝓫,card_image_of_injective → 𝓬,card_union_of_disjoint → 𝓭,card_erase_add_one → 𝓰,ne_of_mem_erase → 𝓱,mem_singleton → 𝓳,card_eq_zero → 𝓴,sum_le_sum → 𝓹,card_range → 𝓺,card_bij → 𝓾,mul_sum → 𝓿,sum_lt_sum → 𝔈,ssubset_univ_iff → 𝔉,prod_empty → 𝔊,prod_Ico_succ_top → 𝔍,pair_comm → 𝔎,eq_of_subset_of_card_le → 𝔏,card_pair → 𝔐,card_lt_card → 𝔑,card_image_of_injOn → 𝔒,card_eq_two → 𝔓,card_empty → 𝔔,card_biUnion → 𝔖,Ico_self → 𝔗,Ico → 𝔘
open Fintype renaming card → 𝒶,card_sigma → 𝒷,card_congr → 𝒸,ofFinite → 𝒾,card_fin → 𝓐,ofEquiv → 𝓒,card_subtype → 𝓲,card_sum → 𝓷,card_coe → 𝓸,card_eq_one_iff → 𝔃,card_eq → 𝔄
open Function renaming update_self → 𝒥,update_of_ne → 𝒩,update → 𝒯
open List renaming length_set → 𝒬,getElem_set_ne → 𝓋,mem_finRange → 𝓪,mem_iff_get → 𝓮,nodup_finRange → 𝓶,mem_filterMap → 𝓽,get_mem → 𝔁,nodup_iff_injective_get → 𝔙,nodup_flatMap → 𝔚,mem_flatMap → 𝔛
open Nat renaming choose → 𝒪,card → 𝒲,card_eq_fintype_card → 𝒴,lt_succ_of_le → 𝓈,zero_le → 𝓊,eq_of_mul_eq_mul_left → 𝓌,add_sub_cancel → 𝓘,choose_succ_right_eq → 𝓠,choose_one_right → 𝓦,pos_of_ne_zero → 𝓩,not_lt_zero → 𝓯,mul_div_cancel' → 𝓻,add_eq_zero_iff → 𝓼,choose_symm → 𝔀
open Option.some renaming injEq → 𝓣


namespace OMA.P_arxiv_2610_19119

open OMA.S_arxiv_2610_19119

/-! ### Part 1: Finiteness of Flow Sets -/

private lemma graphFlow_entry_le {m : ℕ} (G : List (DirEdge m)) (F : GraphFlow G) :
    (∀ idx : Fin G.length, F.val.1 idx ≤ G.length) ∧
    (∀ i : Fin m, F.val.2 i ≤ G.length) := by
  have hprefix : ∀ v : ℕ,
      (∑ i ∈ 𝒜.filter           (fun i : Fin m => i.val ≤ v), F.val.2 i) +
      (∑ idx ∈ 𝒜.filter           (fun idx : Fin G.length =>
        (G.get idx).val.1.val ≤ v ∧ v < (G.get idx).val.2.val), F.val.1 idx) =
      ∑ i ∈ 𝒜.filter           (fun i : Fin m => i.val ≤ v), multigraphIndeg G i := by
    intro v
    have hsum := 𝒦                rfl fun (i : Fin m) (_ : i ∈ 𝒜.filter           (fun i : Fin m => i.val ≤ v)) =>
      F.prop i
    rw [𝒰                     , 𝒰                     ] at hsum
    have hout : (∑ i ∈ 𝒜.filter           (fun i : Fin m => i.val ≤ v),
          ∑ idx ∈ 𝒜.filter           (fun idx : Fin G.length => (G.get idx).val.1 = i), F.val.1 idx) =
        ∑ idx ∈ 𝒜.filter           (fun idx : Fin G.length => (G.get idx).val.1.val ≤ v), F.val.1 idx := by
      rw [← 𝓆                 ]
      · refine 𝒦                ?_ (fun _ _ => rfl)
        ext idx
        simp only [𝓇                 , 𝒞                , 𝒢              , true_and]
        exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun h => ⟨(G.get idx).val.1, h, rfl⟩⟩
      · intro i _ j _ hij
        exact 𝒱.mpr                    fun idx h1 h2 =>
          hij (((𝒞.mp                 h1).2).symm.trans (𝒞.mp                 h2).2)
    have hin : (∑ i ∈ 𝒜.filter           (fun i : Fin m => i.val ≤ v),
          ∑ idx ∈ 𝒜.filter           (fun idx : Fin G.length => (G.get idx).val.2 = i), F.val.1 idx) =
        ∑ idx ∈ 𝒜.filter           (fun idx : Fin G.length => (G.get idx).val.2.val ≤ v), F.val.1 idx := by
      rw [← 𝓆                 ]
      · refine 𝒦                ?_ (fun _ _ => rfl)
        ext idx
        simp only [𝓇                 , 𝒞                , 𝒢              , true_and]
        exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun h => ⟨(G.get idx).val.2, h, rfl⟩⟩
      · intro i _ j _ hij
        exact 𝒱.mpr                    fun idx h1 h2 =>
          hij (((𝒞.mp                 h1).2).symm.trans (𝒞.mp                 h2).2)
    have hsplit : (𝒜.filter           fun idx : Fin G.length => (G.get idx).val.1.val ≤ v) =
        (𝒜.filter           fun idx : Fin G.length => (G.get idx).val.2.val ≤ v) ∪
        (𝒜.filter           fun idx : Fin G.length => (G.get idx).val.1.val ≤ v ∧ v < (G.get idx).val.2.val) := by
      ext idx
      have hlt : (G.get idx).val.1.val < (G.get idx).val.2.val := (G.get idx).prop
      simp only [𝓉               , 𝒞                , 𝒢              , true_and]
      omega
    have hdisj : Disjoint
        (𝒜.filter           fun idx : Fin G.length => (G.get idx).val.2.val ≤ v)
        (𝒜.filter           fun idx : Fin G.length => (G.get idx).val.1.val ≤ v ∧ v < (G.get idx).val.2.val) := by
      rw [𝒱                   ]
      intro idx h1 h2
      have := (𝒞.mp                 h1).2
      have := (𝒞.mp                 h2).2.2
      omega
    rw [hout, hin, hsplit, 𝓚                hdisj] at hsum
    omega
  have hindeg_le : ∀ v : ℕ,
      ∑ i ∈ 𝒜.filter           (fun i : Fin m => i.val ≤ v), multigraphIndeg G i ≤ G.length := by
    intro v
    have htot : ∑ i : Fin m, multigraphIndeg G i = G.length := by
      unfold multigraphIndeg
      rw [← 𝔖                  ]
      · have : (𝒜.biUnion           fun i : Fin m =>
            𝒜.filter           fun idx : Fin G.length => (G.get idx).val.2 = i) = 𝒜           := by
          ext idx; simp
        rw [this, 𝓢              ]
      · intro i _ j _ hij
        exact 𝒱.mpr                    fun idx h1 h2 =>
          hij (((𝒞.mp                 h1).2).symm.trans (𝒞.mp                 h2).2)
    calc ∑ i ∈ 𝒜.filter           (fun i : Fin m => i.val ≤ v), multigraphIndeg G i
        ≤ ∑ i : Fin m, multigraphIndeg G i :=
          𝓨                                fun _ => 𝓊           _
      _ = G.length := htot
  constructor
  · intro idx
    have h1 := hprefix (G.get idx).val.1.val
    have hmem : idx ∈ 𝒜.filter           (fun idx' : Fin G.length =>
        (G.get idx').val.1.val ≤ (G.get idx).val.1.val ∧ (G.get idx).val.1.val < (G.get idx').val.2.val) :=
      𝒞.mpr                 ⟨𝒢               _, le_refl _, (G.get idx).prop⟩
    have hle := 𝒿                    (f := F.val.1) (fun _ _ => 𝓊           _) hmem
    have h2 := hindeg_le (G.get idx).val.1.val
    omega
  · intro i
    have h1 := hprefix i.val
    have hmem : i ∈ 𝒜.filter           (fun j : Fin m => j.val ≤ i.val) :=
      𝒞.mpr                 ⟨𝒢               _, le_refl _⟩
    have hle := 𝒿                    (f := F.val.2) (fun _ _ => 𝓊           _) hmem
    have h2 := hindeg_le i.val
    omega

private lemma graphFlow_finite {m : ℕ} (G : List (DirEdge m)) : Finite (GraphFlow G) := by
  let enc : GraphFlow G → (Fin G.length → Fin (G.length + 1)) × (Fin m → Fin (G.length + 1)) :=
    fun F => (fun idx => ⟨F.val.1 idx, 𝓈                 ((graphFlow_entry_le G F).1 idx)⟩,
              fun i => ⟨F.val.2 i, 𝓈                 ((graphFlow_entry_le G F).2 i)⟩)
  refine 𝓵                   enc fun F₁ F₂ h => Subtype.ext (Prod.ext ?_ ?_)
  · funext idx; exact congrArg Fin.val (congrFun (congrArg Prod.fst h) idx)
  · funext i; exact congrArg Fin.val (congrFun (congrArg Prod.snd h) i)

private lemma twoExitFlow_entry_le {m k : ℕ} (F : TwoExitFlow m k) :
    (∀ e : DirEdge m, F.val.1 e ≤ m * m) ∧
    (∀ i : Fin m, F.val.2.1 i ≤ m * m) ∧
    (∀ i : Fin m, F.val.2.2 i ≤ m * m) := by
  have hprefix : ∀ v : ℕ,
      (∑ i ∈ 𝒜.filter           (fun i : Fin m => i.val ≤ v), (F.val.2.1 i + F.val.2.2 i)) +
      (∑ e ∈ 𝒜.filter           (fun e : DirEdge m => e.val.1.val ≤ v ∧ v < e.val.2.val), F.val.1 e) =
      ∑ i ∈ 𝒜.filter           (fun i : Fin m => i.val ≤ v), i.val := by
    intro v
    have hsum := 𝒦                rfl fun (i : Fin m) (_ : i ∈ 𝒜.filter           (fun i : Fin m => i.val ≤ v)) =>
      F.prop.1 i
    rw [𝒰                     , 𝒰                     , 𝒰                     ] at hsum
    have hout : (∑ i ∈ 𝒜.filter           (fun i : Fin m => i.val ≤ v),
          ∑ e ∈ 𝒜.filter           (fun e : DirEdge m => e.val.1 = i), F.val.1 e) =
        ∑ e ∈ 𝒜.filter           (fun e : DirEdge m => e.val.1.val ≤ v), F.val.1 e := by
      rw [← 𝓆                 ]
      · refine 𝒦                ?_ (fun _ _ => rfl)
        ext e; simp only [𝓇                 , 𝒞                , 𝒢              , true_and]
        exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun h => ⟨e.val.1, h, rfl⟩⟩
      · intro i _ j _ hij
        exact 𝒱.mpr                    fun e h1 h2 =>
          hij (((𝒞.mp                 h1).2).symm.trans (𝒞.mp                 h2).2)
    have hin : (∑ i ∈ 𝒜.filter           (fun i : Fin m => i.val ≤ v),
          ∑ e ∈ 𝒜.filter           (fun e : DirEdge m => e.val.2 = i), F.val.1 e) =
        ∑ e ∈ 𝒜.filter           (fun e : DirEdge m => e.val.2.val ≤ v), F.val.1 e := by
      rw [← 𝓆                 ]
      · refine 𝒦                ?_ (fun _ _ => rfl)
        ext e; simp only [𝓇                 , 𝒞                , 𝒢              , true_and]
        exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun h => ⟨e.val.2, h, rfl⟩⟩
      · intro i _ j _ hij
        exact 𝒱.mpr                    fun e h1 h2 =>
          hij (((𝒞.mp                 h1).2).symm.trans (𝒞.mp                 h2).2)
    have hsplit : (𝒜.filter           fun e : DirEdge m => e.val.1.val ≤ v) =
        (𝒜.filter           fun e : DirEdge m => e.val.2.val ≤ v) ∪
        (𝒜.filter           fun e : DirEdge m => e.val.1.val ≤ v ∧ v < e.val.2.val) := by
      ext e; have hlt : e.val.1.val < e.val.2.val := e.prop
      simp only [𝓉               , 𝒞                , 𝒢              , true_and]; omega
    have hdisj : Disjoint
        (𝒜.filter           fun e : DirEdge m => e.val.2.val ≤ v)
        (𝒜.filter           fun e : DirEdge m => e.val.1.val ≤ v ∧ v < e.val.2.val) := by
      rw [𝒱                   ]; intro e h1 h2
      have := (𝒞.mp                 h1).2; have := (𝒞.mp                 h2).2.2; omega
    rw [hout, hin, hsplit, 𝓚                hdisj] at hsum
    rw [𝒰                     ]
    omega
  have hsum_le : ∀ v : ℕ, ∑ i ∈ 𝒜.filter           (fun i : Fin m => i.val ≤ v), i.val ≤ m * m := by
    intro v
    calc ∑ i ∈ 𝒜.filter           (fun i : Fin m => i.val ≤ v), i.val
        ≤ ∑ i : Fin m, i.val := 𝓨                                fun _ => 𝓊           _
      _ ≤ ∑ _i : Fin m, m := 𝓹                 fun i _ => le_of_lt i.isLt
      _ = m * m := by simp
  refine ⟨fun e => ?_, fun i => ?_, fun i => ?_⟩
  · have h1 := hprefix e.val.1.val
    have hmem : e ∈ 𝒜.filter           (fun e' : DirEdge m => e'.val.1.val ≤ e.val.1.val ∧ e.val.1.val < e'.val.2.val) :=
      𝒞.mpr                 ⟨𝒢               _, le_refl _, e.prop⟩
    have hle := 𝒿                    (f := F.val.1) (fun _ _ => 𝓊           _) hmem
    have h2 := hsum_le e.val.1.val
    omega
  · have h1 := hprefix i.val
    have hmem : i ∈ 𝒜.filter           (fun j : Fin m => j.val ≤ i.val) :=
      𝒞.mpr                 ⟨𝒢               _, le_refl _⟩
    have hle := 𝒿                    (f := fun j => F.val.2.1 j + F.val.2.2 j) (fun _ _ => 𝓊           _) hmem
    have h2 := hsum_le i.val
    omega
  · have h1 := hprefix i.val
    have hmem : i ∈ 𝒜.filter           (fun j : Fin m => j.val ≤ i.val) :=
      𝒞.mpr                 ⟨𝒢               _, le_refl _⟩
    have hle := 𝒿                    (f := fun j => F.val.2.1 j + F.val.2.2 j) (fun _ _ => 𝓊           _) hmem
    have h2 := hsum_le i.val
    omega

private lemma twoExitFlow_finite (m k : ℕ) : Finite (TwoExitFlow m k) := by
  let enc : TwoExitFlow m k →
      (DirEdge m → Fin (m * m + 1)) × (Fin m → Fin (m * m + 1)) × (Fin m → Fin (m * m + 1)) :=
    fun F => (fun e => ⟨F.val.1 e, 𝓈                 ((twoExitFlow_entry_le F).1 e)⟩,
              fun i => ⟨F.val.2.1 i, 𝓈                 ((twoExitFlow_entry_le F).2.1 i)⟩,
              fun i => ⟨F.val.2.2 i, 𝓈                 ((twoExitFlow_entry_le F).2.2 i)⟩)
  refine 𝓵                   enc fun F₁ F₂ h => Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext e; exact congrArg Fin.val (congrFun (congrArg Prod.fst h) e)
  · funext i; exact congrArg Fin.val (congrFun (congrArg (fun x => x.2.1) h) i)
  · funext i; exact congrArg Fin.val (congrFun (congrArg (fun x => x.2.2) h) i)

/-! ### Part 2: Reduction Tree Existence and Lemma 2.1 (`lem:reduction`) -/

private def edgeLenSum {m : ℕ} (G : List (DirEdge m)) : ℕ :=
  ∑ idx : Fin G.length, ((G.get idx).val.2.val - (G.get idx).val.1.val)

private lemma edgeLenSum_le {m : ℕ} (G : List (DirEdge m)) :
    edgeLenSum G ≤ m * G.length := by
  unfold edgeLenSum
  calc ∑ idx : Fin G.length, ((G.get idx).val.2.val - (G.get idx).val.1.val)
      ≤ ∑ _idx : Fin G.length, m := 𝓹                 fun idx _ => by
        have := (G.get idx).val.2.isLt; omega
    _ = m * G.length := by simp [mul_comm]

private lemma edgeLenSum_set_gt {m : ℕ} (G : List (DirEdge m)) (idx : Fin G.length) (e' : DirEdge m)
    (hlt : (G.get idx).val.2.val - (G.get idx).val.1.val < e'.val.2.val - e'.val.1.val) :
    edgeLenSum G < edgeLenSum (G.set idx.val e') := by
  let G' := G.set idx.val e'
  have hlen : G'.length = G.length := 𝒬              
  let eqIdx : Fin G.length ≃ Fin G'.length := finCongr hlen.symm
  unfold edgeLenSum
  rw [← eqIdx.sum_comp]
  refine 𝔈                 (fun r _ => ?_) ⟨idx, 𝒢               _, ?_⟩
  · by_cases hr : r = idx
    · subst hr
      have hget : G'.get (eqIdx r) = e' := by simp [G', eqIdx]
      rw [hget]; exact le_of_lt hlt
    · have hrval : r.val ≠ idx.val := fun h => hr (Fin.ext h)
      have hget : G'.get (eqIdx r) = G.get r := by simp [G', eqIdx, 𝓋                   (Ne.symm hrval)]
      rw [hget]
  · have hget : G'.get (eqIdx idx) = e' := by simp [G', eqIdx]
    rw [hget]; exact hlt

private lemma redTree_exists {m : ℕ} (G : List (DirEdge m)) : Nonempty (RedTree m G) := by
  classical
  have hmain : ∀ d : ℕ, ∀ G : List (DirEdge m), m * G.length - edgeLenSum G = d → Nonempty (RedTree m G) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro G hd
      by_cases hred : ∃ p q : Fin G.length, (G.get p).val.2 = (G.get q).val.1
      · obtain ⟨p, q, hchain⟩ := hred
        have hne : p ≠ q := fun h => by
          rw [h] at hchain; exact ne_of_lt (G.get q).prop hchain.symm
        let eik : DirEdge m := ⟨((G.get p).val.1, (G.get q).val.2),
          lt_trans (G.get p).prop (hchain ▸ (G.get q).prop)⟩
        let G_L := G.set q.val eik
        let G_R := G.set p.val eik
        have hp_lt : (G.get p).val.1.val < (G.get p).val.2.val := (G.get p).prop
        have hq_lt : (G.get q).val.1.val < (G.get q).val.2.val := (G.get q).prop
        have hch_val : (G.get p).val.2.val = (G.get q).val.1.val := congrArg Fin.val hchain
        have hL_inc : edgeLenSum G < edgeLenSum G_L :=
          edgeLenSum_set_gt G q eik (by show (G.get q).val.2.val - (G.get q).val.1.val < (G.get q).val.2.val - (G.get p).val.1.val; omega)
        have hR_inc : edgeLenSum G < edgeLenSum G_R :=
          edgeLenSum_set_gt G p eik (by show (G.get p).val.2.val - (G.get p).val.1.val < (G.get q).val.2.val - (G.get p).val.1.val; omega)
        have hlenL : G_L.length = G.length := 𝒬              
        have hlenR : G_R.length = G.length := 𝒬              
        have hleG := edgeLenSum_le G
        have hleL := edgeLenSum_le G_L
        have hleR := edgeLenSum_le G_R
        obtain ⟨TL⟩ := ih (m * G_L.length - edgeLenSum G_L) (by rw [hlenL] at hleL ⊢; omega) G_L rfl
        obtain ⟨TR⟩ := ih (m * G_R.length - edgeLenSum G_R) (by rw [hlenR] at hleR ⊢; omega) G_R rfl
        exact ⟨RedTree.step G p q hne hchain TL TR⟩
      · refine ⟨RedTree.leaf G fun e₁ he₁ e₂ he₂ heq => ?_⟩
        obtain ⟨p, rfl⟩ := 𝓮.mp                he₁
        obtain ⟨q, rfl⟩ := 𝓮.mp                he₂
        exact hred ⟨p, q, heq⟩
  exact hmain (m * G.length - edgeLenSum G) G rfl

/-- Forward map of Lemma 2.1 reduction bijection `F(G) → F(G_L) ⊕ F(G_R)`. -/
private def reductionStepTo {m : ℕ} (G : List (DirEdge m)) (p q : Fin G.length)
    (hne : p ≠ q) (hchain : (G.get p).val.2 = (G.get q).val.1)
    (F : GraphFlow G) :
    GraphFlow (G.set q.val ⟨((G.get p).val.1, (G.get q).val.2),
      lt_trans (G.get p).prop (hchain ▸ (G.get q).prop)⟩) ⊕
    GraphFlow (G.set p.val ⟨((G.get p).val.1, (G.get q).val.2),
      lt_trans (G.get p).prop (hchain ▸ (G.get q).prop)⟩) := by
  let i : Fin m := (G.get p).val.1
  let j : Fin m := (G.get p).val.2
  let k : Fin m := (G.get q).val.2
  have hj_eq : (G.get q).val.1 = j := hchain.symm
  have hij : i < j := (G.get p).prop
  have hjk : j < k := by change (G.get p).val.2 < (G.get q).val.2; rw [hchain]; exact (G.get q).prop
  have hik : i < k := lt_trans hij hjk
  let eik : DirEdge m := ⟨(i, k), hik⟩
  let G_L := G.set q.val eik
  let G_R := G.set p.val eik
  let eqL : Fin G.length ≃ Fin G_L.length := finCongr 𝒬.symm              
  let eqR : Fin G.length ≃ Fin G_R.length := finCongr 𝒬.symm              
  have hGL_get : ∀ idx : Fin G.length, G_L.get (eqL idx) = if idx = q then eik else G.get idx := fun idx => by
    by_cases h : idx = q
    · subst h; simp [G_L, eqL]
    · have hv : idx.val ≠ q.val := fun e => h (Fin.ext e)
      simp [G_L, eqL, h, 𝓋                   (Ne.symm hv)]
  have hGR_get : ∀ idx : Fin G.length, G_R.get (eqR idx) = if idx = p then eik else G.get idx := fun idx => by
    by_cases h : idx = p
    · subst h; simp [G_R, eqR]
    · have hv : idx.val ≠ p.val := fun e => h (Fin.ext e)
      simp [G_R, eqR, h, 𝓋                   (Ne.symm hv)]
  let rest : Finset (Fin G.length) := (𝒜.erase           p).erase q
  have hp_nrest : p ∉ rest := by simp [rest]
  have hq_nrest : q ∉ rest := by simp [rest]
  have hrest_split : ∀ (g : Fin G.length → ℕ),
      ∑ idx : Fin G.length, g idx = g p + g q + ∑ idx ∈ rest, g idx := fun g => by
    have h1 : ∑ idx : Fin G.length, g idx = g p + ∑ idx ∈ 𝒜.erase           p, g idx := by
      rw [add_comm, 𝓑                    _ _ (𝒢               p)]
    have hq_mem : q ∈ 𝒜.erase           p := 𝒽.mpr                ⟨hne.symm, 𝒢               q⟩
    have h2 : ∑ idx ∈ 𝒜.erase           p, g idx = g q + ∑ idx ∈ rest, g idx := by
      rw [add_comm, 𝓑                    _ _ hq_mem]
    omega
  have hsum_flt : ∀ (P : Fin G.length → Prop) [DecidablePred P] (f : Fin G.length → ℕ),
      ∑ idx ∈ 𝒜.filter           P, f idx =
        (if P p then f p else 0) + (if P q then f q else 0) +
        ∑ idx ∈ rest, (if P idx then f idx else 0) := fun P _ f => by
    rw [𝒳                , hrest_split]
  have hsum_L_out : ∀ (f : Fin G_L.length → ℕ) (v : Fin m),
      (∑ idx ∈ 𝒜.filter           (fun idx : Fin G_L.length => (G_L.get idx).val.1 = v), f idx) =
      (if i = v then f (eqL p) else 0) + (if i = v then f (eqL q) else 0) +
      ∑ idx ∈ rest, (if (G.get idx).val.1 = v then f (eqL idx) else 0) := fun f v => by
    rw [𝒳                , ← eqL.sum_comp, hrest_split]
    simp only [hGL_get, ↓reduceIte, if_neg hne, eik]
    congr 1; refine 𝒦                rfl fun idx hidx => by
      have hnq : idx ≠ q := fun h => hq_nrest (h ▸ hidx); simp [hnq]
  have hsum_L_in : ∀ (f : Fin G_L.length → ℕ) (v : Fin m),
      (∑ idx ∈ 𝒜.filter           (fun idx : Fin G_L.length => (G_L.get idx).val.2 = v), f idx) =
      (if j = v then f (eqL p) else 0) + (if k = v then f (eqL q) else 0) +
      ∑ idx ∈ rest, (if (G.get idx).val.2 = v then f (eqL idx) else 0) := fun f v => by
    rw [𝒳                , ← eqL.sum_comp, hrest_split]
    simp only [hGL_get, ↓reduceIte, if_neg hne, eik]
    congr 1; refine 𝒦                rfl fun idx hidx => by
      have hnq : idx ≠ q := fun h => hq_nrest (h ▸ hidx); simp [hnq]
  have hindeg_L : ∀ v : Fin m, multigraphIndeg G_L v = multigraphIndeg G v := fun v => by
    unfold multigraphIndeg
    rw [𝒻                      , 𝒻                      , hsum_L_in (fun _ => 1) v,
        hsum_flt (fun idx => (G.get idx).val.2 = v) (fun _ => 1)]
  have hsum_R_out : ∀ (f : Fin G_R.length → ℕ) (v : Fin m),
      (∑ idx ∈ 𝒜.filter           (fun idx : Fin G_R.length => (G_R.get idx).val.1 = v), f idx) =
      (if i = v then f (eqR p) else 0) + (if j = v then f (eqR q) else 0) +
      ∑ idx ∈ rest, (if (G.get idx).val.1 = v then f (eqR idx) else 0) := fun f v => by
    rw [𝒳                , ← eqR.sum_comp, hrest_split]
    simp only [hGR_get, ↓reduceIte, if_neg hne.symm, eik, hj_eq]
    congr 1; refine 𝒦                rfl fun idx hidx => by
      have hnp : idx ≠ p := fun h => hp_nrest (h ▸ hidx); simp [hnp]
  have hsum_R_in : ∀ (f : Fin G_R.length → ℕ) (v : Fin m),
      (∑ idx ∈ 𝒜.filter           (fun idx : Fin G_R.length => (G_R.get idx).val.2 = v), f idx) =
      (if k = v then f (eqR p) else 0) + (if k = v then f (eqR q) else 0) +
      ∑ idx ∈ rest, (if (G.get idx).val.2 = v then f (eqR idx) else 0) := fun f v => by
    rw [𝒳                , ← eqR.sum_comp, hrest_split]
    simp only [hGR_get, ↓reduceIte, if_neg hne.symm, eik]
    congr 1; refine 𝒦                rfl fun idx hidx => by
      have hnp : idx ≠ p := fun h => hp_nrest (h ▸ hidx); simp [hnp]
  have hindeg_R : ∀ v : Fin m,
      multigraphIndeg G_R v =
        (if k = v then 1 else 0) + (if k = v then 1 else 0) +
        ∑ idx ∈ rest, (if (G.get idx).val.2 = v then 1 else 0) := fun v => by
    unfold multigraphIndeg; rw [𝒻                      ]; exact hsum_R_in (fun _ => 1) v
  have hindeg_G : ∀ v : Fin m,
      multigraphIndeg G v =
        (if j = v then 1 else 0) + (if k = v then 1 else 0) +
        ∑ idx ∈ rest, (if (G.get idx).val.2 = v then 1 else 0) := fun v => by
    unfold multigraphIndeg; rw [𝒻                      ]
    exact hsum_flt (fun idx => (G.get idx).val.2 = v) (fun _ => 1)
  have hsum_G_out : ∀ (f : Fin G.length → ℕ) (v : Fin m),
      (∑ idx ∈ 𝒜.filter           (fun idx : Fin G.length => (G.get idx).val.1 = v), f idx) =
      (if i = v then f p else 0) + (if j = v then f q else 0) +
      ∑ idx ∈ rest, (if (G.get idx).val.1 = v then f idx else 0) := fun f v => by
    have h := hsum_flt (fun idx => (G.get idx).val.1 = v) f; rw [hj_eq] at h; exact h
  have hsum_G_in : ∀ (f : Fin G.length → ℕ) (v : Fin m),
      (∑ idx ∈ 𝒜.filter           (fun idx : Fin G.length => (G.get idx).val.2 = v), f idx) =
      (if j = v then f p else 0) + (if k = v then f q else 0) +
      ∑ idx ∈ rest, (if (G.get idx).val.2 = v then f idx else 0) := fun f v =>
    hsum_flt (fun idx => (G.get idx).val.2 = v) f
  exact if hle : F.val.1 q ≤ F.val.1 p then
    Sum.inl ⟨(fun r => if eqL.symm r = p then F.val.1 p - F.val.1 q else F.val.1 (eqL.symm r), F.val.2), by
      intro v
      have hF := F.prop v
      rw [hsum_G_out, hsum_G_in] at hF
      rw [hsum_L_out, hsum_L_in, hindeg_L]
      simp only [Equiv.symm_apply_apply, ↓reduceIte, if_neg hne.symm]
      have hrest1 : ∑ idx ∈ rest, (if (G.get idx).val.1 = v then if idx = p then F.val.1 p - F.val.1 q else F.val.1 idx else 0) =
          ∑ idx ∈ rest, (if (G.get idx).val.1 = v then F.val.1 idx else 0) :=
        𝒦                rfl fun idx hidx => by have : idx ≠ p := fun h => hp_nrest (h ▸ hidx); simp [this]
      have hrest2 : ∑ idx ∈ rest, (if (G.get idx).val.2 = v then if idx = p then F.val.1 p - F.val.1 q else F.val.1 idx else 0) =
          ∑ idx ∈ rest, (if (G.get idx).val.2 = v then F.val.1 idx else 0) :=
        𝒦                rfl fun idx hidx => by have : idx ≠ p := fun h => hp_nrest (h ▸ hidx); simp [this]
      rw [hrest1, hrest2]
      split_ifs at hF ⊢ <;> omega⟩
  else
    Sum.inr ⟨(fun r => if eqR.symm r = q then F.val.1 q - F.val.1 p - 1 else F.val.1 (eqR.symm r), F.val.2), by
      intro v
      have hF := F.prop v
      rw [hsum_G_out, hsum_G_in, hindeg_G] at hF
      rw [hsum_R_out, hsum_R_in, hindeg_R]
      simp only [Equiv.symm_apply_apply, ↓reduceIte, if_neg hne]
      have hrest1 : ∑ idx ∈ rest, (if (G.get idx).val.1 = v then if idx = q then F.val.1 q - F.val.1 p - 1 else F.val.1 idx else 0) =
          ∑ idx ∈ rest, (if (G.get idx).val.1 = v then F.val.1 idx else 0) :=
        𝒦                rfl fun idx hidx => by have : idx ≠ q := fun h => hq_nrest (h ▸ hidx); simp [this]
      have hrest2 : ∑ idx ∈ rest, (if (G.get idx).val.2 = v then if idx = q then F.val.1 q - F.val.1 p - 1 else F.val.1 idx else 0) =
          ∑ idx ∈ rest, (if (G.get idx).val.2 = v then F.val.1 idx else 0) :=
        𝒦                rfl fun idx hidx => by have : idx ≠ q := fun h => hq_nrest (h ▸ hidx); simp [this]
      rw [hrest1, hrest2]
      split_ifs at hF ⊢ <;> omega⟩

/-- Inverse map of Lemma 2.1 reduction bijection `F(G_L) ⊕ F(G_R) → F(G)`. -/
private def reductionStepInv {m : ℕ} (G : List (DirEdge m)) (p q : Fin G.length)
    (hne : p ≠ q) (hchain : (G.get p).val.2 = (G.get q).val.1)
    (S : GraphFlow (G.set q.val ⟨((G.get p).val.1, (G.get q).val.2),
      lt_trans (G.get p).prop (hchain ▸ (G.get q).prop)⟩) ⊕
    GraphFlow (G.set p.val ⟨((G.get p).val.1, (G.get q).val.2),
      lt_trans (G.get p).prop (hchain ▸ (G.get q).prop)⟩)) :
    GraphFlow G := by
  let i : Fin m := (G.get p).val.1
  let j : Fin m := (G.get p).val.2
  let k : Fin m := (G.get q).val.2
  have hj_eq : (G.get q).val.1 = j := hchain.symm
  have hij : i < j := (G.get p).prop
  have hjk : j < k := by change (G.get p).val.2 < (G.get q).val.2; rw [hchain]; exact (G.get q).prop
  have hik : i < k := lt_trans hij hjk
  let eik : DirEdge m := ⟨(i, k), hik⟩
  let G_L := G.set q.val eik
  let G_R := G.set p.val eik
  let eqL : Fin G.length ≃ Fin G_L.length := finCongr 𝒬.symm              
  let eqR : Fin G.length ≃ Fin G_R.length := finCongr 𝒬.symm              
  have hGL_get : ∀ idx : Fin G.length, G_L.get (eqL idx) = if idx = q then eik else G.get idx := fun idx => by
    by_cases h : idx = q
    · subst h; simp [G_L, eqL]
    · have hv : idx.val ≠ q.val := fun e => h (Fin.ext e)
      simp [G_L, eqL, h, 𝓋                   (Ne.symm hv)]
  have hGR_get : ∀ idx : Fin G.length, G_R.get (eqR idx) = if idx = p then eik else G.get idx := fun idx => by
    by_cases h : idx = p
    · subst h; simp [G_R, eqR]
    · have hv : idx.val ≠ p.val := fun e => h (Fin.ext e)
      simp [G_R, eqR, h, 𝓋                   (Ne.symm hv)]
  let rest : Finset (Fin G.length) := (𝒜.erase           p).erase q
  have hp_nrest : p ∉ rest := by simp [rest]
  have hq_nrest : q ∉ rest := by simp [rest]
  have hrest_split : ∀ (g : Fin G.length → ℕ),
      ∑ idx : Fin G.length, g idx = g p + g q + ∑ idx ∈ rest, g idx := fun g => by
    have h1 : ∑ idx : Fin G.length, g idx = g p + ∑ idx ∈ 𝒜.erase           p, g idx := by
      rw [add_comm, 𝓑                    _ _ (𝒢               p)]
    have hq_mem : q ∈ 𝒜.erase           p := 𝒽.mpr                ⟨hne.symm, 𝒢               q⟩
    have h2 : ∑ idx ∈ 𝒜.erase           p, g idx = g q + ∑ idx ∈ rest, g idx := by
      rw [add_comm, 𝓑                    _ _ hq_mem]
    omega
  have hsum_flt : ∀ (P : Fin G.length → Prop) [DecidablePred P] (f : Fin G.length → ℕ),
      ∑ idx ∈ 𝒜.filter           P, f idx =
        (if P p then f p else 0) + (if P q then f q else 0) +
        ∑ idx ∈ rest, (if P idx then f idx else 0) := fun P _ f => by
    rw [𝒳                , hrest_split]
  have hsum_L_out : ∀ (f : Fin G_L.length → ℕ) (v : Fin m),
      (∑ idx ∈ 𝒜.filter           (fun idx : Fin G_L.length => (G_L.get idx).val.1 = v), f idx) =
      (if i = v then f (eqL p) else 0) + (if i = v then f (eqL q) else 0) +
      ∑ idx ∈ rest, (if (G.get idx).val.1 = v then f (eqL idx) else 0) := fun f v => by
    rw [𝒳                , ← eqL.sum_comp, hrest_split]
    simp only [hGL_get, ↓reduceIte, if_neg hne, eik]
    congr 1; refine 𝒦                rfl fun idx hidx => by
      have hnq : idx ≠ q := fun h => hq_nrest (h ▸ hidx); simp [hnq]
  have hsum_L_in : ∀ (f : Fin G_L.length → ℕ) (v : Fin m),
      (∑ idx ∈ 𝒜.filter           (fun idx : Fin G_L.length => (G_L.get idx).val.2 = v), f idx) =
      (if j = v then f (eqL p) else 0) + (if k = v then f (eqL q) else 0) +
      ∑ idx ∈ rest, (if (G.get idx).val.2 = v then f (eqL idx) else 0) := fun f v => by
    rw [𝒳                , ← eqL.sum_comp, hrest_split]
    simp only [hGL_get, ↓reduceIte, if_neg hne, eik]
    congr 1; refine 𝒦                rfl fun idx hidx => by
      have hnq : idx ≠ q := fun h => hq_nrest (h ▸ hidx); simp [hnq]
  have hindeg_L : ∀ v : Fin m, multigraphIndeg G_L v = multigraphIndeg G v := fun v => by
    unfold multigraphIndeg
    rw [𝒻                      , 𝒻                      , hsum_L_in (fun _ => 1) v,
        hsum_flt (fun idx => (G.get idx).val.2 = v) (fun _ => 1)]
  have hsum_R_out : ∀ (f : Fin G_R.length → ℕ) (v : Fin m),
      (∑ idx ∈ 𝒜.filter           (fun idx : Fin G_R.length => (G_R.get idx).val.1 = v), f idx) =
      (if i = v then f (eqR p) else 0) + (if j = v then f (eqR q) else 0) +
      ∑ idx ∈ rest, (if (G.get idx).val.1 = v then f (eqR idx) else 0) := fun f v => by
    rw [𝒳                , ← eqR.sum_comp, hrest_split]
    simp only [hGR_get, ↓reduceIte, if_neg hne.symm, eik, hj_eq]
    congr 1; refine 𝒦                rfl fun idx hidx => by
      have hnp : idx ≠ p := fun h => hp_nrest (h ▸ hidx); simp [hnp]
  have hsum_R_in : ∀ (f : Fin G_R.length → ℕ) (v : Fin m),
      (∑ idx ∈ 𝒜.filter           (fun idx : Fin G_R.length => (G_R.get idx).val.2 = v), f idx) =
      (if k = v then f (eqR p) else 0) + (if k = v then f (eqR q) else 0) +
      ∑ idx ∈ rest, (if (G.get idx).val.2 = v then f (eqR idx) else 0) := fun f v => by
    rw [𝒳                , ← eqR.sum_comp, hrest_split]
    simp only [hGR_get, ↓reduceIte, if_neg hne.symm, eik]
    congr 1; refine 𝒦                rfl fun idx hidx => by
      have hnp : idx ≠ p := fun h => hp_nrest (h ▸ hidx); simp [hnp]
  have hindeg_R : ∀ v : Fin m,
      multigraphIndeg G_R v =
        (if k = v then 1 else 0) + (if k = v then 1 else 0) +
        ∑ idx ∈ rest, (if (G.get idx).val.2 = v then 1 else 0) := fun v => by
    unfold multigraphIndeg; rw [𝒻                      ]; exact hsum_R_in (fun _ => 1) v
  have hindeg_G : ∀ v : Fin m,
      multigraphIndeg G v =
        (if j = v then 1 else 0) + (if k = v then 1 else 0) +
        ∑ idx ∈ rest, (if (G.get idx).val.2 = v then 1 else 0) := fun v => by
    unfold multigraphIndeg; rw [𝒻                      ]
    exact hsum_flt (fun idx => (G.get idx).val.2 = v) (fun _ => 1)
  have hsum_G_out : ∀ (f : Fin G.length → ℕ) (v : Fin m),
      (∑ idx ∈ 𝒜.filter           (fun idx : Fin G.length => (G.get idx).val.1 = v), f idx) =
      (if i = v then f p else 0) + (if j = v then f q else 0) +
      ∑ idx ∈ rest, (if (G.get idx).val.1 = v then f idx else 0) := fun f v => by
    have h := hsum_flt (fun idx => (G.get idx).val.1 = v) f; rw [hj_eq] at h; exact h
  have hsum_G_in : ∀ (f : Fin G.length → ℕ) (v : Fin m),
      (∑ idx ∈ 𝒜.filter           (fun idx : Fin G.length => (G.get idx).val.2 = v), f idx) =
      (if j = v then f p else 0) + (if k = v then f q else 0) +
      ∑ idx ∈ rest, (if (G.get idx).val.2 = v then f idx else 0) := fun f v =>
    hsum_flt (fun idx => (G.get idx).val.2 = v) f
  exact match S with
    | Sum.inl FL =>
      ⟨(fun idx => if idx = p then FL.val.1 (eqL p) + FL.val.1 (eqL q) else FL.val.1 (eqL idx), FL.val.2), by
        intro v
        have hFL := FL.prop v
        rw [hsum_L_out, hsum_L_in, hindeg_L] at hFL
        rw [hsum_G_out, hsum_G_in]
        simp only [↓reduceIte, if_neg hne.symm]
        have hrest1 : ∑ idx ∈ rest, (if (G.get idx).val.1 = v then if idx = p then FL.val.1 (eqL p) + FL.val.1 (eqL q) else FL.val.1 (eqL idx) else 0) =
            ∑ idx ∈ rest, (if (G.get idx).val.1 = v then FL.val.1 (eqL idx) else 0) :=
          𝒦                rfl fun idx hidx => by have : idx ≠ p := fun h => hp_nrest (h ▸ hidx); simp [this]
        have hrest2 : ∑ idx ∈ rest, (if (G.get idx).val.2 = v then if idx = p then FL.val.1 (eqL p) + FL.val.1 (eqL q) else FL.val.1 (eqL idx) else 0) =
            ∑ idx ∈ rest, (if (G.get idx).val.2 = v then FL.val.1 (eqL idx) else 0) :=
          𝒦                rfl fun idx hidx => by have : idx ≠ p := fun h => hp_nrest (h ▸ hidx); simp [this]
        rw [hrest1, hrest2]
        split_ifs at hFL ⊢ <;> omega⟩
    | Sum.inr FR =>
      ⟨(fun idx => if idx = q then FR.val.1 (eqR p) + FR.val.1 (eqR q) + 1 else FR.val.1 (eqR idx), FR.val.2), by
        intro v
        have hFR := FR.prop v
        rw [hsum_R_out, hsum_R_in, hindeg_R] at hFR
        rw [hsum_G_out, hsum_G_in, hindeg_G]
        simp only [↓reduceIte, if_neg hne]
        have hrest1 : ∑ idx ∈ rest, (if (G.get idx).val.1 = v then if idx = q then FR.val.1 (eqR p) + FR.val.1 (eqR q) + 1 else FR.val.1 (eqR idx) else 0) =
            ∑ idx ∈ rest, (if (G.get idx).val.1 = v then FR.val.1 (eqR idx) else 0) :=
          𝒦                rfl fun idx hidx => by have : idx ≠ q := fun h => hq_nrest (h ▸ hidx); simp [this]
        have hrest2 : ∑ idx ∈ rest, (if (G.get idx).val.2 = v then if idx = q then FR.val.1 (eqR p) + FR.val.1 (eqR q) + 1 else FR.val.1 (eqR idx) else 0) =
            ∑ idx ∈ rest, (if (G.get idx).val.2 = v then FR.val.1 (eqR idx) else 0) :=
          𝒦                rfl fun idx hidx => by have : idx ≠ q := fun h => hq_nrest (h ▸ hidx); simp [this]
        rw [hrest1, hrest2]
        split_ifs at hFR ⊢ <;> omega⟩

/-- Reduction step bijection `F(G) ≃ F(G_L) ⊕ F(G_R)` (Lemma 2.1 / Morales–Shi Lemma 16). -/
private def reductionStepEquiv {m : ℕ} (G : List (DirEdge m)) (p q : Fin G.length)
    (hne : p ≠ q) (hchain : (G.get p).val.2 = (G.get q).val.1) :
    GraphFlow G ≃
      GraphFlow (G.set q.val ⟨((G.get p).val.1, (G.get q).val.2),
        lt_trans (G.get p).prop (hchain ▸ (G.get q).prop)⟩) ⊕
      GraphFlow (G.set p.val ⟨((G.get p).val.1, (G.get q).val.2),
        lt_trans (G.get p).prop (hchain ▸ (G.get q).prop)⟩) where
  toFun := reductionStepTo G p q hne hchain
  invFun := reductionStepInv G p q hne hchain
  left_inv := fun F => by
    unfold reductionStepTo reductionStepInv
    dsimp only
    by_cases hle : F.val.1 q ≤ F.val.1 p
    · rw [dif_pos hle]
      apply Subtype.ext; refine Prod.ext ?_ rfl; funext idx
      dsimp only
      by_cases h1 : idx = p
      · rw [h1, if_pos rfl, Equiv.symm_apply_apply, if_pos rfl, Equiv.symm_apply_apply, if_neg hne.symm]
        omega
      · rw [if_neg h1, Equiv.symm_apply_apply, if_neg h1]
    · rw [dif_neg hle]
      apply Subtype.ext; refine Prod.ext ?_ rfl; funext idx
      dsimp only
      by_cases h1 : idx = q
      · rw [h1, if_pos rfl, Equiv.symm_apply_apply, if_neg hne, Equiv.symm_apply_apply, if_pos rfl]
        omega
      · rw [if_neg h1, Equiv.symm_apply_apply, if_neg h1]
  right_inv := fun S => by
    unfold reductionStepTo reductionStepInv
    cases S with
    | inl FL =>
      dsimp only
      have hcond : (if q = p then FL.val.1 ((finCongr 𝒬.symm              ) p) + FL.val.1 ((finCongr 𝒬.symm              ) q) else FL.val.1 ((finCongr 𝒬.symm              ) q)) ≤
          (if p = p then FL.val.1 ((finCongr 𝒬.symm              ) p) + FL.val.1 ((finCongr 𝒬.symm              ) q) else FL.val.1 ((finCongr 𝒬.symm              ) p)) := by
        rw [if_neg hne.symm, if_pos rfl]; omega
      rw [dif_pos hcond]
      congr 1; apply Subtype.ext; refine Prod.ext ?_ rfl; funext r
      dsimp only
      by_cases hr : (finCongr 𝒬.symm              ).symm r = p
      · have hreq : (finCongr 𝒬.symm              ) p = r := ((Equiv.symm_apply_eq _).mp hr).symm
        rw [if_pos hr, if_pos rfl, if_neg hne.symm, hreq]; omega
      · rw [if_neg hr, if_neg hr, Equiv.apply_symm_apply]
    | inr FR =>
      dsimp only
      have hcond : ¬ ((if q = q then FR.val.1 ((finCongr 𝒬.symm              ) p) + FR.val.1 ((finCongr 𝒬.symm              ) q) + 1 else FR.val.1 ((finCongr 𝒬.symm              ) q)) ≤
          (if p = q then FR.val.1 ((finCongr 𝒬.symm              ) p) + FR.val.1 ((finCongr 𝒬.symm              ) q) + 1 else FR.val.1 ((finCongr 𝒬.symm              ) p))) := by
        rw [if_pos rfl, if_neg hne]; omega
      rw [dif_neg hcond]
      congr 1; apply Subtype.ext; refine Prod.ext ?_ rfl; funext r
      dsimp only
      by_cases hr : (finCongr 𝒬.symm              ).symm r = q
      · have hreq : (finCongr 𝒬.symm              ) q = r := ((Equiv.symm_apply_eq _).mp hr).symm
        rw [if_pos hr, if_pos rfl, if_neg hne, hreq]; omega
      · rw [if_neg hr, if_neg hr, Equiv.apply_symm_apply]

private lemma redTree_leaves_eq_card {m : ℕ} {G : List (DirEdge m)} (T : RedTree m G) :
    T.leaves = 𝒲        (GraphFlow G) := by
  induction T with
  | leaf G hterm =>
    let _ : Finite (GraphFlow G) := graphFlow_finite G
    let _ : Fintype (GraphFlow G) := 𝒾                _
    have huniq : ∀ F : GraphFlow G, F = ⟨(fun _ => 0, multigraphIndeg G), by
        intro i; simp⟩ := by
      intro F
      have hf0 : ∀ idx : Fin G.length, F.val.1 idx = 0 := by
        intro idx
        let u := (G.get idx).val.1
        have hnoin : ∀ idx' : Fin G.length, (G.get idx').val.2 ≠ u := fun idx' =>
          hterm (G.get idx') (𝔁            _ _) (G.get idx) (𝔁            _ _)
        have hFu := F.prop u
        have hflt_in : (𝒜.filter           fun idx' : Fin G.length => (G.get idx').val.2 = u) = ∅ := by
          ext idx'; simp only [𝒞                , 𝒢              , true_and, 𝓂                  , iff_false]
          exact hnoin idx'
        have hind0 : multigraphIndeg G u = 0 := by unfold multigraphIndeg; rw [hflt_in, 𝔔                ]
        rw [hind0, hflt_in, 𝓛               , add_zero] at hFu
        have hmem : idx ∈ 𝒜.filter           (fun idx' : Fin G.length => (G.get idx').val.1 = u) :=
          𝒞.mpr                 ⟨𝒢               _, rfl⟩
        have hle := 𝒿                    (f := F.val.1) (fun _ _ => 𝓊           _) hmem
        omega
      apply Subtype.ext; apply Prod.ext
      · funext idx; exact hf0 idx
      · funext i
        have hFi := F.prop i
        have h0out : ∑ idx ∈ 𝒜.filter           (fun idx : Fin G.length => (G.get idx).val.1 = i), F.val.1 idx = 0 :=
          𝓧                  fun idx _ => hf0 idx
        have h0in : ∑ idx ∈ 𝒜.filter           (fun idx : Fin G.length => (G.get idx).val.2 = i), F.val.1 idx = 0 :=
          𝓧                  fun idx _ => hf0 idx
        rw [h0out, h0in] at hFi; omega
    have hcard1 : 𝒶            (GraphFlow G) = 1 := by
      refine 𝔃.mpr                       ⟨⟨(fun _ => 0, multigraphIndeg G), by intro i; simp⟩, huniq⟩
    rw [RedTree.leaves, 𝒴                       , hcard1]
  | step G p q hne hchain l r ihl ihr =>
    let _ := graphFlow_finite G
    let _ := graphFlow_finite (G.set q.val ⟨((G.get p).val.1, (G.get q).val.2), lt_trans (G.get p).prop (hchain ▸ (G.get q).prop)⟩)
    let _ := graphFlow_finite (G.set p.val ⟨((G.get p).val.1, (G.get q).val.2), lt_trans (G.get p).prop (hchain ▸ (G.get q).prop)⟩)
    let _ : Fintype (GraphFlow G) := 𝒾                _
    let _ : Fintype (GraphFlow (G.set q.val ⟨((G.get p).val.1, (G.get q).val.2), lt_trans (G.get p).prop (hchain ▸ (G.get q).prop)⟩)) := 𝒾                _
    let _ : Fintype (GraphFlow (G.set p.val ⟨((G.get p).val.1, (G.get q).val.2), lt_trans (G.get p).prop (hchain ▸ (G.get q).prop)⟩)) := 𝒾                _
    rw [RedTree.leaves, ihl, ihr, 𝒴                       , 𝒴                       , 𝒴                       ]
    rw [𝒸                  (reductionStepEquiv G p q hne hchain), 𝓷               ]

/-! ### Part 3: Identification `F(K_m) ≃ A_{m,0}` -/

private lemma completeEdges_nodup (m : ℕ) : (completeEdges m).Nodup := by
  unfold completeEdges
  rw [𝔚                 ]
  refine ⟨fun i _ => ?_, ?_⟩
  · refine (𝓶                   m).filterMap ?_
    intro j₁ j₂ e h1 h2
    by_cases c1 : i < j₁
    · rw [dif_pos c1] at h1
      by_cases c2 : i < j₂
      · rw [dif_pos c2] at h2
        simp only [Option.mem_def, 𝓣                ] at h1 h2
        exact congrArg (fun x : DirEdge m => x.val.2) (h1.trans h2.symm)
      · rw [dif_neg c2] at h2; simp at h2
    · rw [dif_neg c1] at h1; simp at h1
  · refine (𝓶                   m).imp_of_mem fun {i₁ i₂} _ _ hne e he₁ he₂ => ?_
    simp only [𝓽                 , 𝓪                , true_and] at he₁ he₂
    obtain ⟨j₁, hj₁⟩ := he₁; obtain ⟨j₂, hj₂⟩ := he₂
    by_cases c1 : i₁ < j₁
    · rw [dif_pos c1] at hj₁
      by_cases c2 : i₂ < j₂
      · rw [dif_pos c2] at hj₂
        simp only [𝓣                ] at hj₁ hj₂
        exact hne (congrArg (fun x : DirEdge m => x.val.1) (hj₁.trans hj₂.symm))
      · rw [dif_neg c2] at hj₂; simp at hj₂
    · rw [dif_neg c1] at hj₁; simp at hj₁

private lemma mem_completeEdges {m : ℕ} (e : DirEdge m) : e ∈ completeEdges m := by
  unfold completeEdges
  rw [𝔛               ]
  refine ⟨e.val.1, 𝓪                 _, ?_⟩
  rw [𝓽                 ]
  refine ⟨e.val.2, 𝓪                 _, ?_⟩
  rw [dif_pos e.prop]

private noncomputable def completeEdgeEquiv (m : ℕ) : Fin (completeEdges m).length ≃ DirEdge m :=
  Equiv.ofBijective (fun idx => (completeEdges m).get idx)
    ⟨fun a b h => by
        have hnd := completeEdges_nodup m
        exact (𝔙.mp                            hnd) h,
     fun e => 𝓮.mp                (mem_completeEdges e)⟩

private lemma multigraphIndeg_completeEdges (m : ℕ) (i : Fin m) :
    multigraphIndeg (completeEdges m) i = i.val := by
  unfold multigraphIndeg
  have hbij : (𝒜.filter           fun idx : Fin (completeEdges m).length =>
      ((completeEdges m).get idx).val.2 = i).card =
      (𝒜.filter           fun h : Fin m => h < i).card := by
    refine 𝓾               (fun idx _ => ((completeEdges m).get idx).val.1) ?_ ?_ ?_
    · intro idx hidx
      have h2 := (𝒞.mp                 hidx).2
      exact 𝒞.mpr                 ⟨𝒢               _, h2 ▸ ((completeEdges m).get idx).prop⟩
    · intro a ha b hb heq
      have ha2 := (𝒞.mp                 ha).2
      have hb2 := (𝒞.mp                 hb).2
      exact (completeEdgeEquiv m).injective (Subtype.ext (Prod.ext heq (ha2.trans hb2.symm)))
    · intro h hh
      have hlt : h < i := (𝒞.mp                 hh).2
      refine ⟨(completeEdgeEquiv m).symm ⟨(h, i), hlt⟩, ?_, ?_⟩
      · simp only [𝒞                , 𝒢              , true_and]
        have := (completeEdgeEquiv m).apply_symm_apply ⟨(h, i), hlt⟩
        exact congrArg (fun x : DirEdge m => x.val.2) this
      · have := (completeEdgeEquiv m).apply_symm_apply ⟨(h, i), hlt⟩
        exact congrArg (fun x : DirEdge m => x.val.1) this
  rw [hbij]
  have himg : ((𝒜.filter           fun h : Fin m => h < i).image Fin.val) = 𝓔            i.val := by
    ext x
    simp only [𝓜               , 𝒞                , 𝒢              , true_and, 𝓫               ]
    exact ⟨fun ⟨h, hh, hval⟩ => hval ▸ hh, fun hx => ⟨⟨x, lt_trans hx i.isLt⟩, hx, rfl⟩⟩
  rw [← 𝓬                              _ Fin.val_injective, himg, 𝓺                ]

private noncomputable def completeGraphFlowEquivTwoExitZero (m : ℕ) :
    GraphFlow (completeEdges m) ≃ TwoExitFlow m 0 := by
  let e := completeEdgeEquiv m
  have hsum_out : ∀ (f : Fin (completeEdges m).length → ℕ) (i : Fin m),
      (∑ idx ∈ 𝒜.filter           (fun idx => ((completeEdges m).get idx).val.1 = i), f idx) =
      ∑ ed ∈ 𝒜.filter           (fun ed : DirEdge m => ed.val.1 = i), f (e.symm ed) := fun f i => by
    rw [𝒳                , 𝒳                , ← e.sum_comp]
    refine 𝒦                rfl fun idx _ => by simp only [e.symm_apply_apply]; rfl
  have hsum_in : ∀ (f : Fin (completeEdges m).length → ℕ) (i : Fin m),
      (∑ idx ∈ 𝒜.filter           (fun idx => ((completeEdges m).get idx).val.2 = i), f idx) =
      ∑ ed ∈ 𝒜.filter           (fun ed : DirEdge m => ed.val.2 = i), f (e.symm ed) := fun f i => by
    rw [𝒳                , 𝒳                , ← e.sum_comp]
    refine 𝒦                rfl fun idx _ => by simp only [e.symm_apply_apply]; rfl
  refine
    { toFun := fun F => ⟨(fun ed => F.val.1 (e.symm ed), F.val.2, fun _ => 0), by
        refine ⟨fun i => ?_, by simp⟩
        have hF := F.prop i
        rw [hsum_out, hsum_in, multigraphIndeg_completeEdges] at hF
        simpa using hF⟩
      invFun := fun F => ⟨(fun idx => F.val.1 (e idx), F.val.2.1), by
        intro i
        have hr0 : ∀ j : Fin m, F.val.2.2 j = 0 := by
          intro j
          have hcard := F.prop.2
          rw [𝓴                  ] at hcard
          by_contra hne
          have : j ∈ 𝒜.filter           (fun j : Fin m => 0 < F.val.2.2 j) :=
            𝒞.mpr                 ⟨𝒢               _, 𝓩                  hne⟩
          rw [hcard] at this; exact 𝓂                   _ this
        have hF := F.prop.1 i
        rw [hr0 i, add_zero] at hF
        rw [hsum_out, hsum_in, multigraphIndeg_completeEdges]
        simpa [e.apply_symm_apply] using hF⟩
      left_inv := fun F => by
        apply Subtype.ext; refine Prod.ext ?_ rfl; funext idx; simp
      right_inv := fun F => by
        have hr0 : ∀ j : Fin m, F.val.2.2 j = 0 := by
          intro j
          have hcard := F.prop.2
          rw [𝓴                  ] at hcard
          by_contra hne
          have : j ∈ 𝒜.filter           (fun j : Fin m => 0 < F.val.2.2 j) :=
            𝒞.mpr                 ⟨𝒢               _, 𝓩                  hne⟩
          rw [hcard] at this; exact 𝓂                   _ this
        apply Subtype.ext; refine Prod.ext ?_ (Prod.ext rfl ?_)
        · funext ed; simp
        · funext j; exact (hr0 j).symm }

/-! ### Part 4: Lemma 3.1 (Morales–Shi Recurrence) & Proposition 5.1 (Marked-Pair Bijection) -/

private lemma card_dirEdge_on_subset {m : ℕ} (S : Finset (Fin m)) :
    (𝒜.filter           fun e : DirEdge m => e.val.1 ∈ S ∧ e.val.2 ∈ S).card =
      𝒪          S.card 2 := by
  rw [← 𝓙                        2 S]
  refine 𝓾               (fun e _ => ({e.val.1, e.val.2} : Finset (Fin m))) ?_ ?_ ?_
  · intro e he
    have ⟨h1, h2⟩ := (𝒞.mp                 he).2
    refine 𝒹.mpr                       ⟨?_, 𝔐                (ne_of_lt e.prop)⟩
    intro x hx; simp only [𝓁                , 𝓳                   ] at hx
    rcases hx with rfl | rfl <;> assumption
  · intro e₁ _ e₂ _ heq
    have hlt1 : e₁.val.1 < e₁.val.2 := e₁.prop
    have hlt2 : e₂.val.1 < e₂.val.2 := e₂.prop
    have h1in : e₁.val.1 ∈ ({e₂.val.1, e₂.val.2} : Finset (Fin m)) := heq ▸ 𝓏                      _ _
    have h2in : e₁.val.2 ∈ ({e₂.val.1, e₂.val.2} : Finset (Fin m)) := heq ▸ 𝓍                        (𝓗                         _)
    simp only [𝓁                , 𝓳                   ] at h1in h2in
    have h1eq : e₁.val.1 = e₂.val.1 ∧ e₁.val.2 = e₂.val.2 := by
      rcases h1in with ha | ha <;> rcases h2in with hb | hb
      · exfalso; exact ne_of_lt hlt1 (ha.trans hb.symm)
      · exact ⟨ha, hb⟩
      · exfalso; exact not_lt_of_gt hlt1 (ha ▸ hb ▸ hlt2)
      · exfalso; exact ne_of_lt hlt1 (ha.trans hb.symm)
    exact Subtype.ext (Prod.ext h1eq.1 h1eq.2)
  · intro P hP
    obtain ⟨hPS, hP2⟩ := 𝒹.mp                       hP
    obtain ⟨a, b, hab, rfl⟩ := 𝔓.mp                  hP2
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨⟨(a, b), hlt⟩, 𝒞.mpr                 ⟨𝒢               _, hPS (𝓏                      _ _),
        hPS (𝓍                        (𝓗                         _))⟩, rfl⟩
    · refine ⟨⟨(b, a), hgt⟩, 𝒞.mpr                 ⟨𝒢               _,
        hPS (𝓍                        (𝓗                         _)), hPS (𝓏                      _ _)⟩,
        𝔎                b a⟩

/-- Ordinary exit bijection (Section 3): inactive exit slots in `A_{m,k-1}` biject with
    marked active vertices in `A_{m,k}`. -/
private def exitSlotEquiv (m k : ℕ) (hk : 1 ≤ k) :
    { x : TwoExitFlow m (k - 1) × Fin m × ℕ // x.1.val.2.2 x.2.1 = 0 ∧ x.2.2 < x.1.val.2.1 x.2.1 } ≃
    { y : TwoExitFlow m k × Fin m // 0 < y.1.val.2.2 y.2 } :=
  { toFun := fun ⟨⟨F, i, s⟩, hi0', hs'⟩ =>
      have hi0 : F.val.2.2 i = 0 := hi0'
      have hs : s < F.val.2.1 i := hs'
      let b' := 𝒯               F.val.2.1 i (F.val.2.1 i - (s + 1))
      let r' := 𝒯               F.val.2.2 i (s + 1)
      have hcons : ∀ v : Fin m,
          b' v + r' v + ∑ e ∈ 𝒜.filter           (fun e : DirEdge m => e.val.1 = v), F.val.1 e =
          v.val + ∑ e ∈ 𝒜.filter           (fun e : DirEdge m => e.val.2 = v), F.val.1 e := fun v => by
        have hF := F.prop.1 v
        by_cases hv : v = i
        · subst hv; simp only [b', r', 𝒥                   ]; rw [hi0] at hF; omega
        · simp only [b', r', 𝒩                     hv]; exact hF
      have hact : (𝒜.filter           fun v : Fin m => 0 < r' v).card = k := by
        have heq : (𝒜.filter           fun v : Fin m => 0 < r' v) =
            insert i (𝒜.filter           fun v : Fin m => 0 < F.val.2.2 v) := by
          ext v; simp only [𝒞                , 𝒢              , true_and, 𝓁                ]
          by_cases hv : v = i
          · subst hv; simp [r']
          · simp [r', hv]
        have hni : i ∉ 𝒜.filter           (fun v : Fin m => 0 < F.val.2.2 v) := by simp [hi0]
        rw [heq, 𝓀                            hni, F.prop.2]; omega
      ⟨(⟨(F.val.1, b', r'), hcons, hact⟩, i), by simp [r']⟩
    invFun := fun ⟨⟨F', i⟩, hi_pos'⟩ =>
      have hi_pos : 0 < F'.val.2.2 i := hi_pos'
      let b := 𝒯               F'.val.2.1 i (F'.val.2.1 i + F'.val.2.2 i)
      let r := 𝒯               F'.val.2.2 i 0
      have hcons : ∀ v : Fin m,
          b v + r v + ∑ e ∈ 𝒜.filter           (fun e : DirEdge m => e.val.1 = v), F'.val.1 e =
          v.val + ∑ e ∈ 𝒜.filter           (fun e : DirEdge m => e.val.2 = v), F'.val.1 e := fun v => by
        have hF := F'.prop.1 v
        by_cases hv : v = i
        · subst hv; simp only [b, r, 𝒥                   ]; omega
        · simp only [b, r, 𝒩                     hv]; exact hF
      have hact : (𝒜.filter           fun v : Fin m => 0 < r v).card = k - 1 := by
        have heq : (𝒜.filter           fun v : Fin m => 0 < r v) =
            (𝒜.filter           fun v : Fin m => 0 < F'.val.2.2 v).erase i := by
          ext v; simp only [𝒞                , 𝒢              , true_and, 𝒽               ]
          by_cases hv : v = i
          · subst hv; simp [r]
          · simp [r, hv]
        have hi_mem : i ∈ 𝒜.filter           (fun v : Fin m => 0 < F'.val.2.2 v) :=
          𝒞.mpr                 ⟨𝒢               _, hi_pos⟩
        rw [heq, 𝓎                        hi_mem, F'.prop.2]
      ⟨(⟨(F'.val.1, b, r), hcons, hact⟩, i, F'.val.2.2 i - 1),
        by simp [r], by simp only [b, 𝒥                   ]; omega⟩
    left_inv := fun ⟨⟨F, i, s⟩, hi0', hs'⟩ => by
      have hi0 : F.val.2.2 i = 0 := hi0'
      have hs : s < F.val.2.1 i := hs'
      apply Subtype.ext; refine Prod.ext ?_ (Prod.ext rfl ?_)
      · apply Subtype.ext; refine Prod.ext rfl (Prod.ext ?_ ?_)
        · funext v; by_cases hv : v = i
          · subst hv; simp only [𝒥                   ]; omega
          · simp [hv]
        · funext v; by_cases hv : v = i
          · subst hv; simp [hi0]
          · simp [hv]
      · simp only [𝒥                   ]; omega
    right_inv := fun ⟨⟨F', i⟩, hi_pos'⟩ => by
      have hi_pos : 0 < F'.val.2.2 i := hi_pos'
      apply Subtype.ext; refine Prod.ext ?_ rfl
      apply Subtype.ext; refine Prod.ext rfl (Prod.ext ?_ ?_)
      · funext v; by_cases hv : v = i
        · subst hv; simp only [𝒥                   ]; omega
        · simp [hv]
      · funext v; by_cases hv : v = i
        · subst hv; simp only [𝒥                   ]; omega
        · simp [hv] }

/-- Helper for updating a single edge `e₀ = (i, j)` and distinguished exits `r_i, r_j`
    by transferring `δ` units from `f_{e₀}` and `r_j` to `r_i`. -/
private lemma update_edge_sum_out {m : ℕ} (f : DirEdge m → ℕ) (e₀ : DirEdge m) (val : ℕ) (v : Fin m) :
    (∑ e ∈ 𝒜.filter           (fun e : DirEdge m => e.val.1 = v), 𝒯               f e₀ val e) =
    if e₀.val.1 = v then
      val + ∑ e ∈ (𝒜.filter           (fun e : DirEdge m => e.val.1 = v)).erase e₀, f e
    else
      ∑ e ∈ 𝒜.filter           (fun e : DirEdge m => e.val.1 = v), f e := by
  by_cases hv : e₀.val.1 = v
  · rw [if_pos hv]
    have hmem : e₀ ∈ 𝒜.filter           (fun e : DirEdge m => e.val.1 = v) :=
      𝒞.mpr                 ⟨𝒢               _, hv⟩
    rw [← 𝒵                    _ _ hmem, 𝒥                   ]
    congr 1; refine 𝒦                rfl fun e he => 𝒩                     (𝓱                      he) _ _
  · rw [if_neg hv]
    refine 𝒦                rfl fun e he => 𝒩                     ?_ _ _
    intro h; exact hv (h ▸ (𝒞.mp                 he).2)

private lemma update_edge_sum_in {m : ℕ} (f : DirEdge m → ℕ) (e₀ : DirEdge m) (val : ℕ) (v : Fin m) :
    (∑ e ∈ 𝒜.filter           (fun e : DirEdge m => e.val.2 = v), 𝒯               f e₀ val e) =
    if e₀.val.2 = v then
      val + ∑ e ∈ (𝒜.filter           (fun e : DirEdge m => e.val.2 = v)).erase e₀, f e
    else
      ∑ e ∈ 𝒜.filter           (fun e : DirEdge m => e.val.2 = v), f e := by
  by_cases hv : e₀.val.2 = v
  · rw [if_pos hv]
    have hmem : e₀ ∈ 𝒜.filter           (fun e : DirEdge m => e.val.2 = v) :=
      𝒞.mpr                 ⟨𝒢               _, hv⟩
    rw [← 𝒵                    _ _ hmem, 𝒥                   ]
    congr 1; refine 𝒦                rfl fun e he => 𝒩                     (𝓱                      he) _ _
  · rw [if_neg hv]
    refine 𝒦                rfl fun e he => 𝒩                     ?_ _ _
    intro h; exact hv (h ▸ (𝒞.mp                 he).2)

/-- Forward map of slot-pivoting bijection `U → V ⊕ W`. -/
private def pivotTo (m k : ℕ) (hk : 1 ≤ k)
    (x : { x : TwoExitFlow m (k - 1) × DirEdge m × ℕ //
      x.1.val.2.2 x.2.1.val.1 = 0 ∧ 0 < x.1.val.2.2 x.2.1.val.2 ∧ x.2.2 < x.1.val.1 x.2.1 }) :
    { y : TwoExitFlow m (k - 1) × DirEdge m × ℕ //
      0 < y.1.val.2.2 y.2.1.val.1 ∧ y.1.val.2.2 y.2.1.val.2 = 0 ∧ y.2.2 ≤ y.1.val.1 y.2.1 } ⊕
    { z : TwoExitFlow m k × DirEdge m //
      0 < z.1.val.2.2 z.2.val.1 ∧ 0 < z.1.val.2.2 z.2.val.2 } :=
    let F := x.val.1
    let e := x.val.2.1
    let s := x.val.2.2
    have hi0 : F.val.2.2 e.val.1 = 0 := x.prop.1
    have hjpos : 0 < F.val.2.2 e.val.2 := x.prop.2.1
    have hs : s < F.val.1 e := x.prop.2.2
    let i := e.val.1
    let j := e.val.2
    have hij : i ≠ j := ne_of_lt e.prop
    let p := F.val.1 e
    let t := F.val.2.2 j
    if hst : s + 1 < t then
      let f' := 𝒯               F.val.1 e (p - (s + 1))
      let r' := 𝒯               (𝒯               F.val.2.2 i (s + 1)) j (t - (s + 1))
      have hcons : ∀ v : Fin m,
          F.val.2.1 v + r' v + ∑ ed ∈ 𝒜.filter           (fun ed : DirEdge m => ed.val.1 = v), f' ed =
          v.val + ∑ ed ∈ 𝒜.filter           (fun ed : DirEdge m => ed.val.2 = v), f' ed := fun v => by
        have hF := F.prop.1 v
        rw [update_edge_sum_out, update_edge_sum_in]
        by_cases hvi : v = i
        · subst hvi
          have hmem : e ∈ 𝒜.filter           (fun ed : DirEdge m => ed.val.1 = i) :=
            𝒞.mpr                 ⟨𝒢               _, rfl⟩
          rw [← 𝒵                    _ _ hmem] at hF
          have he1 : e.val.1 = i := rfl
          have he2 : e.val.2 ≠ i := hij.symm
          simp only [he1, he2, ↓reduceIte, r', 𝒩                     hij, 𝒥                   ]
          dsimp only [p] at *; rw [hi0] at hF; omega
        · by_cases hvj : v = j
          · subst hvj
            have hmem : e ∈ 𝒜.filter           (fun ed : DirEdge m => ed.val.2 = j) :=
              𝒞.mpr                 ⟨𝒢               _, rfl⟩
            rw [← 𝒵                    _ _ hmem] at hF
            have he1 : e.val.1 ≠ j := hij
            have he2 : e.val.2 = j := rfl
            simp only [he1, he2, ↓reduceIte, r', 𝒥                   ]
            dsimp only [p, t] at *; omega
          · have hni : e.val.1 ≠ v := fun h => hvi h.symm
            have hnj : e.val.2 ≠ v := fun h => hvj h.symm
            simp only [if_neg hni, if_neg hnj, r', 𝒩                     hvj, 𝒩                     hvi]
            exact hF
      have hact : (𝒜.filter           fun v : Fin m => 0 < r' v).card = k := by
        have heq : (𝒜.filter           fun v : Fin m => 0 < r' v) =
            insert i (𝒜.filter           fun v : Fin m => 0 < F.val.2.2 v) := by
          ext v; simp only [𝒞                , 𝒢              , true_and, 𝓁                ]
          by_cases hvj : v = j
          · subst hvj; simp only [r', 𝒥                   ]; constructor
            · intro _; exact Or.inr hjpos
            · intro _; omega
          · by_cases hvi : v = i
            · subst hvi; simp [r', hij]
            · simp [r', hvj, hvi]
        have hni : i ∉ 𝒜.filter           (fun v : Fin m => 0 < F.val.2.2 v) := by simp [i, hi0]
        rw [heq, 𝓀                            hni, F.prop.2]; omega
      Sum.inr ⟨(⟨(f', F.val.2.1, r'), hcons, hact⟩, e),
        by change 0 < r' i; simp only [r', 𝒩                     hij, 𝒥                   ]; omega,
        by change 0 < r' j; simp only [r', 𝒥                   ]; omega⟩
    else
      let f' := 𝒯               F.val.1 e (p - t)
      let r' := 𝒯               (𝒯               F.val.2.2 i t) j 0
      have hcons : ∀ v : Fin m,
          F.val.2.1 v + r' v + ∑ ed ∈ 𝒜.filter           (fun ed : DirEdge m => ed.val.1 = v), f' ed =
          v.val + ∑ ed ∈ 𝒜.filter           (fun ed : DirEdge m => ed.val.2 = v), f' ed := fun v => by
        have hF := F.prop.1 v
        rw [update_edge_sum_out, update_edge_sum_in]
        by_cases hvi : v = i
        · subst hvi
          have hmem : e ∈ 𝒜.filter           (fun ed : DirEdge m => ed.val.1 = i) :=
            𝒞.mpr                 ⟨𝒢               _, rfl⟩
          rw [← 𝒵                    _ _ hmem] at hF
          have he1 : e.val.1 = i := rfl
          have he2 : e.val.2 ≠ i := hij.symm
          simp only [he1, he2, ↓reduceIte, r', 𝒩                     hij, 𝒥                   ]
          dsimp only [p, t] at *; rw [hi0] at hF; omega
        · by_cases hvj : v = j
          · subst hvj
            have hmem : e ∈ 𝒜.filter           (fun ed : DirEdge m => ed.val.2 = j) :=
              𝒞.mpr                 ⟨𝒢               _, rfl⟩
            rw [← 𝒵                    _ _ hmem] at hF
            have he1 : e.val.1 ≠ j := hij
            have he2 : e.val.2 = j := rfl
            simp only [he1, he2, ↓reduceIte, r', 𝒥                   ]
            dsimp only [p, t] at *; omega
          · have hni : e.val.1 ≠ v := fun h => hvi h.symm
            have hnj : e.val.2 ≠ v := fun h => hvj h.symm
            simp only [if_neg hni, if_neg hnj, r', 𝒩                     hvj, 𝒩                     hvi]
            exact hF
      have hact : (𝒜.filter           fun v : Fin m => 0 < r' v).card = k - 1 := by
        have heq : (𝒜.filter           fun v : Fin m => 0 < r' v) =
            insert i ((𝒜.filter           fun v : Fin m => 0 < F.val.2.2 v).erase j) := by
          ext v; simp only [𝒞                , 𝒢              , true_and, 𝓁                , 𝒽               ]
          by_cases hvj : v = j
          · subst hvj; simp [r', hij.symm]
          · by_cases hvi : v = i
            · subst hvi; simp [r', hij, t, j, hjpos]
            · simp [r', hvj, hvi]
        have hni : i ∉ (𝒜.filter           fun v : Fin m => 0 < F.val.2.2 v).erase j := by simp [i, hi0]
        have hjmem : j ∈ 𝒜.filter           (fun v : Fin m => 0 < F.val.2.2 v) :=
          𝒞.mpr                 ⟨𝒢               _, hjpos⟩
        rw [heq, 𝓀                            hni, 𝓰                         hjmem, F.prop.2]
      Sum.inl ⟨(⟨(f', F.val.2.1, r'), hcons, hact⟩, e, s + 1 - t),
        by change 0 < r' i; simp only [r', 𝒩                     hij, 𝒥                   ]; exact hjpos,
        by change r' j = 0; simp [r'],
        by simp only [f', 𝒥                   ]; dsimp only [p, t] at *; omega⟩

/-- Inverse map of slot-pivoting bijection `V ⊕ W → U`. -/
private def pivotInv (m k : ℕ)
    (S : { y : TwoExitFlow m (k - 1) × DirEdge m × ℕ //
      0 < y.1.val.2.2 y.2.1.val.1 ∧ y.1.val.2.2 y.2.1.val.2 = 0 ∧ y.2.2 ≤ y.1.val.1 y.2.1 } ⊕
    { z : TwoExitFlow m k × DirEdge m //
      0 < z.1.val.2.2 z.2.val.1 ∧ 0 < z.1.val.2.2 z.2.val.2 }) :
    { x : TwoExitFlow m (k - 1) × DirEdge m × ℕ //
      x.1.val.2.2 x.2.1.val.1 = 0 ∧ 0 < x.1.val.2.2 x.2.1.val.2 ∧ x.2.2 < x.1.val.1 x.2.1 } :=
  match S with
  | Sum.inl y =>
    let F' := y.val.1
    let e := y.val.2.1
    let s' := y.val.2.2
    have hipos : 0 < F'.val.2.2 e.val.1 := y.prop.1
    have hj0 : F'.val.2.2 e.val.2 = 0 := y.prop.2.1
    have hs' : s' ≤ F'.val.1 e := y.prop.2.2
    let i := e.val.1
    let j := e.val.2
    have hij : i ≠ j := ne_of_lt e.prop
    let u := F'.val.2.2 i
    let f := 𝒯               F'.val.1 e (F'.val.1 e + u)
    let r := 𝒯               (𝒯               F'.val.2.2 i 0) j u
    have hcons : ∀ v : Fin m,
        F'.val.2.1 v + r v + ∑ ed ∈ 𝒜.filter           (fun ed : DirEdge m => ed.val.1 = v), f ed =
        v.val + ∑ ed ∈ 𝒜.filter           (fun ed : DirEdge m => ed.val.2 = v), f ed := fun v => by
      have hF := F'.prop.1 v
      rw [update_edge_sum_out, update_edge_sum_in]
      by_cases hvi : v = i
      · subst hvi
        have hmem : e ∈ 𝒜.filter           (fun ed : DirEdge m => ed.val.1 = i) :=
          𝒞.mpr                 ⟨𝒢               _, rfl⟩
        rw [← 𝒵                    _ _ hmem] at hF
        have he1 : e.val.1 = i := rfl
        have he2 : e.val.2 ≠ i := hij.symm
        simp only [he1, he2, ↓reduceIte, r, 𝒩                     hij, 𝒥                   ]
        dsimp only [u] at *; omega
      · by_cases hvj : v = j
        · subst hvj
          have hmem : e ∈ 𝒜.filter           (fun ed : DirEdge m => ed.val.2 = j) :=
            𝒞.mpr                 ⟨𝒢               _, rfl⟩
          rw [← 𝒵                    _ _ hmem] at hF
          have he1 : e.val.1 ≠ j := hij
          have he2 : e.val.2 = j := rfl
          simp only [he1, he2, ↓reduceIte, r, 𝒥                   ]
          rw [hj0] at hF; dsimp only [u] at *; omega
        · have hni : e.val.1 ≠ v := fun h => hvi h.symm
          have hnj : e.val.2 ≠ v := fun h => hvj h.symm
          simp only [if_neg hni, if_neg hnj, r, 𝒩                     hvj, 𝒩                     hvi]
          exact hF
    have hact : (𝒜.filter           fun v : Fin m => 0 < r v).card = k - 1 := by
      have heq : (𝒜.filter           fun v : Fin m => 0 < r v) =
          insert j ((𝒜.filter           fun v : Fin m => 0 < F'.val.2.2 v).erase i) := by
        ext v; simp only [𝒞                , 𝒢              , true_and, 𝓁                , 𝒽               ]
        by_cases hvj : v = j
        · subst hvj; simp [r, u, i, hipos]
        · by_cases hvi : v = i
          · subst hvi; simp [r, hij]
          · simp [r, hvj, hvi]
      have hnj : j ∉ (𝒜.filter           fun v : Fin m => 0 < F'.val.2.2 v).erase i := by simp [j, hj0]
      have himem : i ∈ 𝒜.filter           (fun v : Fin m => 0 < F'.val.2.2 v) :=
        𝒞.mpr                 ⟨𝒢               _, hipos⟩
      rw [heq, 𝓀                            hnj, 𝓰                         himem, F'.prop.2]
    ⟨(⟨(f, F'.val.2.1, r), hcons, hact⟩, e, s' + u - 1),
      by change r i = 0; simp [r, hij],
      by change 0 < r j; simp [r, u, i, hipos],
      by simp only [f, 𝒥                   ]; dsimp only [u, i] at *; omega⟩
  | Sum.inr z =>
    let F' := z.val.1
    let e := z.val.2
    have hipos : 0 < F'.val.2.2 e.val.1 := z.prop.1
    have hjpos : 0 < F'.val.2.2 e.val.2 := z.prop.2
    let i := e.val.1
    let j := e.val.2
    have hij : i ≠ j := ne_of_lt e.prop
    let u := F'.val.2.2 i
    let v0 := F'.val.2.2 j
    let f := 𝒯               F'.val.1 e (F'.val.1 e + u)
    let r := 𝒯               (𝒯               F'.val.2.2 i 0) j (u + v0)
    have hcons : ∀ w : Fin m,
        F'.val.2.1 w + r w + ∑ ed ∈ 𝒜.filter           (fun ed : DirEdge m => ed.val.1 = w), f ed =
        w.val + ∑ ed ∈ 𝒜.filter           (fun ed : DirEdge m => ed.val.2 = w), f ed := fun w => by
      have hF := F'.prop.1 w
      rw [update_edge_sum_out, update_edge_sum_in]
      by_cases hwi : w = i
      · subst hwi
        have hmem : e ∈ 𝒜.filter           (fun ed : DirEdge m => ed.val.1 = i) :=
          𝒞.mpr                 ⟨𝒢               _, rfl⟩
        rw [← 𝒵                    _ _ hmem] at hF
        have he1 : e.val.1 = i := rfl
        have he2 : e.val.2 ≠ i := hij.symm
        simp only [he1, he2, ↓reduceIte, r, 𝒩                     hij, 𝒥                   ]
        dsimp only [u] at *; omega
      · by_cases hwj : w = j
        · subst hwj
          have hmem : e ∈ 𝒜.filter           (fun ed : DirEdge m => ed.val.2 = j) :=
            𝒞.mpr                 ⟨𝒢               _, rfl⟩
          rw [← 𝒵                    _ _ hmem] at hF
          have he1 : e.val.1 ≠ j := hij
          have he2 : e.val.2 = j := rfl
          simp only [he1, he2, ↓reduceIte, r, 𝒥                   ]
          dsimp only [u, v0] at *; omega
        · have hni : e.val.1 ≠ w := fun h => hwi h.symm
          have hnj : e.val.2 ≠ w := fun h => hwj h.symm
          simp only [if_neg hni, if_neg hnj, r, 𝒩                     hwj, 𝒩                     hwi]
          exact hF
    have hact : (𝒜.filter           fun w : Fin m => 0 < r w).card = k - 1 := by
      have heq : (𝒜.filter           fun w : Fin m => 0 < r w) =
          (𝒜.filter           fun w : Fin m => 0 < F'.val.2.2 w).erase i := by
        ext w; simp only [𝒞                , 𝒢              , true_and, 𝒽               ]
        by_cases hwj : w = j
        · subst hwj; simp only [r, 𝒥                   ]; constructor
          · intro _; exact ⟨hij.symm, hjpos⟩
          · intro _; dsimp only [u, v0]; omega
        · by_cases hwi : w = i
          · subst hwi; simp [r, hij]
          · simp [r, hwj, hwi]
      have himem : i ∈ 𝒜.filter           (fun w : Fin m => 0 < F'.val.2.2 w) :=
        𝒞.mpr                 ⟨𝒢               _, hipos⟩
      rw [heq, 𝓎                        himem, F'.prop.2]
    ⟨(⟨(f, F'.val.2.1, r), hcons, hact⟩, e, u - 1),
      by change r i = 0; simp [r, hij],
      by change 0 < r j; simp only [r, 𝒥                   ]; dsimp only [u, v0, i, j]; omega,
      by simp only [f, 𝒥                   ]; dsimp only [u, i]; omega⟩

/-- Slot-pivoting bijection `U ≃ V ⊕ W` (Section 3, eq. (3.3)). -/
private def pivotEquiv (m k : ℕ) (hk : 1 ≤ k) :
    { x : TwoExitFlow m (k - 1) × DirEdge m × ℕ //
      x.1.val.2.2 x.2.1.val.1 = 0 ∧ 0 < x.1.val.2.2 x.2.1.val.2 ∧ x.2.2 < x.1.val.1 x.2.1 } ≃
    { y : TwoExitFlow m (k - 1) × DirEdge m × ℕ //
      0 < y.1.val.2.2 y.2.1.val.1 ∧ y.1.val.2.2 y.2.1.val.2 = 0 ∧ y.2.2 ≤ y.1.val.1 y.2.1 } ⊕
    { z : TwoExitFlow m k × DirEdge m //
      0 < z.1.val.2.2 z.2.val.1 ∧ 0 < z.1.val.2.2 z.2.val.2 } where
  toFun := pivotTo m k hk
  invFun := pivotInv m k
  left_inv := fun ⟨⟨F, e, s⟩, hi0', hjpos', hs'⟩ => by
    have hi0 : F.val.2.2 e.val.1 = 0 := hi0'
    have hjpos : 0 < F.val.2.2 e.val.2 := hjpos'
    have hs : s < F.val.1 e := hs'
    have hij : e.val.1 ≠ e.val.2 := ne_of_lt e.prop
    unfold pivotTo pivotInv
    dsimp only
    by_cases hst : s + 1 < F.val.2.2 e.val.2
    · rw [dif_pos hst]; dsimp only
      apply Subtype.ext; refine Prod.ext ?_ (Prod.ext rfl ?_)
      · apply Subtype.ext; refine Prod.ext ?_ (Prod.ext rfl ?_)
        · funext ed; by_cases hed : ed = e
          · subst hed; simp only [𝒥                   , 𝒩                     hij]; omega
          · simp [hed]
        · funext v
          by_cases hvj : v = e.val.2
          · subst hvj; simp only [𝒥                   , 𝒩                     hij]; omega
          · by_cases hvi : v = e.val.1
            · subst hvi; simp [hij, hi0]
            · simp [hvj, hvi]
      · simp only [𝒩                     hij, 𝒥                   ]; omega
    · rw [dif_neg hst]; dsimp only
      apply Subtype.ext; refine Prod.ext ?_ (Prod.ext rfl ?_)
      · apply Subtype.ext; refine Prod.ext ?_ (Prod.ext rfl ?_)
        · funext ed; by_cases hed : ed = e
          · subst hed; simp only [𝒥                   , 𝒩                     hij]; omega
          · simp [hed]
        · funext v
          by_cases hvj : v = e.val.2
          · subst hvj; simp only [𝒥                   , 𝒩                     hij]
          · by_cases hvi : v = e.val.1
            · subst hvi; simp [hij, hi0]
            · simp [hvj, hvi]
      · simp only [𝒩                     hij, 𝒥                   ]; omega
  right_inv := fun S => by
    unfold pivotTo pivotInv
    cases S with
    | inl y =>
      rcases y with ⟨⟨F', e, s'⟩, hipos', hj0', hs''⟩
      have hipos : 0 < F'.val.2.2 e.val.1 := hipos'
      have hj0 : F'.val.2.2 e.val.2 = 0 := hj0'
      have hs' : s' ≤ F'.val.1 e := hs''
      have hij : e.val.1 ≠ e.val.2 := ne_of_lt e.prop
      dsimp only
      have hnot : ¬ (s' + F'.val.2.2 e.val.1 - 1 + 1 <
          𝒯               (𝒯               F'.val.2.2 e.val.1 0) e.val.2 (F'.val.2.2 e.val.1) e.val.2) := by
        simp only [𝒥                   ]; omega
      rw [dif_neg hnot]
      congr 1; apply Subtype.ext; refine Prod.ext ?_ (Prod.ext rfl ?_)
      · apply Subtype.ext; refine Prod.ext ?_ (Prod.ext rfl ?_)
        · funext ed; by_cases hed : ed = e
          · subst hed; simp only [𝒥                   ]; omega
          · simp [hed]
        · funext v
          by_cases hvj : v = e.val.2
          · subst hvj; simp [hj0]
          · by_cases hvi : v = e.val.1
            · subst hvi; simp [hij]
            · simp [hvj, hvi]
      · simp only [𝒥                   ]; omega
    | inr z =>
      rcases z with ⟨⟨F', e⟩, hipos', hjpos'⟩
      have hipos : 0 < F'.val.2.2 e.val.1 := hipos'
      have hjpos : 0 < F'.val.2.2 e.val.2 := hjpos'
      have hij : e.val.1 ≠ e.val.2 := ne_of_lt e.prop
      dsimp only
      have hlt : F'.val.2.2 e.val.1 - 1 + 1 <
          𝒯               (𝒯               F'.val.2.2 e.val.1 0) e.val.2
            (F'.val.2.2 e.val.1 + F'.val.2.2 e.val.2) e.val.2 := by
        simp only [𝒥                   ]; omega
      rw [dif_pos hlt]
      congr 1; apply Subtype.ext; refine Prod.ext ?_ rfl
      apply Subtype.ext; refine Prod.ext ?_ (Prod.ext rfl ?_)
      · funext ed; by_cases hed : ed = e
        · subst hed; simp only [𝒥                   ]; omega
        · simp [hed]
      · funext v
        by_cases hvj : v = e.val.2
        · subst hvj; simp only [𝒥                   ]; omega
        · by_cases hvi : v = e.val.1
          · subst hvi; simp only [𝒩                     hij, 𝒥                   ]; omega
          · simp [hvj, hvi]

private lemma morales_shi_recurrence (m k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    𝒪          (k + 1) 2 * 𝒲        (TwoExitFlow m k) =
      𝒪          (m - k + 1) 2 * 𝒲        (TwoExitFlow m (k - 1)) := by
  let _ := twoExitFlow_finite m k
  let _ := twoExitFlow_finite m (k - 1)
  let _ : Fintype (TwoExitFlow m k) := 𝒾                _
  let _ : Fintype (TwoExitFlow m (k - 1)) := 𝒾                _
  rw [𝒴                       , 𝒴                       ]
  -- Double count equation (3.2) over all `F ∈ A_{m,k-1}` and all inactive vertices `i` (`r_i = 0`).
  have hdouble :
      (∑ F : TwoExitFlow m (k - 1), ∑ i ∈ 𝒜.filter           (fun i : Fin m => F.val.2.2 i = 0),
        (F.val.2.1 i + ∑ e ∈ 𝒜.filter           (fun e : DirEdge m => e.val.1 = i), F.val.1 e)) =
      ∑ F : TwoExitFlow m (k - 1), ∑ i ∈ 𝒜.filter           (fun i : Fin m => F.val.2.2 i = 0),
        ∑ e ∈ 𝒜.filter           (fun e : DirEdge m => e.val.2 = i), (F.val.1 e + 1) := by
    refine 𝒦                rfl fun F _ => 𝒦                rfl fun i hi => ?_
    have hi0 : F.val.2.2 i = 0 := (𝒞.mp                 hi).2
    have hF := F.prop.1 i
    rw [hi0, add_zero] at hF
    rw [hF, 𝒰                     , 𝓃               , smul_eq_mul, mul_one, add_comm]
    congr 1
    have hcard_in : (𝒜.filter           fun e : DirEdge m => e.val.2 = i).card = i.val := by
      have himg : ((𝒜.filter           fun e : DirEdge m => e.val.2 = i).image fun e => e.val.1.val) =
          𝓔            i.val := by
        ext x; simp only [𝓜               , 𝒞                , 𝒢              , true_and, 𝓫               ]
        constructor
        · rintro ⟨e, rfl, rfl⟩; exact e.prop
        · intro hx; exact ⟨⟨(⟨x, lt_trans hx i.isLt⟩, i), hx⟩, rfl, rfl⟩
      rw [← 𝔒                          (f := fun e : DirEdge m => e.val.1.val), himg, 𝓺                ]
      intro e₁ he₁ e₂ he₂ heq
      have h1 := (𝒞.mp                 he₁).2
      have h2 := (𝒞.mp                 he₂).2
      exact Subtype.ext (Prod.ext (Fin.ext heq) (h1.trans h2.symm))
    exact hcard_in.symm
  -- Split LHS into `S_exit + S_II + S_IA` and RHS into `S_II + C(m-k+1, 2) * a_{m,k-1} + S_AI`.
  let S_exit := ∑ F : TwoExitFlow m (k - 1), ∑ i ∈ 𝒜.filter           (fun i : Fin m => F.val.2.2 i = 0), F.val.2.1 i
  let S_II := ∑ F : TwoExitFlow m (k - 1), ∑ e ∈ 𝒜.filter           (fun e : DirEdge m => F.val.2.2 e.val.1 = 0 ∧ F.val.2.2 e.val.2 = 0), F.val.1 e
  let S_IA := ∑ F : TwoExitFlow m (k - 1), ∑ e ∈ 𝒜.filter           (fun e : DirEdge m => F.val.2.2 e.val.1 = 0 ∧ 0 < F.val.2.2 e.val.2), F.val.1 e
  let S_AI := ∑ F : TwoExitFlow m (k - 1), ∑ e ∈ 𝒜.filter           (fun e : DirEdge m => 0 < F.val.2.2 e.val.1 ∧ F.val.2.2 e.val.2 = 0), (F.val.1 e + 1)
  have hLHS : (∑ F : TwoExitFlow m (k - 1), ∑ i ∈ 𝒜.filter           (fun i : Fin m => F.val.2.2 i = 0),
      (F.val.2.1 i + ∑ e ∈ 𝒜.filter           (fun e : DirEdge m => e.val.1 = i), F.val.1 e)) =
      S_exit + S_II + S_IA := by
    simp only [𝒰                     , S_exit, S_II, S_IA, add_assoc]
    congr 1; rw [← 𝒰                     ]
    refine 𝒦                rfl fun F _ => ?_
    rw [← 𝓆                 ]
    · have hunion : ((𝒜.filter           fun i : Fin m => F.val.2.2 i = 0).biUnion
          fun i => 𝒜.filter           fun e : DirEdge m => e.val.1 = i) =
          (𝒜.filter           fun e : DirEdge m => F.val.2.2 e.val.1 = 0 ∧ F.val.2.2 e.val.2 = 0) ∪
          (𝒜.filter           fun e : DirEdge m => F.val.2.2 e.val.1 = 0 ∧ 0 < F.val.2.2 e.val.2) := by
        ext e; simp only [𝓇                 , 𝓉               , 𝒞                , 𝒢              , true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; omega
        · intro h; exact ⟨e.val.1, by omega, rfl⟩
      have hdisj : Disjoint
          (𝒜.filter           fun e : DirEdge m => F.val.2.2 e.val.1 = 0 ∧ F.val.2.2 e.val.2 = 0)
          (𝒜.filter           fun e : DirEdge m => F.val.2.2 e.val.1 = 0 ∧ 0 < F.val.2.2 e.val.2) := by
        rw [𝒱                   ]; intro e h1 h2
        have := (𝒞.mp                 h1).2.2; have := (𝒞.mp                 h2).2.2; omega
      rw [hunion, 𝓚                hdisj]
    · intro i _ j _ hij
      exact 𝒱.mpr                    fun e h1 h2 =>
        hij (((𝒞.mp                 h1).2).symm.trans (𝒞.mp                 h2).2)
  have hRHS : (∑ F : TwoExitFlow m (k - 1), ∑ i ∈ 𝒜.filter           (fun i : Fin m => F.val.2.2 i = 0),
      ∑ e ∈ 𝒜.filter           (fun e : DirEdge m => e.val.2 = i), (F.val.1 e + 1)) =
      S_II + 𝒪          (m - k + 1) 2 * 𝒶            (TwoExitFlow m (k - 1)) + S_AI := by
    have h1 : ∀ F : TwoExitFlow m (k - 1),
        (∑ i ∈ 𝒜.filter           (fun i : Fin m => F.val.2.2 i = 0),
          ∑ e ∈ 𝒜.filter           (fun e : DirEdge m => e.val.2 = i), (F.val.1 e + 1)) =
        (∑ e ∈ 𝒜.filter           (fun e : DirEdge m => F.val.2.2 e.val.1 = 0 ∧ F.val.2.2 e.val.2 = 0), F.val.1 e) +
        𝒪          (m - k + 1) 2 +
        (∑ e ∈ 𝒜.filter           (fun e : DirEdge m => 0 < F.val.2.2 e.val.1 ∧ F.val.2.2 e.val.2 = 0), (F.val.1 e + 1)) := by
      intro F
      rw [← 𝓆                 ]
      · have hunion : ((𝒜.filter           fun i : Fin m => F.val.2.2 i = 0).biUnion
            fun i => 𝒜.filter           fun e : DirEdge m => e.val.2 = i) =
            (𝒜.filter           fun e : DirEdge m => F.val.2.2 e.val.1 = 0 ∧ F.val.2.2 e.val.2 = 0) ∪
            (𝒜.filter           fun e : DirEdge m => 0 < F.val.2.2 e.val.1 ∧ F.val.2.2 e.val.2 = 0) := by
          ext e; simp only [𝓇                 , 𝓉               , 𝒞                , 𝒢              , true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; omega
          · intro h; exact ⟨e.val.2, by omega, rfl⟩
        have hdisj : Disjoint
            (𝒜.filter           fun e : DirEdge m => F.val.2.2 e.val.1 = 0 ∧ F.val.2.2 e.val.2 = 0)
            (𝒜.filter           fun e : DirEdge m => 0 < F.val.2.2 e.val.1 ∧ F.val.2.2 e.val.2 = 0) := by
          rw [𝒱                   ]; intro e h1 h2
          have := (𝒞.mp                 h1).2.1; have := (𝒞.mp                 h2).2.1; omega
        rw [hunion, 𝓚                hdisj, 𝒰                     , 𝓃               , smul_eq_mul, mul_one]
        congr 2
        let Inact := 𝒜.filter           fun i : Fin m => F.val.2.2 i = 0
        have hInact_card : Inact.card = m - k + 1 := by
          let Act := 𝒜.filter           fun i : Fin m => 0 < F.val.2.2 i
          have hdisjA : Disjoint Act Inact := 𝒱.mpr                    fun i h1 h2 => by
            have := (𝒞.mp                 h1).2; have := (𝒞.mp                 h2).2; omega
          have hunionA : Act ∪ Inact = 𝒜           := by
            ext i; simp only [Act, Inact, 𝓉               , 𝒞                , 𝒢              , true_and, iff_true]; omega
          have hcomp := 𝓭                             hdisjA
          rw [hunionA, 𝓅               , 𝓐               ] at hcomp
          have hAct : Act.card = k - 1 := F.prop.2
          omega
        have heq_f : (𝒜.filter           fun e : DirEdge m => F.val.2.2 e.val.1 = 0 ∧ F.val.2.2 e.val.2 = 0) =
            (𝒜.filter           fun e : DirEdge m => e.val.1 ∈ Inact ∧ e.val.2 ∈ Inact) := by
          ext e; simp [Inact]
        rw [heq_f, card_dirEdge_on_subset Inact, hInact_card]
      · intro i _ j _ hij
        exact 𝒱.mpr                    fun e h1 h2 =>
          hij (((𝒞.mp                 h1).2).symm.trans (𝒞.mp                 h2).2)
    rw [𝒦                rfl fun F _ => h1 F, 𝒰                     , 𝒰                     ]
    simp only [𝓃               , 𝓅               , smul_eq_mul, mul_comm, S_II, S_AI]
  -- Evaluate `S_exit = k * |A_{m,k}|` via `exitSlotEquiv`!
  have hS_exit : S_exit = k * 𝒶            (TwoExitFlow m k) := by
    let LHS_t := { x : TwoExitFlow m (k - 1) × Fin m × ℕ // x.1.val.2.2 x.2.1 = 0 ∧ x.2.2 < x.1.val.2.1 x.2.1 }
    let RHS_t := { y : TwoExitFlow m k × Fin m // 0 < y.1.val.2.2 y.2 }
    have hL_fin : LHS_t ≃ Σ (F : TwoExitFlow m (k - 1)) (i : { i : Fin m // F.val.2.2 i = 0 }), Fin (F.val.2.1 i.val) :=
      { toFun := fun ⟨⟨F, i, s⟩, h1, h2⟩ => ⟨F, ⟨i, h1⟩, ⟨s, h2⟩⟩
        invFun := fun ⟨F, ⟨i, h1⟩, ⟨s, h2⟩⟩ => ⟨(F, i, s), h1, h2⟩
        left_inv := fun ⟨⟨_, _, _⟩, _, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    have hR_fin : RHS_t ≃ Σ (F' : TwoExitFlow m k), { i : Fin m // 0 < F'.val.2.2 i } :=
      { toFun := fun ⟨⟨F', i⟩, h⟩ => ⟨F', ⟨i, h⟩⟩
        invFun := fun ⟨F', ⟨i, h⟩⟩ => ⟨(F', i), h⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    let _ : Fintype LHS_t := 𝓒               _ hL_fin.symm
    let _ : Fintype RHS_t := 𝓒               _ hR_fin.symm
    have hcardL : 𝒶            LHS_t = S_exit := by
      rw [𝒸                  hL_fin, 𝒷                 ]
      refine 𝒦                rfl fun F _ => ?_
      rw [𝒷                 ]
      simp only [𝓐               ]
      rw [← 𝓥                   (𝒜.filter           fun i : Fin m => F.val.2.2 i = 0) F.val.2.1]
      refine 𝓖              (fun i _ => ⟨i.val, 𝒞.mpr                 ⟨𝒢               _, i.prop⟩⟩)
        (fun _ _ => 𝒢               _) (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
        (fun i _ => ⟨⟨i.val, (𝒞.mp                 i.prop).2⟩, 𝒢               _, Subtype.ext rfl⟩)
        (fun _ _ => rfl)
    have hcardR : 𝒶            RHS_t = k * 𝒶            (TwoExitFlow m k) := by
      rw [𝒸                  hR_fin, 𝒷                 ]
      have hfib : ∀ F' : TwoExitFlow m k, 𝒶            { i : Fin m // 0 < F'.val.2.2 i } = k := fun F' => by
        rw [𝓲                   ]; exact F'.prop.2
      simp_rw [hfib, 𝓃               , 𝓅               , smul_eq_mul, mul_comm]
    rw [← hcardL, 𝒸                  (exitSlotEquiv m k hk1), hcardR]
  -- Evaluate `S_IA = S_AI + C(k, 2) * |A_{m,k}|` via `pivotEquiv`!
  have hS_piv : S_IA = S_AI + 𝒪          k 2 * 𝒶            (TwoExitFlow m k) := by
    let U_t := { x : TwoExitFlow m (k - 1) × DirEdge m × ℕ //
      x.1.val.2.2 x.2.1.val.1 = 0 ∧ 0 < x.1.val.2.2 x.2.1.val.2 ∧ x.2.2 < x.1.val.1 x.2.1 }
    let V_t := { y : TwoExitFlow m (k - 1) × DirEdge m × ℕ //
      0 < y.1.val.2.2 y.2.1.val.1 ∧ y.1.val.2.2 y.2.1.val.2 = 0 ∧ y.2.2 ≤ y.1.val.1 y.2.1 }
    let W_t := { z : TwoExitFlow m k × DirEdge m //
      0 < z.1.val.2.2 z.2.val.1 ∧ 0 < z.1.val.2.2 z.2.val.2 }
    have hU_eq : U_t ≃ Σ (F : TwoExitFlow m (k - 1))
        (e : { e : DirEdge m // F.val.2.2 e.val.1 = 0 ∧ 0 < F.val.2.2 e.val.2 }), Fin (F.val.1 e.val) :=
      { toFun := fun ⟨⟨F, e, s⟩, h1, h2, h3⟩ => ⟨F, ⟨e, h1, h2⟩, ⟨s, h3⟩⟩
        invFun := fun ⟨F, ⟨e, h1, h2⟩, ⟨s, h3⟩⟩ => ⟨(F, e, s), h1, h2, h3⟩
        left_inv := fun ⟨⟨_, _, _⟩, _, _, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _, _⟩, ⟨_, _⟩⟩ => rfl }
    have hV_eq : V_t ≃ Σ (F : TwoExitFlow m (k - 1))
        (e : { e : DirEdge m // 0 < F.val.2.2 e.val.1 ∧ F.val.2.2 e.val.2 = 0 }), Fin (F.val.1 e.val + 1) :=
      { toFun := fun ⟨⟨F, e, s⟩, h1, h2, h3⟩ => ⟨F, ⟨e, h1, h2⟩, ⟨s, 𝓈                 h3⟩⟩
        invFun := fun ⟨F, ⟨e, h1, h2⟩, ⟨s, h3⟩⟩ => ⟨(F, e, s), h1, h2, Nat.le_of_lt_succ h3⟩
        left_inv := fun ⟨⟨_, _, _⟩, _, _, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _, _⟩, ⟨_, _⟩⟩ => rfl }
    have hW_eq : W_t ≃ Σ (F' : TwoExitFlow m k),
        { e : DirEdge m // 0 < F'.val.2.2 e.val.1 ∧ 0 < F'.val.2.2 e.val.2 } :=
      { toFun := fun ⟨⟨F', e⟩, h⟩ => ⟨F', ⟨e, h⟩⟩
        invFun := fun ⟨F', ⟨e, h⟩⟩ => ⟨(F', e), h⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    let _ : Fintype U_t := 𝓒               _ hU_eq.symm
    let _ : Fintype V_t := 𝓒               _ hV_eq.symm
    let _ : Fintype W_t := 𝓒               _ hW_eq.symm
    have hcardU : 𝒶            U_t = S_IA := by
      rw [𝒸                  hU_eq, 𝒷                 ]
      refine 𝒦                rfl fun F _ => ?_
      rw [𝒷                 ]; simp only [𝓐               ]
      rw [← 𝓥                   (𝒜.filter           fun e : DirEdge m => F.val.2.2 e.val.1 = 0 ∧ 0 < F.val.2.2 e.val.2) F.val.1]
      refine 𝓖              (fun e _ => ⟨e.val, 𝒞.mpr                 ⟨𝒢               _, e.prop⟩⟩)
        (fun _ _ => 𝒢               _) (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
        (fun e _ => ⟨⟨e.val, (𝒞.mp                 e.prop).2⟩, 𝒢               _, Subtype.ext rfl⟩)
        (fun _ _ => rfl)
    have hcardV : 𝒶            V_t = S_AI := by
      rw [𝒸                  hV_eq, 𝒷                 ]
      refine 𝒦                rfl fun F _ => ?_
      rw [𝒷                 ]; simp only [𝓐               ]
      rw [← 𝓥                   (𝒜.filter           fun e : DirEdge m => 0 < F.val.2.2 e.val.1 ∧ F.val.2.2 e.val.2 = 0) (fun e => F.val.1 e + 1)]
      refine 𝓖              (fun e _ => ⟨e.val, 𝒞.mpr                 ⟨𝒢               _, e.prop⟩⟩)
        (fun _ _ => 𝒢               _) (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
        (fun e _ => ⟨⟨e.val, (𝒞.mp                 e.prop).2⟩, 𝒢               _, Subtype.ext rfl⟩)
        (fun _ _ => rfl)
    have hcardW : 𝒶            W_t = 𝒪          k 2 * 𝒶            (TwoExitFlow m k) := by
      rw [𝒸                  hW_eq, 𝒷                 ]
      have hfib : ∀ F' : TwoExitFlow m k,
          𝒶            { e : DirEdge m // 0 < F'.val.2.2 e.val.1 ∧ 0 < F'.val.2.2 e.val.2 } = 𝒪          k 2 := fun F' => by
        rw [𝓲                   ]
        let Act := 𝒜.filter           fun i : Fin m => 0 < F'.val.2.2 i
        have heq_f : (𝒜.filter           fun e : DirEdge m => 0 < F'.val.2.2 e.val.1 ∧ 0 < F'.val.2.2 e.val.2) =
            (𝒜.filter           fun e : DirEdge m => e.val.1 ∈ Act ∧ e.val.2 ∈ Act) := by
          ext e; simp [Act]
        rw [heq_f, card_dirEdge_on_subset Act, F'.prop.2]
      simp_rw [hfib, 𝓃               , 𝓅               , smul_eq_mul, mul_comm]
    rw [← hcardU, 𝒸                  (pivotEquiv m k hk1), 𝓷               , hcardV, hcardW]
  rw [hLHS, hRHS, hS_exit, hS_piv] at hdouble
  have hpas : 𝒪          (k + 1) 2 = k + 𝒪          k 2 := by
    rw [Nat.choose_succ_succ, 𝓦                   , add_comm]
  rw [hpas, add_mul]; omega

private lemma marked_pair_bijection (m k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m - 1) :
    Nonempty (LeftMarkedFlow m k ≃ RightMarkedFlow m k) := by
  classical
  let _ := twoExitFlow_finite m k
  let _ := twoExitFlow_finite m (k - 1)
  let _ : Fintype (TwoExitFlow m k) := 𝒾                _
  let _ : Fintype (TwoExitFlow m (k - 1)) := 𝒾                _
  let _ : Fintype (LeftMarkedFlow m k) := Subtype.fintype _
  let _ : Fintype (RightMarkedFlow m k) := Subtype.fintype _
  apply 𝔄.mp              
  have hL : 𝒶            (LeftMarkedFlow m k) = 𝒪          (k + 1) 2 * 𝒲        (TwoExitFlow m k) := by
    rw [𝒴                       ]
    let eqL : LeftMarkedFlow m k ≃ Σ F : TwoExitFlow m k,
        { P : Finset (Option (Fin m)) // P ∈ 𝓓                   2
          (insert none ((𝒜.filter           fun i : Fin m => 0 < F.val.2.2 i).image some)) } :=
      { toFun := fun ⟨⟨F, P⟩, hcard, hmem⟩ =>
          ⟨F, ⟨P, 𝒹.mpr                       ⟨fun u hu => by
            cases u with
            | none => exact 𝓏                      _ _
            | some i => exact 𝓍                        (𝓜.mpr                ⟨i, 𝒞.mpr                 ⟨𝒢               _, hmem _ hu⟩, rfl⟩),
            hcard⟩⟩⟩
        invFun := fun ⟨F, ⟨P, hP⟩⟩ =>
          ⟨(F, P), (𝒹.mp                       hP).2, fun u hu => by
            have hsub := (𝒹.mp                       hP).1 hu
            cases u with
            | none => trivial
            | some i =>
              simp only [𝓁                , 𝓜               , 𝒞                , 𝒢              , true_and,
                𝓣                , reduceCtorEq, false_or] at hsub
              obtain ⟨j, hj, rfl⟩ := hsub; exact hj⟩
        left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    rw [𝒸                  eqL, 𝒷                 ]
    have hfib : ∀ F : TwoExitFlow m k,
        𝒶            { P : Finset (Option (Fin m)) // P ∈ 𝓓                   2
          (insert none ((𝒜.filter           fun i : Fin m => 0 < F.val.2.2 i).image some)) } =
        𝒪          (k + 1) 2 := fun F => by
      rw [𝓸               , 𝓙                       ]
      have hni : (none : Option (Fin m)) ∉ (𝒜.filter           fun i : Fin m => 0 < F.val.2.2 i).image some := by
        simp
      rw [𝓀                            hni, 𝓬                              _ (Option.some_injective (Fin m)), F.prop.2]
    exact (𝒦                rfl fun F _ => by convert hfib F).trans
      (by rw [𝓃               , 𝓅               , smul_eq_mul, mul_comm])
  have hR : 𝒶            (RightMarkedFlow m k) = 𝒪          (m - k + 1) 2 * 𝒲        (TwoExitFlow m (k - 1)) := by
    rw [𝒴                       ]
    let eqR : RightMarkedFlow m k ≃ Σ F : TwoExitFlow m (k - 1),
        { P : Finset (Fin m) // P ∈ 𝓓                   2 (𝒜.filter           fun i : Fin m => F.val.2.2 i = 0) } :=
      { toFun := fun ⟨⟨F, P⟩, hcard, hmem⟩ =>
          ⟨F, ⟨P, 𝒹.mpr                       ⟨fun i hi => 𝒞.mpr                 ⟨𝒢               _, hmem i hi⟩, hcard⟩⟩⟩
        invFun := fun ⟨F, ⟨P, hP⟩⟩ =>
          ⟨(F, P), (𝒹.mp                       hP).2, fun i hi =>
            (𝒞.mp                 ((𝒹.mp                       hP).1 hi)).2⟩
        left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    rw [𝒸                  eqR, 𝒷                 ]
    have hfib : ∀ F : TwoExitFlow m (k - 1),
        𝒶            { P : Finset (Fin m) // P ∈ 𝓓                   2 (𝒜.filter           fun i : Fin m => F.val.2.2 i = 0) } =
        𝒪          (m - k + 1) 2 := fun F => by
      rw [𝓸               , 𝓙                       ]
      let Act := 𝒜.filter           fun i : Fin m => 0 < F.val.2.2 i
      let Inact := 𝒜.filter           fun i : Fin m => F.val.2.2 i = 0
      have hdisjA : Disjoint Act Inact := 𝒱.mpr                    fun i h1 h2 => by
        have := (𝒞.mp                 h1).2; have := (𝒞.mp                 h2).2; omega
      have hunionA : Act ∪ Inact = 𝒜           := by
        ext i; simp only [Act, Inact, 𝓉               , 𝒞                , 𝒢              , true_and, iff_true]; omega
      have hcomp := 𝓭                             hdisjA
      rw [hunionA, 𝓅               , 𝓐               ] at hcomp
      have hAct : Act.card = k - 1 := F.prop.2
      have hcard : Inact.card = m - k + 1 := by omega
      change 𝒪          Inact.card 2 = _
      rw [hcard]
    exact (𝒦                rfl fun F _ => by convert hfib F).trans
      (by rw [𝓃               , 𝓅               , smul_eq_mul, mul_comm])
  rw [hL, hR]
  exact morales_shi_recurrence m k hk1 hkm

/-! ### Part 5: Narayana Refinement, Row Sum, Lemma 4.1 (Deletion), and Theorems 1.1 & 1.2 -/

private lemma two_mul_choose_two (n : ℕ) : 2 * 𝒪          n 2 = n * (n - 1) := by
  cases n with
  | zero => simp
  | succ k =>
    rw [Nat.choose_two_right]
    have hev : 2 ∣ (k + 1) * k := by
      rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨(2 * r + 1) * r, by ring⟩
      · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
    simpa [𝓘                 ] using 𝓻                   hev

private lemma narayana_formula (m k : ℕ) (hm : 1 ≤ m) (hkm : k ≤ m - 1) :
    m * 𝒲        (TwoExitFlow m k) =
      𝒲        (GraphFlow (completeEdges m)) * 𝒪          m k * 𝒪          m (k + 1) := by
  induction k with
  | zero =>
    have h0 : 𝒲        (TwoExitFlow m 0) = 𝒲        (GraphFlow (completeEdges m)) :=
      (Nat.card_congr (completeGraphFlowEquivTwoExitZero m)).symm
    rw [h0, Nat.choose_zero_right, 𝓦                   , mul_one, mul_comm]
  | succ k ih =>
    have hih := ih (by omega)
    have hrec := morales_shi_recurrence m (k + 1) (by omega) hkm
    simp only [𝓘                 ] at hrec
    have hmul : 2 * 𝒪          (k + 2) 2 * (m * 𝒲        (TwoExitFlow m (k + 1))) =
        2 * 𝒪          (k + 2) 2 * (𝒲        (GraphFlow (completeEdges m)) * 𝒪          m (k + 1) * 𝒪          m (k + 2)) := by
      have h1 : 2 * 𝒪          (k + 2) 2 * (m * 𝒲        (TwoExitFlow m (k + 1))) =
          2 * 𝒪          (m - k) 2 * (m * 𝒲        (TwoExitFlow m k)) := by
        have hsub : m - (k + 1) + 1 = m - k := by omega
        rw [hsub] at hrec
        calc 2 * 𝒪          (k + 2) 2 * (m * 𝒲        (TwoExitFlow m (k + 1)))
            = 2 * m * (𝒪          (k + 2) 2 * 𝒲        (TwoExitFlow m (k + 1))) := by ring
          _ = 2 * m * (𝒪          (m - k) 2 * 𝒲        (TwoExitFlow m k)) := by rw [hrec]
          _ = 2 * 𝒪          (m - k) 2 * (m * 𝒲        (TwoExitFlow m k)) := by ring
      rw [h1, hih, two_mul_choose_two, two_mul_choose_two]
      have hid1 : (k + 1) * 𝒪          m (k + 1) = (m - k) * 𝒪          m k := by
        linarith [𝓠                        m k]
      have hid2 : (k + 2) * 𝒪          m (k + 2) = (m - (k + 1)) * 𝒪          m (k + 1) := by
        linarith [𝓠                        m (k + 1)]
      have hmk : m - k - 1 = m - (k + 1) := by omega
      have hk2 : k + 2 - 1 = k + 1 := by omega
      rw [hmk, hk2]
      calc (m - k) * (m - (k + 1)) * (𝒲        (GraphFlow (completeEdges m)) * 𝒪          m k * 𝒪          m (k + 1))
          = 𝒲        (GraphFlow (completeEdges m)) * ((m - k) * 𝒪          m k) * ((m - (k + 1)) * 𝒪          m (k + 1)) := by ring
        _ = 𝒲        (GraphFlow (completeEdges m)) * ((k + 1) * 𝒪          m (k + 1)) * ((k + 2) * 𝒪          m (k + 2)) := by rw [← hid1, ← hid2]
        _ = (k + 2) * (k + 1) * (𝒲        (GraphFlow (completeEdges m)) * 𝒪          m (k + 1) * 𝒪          m (k + 2)) := by ring
    have hpos : 0 < 2 * 𝒪          (k + 2) 2 := by
      rw [two_mul_choose_two]; exact Nat.mul_pos (by omega) (by omega)
    exact 𝓌                         hpos hmul

private lemma row_sum_eq_catalan_mul (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ 𝓔            m, 𝒲        (TwoExitFlow m k) =
      catalanNum m * 𝒲        (GraphFlow (completeEdges m)) := by
  apply 𝓌                         (show 0 < m by omega)
  rw [𝓿             ]
  have hterm : ∀ k ∈ 𝓔            m,
      m * 𝒲        (TwoExitFlow m k) =
      𝒲        (GraphFlow (completeEdges m)) * (𝒪          m k * 𝒪          m (m - 1 - k)) := by
    intro k hk
    have hkm : k < m := 𝓫.mp                hk
    rw [narayana_formula m k hm (by omega), mul_assoc]
    congr 2
    have hsym : 𝒪          m (k + 1) = 𝒪          m (m - (k + 1)) := (𝔀               (by omega)).symm
    rw [hsym, show m - (k + 1) = m - 1 - k by omega]
  rw [𝒦                rfl hterm, ← 𝓿             ]
  have hvand : ∑ k ∈ 𝓔            m, 𝒪          m k * 𝒪          m (m - 1 - k) = 𝒪          (2 * m) (m - 1) := by
    rw [show 2 * m = m + m by omega, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => 𝒪          m a * 𝒪          m b) (m - 1)]
    rw [show (m - 1).succ = m by omega]
  rw [hvand]
  have hcat_mul : m * catalanNum m = 𝒪          (2 * m) (m - 1) := by
    have h1 : (m + 1) * 𝒪          (2 * m) (m - 1) = m * 𝒪          (2 * m) m := by
      have h2 := 𝓠                        (2 * m) (m - 1)
      have hsub1 : m - 1 + 1 = m := by omega
      have hsub2 : 2 * m - (m - 1) = m + 1 := by omega
      rw [hsub1, hsub2] at h2; linarith
    have hdvd : (m + 1) ∣ 𝒪          (2 * m) m := by
      have hcop : Nat.Coprime (m + 1) m := by simp
      exact hcop.dvd_of_dvd_mul_left ⟨𝒪          (2 * m) (m - 1), h1.symm⟩
    have hdiv : (m + 1) * catalanNum m = 𝒪          (2 * m) m := by
      unfold catalanNum; exact 𝓻                   hdvd
    apply 𝓌                         (show 0 < m + 1 by omega)
    calc (m + 1) * (m * catalanNum m) = m * ((m + 1) * catalanNum m) := by ring
      _ = m * 𝒪          (2 * m) m := by rw [hdiv]
      _ = (m + 1) * 𝒪          (2 * m) (m - 1) := h1.symm
  calc 𝒲        (GraphFlow (completeEdges m)) * 𝒪          (2 * m) (m - 1)
      = 𝒲        (GraphFlow (completeEdges m)) * (m * catalanNum m) := by rw [hcat_mul]
    _ = m * (catalanNum m * 𝒲        (GraphFlow (completeEdges m))) := by ring

/-- Lemma 4.1 (`lem:deletion`): Vertex-deletion bijection `A_{m+1,m} ≃ Σ k : Fin m, A_{m,k}`. -/
private def deletionEquiv (m : ℕ) (hm : 1 ≤ m) :
    TwoExitFlow (m + 1) m ≃ (k : Fin m) × TwoExitFlow m k.val := by
  have hzero_inact : ∀ (n k : ℕ) (hn : 1 ≤ n) (F : TwoExitFlow n k),
      F.val.2.1 ⟨0, hn⟩ = 0 ∧ F.val.2.2 ⟨0, hn⟩ = 0 ∧
      ∀ e : DirEdge n, e.val.1 = ⟨0, hn⟩ → F.val.1 e = 0 := by
    intro n k hn F
    have hF0 := F.prop.1 ⟨0, hn⟩
    have hnoin : (𝒜.filter           fun e : DirEdge n => e.val.2 = ⟨0, hn⟩) = ∅ := by
      ext e; simp only [𝒞                , 𝒢              , true_and, 𝓂                  , iff_false]
      intro h; have := e.prop; rw [h] at this; exact 𝓯               _ this
    rw [hnoin, 𝓛               ] at hF0
    dsimp only at hF0
    have hsum0 : ∑ e ∈ 𝒜.filter           (fun e : DirEdge n => e.val.1 = ⟨0, hn⟩), F.val.1 e = 0 := by omega
    refine ⟨by omega, by omega, fun e he => ?_⟩
    have hmem : e ∈ 𝒜.filter           (fun e : DirEdge n => e.val.1 = ⟨0, hn⟩) :=
      𝒞.mpr                 ⟨𝒢               _, he⟩
    have hle := 𝒿                    (f := F.val.1) (fun _ _ => 𝓊           _) hmem
    omega
  have hsucc_pos : ∀ (F : TwoExitFlow (m + 1) m) (i : Fin m), 0 < F.val.2.2 i.succ := by
    intro F i
    have h0 := (hzero_inact (m + 1) m (by omega) F).2.1
    have hsub : (𝒜.filter           fun v : Fin (m + 1) => 0 < F.val.2.2 v) ⊆ 𝒜.erase           (0 : Fin (m + 1)) := by
      intro v hv
      refine 𝒽.mpr                ⟨?_, 𝒢               _⟩
      intro h; rw [h] at hv
      have := (𝒞.mp                 hv).2; exact absurd this (by rw [show (0 : Fin (m + 1)) = ⟨0, by omega⟩ from rfl, h0]; omega)
    have hcard_er : (𝒜.erase           (0 : Fin (m + 1))).card = m := by
      rw [𝓎                        (𝒢               _), 𝓢              ]; omega
    have heq := 𝔏                              hsub (by rw [F.prop.2, hcard_er])
    have hi_mem : i.succ ∈ 𝒜.erase           (0 : Fin (m + 1)) :=
      𝒽.mpr                ⟨Fin.succ_ne_zero i, 𝒢               _⟩
    rw [← heq] at hi_mem
    exact (𝒞.mp                 hi_mem).2
  let liftEdge : DirEdge m → DirEdge (m + 1) := fun e => ⟨(e.val.1.succ, e.val.2.succ), Fin.succ_lt_succ_iff.mpr e.prop⟩
  have hsum_out_succ : ∀ (f : DirEdge (m + 1) → ℕ) (i : Fin m),
      (∑ e ∈ 𝒜.filter           (fun e : DirEdge (m + 1) => e.val.1 = i.succ), f e) =
      ∑ e ∈ 𝒜.filter           (fun e : DirEdge m => e.val.1 = i), f (liftEdge e) := fun f i => by
    symm
    refine 𝓖              (fun e _ => liftEdge e) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro e he; exact 𝒞.mpr                 ⟨𝒢               _, congrArg Fin.succ (𝒞.mp                 he).2⟩
    · intro a _ b _ h
      exact Subtype.ext (Prod.ext (Fin.succ_injective _ (congrArg (fun x : DirEdge (m + 1) => x.val.1) h))
        (Fin.succ_injective _ (congrArg (fun x : DirEdge (m + 1) => x.val.2) h)))
    · intro e he
      have h1 := (𝒞.mp                 he).2
      have h2pos : 0 < e.val.2.val := by have : i.succ.val < e.val.2.val := h1 ▸ e.prop; omega
      let j : Fin m := ⟨e.val.2.val - 1, by omega⟩
      have hj : j.succ = e.val.2 := Fin.ext (by dsimp [j]; omega)
      have hij : i < j := Fin.succ_lt_succ_iff.mp (by rw [← h1, hj]; exact e.prop)
      refine ⟨⟨(i, j), hij⟩, 𝒞.mpr                 ⟨𝒢               _, rfl⟩, Subtype.ext (Prod.ext h1.symm hj)⟩
  have hsum_in_succ : ∀ (f : DirEdge (m + 1) → ℕ) (hf0 : ∀ e : DirEdge (m + 1), e.val.1 = 0 → f e = 0) (i : Fin m),
      (∑ e ∈ 𝒜.filter           (fun e : DirEdge (m + 1) => e.val.2 = i.succ), f e) =
      ∑ e ∈ 𝒜.filter           (fun e : DirEdge m => e.val.2 = i), f (liftEdge e) := fun f hf0 i => by
    let e0 : DirEdge (m + 1) := ⟨(0, i.succ), Fin.succ_pos i⟩
    have he0_mem : e0 ∈ 𝒜.filter           (fun e : DirEdge (m + 1) => e.val.2 = i.succ) :=
      𝒞.mpr                 ⟨𝒢               _, rfl⟩
    rw [← 𝒵                    _ _ he0_mem, hf0 e0 rfl, zero_add]
    symm
    refine 𝓖              (fun e _ => liftEdge e) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro e he
      refine 𝒽.mpr                ⟨?_, 𝒞.mpr                 ⟨𝒢               _, congrArg Fin.succ (𝒞.mp                 he).2⟩⟩
      intro h; exact Fin.succ_ne_zero e.val.1 (congrArg (fun x : DirEdge (m + 1) => x.val.1) h)
    · intro a _ b _ h
      exact Subtype.ext (Prod.ext (Fin.succ_injective _ (congrArg (fun x : DirEdge (m + 1) => x.val.1) h))
        (Fin.succ_injective _ (congrArg (fun x : DirEdge (m + 1) => x.val.2) h)))
    · intro e he
      have hne0 : e ≠ e0 := (𝒽.mp                he).1
      have h2 := (𝒞.mp                 (𝒽.mp                he).2).2
      have h1ne0 : e.val.1 ≠ 0 := fun h => hne0 (Subtype.ext (Prod.ext h h2))
      have h1pos : 0 < e.val.1.val := 𝓩                  (fun h => h1ne0 (Fin.ext h))
      let h : Fin m := ⟨e.val.1.val - 1, by have := e.val.1.isLt; have := e.prop; omega⟩
      have hh : h.succ = e.val.1 := Fin.ext (by dsimp [h]; omega)
      have hhi : h < i := Fin.succ_lt_succ_iff.mp (by rw [hh, ← h2]; exact e.prop)
      refine ⟨⟨(h, i), hhi⟩, 𝒞.mpr                 ⟨𝒢               _, rfl⟩, Subtype.ext (Prod.ext hh h2.symm)⟩
  refine
    { toFun := fun F =>
        let f' : DirEdge m → ℕ := fun e => F.val.1 (liftEdge e)
        let b' : Fin m → ℕ := fun i => F.val.2.1 i.succ
        let r' : Fin m → ℕ := fun i => F.val.2.2 i.succ - 1
        have hcons : ∀ i : Fin m,
            b' i + r' i + ∑ e ∈ 𝒜.filter           (fun e : DirEdge m => e.val.1 = i), f' e =
            i.val + ∑ e ∈ 𝒜.filter           (fun e : DirEdge m => e.val.2 = i), f' e := fun i => by
          have hF := F.prop.1 i.succ
          have hf0 := (hzero_inact (m + 1) m (by omega) F).2.2
          rw [hsum_out_succ, hsum_in_succ _ hf0] at hF
          have hpos := hsucc_pos F i
          simp only [Fin.val_succ] at hF
          dsimp only [b', r', f']; omega
        have hklt : (𝒜.filter           fun i : Fin m => 0 < r' i).card < m := by
          have h0inact : (⟨0, hm⟩ : Fin m) ∉ 𝒜.filter           (fun i : Fin m => 0 < r' i) := by
            have hF0 := hcons ⟨0, hm⟩
            have hnoin : (𝒜.filter           fun e : DirEdge m => e.val.2 = ⟨0, hm⟩) = ∅ := by
              ext e; simp only [𝒞                , 𝒢              , true_and, 𝓂                  , iff_false]
              intro h; have := e.prop; rw [h] at this; exact 𝓯               _ this
            rw [hnoin, 𝓛               ] at hF0; dsimp only at hF0
            simp only [𝒞                , 𝒢              , true_and]; omega
          calc (𝒜.filter           fun i : Fin m => 0 < r' i).card
              < (𝒜           : Finset (Fin m)).card :=
                𝔑                   (𝔉.mpr                       fun h => by rw [h] at h0inact; exact h0inact (𝒢               _))
            _ = m := 𝓢               m
        ⟨⟨(𝒜.filter           fun i : Fin m => 0 < r' i).card, hklt⟩,
         ⟨(f', b', r'), hcons, rfl⟩⟩
      invFun := fun ⟨k, F'⟩ =>
        let f : DirEdge (m + 1) → ℕ := fun e =>
          if h : e.val.1.val = 0 then 0
          else F'.val.1 ⟨(⟨e.val.1.val - 1, by have := e.prop; omega⟩,
                          ⟨e.val.2.val - 1, by have := e.val.2.isLt; omega⟩), by
            show e.val.1.val - 1 < e.val.2.val - 1; have : e.val.1.val < e.val.2.val := e.prop; omega⟩
        let b : Fin (m + 1) → ℕ := Fin.cases 0 F'.val.2.1
        let r : Fin (m + 1) → ℕ := Fin.cases 0 (fun i => F'.val.2.2 i + 1)
        have hf0 : ∀ e : DirEdge (m + 1), e.val.1 = 0 → f e = 0 := fun e he => by
          simp [f, he]
        have hflift : ∀ e : DirEdge m, f (liftEdge e) = F'.val.1 e := fun e => by
          simp only [f, liftEdge, Fin.val_succ, 𝓼                  , one_ne_zero, and_false, ↓reduceDIte,
            𝓘                 , Fin.eta]
        have hcons : ∀ v : Fin (m + 1),
            b v + r v + ∑ e ∈ 𝒜.filter           (fun e : DirEdge (m + 1) => e.val.1 = v), f e =
            v.val + ∑ e ∈ 𝒜.filter           (fun e : DirEdge (m + 1) => e.val.2 = v), f e := fun v => by
          refine Fin.cases ?_ (fun i => ?_) v
          · have hnoin : (𝒜.filter           fun e : DirEdge (m + 1) => e.val.2 = 0) = ∅ := by
              ext e; simp only [𝒞                , 𝒢              , true_and, 𝓂                  , iff_false]
              intro h; have := e.prop; rw [h] at this; exact 𝓯               _ this
            have hout0 : ∑ e ∈ 𝒜.filter           (fun e : DirEdge (m + 1) => e.val.1 = 0), f e = 0 :=
              𝓧                  fun e he => hf0 e (𝒞.mp                 he).2
            rw [hnoin, 𝓛               , hout0]; simp [b, r]
          · rw [hsum_out_succ, hsum_in_succ _ hf0]
            simp only [b, r, Fin.cases_succ, hflift, Fin.val_succ]
            have hF := F'.prop.1 i; omega
        have hact : (𝒜.filter           fun v : Fin (m + 1) => 0 < r v).card = m := by
          have heq : (𝒜.filter           fun v : Fin (m + 1) => 0 < r v) = 𝒜.erase           (0 : Fin (m + 1)) := by
            ext v; refine Fin.cases ?_ (fun i => ?_) v <;> simp [r]
          rw [heq, 𝓎                        (𝒢               _), 𝓢              ]; omega
        ⟨(f, b, r), hcons, hact⟩
      left_inv := fun F => by
        apply Subtype.ext; apply Prod.ext
        · funext e; dsimp only
          by_cases h0 : e.val.1.val = 0
          · rw [dif_pos h0]
            exact ((hzero_inact (m + 1) m (by omega) F).2.2 e (Fin.ext h0)).symm
          · rw [dif_neg h0]
            exact congrArg F.val.1 (Subtype.ext (Prod.ext
              (Fin.ext (by dsimp [liftEdge]; omega))
              (Fin.ext (by dsimp [liftEdge]; have : e.val.1.val < e.val.2.val := e.prop; omega))))
        · apply Prod.ext
          · funext v; refine Fin.cases ?_ (fun i => ?_) v
            · exact ((hzero_inact (m + 1) m (by omega) F).1).symm
            · rfl
          · funext v; refine Fin.cases ?_ (fun i => ?_) v
            · exact ((hzero_inact (m + 1) m (by omega) F).2.1).symm
            · dsimp only [Fin.cases_succ]; have := hsucc_pos F i; omega
      right_inv := fun ⟨k, F'⟩ => by
        dsimp only
        have hsigma : ∀ {k₁ k₂ : Fin m} {a : TwoExitFlow m k₁.val} {b : TwoExitFlow m k₂.val},
            k₁ = k₂ → a.val = b.val → (⟨k₁, a⟩ : Σ k : Fin m, TwoExitFlow m k.val) = ⟨k₂, b⟩ := by
          rintro k₁ _ a b rfl hab; exact congrArg (Sigma.mk k₁) (Subtype.ext hab)
        refine hsigma ?_ ?_
        · apply Fin.ext; dsimp only [Fin.cases_succ]
          refine Eq.trans ?_ F'.prop.2
          congr 1
        · apply Prod.ext
          · funext e
            simp only [liftEdge, Fin.val_succ, 𝓼                  , one_ne_zero, and_false, ↓reduceDIte,
              𝓘                 , Fin.eta]
          · apply Prod.ext rfl; funext i; simp }

private lemma completeFlow_card_eq_catalan_prod (m : ℕ) (hm : 1 ≤ m) :
    𝒲        (GraphFlow (completeEdges m)) = ∏ j ∈ 𝔘          1 m, catalanNum j := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [𝔗              , 𝔊                ]
      have hemp : completeEdges 1 = [] := by decide
      rw [hemp]
      let htree : RedTree 1 ([] : List (DirEdge 1)) := RedTree.leaf [] (fun _ h => by cases h)
      exact (redTree_leaves_eq_card htree).symm
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hih := ih hm1
      -- `u_{m+2} = a_{m+2, m+1} = ∑_{k=0}^m a_{m+1, k} = C_{m+1} * u_{m+1}`!
      have htop : 𝒲        (TwoExitFlow (m + 2) (m + 1)) = 𝒲        (GraphFlow (completeEdges (m + 2))) := by
        have hnar := narayana_formula (m + 2) (m + 1) (by omega) (by omega)
        have hch : 𝒪          (m + 2) (m + 1) = m + 2 := by
          rw [← 𝔀               (by omega : m + 1 ≤ m + 2), show m + 2 - (m + 1) = 1 by omega, 𝓦                   ]
        rw [Nat.choose_self, mul_one, hch] at hnar
        apply 𝓌                         (show 0 < m + 2 by omega)
        linarith
      have hdel : 𝒲        (TwoExitFlow (m + 2) (m + 1)) =
          ∑ k ∈ 𝓔            (m + 1), 𝒲        (TwoExitFlow (m + 1) k) := by
        let _ := twoExitFlow_finite (m + 2) (m + 1)
        let _ : Fintype (TwoExitFlow (m + 2) (m + 1)) := 𝒾                _
        let _ : ∀ k : Fin (m + 1), Fintype (TwoExitFlow (m + 1) k.val) := fun k =>
          @𝒾                _ (twoExitFlow_finite (m + 1) k.val)
        rw [𝒴                       , 𝒸                  (deletionEquiv (m + 1) hm1), 𝒷                 ]
        rw [← Fin.sum_univ_eq_sum_range (fun k => 𝒲        (TwoExitFlow (m + 1) k))]
        refine 𝒦                rfl fun k _ => ?_
        exact (𝒴                       ).symm
      rw [← htop, hdel, row_sum_eq_catalan_mul (m + 1) hm1, hih,
          𝔍                        (by omega : 1 ≤ m + 1), mul_comm]

theorem main_proof : type_of% @OMA.S_arxiv_2610_19119.main := by
  refine ⟨fun m G => ⟨graphFlow_finite G, redTree_exists G, fun T => redTree_leaves_eq_card T⟩,
    fun m k hk1 hkm => ⟨marked_pair_bijection m k hk1 hkm, morales_shi_recurrence m k hk1 hkm⟩,
    fun m k hm hkm => narayana_formula m k hm hkm,
    fun m hm => ⟨deletionEquiv m hm⟩,
    fun m hm => ⟨completeFlow_card_eq_catalan_prod m hm, fun T =>
      (redTree_leaves_eq_card T).trans (completeFlow_card_eq_catalan_prod m hm)⟩⟩

end OMA.P_arxiv_2610_19119

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_19119.main :=
  OMA.P_arxiv_2610_19119.main_proof

