import OMAStatements.S_oeis_a267502
open Bool renaming and_eq_true → 𝓍,or_eq_true → 𝓼,not_true → 𝖈,not_eq_true' → 𝖉,false_eq_true → 𝖊
open Finset renaming mem_filter → 𝒞,mem_singleton → 𝒦,mem_insert → 𝒬,mem_erase → 𝒯,filter_eq_empty_iff → 𝒲,card_erase_of_mem → 𝒳,card_pos → 𝒴,filter_subset → 𝒵,card_le_card → 𝒷,mem_sdiff → 𝒸,card_eq_zero → 𝒻,sum_congr → 𝒾,mem_range → 𝒿,sum_le_sum → 𝓀,disjoint_left → 𝓂,card_sdiff_of_subset → 𝓃,sum_add_distrib → 𝓅,mem_singleton_self → 𝓇,add_sum_erase → 𝓊,mem_val → 𝓎,eq_of_subset_of_card_le → 𝓏,card_eq_one → 𝓐,sum_le_sum_of_subset → 𝓔,Ico → 𝓖,card_filter_add_card_filter_not → 𝓘,range → 𝓚,nodup → 𝓛,mem_Ico → 𝓜,filter_val → 𝓠,card_range → 𝓢,mem_union → 𝓣,single_le_sum → 𝓦,filter_insert → 𝓧,card_insert_of_notMem → 𝓬,insert_val_of_notMem → 𝓭,sum_sdiff → 𝓵,mem_image → 𝓶,card_def → 𝓹,sum_singleton → 𝓾,filter_filter → 𝓿,card_filter → 𝔄,sum_insert → 𝔈,sum_const → 𝔍,mem_sort → 𝔑,mem_powersetCard → 𝔔,induction_on → 𝔚,sum_ite_eq' → 𝔜,sum_eq_zero → 𝔞,one_lt_card → 𝔟,card_empty → 𝔢,mem_inter → 𝔧,mem_coe → 𝔬,univ → 𝕔,sum_filter_add_sum_filter_not → 𝕕,sum_filter → 𝕖,singleton_val → 𝕗,sdiff_subset → 𝕘,notMem_empty → 𝕙,mul_sum → 𝕚,mem_univ → 𝕛,mem_union_right → 𝕜,mem_union_left → 𝕝,mem_product → 𝕞,inter_subset_right → 𝕟,inter_comm → 𝕠,image_val_of_injOn → 𝕡,finite_toSet → 𝕢,filter_union → 𝕣,filter_singleton → 𝕤,disjoint_sdiff → 𝕥,disjoint_of_subset_right → 𝕦,disjoint_of_subset_left → 𝕧,disjUnion_val → 𝕨,disjUnion_eq_union → 𝕩,coe_univ → 𝕪,coe_product → 𝕫,card_union_of_disjoint → 𝕬,card_sdiff_add_card_inter → 𝕭,card_product → 𝕮,card_powersetCard → 𝕯,card_image_of_injOn → 𝕰,card_fin → 𝕱,card → 𝕲
open Finset.Subset renaming antisymm → 𝔏
open Function renaming comp_apply → 𝓫,iterate_zero → 𝓷,iterate_succ → 𝓸,IsPeriodicPt → 𝔓,IsFixedPt → 𝔙,Injective → 𝕓
open List renaming pairwise_cons → 𝒹,mem_dedup → 𝓆,mem_reverse → 𝓈,length_cons → 𝓉,mem_toFinset → 𝓋,count_eq_zero_of_not_mem → 𝓑,range → 𝓒,nodup_dedup → 𝓥,sum_cons → 𝓨,mem_cons → 𝓩,mem_range → 𝔁,count_singleton → 𝔂,le_sum_of_mem → 𝔇,mem_map → 𝔊,all_eq_true → 𝔐,count_eq_one_of_mem → 𝔖,map → 𝔛,map_congr_left → 𝔡,mem_singleton → 𝔣,length_append → 𝔤,dedup_sublist → 𝔥,count_pos_iff → 𝔦,flatMap_cons → 𝔩,count_append → 𝔪,mem_flatMap → 𝔫,nodup_cons → 𝔮,mem_append → 𝔯,length_map → 𝔰,map_cons → 𝔲,toFinset_cons → 𝕳,toFinset_card_of_nodup → 𝕴,sum_append → 𝕵,reverse → 𝕶,length_reverse → 𝕷,length_pos_of_ne_nil → 𝕸,length_flatMap → 𝕹,headD_cons → 𝕺,head?_reverse → 𝕻,getLast_cons → 𝕼,getLast?_eq_some_getLast → 𝕽,filter_cons → 𝕾,filterMap_cons → 𝕿,exists_mem_of_ne_nil → 𝖀,count_reverse → 𝖁,count_nil → 𝖂,count_le_length → 𝖃,count_cons_self → 𝖄,count_cons_of_ne → 𝖅,count_cons → 𝖆,cons_append → 𝖇
open List.Perm renaming cons → 𝔎,swap → 𝔸,refl → 𝔹
open Multiset renaming mem_toFinset → 𝒜,count_ne_zero → 𝒢,toFinset_sum_count_eq → 𝒥,count_eq_zero → 𝒩,mem_coe → 𝒱,count_add → 𝒽,count_eq_one_of_mem → 𝓁,coe_count → 𝓌,mem_map → 𝓗,coe_card → 𝓙,coe_eq_coe → 𝓪,count_cons_of_ne → 𝓮,map_cons → 𝓰,count_cons_self → 𝓱,mem_add → 𝓲,map_coe → 𝓳,count → 𝓺,card → 𝔀,card_map → 𝔃,sum_coe → 𝔅,exists_mem_of_ne_zero → 𝔉,map_congr → 𝔘,zero_add → 𝔾,toFinset → 𝕀,nodup_iff_count_le_one → 𝕁,map_singleton → 𝕂,map_map → 𝕃,map_add → 𝕄,induction_on → 𝕆,filter_cons → 𝕊,filter_coe → 𝕌,count_le_card → 𝕍,coe_add → 𝕎,card_singleton → 𝕏,card_coe → 𝕐,card_add → 𝕒
open Nat renaming digits → 𝒪,pos_of_ne_zero → 𝒰,digits_of_lt → 𝒶,digits_ne_nil_iff_ne_zero → 𝓓,add_zero → 𝓯,zero_le → 𝓴,zero_add → 𝓻,digits_def' → 𝓽,div_pos → 𝔒,strong_induction_on → 𝔗,mod_eq_sub_mod → 𝔨,mod_eq_of_lt → 𝔭,div_lt_self → 𝔱,mul_comm → 𝔳,card_Ico → 𝔴,add_comm → 𝔵


namespace OMA.Proof_oeis_a267502

open OMA.S_oeis_a267502

/-! ## Basic digit and encode properties -/

private lemma digits_length_pos {b n : ℕ} (_hb : 1 < b) (hn : 0 < n) :
    1 ≤ (𝒪          b n).length := by
  have hne : 𝒪          b n ≠ [] := 𝓓.mpr                             (by omega)
  exact 𝕸                         hne

private lemma digits_two_digits {b n : ℕ} (hb : 1 < b) (hlo : b ≤ n) (hhi : n < b * b) :
    𝒪          b n = [n % b, n / b] := by
  rw [𝓽               hb (by omega)]
  have hq0 : n / b ≠ 0 := by
    have := 𝔒           hlo (by omega : 0 < b)
    omega
  have hqb : n / b < b := Nat.div_lt_of_lt_mul hhi
  rw [𝒶                b (n / b) hq0 hqb]

private lemma digits_pow_le {b n : ℕ} (hb : 1 < b) (hn : 0 < n) :
    b ^ ((𝒪          b n).length - 1) ≤ n := by
  induction n using 𝔗                       with
  | h n ih =>
    by_cases hlt : n < b
    · rw [𝒶                b n (by omega) hlt]
      exact Nat.succ_le_of_lt hn
    · have hge : b ≤ n := by omega
      have hdiv_pos : 0 < n / b := 𝔒           hge (by omega)
      have hdiv_lt : n / b < n := 𝔱               hn hb
      have ih_div := ih (n / b) hdiv_lt hdiv_pos
      rw [𝓽               hb hn]
      simp only [𝓉               , Nat.add_sub_cancel]
      have hpos : 1 ≤ (𝒪          b (n / b)).length := digits_length_pos hb hdiv_pos
      calc b ^ (𝒪          b (n / b)).length
          = b ^ ((𝒪          b (n / b)).length - 1 + 1) := by congr 1; omega
        _ = b ^ ((𝒪          b (n / b)).length - 1) * b := by rw [pow_succ]
        _ ≤ (n / b) * b := Nat.mul_le_mul_right b ih_div
        _ = b * (n / b) := 𝔳            _ _
        _ ≤ n := Nat.mul_div_le n b

private lemma b_mul_le_pow {b m : ℕ} (hb : 5 ≤ b) (hm : 1 ≤ m) : b * m ≤ b ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have ih' := ih (by omega)
      calc b * (m + 1) = b * m + b := by ring
        _ ≤ b ^ m + b := by omega
        _ ≤ b ^ m + b ^ m := by
          have : b ≤ b ^ m := by
            calc b = b ^ 1 := (pow_one b).symm
              _ ≤ b ^ m := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        _ ≤ b ^ m * b := by
          calc b ^ m + b ^ m = b ^ m * 2 := by ring
            _ ≤ b ^ m * b := Nat.mul_le_mul_left _ (by omega)
        _ = b ^ (m + 1) := (pow_succ b m).symm

private lemma b_mul_block_len_le {b c : ℕ} (hb : 5 ≤ b) (hc : 1 ≤ c) :
    b * ((𝒪          b c).length + 1) ≤ 2 * b + c := by
  have hb1 : 1 < b := by omega
  by_cases hlt : c < b
  · rw [𝒶                b c (by omega) hlt]
    simp; omega
  · have hge : b ≤ c := by omega
    have hlen : 2 ≤ (𝒪          b c).length := by
      rw [𝓽               hb1 (by omega)]
      have hpos : 1 ≤ (𝒪          b (c / b)).length :=
        digits_length_pos hb1 (𝔒           hge (by omega))
      simp; omega
    have hpow := digits_pow_le hb1 (by omega : 0 < c)
    have hbm := b_mul_le_pow hb (by omega : 1 ≤ (𝒪          b c).length - 1)
    calc b * ((𝒪          b c).length + 1)
        = 2 * b + b * ((𝒪          b c).length - 1) := by
          have : (𝒪          b c).length + 1 = 2 + ((𝒪          b c).length - 1) := by omega
          rw [this, Nat.mul_add]
          ring
      _ ≤ 2 * b + b ^ ((𝒪          b c).length - 1) := by omega
      _ ≤ 2 * b + c := by omega

private lemma mem_encode_iff {b : ℕ} {s : Multiset ℕ} {v : ℕ} :
    v ∈ encode b s ↔ ∃ d ∈ s.toFinset, v ∈ (𝒪          b (s.count d)).reverse ∨ v = d := by
  simp only [encode, 𝔫               , 𝔑              , 𝔯              , 𝔣                 ]

private lemma encode_mem_lt {b : ℕ} (hb : 1 < b) {s : Multiset ℕ} (hs : ∀ d ∈ s, d < b) :
    ∀ v ∈ encode b s, v < b := by
  intro v hv
  rw [mem_encode_iff] at hv
  rcases hv with ⟨d, hd, hv | rfl⟩
  · rw [𝓈               ] at hv
    exact Nat.digits_lt_base hb hv
  · exact hs v (𝒜.mp                     hd)

private lemma encode_eq_nil_iff {b : ℕ} {s : Multiset ℕ} : encode b s = [] ↔ s = 0 := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨d, hd⟩ := 𝔉                              hne
    have hmem : d ∈ encode b s := by
      rw [mem_encode_iff]
      exact ⟨d, 𝒜.mpr                     hd, Or.inr rfl⟩
    rw [h] at hmem
    simp at hmem
  · rintro rfl
    simp [encode]

private lemma subset_encode_toFinset {b : ℕ} {s : Multiset ℕ} :
    s.toFinset ⊆ ((encode b s : Multiset ℕ)).toFinset := by
  intro d hd
  rw [𝒜                    , 𝒱               , mem_encode_iff]
  exact ⟨d, hd, Or.inr rfl⟩

private lemma encode_length_eq_sum {b : ℕ} {s : Multiset ℕ} :
    (encode b s).length = ∑ d ∈ s.toFinset, ((𝒪          b (s.count d)).length + 1) := by
  dsimp [encode]
  rw [𝕹                  ]
  have hlen : (𝔛        (fun x => ((𝒪          b (s.count x)).reverse ++ [x]).length)
      (s.toFinset.sort (· ≤ ·))) =
      𝔛        (fun x => (𝒪          b (s.count x)).length + 1) (s.toFinset.sort (· ≤ ·)) := by
    refine 𝔡                   fun x _ => ?_
    simp [𝔤                 , 𝕷                  ]
  rw [hlen, ← 𝔅               , ← 𝓳               , s.toFinset.sort_eq (· ≤ ·)]
  rfl

private lemma list_count_flatMap_eq {α : Type*} (l : List α) (f : α → List ℕ) (x : ℕ) :
    (l.flatMap f).count x = (l.map (fun d => (f d).count x)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [𝔩                , 𝔪                , ih]

private lemma encode_count_eq_sum {b : ℕ} {s : Multiset ℕ} (x : ℕ) :
    ((encode b s : Multiset ℕ)).count x =
      ∑ d ∈ s.toFinset, ((𝒪          b (s.count d)).count x + (if d = x then 1 else 0)) := by
  rw [𝓌                 ]
  dsimp [encode]
  rw [list_count_flatMap_eq]
  have hmap : ∀ d, ((𝒪          b (s.count d)).reverse ++ [d]).count x =
      (𝒪          b (s.count d)).count x + (if d = x then 1 else 0) := by
    intro d
    rw [𝔪                , 𝖁                 ]
    congr 1
    simp only [𝔂                   , beq_iff_eq]
  have hml : (𝔛        (fun d => ((𝒪          b (s.count d)).reverse ++ [d]).count x)
      (s.toFinset.sort (· ≤ ·))) =
      𝔛        (fun d => (𝒪          b (s.count d)).count x + (if d = x then 1 else 0))
      (s.toFinset.sort (· ≤ ·)) :=
    𝔡                   fun d _ => hmap d
  rw [hml, ← 𝔅               , ← 𝓳               , s.toFinset.sort_eq (· ≤ ·)]
  rfl

private lemma encode_count_of_all_lt {b : ℕ} (_hb : 1 < b) {s : Multiset ℕ}
    (hlt : ∀ d ∈ s.toFinset, s.count d < b) (x : ℕ) :
    ((encode b s : Multiset ℕ)).count x =
      (if x ∈ s.toFinset then 1 else 0) + (s.toFinset.filter (fun d => s.count d = x)).card := by
  rw [encode_count_eq_sum, 𝓅                     ]
  have h1 : (∑ d ∈ s.toFinset, (𝒪          b (s.count d)).count x) =
      (s.toFinset.filter (fun d => s.count d = x)).card := by
    rw [𝔄                 ]
    refine 𝒾                rfl fun d hd => ?_
    have hcpos : s.count d ≠ 0 := 𝒢.mpr                      (𝒜.mp                     hd)
    rw [𝒶                b (s.count d) hcpos (hlt d hd)]
    simp [𝔂                   , beq_iff_eq]
  have h2 : (∑ d ∈ s.toFinset, (if d = x then 1 else 0)) = if x ∈ s.toFinset then 1 else 0 := by
    simp [𝔜                 ]
  rw [h1, h2, 𝔵           ]

private lemma encode_count_of_one_ge {b : ℕ} (hb : 1 < b) {s : Multiset ℕ} {y : ℕ}
    (hy : y ∈ s.toFinset) (hy_lo : b ≤ s.count y) (hy_hi : s.count y < 2 * b)
    (hlt : ∀ d ∈ s.toFinset, d ≠ y → s.count d < b) (x : ℕ) :
    ((encode b s : Multiset ℕ)).count x =
      (if x ∈ s.toFinset then 1 else 0) + (if x = 1 then 1 else 0) +
        (if x = s.count y - b then 1 else 0) +
        ((s.toFinset.erase y).filter (fun d => s.count d = x)).card := by
  rw [encode_count_eq_sum, 𝓅                     ]
  have h2 : (∑ d ∈ s.toFinset, (if d = x then 1 else 0)) = if x ∈ s.toFinset then 1 else 0 := by
    simp [𝔜                 ]
  rw [h2]
  have h1 : (∑ d ∈ s.toFinset, (𝒪          b (s.count d)).count x) =
      (if x = 1 then 1 else 0) + (if x = s.count y - b then 1 else 0) +
        ((s.toFinset.erase y).filter (fun d => s.count d = x)).card := by
    rw [← 𝓊                    s.toFinset _ hy]
    have hdig_y : 𝒪          b (s.count y) = [s.count y - b, 1] := by
      have hmul : s.count y < b * b := by nlinarith
      rw [digits_two_digits hb hy_lo hmul]
      have hmod : s.count y % b = s.count y - b := by
        rw [𝔨                  hy_lo, 𝔭                (by omega)]
      have hdiv : s.count y / b = 1 := by
        rw [Nat.div_eq_sub_div (by omega) hy_lo, Nat.div_eq_of_lt (by omega)]
      rw [hmod, hdiv]
    have hy_cnt : (𝒪          b (s.count y)).count x =
        (if x = 1 then 1 else 0) + (if x = s.count y - b then 1 else 0) := by
      rw [hdig_y]
      simp only [𝖆              , 𝖂             , beq_iff_eq]
      split_ifs <;> omega
    have hrest : (∑ d ∈ s.toFinset.erase y, (𝒪          b (s.count d)).count x) =
        ((s.toFinset.erase y).filter (fun d => s.count d = x)).card := by
      rw [𝔄                 ]
      refine 𝒾                rfl fun d hd => ?_
      have hd' := 𝒯.mp                hd
      have hcpos : s.count d ≠ 0 := 𝒢.mpr                      (𝒜.mp                     hd'.2)
      rw [𝒶                b (s.count d) hcpos (hlt d hd'.2 hd'.1)]
      simp [𝔂                   , beq_iff_eq]
    rw [hy_cnt, hrest]
  rw [h1]
  omega

/-! ## Cycle structure and bounding count sizes -/

private structure Cycle3 (b : ℕ) (w₀ w₁ w₂ : List ℕ) : Prop where
  hb : 5 ≤ b
  lt₀ : ∀ v ∈ w₀, v < b
  step01 : wordNext b w₀ = w₁
  step12 : wordNext b w₁ = w₂
  step20 : wordNext b w₂ = w₀
  ne01 : w₁ ≠ w₀

private lemma cycle3_rot {b : ℕ} {w₀ w₁ w₂ : List ℕ} (h : Cycle3 b w₀ w₁ w₂) :
    Cycle3 b w₁ w₂ w₀ := by
  refine ⟨h.hb, ?_, h.step12, h.step20, h.step01, ?_⟩
  · rw [← h.step01]
    exact encode_mem_lt (by have := h.hb; omega) h.lt₀
  · intro heq
    apply h.ne01
    have hw1 : wordNext b w₁ = w₁ := h.step12.trans heq
    have h0 : w₀ = w₁ := by rw [← h.step20, heq, hw1]
    exact h0.symm

private lemma cycle3_lt {b : ℕ} {w₀ w₁ w₂ : List ℕ} (h : Cycle3 b w₀ w₁ w₂) :
    (∀ v ∈ w₀, v < b) ∧ (∀ v ∈ w₁, v < b) ∧ (∀ v ∈ w₂, v < b) := by
  have h1 := (cycle3_rot h).lt₀
  have h2 := (cycle3_rot (cycle3_rot h)).lt₀
  exact ⟨h.lt₀, h1, h2⟩

private lemma cycle3_ne_nil {b : ℕ} {w₀ w₁ w₂ : List ℕ} (h : Cycle3 b w₀ w₁ w₂) :
    w₀ ≠ [] ∧ w₁ ≠ [] ∧ w₂ ≠ [] := by
  have hn0 : w₀ ≠ [] := by
    intro heq
    apply h.ne01
    rw [← h.step01, heq]
    simp [wordNext, encode]
  have hn1 : w₁ ≠ [] := by
    intro heq
    have := (cycle3_rot h).ne01
    apply this
    rw [← h.step12, heq]
    simp [wordNext, encode]
  have hn2 : w₂ ≠ [] := by
    intro heq
    have := (cycle3_rot (cycle3_rot h)).ne01
    apply this
    rw [← h.step20, heq]
    simp [wordNext, encode]
  exact ⟨hn0, hn1, hn2⟩

private lemma cycle3_toFinset_eq {b : ℕ} {w₀ w₁ w₂ : List ℕ} (h : Cycle3 b w₀ w₁ w₂) :
    (w₀ : Multiset ℕ).toFinset = (w₁ : Multiset ℕ).toFinset ∧
      (w₁ : Multiset ℕ).toFinset = (w₂ : Multiset ℕ).toFinset := by
  have h01 : (w₀ : Multiset ℕ).toFinset ⊆ (w₁ : Multiset ℕ).toFinset := by
    rw [← h.step01]
    exact subset_encode_toFinset
  have h12 : (w₁ : Multiset ℕ).toFinset ⊆ (w₂ : Multiset ℕ).toFinset := by
    rw [← h.step12]
    exact subset_encode_toFinset
  have h20 : (w₂ : Multiset ℕ).toFinset ⊆ (w₀ : Multiset ℕ).toFinset := by
    rw [← h.step20]
    exact subset_encode_toFinset
  exact ⟨𝔏                      h01 (h12.trans h20), 𝔏                      h12 (h20.trans h01)⟩

private lemma cycle3_supp_subset_range {b : ℕ} {w₀ w₁ w₂ : List ℕ} (h : Cycle3 b w₀ w₁ w₂) :
    (w₀ : Multiset ℕ).toFinset ⊆ 𝓚            b := by
  intro d hd
  rw [𝒿               ]
  rw [𝒜                    , 𝒱               ] at hd
  exact h.lt₀ d hd

private lemma cycle3_length_le {b : ℕ} {w₀ w₁ w₂ : List ℕ} (h : Cycle3 b w₀ w₁ w₂) :
    w₀.length ≤ 2 * b + 2 ∧ w₁.length ≤ 2 * b + 2 ∧ w₂.length ≤ 2 * b + 2 := by
  have hb := h.hb
  have step_bound : ∀ u v : List ℕ, (∀ x ∈ u, x < b) → wordNext b u = v →
      b * v.length ≤ 2 * b * b + u.length := by
    intro u v hu huv
    rw [← huv, wordNext, encode_length_eq_sum, 𝕚             ]
    let su : Multiset ℕ := u
    have hsu_sub : su.toFinset ⊆ 𝓚            b := by
      intro d hd
      rw [𝒿               ]
      exact hu d (𝒱.mp                (𝒜.mp                     hd))
    calc ∑ d ∈ su.toFinset, b * ((𝒪          b (su.count d)).length + 1)
        ≤ ∑ d ∈ su.toFinset, (2 * b + su.count d) := by
          refine 𝓀                 fun d hd => ?_
          have hcd : 1 ≤ su.count d :=
            𝒰                  (𝒢.mpr                      (𝒜.mp                     hd))
          exact b_mul_block_len_le hb hcd
      _ = ∑ _ ∈ su.toFinset, 2 * b + ∑ d ∈ su.toFinset, su.count d := 𝓅                     
      _ = su.toFinset.card * (2 * b) + su.card := by
          congr 1
          · simp
          · rw [𝒥                             ]
      _ ≤ b * (2 * b) + u.length := by
          have hcard : su.toFinset.card ≤ b := by
            calc su.toFinset.card ≤ (𝓚            b).card := 𝒷                   hsu_sub
              _ = b := 𝓢                 b
          have huc : su.card = u.length := 𝓙                 u
          rw [huc]
          nlinarith
      _ = 2 * b * b + u.length := by ring
  have hlt := cycle3_lt h
  have b01 := step_bound w₀ w₁ hlt.1 h.step01
  have b12 := step_bound w₁ w₂ hlt.2.1 h.step12
  have b20 := step_bound w₂ w₀ hlt.2.2 h.step20
  let L := max w₀.length (max w₁.length w₂.length)
  have hL0 : w₀.length ≤ L := le_max_left _ _
  have hL1 : w₁.length ≤ L := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL2 : w₂.length ≤ L := le_trans (le_max_right _ _) (le_max_right _ _)
  have hL_le : b * L ≤ 2 * b * b + L := by
    rcases le_total w₀.length (max w₁.length w₂.length) with hm | hm
    · rcases le_total w₁.length w₂.length with hm2 | hm2
      · have : L = w₂.length := by simp [L, max_eq_right hm, max_eq_right hm2]
        rw [this]; omega
      · have : L = w₁.length := by simp [L, max_eq_right hm, max_eq_left hm2]
        rw [this]; omega
    · have : L = w₀.length := by simp [L, max_eq_left hm]
      rw [this]; omega
  have hL_final : L ≤ 2 * b + 2 := by
    have hmul : (b - 1) * L ≤ 2 * b * b := by
      have : (b - 1) * L + L = b * L := by
        calc (b - 1) * L + L = (b - 1) * L + 1 * L := by omega
          _ = (b - 1 + 1) * L := by rw [← Nat.add_mul]
          _ = b * L := by congr 1; omega
      omega
    have hlt_mul : (b - 1) * L < (b - 1) * (2 * b + 3) := by
      have hcalc : (b - 1) * (2 * b + 3) = 2 * b * b + (b - 3) := by
        zify [show 1 ≤ b by omega, show 3 ≤ b by omega]
        ring
      omega
    have hlt' : L < 2 * b + 3 := Nat.lt_of_mul_lt_mul_left hlt_mul
    omega
  exact ⟨hL0.trans hL_final, hL1.trans hL_final, hL2.trans hL_final⟩

private def kCount (b : ℕ) (s : Multiset ℕ) : ℕ :=
  (s.toFinset.filter (fun d => b ≤ s.count d)).card

private lemma encode_length_eq_two_mul_add_k {b : ℕ} (hb : 5 ≤ b) {s : Multiset ℕ}
    (hlt : ∀ d ∈ s.toFinset, s.count d < b * b) :
    (encode b s).length = 2 * s.toFinset.card + kCount b s := by
  have hb1 : 1 < b := by omega
  rw [encode_length_eq_sum]
  have hterm : ∀ d ∈ s.toFinset, (𝒪          b (s.count d)).length + 1 =
      2 + (if b ≤ s.count d then 1 else 0) := by
    intro d hd
    have hcpos : 1 ≤ s.count d :=
      𝒰                  (𝒢.mpr                      (𝒜.mp                     hd))
    by_cases hge : b ≤ s.count d
    · rw [digits_two_digits hb1 hge (hlt d hd), if_pos hge]
      simp
    · rw [𝒶                b (s.count d) (by omega) (by omega), if_neg hge]
      simp
  rw [𝒾                rfl hterm, 𝓅                     ]
  simp only [𝔍               , smul_eq_mul, kCount, 𝔄                 ]
  ring

/-! ## Eliminating large counts (`kCount = 0`) -/

private def k1ValidState (delta : ℕ) (m0 m2 m3 r c0 c2 c3 : ℕ) : Bool :=
  r ≤ 2 &&
  (m0 == 1 || c0 == 0) && (m0 == 0 || (1 ≤ c0 && c0 ≤ 3)) &&
  (m2 == 1 || c2 == 0) && (m2 == 0 || (1 ≤ c2 && c2 ≤ 3)) &&
  (m3 == 1 || c3 == 0) && (m3 == 0 || (1 ≤ c3 && c3 ≤ 3)) &&
  (r + (c0 - m0) + (c2 - m2) + (c3 - m3) + delta == 2)

private def k1Step (delta m0 m2 m3 r c0 c2 c3 : ℕ) : Option (ℕ × ℕ × ℕ × ℕ) :=
  let inS0 : ℕ → Bool := fun x =>
    (x == 1) || (x == 0 && m0 == 1) || (x == 2 && m2 == 1) || (x == 3 && m3 == 1)
  if !inS0 r then none
  else if (m0 == 1 && !inS0 c0) || (m2 == 1 && !inS0 c2) || (m3 == 1 && !inS0 c3) then none
  else
    let nc0 := m0 + (if r == 0 then 1 else 0)
    let nc2 := m2 + (if r == 2 then 1 else 0) +
      (if m0 == 1 && c0 == 2 then 1 else 0) +
      (if m2 == 1 && c2 == 2 then 1 else 0) +
      (if m3 == 1 && c3 == 2 then 1 else 0)
    let nc3 := m3 +
      (if m0 == 1 && c0 == 3 then 1 else 0) +
      (if m2 == 1 && c2 == 3 then 1 else 0) +
      (if m3 == 1 && c3 == 3 then 1 else 0)
    let exc := (nc0 - m0) + (nc2 - m2) + (nc3 - m3)
    if delta + exc ≤ 2 then
      let nr := 2 - delta - exc
      if k1ValidState delta m0 m2 m3 nr nc0 nc2 nc3 then some (nr, nc0, nc2, nc3) else none
    else none

private def noK1Cycle3 : Bool :=
  (𝓒          3).all fun delta =>
  (𝓒          2).all fun m0 =>
  (𝓒          2).all fun m2 =>
  (𝓒          2).all fun m3 =>
  (𝓒          3).all fun r =>
  (𝓒          4).all fun c0 =>
  (𝓒          4).all fun c2 =>
  (𝓒          4).all fun c3 =>
    if k1ValidState delta m0 m2 m3 r c0 c2 c3 then
      match k1Step delta m0 m2 m3 r c0 c2 c3 with
      | none => true
      | some (r1, a0, a2, a3) =>
        match k1Step delta m0 m2 m3 r1 a0 a2 a3 with
        | none => true
        | some (r2, b0, b2, b3) =>
          match k1Step delta m0 m2 m3 r2 b0 b2 b3 with
          | none => true
          | some st3 => !(st3 == (r, c0, c2, c3)) || ((r1, a0, a2, a3) == (r, c0, c2, c3))
    else true

private lemma noK1Cycle3_true : noK1Cycle3 = true := by decide

private lemma kCount_le_two {b : ℕ} {w₀ w₁ w₂ : List ℕ} (h : Cycle3 b w₀ w₁ w₂) :
    kCount b (w₀ : Multiset ℕ) ≤ 2 := by
  have hb := h.hb
  have hlen := (cycle3_length_le h).1
  let s : Multiset ℕ := w₀
  have hmul : kCount b s * b ≤ s.card := by
    calc kCount b s * b = ∑ _ ∈ s.toFinset.filter (fun d => b ≤ s.count d), b := by
          simp [kCount]
      _ ≤ ∑ d ∈ s.toFinset.filter (fun d => b ≤ s.count d), s.count d :=
          𝓀                 fun d hd => (𝒞.mp                 hd).2
      _ ≤ ∑ d ∈ s.toFinset, s.count d :=
          𝓔                           (𝒵                    _ _)
      _ = s.card := (𝒥                              _)
  have hcard : s.card ≤ 2 * b + 2 := by simpa [s] using hlen
  nlinarith

private lemma cycle3_card_eq {b : ℕ} {w₀ w₁ w₂ : List ℕ} (h : Cycle3 b w₀ w₁ w₂) :
    (w₁ : Multiset ℕ).card = 2 * (w₀ : Multiset ℕ).toFinset.card + kCount b (w₀ : Multiset ℕ) := by
  have hb := h.hb
  have hlen := (cycle3_length_le h).1
  have hlt : ∀ d ∈ (w₀ : Multiset ℕ).toFinset, (w₀ : Multiset ℕ).count d < b * b := by
    intro d _
    have hc : (w₀ : Multiset ℕ).count d ≤ (w₀ : Multiset ℕ).card := 𝕍                      d _
    have hcard : (w₀ : Multiset ℕ).card = w₀.length := 𝓙                 w₀
    nlinarith
  have := encode_length_eq_two_mul_add_k hb hlt
  rw [show encode b (w₀ : Multiset ℕ) = wordNext b w₀ from rfl, h.step01] at this
  simpa [𝓙                ] using this

private lemma kCount_le_one {b : ℕ} {w₀ w₁ w₂ : List ℕ} (h : Cycle3 b w₀ w₁ w₂) :
    kCount b (w₀ : Multiset ℕ) ≤ 1 := by
  have hb := h.hb
  let s₀ : Multiset ℕ := w₀
  let s₂ : Multiset ℕ := w₂
  have hk2 : kCount b s₂ ≤ 2 := kCount_le_two (cycle3_rot (cycle3_rot h))
  have hcard0 : s₀.card = 2 * s₀.toFinset.card + kCount b s₂ := by
    have hfin := cycle3_toFinset_eq h
    have hc := cycle3_card_eq (cycle3_rot (cycle3_rot h))
    rw [← hfin.2, ← hfin.1] at hc
    exact hc
  by_contra hgt
  have hk0 : 2 ≤ kCount b s₀ := by
    change ¬ kCount b s₀ ≤ 1 at hgt
    omega
  have hmul : kCount b s₀ * b + (s₀.toFinset.card - kCount b s₀) ≤ s₀.card := by
    let F := s₀.toFinset.filter (fun d => b ≤ s₀.count d)
    have hFsub : F ⊆ s₀.toFinset := 𝒵                    _ _
    have hsum1 : kCount b s₀ * b ≤ ∑ d ∈ F, s₀.count d := by
      calc kCount b s₀ * b = ∑ _ ∈ F, b := by simp [kCount, F]
        _ ≤ ∑ d ∈ F, s₀.count d := 𝓀                 fun d hd => (𝒞.mp                 hd).2
    have hsum2 : s₀.toFinset.card - kCount b s₀ ≤ ∑ d ∈ s₀.toFinset \ F, s₀.count d := by
      calc s₀.toFinset.card - kCount b s₀ = (s₀.toFinset \ F).card := by
            rw [𝓃                           hFsub]; rfl
        _ = ∑ _ ∈ s₀.toFinset \ F, 1 := by simp
        _ ≤ ∑ d ∈ s₀.toFinset \ F, s₀.count d := by
            refine 𝓀                 fun d hd => ?_
            have hd' := (𝒸.mp                hd).1
            exact 𝒰                  (𝒢.mpr                      (𝒜.mp                     hd'))
    have hsplit : ∑ d ∈ s₀.toFinset \ F, s₀.count d + ∑ d ∈ F, s₀.count d =
        ∑ d ∈ s₀.toFinset, s₀.count d := 𝓵                hFsub
    rw [𝒥                             ] at hsplit
    omega
  have hle0 : s₀.card ≤ 2 * b + 2 := by
    simpa [s₀] using (cycle3_length_le h).1
  have hk0_le_m : kCount b s₀ ≤ s₀.toFinset.card :=
    𝒷                   (𝒵                    _ _)
  have h2b_le : 2 * b + s₀.toFinset.card - 2 ≤ s₀.card := by
    have h2_le_m : 2 ≤ s₀.toFinset.card := by omega
    have hsub_le : 2 * b + (s₀.toFinset.card - 2) ≤ kCount b s₀ * b + (s₀.toFinset.card - kCount b s₀) := by
      zify [hk0_le_m, h2_le_m]
      nlinarith
    omega
  omega

private lemma kCount_one_imp_eq_one {b : ℕ} {w₀ w₁ w₂ : List ℕ} (h : Cycle3 b w₀ w₁ w₂)
    (hk1 : kCount b (w₁ : Multiset ℕ) = 1) :
    ∃ x ∈ (w₁ : Multiset ℕ).toFinset, b ≤ (w₁ : Multiset ℕ).count x ∧ x = 1 := by
  have hb := h.hb
  have hrot1 := cycle3_rot h
  have hrot2 := cycle3_rot hrot1
  have hk0 : kCount b (w₀ : Multiset ℕ) ≤ 1 := kCount_le_one h
  have hk2 : kCount b (w₂ : Multiset ℕ) ≤ 1 := kCount_le_one hrot2
  have hfin := cycle3_toFinset_eq h
  let S := (w₀ : Multiset ℕ).toFinset
  let m := S.card
  have hm_le : m ≤ b := by
    calc m ≤ (𝓚            b).card := 𝒷                   (cycle3_supp_subset_range h)
      _ = b := 𝓢                 b
  have hF1_card : ((w₁ : Multiset ℕ).toFinset.filter (fun d => b ≤ (w₁ : Multiset ℕ).count d)).card = 1 :=
    hk1
  obtain ⟨x, hx⟩ := 𝓐.mp                  hF1_card
  have hx_mem : x ∈ (w₁ : Multiset ℕ).toFinset ∧ b ≤ (w₁ : Multiset ℕ).count x := by
    have := 𝒞.mp                 (hx ▸ 𝓇                         x)
    exact this
  have hx_S : x ∈ S := by change x ∈ (w₀ : Multiset ℕ).toFinset; rw [hfin.1]; exact hx_mem.1
  have hother1 : ∀ d ∈ S, d ≠ x → (w₁ : Multiset ℕ).count d < b := by
    intro d hd hne
    by_contra hge
    have hge' : b ≤ (w₁ : Multiset ℕ).count d := by omega
    have hd1 : d ∈ (w₁ : Multiset ℕ).toFinset := hfin.1 ▸ hd
    have hmemF : d ∈ (w₁ : Multiset ℕ).toFinset.filter (fun d => b ≤ (w₁ : Multiset ℕ).count d) :=
      𝒞.mpr                 ⟨hd1, hge'⟩
    rw [hx, 𝒦                   ] at hmemF
    exact hne hmemF
  have hcard1 : (w₁ : Multiset ℕ).card = 2 * m + kCount b (w₀ : Multiset ℕ) := cycle3_card_eq h
  have hcard0 : (w₀ : Multiset ℕ).card = 2 * m + kCount b (w₂ : Multiset ℕ) := by
    have := cycle3_card_eq hrot2
    rw [← hfin.2, ← hfin.1] at this
    exact this
  have hcard2 : (w₂ : Multiset ℕ).card = 2 * m + 1 := by
    have := cycle3_card_eq hrot1
    rw [← hfin.1, hk1] at this
    exact this
  have hsum1 : (w₁ : Multiset ℕ).count x + (m - 1) ≤ (w₁ : Multiset ℕ).card := by
    have hsub : m - 1 ≤ ∑ d ∈ (w₁ : Multiset ℕ).toFinset.erase x, (w₁ : Multiset ℕ).count d := by
      calc m - 1 = ((w₁ : Multiset ℕ).toFinset.erase x).card := by
            rw [𝒳                        hx_mem.1, ← hfin.1]
        _ = ∑ _ ∈ (w₁ : Multiset ℕ).toFinset.erase x, 1 := by simp
        _ ≤ ∑ d ∈ (w₁ : Multiset ℕ).toFinset.erase x, (w₁ : Multiset ℕ).count d := by
            refine 𝓀                 fun d hd => ?_
            exact 𝒰                  (𝒢.mpr                     
              (𝒜.mp                     (𝒯.mp                hd).2))
    have hadd := 𝓊                    (w₁ : Multiset ℕ).toFinset
      (fun d => (w₁ : Multiset ℕ).count d) hx_mem.1
    rw [𝒥                             ] at hadd
    omega
  have hm_ge : b - 2 ≤ m := by omega
  have hx_le : (w₁ : Multiset ℕ).count x ≤ b + 2 := by omega
  have hcount_form : ∀ y, ((w₀ : Multiset ℕ).count y < 2 * b) := by
    intro y
    by_cases hyS : y ∈ S
    · have hsub : m - 1 ≤ ∑ d ∈ S.erase y, (w₀ : Multiset ℕ).count d := by
        calc m - 1 = (S.erase y).card := (𝒳                        hyS).symm
          _ = ∑ _ ∈ S.erase y, 1 := by simp
          _ ≤ ∑ d ∈ S.erase y, (w₀ : Multiset ℕ).count d := by
              refine 𝓀                 fun d hd => ?_
              exact 𝒰                  (𝒢.mpr                      (𝒜.mp                     (𝒯.mp                hd).2))
      have hadd := 𝓊                    S (fun d => (w₀ : Multiset ℕ).count d) hyS
      rw [𝒥                             ] at hadd
      omega
    · have hc0 : (w₀ : Multiset ℕ).count y = 0 :=
        𝒩.mpr                      (fun hm => hyS (𝒜.mpr                     hm))
      omega
  -- Rule out x = 0, x ≥ 3, x = 2
  have hx_not_0 : x ≠ 0 := by
    intro h0
    subst h0
    have hc0 : (w₁ : Multiset ℕ).count 0 ≤ 1 + kCount b (w₀ : Multiset ℕ) := by
      rw [← h.step01, wordNext]
      by_cases hk0z : kCount b (w₀ : Multiset ℕ) = 0
      · have hlt0 : ∀ d ∈ (w₀ : Multiset ℕ).toFinset, (w₀ : Multiset ℕ).count d < b := by
          intro d hd
          by_contra hge
          have hmem : d ∈ (w₀ : Multiset ℕ).toFinset.filter (fun d => b ≤ (w₀ : Multiset ℕ).count d) :=
            𝒞.mpr                 ⟨hd, by omega⟩
          have hpos : 0 < kCount b (w₀ : Multiset ℕ) := 𝒴.mpr               ⟨d, hmem⟩
          omega
        rw [encode_count_of_all_lt (by omega) hlt0 0, hk0z]
        have hfilt0 : ((w₀ : Multiset ℕ).toFinset.filter (fun d => (w₀ : Multiset ℕ).count d = 0)).card = 0 := by
          rw [𝒻                  , 𝒲                         ]
          intro d hd
          exact 𝒢.mpr                      (𝒜.mp                     hd)
        rw [hfilt0]
        have hif1 : (if (0 : ℕ) ∈ (w₀ : Multiset ℕ).toFinset then 1 else 0) ≤ 1 := by split_ifs <;> omega
        omega
      · have hk01 : kCount b (w₀ : Multiset ℕ) = 1 := by omega
        obtain ⟨y, hy⟩ := 𝓐.mp                  hk01
        have hy_mem := 𝒞.mp                 (hy ▸ 𝓇                         y)
        have hlt_y : ∀ d ∈ (w₀ : Multiset ℕ).toFinset, d ≠ y → (w₀ : Multiset ℕ).count d < b := by
          intro d hd hne
          by_contra hge
          have hmem : d ∈ (w₀ : Multiset ℕ).toFinset.filter (fun d => b ≤ (w₀ : Multiset ℕ).count d) :=
            𝒞.mpr                 ⟨hd, by omega⟩
          rw [hy, 𝒦                   ] at hmem
          exact hne hmem
        rw [encode_count_of_one_ge (by omega) hy_mem.1 hy_mem.2 (hcount_form y) hlt_y 0, hk01]
        have hfilt0 : (((w₀ : Multiset ℕ).toFinset.erase y).filter (fun d => (w₀ : Multiset ℕ).count d = 0)).card = 0 := by
          rw [𝒻                  , 𝒲                         ]
          intro d hd
          exact 𝒢.mpr                      (𝒜.mp                     (𝒯.mp                hd).2)
        rw [hfilt0]
        have hif1 : (if (0 : ℕ) ∈ (w₀ : Multiset ℕ).toFinset then 1 else 0) ≤ 1 := by split_ifs <;> omega
        have hif2 : (if (0 : ℕ) = 1 then 1 else 0) = 0 := by decide
        have hif3 : (if (0 : ℕ) = (w₀ : Multiset ℕ).count y - b then 1 else 0) ≤ 1 := by split_ifs <;> omega
        omega
    omega
  have hx_lt_3 : x < 3 := by
    by_contra hge3
    have hx3 : 3 ≤ x := by omega
    by_cases hk0z : kCount b (w₀ : Multiset ℕ) = 0
    · have hlt0 : ∀ d ∈ (w₀ : Multiset ℕ).toFinset, (w₀ : Multiset ℕ).count d < b := by
        intro d hd
        by_contra hge
        have : 0 < kCount b (w₀ : Multiset ℕ) :=
          𝒴.mpr               ⟨d, 𝒞.mpr                 ⟨hd, by omega⟩⟩
        omega
      have hc1 := hx_mem.2
      rw [← h.step01, wordNext, encode_count_of_all_lt (by omega) hlt0 x] at hc1
      let Fx := S.filter (fun d => (w₀ : Multiset ℕ).count d = x)
      have hFx : b - 1 ≤ Fx.card := by
        change b ≤ (if x ∈ S then 1 else 0) + Fx.card at hc1
        have hif : (if x ∈ S then 1 else 0) ≤ 1 := by split_ifs <;> omega
        omega
      have hsum_le : Fx.card * 3 ≤ (w₀ : Multiset ℕ).card := by
        calc Fx.card * 3 = ∑ _ ∈ Fx, 3 := by simp
          _ ≤ ∑ d ∈ Fx, (w₀ : Multiset ℕ).count d := by
              refine 𝓀                 fun d hd => ?_
              have := (𝒞.mp                 hd).2
              omega
          _ ≤ ∑ d ∈ S, (w₀ : Multiset ℕ).count d :=
              𝓔                           (𝒵                    _ _)
          _ = (w₀ : Multiset ℕ).card := (𝒥                              _)
      omega
    · have hk01 : kCount b (w₀ : Multiset ℕ) = 1 := by omega
      obtain ⟨y, hy⟩ := 𝓐.mp                  hk01
      have hy_mem := 𝒞.mp                 (hy ▸ 𝓇                         y)
      have hlt_y : ∀ d ∈ (w₀ : Multiset ℕ).toFinset, d ≠ y → (w₀ : Multiset ℕ).count d < b := by
        intro d hd hne
        by_contra hge
        have hmem : d ∈ (w₀ : Multiset ℕ).toFinset.filter (fun d => b ≤ (w₀ : Multiset ℕ).count d) :=
          𝒞.mpr                 ⟨hd, by omega⟩
        rw [hy, 𝒦                   ] at hmem
        exact hne hmem
      have hy_rem_le : (w₀ : Multiset ℕ).count y - b ≤ 2 := by
        have hsum_y : (w₀ : Multiset ℕ).count y + (m - 1) ≤ (w₀ : Multiset ℕ).card := by
          have hsub : m - 1 ≤ ∑ d ∈ S.erase y, (w₀ : Multiset ℕ).count d := by
            calc m - 1 = (S.erase y).card := (𝒳                        hy_mem.1).symm
              _ = ∑ _ ∈ S.erase y, 1 := by simp
              _ ≤ ∑ d ∈ S.erase y, (w₀ : Multiset ℕ).count d := by
                  refine 𝓀                 fun d hd => ?_
                  exact 𝒰                  (𝒢.mpr                     
                    (𝒜.mp                     (𝒯.mp                hd).2))
          have hadd := 𝓊                    S (fun d => (w₀ : Multiset ℕ).count d) hy_mem.1
          rw [𝒥                             ] at hadd
          omega
        omega
      have hc1 := hx_mem.2
      rw [← h.step01, wordNext, encode_count_of_one_ge (by omega) hy_mem.1 hy_mem.2 (hcount_form y) hlt_y x] at hc1
      let Fx := (S.erase y).filter (fun d => (w₀ : Multiset ℕ).count d = x)
      have hFx : b - 1 ≤ Fx.card := by
        have hif1 : (if x = 1 then 1 else 0) = 0 := if_neg (by omega)
        have hif2 : (if x = (w₀ : Multiset ℕ).count y - b then 1 else 0) = 0 := if_neg (by omega)
        change b ≤ (if x ∈ S then 1 else 0) + (if x = 1 then 1 else 0) +
          (if x = (w₀ : Multiset ℕ).count y - b then 1 else 0) + Fx.card at hc1
        rw [hif1, hif2] at hc1
        have hifS : (if x ∈ S then 1 else 0) ≤ 1 := by split_ifs <;> omega
        omega
      have hsum_y : (w₀ : Multiset ℕ).count y + Fx.card * 3 ≤ (w₀ : Multiset ℕ).card := by
        have hFx_sub : Fx ⊆ S.erase y := 𝒵                    _ _
        have hFx_sum : Fx.card * 3 ≤ ∑ d ∈ S.erase y, (w₀ : Multiset ℕ).count d := by
          calc Fx.card * 3 = ∑ _ ∈ Fx, 3 := by simp
            _ ≤ ∑ d ∈ Fx, (w₀ : Multiset ℕ).count d := by
                refine 𝓀                 fun d hd => ?_
                have := (𝒞.mp                 hd).2
                omega
            _ ≤ ∑ d ∈ S.erase y, (w₀ : Multiset ℕ).count d :=
                𝓔                           hFx_sub
        have hadd := 𝓊                    S (fun d => (w₀ : Multiset ℕ).count d) hy_mem.1
        rw [𝒥                             ] at hadd
        omega
      have := hy_mem.2
      omega
  have hx_not_2 : x ≠ 2 := by
    intro h2
    subst h2
    have hmem1 : ∀ d, d ∈ (w₁ : Multiset ℕ).toFinset ↔ d ∈ S := fun d => by
      change d ∈ (w₁ : Multiset ℕ).toFinset ↔ d ∈ (w₀ : Multiset ℕ).toFinset
      rw [hfin.1]
    have hmem2 : ∀ d, d ∈ (w₂ : Multiset ℕ).toFinset ↔ d ∈ S := fun d => by
      change d ∈ (w₂ : Multiset ℕ).toFinset ↔ d ∈ (w₀ : Multiset ℕ).toFinset
      rw [hfin.1, hfin.2]
    by_cases hk0z : kCount b (w₀ : Multiset ℕ) = 0
    · have hlt0 : ∀ d ∈ (w₀ : Multiset ℕ).toFinset, (w₀ : Multiset ℕ).count d < b := by
        intro d hd
        by_contra hge
        have : 0 < kCount b (w₀ : Multiset ℕ) :=
          𝒴.mpr               ⟨d, 𝒞.mpr                 ⟨hd, by omega⟩⟩
        omega
      have hc1 := hx_mem.2
      rw [← h.step01, wordNext, encode_count_of_all_lt (by omega) hlt0 2] at hc1
      let F2 := S.filter (fun d => (w₀ : Multiset ℕ).count d = 2)
      have hF2 : b - 1 ≤ F2.card := by
        change b ≤ (if 2 ∈ S then 1 else 0) + F2.card at hc1
        have hif : (if 2 ∈ S then 1 else 0) ≤ 1 := by split_ifs <;> omega
        omega
      have hF2_sub : F2 ⊆ S := 𝒵                    _ _
      have hF2_le : F2.card ≤ m := 𝒷                   hF2_sub
      by_cases hm_eq : m = b - 1
      · have hF2_eq : F2 = S := 𝓏                              hF2_sub (by omega)
        have hall2 : ∀ d ∈ S, (w₀ : Multiset ℕ).count d = 2 := by
          intro d hd
          rw [← hF2_eq] at hd
          exact (𝒞.mp                 hd).2
        have hcard0_val : (w₀ : Multiset ℕ).card = 2 * m := by
          rw [← 𝒥                             ]
          calc ∑ d ∈ S, (w₀ : Multiset ℕ).count d = ∑ _ ∈ S, 2 := 𝒾                rfl hall2
            _ = 2 * m := by simp [m, 𝔳           ]
        have hk2z : kCount b (w₂ : Multiset ℕ) = 0 := by omega
        have hw1_2 : (w₁ : Multiset ℕ).count 2 = b := by
          rw [← h.step01, wordNext, encode_count_of_all_lt (by omega) hlt0 2]
          change (if 2 ∈ S then 1 else 0) + F2.card = b
          rw [if_pos hx_S, hF2_eq]
          omega
        have hw1_other : ∀ d ∈ S, d ≠ 2 → (w₁ : Multiset ℕ).count d = 1 := by
          intro d hd hne
          rw [← h.step01, wordNext, encode_count_of_all_lt (by omega) hlt0 d]
          change (if d ∈ S then 1 else 0) + (S.filter (fun u => (w₀ : Multiset ℕ).count u = d)).card = 1
          rw [if_pos hd]
          have hfd : (S.filter (fun u => (w₀ : Multiset ℕ).count u = d)).card = 0 := by
            rw [𝒻                  , 𝒲                         ]
            intro u hu
            rw [hall2 u hu]
            exact hne.symm
          rw [hfd]
        have hw2_1 : (w₂ : Multiset ℕ).count 1 = b := by
          have h2_mem1 : 2 ∈ (w₁ : Multiset ℕ).toFinset := hx_mem.1
          have hlt_2 : ∀ d ∈ (w₁ : Multiset ℕ).toFinset, d ≠ 2 → (w₁ : Multiset ℕ).count d < b := by
            intro d hd hne
            rw [hw1_other d ((hmem1 d).mp hd) hne]
            omega
          rw [← h.step12, wordNext, encode_count_of_one_ge (by omega) h2_mem1 (by omega) (by omega) hlt_2 1]
          have h1S : 1 ∈ S := by
            have ⟨d0, hd0⟩ := 𝒴.mp               (by omega : 0 < S.card)
            by_cases hd02 : d0 = 2
            · have hpos_er : 0 < (S.erase 2).card := by
                rw [𝒳                        hx_S]; omega
              obtain ⟨d1, hd1⟩ := 𝒴.mp               hpos_er
              have hd1' := 𝒯.mp                hd1
              have hc1_eq : (w₁ : Multiset ℕ).count d1 = 1 := hw1_other d1 hd1'.2 hd1'.1
              have h1_in_w2 : 1 ∈ (w₂ : Multiset ℕ).toFinset := by
                rw [← h.step12, wordNext, 𝒜                    , 𝒱               , mem_encode_iff]
                exact ⟨d1, (hmem1 d1).mpr hd1'.2, Or.inl (by rw [𝓈               , hc1_eq, 𝒶                b 1 (by omega) (by omega)]; simp)⟩
              exact (hmem2 1).mp h1_in_w2
            · have h1_in_w2 : 1 ∈ (w₂ : Multiset ℕ).toFinset := by
                rw [← h.step12, wordNext, 𝒜                    , 𝒱               , mem_encode_iff]
                exact ⟨d0, (hmem1 d0).mpr hd0, Or.inl (by rw [𝓈               , hw1_other d0 hd0 hd02, 𝒶                b 1 (by omega) (by omega)]; simp)⟩
              exact (hmem2 1).mp h1_in_w2
          have h1mem1 : 1 ∈ (w₁ : Multiset ℕ).toFinset := (hmem1 1).mpr h1S
          have hfilt1 : (((w₁ : Multiset ℕ).toFinset.erase 2).filter (fun d => (w₁ : Multiset ℕ).count d = 1)).card = b - 2 := by
            have heq : ((w₁ : Multiset ℕ).toFinset.erase 2).filter (fun d => (w₁ : Multiset ℕ).count d = 1) = S.erase 2 := by
              ext d
              simp only [𝒞                , 𝒯               , hmem1]
              constructor
              · rintro ⟨hd, _⟩; exact hd
              · intro hd; exact ⟨hd, hw1_other d hd.2 hd.1⟩
            rw [heq, 𝒳                        hx_S]
            omega
          rw [if_pos h1mem1, if_pos rfl, hw1_2, if_neg (by omega), hfilt1]
          omega
        have hk2_pos : 0 < kCount b (w₂ : Multiset ℕ) := by
          refine 𝒴.mpr               ⟨1, 𝒞.mpr                 ⟨?_, by omega⟩⟩
          exact 𝒜.mpr                     (𝒢.mp                      (by omega))
        omega
      · have hm_eq : m = b := by omega
        have hS_eq : S = 𝓚            b :=
          𝓏                              (cycle3_supp_subset_range h) (by rw [𝓢                ]; omega)
        have hsum_rem : ∑ d ∈ S \ F2, (w₀ : Multiset ℕ).count d + F2.card * 2 = 2 * b + kCount b (w₂ : Multiset ℕ) := by
          have hadd := 𝓵                hF2_sub (f := fun d => (w₀ : Multiset ℕ).count d)
          have hF2sum : ∑ d ∈ F2, (w₀ : Multiset ℕ).count d = F2.card * 2 := by
            calc ∑ d ∈ F2, (w₀ : Multiset ℕ).count d = ∑ _ ∈ F2, 2 :=
                  𝒾                rfl fun d hd => (𝒞.mp                 hd).2
              _ = F2.card * 2 := by simp
          rw [𝒥                             , hcard0, hm_eq, hF2sum] at hadd
          exact hadd
        by_cases hF2_eq : F2.card = b
        · have hF2S : F2 = S := 𝓏                              hF2_sub (by omega)
          have hall2 : ∀ d ∈ S, (w₀ : Multiset ℕ).count d = 2 := by
            intro d hd; rw [← hF2S] at hd; exact (𝒞.mp                 hd).2
          have hk2z : kCount b (w₂ : Multiset ℕ) = 0 := by
            have hsd : (S \ F2).card = 0 := by rw [𝓃                           hF2_sub]; omega
            rw [𝒻.mp                   hsd] at hsum_rem
            simp at hsum_rem; omega
          have hw1_2 : (w₁ : Multiset ℕ).count 2 = b + 1 := by
            rw [← h.step01, wordNext, encode_count_of_all_lt (by omega) hlt0 2]
            change (if 2 ∈ S then 1 else 0) + F2.card = b + 1
            rw [if_pos hx_S, hF2S]
            omega
          have hw1_other : ∀ d ∈ S, d ≠ 2 → (w₁ : Multiset ℕ).count d = 1 := by
            intro d hd hne
            rw [← h.step01, wordNext, encode_count_of_all_lt (by omega) hlt0 d]
            change (if d ∈ S then 1 else 0) + (S.filter (fun u => (w₀ : Multiset ℕ).count u = d)).card = 1
            rw [if_pos hd]
            have hfd : (S.filter (fun u => (w₀ : Multiset ℕ).count u = d)).card = 0 := by
              rw [𝒻                  , 𝒲                         ]
              intro u hu; rw [hall2 u hu]; exact hne.symm
            rw [hfd]
          have hw2_1 : b ≤ (w₂ : Multiset ℕ).count 1 := by
            have hlt_2 : ∀ d ∈ (w₁ : Multiset ℕ).toFinset, d ≠ 2 → (w₁ : Multiset ℕ).count d < b := by
              intro d hd hne; rw [hw1_other d ((hmem1 d).mp hd) hne]; omega
            rw [← h.step12, wordNext, encode_count_of_one_ge (by omega) hx_mem.1 (by omega) (by omega) hlt_2 1]
            have h1S : 1 ∈ S := by rw [hS_eq, 𝒿               ]; omega
            have hfilt1 : (((w₁ : Multiset ℕ).toFinset.erase 2).filter (fun d => (w₁ : Multiset ℕ).count d = 1)).card = b - 1 := by
              have heq : ((w₁ : Multiset ℕ).toFinset.erase 2).filter (fun d => (w₁ : Multiset ℕ).count d = 1) = S.erase 2 := by
                ext d; simp only [𝒞                , 𝒯               , hmem1]
                exact ⟨fun ⟨hd, _⟩ => hd, fun hd => ⟨hd, hw1_other d hd.2 hd.1⟩⟩
              rw [heq, 𝒳                        hx_S]; omega
            rw [if_pos ((hmem1 1).mpr h1S), if_pos rfl, hw1_2, if_pos (by omega), hfilt1]
            omega
          have hk2_pos : 0 < kCount b (w₂ : Multiset ℕ) :=
            𝒴.mpr               ⟨1, 𝒞.mpr                 ⟨𝒜.mpr                     (𝒢.mp                      (by omega)), hw2_1⟩⟩
          omega
        · have hF2_card : F2.card = b - 1 := by omega
          have hsd_card : (S \ F2).card = 1 := by
            rw [𝓃                           hF2_sub]; omega
          obtain ⟨dstar, hdstar⟩ := 𝓐.mp                  hsd_card
          have hdstar_mem : dstar ∈ S \ F2 := hdstar ▸ 𝓇                         dstar
          have hdstar_S : dstar ∈ S := (𝒸.mp                hdstar_mem).1
          have hsum_dstar : (w₀ : Multiset ℕ).count dstar = 2 + kCount b (w₂ : Multiset ℕ) := by
            rw [hdstar, 𝓾                   ] at hsum_rem
            omega
          have hdstar_ne2 : (w₀ : Multiset ℕ).count dstar ≠ 2 := by
            intro heq
            have : dstar ∈ F2 := 𝒞.mpr                 ⟨hdstar_S, heq⟩
            exact (𝒸.mp                hdstar_mem).2 this
          have hk2_1 : kCount b (w₂ : Multiset ℕ) = 1 := by omega
          have hdstar_3 : (w₀ : Multiset ℕ).count dstar = 3 := by omega
          have hw1_2 : (w₁ : Multiset ℕ).count 2 = b := by
            rw [← h.step01, wordNext, encode_count_of_all_lt (by omega) hlt0 2]
            change (if 2 ∈ S then 1 else 0) + F2.card = b
            rw [if_pos hx_S]
            omega
          have hw1_3 : (w₁ : Multiset ℕ).count 3 = 2 := by
            have h3S : 3 ∈ S := by rw [hS_eq, 𝒿               ]; omega
            rw [← h.step01, wordNext, encode_count_of_all_lt (by omega) hlt0 3]
            change (if 3 ∈ S then 1 else 0) + (S.filter (fun u => (w₀ : Multiset ℕ).count u = 3)).card = 2
            rw [if_pos h3S]
            have hF3 : S.filter (fun u => (w₀ : Multiset ℕ).count u = 3) = {dstar} := by
              ext u
              simp only [𝒞                , 𝒦                   ]
              constructor
              · rintro ⟨hu, hcu⟩
                have hunf : u ∉ F2 := fun hF => by have := (𝒞.mp                 hF).2; omega
                have hus : u ∈ S \ F2 := 𝒸.mpr                ⟨hu, hunf⟩
                rw [hdstar, 𝒦                   ] at hus
                exact hus
              · rintro rfl; exact ⟨hdstar_S, hdstar_3⟩
            rw [hF3]; simp
          have hw1_other : ∀ d ∈ S, d ≠ 2 → d ≠ 3 → (w₁ : Multiset ℕ).count d = 1 := by
            intro d hd h2 h3
            rw [← h.step01, wordNext, encode_count_of_all_lt (by omega) hlt0 d]
            change (if d ∈ S then 1 else 0) + (S.filter (fun u => (w₀ : Multiset ℕ).count u = d)).card = 1
            rw [if_pos hd]
            have hfd : (S.filter (fun u => (w₀ : Multiset ℕ).count u = d)).card = 0 := by
              rw [𝒻                  , 𝒲                         ]
              intro u hu
              by_cases huF : u ∈ F2
              · have := (𝒞.mp                 huF).2; omega
              · have hus : u ∈ S \ F2 := 𝒸.mpr                ⟨hu, huF⟩
                rw [hdstar, 𝒦                   ] at hus
                rw [hus, hdstar_3]; omega
            rw [hfd]
          have hlt_2 : ∀ d ∈ (w₁ : Multiset ℕ).toFinset, d ≠ 2 → (w₁ : Multiset ℕ).count d < b := by
            intro d hd hne
            by_cases hd3 : d = 3
            · rw [hd3, hw1_3]; omega
            · rw [hw1_other d ((hmem1 d).mp hd) hne hd3]; omega
          have hw2_1 : (w₂ : Multiset ℕ).count 1 = b := by
            have h1S : 1 ∈ S := by rw [hS_eq, 𝒿               ]; omega
            rw [← h.step12, wordNext, encode_count_of_one_ge (by omega) hx_mem.1 (by omega) (by omega) hlt_2 1]
            have hfilt1 : (((w₁ : Multiset ℕ).toFinset.erase 2).filter (fun d => (w₁ : Multiset ℕ).count d = 1)).card = b - 2 := by
              have heq : ((w₁ : Multiset ℕ).toFinset.erase 2).filter (fun d => (w₁ : Multiset ℕ).count d = 1) = (S.erase 2).erase 3 := by
                ext d
                simp only [𝒞                , 𝒯               , hmem1]
                constructor
                · rintro ⟨⟨hne2, hd⟩, hc⟩
                  refine ⟨?_, hne2, hd⟩
                  intro hd3; rw [hd3, hw1_3] at hc; omega
                · rintro ⟨hne3, hne2, hd⟩
                  exact ⟨⟨hne2, hd⟩, hw1_other d hd hne2 hne3⟩
              rw [heq, 𝒳                        (𝒯.mpr                ⟨by omega, by rw [hS_eq, 𝒿               ]; omega⟩), 𝒳                        hx_S]
              omega
            rw [if_pos ((hmem1 1).mpr h1S), if_pos rfl, hw1_2, if_neg (by omega), hfilt1]
            omega
          have hw2_other : ∀ d ∈ S, d ≠ 1 → (w₂ : Multiset ℕ).count d < b := by
            intro d hd hne1
            by_contra hge
            have hd2 : d ∈ (w₂ : Multiset ℕ).toFinset := (hmem2 d).mpr hd
            have h1_mem2 : 1 ∈ (w₂ : Multiset ℕ).toFinset := (hmem2 1).mpr (by rw [hS_eq, 𝒿               ]; omega)
            have : 2 ≤ kCount b (w₂ : Multiset ℕ) := by
              refine 𝔟.mpr                  ⟨1, 𝒞.mpr                 ⟨h1_mem2, by omega⟩,
                d, 𝒞.mpr                 ⟨hd2, by omega⟩, hne1.symm⟩
            omega
          have hw0_1_ge : b - 1 ≤ (w₀ : Multiset ℕ).count 1 := by
            have h1_mem2 : 1 ∈ (w₂ : Multiset ℕ).toFinset := (hmem2 1).mpr (by rw [hS_eq, 𝒿               ]; omega)
            rw [← h.step20, wordNext, encode_count_of_one_ge (by omega) h1_mem2 (by omega) (by omega)
              (fun d hd => hw2_other d ((hmem2 d).mp hd)) 1]
            have hfilt_sub : (S \ {0, 1, 2} : Finset ℕ) ⊆
                ((w₂ : Multiset ℕ).toFinset.erase 1).filter (fun d => (w₂ : Multiset ℕ).count d = 1) := by
              intro d hd
              have hd' := 𝒸.mp                hd
              have hdS : d ∈ S := hd'.1
              have hne : d ≠ 0 ∧ d ≠ 1 ∧ d ≠ 2 := by
                simp only [𝒬                , 𝒦                   , not_or] at hd'
                exact hd'.2
              refine 𝒞.mpr                 ⟨𝒯.mpr                ⟨hne.2.1, (hmem2 d).mpr hdS⟩, ?_⟩
              rw [← h.step12, wordNext, encode_count_of_one_ge (by omega) hx_mem.1 (by omega) (by omega) hlt_2 d]
              have hfilt_d : (((w₁ : Multiset ℕ).toFinset.erase 2).filter (fun u => (w₁ : Multiset ℕ).count u = d)).card = 0 := by
                rw [𝒻                  , 𝒲                         ]
                intro u hu
                have hu' := 𝒯.mp                hu
                by_cases hu3 : u = 3
                · rw [hu3, hw1_3]; omega
                · rw [hw1_other u ((hmem1 u).mp hu'.2) hu'.1 hu3]; omega
              rw [if_pos ((hmem1 d).mpr hdS), if_neg hne.2.1, hw1_2, if_neg (by omega), hfilt_d]
            have hsub_card : b - 3 ≤ (S \ {0, 1, 2} : Finset ℕ).card := by
              have hcard_le : ({0, 1, 2} : Finset ℕ).card ≤ 3 := by decide
              have := 𝕭                                S {0, 1, 2}
              have hinter : (S ∩ {0, 1, 2}).card ≤ ({0, 1, 2} : Finset ℕ).card :=
                𝒷                   𝕟                        
              omega
            have hcard_f := 𝒷                   hfilt_sub
            rw [if_pos h1_mem2, if_pos rfl, hw2_1, if_neg (by omega)]
            omega
          -- Yet in s₀, every d has count 2 or 3 ≤ 3, contradicting b - 1 ≥ 4
          have h1_S : 1 ∈ S := by rw [hS_eq, 𝒿               ]; omega
          by_cases h1F : 1 ∈ F2
          · have := (𝒞.mp                 h1F).2; omega
          · have h1s : 1 ∈ S \ F2 := 𝒸.mpr                ⟨h1_S, h1F⟩
            rw [hdstar, 𝒦                   ] at h1s
            rw [h1s] at hw0_1_ge
            omega
    · -- hk0 = 1 and x = 2
      have hk01 : kCount b (w₀ : Multiset ℕ) = 1 := by omega
      obtain ⟨y, hy⟩ := 𝓐.mp                  hk01
      have hy_mem := 𝒞.mp                 (hy ▸ 𝓇                         y)
      have hlt_y : ∀ d ∈ (w₀ : Multiset ℕ).toFinset, d ≠ y → (w₀ : Multiset ℕ).count d < b := by
        intro d hd hne
        by_contra hge
        have hmem : d ∈ (w₀ : Multiset ℕ).toFinset.filter (fun d => b ≤ (w₀ : Multiset ℕ).count d) :=
          𝒞.mpr                 ⟨hd, by omega⟩
        rw [hy, 𝒦                   ] at hmem
        exact hne hmem
      have hrem0 : (w₀ : Multiset ℕ).count y + ∑ d ∈ S.erase y, ((w₀ : Multiset ℕ).count d - 1) = m + 1 + kCount b (w₂ : Multiset ℕ) := by
        have hadd := 𝓊                    S (fun d => (w₀ : Multiset ℕ).count d) hy_mem.1
        rw [𝒥                             ] at hadd
        have hsum_sub : ∑ d ∈ S.erase y, (w₀ : Multiset ℕ).count d =
            ∑ d ∈ S.erase y, ((w₀ : Multiset ℕ).count d - 1) + (m - 1) := by
          have h1 : ∀ d ∈ S.erase y, (w₀ : Multiset ℕ).count d = ((w₀ : Multiset ℕ).count d - 1) + 1 := by
            intro d hd
            have := 𝒰                  (𝒢.mpr                      (𝒜.mp                     (𝒯.mp                hd).2))
            omega
          rw [𝒾                rfl h1, 𝓅                     , 𝔍               , smul_eq_mul,
            mul_one, 𝒳                        hy_mem.1]
        omega
      let e0 := ∑ d ∈ S.erase y, ((w₀ : Multiset ℕ).count d - 1)
      have he0_le : e0 ≤ 2 := by
        have := hy_mem.2
        omega
      have hc1 := hx_mem.2
      rw [← h.step01, wordNext, encode_count_of_one_ge (by omega) hy_mem.1 hy_mem.2 (hcount_form y) hlt_y 2] at hc1
      let F2y := (S.erase y).filter (fun d => (w₀ : Multiset ℕ).count d = 2)
      have hF2y_le_e0 : F2y.card ≤ e0 := by
        calc F2y.card = ∑ _ ∈ F2y, 1 := by simp
          _ ≤ ∑ d ∈ F2y, ((w₀ : Multiset ℕ).count d - 1) := by
              refine 𝓀                 fun d hd => ?_
              have := (𝒞.mp                 hd).2
              omega
          _ ≤ e0 := 𝓔                           (𝒵                    _ _)
      have hifS : (if 2 ∈ S then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have hif21 : (if (2 : ℕ) = 1 then 1 else 0) = 0 := by decide
      by_cases hr2 : (w₀ : Multiset ℕ).count y - b = 2
      · have he0_0 : e0 = 0 := by omega
        change b ≤ (if 2 ∈ S then 1 else 0) + (if (2 : ℕ) = 1 then 1 else 0) +
          (if 2 = (w₀ : Multiset ℕ).count y - b then 1 else 0) + F2y.card at hc1
        rw [if_pos (Eq.symm hr2)] at hc1
        omega
      · have hif2r : (if 2 = (w₀ : Multiset ℕ).count y - b then 1 else 0) = 0 := if_neg (Ne.symm hr2)
        change b ≤ (if 2 ∈ S then 1 else 0) + (if (2 : ℕ) = 1 then 1 else 0) +
          (if 2 = (w₀ : Multiset ℕ).count y - b then 1 else 0) + F2y.card at hc1
        omega
  exact ⟨x, hx_mem.1, hx_mem.2, by omega⟩

private lemma kCount_one_imp_prev_one {b : ℕ} {w₀ w₁ w₂ : List ℕ} (h : Cycle3 b w₀ w₁ w₂)
    (hk1 : kCount b (w₁ : Multiset ℕ) = 1) :
    kCount b (w₀ : Multiset ℕ) = 1 := by
  have hb := h.hb
  obtain ⟨x, hx_mem, hx_ge, rfl⟩ := kCount_one_imp_eq_one h hk1
  have hfin := cycle3_toFinset_eq h
  let S := (w₀ : Multiset ℕ).toFinset
  let m := S.card
  have hm_le : m ≤ b := by
    calc m ≤ (𝓚            b).card := 𝒷                   (cycle3_supp_subset_range h)
      _ = b := 𝓢                 b
  have hk0_le : kCount b (w₀ : Multiset ℕ) ≤ 1 := kCount_le_one h
  have hk2_le : kCount b (w₂ : Multiset ℕ) ≤ 1 := kCount_le_one (cycle3_rot (cycle3_rot h))
  have hcard0 : (w₀ : Multiset ℕ).card = 2 * m + kCount b (w₂ : Multiset ℕ) := by
    have := cycle3_card_eq (cycle3_rot (cycle3_rot h))
    rw [← hfin.2, ← hfin.1] at this
    exact this
  by_contra hne
  have hk0 : kCount b (w₀ : Multiset ℕ) = 0 := by omega
  have hlt0 : ∀ d ∈ S, (w₀ : Multiset ℕ).count d < b := by
    intro d hd
    by_contra hge
    have : 0 < kCount b (w₀ : Multiset ℕ) :=
      𝒴.mpr               ⟨d, 𝒞.mpr                 ⟨hd, by omega⟩⟩
    omega
  rw [← h.step01, wordNext, encode_count_of_all_lt (by omega) hlt0 1] at hx_ge
  let F1 := S.filter (fun d => (w₀ : Multiset ℕ).count d = 1)
  have hF1 : b - 1 ≤ F1.card := by
    change b ≤ (if 1 ∈ S then 1 else 0) + F1.card at hx_ge
    have hif : (if 1 ∈ S then 1 else 0) ≤ 1 := by split_ifs <;> omega
    omega
  have hF1_sub : F1 ⊆ S := 𝒵                    _ _
  have hF1_le_m : F1.card ≤ m := 𝒷                   hF1_sub
  by_cases hF1_eq_m : F1.card = m
  · have hF1S : F1 = S := 𝓏                              hF1_sub (by omega)
    have hcard0_eq : (w₀ : Multiset ℕ).card = m := by
      rw [← 𝒥                             ]
      calc ∑ d ∈ S, (w₀ : Multiset ℕ).count d = ∑ _ ∈ S, 1 :=
            𝒾                rfl fun d hd => by rw [← hF1S] at hd; exact (𝒞.mp                 hd).2
        _ = m := by simp [m]
    have hm_pos : 0 < m := 𝒴.mpr              
      ⟨1, by change 1 ∈ (w₀ : Multiset ℕ).toFinset; rw [hfin.1]; exact hx_mem⟩
    omega
  · have hm_b : m = b := by omega
    have hF1_b1 : F1.card = b - 1 := by omega
    have hsd : (S \ F1).card = 1 := by rw [𝓃                           hF1_sub]; omega
    obtain ⟨dstar, hdstar⟩ := 𝓐.mp                  hsd
    have hdstar_mem := 𝒸.mp                (hdstar ▸ 𝓇                         dstar)
    have hsum_rem : ∑ d ∈ S \ F1, (w₀ : Multiset ℕ).count d + F1.card = (w₀ : Multiset ℕ).card := by
      have hadd := 𝓵                hF1_sub (f := fun d => (w₀ : Multiset ℕ).count d)
      have hF1s : ∑ d ∈ F1, (w₀ : Multiset ℕ).count d = F1.card := by
        calc ∑ d ∈ F1, (w₀ : Multiset ℕ).count d = ∑ _ ∈ F1, 1 :=
              𝒾                rfl fun d hd => (𝒞.mp                 hd).2
          _ = F1.card := by simp
      rw [𝒥                             , hF1s] at hadd
      exact hadd
    rw [hdstar, 𝓾                   ] at hsum_rem
    have hdstar_lt := hlt0 dstar hdstar_mem.1
    omega

private lemma kCount_eq_zero {b : ℕ} {w₀ w₁ w₂ : List ℕ} (h : Cycle3 b w₀ w₁ w₂) :
    kCount b (w₀ : Multiset ℕ) = 0 := by
  have hb := h.hb
  have hk0_le := kCount_le_one h
  by_contra hne0
  have hk0 : kCount b (w₀ : Multiset ℕ) = 1 := by omega
  have hrot1 := cycle3_rot h
  have hrot2 := cycle3_rot hrot1
  -- Since kCount w₀ = 1, w₀ is w₁ of hrot2!
  have hk2 : kCount b (w₂ : Multiset ℕ) = 1 := kCount_one_imp_prev_one hrot2 hk0
  have hk1 : kCount b (w₁ : Multiset ℕ) = 1 := kCount_one_imp_prev_one hrot1 hk2
  -- Now all three have kCount = 1, and each has unique ≥ b element equal to 1!
  have h1_0 := kCount_one_imp_eq_one hrot2 hk0
  have h1_1 := kCount_one_imp_eq_one h hk1
  have h1_2 := kCount_one_imp_eq_one hrot1 hk2
  rcases h1_0 with ⟨x0, hx0m, hx0g, rfl⟩
  rcases h1_1 with ⟨x1, hx1m, hx1g, rfl⟩
  rcases h1_2 with ⟨x2, hx2m, hx2g, rfl⟩
  have hfin := cycle3_toFinset_eq h
  let S := (w₀ : Multiset ℕ).toFinset
  let m := S.card
  have hm_le : m ≤ b := by
    calc m ≤ (𝓚            b).card := 𝒷                   (cycle3_supp_subset_range h)
      _ = b := 𝓢                 b
  have hcard0 : (w₀ : Multiset ℕ).card = 2 * m + 1 := by
    have := cycle3_card_eq hrot2; rw [← hfin.2, ← hfin.1, hk2] at this; exact this
  have hcard1 : (w₁ : Multiset ℕ).card = 2 * m + 1 := by
    have := cycle3_card_eq h; rw [hk0] at this; exact this
  have hcard2 : (w₂ : Multiset ℕ).card = 2 * m + 1 := by
    have := cycle3_card_eq hrot1; rw [← hfin.1, hk1] at this; exact this
  have h1_S : 1 ∈ S := hx0m
  have hall_other_lt : ∀ (s : Multiset ℕ), s.toFinset = S → kCount b s = 1 → b ≤ s.count 1 →
      ∀ d ∈ S, d ≠ 1 → s.count d < b := by
    intro s hsS hks hs1 d hd hne
    by_contra hge
    have : 2 ≤ kCount b s := 𝔟.mpr                 
      ⟨1, 𝒞.mpr                 ⟨hsS ▸ h1_S, hs1⟩, d, 𝒞.mpr                 ⟨hsS ▸ hd, by omega⟩, hne.symm⟩
    omega
  have hbounds : ∀ (s : Multiset ℕ), s.toFinset = S → s.card = 2 * m + 1 → b ≤ s.count 1 →
      b - 2 ≤ m ∧ s.count 1 ≤ b + 2 ∧ ∑ d ∈ S.erase 1, (s.count d - 1) + (s.count 1 - b) = 2 - (b - m) := by
    intro s hsS hsc hs1
    have hsum_er : ∑ d ∈ S.erase 1, (s.count d - 1) + (m - 1) + s.count 1 = 2 * m + 1 := by
      have hadd := 𝓊                    S (fun d => s.count d) h1_S
      have hs_eq : ∑ d ∈ S, s.count d = 2 * m + 1 := by
        rw [← hsS, 𝒥                             , hsc]
      have hsub : ∑ d ∈ S.erase 1, s.count d = ∑ d ∈ S.erase 1, (s.count d - 1) + (m - 1) := by
        have h1 : ∀ d ∈ S.erase 1, s.count d = (s.count d - 1) + 1 := by
          intro d hd
          have := 𝒰                  (𝒢.mpr                      (𝒜.mp                     (hsS ▸ (𝒯.mp                hd).2)))
          omega
        rw [𝒾                rfl h1, 𝓅                     ]
        simp [m, 𝒳                        h1_S]
      omega
    omega
  have hb0 := hbounds (w₀ : Multiset ℕ) rfl hcard0 hx0g
  have hb1 := hbounds (w₁ : Multiset ℕ) hfin.1.symm hcard1 hx1g
  have hb2 := hbounds (w₂ : Multiset ℕ) (hfin.1.trans hfin.2).symm hcard2 hx2g
  -- Prove for each d ∈ S with 4 ≤ d, count d = 1 in w₀, w₁, w₂!
  have hge4_eq1 : ∀ (u v : List ℕ), (u : Multiset ℕ).toFinset = S → (u : Multiset ℕ).card = 2 * m + 1 →
      kCount b (u : Multiset ℕ) = 1 → b ≤ (u : Multiset ℕ).count 1 → wordNext b u = v →
      ∀ d ∈ S, 4 ≤ d → (v : Multiset ℕ).count d = 1 := by
    intro u v huS huc hku hu1 huv d hd hd4
    have hbu := hbounds (u : Multiset ℕ) huS huc hu1
    have hlt_u : ∀ z ∈ (u : Multiset ℕ).toFinset, z ≠ 1 → (u : Multiset ℕ).count z < b :=
      fun z hz hne => hall_other_lt (u : Multiset ℕ) huS hku hu1 z (huS ▸ hz) hne
    rw [← huv, wordNext, encode_count_of_one_ge (by omega) (huS ▸ h1_S) hu1 (by omega) hlt_u d]
    have hfilt : (((u : Multiset ℕ).toFinset.erase 1).filter (fun z => (u : Multiset ℕ).count z = d)).card = 0 := by
      rw [𝒻                  , 𝒲                         ]
      intro z hz
      have hterm : (u : Multiset ℕ).count z - 1 ≤ ∑ q ∈ S.erase 1, ((u : Multiset ℕ).count q - 1) :=
        𝓦                    (f := fun q => (u : Multiset ℕ).count q - 1)
          (fun _ _ => 𝓴           _) (by rw [← huS]; exact hz)
      omega
    rw [if_pos (huS ▸ hd), if_neg (by omega), if_neg (by omega), hfilt]
  have hd4_1 : ∀ d ∈ S, 4 ≤ d → (w₁ : Multiset ℕ).count d = 1 :=
    hge4_eq1 w₀ w₁ rfl hcard0 hk0 hx0g h.step01
  have hd4_2 : ∀ d ∈ S, 4 ≤ d → (w₂ : Multiset ℕ).count d = 1 :=
    hge4_eq1 w₁ w₂ hfin.1.symm hcard1 hk1 hx1g h.step12
  have hd4_0 : ∀ d ∈ S, 4 ≤ d → (w₀ : Multiset ℕ).count d = 1 :=
    hge4_eq1 w₂ w₀ (hfin.1.trans hfin.2).symm hcard2 hk2 hx2g h.step20
  -- Bridge to noK1Cycle3!
  let delta := b - m
  let m0 := if 0 ∈ S then 1 else 0
  let m2 := if 2 ∈ S then 1 else 0
  let m3 := if 3 ∈ S then 1 else 0
  have hdelta_lt : delta < 3 := by omega
  have hvalid : ∀ (s : Multiset ℕ), s.toFinset = S → s.card = 2 * m + 1 → b ≤ s.count 1 →
      (∀ d ∈ S, 4 ≤ d → s.count d = 1) →
      k1ValidState delta m0 m2 m3 (s.count 1 - b) (s.count 0) (s.count 2) (s.count 3) = true := by
    intro s hsS hsc hs1 hge4
    have hbd := hbounds s hsS hsc hs1
    have hsum023 : ∑ d ∈ S.erase 1, (s.count d - 1) =
        (s.count 0 - m0) + (s.count 2 - m2) + (s.count 3 - m3) := by
      have hsub : {0, 2, 3} ∩ S ⊆ S.erase 1 := by
        intro d hd
        simp only [𝔧               , 𝒬                , 𝒦                   ] at hd
        exact 𝒯.mpr                ⟨by rcases hd.1 with rfl | rfl | rfl <;> omega, hd.2⟩
      rw [← 𝓵                hsub]
      have hzero : ∑ d ∈ (S.erase 1) \ ({0, 2, 3} ∩ S), (s.count d - 1) = 0 := by
        refine 𝔞                  fun d hd => ?_
        have hd1 := 𝒸.mp                hd
        have hdS := (𝒯.mp                hd1.1).2
        have hdne1 := (𝒯.mp                hd1.1).1
        have hd4 : 4 ≤ d := by
          have : d ∉ ({0, 2, 3} : Finset ℕ) := fun hmem => hd1.2 (𝔧.mpr                ⟨hmem, hdS⟩)
          simp only [𝒬                , 𝒦                   , not_or] at this
          omega
        simp [hge4 d hdS hd4]
      rw [hzero, 𝓻           ]
      have : ∑ d ∈ {0, 2, 3} ∩ S, (s.count d - 1) =
          (s.count 0 - m0) + (s.count 2 - m2) + (s.count 3 - m3) := by
        have hterm : ∀ k ∈ ({0, 2, 3} : Finset ℕ), k ∉ S → s.count k = 0 := fun k _ hk =>
          𝒩.mpr                      (fun hm => hk (hsS ▸ 𝒜.mpr                     hm))
        have hsum_ite : ∑ d ∈ {0, 2, 3} ∩ S, (s.count d - 1) =
            ∑ d ∈ ({0, 2, 3} : Finset ℕ), (if d ∈ S then s.count d - 1 else 0) := by
          rw [𝕠                , ← 𝕖                ]
          refine 𝒾                ?_ (fun _ _ => rfl)
          ext x; simp [𝒞                , and_comm]
        rw [hsum_ite]
        simp only [𝔈                 (by decide : (0 : ℕ) ∉ ({2, 3} : Finset ℕ)),
          𝔈                 (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
          𝓾                   ]
        have h0_eq : (if 0 ∈ S then s.count 0 - 1 else 0) = s.count 0 - m0 := by
          by_cases h : 0 ∈ S <;> simp [m0, h, hterm 0 (by decide)]
        have h2_eq : (if 2 ∈ S then s.count 2 - 1 else 0) = s.count 2 - m2 := by
          by_cases h : 2 ∈ S <;> simp [m2, h, hterm 2 (by decide)]
        have h3_eq : (if 3 ∈ S then s.count 3 - 1 else 0) = s.count 3 - m3 := by
          by_cases h : 3 ∈ S <;> simp [m3, h, hterm 3 (by decide)]
        omega
      exact this
    have hc_pos : ∀ k, k ∈ S → 1 ≤ s.count k :=
      fun k hk => 𝒰                  (𝒢.mpr                      (𝒜.mp                     (hsS ▸ hk)))
    have hc_0 : ∀ k, k ∉ S → s.count k = 0 :=
      fun k hk => 𝒩.mpr                      (fun hm => hk (hsS ▸ 𝒜.mpr                     hm))
    have h0_bd : (m0 == 1 || s.count 0 == 0) = true ∧ (m0 == 0 || (1 ≤ s.count 0 && s.count 0 ≤ 3)) = true := by
      by_cases h0 : 0 ∈ S
      · have := hc_pos 0 h0
        have : s.count 0 - 1 ≤ 2 := by
          have : s.count 0 - 1 ≤ ∑ d ∈ S.erase 1, (s.count d - 1) :=
            𝓦                    (f := fun d => s.count d - 1) (fun _ _ => 𝓴           _)
              (𝒯.mpr                ⟨by decide, h0⟩)
          omega
        simp [m0, h0]; omega
      · simp [m0, h0, hc_0 0 h0]
    have h2_bd : (m2 == 1 || s.count 2 == 0) = true ∧ (m2 == 0 || (1 ≤ s.count 2 && s.count 2 ≤ 3)) = true := by
      by_cases h2 : 2 ∈ S
      · have := hc_pos 2 h2
        have : s.count 2 - 1 ≤ 2 := by
          have : s.count 2 - 1 ≤ ∑ d ∈ S.erase 1, (s.count d - 1) :=
            𝓦                    (f := fun d => s.count d - 1) (fun _ _ => 𝓴           _)
              (𝒯.mpr                ⟨by decide, h2⟩)
          omega
        simp [m2, h2]; omega
      · simp [m2, h2, hc_0 2 h2]
    have h3_bd : (m3 == 1 || s.count 3 == 0) = true ∧ (m3 == 0 || (1 ≤ s.count 3 && s.count 3 ≤ 3)) = true := by
      by_cases h3 : 3 ∈ S
      · have := hc_pos 3 h3
        have : s.count 3 - 1 ≤ 2 := by
          have : s.count 3 - 1 ≤ ∑ d ∈ S.erase 1, (s.count d - 1) :=
            𝓦                    (f := fun d => s.count d - 1) (fun _ _ => 𝓴           _)
              (𝒯.mpr                ⟨by decide, h3⟩)
          omega
        simp [m3, h3]; omega
      · simp [m3, h3, hc_0 3 h3]
    simp only [k1ValidState, 𝓍               , decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨⟨⟨⟨⟨⟨by omega, h0_bd.1⟩, h0_bd.2⟩, h2_bd.1⟩, h2_bd.2⟩, h3_bd.1⟩, h3_bd.2⟩, ?_⟩
    · simp only [𝓍               , 𝓼              , decide_eq_true_eq, beq_iff_eq] at h0_bd h2_bd h3_bd
      omega
  have hstep_eq : ∀ (u v : List ℕ), (u : Multiset ℕ).toFinset = S → (u : Multiset ℕ).card = 2 * m + 1 →
      kCount b (u : Multiset ℕ) = 1 → b ≤ (u : Multiset ℕ).count 1 →
      (∀ d ∈ S, 4 ≤ d → (u : Multiset ℕ).count d = 1) →
      (v : Multiset ℕ).toFinset = S → (v : Multiset ℕ).card = 2 * m + 1 →
      b ≤ (v : Multiset ℕ).count 1 → (∀ d ∈ S, 4 ≤ d → (v : Multiset ℕ).count d = 1) →
      wordNext b u = v →
      k1Step delta m0 m2 m3 ((u : Multiset ℕ).count 1 - b) ((u : Multiset ℕ).count 0) ((u : Multiset ℕ).count 2) ((u : Multiset ℕ).count 3) =
        some ((v : Multiset ℕ).count 1 - b, (v : Multiset ℕ).count 0, (v : Multiset ℕ).count 2, (v : Multiset ℕ).count 3) := by
    intro u v huS huc hku hu1 hge4_u hvS hvc hv1 hge4_v huv
    have hbu := hbounds (u : Multiset ℕ) huS huc hu1
    have hlt_u : ∀ z ∈ (u : Multiset ℕ).toFinset, z ≠ 1 → (u : Multiset ℕ).count z < b :=
      fun z hz hne => hall_other_lt (u : Multiset ℕ) huS hku hu1 z (huS ▸ hz) hne
    have hval_u := hvalid (u : Multiset ℕ) huS huc hu1 hge4_u
    have hval_v := hvalid (v : Multiset ℕ) hvS hvc hv1 hge4_v
    have hcnt1_lt : (u : Multiset ℕ).count 1 < b * b := by nlinarith [hbu.2.1]
    have hr_inS : ((u : Multiset ℕ).count 1 - b) ∈ S := by
      have hmem : (u : Multiset ℕ).count 1 - b ∈ v := by
        rw [← huv, wordNext, mem_encode_iff]
        refine ⟨1, huS ▸ h1_S, Or.inl ?_⟩
        have hlu1 : b ≤ u.count 1 := by simpa using hu1
        have hlu_ub : u.count 1 ≤ b + 2 := by simpa using hbu.2.1
        rw [𝓈               , digits_two_digits (by omega) hu1 hcnt1_lt]
        simp only [𝓩            , 𝓌                 ]
        left
        rw [𝔨                  hlu1, 𝔭                (by omega)]
      exact hvS ▸ 𝒜.mpr                     (𝒱.mpr                hmem)
    have hcd_inS : ∀ d ∈ S, d ≠ 1 → (u : Multiset ℕ).count d ∈ S := by
      intro d hd hd1
      have hlt_d := hlt_u d (huS ▸ hd) hd1
      have hpos_d : (u : Multiset ℕ).count d ≠ 0 :=
        𝒢.mpr                      (𝒜.mp                     (huS ▸ hd))
      have hmem : (u : Multiset ℕ).count d ∈ v := by
        rw [← huv, wordNext, mem_encode_iff]
        exact ⟨d, huS ▸ hd, Or.inl (by rw [𝓈               , 𝒶                b _ hpos_d hlt_d]; simp)⟩
      exact hvS ▸ 𝒜.mpr                     (𝒱.mpr                hmem)
    have hcnt_v : ∀ x, x ∈ ({0, 2, 3} : Finset ℕ) →
        (v : Multiset ℕ).count x =
          (if x ∈ S then 1 else 0) + (if x = (u : Multiset ℕ).count 1 - b then 1 else 0) +
          (if 0 ∈ S ∧ (u : Multiset ℕ).count 0 = x then 1 else 0) +
          (if 2 ∈ S ∧ (u : Multiset ℕ).count 2 = x then 1 else 0) +
          (if 3 ∈ S ∧ (u : Multiset ℕ).count 3 = x then 1 else 0) := by
      intro x hx023
      have hx_ne1 : x ≠ 1 := by simp only [𝒬                , 𝒦                   ] at hx023; rcases hx023 with rfl | rfl | rfl <;> omega
      have hx_le3 : x ≤ 3 := by simp only [𝒬                , 𝒦                   ] at hx023; rcases hx023 with rfl | rfl | rfl <;> omega
      rw [← huv, wordNext, encode_count_of_one_ge (by omega) (huS ▸ h1_S) hu1 (by omega) hlt_u x]
      rw [if_neg hx_ne1, 𝓯           ]
      have hfilt_eq : (((u : Multiset ℕ).toFinset.erase 1).filter (fun d => (u : Multiset ℕ).count d = x)).card =
          (if 0 ∈ S ∧ (u : Multiset ℕ).count 0 = x then 1 else 0) +
          (if 2 ∈ S ∧ (u : Multiset ℕ).count 2 = x then 1 else 0) +
          (if 3 ∈ S ∧ (u : Multiset ℕ).count 3 = x then 1 else 0) := by
        have hsub : ((u : Multiset ℕ).toFinset.erase 1).filter (fun d => (u : Multiset ℕ).count d = x) =
            ({0, 2, 3} : Finset ℕ).filter (fun d => d ∈ S ∧ (u : Multiset ℕ).count d = x) := by
          ext d
          simp only [𝒞                , 𝒯               , 𝒬                , 𝒦                   , huS]
          constructor
          · rintro ⟨⟨hne1, hdS⟩, hcd⟩
            refine ⟨?_, hdS, hcd⟩
            by_contra hd4
            have : 4 ≤ d := by omega
            rw [hge4_u d hdS this] at hcd
            omega
          · rintro ⟨hd023, hdS, hcd⟩
            exact ⟨⟨by rcases hd023 with rfl | rfl | rfl <;> omega, hdS⟩, hcd⟩
        have h023_card : ∀ (p : ℕ → Prop) [DecidablePred p],
            (({0, 2, 3} : Finset ℕ).filter p).card =
              (if p 0 then 1 else 0) + (if p 2 then 1 else 0) + (if p 3 then 1 else 0) := by
          intro p _
          rw [𝓧                   , 𝓧                   , 𝕤                      ]
          by_cases h0 : p 0 <;> by_cases h2 : p 2 <;> by_cases h3 : p 3 <;>
            simp [h0, h2, h3]
        rw [hsub, h023_card]
      rw [hfilt_eq, huS]
      omega
    have hv0 := hcnt_v 0 (by decide)
    have hv2 := hcnt_v 2 (by decide)
    have hv3 := hcnt_v 3 (by decide)
    have hval_v_nr : k1ValidState delta m0 m2 m3 ((v : Multiset ℕ).count 1 - b)
        ((v : Multiset ℕ).count 0) ((v : Multiset ℕ).count 2) ((v : Multiset ℕ).count 3) = true := hval_v
    simp only [k1ValidState, 𝓍               , decide_eq_true_eq, beq_iff_eq] at hval_v_nr
    dsimp [k1Step]
    have hr_in : ((u : Multiset ℕ).count 1 - b == 1 || ((u : Multiset ℕ).count 1 - b == 0 && m0 == 1) ||
        ((u : Multiset ℕ).count 1 - b == 2 && m2 == 1) || ((u : Multiset ℕ).count 1 - b == 3 && m3 == 1)) = true := by
      have : (u : Multiset ℕ).count 1 - b ≤ 2 := by omega
      rcases (by omega : (u : Multiset ℕ).count 1 - b = 0 ∨ (u : Multiset ℕ).count 1 - b = 1 ∨ (u : Multiset ℕ).count 1 - b = 2) with heq | heq | heq
      · rw [heq] at hr_inS ⊢; simp [m0, hr_inS]
      · rw [heq]; simp
      · rw [heq] at hr_inS ⊢; simp [m2, hr_inS]
    have hc_in : ((m0 == 1 && !((u : Multiset ℕ).count 0 == 1 || ((u : Multiset ℕ).count 0 == 0 && m0 == 1) ||
        ((u : Multiset ℕ).count 0 == 2 && m2 == 1) || ((u : Multiset ℕ).count 0 == 3 && m3 == 1))) ||
        (m2 == 1 && !((u : Multiset ℕ).count 2 == 1 || ((u : Multiset ℕ).count 2 == 0 && m0 == 1) ||
        ((u : Multiset ℕ).count 2 == 2 && m2 == 1) || ((u : Multiset ℕ).count 2 == 3 && m3 == 1))) ||
        (m3 == 1 && !((u : Multiset ℕ).count 3 == 1 || ((u : Multiset ℕ).count 3 == 0 && m0 == 1) ||
        ((u : Multiset ℕ).count 3 == 2 && m2 == 1) || ((u : Multiset ℕ).count 3 == 3 && m3 == 1)))) = false := by
      simp only [k1ValidState, 𝓍               , 𝓼              , decide_eq_true_eq, beq_iff_eq] at hval_u
      have check_d : ∀ d, d ≠ 1 → (d ∈ S → 1 ≤ (u : Multiset ℕ).count d ∧ (u : Multiset ℕ).count d ≤ 3) →
          ((if d ∈ S then 1 else 0) == 1 && !((u : Multiset ℕ).count d == 1 || ((u : Multiset ℕ).count d == 0 && m0 == 1) ||
            ((u : Multiset ℕ).count d == 2 && m2 == 1) || ((u : Multiset ℕ).count d == 3 && m3 == 1))) = false := by
        intro d hd1 hd_bd
        by_cases hdS : d ∈ S
        · have hc_mem := hcd_inS d hdS hd1
          have h13 := hd_bd hdS
          rcases (by omega : (u : Multiset ℕ).count d = 1 ∨ (u : Multiset ℕ).count d = 2 ∨ (u : Multiset ℕ).count d = 3) with hc | hc | hc
          · simp [hdS, hc]
          · rw [hc] at hc_mem; simp [hdS, hc, m2, hc_mem]
          · rw [hc] at hc_mem; simp [hdS, hc, m3, hc_mem]
        · simp [hdS]
      have c0f := check_d 0 (by decide) (fun h0 => by have : m0 = 1 := if_pos h0; omega)
      have c2f := check_d 2 (by decide) (fun h2 => by have : m2 = 1 := if_pos h2; omega)
      have c3f := check_d 3 (by decide) (fun h3 => by have : m3 = 1 := if_pos h3; omega)
      simp only [m0, m2, m3] at c0f c2f c3f
      rw [c0f, c2f, c3f]
      rfl
    simp only [hr_in, hc_in]
    simp only [𝖈            , 𝖊                 , ↓reduceIte]
    have hv0_eq : m0 + (if ((u : Multiset ℕ).count 1 - b == 0) then 1 else 0) = (v : Multiset ℕ).count 0 := by
      rw [hv0]
      have h0_ne : ∀ d ∈ S, (u : Multiset ℕ).count d ≠ 0 :=
        fun d hd => 𝒢.mpr                      (𝒜.mp                     (huS ▸ hd))
      have h0f : ¬ (0 ∈ S ∧ (u : Multiset ℕ).count 0 = 0) := fun ⟨h, c⟩ => h0_ne 0 h c
      have h2f : ¬ (2 ∈ S ∧ (u : Multiset ℕ).count 2 = 0) := fun ⟨h, c⟩ => h0_ne 2 h c
      have h3f : ¬ (3 ∈ S ∧ (u : Multiset ℕ).count 3 = 0) := fun ⟨h, c⟩ => h0_ne 3 h c
      rw [if_neg h0f, if_neg h2f, if_neg h3f, 𝓯           ]
      dsimp only [m0]
      simp only [beq_iff_eq]
      by_cases h : u.count 1 - b = 0
      · simp [h]
      · simp [h, Ne.symm h]
    have hv2_eq : m2 + (if ((u : Multiset ℕ).count 1 - b == 2) then 1 else 0) +
        (if (m0 == 1 && ((u : Multiset ℕ).count 0 == 2)) then 1 else 0) +
        (if (m2 == 1 && ((u : Multiset ℕ).count 2 == 2)) then 1 else 0) +
        (if (m3 == 1 && ((u : Multiset ℕ).count 3 == 2)) then 1 else 0) = (v : Multiset ℕ).count 2 := by
      have hc02 : (if (m0 == 1 && ((u : Multiset ℕ).count 0 == 2)) then 1 else 0) =
          (if 0 ∈ S ∧ (u : Multiset ℕ).count 0 = 2 then 1 else 0) := by
        by_cases h : 0 ∈ S <;> simp [m0, h, beq_iff_eq]
      have hc22 : (if (m2 == 1 && ((u : Multiset ℕ).count 2 == 2)) then 1 else 0) =
          (if 2 ∈ S ∧ (u : Multiset ℕ).count 2 = 2 then 1 else 0) := by
        by_cases h : 2 ∈ S <;> simp [m2, h, beq_iff_eq]
      have hc32 : (if (m3 == 1 && ((u : Multiset ℕ).count 3 == 2)) then 1 else 0) =
          (if 3 ∈ S ∧ (u : Multiset ℕ).count 3 = 2 then 1 else 0) := by
        by_cases h : 3 ∈ S <;> simp [m3, h, beq_iff_eq]
      rw [hv2, hc02, hc22, hc32]
      dsimp only [m2]
      simp only [beq_iff_eq]
      by_cases h : u.count 1 - b = 2
      · simp [h]
      · simp [h, Ne.symm h]
    have hv3_eq : m3 +
        (if (m0 == 1 && ((u : Multiset ℕ).count 0 == 3)) then 1 else 0) +
        (if (m2 == 1 && ((u : Multiset ℕ).count 2 == 3)) then 1 else 0) +
        (if (m3 == 1 && ((u : Multiset ℕ).count 3 == 3)) then 1 else 0) = (v : Multiset ℕ).count 3 := by
      have hc03 : (if (m0 == 1 && ((u : Multiset ℕ).count 0 == 3)) then 1 else 0) =
          (if 0 ∈ S ∧ (u : Multiset ℕ).count 0 = 3 then 1 else 0) := by
        by_cases h : 0 ∈ S <;> simp [m0, h, beq_iff_eq]
      have hc23 : (if (m2 == 1 && ((u : Multiset ℕ).count 2 == 3)) then 1 else 0) =
          (if 2 ∈ S ∧ (u : Multiset ℕ).count 2 = 3 then 1 else 0) := by
        by_cases h : 2 ∈ S <;> simp [m2, h, beq_iff_eq]
      have hc33 : (if (m3 == 1 && ((u : Multiset ℕ).count 3 == 3)) then 1 else 0) =
          (if 3 ∈ S ∧ (u : Multiset ℕ).count 3 = 3 then 1 else 0) := by
        by_cases h : 3 ∈ S <;> simp [m3, h, beq_iff_eq]
      have hne3 : 3 ≠ (u : Multiset ℕ).count 1 - b := by omega
      rw [hv3, hc03, hc23, hc33, if_neg hne3, 𝓯           ]
    rw [hv0_eq, hv2_eq, hv3_eq]
    have hle_exc : delta + (((v : Multiset ℕ).count 0 - m0) + ((v : Multiset ℕ).count 2 - m2) + ((v : Multiset ℕ).count 3 - m3)) ≤ 2 := by
      omega
    have hnr_eq : 2 - delta - (((v : Multiset ℕ).count 0 - m0) + ((v : Multiset ℕ).count 2 - m2) + ((v : Multiset ℕ).count 3 - m3)) =
        (v : Multiset ℕ).count 1 - b := by
      omega
    rw [if_pos hle_exc, hnr_eq, hval_v]
    rfl
  have hs01 := hstep_eq w₀ w₁ rfl hcard0 hk0 hx0g hd4_0 hfin.1.symm hcard1 hx1g hd4_1 h.step01
  have hs12 := hstep_eq w₁ w₂ hfin.1.symm hcard1 hk1 hx1g hd4_1 (hfin.1.trans hfin.2).symm hcard2 hx2g hd4_2 h.step12
  have hs20 := hstep_eq w₂ w₀ (hfin.1.trans hfin.2).symm hcard2 hk2 hx2g hd4_2 rfl hcard0 hx0g hd4_0 h.step20
  have hv0 := hvalid (w₀ : Multiset ℕ) rfl hcard0 hx0g hd4_0
  have hno := noK1Cycle3_true
  simp only [noK1Cycle3, 𝔐               , 𝔁             ] at hno
  have hm0_lt : m0 < 2 := by dsimp [m0]; split_ifs <;> omega
  have hm2_lt : m2 < 2 := by dsimp [m2]; split_ifs <;> omega
  have hm3_lt : m3 < 2 := by dsimp [m3]; split_ifs <;> omega
  have hr0_lt : (w₀ : Multiset ℕ).count 1 - b < 3 := by omega
  have hc0_lt : (w₀ : Multiset ℕ).count 0 < 4 := by
    simp only [k1ValidState, 𝓍               , decide_eq_true_eq, beq_iff_eq] at hv0
    omega
  have hc2_lt : (w₀ : Multiset ℕ).count 2 < 4 := by
    simp only [k1ValidState, 𝓍               , decide_eq_true_eq, beq_iff_eq] at hv0
    omega
  have hc3_lt : (w₀ : Multiset ℕ).count 3 < 4 := by
    simp only [k1ValidState, 𝓍               , decide_eq_true_eq, beq_iff_eq] at hv0
    omega
  have hspec := hno delta hdelta_lt m0 hm0_lt m2 hm2_lt m3 hm3_lt
    ((w₀ : Multiset ℕ).count 1 - b) hr0_lt ((w₀ : Multiset ℕ).count 0) hc0_lt
    ((w₀ : Multiset ℕ).count 2) hc2_lt ((w₀ : Multiset ℕ).count 3) hc3_lt
  rw [if_pos hv0, hs01] at hspec
  dsimp only at hspec
  rw [hs12] at hspec
  dsimp only at hspec
  rw [hs20] at hspec
  simp only [𝓼              , 𝖉                , beq_iff_eq, Prod.mk.injEq] at hspec
  rcases hspec with hfalse | heq
  · simp at hfalse
  · -- w₀ and w₁ have the same counts on 0, 1, 2, 3 and count 1 on d >= 4, so w₀ = w₁ as multisets!
    have hms_eq : (w₀ : Multiset ℕ) = (w₁ : Multiset ℕ) := by
      ext d
      by_cases hd0 : d = 0
      · subst hd0; exact heq.2.1.symm
      · by_cases hd1 : d = 1
        · subst hd1; omega
        · by_cases hd2 : d = 2
          · subst hd2; exact heq.2.2.1.symm
          · by_cases hd3 : d = 3
            · subst hd3; exact heq.2.2.2.symm
            · have hd4 : 4 ≤ d := by omega
              by_cases hdS : d ∈ S
              · rw [hd4_0 d hdS hd4, hd4_1 d hdS hd4]
              · have hc0 : (w₀ : Multiset ℕ).count d = 0 :=
                  𝒩.mpr                      (fun hmem => hdS (𝒜.mpr                     hmem))
                have hc1 : (w₁ : Multiset ℕ).count d = 0 :=
                  𝒩.mpr                      (fun hmem => hdS (by
                    change d ∈ (w₀ : Multiset ℕ).toFinset
                    rw [hfin.1]
                    exact 𝒜.mpr                     hmem))
                rw [hc0, hc1]
    have hw12 : w₁ = w₂ := by rw [← h.step01, ← h.step12, wordNext, wordNext, hms_eq]
    have hw01 : w₀ = w₁ := calc
      w₀ = wordNext b w₂ := h.step20.symm
      _ = wordNext b w₁ := by rw [hw12]
      _ = w₂ := h.step12
      _ = w₁ := hw12.symm
    exact h.ne01 hw01.symm

/-! ## Partition iteration for small-count 3-cycles -/

private def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: t => if a ≤ x then x :: a :: t else a :: insertDesc x t

private def sortDesc : List ℕ → List ℕ
  | [] => []
  | a :: t => insertDesc a (sortDesc t)

private lemma insertDesc_perm (x : ℕ) (l : List ℕ) : (insertDesc x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insertDesc]
  | cons a t ih =>
    dsimp [insertDesc]
    split_ifs
    · exact 𝔹              _
    · exact (𝔎              a ih).trans (𝔸              x a t)

private lemma sortDesc_perm (l : List ℕ) : (sortDesc l).Perm l := by
  induction l with
  | nil => simp [sortDesc]
  | cons a t ih =>
    dsimp [sortDesc]
    exact (insertDesc_perm a (sortDesc t)).trans (𝔎              a ih)

private lemma insertDesc_pairwise {x : ℕ} {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (insertDesc x l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [insertDesc]
  | cons a t ih =>
    dsimp [insertDesc]
    split_ifs with hax
    · refine 𝒹.mpr                  ⟨?_, hl⟩
      intro y hy
      rcases 𝓩.mp             hy with rfl | hyt
      · exact hax
      · exact le_trans ((𝒹.mp                  hl).1 y hyt) hax
    · refine 𝒹.mpr                  ⟨?_, ih (𝒹.mp                  hl).2⟩
      intro y hy
      have hmem : y ∈ x :: t := (insertDesc_perm x t).subset hy
      rcases 𝓩.mp             hmem with rfl | hyt
      · omega
      · exact (𝒹.mp                  hl).1 y hyt

private lemma sortDesc_pairwise (l : List ℕ) : (sortDesc l).Pairwise (· ≥ ·) := by
  induction l with
  | nil => simp [sortDesc]
  | cons a t ih => exact insertDesc_pairwise ih

private lemma pairwise_ge_eq_of_perm : ∀ {l₁ l₂ : List ℕ},
    l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) → l₁.Perm l₂ → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hp => by simp at hp
  | _ :: _, [], _, _, hp => by simp at hp
  | a :: t₁, b :: t₂, hp1, hp2, hp => by
    have ha : a ∈ b :: t₂ := hp.subset (by simp)
    have hb : b ∈ a :: t₁ := hp.symm.subset (by simp)
    have hpw1 := 𝒹.mp                  hp1
    have hpw2 := 𝒹.mp                  hp2
    have hle1 : a ≤ b := by
      rcases 𝓩.mp             ha with rfl | hat
      · exact le_rfl
      · exact hpw2.1 a hat
    have hle2 : b ≤ a := by
      rcases 𝓩.mp             hb with rfl | hbt
      · exact le_rfl
      · exact hpw1.1 b hbt
    have hab : a = b := le_antisymm hle1 hle2
    subst hab
    congr 1
    exact pairwise_ge_eq_of_perm hpw1.2 hpw2.2 (hp.cons_inv)

private lemma sortDesc_eq_of_perm {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂) :
    sortDesc l₁ = sortDesc l₂ := by
  have hp' : (sortDesc l₁).Perm (sortDesc l₂) :=
    (sortDesc_perm l₁).trans (hp.trans (sortDesc_perm l₂).symm)
  exact pairwise_ge_eq_of_perm (sortDesc_pairwise l₁) (sortDesc_pairwise l₂) hp'

private def stepList (m : ℕ) (l : List ℕ) : List ℕ :=
  sortDesc ((if l.length < m then [m - l.length] else []) ++ l.dedup.map (fun v => l.count v))

private def tailStep (l : List ℕ) : List ℕ :=
  sortDesc (1 :: l.dedup.map (fun v => l.count v))

private def genPartsFuel (fuel maxV n : ℕ) : List (List ℕ) :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match n with
    | 0 => [[]]
    | n' + 1 =>
      (𝓒          maxV).flatMap fun i =>
        let v := i + 1
        if v ≤ n' + 1 then
          (genPartsFuel fuel' v (n' + 1 - v)).map (v :: ·)
        else []

private def genPartsAux (maxV n : ℕ) : List (List ℕ) :=
  genPartsFuel (n + 1) maxV n

private lemma mem_genPartsFuel {fuel maxV n : ℕ} (hf : n < fuel) {l : List ℕ}
    (hsum : l.sum = n) (hp : l.Pairwise (· ≥ ·))
    (hpos : ∀ x ∈ l, 1 ≤ x) (hmax : ∀ x ∈ l, x ≤ maxV) :
    l ∈ genPartsFuel fuel maxV n := by
  induction fuel generalizing maxV n l with
  | zero => omega
  | succ fuel' ih =>
    cases n with
    | zero =>
      have hl : l = [] := by
        cases l with
        | nil => rfl
        | cons x xs => have := hpos x (by simp); simp at hsum; omega
      subst hl; simp [genPartsFuel]
    | succ n' =>
      cases l with
      | nil => simp at hsum
      | cons v t =>
        simp only [𝓨            ] at hsum
        have hv1 : 1 ≤ v := hpos v (by simp)
        have hvm : v ≤ maxV := hmax v (by simp)
        have hvle : v ≤ n' + 1 := by omega
        have ht_sum : t.sum = n' + 1 - v := by omega
        have ht_lt : n' + 1 - v < fuel' := by omega
        have ht_pw : t.Pairwise (· ≥ ·) := (𝒹.mp                  hp).2
        have ht_pos : ∀ x ∈ t, 1 ≤ x := fun x hx => hpos x (by simp [hx])
        have ht_max : ∀ x ∈ t, x ≤ v := fun x hx => (𝒹.mp                  hp).1 x hx
        have iht := ih ht_lt ht_sum ht_pw ht_pos ht_max
        dsimp [genPartsFuel]
        simp only [𝔫               , 𝔁             ]
        refine ⟨v - 1, by omega, ?_⟩
        have hv_eq : v - 1 + 1 = v := by omega
        rw [if_pos (by omega)]
        refine 𝔊.mpr            ⟨t, ?_, by simp [hv_eq]⟩
        simpa [hv_eq] using iht

private lemma mem_genPartsAux {maxV n : ℕ} {l : List ℕ}
    (hsum : l.sum = n) (hp : l.Pairwise (· ≥ ·))
    (hpos : ∀ x ∈ l, 1 ≤ x) (hmax : ∀ x ∈ l, x ≤ maxV) :
    l ∈ genPartsAux maxV n :=
  mem_genPartsFuel (Nat.lt_succ_self n) hsum hp hpos hmax

private def checkStepLe10 : Bool :=
  (𝓒          10).all fun i =>
    let m := i + 1
    (genPartsAux m m).all fun p =>
      let p1 := stepList m p
      let p2 := stepList m p1
      let p3 := stepList m p2
      if p3 == p && !(p1 == p) then
        (m == 3 && (p == [3] || p == [2, 1] || p == [1, 1, 1])) ||
        (m == 7 && (p == [4, 2, 1] || p == [4, 1, 1, 1] || p == [3, 3, 1]))
      else true

private lemma checkStepLe10_true : checkStepLe10 = true := by decide

private def checkTailLe5 : Bool :=
  (𝓒          6).all fun m =>
    (genPartsAux m m).all fun t =>
      let t1 := tailStep t
      let t2 := tailStep t1
      let t3 := tailStep t2
      !(t3 == t && !(t1 == t))

private lemma checkTailLe5_true : checkTailLe5 = true := by decide

private lemma sum_ge_of_pairwise_gt {s : List ℕ} (hs : s.Pairwise (· > ·)) (hpos : ∀ x ∈ s, 1 ≤ x) :
    s.length * (s.length + 1) ≤ 2 * s.sum := by
  induction s with
  | nil => simp
  | cons a t ih =>
    have hpw := 𝒹.mp                  hs
    have ha : t.length + 1 ≤ a := by
      have hsub : t.toFinset ⊆ 𝓖          1 a := by
        intro x hx
        rw [𝓜             ]
        exact ⟨hpos x (by simp [𝓋.mp                 hx]), hpw.1 x (𝓋.mp                 hx)⟩
      have hnd : t.Nodup := List.Pairwise.imp (fun h => ne_of_gt h) hpw.2
      have hcard : t.length = t.toFinset.card := (𝕴                           hnd).symm
      have hle := 𝒷                   hsub
      rw [𝔴           ] at hle
      have ha1 : 1 ≤ a := hpos a (by simp)
      omega
    have ih' := ih hpw.2 (fun x hx => hpos x (by simp [hx]))
    simp only [𝓉               , 𝓨            ]
    nlinarith

private lemma pairwise_gt_of_ge_nodup {s : List ℕ} (hge : s.Pairwise (· ≥ ·)) (hnd : s.Nodup) :
    s.Pairwise (· > ·) := by
  induction s with
  | nil => simp
  | cons a t ih =>
    rw [𝒹                 ] at hge ⊢
    rw [𝔮              ] at hnd
    exact ⟨fun x hx => Nat.lt_of_le_of_ne (hge.1 x hx) (fun heq => hnd.1 (heq ▸ hx)),
      ih hge.2 hnd.2⟩

private lemma distinct_pos_sum_ge {l : List ℕ} (hpos : ∀ x ∈ l, 1 ≤ x) :
    l.dedup.length * (l.dedup.length + 1) ≤ 2 * l.sum := by
  let s := sortDesc l.dedup
  have hs_perm : s.Perm l.dedup := sortDesc_perm l.dedup
  have hs_nd : s.Nodup := hs_perm.nodup_iff.mpr (𝓥                l)
  have hs_gt : s.Pairwise (· > ·) := pairwise_gt_of_ge_nodup (sortDesc_pairwise l.dedup) hs_nd
  have hs_pos : ∀ x ∈ s, 1 ≤ x := fun x hx => hpos x (𝓆.mp              (hs_perm.subset hx))
  have hs_bound := sum_ge_of_pairwise_gt hs_gt hs_pos
  have hs_len : s.length = l.dedup.length := hs_perm.length_eq
  rw [hs_len] at hs_bound
  have hs_sum : s.sum ≤ l.sum := by
    rw [hs_perm.sum_eq]
    have hsub : l.dedup.Sublist l := 𝔥                  l
    exact hsub.sum_le_sum (fun _ _ => 𝓴           _)
  omega

private lemma stepList_pos {m : ℕ} {l : List ℕ} (hl : l.sum = m)
    (hpos : ∀ x ∈ l, 1 ≤ x) : ∀ x ∈ stepList m l, 1 ≤ x := by
  intro x hx
  have hx' := (sortDesc_perm _).subset hx
  simp only [𝔯              , 𝔊           , 𝓆             ] at hx'
  rcases hx' with hx1 | ⟨v, hv, rfl⟩
  · split_ifs at hx1 with hlen
    · simp only [𝔣                 ] at hx1; omega
    · simp at hx1
  · exact 𝔦.mpr                  hv

private lemma list_dedup_map_count_sum (l : List ℕ) :
    (l.dedup.map (fun v => l.count v)).sum = l.length := by
  have h1 : ∀ l' : List ℕ, l'.Nodup →
      (l'.map (fun v => l.count v)).sum = ∑ v ∈ l'.toFinset, l.count v := by
    intro l' hnd
    induction l' with
    | nil => simp
    | cons a t ih =>
      rw [𝔮              ] at hnd
      simp only [𝔲            , 𝓨            , 𝕳                 ]
      rw [𝔈                 (by simp [𝓋                , hnd.1]), ih hnd.2]
  rw [h1 l.dedup (𝓥                l)]
  have hfin : l.dedup.toFinset = (l : Multiset ℕ).toFinset := by
    ext v; simp
  rw [hfin]
  have hcnt : ∀ v, l.count v = (l : Multiset ℕ).count v := fun v => (𝓌                  v l).symm
  simp only [hcnt]
  rw [𝒥                             , 𝓙                ]

private lemma stepList_sum {m : ℕ} {l : List ℕ} (hlen : l.length ≤ m) :
    (stepList m l).sum = m := by
  dsimp [stepList]
  rw [(sortDesc_perm _).sum_eq, 𝕵              , list_dedup_map_count_sum]
  split_ifs with hlt <;> simp <;> omega

private lemma stepList_length_le {m : ℕ} {l : List ℕ} :
    (stepList m l).length ≤ 1 + l.dedup.length := by
  dsimp [stepList]
  rw [(sortDesc_perm _).length_eq, 𝔤                 , 𝔰              ]
  split_ifs <;> simp <;> omega

private lemma insertDesc_head_of_le {a : ℕ} {l : List ℕ} (hla : ∀ x ∈ l, x ≤ a) :
    insertDesc a l = a :: l := by
  cases l with
  | nil => simp [insertDesc]
  | cons b t =>
    dsimp [insertDesc]
    rw [if_pos (hla b (by simp))]

private lemma sortDesc_id_of_pairwise {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    sortDesc l = l :=
  pairwise_ge_eq_of_perm (sortDesc_pairwise l) hl (sortDesc_perm l)

private lemma list_dedup_map_perm_of_cons {x : ℕ} {t : List ℕ} (hx : x ∉ t) :
    ((x :: t).dedup.map (fun v => (x :: t).count v)).Perm
      (1 :: t.dedup.map (fun v => t.count v)) := by
  rw [← 𝓪                  ]
  have hxfin : x ∉ (t : Multiset ℕ).toFinset := by simp [hx]
  have hcoe : ∀ l : List ℕ, (l.dedup : Multiset ℕ) = (l : Multiset ℕ).toFinset.val := by
    intro l
    ext a
    rw [𝓌                 ]
    by_cases ha : a ∈ l
    · have ha1 : a ∈ l.dedup := 𝓆.mpr              ha
      have ha2 : a ∈ (l : Multiset ℕ).toFinset.val := 𝓎.mpr              (𝒜.mpr                     ha)
      rw [𝔖                        (𝓥                l) ha1,
        𝓁                            (𝓛            _) ha2]
    · have ha1 : a ∉ l.dedup := fun h => ha (𝓆.mp              h)
      have ha2 : a ∉ (l : Multiset ℕ).toFinset.val := fun h => ha (𝒜.mp                     (𝓎.mp              h))
      rw [𝓑                             ha1, 𝒩.mpr                      ha2]
  rw [show (((x :: t).dedup.map (fun v => (x :: t).count v)) : Multiset ℕ) =
      ((x :: t).dedup : Multiset ℕ).map (fun v => (x :: t).count v) from rfl]
  rw [show ((1 :: t.dedup.map (fun v => t.count v)) : Multiset ℕ) =
      1 ::ₘ (t.dedup : Multiset ℕ).map (fun v => t.count v) from rfl]
  rw [hcoe (x :: t), hcoe t]
  have hcons : ((x :: t : List ℕ) : Multiset ℕ).toFinset = insert x (t : Multiset ℕ).toFinset := by
    ext v; simp
  rw [hcons, 𝓭                           hxfin, 𝓰                ]
  have hxc : (x :: t).count x = 1 := by
    rw [𝖄                   , 𝓑                             hx]
  rw [hxc]
  congr 1
  refine 𝔘                  rfl fun v hv => ?_
  have hne : v ≠ x := fun h => hxfin (h ▸ hv)
  rw [𝖅                     hne.symm]

private lemma stepList_eq_cons_tailStep {m : ℕ} {l t : List ℕ} (hl_len : l.length < m)
    (hl_eq : l = (m - t.sum) :: t) (ht_lt : ∀ x ∈ t, x < m - t.sum)
    (hnext_lt : ∀ x ∈ tailStep t, x ≤ m - l.length) :
    stepList m l = (m - l.length) :: tailStep t := by
  have hx_not : m - t.sum ∉ t := fun hm => Nat.lt_irrefl _ (ht_lt _ hm)
  have hperm := list_dedup_map_perm_of_cons hx_not
  rw [← hl_eq] at hperm
  have hperm2 : ((if l.length < m then [m - l.length] else []) ++ l.dedup.map (fun v => l.count v)).Perm
      ((m - l.length) :: (1 :: t.dedup.map (fun v => t.count v))) := by
    rw [if_pos hl_len]
    exact 𝔎              (m - l.length) hperm
  dsimp [stepList]
  rw [sortDesc_eq_of_perm hperm2]
  change insertDesc (m - l.length) (sortDesc (1 :: t.dedup.map (fun v => t.count v))) =
    (m - l.length) :: tailStep t
  have htail_eq : sortDesc (1 :: t.dedup.map (fun v => t.count v)) = tailStep t := rfl
  rw [htail_eq]
  exact insertDesc_head_of_le hnext_lt

private lemma tailStep_sum_and_len (t : List ℕ) :
    (tailStep t).sum = t.length + 1 ∧ (tailStep t).length = 1 + t.dedup.length := by
  dsimp [tailStep]
  refine ⟨?_, ?_⟩
  · rw [(sortDesc_perm _).sum_eq, 𝓨            , list_dedup_map_count_sum]
    omega
  · rw [(sortDesc_perm _).length_eq, 𝓉               , 𝔰              ]
    omega

private lemma tailStep_pos (t : List ℕ) : ∀ x ∈ tailStep t, 1 ≤ x := by
  intro x hx
  have hx' := (sortDesc_perm _).subset hx
  rcases 𝓩.mp             hx' with rfl | hmem
  · omega
  · simp only [𝔊           , 𝓆             ] at hmem
    rcases hmem with ⟨v, hv, rfl⟩
    exact 𝔦.mpr                  hv

private lemma list_length_le_sum (l : List ℕ) (hl : ∀ x ∈ l, 1 ≤ x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : 1 ≤ a := hl a (by simp)
    have ht : t.length ≤ t.sum := ih (fun x hx => hl x (by simp [hx]))
    simp only [𝓉               , 𝓨            ]
    omega

private lemma tail_dedup_le_three {t : List ℕ} (hpos : ∀ x ∈ t, 1 ≤ x)
    (hdiff : t.sum - t.length ≤ 3) : t.dedup.length ≤ 3 := by
  by_contra hgt
  have hd4 : 4 ≤ t.dedup.length := by omega
  let s := sortDesc t.dedup
  have hs_perm : s.Perm t.dedup := sortDesc_perm t.dedup
  have hs_nd : s.Nodup := hs_perm.nodup_iff.mpr (𝓥                t)
  have hs_gt : s.Pairwise (· > ·) := pairwise_gt_of_ge_nodup (sortDesc_pairwise _) hs_nd
  have hs_pos : ∀ x ∈ s, 1 ≤ x := fun x hx => hpos x (𝓆.mp              (hs_perm.subset hx))
  have hs_ge := sum_ge_of_pairwise_gt hs_gt hs_pos
  have hs_len : 4 ≤ s.length := by rw [hs_perm.length_eq]; exact hd4
  have hsum_diff : s.length * (s.length - 1) ≤ 2 * (s.sum - s.length) := by
    have : s.length * (s.length + 1) = s.length * (s.length - 1) + 2 * s.length := by
      have : 1 ≤ s.length := by omega
      zify [this]; ring
    omega
  have hmap_sum : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → (l.map (· - 1)).sum = l.sum - l.length := by
    intro l hl
    induction l with
    | nil => simp
    | cons a r ih =>
      have ha1 : 1 ≤ a := hl a (by simp)
      have hr : (r.map (· - 1)).sum = r.sum - r.length := ih (fun x hx => hl x (by simp [hx]))
      have hrl : r.length ≤ r.sum := list_length_le_sum r (fun x hx => hl x (by simp [hx]))
      simp only [𝔲            , 𝓨            , 𝓉               ]
      omega
  have hsum_le : s.sum - s.length ≤ t.sum - t.length := by
    rw [← hmap_sum s hs_pos, ← hmap_sum t hpos, (hs_perm.map (· - 1)).sum_eq]
    exact ((𝔥                  t).map (· - 1)).sum_le_sum (fun _ _ => 𝓴           _)
  have hs_len1 : 3 ≤ s.length - 1 := by omega
  have : 12 ≤ s.length * (s.length - 1) := by nlinarith
  omega

private lemma stepList_ge11_false {m : ℕ} (hm : 11 ≤ m) {p₀ p₁ p₂ : List ℕ}
    (hp0_sum : p₀.sum = m) (hp0_pos : ∀ x ∈ p₀, 1 ≤ x) (hp0_pw : p₀.Pairwise (· ≥ ·))
    (h01 : stepList m p₀ = p₁) (h12 : stepList m p₁ = p₂) (h20 : stepList m p₂ = p₀)
    (hne : p₁ ≠ p₀) : False := by
  have hp1_pos : ∀ x ∈ p₁, 1 ≤ x :=
    h01 ▸ stepList_pos hp0_sum hp0_pos
  have hp1_pw : p₁.Pairwise (· ≥ ·) := h01 ▸ sortDesc_pairwise _
  have hp0_len : p₀.length ≤ m := hp0_sum ▸ list_length_le_sum p₀ hp0_pos
  have hp1_sum : p₁.sum = m := h01 ▸ stepList_sum hp0_len
  have hp1_len : p₁.length ≤ m := hp1_sum ▸ list_length_le_sum p₁ hp1_pos
  have hp2_pos : ∀ x ∈ p₂, 1 ≤ x := h12 ▸ stepList_pos hp1_sum hp1_pos
  have hp2_pw : p₂.Pairwise (· ≥ ·) := h12 ▸ sortDesc_pairwise _
  have hlen_le_sum : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := list_length_le_sum
  have hp2_sum : p₂.sum = m := h12 ▸ stepList_sum hp1_len
  have hp2_len : p₂.length ≤ m := hp2_sum ▸ list_length_le_sum p₂ hp2_pos
  have h2K : ∀ l : List ℕ, l.sum = m → (∀ x ∈ l, 1 ≤ x) → 2 * (stepList m l).length < m := by
    intro l hlsum hlpos
    have hd := distinct_pos_sum_ge hlpos
    rw [hlsum] at hd
    have hkl := stepList_length_le (m := m) (l := l)
    have hd_bound : 2 * (1 + l.dedup.length) < m := by
      by_cases hd4 : l.dedup.length ≤ 4
      · omega
      · have hd5 : 5 ≤ l.dedup.length := by omega
        nlinarith
    omega
  have hk0 : 2 * p₀.length < m := h20 ▸ h2K p₂ hp2_sum hp2_pos
  have hk1 : 2 * p₁.length < m := h01 ▸ h2K p₀ hp0_sum hp0_pos
  have hk2 : 2 * p₂.length < m := h12 ▸ h2K p₁ hp1_sum hp1_pos
  have hsplit : ∀ (u v : List ℕ), u.sum = m → 2 * u.length < m → stepList m u = v →
      ∃ t : List ℕ, v = (m - u.length) :: t ∧ t = sortDesc (u.dedup.map (fun x => u.count x)) ∧
        t.sum = u.length ∧ ∀ x ∈ t, x < m - u.length := by
    intro u v husum hu2 huv
    let t := sortDesc (u.dedup.map (fun x => u.count x))
    have ht_sum : t.sum = u.length := by
      dsimp [t]; rw [(sortDesc_perm _).sum_eq, list_dedup_map_count_sum]
    have ht_lt : ∀ x ∈ t, x < m - u.length := by
      intro x hx
      have hx' := (sortDesc_perm _).subset hx
      simp only [𝔊           , 𝓆             ] at hx'
      rcases hx' with ⟨q, _, rfl⟩
      have hcle : u.count q ≤ u.length := 𝖃                   
      omega
    have hv_eq : v = (m - u.length) :: t := by
      rw [← huv]
      dsimp [stepList]
      rw [if_pos (by omega : u.length < m)]
      dsimp [sortDesc]
      exact insertDesc_head_of_le (fun x hx => Nat.le_of_lt (ht_lt x hx))
    exact ⟨t, hv_eq, rfl, ht_sum, ht_lt⟩
  obtain ⟨t1, hp1_eq, _, ht1_sum, ht1_lt⟩ := hsplit p₀ p₁ hp0_sum hk0 h01
  obtain ⟨t2, hp2_eq, _, ht2_sum, ht2_lt⟩ := hsplit p₁ p₂ hp1_sum hk1 h12
  obtain ⟨t0, hp0_eq, _, ht0_sum, ht0_lt⟩ := hsplit p₂ p₀ hp2_sum hk2 h20
  have ht1_len : t1.length + 1 = p₁.length := by rw [hp1_eq, 𝓉               ]
  have ht2_len : t2.length + 1 = p₂.length := by rw [hp2_eq, 𝓉               ]
  have ht0_len : t0.length + 1 = p₀.length := by rw [hp0_eq, 𝓉               ]
  have hnext_tail : ∀ (u v next : List ℕ) (tu : List ℕ),
      u = (m - tu.sum) :: tu → (∀ x ∈ tu, x < m - tu.sum) →
      u.length < m → 2 * u.length < m → stepList m u = v →
      v = (m - u.length) :: next → tailStep tu = next := by
    intro u v next tu hu_eq htu_lt hu_lt hu2 huv hv_eq
    have hts := tailStep_sum_and_len tu
    have hle : ∀ x ∈ tailStep tu, x ≤ m - u.length := by
      intro x hx
      have hpos_x : ∀ y ∈ tailStep tu, 1 ≤ y := tailStep_pos tu
      have hsum_x : x ≤ (tailStep tu).sum := 𝔇                  hx
      have hlen_tu : tu.length + 1 = u.length := by rw [hu_eq, 𝓉               ]
      omega
    have heq := stepList_eq_cons_tailStep hu_lt hu_eq htu_lt hle
    rw [huv, hv_eq] at heq
    exact (List.cons.inj heq).2.symm
  have ht01 : tailStep t0 = t1 :=
    hnext_tail p₀ p₁ t1 t0 (by rw [ht0_sum]; exact hp0_eq) (by rw [ht0_sum]; exact ht0_lt)
      (by omega) hk0 h01 hp1_eq
  have ht12 : tailStep t1 = t2 :=
    hnext_tail p₁ p₂ t2 t1 (by rw [ht1_sum]; exact hp1_eq) (by rw [ht1_sum]; exact ht1_lt)
      (by omega) hk1 h12 hp2_eq
  have ht20 : tailStep t2 = t0 :=
    hnext_tail p₂ p₀ t0 t2 (by rw [ht2_sum]; exact hp2_eq) (by rw [ht2_sum]; exact ht2_lt)
      (by omega) hk2 h20 hp0_eq
  have hlen_le_t : ∀ t : List ℕ, (∀ x ∈ t, 1 ≤ x) → t.length ≤ t.sum := hlen_le_sum
  have ht0_pos : ∀ x ∈ t0, 1 ≤ x := fun x hx => hp0_pos x (by rw [hp0_eq]; simp [hx])
  have ht1_pos : ∀ x ∈ t1, 1 ≤ x := fun x hx => hp1_pos x (by rw [hp1_eq]; simp [hx])
  have ht2_pos : ∀ x ∈ t2, 1 ≤ x := fun x hx => hp2_pos x (by rw [hp2_eq]; simp [hx])
  have d0_le : t0.length ≤ t0.sum := hlen_le_t t0 ht0_pos
  have d1_le : t1.length ≤ t1.sum := hlen_le_t t1 ht1_pos
  have d2_le : t2.length ≤ t2.sum := hlen_le_t t2 ht2_pos
  have hsum_diffs : (t0.sum - t0.length) + (t1.sum - t1.length) + (t2.sum - t2.length) = 3 := by
    omega
  have hd0_le : t0.dedup.length ≤ 3 := tail_dedup_le_three ht0_pos (by omega)
  have hd1_le : t1.dedup.length ≤ 3 := tail_dedup_le_three ht1_pos (by omega)
  have hd2_le : t2.dedup.length ≤ 3 := tail_dedup_le_three ht2_pos (by omega)
  have ht1_len_le : t1.length ≤ 4 := by
    rw [← ht01, (tailStep_sum_and_len t0).2]; omega
  have ht2_len_le : t2.length ≤ 4 := by
    rw [← ht12, (tailStep_sum_and_len t1).2]; omega
  have ht0_len_le : t0.length ≤ 4 := by
    rw [← ht20, (tailStep_sum_and_len t2).2]; omega
  have ht0_sum_le : t0.sum ≤ 5 := by
    rw [← ht20, (tailStep_sum_and_len t2).1]; omega
  have ht0_pw : t0.Pairwise (· ≥ ·) := by
    rw [← ht20]; exact sortDesc_pairwise _
  have ht0_gen : t0 ∈ genPartsAux t0.sum t0.sum :=
    mem_genPartsAux rfl ht0_pw ht0_pos (fun x hx => 𝔇                  hx)
  have hchk := checkTailLe5_true
  simp only [checkTailLe5, 𝔐               , 𝔁             ] at hchk
  have hspec := hchk t0.sum (by omega) t0 ht0_gen
  rw [ht01, ht12, ht20] at hspec
  have hne_t : t1 ≠ t0 := by
    intro heq
    have ht2_eq : t2 = t0 := by rw [← ht12, heq, ht01, heq]
    have hlen_eq : p₀.length = p₁.length := by
      rw [← ht0_len, ← ht1_len, heq]
    have hlen20 : p₂.length = p₀.length := by
      rw [← ht2_len, ← ht0_len, ht2_eq]
    apply hne
    conv_lhs => rw [hp1_eq]
    conv_rhs => rw [hp0_eq]
    rw [hlen20, heq]
  have htrue : (t0 == t0 && !(t1 == t0)) = true := by simp [hne_t]
  rw [htrue] at hspec
  simp at hspec

private lemma stepList_cycle3_spec {m : ℕ} (hm : 1 ≤ m) {p₀ p₁ p₂ : List ℕ}
    (hp0_sum : p₀.sum = m) (hp0_pos : ∀ x ∈ p₀, 1 ≤ x) (hp0_pw : p₀.Pairwise (· ≥ ·))
    (h01 : stepList m p₀ = p₁) (h12 : stepList m p₁ = p₂) (h20 : stepList m p₂ = p₀)
    (hne : p₁ ≠ p₀) :
    (m = 3 ∧ (p₀ = [3] ∨ p₀ = [2, 1] ∨ p₀ = [1, 1, 1])) ∨
    (m = 7 ∧ (p₀ = [4, 2, 1] ∨ p₀ = [4, 1, 1, 1] ∨ p₀ = [3, 3, 1])) := by
  by_cases hm10 : m ≤ 10
  · have hp0_gen : p₀ ∈ genPartsAux m m :=
      mem_genPartsAux hp0_sum hp0_pw hp0_pos (fun x hx => hp0_sum ▸ 𝔇                  hx)
    have hchk := checkStepLe10_true
    simp only [checkStepLe10, 𝔐               , 𝔁             ] at hchk
    have hspec := hchk (m - 1) (by omega) p₀ (by simpa [show m - 1 + 1 = m by omega] using hp0_gen)
    rw [show m - 1 + 1 = m by omega, h01, h12, h20] at hspec
    have hcond : (p₀ == p₀ && !(p₁ == p₀)) = true := by simp [hne]
    rw [hcond, if_pos rfl] at hspec
    simp only [𝓼              , 𝓍               , beq_iff_eq] at hspec
    rcases hspec with ⟨rfl, (rfl | rfl) | rfl⟩ | ⟨rfl, (rfl | rfl) | rfl⟩ <;> simp
  · exact False.elim (stepList_ge11_false (by omega) hp0_sum hp0_pos hp0_pw h01 h12 h20 hne)

/-! ## Connecting `Cycle3` to `stepList` and classifying `m = 7` -/

private def posPartFin (S : Finset ℕ) (s : Multiset ℕ) : List ℕ :=
  sortDesc ((S.sort (· ≤ ·)).filterMap (fun d => if 1 < s.count d then some (s.count d - 1) else none))

private lemma posPartFin_perm (S : Finset ℕ) (s : Multiset ℕ) :
    ((posPartFin S s : List ℕ) : Multiset ℕ) =
      ((S.filter (fun d => 1 < s.count d)).val.map (fun d => s.count d - 1)) := by
  dsimp [posPartFin]
  rw [show ((sortDesc _ : List ℕ) : Multiset ℕ) = _ from
    𝓪.mpr                   (sortDesc_perm _)]
  have hmap : (((S.sort (· ≤ ·)).filterMap (fun d => if 1 < s.count d then some (s.count d - 1) else none)) : Multiset ℕ) =
      (((S.sort (· ≤ ·)).filter (fun d => decide (1 < s.count d))).map (fun d => s.count d - 1) : List ℕ) := by
    congr 1
    induction (S.sort (· ≤ ·)) with
    | nil => simp
    | cons a t ih =>
      simp only [𝕿                  , 𝕾               ]
      by_cases ha : 1 < s.count a
      · simp [ha, ih]
      · simp [ha, ih]
  rw [hmap]
  have hcoe : (((S.sort (· ≤ ·)).filter (fun d => decide (1 < s.count d)) : List ℕ) : Multiset ℕ) =
      (S.filter (fun d => 1 < s.count d)).val := by
    have h1 : (((S.sort (· ≤ ·)) : List ℕ) : Multiset ℕ) = S.val := S.sort_eq (· ≤ ·)
    rw [← 𝕌                  , h1]
    exact (𝓠                 _ _).symm
  rw [← 𝓳               , hcoe]
  rw [𝓠                ]

private lemma posPartFin_props {b : ℕ} (hb : 5 ≤ b) {u v : List ℕ}
    (hu_lt : ∀ d ∈ (u : Multiset ℕ).toFinset, (u : Multiset ℕ).count d < b)
    (hS : (u : Multiset ℕ).toFinset = (v : Multiset ℕ).toFinset)
    (huv : wordNext b u = v) :
    let S := (u : Multiset ℕ).toFinset
    let p := posPartFin S (u : Multiset ℕ)
    p.Pairwise (· ≥ ·) ∧ (∀ x ∈ p, 1 ≤ x) ∧
      ((u : Multiset ℕ).card = 2 * S.card → p.sum = S.card ∧ posPartFin S (v : Multiset ℕ) = stepList S.card p) := by
  intro S p
  refine ⟨sortDesc_pairwise _, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ (p : Multiset ℕ) := 𝒱.mpr                hx
    rw [posPartFin_perm S (u : Multiset ℕ), 𝓗               ] at hx'
    rcases hx' with ⟨d, hd, rfl⟩
    have hd' : d ∈ S.filter (fun d => 1 < (u : Multiset ℕ).count d) := hd
    have := (𝒞.mp                 hd').2
    omega
  · intro hcard
    have hsum_eq : ∑ d ∈ S, ((u : Multiset ℕ).count d - 1) = S.card := by
      have h1 : ∀ d ∈ S, (u : Multiset ℕ).count d = ((u : Multiset ℕ).count d - 1) + 1 := by
        intro d hd
        have := 𝒰                  (𝒢.mpr                      (𝒜.mp                     hd))
        omega
      have htot : ∑ d ∈ S, (u : Multiset ℕ).count d = 2 * S.card := by
        rw [𝒥                             , hcard]
      rw [𝒾                rfl h1, 𝓅                     ] at htot
      simp only [𝔍               , smul_eq_mul, mul_one] at htot
      change ∑ d ∈ S, ((u : Multiset ℕ).count d - 1) + S.card = 2 * S.card at htot
      omega
    have hp_sum : p.sum = S.card := by
      rw [← 𝔅               , posPartFin_perm S (u : Multiset ℕ)]
      have hsplit : ∑ d ∈ S, ((u : Multiset ℕ).count d - 1) =
          ∑ d ∈ S.filter (fun d => 1 < (u : Multiset ℕ).count d), ((u : Multiset ℕ).count d - 1) +
          ∑ d ∈ S.filter (fun d => ¬ 1 < (u : Multiset ℕ).count d), ((u : Multiset ℕ).count d - 1) := by
        exact (𝕕                                    S (fun d => 1 < (u : Multiset ℕ).count d) _).symm
      have hzero : ∑ d ∈ S.filter (fun d => ¬ 1 < (u : Multiset ℕ).count d), ((u : Multiset ℕ).count d - 1) = 0 := by
        refine 𝔞                  fun d hd => ?_
        have := (𝒞.mp                 hd).2
        omega
      rw [hzero, 𝓯           ] at hsplit
      rw [← hsum_eq, hsplit]
      rfl
    refine ⟨hp_sum, ?_⟩
    -- Now prove posPartFin S v = stepList S.card p
    -- Notice: for every x in S, v.count x - 1 = #{d in S : u.count d = x}!
    have hv_cnt : ∀ x ∈ S, (v : Multiset ℕ).count x - 1 = (S.filter (fun d => (u : Multiset ℕ).count d = x)).card := by
      intro x hx
      rw [← huv, wordNext, encode_count_of_all_lt (by omega) hu_lt x, if_pos hx]
      dsimp only [S]
      omega
    -- Compare multisets!
    dsimp only [posPartFin, stepList]
    refine pairwise_ge_eq_of_perm (sortDesc_pairwise _) (sortDesc_pairwise _) ?_
    rw [← 𝓪                  ]
    change ((posPartFin S (v : Multiset ℕ) : List ℕ) : Multiset ℕ) = ((stepList S.card p : List ℕ) : Multiset ℕ)
    rw [posPartFin_perm S (v : Multiset ℕ)]
    dsimp [stepList]
    rw [show ((sortDesc _ : List ℕ) : Multiset ℕ) = _ from 𝓪.mpr                   (sortDesc_perm _)]
    have hp_len : p.length = (S.filter (fun d => 1 < (u : Multiset ℕ).count d)).card := by
      have := congrArg 𝔀             (posPartFin_perm S (u : Multiset ℕ))
      simpa [← 𝓠                ] using this
    have hz_card : (S.filter (fun d => (u : Multiset ℕ).count d = 1)).card = S.card - p.length := by
      rw [hp_len]
      have heq : S.filter (fun d => (u : Multiset ℕ).count d = 1) =
          S.filter (fun d => ¬ 1 < (u : Multiset ℕ).count d) := by
        ext d
        simp only [𝒞                ]
        constructor
        · rintro ⟨hd, hc⟩; exact ⟨hd, by omega⟩
        · rintro ⟨hd, hc⟩
          have hcpos := 𝒰                  (𝒢.mpr                      (𝒜.mp                     hd))
          exact ⟨hd, by omega⟩
      rw [heq]
      have := 𝓘                                      (s := S) (fun d => 1 < (u : Multiset ℕ).count d)
      omega
    have hin_S : ∀ x, x ∈ S.filter (fun x => 1 < (v : Multiset ℕ).count x) ↔
        (x = 1 ∧ p.length < S.card) ∨ (∃ k ∈ p.dedup, x = k + 1) := by
      intro x
      constructor
      · intro hx
        have hxS := (𝒞.mp                 hx).1
        have hxv := (𝒞.mp                 hx).2
        rw [← huv, wordNext, encode_count_of_all_lt (by omega) hu_lt x, if_pos hxS] at hxv
        have hpos : 0 < (S.filter (fun d => (u : Multiset ℕ).count d = x)).card := by
          dsimp only [S] at hxv ⊢; omega
        obtain ⟨d, hd⟩ := 𝒴.mp               hpos
        have hdS := (𝒞.mp                 hd).1
        have hdc := (𝒞.mp                 hd).2
        by_cases hx1 : x = 1
        · left
          refine ⟨hx1, ?_⟩
          have hpos_z : 0 < (S.filter (fun d => (u : Multiset ℕ).count d = 1)).card :=
            𝒴.mpr               ⟨d, 𝒞.mpr                 ⟨hdS, hx1 ▸ hdc⟩⟩
          omega
        · right
          have hd_gt1 : 1 < (u : Multiset ℕ).count d := by
            have := 𝒰                  (𝒢.mpr                      (𝒜.mp                     hdS))
            omega
          refine ⟨(u : Multiset ℕ).count d - 1, ?_, by omega⟩
          rw [𝓆             , ← 𝒱               , posPartFin_perm S (u : Multiset ℕ), 𝓗               ]
          exact ⟨d, 𝓎.mpr              (𝒞.mpr                 ⟨hdS, hd_gt1⟩), rfl⟩
      · rintro (⟨rfl, hlt⟩ | ⟨k, hk, rfl⟩)
        · have hpos_z : 0 < (S.filter (fun d => (u : Multiset ℕ).count d = 1)).card := by omega
          obtain ⟨d, hd⟩ := 𝒴.mp               hpos_z
          have hdS := (𝒞.mp                 hd).1
          have hdc := (𝒞.mp                 hd).2
          have h1mem : 1 ∈ S := by
            have hmem : 1 ∈ v := by
              rw [← huv, wordNext, mem_encode_iff]
              exact ⟨d, hdS, Or.inl (by rw [𝓈               , hdc, 𝒶                b 1 (by omega) (by omega)]; simp)⟩
            dsimp only [S]; rw [hS]; exact 𝒜.mpr                     (𝒱.mpr                hmem)
          refine 𝒞.mpr                 ⟨h1mem, ?_⟩
          rw [← huv, wordNext, encode_count_of_all_lt (by omega) hu_lt 1, if_pos h1mem]
          dsimp only [S] at hpos_z ⊢
          omega
        · rw [𝓆             , ← 𝒱               , posPartFin_perm S (u : Multiset ℕ), 𝓗               ] at hk
          rcases hk with ⟨d, hd, hdk⟩
          have hd' := 𝒞.mp                 (𝓎.mp              hd)
          have hdS := hd'.1
          have hdgt := hd'.2
          have hcmem : (u : Multiset ℕ).count d ∈ v := by
            rw [← huv, wordNext, mem_encode_iff]
            exact ⟨d, hdS, Or.inl (by rw [𝓈               , 𝒶                b _ (by omega) (hu_lt d hdS)]; simp)⟩
          have hk1S : k + 1 ∈ S := by
            have : k + 1 = (u : Multiset ℕ).count d := by omega
            dsimp only [S]; rw [this, hS]; exact 𝒜.mpr                     (𝒱.mpr                hcmem)
          refine 𝒞.mpr                 ⟨hk1S, ?_⟩
          rw [← huv, wordNext, encode_count_of_all_lt (by omega) hu_lt (k + 1), if_pos hk1S]
          have : d ∈ S.filter (fun d => (u : Multiset ℕ).count d = k + 1) :=
            𝒞.mpr                 ⟨hdS, by omega⟩
          have := 𝒴.mpr               ⟨d, this⟩
          dsimp only [S] at this ⊢
          omega
    have hcount_map : ∀ k ∈ p.dedup, p.count k = (S.filter (fun d => (u : Multiset ℕ).count d = k + 1)).card := by
      intro k hk
      rw [← 𝓌                 , posPartFin_perm S (u : Multiset ℕ)]
      have h1 : ∀ m' : Multiset ℕ, (m'.map (fun d => (u : Multiset ℕ).count d - 1)).count k =
          (m'.filter (fun d => (u : Multiset ℕ).count d - 1 = k)).card := by
        intro m'; induction m' using 𝕆                     with
        | empty => simp
        | cons a s ih =>
          simp only [𝓰                , 𝕊                   ]
          by_cases ha : (u : Multiset ℕ).count a - 1 = k
          · rw [if_pos ha, ha, 𝓱                       , 𝕒                ,
              𝕏                      , ih, 𝔵           ]
          · rw [if_neg ha, 𝓮                         (Ne.symm ha), 𝔾                , ih]
      rw [h1, ← 𝓠                , 𝓿                   ]
      have hk1 : 1 ≤ k := by
        rw [𝓆             , ← 𝒱               , posPartFin_perm S (u : Multiset ℕ), 𝓗               ] at hk
        rcases hk with ⟨d, hd, rfl⟩
        have := (𝒞.mp                 (𝓎.mp              hd)).2; omega
      refine congrArg 𝕲           (by
        ext d
        simp only [𝒞                ]
        exact ⟨fun ⟨hd, _, hsub⟩ => ⟨hd, by omega⟩, fun ⟨hd, hsub⟩ => ⟨hd, by omega, by omega⟩⟩)
    let V1 : Finset ℕ := (if p.length < S.card then {1} else ∅) ∪ (p.dedup.toFinset.image (· + 1))
    have hV1_eq : S.filter (fun x => 1 < (v : Multiset ℕ).count x) = V1 := by
      ext x
      rw [hin_S x]
      simp only [V1, 𝓣               , 𝓶               , 𝓋                ]
      split_ifs with hlt <;> simp [hlt, eq_comm]
    have hdisj : Disjoint (if p.length < S.card then ({1} : Finset ℕ) else ∅) (p.dedup.toFinset.image (· + 1)) := by
      rw [𝓂                   ]
      intro x hx1 hx2
      simp only [𝓶               , 𝓋                ] at hx2
      rcases hx2 with ⟨k, hk, rfl⟩
      have hk1 : 1 ≤ k := by
        rw [𝓆             , ← 𝒱               , posPartFin_perm S (u : Multiset ℕ), 𝓗               ] at hk
        rcases hk with ⟨d, hd, rfl⟩
        have := (𝒞.mp                 (𝓎.mp              hd)).2; omega
      split_ifs at hx1 <;> simp only [𝒦                   , 𝕙                  ] at hx1 <;> omega
    rw [← 𝓠                , hV1_eq]
    dsimp [V1]
    rw [← 𝕩                         _ _ hdisj, 𝕨                   , 𝕄               , ← 𝕎               ]
    congr 1
    · split_ifs with hlt
      · simp only [𝕗                   , 𝕂                     ]
        have h1S : 1 ∈ S := by
          have : 1 ∈ S.filter (fun x => 1 < (v : Multiset ℕ).count x) := by
            rw [hV1_eq]; exact 𝓣.mpr                (Or.inl (by simp [hlt]))
          exact (𝒞.mp                 this).1
        rw [hv_cnt 1 h1S, hz_card]
        rfl
      · simp
    · have hinj : 𝕓                  (· + 1 : ℕ → ℕ) := fun a b h => Nat.succ_inj.mp h
      have himg : (p.dedup.toFinset.image (· + 1)).val = p.dedup.toFinset.val.map (· + 1) := by
        rw [𝕡                         (fun a _ b _ h => hinj h)]
      rw [himg, 𝕃               ]
      have hnd_coe : p.dedup.toFinset.val = (p.dedup : Multiset ℕ) := by
        ext x
        rw [𝓌                 ]
        by_cases hx : x ∈ p.dedup
        · rw [𝔖                        (𝓥                p) hx,
            𝓁                            (𝓛            _) (𝓎.mpr              (𝓋.mpr                 hx))]
        · rw [𝓑                             hx,
            𝒩.mpr                      (fun hm => hx (𝓋.mp                 (𝓎.mp              hm)))]
      rw [hnd_coe, ← 𝓳               ]
      refine 𝔘                  rfl fun k hk => ?_
      have hkS : k + 1 ∈ S := by
        have : k + 1 ∈ S.filter (fun x => 1 < (v : Multiset ℕ).count x) := by
          rw [hV1_eq]; exact 𝓣.mpr                (Or.inr (𝓶.mpr                ⟨k, 𝓋.mpr                 hk, rfl⟩))
        exact (𝒞.mp                 this).1
      rw [𝓫                  , hv_cnt (k + 1) hkS, hcount_map k hk]

private def canonBase : Fin 3 → Multiset ℕ
  | 0 => {1, 1, 1, 1, 2, 2, 2, 2, 3, 4, 5, 5}
  | 1 => {1, 1, 1, 1, 1, 2, 2, 3, 4, 4, 4, 5}
  | 2 => {1, 1, 1, 1, 1, 2, 2, 3, 3, 4, 5, 5}

private lemma canonBase_toFinset (k : Fin 3) :
    (canonBase k).toFinset = {1, 2, 3, 4, 5} := by
  fin_cases k <;> decide

private lemma canonBase_count_lt (k : Fin 3) (d : ℕ) : (canonBase k).count d ≤ 5 := by
  fin_cases k <;> dsimp [canonBase] <;>
    by_cases h1 : d = 1 <;> by_cases h2 : d = 2 <;> by_cases h3 : d = 3 <;>
    by_cases h4 : d = 4 <;> by_cases h5 : d = 5 <;> simp_all

private lemma canonBase_mem_bounds (k : Fin 3) {d : ℕ} (hd : d ∈ canonBase k) :
    1 ≤ d ∧ d ≤ 5 := by
  have hmem : d ∈ ({1, 2, 3, 4, 5} : Finset ℕ) := (canonBase_toFinset k) ▸ 𝒜.mpr                     hd
  simp only [𝒬                , 𝒦                   ] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl <;> omega

private def canonWord (b : ℕ) (k : Fin 3) (P : Finset ℕ) : List ℕ :=
  encode b (canonBase k + P.val)

private lemma canonWord_ms {b : ℕ} (hb : 6 ≤ b) (k : Fin 3) {P : Finset ℕ}
    (hPsub : P ⊆ insert 0 (𝓖          6 b)) (hPcard : P.card = 2) :
    (canonWord b k P : Multiset ℕ) = canonBase (k + 1) + P.val := by
  dsimp [canonWord]
  have hdisj : Disjoint (canonBase k).toFinset P := by
    rw [canonBase_toFinset, 𝓂                   ]
    intro d hd1 hd2
    have hd2' := hPsub hd2
    simp only [𝒬                , 𝓜             ] at hd2'
    simp only [𝒬                , 𝒦                   ] at hd1
    rcases hd1 with rfl | rfl | rfl | rfl | rfl <;> omega
  have hlt : ∀ d ∈ (canonBase k + P.val).toFinset, (canonBase k + P.val).count d < b := by
    intro d hd
    rw [𝒽                 ]
    by_cases hdB : d ∈ canonBase k
    · have hdP : d ∉ P.val := fun hmem => 𝓂.mp                    hdisj (𝒜.mpr                     hdB) hmem
      rw [𝒩.mpr                      hdP]
      have := canonBase_count_lt k d
      omega
    · have hdP : P.val.count d ≤ 1 := 𝕁.mp                               (𝓛            P) d
      rw [𝒩.mpr                      hdB]
      omega
  have hfin : (canonBase k + P.val).toFinset = {1, 2, 3, 4, 5} ∪ P := by
    ext d
    simp only [𝒜                    , 𝓲               , 𝓣               , ← canonBase_toFinset k]
    rfl
  ext x
  rw [encode_count_of_all_lt (by omega) hlt x, hfin]
  have hx_split : (if x ∈ ({1, 2, 3, 4, 5} : Finset ℕ) ∪ P then 1 else 0) =
      (if x ∈ ({1, 2, 3, 4, 5} : Finset ℕ) then 1 else 0) + (if x ∈ P then 1 else 0) := by
    have hdisj5 : Disjoint ({1, 2, 3, 4, 5} : Finset ℕ) P := canonBase_toFinset k ▸ hdisj
    by_cases h1 : x ∈ ({1, 2, 3, 4, 5} : Finset ℕ) <;> by_cases h2 : x ∈ P
    · exfalso; exact 𝓂.mp                    hdisj5 h1 h2
    · rw [if_pos (𝕝                     P h1), if_pos h1, if_neg h2]
    · rw [if_pos (𝕜                      _ h2), if_neg h1, if_pos h2]
    · rw [if_neg (fun hm => (𝓣.mp                hm).elim h1 h2), if_neg h1, if_neg h2]
  have hfilt_split : (({1, 2, 3, 4, 5} ∪ P).filter (fun d => (canonBase k + P.val).count d = x)).card =
      (({1, 2, 3, 4, 5} : Finset ℕ).filter (fun d => (canonBase k).count d = x)).card +
      (if x = 1 then 2 else 0) := by
    have hdisj5 : Disjoint ({1, 2, 3, 4, 5} : Finset ℕ) P := canonBase_toFinset k ▸ hdisj
    rw [𝕣                  , 𝕬                             (𝕧                              (𝒵                    _ _) (𝕦                               (𝒵                    _ _) hdisj5))]
    congr 1
    · congr 1
      ext d
      simp only [𝒞                ]
      refine and_congr_right fun hd => ?_
      have hdP : d ∉ P.val := fun hmem => 𝓂.mp                    hdisj5 hd hmem
      rw [𝒽                 , 𝒩.mpr                      hdP, 𝓯           ]
    · by_cases hx1 : x = 1
      · subst hx1
        have hPeq : P.filter (fun d => (canonBase k + P.val).count d = 1) = P := by
          ext d
          simp only [𝒞                ]
          refine ⟨fun h => h.1, fun hd => ⟨hd, ?_⟩⟩
          have hdB : d ∉ canonBase k := fun hmem => 𝓂.mp                    hdisj (𝒜.mpr                     hmem) hd
          rw [𝒽                 , 𝒩.mpr                      hdB, 𝓻           ,
            𝓁                            (𝓛            P) hd]
        rw [hPeq, hPcard, if_pos rfl]
      · have hPeq : P.filter (fun d => (canonBase k + P.val).count d = x) = ∅ := by
          rw [𝒲                         ]
          intro d hd
          have hdB : d ∉ canonBase k := fun hmem => 𝓂.mp                    hdisj (𝒜.mpr                     hmem) hd
          rw [𝒽                 , 𝒩.mpr                      hdB, 𝓻           ,
            𝓁                            (𝓛            P) hd]
          exact fun h => hx1 h.symm
        rw [hPeq, 𝔢                , if_neg hx1]
  rw [hx_split, hfilt_split]
  have hP_count : (if x ∈ P then 1 else 0) = P.val.count x := by
    by_cases hxP : x ∈ P
    · rw [if_pos hxP, 𝓁                            (𝓛            P) hxP]
    · rw [if_neg hxP, 𝒩.mpr                      hxP]
  rw [𝒽                 , hP_count]
  suffices h : (if x ∈ ({1, 2, 3, 4, 5} : Finset ℕ) then 1 else 0) +
      (({1, 2, 3, 4, 5} : Finset ℕ).filter (fun d => (canonBase k).count d = x)).card +
      (if x = 1 then 2 else 0) =
      (canonBase (k + 1)).count x by omega
  have h_out : ∀ k' : Fin 3, x ∉ ({1, 2, 3, 4, 5} : Finset ℕ) →
      (canonBase k').count x = 0 := by
    intro k' hx
    exact 𝒩.mpr                      (fun hmem => hx ((canonBase_toFinset k') ▸ 𝒜.mpr                     hmem))
  have h_filt_out : ∀ k' : Fin 3, x ∉ ({1, 2, 3, 4, 5} : Finset ℕ) →
      (({1, 2, 3, 4, 5} : Finset ℕ).filter (fun d => (canonBase k').count d = x)).card = 0 := by
    intro k' hx
    rw [𝒻                  , 𝒲                         ]
    intro d hd hcd
    apply hx
    have hmem : (canonBase k').count d ∈ ({1, 2, 3, 4, 5} : Finset ℕ) := by
      fin_cases k' <;>
        (simp only [𝒬                , 𝒦                   ] at hd;
         rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide)
    exact hcd ▸ hmem
  by_cases hx : x ∈ ({1, 2, 3, 4, 5} : Finset ℕ)
  · clear h_out h_filt_out
    simp only [𝒬                , 𝒦                   ] at hx
    fin_cases k <;> rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide
  · have hx1 : x ≠ 1 := fun h1 => hx (by rw [h1]; decide)
    rw [if_neg hx, h_filt_out k hx, if_neg hx1, h_out (k + 1) hx]

private lemma canonWord_next {b : ℕ} (hb : 6 ≤ b) (k : Fin 3) {P : Finset ℕ}
    (hPsub : P ⊆ insert 0 (𝓖          6 b)) (hPcard : P.card = 2) :
    wordNext b (canonWord b k P) = canonWord b (k + 1) P := by
  dsimp [wordNext]
  rw [canonWord_ms hb k hPsub hPcard]
  rfl

private lemma digits_getLast_ne_zero {b n : ℕ} (hb : 1 < b) (hn : n ≠ 0) :
    (𝒪          b n).getLast (𝓓.mpr                             hn) ≠ 0 := by
  induction n using 𝔗                       with
  | h n ih =>
    by_cases hlt : n < b
    · simp [𝒶                b n hn hlt, hn]
    · have hge : b ≤ n := by omega
      have hq0 : n / b ≠ 0 := Nat.ne_of_gt (𝔒           hge (by omega))
      have hqlt : n / b < n := 𝔱               (𝒰                  hn) hb
      have ihq := ih (n / b) hqlt hq0
      have hne : 𝒪          b (n / b) ≠ [] := 𝓓.mpr                             hq0
      simp only [𝓽               hb (𝒰                  hn)]
      rw [𝕼                 hne]
      exact ihq

private lemma encode_headD_ne_zero {b : ℕ} (hb : 1 < b) {s : Multiset ℕ} (hs : s ≠ 0) :
    (encode b s).headD 0 ≠ 0 := by
  have hne_fin : s.toFinset.Nonempty := by
    obtain ⟨d, hd⟩ := 𝔉                              hs
    exact ⟨d, 𝒜.mpr                     hd⟩
  have hne_sort : (s.toFinset.sort (· ≤ ·)) ≠ [] := by
    intro hnil
    obtain ⟨d, hd⟩ := hne_fin
    have : d ∈ s.toFinset.sort (· ≤ ·) := (𝔑               _).mpr hd
    rw [hnil] at this
    simp at this
  cases hsort : s.toFinset.sort (· ≤ ·) with
  | nil => exact False.elim (hne_sort hsort)
  | cons d0 rest =>
    have hd0 : d0 ∈ s.toFinset := (𝔑               _).mp (by rw [hsort]; simp)
    have hcpos : s.count d0 ≠ 0 := 𝒢.mpr                      (𝒜.mp                     hd0)
    have hdig_ne : 𝒪          b (s.count d0) ≠ [] := 𝓓.mpr                             hcpos
    have hlast := digits_getLast_ne_zero hb hcpos
    dsimp [encode]
    rw [hsort, 𝔩                ]
    cases hrev : (𝒪          b (s.count d0)).reverse with
    | nil =>
      have : (𝒪          b (s.count d0)) = [] := by simpa using congrArg 𝕶            hrev
      exact False.elim (hdig_ne this)
    | cons a t =>
      simp only [𝖇               , 𝕺              ]
      have ha_last : a = (𝒪          b (s.count d0)).getLast hdig_ne := by
        have := 𝕻                  (l := 𝒪          b (s.count d0))
        rw [hrev] at this
        simpa [𝕽                             hdig_ne] using this
      rw [ha_last]
      exact hlast

private lemma canonBase_inj {k₁ k₂ : Fin 3} (h4 : (canonBase k₁).count 4 = (canonBase k₂).count 4)
    (h3 : (canonBase k₁).count 3 = (canonBase k₂).count 3) : k₁ = k₂ := by
  fin_cases k₁ <;> fin_cases k₂ <;> simp_all [canonBase]

private lemma canonWord_mem {b : ℕ} (hb : 6 ≤ b) (k : Fin 3) {P : Finset ℕ}
    (hPsub : P ⊆ insert 0 (𝓖          6 b)) (hPcard : P.card = 2) :
    canonWord b k P ∈ numeralPoints b := by
  have hs_ne : canonBase k + P.val ≠ 0 := by
    intro h0
    have h1 : 1 ∈ canonBase k + P.val := 𝓲.mpr                (Or.inl (by fin_cases k <;> decide))
    rw [h0] at h1
    simp at h1
  refine ⟨encode_headD_ne_zero (by omega) hs_ne, ?_, ?_, ?_⟩
  · refine encode_mem_lt (by omega) ?_
    intro d hd
    rcases 𝓲.mp                hd with hdB | hdP
    · have := canonBase_mem_bounds k hdB; omega
    · have hd' := hPsub hdP
      simp only [𝒬                , 𝓜             ] at hd'
      rcases hd' with rfl | ⟨_, hdb⟩ <;> omega
  · show (wordNext b)^[3] (canonWord b k P) = canonWord b k P
    simp only [𝓸                    , 𝓷                    , 𝓫                  , id_eq]
    rw [canonWord_next hb k hPsub hPcard, canonWord_next hb (k + 1) hPsub hPcard,
      canonWord_next hb (k + 1 + 1) hPsub hPcard]
    have hk3 : k + 1 + 1 + 1 = k := by fin_cases k <;> rfl
    rw [hk3]
  · rw [canonWord_next hb k hPsub hPcard]
    intro heq
    have hm := congrArg (fun l : List ℕ => (l : Multiset ℕ)) heq
    rw [canonWord_ms hb (k + 1) hPsub hPcard, canonWord_ms hb k hPsub hPcard] at hm
    have h4 : (canonBase (k + 1 + 1)).count 4 = (canonBase (k + 1)).count 4 := by
      have := congrArg (𝓺              4) hm
      simpa [𝒽                 ] using this
    have h3 : (canonBase (k + 1 + 1)).count 3 = (canonBase (k + 1)).count 3 := by
      have := congrArg (𝓺              3) hm
      simpa [𝒽                 ] using this
    have hk_eq := canonBase_inj h4 h3
    have hk_ne : k + 1 + 1 ≠ k + 1 := by fin_cases k <;> decide
    exact hk_ne hk_eq

private lemma canonWord_injOn {b : ℕ} (hb : 6 ≤ b) :
    Set.InjOn (fun kp : Fin 3 × Finset ℕ => canonWord b kp.1 kp.2)
      {kp | kp.2 ⊆ insert 0 (𝓖          6 b) ∧ kp.2.card = 2} := by
  rintro ⟨k₁, P₁⟩ ⟨hP1s, hP1c⟩ ⟨k₂, P₂⟩ ⟨hP2s, hP2c⟩ heq
  have hm : (canonWord b k₁ P₁ : Multiset ℕ) = (canonWord b k₂ P₂ : Multiset ℕ) :=
    congrArg (fun l : List ℕ => (l : Multiset ℕ)) heq
  rw [canonWord_ms hb k₁ hP1s hP1c, canonWord_ms hb k₂ hP2s hP2c] at hm
  have hP_eq : P₁ = P₂ := by
    have hfin := congrArg 𝕀                 hm
    have hext : ∀ (j : Fin 3) (P : Finset ℕ), P ⊆ insert 0 (𝓖          6 b) →
        (canonBase j + P.val).toFinset \ {1, 2, 3, 4, 5} = P := by
      intro j P hPs
      ext d
      rw [𝒸               , 𝒜                    , 𝓲               ]
      constructor
      · rintro ⟨hd | hd, hnot⟩
        · exfalso; apply hnot
          exact (canonBase_toFinset j) ▸ 𝒜.mpr                     hd
        · exact hd
      · intro hd
        refine ⟨Or.inr hd, fun hm => ?_⟩
        have hd' := hPs hd
        simp only [𝒬                , 𝓜             ] at hd'
        simp only [𝒬                , 𝒦                   ] at hm
        rcases hd' with hd0 | ⟨_, _⟩ <;> rcases hm with hm1 | hm2 | hm3 | hm4 | hm5 <;> omega
    rw [← hext (k₁ + 1) P₁ hP1s, ← hext (k₂ + 1) P₂ hP2s, hfin]
  subst hP_eq
  have h4 : (canonBase (k₁ + 1)).count 4 = (canonBase (k₂ + 1)).count 4 := by
    have := congrArg (𝓺              4) hm
    simpa [𝒽                 ] using this
  have h3 : (canonBase (k₁ + 1)).count 3 = (canonBase (k₂ + 1)).count 3 := by
    have := congrArg (𝓺              3) hm
    simpa [𝒽                 ] using this
  have hk_eq : k₁ + 1 = k₂ + 1 := canonBase_inj h4 h3
  have hk_eq' : k₁ = k₂ := by fin_cases k₁ <;> fin_cases k₂ <;> simp_all
  simp [hk_eq']

private lemma cycle3_mem_canon {b : ℕ} {w₀ w₁ w₂ : List ℕ} (h : Cycle3 b w₀ w₁ w₂) :
    6 ≤ b ∧ ∃ k : Fin 3, ∃ P : Finset ℕ, P ⊆ insert 0 (𝓖          6 b) ∧ P.card = 2 ∧
      w₀ = canonWord b k P := by
  have hb := h.hb
  have hrot1 := cycle3_rot h
  have hrot2 := cycle3_rot hrot1
  have hk0 : kCount b (w₀ : Multiset ℕ) = 0 := kCount_eq_zero h
  have hk1 : kCount b (w₁ : Multiset ℕ) = 0 := kCount_eq_zero hrot1
  have hk2 : kCount b (w₂ : Multiset ℕ) = 0 := kCount_eq_zero hrot2
  have hfin := cycle3_toFinset_eq h
  let S := (w₀ : Multiset ℕ).toFinset
  let m := S.card
  have hm_pos : 1 ≤ m := by
    have hne := (cycle3_ne_nil h).1
    obtain ⟨a, ha⟩ := 𝖀                         w₀ hne
    exact 𝒴.mpr               ⟨a, 𝒜.mpr                     (𝒱.mpr                ha)⟩
  have hlt_fn : ∀ (s : Multiset ℕ), s.toFinset = S → kCount b s = 0 → ∀ d ∈ s.toFinset, s.count d < b := by
    intro s hsS hks d hd
    by_contra hge
    have : 0 < kCount b s := 𝒴.mpr               ⟨d, 𝒞.mpr                 ⟨hd, by omega⟩⟩
    omega
  have hlt0 := hlt_fn (w₀ : Multiset ℕ) rfl hk0
  have hlt1 := hlt_fn (w₁ : Multiset ℕ) hfin.1.symm hk1
  have hlt2 := hlt_fn (w₂ : Multiset ℕ) (hfin.1.trans hfin.2).symm hk2
  have hcard0 : (w₀ : Multiset ℕ).card = 2 * m := by
    have := cycle3_card_eq hrot2; rw [← hfin.2, ← hfin.1, hk2] at this; exact this
  have hcard1 : (w₁ : Multiset ℕ).card = 2 * m := by
    have := cycle3_card_eq h; rw [hk0] at this; exact this
  have hcard2 : (w₂ : Multiset ℕ).card = 2 * m := by
    have := cycle3_card_eq hrot1; rw [← hfin.1, hk1] at this; exact this
  have hp0 := posPartFin_props hb hlt0 hfin.1 h.step01
  have hp1 := posPartFin_props hb hlt1 hfin.2 h.step12
  have hp2 := posPartFin_props hb hlt2 (hfin.1.trans hfin.2).symm h.step20
  let p₀ := posPartFin S (w₀ : Multiset ℕ)
  let p₁ := posPartFin S (w₁ : Multiset ℕ)
  let p₂ := posPartFin S (w₂ : Multiset ℕ)
  have h01 : stepList m p₀ = p₁ :=
    (hp0.2.2 hcard0).2.symm
  have h12 : stepList m p₁ = p₂ := by
    have := (hp1.2.2 (by rw [← hfin.1]; exact hcard1)).2
    rw [← hfin.1] at this
    exact this.symm
  have h20 : stepList m p₂ = p₀ := by
    have := (hp2.2.2 (by rw [← hfin.2, ← hfin.1]; exact hcard2)).2
    rw [← hfin.2, ← hfin.1] at this
    exact this.symm
  have hp0_sum : p₀.sum = m := (hp0.2.2 hcard0).1
  have hne_p : p₁ ≠ p₀ := by
    intro heq
    have hs_eq : (w₁ : Multiset ℕ) = (w₂ : Multiset ℕ) := by
      ext x
      rw [← h.step01, ← h.step12, wordNext, wordNext,
        encode_count_of_all_lt (by omega) hlt0 x, encode_count_of_all_lt (by omega) hlt1 x]
      change (if x ∈ S then 1 else 0) + (S.filter (fun d => (w₀ : Multiset ℕ).count d = x)).card =
        (if x ∈ (w₁ : Multiset ℕ).toFinset then 1 else 0) + ((w₁ : Multiset ℕ).toFinset.filter (fun d => (w₁ : Multiset ℕ).count d = x)).card
      rw [← hfin.1]
      congr 1
      have hm_eq : (posPartFin S (w₀ : Multiset ℕ) : Multiset ℕ) =
          (posPartFin S (w₁ : Multiset ℕ) : Multiset ℕ) := by
        rw [show posPartFin S (w₀ : Multiset ℕ) = p₀ from rfl,
            show posPartFin S (w₁ : Multiset ℕ) = p₁ from rfl, heq]
      rw [posPartFin_perm S (w₀ : Multiset ℕ), posPartFin_perm S (w₁ : Multiset ℕ)] at hm_eq
      by_cases hx1 : x ≤ 1
      · by_cases hx0 : x = 0
        · subst hx0
          have hc0 : ∀ (s : Multiset ℕ), s.toFinset = S →
              (S.filter (fun d => s.count d = 0)).card = 0 := by
            intro s hsS
            rw [𝒻                  , 𝒲                         ]
            intro d hd
            exact 𝒢.mpr                      (𝒜.mp                     (hsS ▸ hd))
          rw [hc0 _ rfl, hc0 _ hfin.1.symm]
        · have hx1' : x = 1 := by omega
          subst hx1'
          have hc1 : ∀ (s : Multiset ℕ), s.toFinset = S →
              (S.filter (fun d => s.count d = 1)).card = m - (S.filter (fun d => 1 < s.count d)).card := by
            intro s hsS
            have heq_f : S.filter (fun d => s.count d = 1) = S.filter (fun d => ¬ 1 < s.count d) := by
              ext d; simp only [𝒞                ]
              exact ⟨fun ⟨hd, hc⟩ => ⟨hd, by omega⟩, fun ⟨hd, hng⟩ => ⟨hd, by
                have := 𝒰                  (𝒢.mpr                      (𝒜.mp                     (hsS ▸ hd)))
                omega⟩⟩
            rw [heq_f]
            have := 𝓘                                      (s := S) (fun d => 1 < s.count d)
            omega
          rw [hc1 _ rfl, hc1 _ hfin.1.symm]
          have hcard_eq := congrArg 𝔀             hm_eq
          simp only [𝔃                ] at hcard_eq
          rw [𝓹              , 𝓹              , hcard_eq]
      · have hx2 : 2 ≤ x := by omega
        have hc_ge2 : ∀ (s : Multiset ℕ),
            (S.filter (fun d => s.count d = x)).card =
              ((S.filter (fun d => 1 < s.count d)).val.map (fun d => s.count d - 1)).count (x - 1) := by
          intro s
          have h1 : ∀ (F : Finset ℕ), (F.val.map (fun d => s.count d - 1)).count (x - 1) =
              (F.filter (fun d => s.count d - 1 = x - 1)).card := by
            intro F; induction F using 𝔚                   with
            | empty => simp
            | insert a F' ha ih =>
              rw [𝓭                           ha, 𝓰                , 𝓧                   ]
              by_cases hax : s.count a - 1 = x - 1
              · rw [if_pos hax, hax, 𝓱                       ,
                  𝓬                            (fun hm => ha (𝒞.mp                 hm).1), ih]
              · rw [if_neg hax, 𝓮                         (Ne.symm hax), ih]
          rw [h1, 𝓿                   ]
          congr 1
          ext d
          simp only [𝒞                ]
          exact ⟨fun ⟨hd, hcx⟩ => ⟨hd, by omega, by omega⟩, fun ⟨hd, hgt, hsub⟩ => ⟨hd, by omega⟩⟩
        rw [hc_ge2 (w₀ : Multiset ℕ), hc_ge2 (w₁ : Multiset ℕ), hm_eq]
    apply h.ne01
    have hw20 : w₂ = w₀ := by rw [← h.step12, ← h.step20, wordNext, wordNext, hs_eq]
    have hw10 : w₁ = w₀ := calc
      w₁ = wordNext b w₀ := h.step01.symm
      _ = wordNext b w₂ := by rw [hw20]
      _ = w₀ := h.step20
    exact hw10
  have hspec := stepList_cycle3_spec hm_pos hp0_sum hp0.2.1 hp0.1 h01 h12 h20 hne_p
  have hmem_of_pos : ∀ (u v : List ℕ) (k : ℕ), (u : Multiset ℕ).toFinset = S →
      (v : Multiset ℕ).toFinset = S → wordNext b u = v →
      (∀ d ∈ S, (u : Multiset ℕ).count d < b) →
      k ∈ posPartFin S (u : Multiset ℕ) → k + 1 ∈ S := by
    intro u v k huS hvS huv hu_lt hk
    rw [← 𝒱               , posPartFin_perm S (u : Multiset ℕ), 𝓗               ] at hk
    rcases hk with ⟨d, hd, hdk⟩
    have hd' : d ∈ S.filter (fun d => 1 < (u : Multiset ℕ).count d) := hd
    have hdS := (𝒞.mp                 hd').1
    have hdgt := (𝒞.mp                 hd').2
    have hcmem : (u : Multiset ℕ).count d ∈ v := by
      rw [← huv, wordNext, mem_encode_iff]
      exact ⟨d, huS ▸ hdS, Or.inl (by rw [𝓈               , 𝒶                b _ (by omega) (hu_lt d hdS)]; simp)⟩
    have : k + 1 = (u : Multiset ℕ).count d := by omega
    rw [this, ← hvS]
    exact 𝒜.mpr                     (𝒱.mpr                hcmem)
  have hmem_one_of_len : ∀ (u v : List ℕ), (u : Multiset ℕ).toFinset = S →
      (v : Multiset ℕ).toFinset = S → wordNext b u = v →
      (posPartFin S (u : Multiset ℕ)).length < S.card → 1 ∈ S := by
    intro u v huS hvS huv hlen
    have hlt_sub : (S.filter (fun d => 1 < (u : Multiset ℕ).count d)).card < S.card := by
      have hc := congrArg 𝔀             (posPartFin_perm S (u : Multiset ℕ))
      simp only [𝕐                , 𝔃                , ← 𝓹              ] at hc
      rw [← hc]
      exact hlen
    have hne : (S \ S.filter (fun d => 1 < (u : Multiset ℕ).count d)).Nonempty := by
      rw [← 𝒴              , 𝓃                           (𝒵                    _ _)]
      omega
    obtain ⟨d, hd⟩ := hne
    have hd' := 𝒸.mp                hd
    have hdpos := 𝒰                  (𝒢.mpr                      (𝒜.mp                     (huS ▸ hd'.1)))
    have hcd1 : (u : Multiset ℕ).count d = 1 := by
      by_contra hne1
      exact hd'.2 (𝒞.mpr                 ⟨hd'.1, by omega⟩)
    have hcmem : 1 ∈ v := by
      rw [← huv, wordNext, mem_encode_iff]
      exact ⟨d, huS ▸ hd'.1, Or.inl (by rw [𝓈               , hcd1, 𝒶                b 1 (by omega) (by omega)]; simp)⟩
    rw [← hvS]
    exact 𝒜.mpr                     (𝒱.mpr                hcmem)
  have hcnt_next : ∀ (u v : List ℕ) (x : ℕ), (u : Multiset ℕ).toFinset = S →
      (v : Multiset ℕ).toFinset = S → wordNext b u = v →
      (∀ d ∈ S, (u : Multiset ℕ).count d < b) → x ∈ S → 2 ≤ x →
      (v : Multiset ℕ).count x = 1 + (posPartFin S (u : Multiset ℕ)).count (x - 1) := by
    intro u v x huS _ huv hu_lt hxS hx2
    rw [← huv, wordNext, encode_count_of_all_lt (by omega) (fun d hd => hu_lt d (huS ▸ hd)) x,
      if_pos (huS ▸ hxS), huS]
    congr 1
    rw [← 𝓌                 , posPartFin_perm S (u : Multiset ℕ)]
    have h1 : ∀ F : Finset ℕ, (F.val.map (fun d => (u : Multiset ℕ).count d - 1)).count (x - 1) =
        (F.filter (fun d => (u : Multiset ℕ).count d - 1 = x - 1)).card := by
      intro F; induction F using 𝔚                   with
      | empty => simp
      | insert a F' ha ih =>
        rw [𝓭                           ha, 𝓰                , 𝓧                   ]
        by_cases hax : (u : Multiset ℕ).count a - 1 = x - 1
        · rw [if_pos hax, hax, 𝓱                       ,
            𝓬                            (fun hm => ha (𝒞.mp                 hm).1), ih]
        · rw [if_neg hax, 𝓮                         (Ne.symm hax), ih]
    rw [h1, 𝓿                   ]
    congr 1
    ext d; simp only [𝒞                ]
    exact ⟨fun ⟨hd, hcx⟩ => ⟨hd, by omega, by omega⟩, fun ⟨hd, _, hsub⟩ => ⟨hd, by omega⟩⟩
  have hcnt1_next : ∀ (u v : List ℕ), (u : Multiset ℕ).toFinset = S →
      (v : Multiset ℕ).toFinset = S → wordNext b u = v →
      (∀ d ∈ S, (u : Multiset ℕ).count d < b) → 1 ∈ S →
      (v : Multiset ℕ).count 1 = 1 + (S.card - (posPartFin S (u : Multiset ℕ)).length) := by
    intro u v huS _ huv hu_lt h1S
    rw [← huv, wordNext, encode_count_of_all_lt (by omega) (fun d hd => hu_lt d (huS ▸ hd)) 1,
      if_pos (huS ▸ h1S), huS]
    congr 1
    have hc := congrArg 𝔀             (posPartFin_perm S (u : Multiset ℕ))
    simp only [𝓙                , 𝔃                , ← 𝓹              ] at hc
    rw [hc]
    have heq : S.filter (fun d => (u : Multiset ℕ).count d = 1) = S.filter (fun d => ¬ 1 < (u : Multiset ℕ).count d) := by
      ext d; simp only [𝒞                ]
      exact ⟨fun ⟨hd, hc⟩ => ⟨hd, by omega⟩, fun ⟨hd, hng⟩ => ⟨hd, by
        have := 𝒰                  (𝒢.mpr                      (𝒜.mp                     (huS ▸ hd)))
        omega⟩⟩
    rw [heq]
    have := 𝓘                                      (s := S) (fun d => 1 < (u : Multiset ℕ).count d)
    omega
  rcases hspec with ⟨hm3, hp0_m3⟩ | ⟨hm7, hp0_m7⟩
  · exfalso
    have hperm01 : p₁ = stepList 3 p₀ := (hm3 ▸ h01).symm
    have hperm12 : p₂ = stepList 3 p₁ := (hm3 ▸ h12).symm
    have hperm20 : p₀ = stepList 3 p₂ := (hm3 ▸ h20).symm
    have has_3 : ∃ (u v : List ℕ), (u : Multiset ℕ).toFinset = S ∧ (v : Multiset ℕ).toFinset = S ∧
        wordNext b u = v ∧ (∀ d ∈ S, (u : Multiset ℕ).count d < b) ∧ posPartFin S (u : Multiset ℕ) = [3] := by
      rcases hp0_m3 with h_a | h_b | h_c
      · exact ⟨w₀, w₁, rfl, hfin.1.symm, h.step01, fun d hd => hlt0 d hd, h_a⟩
      · refine ⟨w₂, w₀, (hfin.1.trans hfin.2).symm, rfl, h.step20, fun d hd => hlt2 d (hfin.1.trans hfin.2 ▸ hd), ?_⟩
        rw [show posPartFin S (w₂ : Multiset ℕ) = p₂ from rfl, hperm12, hperm01, h_b]
        decide
      · refine ⟨w₁, w₂, hfin.1.symm, (hfin.1.trans hfin.2).symm, h.step12, fun d hd => hlt1 d (hfin.1 ▸ hd), ?_⟩
        rw [show posPartFin S (w₁ : Multiset ℕ) = p₁ from rfl, hperm01, h_c]
        decide
    have has_21 : ∃ (u v : List ℕ), (u : Multiset ℕ).toFinset = S ∧ (v : Multiset ℕ).toFinset = S ∧
        wordNext b u = v ∧ (∀ d ∈ S, (u : Multiset ℕ).count d < b) ∧ posPartFin S (u : Multiset ℕ) = [2, 1] := by
      rcases hp0_m3 with h_a | h_b | h_c
      · refine ⟨w₁, w₂, hfin.1.symm, (hfin.1.trans hfin.2).symm, h.step12, fun d hd => hlt1 d (hfin.1 ▸ hd), ?_⟩
        rw [show posPartFin S (w₁ : Multiset ℕ) = p₁ from rfl, hperm01, h_a]
        decide
      · exact ⟨w₀, w₁, rfl, hfin.1.symm, h.step01, fun d hd => hlt0 d hd, h_b⟩
      · refine ⟨w₂, w₀, (hfin.1.trans hfin.2).symm, rfl, h.step20, fun d hd => hlt2 d (hfin.1.trans hfin.2 ▸ hd), ?_⟩
        rw [show posPartFin S (w₂ : Multiset ℕ) = p₂ from rfl, hperm12, hperm01, h_c]
        decide
    obtain ⟨u3, v3, hu3, hv3, huv3, hl3, hp3⟩ := has_3
    obtain ⟨u21, v21, hu21, hv21, huv21, hl21, hp21⟩ := has_21
    have h4S : 4 ∈ S := hmem_of_pos u3 v3 3 hu3 hv3 huv3 hl3 (by rw [hp3]; simp)
    have h3S : 3 ∈ S := hmem_of_pos u21 v21 2 hu21 hv21 huv21 hl21 (by rw [hp21]; simp)
    have h2S : 2 ∈ S := hmem_of_pos u21 v21 1 hu21 hv21 huv21 hl21 (by rw [hp21]; simp)
    have h1S : 1 ∈ S := hmem_one_of_len u21 v21 hu21 hv21 huv21
      (by rw [hp21, show S.card = 3 from hm3]; decide)
    have hsub : ({1, 2, 3, 4} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [𝒬                , 𝒦                   ] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hle := 𝒷                   hsub
    have h4eq : ({1, 2, 3, 4} : Finset ℕ).card = 4 := by decide
    omega
  · -- m = 7!
    have hperm01 : p₁ = stepList 7 p₀ := (hm7 ▸ h01).symm
    have hperm12 : p₂ = stepList 7 p₁ := (hm7 ▸ h12).symm
    have hperm20 : p₀ = stepList 7 p₂ := (hm7 ▸ h20).symm
    have hcyc : ∃ (k : Fin 3) (v₀ v₁ v₂ : List ℕ),
        (v₀ : Multiset ℕ).toFinset = S ∧ (v₁ : Multiset ℕ).toFinset = S ∧ (v₂ : Multiset ℕ).toFinset = S ∧
        (v₀ : Multiset ℕ).card = 2 * S.card ∧ (v₁ : Multiset ℕ).card = 2 * S.card ∧
        wordNext b v₀ = v₁ ∧ wordNext b v₁ = v₂ ∧ wordNext b v₂ = v₀ ∧
        (∀ d ∈ S, (v₀ : Multiset ℕ).count d < b) ∧
        (∀ d ∈ S, (v₁ : Multiset ℕ).count d < b) ∧
        (∀ d ∈ S, (v₂ : Multiset ℕ).count d < b) ∧
        posPartFin S (v₀ : Multiset ℕ) = [3, 3, 1] ∧
        ((k = 0 ∧ w₀ = v₁) ∨ (k = 1 ∧ w₀ = v₂) ∨ (k = 2 ∧ w₀ = v₀)) := by
      rcases hp0_m7 with h_a | h_b | h_c
      · refine ⟨0, w₂, w₀, w₁, (hfin.1.trans hfin.2).symm, rfl, hfin.1.symm,
          hcard2, hcard0, h.step20, h.step01, h.step12,
          fun d hd => hlt2 d (hfin.1.trans hfin.2 ▸ hd),
          fun d hd => hlt0 d hd,
          fun d hd => hlt1 d (hfin.1 ▸ hd),
          ?_, Or.inl ⟨rfl, rfl⟩⟩
        rw [show posPartFin S (w₂ : Multiset ℕ) = p₂ from rfl, hperm12, hperm01, h_a]; decide
      · refine ⟨1, w₁, w₂, w₀, hfin.1.symm, (hfin.1.trans hfin.2).symm, rfl,
          hcard1, hcard2, h.step12, h.step20, h.step01,
          fun d hd => hlt1 d (hfin.1 ▸ hd),
          fun d hd => hlt2 d (hfin.1.trans hfin.2 ▸ hd),
          fun d hd => hlt0 d hd,
          ?_, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        rw [show posPartFin S (w₁ : Multiset ℕ) = p₁ from rfl, hperm01, h_b]; decide
      · exact ⟨2, w₀, w₁, w₂, rfl, hfin.1.symm, (hfin.1.trans hfin.2).symm,
          hcard0, hcard1, h.step01, h.step12, h.step20,
          fun d hd => hlt0 d hd,
          fun d hd => hlt1 d (hfin.1 ▸ hd),
          fun d hd => hlt2 d (hfin.1.trans hfin.2 ▸ hd),
          h_c, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    obtain ⟨k, v₀, v₁, v₂, hv0S, hv1S, hv2S, hv0c, hv1c, hv01, hv12, hv20, hvl0, hvl1, hvl2, hpv0, hkw⟩ := hcyc
    have hpv1 : posPartFin S (v₁ : Multiset ℕ) = [4, 2, 1] := by
      have hp := posPartFin_props hb (fun d hd => hvl0 d (hv0S ▸ hd)) (hv0S.trans hv1S.symm) hv01
      have heq := (hp.2.2 (by rw [hv0S]; exact hv0c)).2
      rw [hv0S] at heq
      rw [heq, hpv0, show S.card = 7 from hm7]
      decide
    have hpv2 : posPartFin S (v₂ : Multiset ℕ) = [4, 1, 1, 1] := by
      have hp := posPartFin_props hb (fun d hd => hvl1 d (hv1S ▸ hd)) (hv1S.trans hv2S.symm) hv12
      have heq := (hp.2.2 (by rw [hv1S]; exact hv1c)).2
      rw [hv1S] at heq
      rw [heq, hpv1, show S.card = 7 from hm7]
      decide
    have h1S : 1 ∈ S := hmem_one_of_len v₀ v₁ hv0S hv1S hv01
      (by rw [hpv0, show S.card = 7 from hm7]; decide)
    have h2S : 2 ∈ S := hmem_of_pos v₀ v₁ 1 hv0S hv1S hv01 hvl0 (by rw [hpv0]; decide)
    have h4S : 4 ∈ S := hmem_of_pos v₀ v₁ 3 hv0S hv1S hv01 hvl0 (by rw [hpv0]; decide)
    have h3S : 3 ∈ S := hmem_of_pos v₁ v₂ 2 hv1S hv2S hv12 hvl1 (by rw [hpv1]; decide)
    have h5S : 5 ∈ S := hmem_of_pos v₁ v₂ 4 hv1S hv2S hv12 hvl1 (by rw [hpv1]; decide)
    have h5_lt : 5 < b := 𝒿.mp                (cycle3_supp_subset_range h h5S)
    have hb6 : 6 ≤ b := by omega
    let P := S \ {1, 2, 3, 4, 5}
    have hsub5 : ({1, 2, 3, 4, 5} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [𝒬                , 𝒦                   ] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hPsub : P ⊆ insert 0 (𝓖          6 b) := by
      intro x hx
      have hx' := 𝒸.mp                hx
      have hxb : x < b := 𝒿.mp                (cycle3_supp_subset_range h hx'.1)
      simp only [𝒬                , 𝒦                   , not_or] at hx'
      simp only [𝒬                , 𝓜             ]
      omega
    have hPcard : P.card = 2 := by
      rw [𝓃                           hsub5, show S.card = 7 from hm7]
      decide
    have hdisj5 : Disjoint ({1, 2, 3, 4, 5} : Finset ℕ) P := 𝕥                    
    have hv_eq : ∀ (u v : List ℕ) (j : Fin 3), (u : Multiset ℕ).toFinset = S →
        (v : Multiset ℕ).toFinset = S → wordNext b u = v →
        (∀ d ∈ S, (u : Multiset ℕ).count d < b) →
        (posPartFin S (u : Multiset ℕ) = [3, 3, 1] ∧ j = 1) ∨
        (posPartFin S (u : Multiset ℕ) = [4, 2, 1] ∧ j = 2) ∨
        (posPartFin S (u : Multiset ℕ) = [4, 1, 1, 1] ∧ j = 0) →
        (v : Multiset ℕ) = canonBase j + P.val := by
      intro u v j huS hvS huv hul hpat
      ext x
      have hP_count : ∀ z, P.val.count z = if z ∈ P then 1 else 0 := by
        intro z
        by_cases hz : z ∈ P
        · rw [if_pos hz, 𝓁                            (𝓛            P) hz]
        · rw [if_neg hz, 𝒩.mpr                      hz]
      rw [𝒽                 , hP_count x]
      by_cases hxS : x ∈ S
      · by_cases hx5 : x ∈ ({1, 2, 3, 4, 5} : Finset ℕ)
        · have hxP : x ∉ P := fun hm => 𝓂.mp                    hdisj5 hx5 hm
          rw [if_neg hxP, 𝓯           ]
          simp only [𝒬                , 𝒦                   ] at hx5
          rcases hpat with ⟨hpu, rfl⟩ | ⟨hpu, rfl⟩ | ⟨hpu, rfl⟩
          · rcases hx5 with rfl | rfl | rfl | rfl | rfl
            · rw [hcnt1_next u v huS hvS huv hul h1S, hpu, show S.card = 7 from hm7]; decide
            · rw [hcnt_next u v 2 huS hvS huv hul h2S (by omega), hpu]; decide
            · rw [hcnt_next u v 3 huS hvS huv hul h3S (by omega), hpu]; decide
            · rw [hcnt_next u v 4 huS hvS huv hul h4S (by omega), hpu]; decide
            · rw [hcnt_next u v 5 huS hvS huv hul h5S (by omega), hpu]; decide
          · rcases hx5 with rfl | rfl | rfl | rfl | rfl
            · rw [hcnt1_next u v huS hvS huv hul h1S, hpu, show S.card = 7 from hm7]; decide
            · rw [hcnt_next u v 2 huS hvS huv hul h2S (by omega), hpu]; decide
            · rw [hcnt_next u v 3 huS hvS huv hul h3S (by omega), hpu]; decide
            · rw [hcnt_next u v 4 huS hvS huv hul h4S (by omega), hpu]; decide
            · rw [hcnt_next u v 5 huS hvS huv hul h5S (by omega), hpu]; decide
          · rcases hx5 with rfl | rfl | rfl | rfl | rfl
            · rw [hcnt1_next u v huS hvS huv hul h1S, hpu, show S.card = 7 from hm7]; decide
            · rw [hcnt_next u v 2 huS hvS huv hul h2S (by omega), hpu]; decide
            · rw [hcnt_next u v 3 huS hvS huv hul h3S (by omega), hpu]; decide
            · rw [hcnt_next u v 4 huS hvS huv hul h4S (by omega), hpu]; decide
            · rw [hcnt_next u v 5 huS hvS huv hul h5S (by omega), hpu]; decide
        · have hxP : x ∈ P := 𝒸.mpr                ⟨hxS, hx5⟩
          have hx_cases := hPsub hxP
          simp only [𝒬                , 𝓜             ] at hx_cases
          rcases hx_cases with rfl | ⟨hx_ge6, _⟩
          · rw [if_pos hxP]
            have hB0 : (canonBase j).count 0 = 0 := by fin_cases j <;> decide
            rw [hB0, 𝓻           ]
            rw [← huv, wordNext, encode_count_of_all_lt (by omega) (fun d hd => hul d (huS ▸ hd)) 0,
              if_pos (huS ▸ hxS)]
            have hfilt0 : (u : Multiset ℕ).toFinset.filter (fun d => (u : Multiset ℕ).count d = 0) = ∅ := by
              rw [𝒲                         ]
              intro d hd; exact 𝒢.mpr                      (𝒜.mp                     hd)
            rw [hfilt0, 𝔢                ]
          · have hBj : (canonBase j).count x = 0 :=
              𝒩.mpr                      (fun hmem => hx5 ((canonBase_toFinset j) ▸ 𝒜.mpr                     hmem))
            rw [if_pos hxP, hBj, 𝓻           ]
            rw [hcnt_next u v x huS hvS huv hul hxS (by omega)]
            have hnot : x - 1 ∉ posPartFin S (u : Multiset ℕ) := by
              rcases hpat with ⟨hpu, _⟩ | ⟨hpu, _⟩ | ⟨hpu, _⟩ <;>
                (rw [hpu]; intro hm; simp at hm; omega)
            rw [𝓑                             hnot]
      · have hxP : x ∉ P := fun hm => hxS (𝕘                   hm)
        have hcv : (v : Multiset ℕ).count x = 0 :=
          𝒩.mpr                      (fun hm => hxS (hvS ▸ 𝒜.mpr                     hm))
        have hBx : (canonBase j).count x = 0 := by
          apply 𝒩.mpr                     
          intro hm
          exact hxS (hsub5 ((canonBase_toFinset j) ▸ 𝒜.mpr                     hm))
        rw [hcv, hBx, if_neg hxP]
    refine ⟨hb6, k, P, hPsub, hPcard, ?_⟩
    rcases hkw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hv0_ms := hv_eq v₂ v₀ 0 hv2S hv0S hv20 hvl2 (Or.inr (Or.inr ⟨hpv2, rfl⟩))
      rw [← hv01, wordNext, hv0_ms]; rfl
    · have hv1_ms := hv_eq v₀ v₁ 1 hv0S hv1S hv01 hvl0 (Or.inl ⟨hpv0, rfl⟩)
      rw [← hv12, wordNext, hv1_ms]; rfl
    · have hv2_ms := hv_eq v₁ v₂ 2 hv1S hv2S hv12 hvl1 (Or.inr (Or.inl ⟨hpv1, rfl⟩))
      rw [← hv20, wordNext, hv2_ms]; rfl

private lemma main_proof : ∀ b : ℕ, 5 ≤ b →
    (numeralPoints b).Finite ∧ (numeralPoints b).ncard = 3 * (b - 5).choose 2 := by
  intro b hb
  by_cases hb5 : b = 5
  · subst hb5
    have hemp : numeralPoints 5 = ∅ := by
      ext w
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hlt, hper, hne⟩
      have hcyc : Cycle3 5 w (wordNext 5 w) (wordNext 5 (wordNext 5 w)) := by
        refine ⟨hb, hlt, rfl, rfl, ?_, hne⟩
        simpa [𝔓                    , 𝔙                 , 𝓸                    , 𝓷                    , 𝓫                  ] using hper
      obtain ⟨h6, _⟩ := cycle3_mem_canon hcyc
      omega
    rw [hemp]
    exact ⟨Set.finite_empty, by simp⟩
  · have hb6 : 6 ≤ b := by omega
    let dom := (𝕔           : Finset (Fin 3)) ×ˢ (insert 0 (𝓖          6 b)).powersetCard 2
    let img := dom.image (fun kp => canonWord b kp.1 kp.2)
    have hset : numeralPoints b = (img : Set (List ℕ)) := by
      ext w
      simp only [𝔬             , 𝓶               , 𝕞                 , 𝕛              ,
        𝔔                      , true_and, img, dom]
      constructor
      · rintro ⟨_, hlt, hper, hne⟩
        have hcyc : Cycle3 b w (wordNext b w) (wordNext b (wordNext b w)) := by
          refine ⟨hb, hlt, rfl, rfl, ?_, hne⟩
          simpa [𝔓                    , 𝔙                 , 𝓸                    , 𝓷                    , 𝓫                  ] using hper
        obtain ⟨_, k, P, hPsub, hPcard, hw⟩ := cycle3_mem_canon hcyc
        exact ⟨⟨k, P⟩, ⟨hPsub, hPcard⟩, hw.symm⟩
      · rintro ⟨⟨k, P⟩, ⟨hPsub, hPcard⟩, rfl⟩
        exact canonWord_mem hb6 k hPsub hPcard
    rw [hset]
    refine ⟨𝕢                   img, ?_⟩
    rw [Set.ncard_coe_finset]
    dsimp [img]
    rw [𝕰                         ]
    · dsimp [dom]
      rw [𝕮                  , 𝕱              , 𝕯                       ]
      have h0not : 0 ∉ 𝓖          6 b := by simp
      rw [𝓬                            h0not, 𝔴           ]
      congr 2
      omega
    · intro x hx y hy heq
      simp only [𝕫                 , 𝕪              , Set.univ_prod, Set.mem_preimage,
        𝔬             , 𝔔                      , dom] at hx hy
      exact canonWord_injOn hb6 hx hy heq

end OMA.Proof_oeis_a267502

theorem OMA.solution : type_of% @OMA.S_oeis_a267502.main :=
  OMA.Proof_oeis_a267502.main_proof





