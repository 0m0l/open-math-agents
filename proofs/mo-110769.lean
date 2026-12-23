import OMAStatements.S_mo_110769
open Finset renaming mem_powersetCard → 𝒜,mem_filter → 𝒞,sum_congr → 𝒢,univ → 𝒥,mem_univ → 𝒦,disjoint_left → 𝒪,filter_subset → 𝒬,sum_const → 𝒯,card_union_of_disjoint → 𝒰,sum_le_sum → 𝒱,sum_le_sum_of_subset → 𝒲,singleton_subset_iff → 𝒳,mem_sdiff → 𝒴,card_erase_of_mem → 𝒵,card_sdiff_of_subset → 𝒶,insert_subset → 𝒷,mem_union → 𝒸,card_univ → 𝒹,card_pair → 𝒻,sum_comm → 𝒽,mul_sum → 𝒿,subset_union_left → 𝓀,sum_add_distrib → 𝓁,mem_singleton → 𝓂,sum_filter → 𝓃,mem_insert → 𝓅,subset_union_right → 𝓆,mem_insert_self → 𝓇,mem_erase → 𝓈,sum_eq_zero → 𝓉,mem_image → 𝓊,mem_of_mem_erase → 𝓋,range → 𝓌,card_filter → 𝓍,ne_of_mem_erase → 𝓎,disjoint_filter → 𝓏,union_subset → 𝓐,sum_eq_single → 𝓒,card_le_card → 𝓔,card_powersetCard → 𝓖,card_insert_of_notMem → 𝓗,prod_congr → 𝓘,singleton_injective → 𝓙,card_singleton → 𝓚,mem_product → 𝓛,powersetCard_mono → 𝓜,mem_insert_of_mem → 𝓠,exists_subset_card_eq → 𝓢,sum_union → 𝓣,univ_eq_attach → 𝓦,singleton_ne_empty → 𝓧,card_image_of_injective → 𝓨,sum_sub_distrib → 𝓩,card_pos → 𝓪,sdiff_union_of_subset → 𝓫,inter_eq_right → 𝓬,sum_insert → 𝓭,add_sum_erase → 𝓮,mem_inter → 𝓯,notMem_erase → 𝓰,card_le_univ → 𝓱,Icc → 𝓲,subset_univ → 𝓳,mem_biUnion → 𝓴,card_union_add_card_inter → 𝓶,sum_fiberwise_of_maps_to → 𝓷,sum_sdiff → 𝓸,single_le_sum → 𝓹,card_union_le → 𝓺,card_bij → 𝓼,sum_mul → 𝓽,card_attach → 𝓾,filter_mem_eq_inter → 𝓿,prod_const → 𝔁,mem_attach → 𝔂,inter_subset_left → 𝔃,sum_image → 𝔄,card_insert_le → 𝔈,sum_bij → 𝔉,prod_filter_mul_prod_filter_not → 𝔊,prod_eq_zero → 𝔍,insert_erase → 𝔎,erase_insert → 𝔏,card_biUnion → 𝔐,card_eq_one → 𝔑,subset_iff → 𝔒,union_sdiff_cancel_right → 𝔔,mem_range → 𝔖,eq_of_subset_of_card_le → 𝔗,sum_pair → 𝔛,mem_Icc → 𝔜,mem_singleton_self → 𝔞,abs_sum_le_sum_abs → 𝔟,prod_mul_distrib → 𝔣,mem_image_of_mem → 𝔤,card_eq_sum_ones → 𝔥,sum_range_succ' → 𝔦,card_biUnion_le → 𝔧,mul_prod_erase → 𝔩,mem_union_left → 𝔪,subset_insert → 𝔫,sum_product' → 𝔬,sdiff_subset → 𝔭,prod_ite_mem → 𝔮,notMem_empty → 𝔯,Icc_eq_empty → 𝔰,prod_attach → 𝔲,one_lt_card → 𝔳,card_eq_two → 𝔴,sum_lt_sum → 𝔸,sum_empty → 𝔹,pair_comm → 𝔾,sum_div → 𝕂,card → 𝕄,univ_nonempty → 𝕕,union_idempotent → 𝕖,sum_singleton → 𝕗,sum_range_succ → 𝕘,sum_nonneg → 𝕙,sum_neg_distrib → 𝕚,sum_mul_sq_le_sq_mul_sq → 𝕛,sum_lt_sum_of_nonempty → 𝕜,sum_ite_eq' → 𝕝,sum_eq_zero_iff_of_nonneg → 𝕞,sum_Icc_succ_top → 𝕟,subset_singleton_iff → 𝕠,subset_empty → 𝕡,sdiff_subset_sdiff → 𝕢,sdiff_empty → 𝕣,prod_eq_one → 𝕤,not_subset → 𝕥,image_subset_iff → 𝕦,image_image → 𝕧,image_id → 𝕨,filter_filter → 𝕩,erase_subset_erase → 𝕪,erase_subset → 𝕫,empty_subset → 𝕬,card_range → 𝕭,card_image_of_injOn → 𝕮,card_eq_zero → 𝕯,biUnion_subset → 𝕰,abs_prod → 𝕱
open Finset.Subset renaming trans → 𝒩,refl → 𝔇
open Fintype renaming card_fin → 𝒾,card → 𝓓,prod_sum → 𝔓,card_of_subtype → 𝔡,sum_bool → 𝕐,card_coe → 𝕒
open Function renaming Injective → 𝓥,onFun → 𝔚,Bijective → 𝕏
open Nat renaming factorial_succ → 𝓵,cast_ne_zero → 𝓻,cast_pos → 𝔀,choose_eq_zero_of_lt → 𝔅,cast_sum → 𝔘,cast_mul → 𝔙,choose_pos → 𝔢,factorial_ne_zero → 𝔱,zero_le → 𝔵,cast_le → 𝔶,choose_succ_succ → 𝔷,cast_injective → 𝕀,add_sub_of_le → 𝕁,succ_ne_zero → 𝕃,succ_mul → 𝕊,cast_one → 𝕌
open Option renaming some_injective → 𝔨,isSome_some → 𝕓,isSome_none → 𝕔
open Real renaming sqrt → 𝓑,sq_sqrt → 𝕆,sqrt_pos → 𝕳,sqrt_nonneg → 𝕴,sqrt_le_iff → 𝕵,mul_self_sqrt → 𝕶,le_sqrt → 𝕷


open OMA.S_mo_110769
open Finset

namespace OMA.P_mo_110769

/-! ### Shared lemmas about wins and balanced -/

lemma sum_wins {R A : Type*} [Fintype R] [DecidableEq A]
    (rank : R → A → ℕ) (hinj : ∀ i, 𝓥                  (rank i))
    (S : Finset A) (hS : S.Nonempty) :
    ∑ a ∈ S, wins rank S a = (𝓓            R : ℝ) := by
  unfold wins
  rw [𝒽              ]
  have hrow : ∀ i : R,
      (∑ a ∈ S, if ∀ b ∈ S.erase a, rank i a < rank i b then (1 : ℝ) else 0) = 1 := by
    intro i
    obtain ⟨a₀, ha₀S, ha₀min⟩ := S.exists_min_image (fun y => rank i y) hS
    rw [𝓒                    a₀]
    · rw [if_pos]
      intro b hb
      have hbS : b ∈ S := 𝓋                       hb
      have hne : b ≠ a₀ := 𝓎                      hb
      have hle : rank i a₀ ≤ rank i b := ha₀min b hbS
      have hvalne : rank i a₀ ≠ rank i b := fun heq => hne (hinj i heq).symm
      exact lt_of_le_of_ne hle hvalne
    · intro a haS hne
      rw [if_neg]
      intro hlt
      have h1 : rank i a < rank i a₀ := hlt a₀ (𝓈.mpr                ⟨hne.symm, ha₀S⟩)
      have h2 : rank i a₀ ≤ rank i a := ha₀min a haS
      omega
    · intro hnot
      exact False.elim (hnot ha₀S)
  simp_rw [hrow]; simp

lemma wins_eq_card_filter {R A : Type*} [Fintype R] [DecidableEq A]
    (rank : R → A → ℕ) (S : Finset A) (a : A) :
    wins rank S a =
      ((𝒥.filter           (fun i : R => ∀ b ∈ S.erase a, rank i a < rank i b)).card : ℝ) := by
  unfold wins
  rw [𝓍                 , 𝔘           ]
  refine 𝒢                rfl (fun i _ => ?_)
  split_ifs <;> simp

lemma abs_wins_sub_avg_le {R A : Type*} [Fintype R] [DecidableEq A]
    (rank : R → A → ℕ) (hinj : ∀ i, 𝓥                  (rank i))
    (S : Finset A) (a : A) (ha : a ∈ S) (g : ℝ)
    (hbal : ∀ x ∈ S, ∀ y ∈ S, |wins rank S x - wins rank S y| ≤ g) :
    |wins rank S a - (𝓓            R : ℝ) / (S.card : ℝ)| ≤ g := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    exact 𝔀.mpr            (𝓪.mpr               ⟨a, ha⟩)
  have hsum : ∑ b ∈ S, wins rank S b = (𝓓            R : ℝ) :=
    sum_wins rank hinj S ⟨a, ha⟩
  have hdiff : (S.card : ℝ) *
      (wins rank S a - (𝓓            R : ℝ) / (S.card : ℝ)) =
      ∑ b ∈ S, (wins rank S a - wins rank S b) := by
    rw [𝓩                     , 𝒯               , nsmul_eq_mul, hsum]
    field_simp [ne_of_gt hSpos]
  have habs : (S.card : ℝ) *
      |wins rank S a - (𝓓            R : ℝ) / (S.card : ℝ)| ≤
      (S.card : ℝ) * g := by
    nth_rewrite 1 [← abs_of_pos hSpos]
    rw [← abs_mul, hdiff]
    calc |∑ b ∈ S, (wins rank S a - wins rank S b)|
        ≤ ∑ b ∈ S, |wins rank S a - wins rank S b| :=
          𝔟                         _ _
      _ ≤ ∑ _b ∈ S, g := 𝒱                 (fun b hb => hbal a ha b hb)
      _ = (S.card : ℝ) * g := by simp
  exact le_of_mul_le_mul_left habs hSpos

lemma nat_wins_eq_of_gap_le_one {R A : Type*} [Fintype R] [DecidableEq A]
    (rank : R → A → ℕ) (hinj : ∀ i, 𝓥                  (rank i))
    (S : Finset A) (q : ℕ)
    (hS : S.Nonempty) (hdiv : 𝓓            R = q * S.card)
    (hbal : ∀ x ∈ S, ∀ y ∈ S, |wins rank S x - wins rank S y| ≤ 1) :
    ∀ a ∈ S, wins rank S a = (q : ℝ) := by
  let w : A → ℕ := fun a =>
    (𝒥.filter           (fun i : R => ∀ b ∈ S.erase a, rank i a < rank i b)).card
  have hw : ∀ a, wins rank S a = (w a : ℝ) := fun a =>
    wins_eq_card_filter rank S a
  have hsum_nat : ∑ a ∈ S, w a = q * S.card := by
    have hsum_real := sum_wins rank hinj S hS
    simp_rw [hw] at hsum_real
    rw [← 𝔘           , hdiv] at hsum_real
    exact 𝕀                  hsum_real
  have hgap_nat : ∀ x ∈ S, ∀ y ∈ S, w x ≤ w y + 1 := by
    intro x hx y hy
    have h := hbal x hx y hy
    rw [hw x, hw y] at h
    have h1 : (w x : ℝ) - (w y : ℝ) ≤ 1 := (abs_le.mp h).2
    have h2 : (w x : ℝ) ≤ ((w y + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact 𝔶.mp           h2
  intro a ha
  rw [hw a]
  suffices h : w a = q by exact_mod_cast h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ∀ b ∈ S, w b ≤ q := by
      intro b hb
      have := hgap_nat b hb a ha
      omega
    have hlt_sum : ∑ b ∈ S, w b < ∑ _b ∈ S, q :=
      𝔸                 hle ⟨a, ha, hlt⟩
    simp only [𝒯               , smul_eq_mul] at hlt_sum
    rw [mul_comm] at hlt_sum
    omega
  · have hge : ∀ b ∈ S, q ≤ w b := by
      intro b hb
      have := hgap_nat a ha b hb
      omega
    have hgt_sum : ∑ _b ∈ S, q < ∑ b ∈ S, w b :=
      𝔸                 hge ⟨a, ha, hgt⟩
    simp only [𝒯               , smul_eq_mul] at hgt_sum
    rw [mul_comm] at hgt_sum
    omega

/-! ### Part 1: Existential builder -/

lemma part1 :
    ∃ build : (n m g : ℕ) → Option (Fin m → Equiv.Perm (Fin n)), ∀ n m g,
      ((build n m g).isSome ↔ ∃ r : Fin m → Equiv.Perm (Fin n),
        balanced (fun i a => (r i a).val) g) ∧
      ∀ r, build n m g = some r → balanced (fun i a => (r i a).val) g := by
  classical
  refine ⟨fun n m g =>
    if h : ∃ r : Fin m → Equiv.Perm (Fin n), balanced (fun i a => (r i a).val) g
    then some (Classical.choose h) else none, ?_⟩
  intro n m g
  by_cases h : ∃ r : Fin m → Equiv.Perm (Fin n), balanced (fun i a => (r i a).val) g
  · simp only [dif_pos h, 𝕓                 , true_iff, Option.some.injEq]
    refine ⟨h, fun r hr => ?_⟩
    rw [← hr]
    exact Classical.choose_spec h
  · simp only [dif_neg h, 𝕔                 , false_iff, reduceCtorEq, false_implies, implies_true,
      and_true]
    exact h

/-! ### Part 5: Opposite orderings have gap 1 -/

lemma part5 (n : ℕ) : balanced (@opposite n) 1 := by
  intro S a b ha hb
  by_cases hab : a = b
  · subst hab; simp
  have hle1 : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → wins (@opposite n) S x ≤ 1 := by
    intro x _ y hy hxy
    unfold wins
    rw [𝕐               ]
    have hnotboth : ¬ ((∀ z ∈ S.erase x, opposite true x < opposite true z) ∧
        (∀ z ∈ S.erase x, opposite false x < opposite false z)) := by
      rintro ⟨ht, hf⟩
      have h1 := ht y (𝓈.mpr                ⟨hxy.symm, hy⟩)
      have h2 := hf y (𝓈.mpr                ⟨hxy.symm, hy⟩)
      unfold opposite at h1 h2
      simp only [ite_true, Bool.false_eq_true, ite_false] at h1 h2
      omega
    by_cases ht : ∀ z ∈ S.erase x, opposite true x < opposite true z
    · have hf : ¬ (∀ z ∈ S.erase x, opposite false x < opposite false z) :=
        fun hf => hnotboth ⟨ht, hf⟩
      rw [if_pos ht, if_neg hf]
      norm_num
    · simp only [ht, ite_false, zero_add]
      split_ifs <;> norm_num
  have hge0 : ∀ x, 0 ≤ wins (@opposite n) S x := by
    intro x
    unfold wins
    exact 𝕙                 (fun i _ => by split_ifs <;> norm_num)
  have ha1 := hle1 a ha b hb hab
  have hb1 := hle1 b hb a ha (Ne.symm hab)
  have ha0 := hge0 a
  have hb0 := hge0 b
  rw [abs_le]
  constructor <;> linarith

/-! ### Part 4: 840 rows on 32 buckets, subsets of size 4 to 7 -/

lemma hockey_stick (k n : ℕ) :
    ∑ s ∈ 𝓲          k n, s.choose k = (n + 1).choose (k + 1) := by
  induction n with
  | zero =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [𝔰                   (by omega : ¬ (k' + 1 ≤ 0)), 𝔹               ]
      symm; exact 𝔅                        (by omega)
  | succ n ih =>
    by_cases hkn : k ≤ n + 1
    · rw [𝕟                       hkn, ih, add_comm]
      exact (𝔷                    (n + 1) k).symm
    · have h1 : 𝓲          k (n + 1) = ∅ := 𝔰                   hkn
      rw [h1, 𝔹               , 𝔅                        (by omega)]

lemma sum_choose_inv_eq (n k : ℕ) (hk : k ≤ n) :
    ∑ s ∈ 𝓲          k n, ((n - k).choose (s - k) : ℝ) / ((n.choose s : ℝ)) =
      ((n + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  have hnk_pos : (0 : ℝ) < (n.choose k : ℝ) :=
    𝔀.mpr            (𝔢              hk)
  have hterm : ∀ s ∈ 𝓲          k n,
      ((n - k).choose (s - k) : ℝ) / (n.choose s : ℝ) =
      (s.choose k : ℝ) / (n.choose k : ℝ) := by
    intro s hs
    rw [𝔜             ] at hs
    have hns_pos : (0 : ℝ) < (n.choose s : ℝ) :=
      𝔀.mpr            (𝔢              hs.2)
    rw [div_eq_div_iff (ne_of_gt hns_pos) (ne_of_gt hnk_pos)]
    have hmul : (n.choose s) * (s.choose k) = (n.choose k) * ((n - k).choose (s - k)) :=
      Nat.choose_mul (n := n) (k := s) (s := k) hs.1
    have hmulR : ((n.choose s : ℝ) * (s.choose k : ℝ)) =
        ((n.choose k : ℝ) * ((n - k).choose (s - k) : ℝ)) := by exact_mod_cast hmul
    linarith
  rw [𝒢                rfl hterm, ← 𝕂             , ← 𝔘           , hockey_stick]
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := 𝔀.mpr            (Nat.succ_pos k)
  rw [div_eq_div_iff (ne_of_gt hnk_pos) (ne_of_gt hk1_pos)]
  have hstep : (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq n k
  have hstepR : (((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ)) =
      (((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by exact_mod_cast hstep
  linarith

lemma sum_weight_superset {α : Type*} [Fintype α] [DecidableEq α] (T : Finset α) :
    ∑ A : Finset α,
      (if T ⊆ A then (1 : ℝ) / (((𝓓            α + 1 : ℕ) : ℝ) * ((𝓓            α).choose A.card : ℝ))
       else 0) = 1 / ((T.card + 1 : ℕ) : ℝ) := by
  let n := 𝓓            α
  have hcard : T.card ≤ n := 𝓱                   T
  have hpart :
      ∑ A : Finset α,
        (if T ⊆ A then (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * (n.choose A.card : ℝ)) else 0) =
      ∑ s ∈ 𝓲          T.card n,
        ∑ A ∈ (𝒥           : Finset (Finset α)).filter (fun A => T ⊆ A ∧ A.card = s),
          (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * (n.choose s : ℝ)) := by
    rw [← 𝓃                ]
    have hmap : ∀ A ∈ (𝒥           : Finset (Finset α)).filter (fun A => T ⊆ A),
        A.card ∈ 𝓲          T.card n := by
      intro A hA
      rw [𝒞                ] at hA
      exact 𝔜.mpr              ⟨𝓔                   hA.2, 𝓱                   A⟩
    rw [← 𝓷                               hmap]
    refine 𝒢                rfl (fun s _ => ?_)
    rw [𝕩                   ]
    refine 𝒢                rfl (fun A hA => ?_)
    rw [𝒞                ] at hA
    rw [hA.2.2]
  rw [hpart]
  have hcount : ∀ s ∈ 𝓲          T.card n,
      ((𝒥           : Finset (Finset α)).filter (fun A => T ⊆ A ∧ A.card = s)).card =
      (n - T.card).choose (s - T.card) := by
    intro s hs
    rw [𝔜             ] at hs
    have hbij :
        ((𝒥           : Finset (Finset α)).filter (fun A => T ⊆ A ∧ A.card = s)).card =
        ((𝒥           \ T).powersetCard (s - T.card)).card := by
      refine 𝓼               (fun A _ => A \ T) ?_ ?_ ?_
      · intro A hA
        rw [𝒞                ] at hA
        rw [𝒜                      ]
        refine ⟨?_, ?_⟩
        · intro x hx
          rw [𝒴               ] at hx ⊢
          exact ⟨𝒦               x, hx.2⟩
        · rw [𝒶                           hA.2.1, hA.2.2]
      · intro A₁ hA₁ A₂ hA₂ heq
        rw [𝒞                ] at hA₁ hA₂
        rw [← 𝓫                            hA₁.2.1, ← 𝓫                            hA₂.2.1, heq]
      · intro B hB
        rw [𝒜                      ] at hB
        refine ⟨B ∪ T, ?_, ?_⟩
        · rw [𝒞                ]
          refine ⟨𝒦               _, 𝓆                        , ?_⟩
          have hdisj : Disjoint B T := by
            rw [𝒪                   ]
            intro x hxB hxT
            have := hB.1 hxB
            rw [𝒴               ] at this
            exact this.2 hxT
          rw [𝒰                             hdisj, hB.2]
          omega
        · have hdisj : Disjoint B T := by
            rw [𝒪                   ]
            intro x hxB hxT
            have := hB.1 hxB
            rw [𝒴               ] at this
            exact this.2 hxT
          exact 𝔔                               hdisj
    rw [hbij, 𝓖                       , 𝒶                           (𝓳                  T), 𝒹               ]
  have hsum2 :
      ∑ s ∈ 𝓲          T.card n,
        ∑ _A ∈ (𝒥           : Finset (Finset α)).filter (fun A => T ⊆ A ∧ A.card = s),
          (1 : ℝ) / (((n + 1 : ℕ) : ℝ) * (n.choose s : ℝ)) =
      (1 / ((n + 1 : ℕ) : ℝ)) *
        ∑ s ∈ 𝓲          T.card n, ((n - T.card).choose (s - T.card) : ℝ) / (n.choose s : ℝ) := by
    rw [𝒿             ]
    refine 𝒢                rfl (fun s hs => ?_)
    rw [𝒯               , nsmul_eq_mul, hcount s hs]
    ring
  rw [hsum2, sum_choose_inv_eq n T.card hcard]
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := 𝓻.mpr                (𝕃                n)
  field_simp [hn1]

lemma part4 (r : Fin 840 → Option (Fin 31) ≃ Fin 32) :
    ∃ S : Finset (Option (Fin 31)), none ∈ S ∧ 4 ≤ S.card ∧ S.card ≤ 7 ∧
      ∃ a ∈ S, ∃ d ∈ S,
        1 < |wins (fun i y => (r i y).val) S a - wins (fun i y => (r i y).val) S d| := by
  by_contra hno
  push Not at hno
  have hinj : ∀ i : Fin 840, 𝓥                  (fun y => (r i y).val) :=
    fun i a b h => (r i).injective (Fin.ext h)
  let A : Fin 840 → Finset (Fin 31) := fun i =>
    𝒥.filter           (fun x : Fin 31 => (r i none).val < (r i (some x)).val)
  have hwins_T : ∀ T : Finset (Fin 31),
      wins (fun i y => (r i y).val) (insert none (T.image some)) none =
      ∑ i : Fin 840, if T ⊆ A i then (1 : ℝ) else 0 := by
    intro T
    unfold wins
    refine 𝒢                rfl (fun i _ => ?_)
    have herase : (insert (none : Option (Fin 31)) (T.image some)).erase none = T.image some := by
      refine 𝔏                   ?_
      simp
    rw [herase]
    have hiff : (∀ b ∈ T.image some, (r i none).val < (r i b).val) ↔ T ⊆ A i := by
      constructor
      · intro h x hx
        exact 𝒞.mpr                 ⟨𝒦               x, h (some x) (𝔤                       some hx)⟩
      · intro h b hb
        rcases 𝓊.mp                hb with ⟨x, hx, rfl⟩
        exact (𝒞.mp                 (h hx)).2
    by_cases hc : T ⊆ A i
    · rw [if_pos (hiff.mpr hc), if_pos hc]
    · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
  have hf_exact : ∀ T : Finset (Fin 31), 3 ≤ T.card → T.card ≤ 6 →
      (∑ i : Fin 840, if T ⊆ A i then (1 : ℝ) else 0) = (840 : ℝ) / ((T.card + 1 : ℕ) : ℝ) := by
    intro T hT3 hT6
    let S : Finset (Option (Fin 31)) := insert none (T.image some)
    have hnone_not : (none : Option (Fin 31)) ∉ T.image some := by simp
    have hScard : S.card = T.card + 1 := by
      rw [𝓗                            hnone_not,
        𝓨                              T (𝔨                     _)]
    have hS4 : 4 ≤ S.card := by omega
    have hS7 : S.card ≤ 7 := by omega
    have hbal : ∀ x ∈ S, ∀ y ∈ S,
        |wins (fun i z => (r i z).val) S x - wins (fun i z => (r i z).val) S y| ≤ 1 :=
      fun x hx y hy => hno S (𝓇                      _ _) hS4 hS7 x hx y hy
    have hdiv : 𝓓            (Fin 840) = (840 / S.card) * S.card := by
      rw [𝒾               ]
      interval_cases hSc : S.card <;> norm_num
    have heq := nat_wins_eq_of_gap_le_one (fun i z => (r i z).val) hinj S (840 / S.card)
      ⟨none, 𝓇                      _ _⟩ hdiv hbal none (𝓇                      _ _)
    have heq' : wins (fun i y => (r i y).val) (insert none (T.image some)) none = ((840 / S.card : ℕ) : ℝ) := heq
    rw [← hwins_T T, heq']
    have hdivR : (840 : ℝ) = ((840 / S.card : ℕ) : ℝ) * (S.card : ℝ) := by
      have h' : 840 = (840 / S.card) * S.card := by
        simpa [𝒾               ] using hdiv
      exact_mod_cast h'
    have hSpos : (S.card : ℝ) ≠ 0 := 𝓻.mpr                (by omega)
    rw [← hScard]
    field_simp [hSpos]
    linarith
  let K := { X : Finset (Fin 31) // X.card = 3 }
  have hKcard : 𝓓            K = (31 : ℕ).choose 3 := by
    have h1 : 𝓓            K = ((𝒥           : Finset (Fin 31)).powersetCard 3).card := by
      refine 𝔡                       ((𝒥           : Finset (Fin 31)).powersetCard 3) ?_
      intro X
      simp [𝒜                      ]
    rw [h1, 𝓖                       , 𝒹               , 𝒾               ]
  let L : (K → ℝ) →ₗ[ℝ] (Fin 840 → ℝ) :=
    { toFun := fun v i => ∑ X : K, v X * (if X.val ⊆ A i then (1 : ℝ) else 0)
      map_add' := fun u v => by
        ext i
        simp only [Pi.add_apply, add_mul, 𝓁                     ]
      map_smul' := fun c v => by
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, 𝒿             , mul_assoc] }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    have hdom : Module.finrank ℝ (K → ℝ) = (31 : ℕ).choose 3 := by
      rw [Module.finrank_fintype_fun_eq_card, hKcard]
    have hrng : Module.finrank ℝ (LinearMap.range L) ≤ 840 := by
      calc Module.finrank ℝ (LinearMap.range L)
          ≤ Module.finrank ℝ (Fin 840 → ℝ) := Submodule.finrank_le _
        _ = 840 := by rw [Module.finrank_fintype_fun_eq_card, 𝒾               ]
    have hlt : 840 < (31 : ℕ).choose 3 := by decide
    omega
  have hker_ne_bot : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hLv : ∀ i : Fin 840, ∑ X : K, v X * (if X.val ⊆ A i then (1 : ℝ) else 0) = 0 := by
    intro i
    have h0 : L v = 0 := LinearMap.mem_ker.mp hv_ker
    exact congrFun h0 i
  have hquad0 : ∑ X : K, ∑ Y : K, v X * v Y * ((840 : ℝ) / (((X.val ∪ Y.val).card + 1 : ℕ) : ℝ)) = 0 := by
    have h1 : ∑ i : Fin 840, (∑ X : K, v X * (if X.val ⊆ A i then (1 : ℝ) else 0)) ^ 2 = 0 := by
      simp_rw [hLv]; simp
    have h2 : ∑ i : Fin 840, (∑ X : K, v X * (if X.val ⊆ A i then (1 : ℝ) else 0)) ^ 2 =
        ∑ X : K, ∑ Y : K, v X * v Y * (∑ i : Fin 840, if X.val ∪ Y.val ⊆ A i then (1 : ℝ) else 0) := by
      calc ∑ i : Fin 840, (∑ X : K, v X * (if X.val ⊆ A i then (1 : ℝ) else 0)) ^ 2
          = ∑ i : Fin 840, ∑ X : K, ∑ Y : K,
              v X * v Y * (if X.val ∪ Y.val ⊆ A i then (1 : ℝ) else 0) := by
            refine 𝒢                rfl (fun i _ => ?_)
            rw [sq, 𝓽             ]
            refine 𝒢                rfl (fun X _ => ?_)
            rw [𝒿             ]
            refine 𝒢                rfl (fun Y _ => ?_)
            by_cases hX : X.val ⊆ A i <;> by_cases hY : Y.val ⊆ A i
            · rw [if_pos hX, if_pos hY, if_pos (𝓐                   hX hY)]; ring
            · rw [if_pos hX, if_neg hY, if_neg (fun h => hY (𝒩                   𝓆                         h))]; ring
            · rw [if_neg hX, if_pos hY, if_neg (fun h => hX (𝒩                   𝓀                        h))]; ring
            · rw [if_neg hX, if_neg hY, if_neg (fun h => hX (𝒩                   𝓀                        h))]; ring
        _ = ∑ X : K, ∑ Y : K, ∑ i : Fin 840,
              v X * v Y * (if X.val ∪ Y.val ⊆ A i then (1 : ℝ) else 0) := by
            rw [𝒽              ]
            refine 𝒢                rfl (fun X _ => 𝒽              )
        _ = ∑ X : K, ∑ Y : K, v X * v Y * (∑ i : Fin 840, if X.val ∪ Y.val ⊆ A i then (1 : ℝ) else 0) := by
            refine 𝒢                rfl (fun X _ => 𝒢                rfl (fun Y _ => ?_))
            rw [← 𝒿             ]
    rw [← h1, h2]
    refine 𝒢                rfl (fun X _ => 𝒢                rfl (fun Y _ => ?_))
    have hge3 : 3 ≤ (X.val ∪ Y.val).card := by
      calc 3 = X.val.card := X.property.symm
        _ ≤ (X.val ∪ Y.val).card := 𝓔                   𝓀                       
    have hle6 : (X.val ∪ Y.val).card ≤ 6 := by
      calc (X.val ∪ Y.val).card ≤ X.val.card + Y.val.card := 𝓺                    _ _
        _ = 6 := by rw [X.property, Y.property]
    rw [hf_exact (X.val ∪ Y.val) hge3 hle6]
  let w : Finset (Fin 31) → ℝ := fun B =>
    (840 : ℝ) / (((32 : ℕ) : ℝ) * ((31 : ℕ).choose B.card : ℝ))
  have hw_pos : ∀ B : Finset (Fin 31), 0 < w B := by
    intro B
    apply div_pos (by norm_num)
    apply mul_pos (by norm_num)
    exact 𝔀.mpr            (𝔢              (by
      have := 𝓱                   B
      simpa using this))
  have hsum_sq_zero :
      ∑ B : Finset (Fin 31), w B * (∑ X : K, v X * (if X.val ⊆ B then (1 : ℝ) else 0)) ^ 2 = 0 := by
    have hexpand :
        ∑ B : Finset (Fin 31), w B * (∑ X : K, v X * (if X.val ⊆ B then (1 : ℝ) else 0)) ^ 2 =
        ∑ X : K, ∑ Y : K, v X * v Y *
          (∑ B : Finset (Fin 31), if X.val ∪ Y.val ⊆ B then w B else 0) := by
      calc ∑ B : Finset (Fin 31), w B * (∑ X : K, v X * (if X.val ⊆ B then (1 : ℝ) else 0)) ^ 2
          = ∑ B : Finset (Fin 31), ∑ X : K, ∑ Y : K,
              v X * v Y * (if X.val ∪ Y.val ⊆ B then w B else 0) := by
            refine 𝒢                rfl (fun B _ => ?_)
            rw [sq, 𝓽             , 𝒿             ]
            refine 𝒢                rfl (fun X _ => ?_)
            rw [𝒿             , 𝒿             ]
            refine 𝒢                rfl (fun Y _ => ?_)
            by_cases hX : X.val ⊆ B <;> by_cases hY : Y.val ⊆ B
            · rw [if_pos hX, if_pos hY, if_pos (𝓐                   hX hY)]; ring
            · rw [if_pos hX, if_neg hY, if_neg (fun h => hY (𝒩                   𝓆                         h))]; ring
            · rw [if_neg hX, if_pos hY, if_neg (fun h => hX (𝒩                   𝓀                        h))]; ring
            · rw [if_neg hX, if_neg hY, if_neg (fun h => hX (𝒩                   𝓀                        h))]; ring
        _ = ∑ X : K, ∑ Y : K, ∑ B : Finset (Fin 31),
              v X * v Y * (if X.val ∪ Y.val ⊆ B then w B else 0) := by
            rw [𝒽              ]
            refine 𝒢                rfl (fun X _ => 𝒽              )
        _ = ∑ X : K, ∑ Y : K, v X * v Y *
              (∑ B : Finset (Fin 31), if X.val ∪ Y.val ⊆ B then w B else 0) := by
            refine 𝒢                rfl (fun X _ => 𝒢                rfl (fun Y _ => ?_))
            rw [← 𝒿             ]
    rw [hexpand]
    trans (∑ X : K, ∑ Y : K, v X * v Y * ((840 : ℝ) / (((X.val ∪ Y.val).card + 1 : ℕ) : ℝ)))
    · refine 𝒢                rfl (fun X _ => 𝒢                rfl (fun Y _ => ?_))
      congr 1
      have hsw := sum_weight_superset (X.val ∪ Y.val)
      simp only [𝒾               ] at hsw
      calc (∑ B : Finset (Fin 31), if X.val ∪ Y.val ⊆ B then w B else 0)
          = (840 : ℝ) * ∑ B : Finset (Fin 31),
              if X.val ∪ Y.val ⊆ B then (1 : ℝ) / (((31 + 1 : ℕ) : ℝ) * ((31 : ℕ).choose B.card : ℝ))
              else 0 := by
            rw [𝒿             ]
            refine 𝒢                rfl (fun B _ => ?_)
            split_ifs
            · simp only [w]; ring
            · ring
        _ = (840 : ℝ) * (1 / (((X.val ∪ Y.val).card + 1 : ℕ) : ℝ)) := by rw [hsw]
        _ = (840 : ℝ) / (((X.val ∪ Y.val).card + 1 : ℕ) : ℝ) := by ring
    · exact hquad0
  have hall_zero : ∀ B : Finset (Fin 31),
      ∑ X : K, v X * (if X.val ⊆ B then (1 : ℝ) else 0) = 0 := by
    intro B
    have hnonneg : ∀ B' ∈ (𝒥           : Finset (Finset (Fin 31))),
        0 ≤ w B' * (∑ X : K, v X * (if X.val ⊆ B' then (1 : ℝ) else 0)) ^ 2 :=
      fun B' _ => mul_nonneg (le_of_lt (hw_pos B')) (sq_nonneg _)
    have hterm0 := (𝕞                                hnonneg).mp hsum_sq_zero B (𝒦               B)
    rcases mul_eq_zero.mp hterm0 with hw0 | hsq0
    · exact False.elim ((ne_of_gt (hw_pos B)) hw0)
    · exact sq_eq_zero_iff.mp hsq0
  apply hv_ne
  ext X₀
  have hB := hall_zero X₀.val
  rw [𝓒                    X₀] at hB
  · simpa using hB
  · intro X _ hne
    have hnsub : ¬ (X.val ⊆ X₀.val) := by
      intro hsub
      have heq : X.val = X₀.val := 𝔗                              hsub (by rw [X.property, X₀.property])
      exact hne (Subtype.ext heq)
    simp [hnsub]
  · intro hnot
    exact False.elim (hnot (𝒦               X₀))

/-! ### Part 3: General lower bound c t * sqrt m / (4 * 4^t) <= g -/

lemma beta_alt_sum (a b : ℕ) :
    ∑ k ∈ 𝓌            (b + 1),
      (-1 : ℝ) ^ k * (b.choose k : ℝ) / ((a + k + 1 : ℕ) : ℝ) =
    (a.factorial : ℝ) * (b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp [𝓵                 ]
    have hfa : (a.factorial : ℝ) ≠ 0 := 𝓻.mpr                (𝔱                     a)
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hfa, ha1]
  | succ b ih =>
    have hsplit :
        ∑ k ∈ 𝓌            (b + 2),
          (-1 : ℝ) ^ k * ((b + 1).choose k : ℝ) / ((a + k + 1 : ℕ) : ℝ) =
        (∑ k ∈ 𝓌            (b + 1),
          (-1 : ℝ) ^ k * (b.choose k : ℝ) / ((a + k + 1 : ℕ) : ℝ)) -
        (∑ j ∈ 𝓌            (b + 1),
          (-1 : ℝ) ^ j * (b.choose j : ℝ) / (((a + 1) + j + 1 : ℕ) : ℝ)) := by
      rw [𝔦                     ]
      simp only [pow_zero, Nat.choose_zero_right, 𝕌           , mul_one, add_zero, one_mul]
      have hsub :
          ∑ k ∈ 𝓌            (b + 1),
            (-1 : ℝ) ^ (k + 1) * ((b + 1).choose (k + 1) : ℝ) / ((a + (k + 1) + 1 : ℕ) : ℝ) =
          (∑ k ∈ 𝓌            b,
            (-1 : ℝ) ^ (k + 1) * (b.choose (k + 1) : ℝ) / ((a + (k + 1) + 1 : ℕ) : ℝ)) -
          (∑ k ∈ 𝓌            (b + 1),
            (-1 : ℝ) ^ k * (b.choose k : ℝ) / (((a + 1) + k + 1 : ℕ) : ℝ)) := by
        have hstep :
            ∑ k ∈ 𝓌            (b + 1),
              (-1 : ℝ) ^ (k + 1) * ((b + 1).choose (k + 1) : ℝ) / ((a + (k + 1) + 1 : ℕ) : ℝ) =
            (∑ k ∈ 𝓌            (b + 1),
              (-1 : ℝ) ^ (k + 1) * (b.choose (k + 1) : ℝ) / ((a + (k + 1) + 1 : ℕ) : ℝ)) -
            (∑ k ∈ 𝓌            (b + 1),
              (-1 : ℝ) ^ k * (b.choose k : ℝ) / (((a + 1) + k + 1 : ℕ) : ℝ)) := by
          rw [← 𝓩                     ]
          refine 𝒢                rfl (fun k _ => ?_)
          rw [𝔷                   , Nat.cast_add, pow_succ]
          have hidx : a + (k + 1) + 1 = a + 1 + k + 1 := by omega
          rw [hidx]
          ring
        rw [hstep]
        congr 1
        rw [𝕘                    , 𝔅                        (Nat.lt_succ_self b)]
        simp
      rw [hsub]
      have hfirst :
          (∑ k ∈ 𝓌            (b + 1),
            (-1 : ℝ) ^ k * (b.choose k : ℝ) / ((a + k + 1 : ℕ) : ℝ)) =
          (∑ k ∈ 𝓌            b,
            (-1 : ℝ) ^ (k + 1) * (b.choose (k + 1) : ℝ) / ((a + (k + 1) + 1 : ℕ) : ℝ)) +
          1 / ((a + 1 : ℕ) : ℝ) := by
        rw [𝔦                     ]
        simp
      linarith
    rw [hsplit, ih a, ih (a + 1)]
    have hfac1 : ((a + (b + 1) + 1).factorial : ℝ) =
        (((a + b + 2 : ℕ) : ℝ)) * ((a + b + 1).factorial : ℝ) := by
      have : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
      rw [this, 𝓵                 , 𝔙           ]
    have hfac2 : (((a + 1) + b + 1).factorial : ℝ) =
        (((a + b + 2 : ℕ) : ℝ)) * ((a + b + 1).factorial : ℝ) := by
      have : (a + 1) + b + 1 = (a + b + 1) + 1 := by omega
      rw [this, 𝓵                 , 𝔙           ]
    have hfaca : ((a + 1).factorial : ℝ) = ((a + 1 : ℕ) : ℝ) * (a.factorial : ℝ) := by
      rw [𝓵                 , 𝔙           ]
    have hfacb : ((b + 1).factorial : ℝ) = ((b + 1 : ℕ) : ℝ) * (b.factorial : ℝ) := by
      rw [𝓵                 , 𝔙           ]
    have hnz1 : ((a + b + 1).factorial : ℝ) ≠ 0 := 𝓻.mpr                (𝔱                     _)
    have hnz2 : ((a + b + 2 : ℕ) : ℝ) ≠ 0 := 𝓻.mpr                (𝕃                _)
    rw [hfac1, hfac2, hfaca, hfacb]
    field_simp [hnz1, hnz2]
    push_cast
    ring

def cXY {b : ℕ} (X Y : Finset (Fin b)) (j : Fin b) (U : Finset Bool) : ℝ :=
  if j ∈ X ∧ j ∈ Y then
    if U = {true} then 1
    else if U = {false} then 1
    else if U = {false, true} then -2
    else 0
  else
    if U = {true} then 1
    else if U = {false} then -1
    else 0

lemma sum_finset_bool (f : Finset Bool → ℝ) :
    ∑ U : Finset Bool, f U = f ∅ + f {true} + f {false} + f {false, true} := by
  have huniv : (𝒥           : Finset (Finset Bool)) =
      {∅, {true}, {false}, {false, true}} := by decide
  rw [huniv, 𝓭                 (by decide), 𝓭                 (by decide),
    𝓭                 (by decide), 𝕗                   ]
  ring

lemma sum_cXY_ind {b : ℕ} (A : Finset (Fin b × Bool)) (X Y : Finset (Fin b)) (j : Fin b)
    (hj : j ∈ X ∪ Y) :
    (∑ U : Finset Bool, cXY X Y j U * (if ∀ e ∈ U, (j, e) ∈ A then (1 : ℝ) else 0)) =
      (if j ∈ X then ((if (j, true) ∈ A then (1 : ℝ) else 0) - (if (j, false) ∈ A then 1 else 0)) else 1) *
      (if j ∈ Y then ((if (j, true) ∈ A then (1 : ℝ) else 0) - (if (j, false) ∈ A then 1 else 0)) else 1) := by
  rw [sum_finset_bool]
  have h1 : (∅ : Finset Bool) ≠ {false, true} := by decide
  have h2 : ({true} : Finset Bool) ≠ {false, true} := by decide
  have h3 : ({false} : Finset Bool) ≠ {false, true} := by decide
  have h4 : ({false, true} : Finset Bool) ≠ {true} := by decide
  have h5 : ({false, true} : Finset Bool) ≠ {false} := by decide
  unfold cXY
  by_cases hX : j ∈ X <;> by_cases hY : j ∈ Y
  · simp only [hX, hY, and_self, ite_true, h1, h2, h3, h4, h5]
    by_cases hT : (j, true) ∈ A <;> by_cases hF : (j, false) ∈ A <;> (simp [hT, hF]; try ring)
  · simp only [hX, hY, and_false, ite_false, ite_true, mul_one, h1, h2, h3, h4, h5]
    by_cases hT : (j, true) ∈ A <;> by_cases hF : (j, false) ∈ A <;> simp [hT, hF]
  · simp only [hX, hY, false_and, ite_false, ite_true, one_mul, h1, h2, h3, h4, h5]
    by_cases hT : (j, true) ∈ A <;> by_cases hF : (j, false) ∈ A <;> simp [hT, hF]
  · exfalso
    rcases 𝒸.mp                hj with h | h
    · exact hX h
    · exact hY h

lemma sum_abs_cXY {b : ℕ} (X Y : Finset (Fin b)) (j : Fin b) :
    (∑ U : Finset Bool, |cXY X Y j U|) = if j ∈ X ∧ j ∈ Y then 4 else 2 := by
  rw [sum_finset_bool]
  have h1 : (∅ : Finset Bool) ≠ {false, true} := by decide
  have h2 : ({true} : Finset Bool) ≠ {false, true} := by decide
  have h3 : ({false} : Finset Bool) ≠ {false, true} := by decide
  have h4 : ({false, true} : Finset Bool) ≠ {true} := by decide
  have h5 : ({false, true} : Finset Bool) ≠ {false} := by decide
  unfold cXY
  by_cases h : j ∈ X ∧ j ∈ Y
  · simp [h, h1, h4, h5]; norm_num
  · simp [h, h4, h5]; norm_num

set_option maxHeartbeats 800000 in
lemma part3 (b t m : ℕ) (hm : 0 < m) (h2m : 2 * m ≤ b.choose t)
    (r : Fin m → Option (Fin b × Bool) ≃ Fin (2 * b + 1)) (g : ℝ)
    (hbal : balanced (fun i a => (r i a).val) g) :
    c t * 𝓑         m / (4 * 4 ^ t) ≤ g := by
  have hg_nonneg : 0 ≤ g := by
    have h0 := hbal {none} none none (𝔞                         none) (𝔞                         none)
    simpa using h0
  have hinj : ∀ i : Fin m, 𝓥                  (fun y => (r i y).val) :=
    fun i a b h => (r i).injective (Fin.ext h)
  let A : Fin m → Finset (Fin b × Bool) := fun i =>
    𝒥.filter           (fun p => (r i none).val < (r i (some p)).val)
  have hwins_T : ∀ T : Finset (Fin b × Bool),
      wins (fun i y => (r i y).val) (insert none (T.image some)) none =
      ∑ i : Fin m, if T ⊆ A i then (1 : ℝ) else 0 := by
    intro T
    unfold wins
    refine 𝒢                rfl (fun i _ => ?_)
    have herase : (insert (none : Option (Fin b × Bool)) (T.image some)).erase none = T.image some := by
      refine 𝔏                   ?_; simp
    rw [herase]
    have hiff : (∀ y ∈ T.image some, (r i none).val < (r i y).val) ↔ T ⊆ A i := by
      constructor
      · intro h p hp
        exact 𝒞.mpr                 ⟨𝒦               p, h (some p) (𝔤                       some hp)⟩
      · intro h y hy
        rcases 𝓊.mp                hy with ⟨p, hp, rfl⟩
        exact (𝒞.mp                 (h hp)).2
    by_cases hc : T ⊆ A i
    · rw [if_pos (hiff.mpr hc), if_pos hc]
    · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]
  have hf_approx : ∀ T : Finset (Fin b × Bool),
      |(∑ i : Fin m, if T ⊆ A i then (1 : ℝ) else 0) - (m : ℝ) / ((T.card + 1 : ℕ) : ℝ)| ≤ g := by
    intro T
    let S : Finset (Option (Fin b × Bool)) := insert none (T.image some)
    have hnone_not : (none : Option (Fin b × Bool)) ∉ T.image some := by simp
    have hScard : S.card = T.card + 1 := by
      rw [𝓗                            hnone_not,
        𝓨                              T (𝔨                     _)]
    have h1 := abs_wins_sub_avg_le (fun i y => (r i y).val) hinj S none (𝓇                      none _) g
      (fun x hx y hy => hbal S x y hx hy)
    rw [𝒾               , hScard] at h1
    dsimp only [S] at h1
    rw [hwins_T T] at h1
    exact h1
  let φ : Fin m → Finset (Fin b) → ℝ := fun i X =>
    ∏ j ∈ X, ((if (j, true) ∈ A i then (1 : ℝ) else 0) - (if (j, false) ∈ A i then 1 else 0))
  let K := { X : Finset (Fin b) // X.card = t }
  have hKcard : 𝓓            K = b.choose t := by
    have h1 : 𝓓            K = ((𝒥           : Finset (Fin b)).powersetCard t).card := by
      refine 𝔡                       ((𝒥           : Finset (Fin b)).powersetCard t) ?_
      intro X; simp [𝒜                      ]
    rw [h1, 𝓖                       , 𝒹               , 𝒾               ]
  let G : K → K → ℝ := fun X Y => ∑ i : Fin m, φ i X.val * φ i Y.val
  let M : K → K → ℝ := fun X Y => if X = Y then (m : ℝ) * c t else 0
  have hGM : ∀ X Y : K, |G X Y - M X Y| ≤ (4 : ℝ) ^ t * g := by
    intro X Y
    let D := X.val ∪ Y.val
    have hprod_expand : ∀ i : Fin m,
        φ i X.val * φ i Y.val =
        ∑ f : (∀ j ∈ D, Finset Bool),
          (∏ j ∈ D.attach, cXY X.val Y.val j.val (f j.val j.property)) *
          (if (D.attach.biUnion (fun j => (f j.val j.property).image (fun u => (j.val, u)))) ⊆ A i
           then (1 : ℝ) else 0) := by
      intro i
      have h1 : φ i X.val * φ i Y.val =
          ∏ j ∈ D,
            ((if j ∈ X.val then ((if (j, true) ∈ A i then (1 : ℝ) else 0) - (if (j, false) ∈ A i then 1 else 0)) else 1) *
             (if j ∈ Y.val then ((if (j, true) ∈ A i then (1 : ℝ) else 0) - (if (j, false) ∈ A i then 1 else 0)) else 1)) := by
        rw [𝔣                      ]
        congr 1
        · rw [𝔮                  , 𝓬.mpr                     𝓀                       ]
        · rw [𝔮                  , 𝓬.mpr                     𝓆                        ]
      rw [h1]
      have h2 : ∏ j ∈ D,
          ((if j ∈ X.val then ((if (j, true) ∈ A i then (1 : ℝ) else 0) - (if (j, false) ∈ A i then 1 else 0)) else 1) *
           (if j ∈ Y.val then ((if (j, true) ∈ A i then (1 : ℝ) else 0) - (if (j, false) ∈ A i then 1 else 0)) else 1)) =
          ∏ j ∈ D.attach, ∑ U : Finset Bool,
            cXY X.val Y.val j.val U * (if ∀ u ∈ U, (j.val, u) ∈ A i then (1 : ℝ) else 0) := by
        rw [← 𝔲                  D]
        refine 𝓘                 rfl (fun j _ => (sum_cXY_ind (A i) X.val Y.val j.val j.property).symm)
      rw [h2, ← 𝓦                    , 𝔓               ]
      refine 𝔉              (fun f _ => fun j hj => f ⟨j, hj⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact 𝒦               _
      · intro f₁ _ f₂ _ h
        funext ⟨j, hj⟩
        exact congrFun (congrFun h j) hj
      · intro f _
        exact ⟨fun j => f j.val j.property, 𝒦               _, rfl⟩
      · intro f _
        rw [𝓦                    , 𝔣                      ]
        congr 1
        have hiff : (∀ j ∈ D.attach, ∀ u ∈ f j, (j.val, u) ∈ A i) ↔
            (D.attach.biUnion (fun j => (f j).image (fun u => (j.val, u)))) ⊆ A i := by
          simp [𝕦                      ]
        by_cases hc : ∀ j ∈ D.attach, ∀ u ∈ f j, (j.val, u) ∈ A i
        · rw [if_pos (hiff.mp hc)]
          refine 𝕤                  (fun j hj => if_pos (hc j hj))
        · rw [if_neg (fun h => hc (hiff.mpr h))]
          push Not at hc
          rcases hc with ⟨j, hj, u, hu, hnot⟩
          exact 𝔍                   hj (if_neg (fun h => hnot (h u hu)))
    let Tfun : (∀ j ∈ D, Finset Bool) → Finset (Fin b × Bool) :=
      fun f => D.attach.biUnion (fun j => (f j.val j.property).image (fun u => (j.val, u)))
    let wfun : (∀ j ∈ D, Finset Bool) → ℝ :=
      fun f => ∏ j ∈ D.attach, cXY X.val Y.val j.val (f j.val j.property)
    have hTcard : ∀ f, (Tfun f).card = ∑ j ∈ D.attach, (f j.val j.property).card := by
      intro f
      rw [𝔐                  ]
      · refine 𝒢                rfl (fun j _ => ?_)
        exact 𝓨                              _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro j₁ _ j₂ _ hne
        dsimp only [𝔚             ]
        rw [𝒪                   ]
        intro p hp1 hp2
        rcases 𝓊.mp                hp1 with ⟨u₁, _, rfl⟩
        rcases 𝓊.mp                hp2 with ⟨u₂, _, heq⟩
        exact hne (Subtype.ext (Prod.mk.inj heq).1.symm)
    have hG_eq : G X Y = ∑ f : (∀ j ∈ D, Finset Bool),
        wfun f * (∑ i : Fin m, if Tfun f ⊆ A i then (1 : ℝ) else 0) := by
      calc G X Y
          = ∑ i : Fin m, ∑ f : (∀ j ∈ D, Finset Bool),
              wfun f * (if Tfun f ⊆ A i then (1 : ℝ) else 0) :=
            𝒢                rfl (fun i _ => hprod_expand i)
        _ = ∑ f : (∀ j ∈ D, Finset Bool), ∑ i : Fin m,
              wfun f * (if Tfun f ⊆ A i then (1 : ℝ) else 0) := 𝒽              
        _ = ∑ f : (∀ j ∈ D, Finset Bool),
              wfun f * (∑ i : Fin m, if Tfun f ⊆ A i then (1 : ℝ) else 0) :=
            𝒢                rfl (fun f _ => (𝒿              _ _ _).symm)
    have hw_l1 : ∑ f : (∀ j ∈ D, Finset Bool), |wfun f| = (4 : ℝ) ^ t := by
      have h1 : ∑ f : (∀ j ∈ D, Finset Bool), |wfun f| =
          ∏ j ∈ D, ∑ U : Finset Bool, |cXY X.val Y.val j U| := by
        rw [← 𝔲                  D, ← 𝓦                    , 𝔓               ]
        refine 𝔉              (fun f _ => fun j => f j.val j.property) ?_ ?_ ?_ ?_
        · intro _ _; exact 𝒦               _
        · intro f₁ _ f₂ _ h
          funext j hj
          exact congrFun h ⟨j, hj⟩
        · intro f _
          exact ⟨fun j hj => f ⟨j, hj⟩, 𝒦               _, rfl⟩
        · intro f _
          rw [𝓦                    ]
          exact 𝕱               _ _
      rw [h1]
      simp_rw [sum_abs_cXY]
      have hprod_val : (∏ j ∈ D, if j ∈ X.val ∧ j ∈ Y.val then (4 : ℝ) else 2) =
          (4 : ℝ) ^ (X.val ∩ Y.val).card * (2 : ℝ) ^ (D \ (X.val ∩ Y.val)).card := by
        rw [← 𝔊                                      D (fun j => j ∈ X.val ∧ j ∈ Y.val)]
        have hf1 : D.filter (fun j => j ∈ X.val ∧ j ∈ Y.val) = X.val ∩ Y.val := by
          ext j; simp [D, 𝒸               , 𝓯               ]; tauto
        have hf2 : D.filter (fun j => ¬ (j ∈ X.val ∧ j ∈ Y.val)) = D \ (X.val ∩ Y.val) := by
          ext j; simp [D, 𝒴               , 𝓯               ]
        rw [hf1, hf2,
          𝓘                 rfl (fun j hj => if_pos (𝓯.mp                hj)),
          𝓘                 rfl (fun j hj => if_neg (fun h => (𝒴.mp                hj).2 (𝓯.mpr                h))),
          𝔁                , 𝔁                ]
      rw [hprod_val]
      have hcard_diff : (D \ (X.val ∩ Y.val)).card = 2 * (t - (X.val ∩ Y.val).card) := by
        have hsub : X.val ∩ Y.val ⊆ D := 𝒩                   𝔃                        𝓀                       
        have hle : (X.val ∩ Y.val).card ≤ t := by
          calc (X.val ∩ Y.val).card ≤ X.val.card := 𝓔                   𝔃                       
            _ = t := X.property
        have hu := 𝓶                                X.val Y.val
        rw [X.property, Y.property] at hu
        rw [𝒶                           hsub]
        dsimp only [D]
        omega
      rw [hcard_diff, pow_mul]
      have h2sq : ((2 : ℝ) ^ 2) = 4 := by norm_num
      rw [h2sq, ← pow_add]
      have hle : (X.val ∩ Y.val).card ≤ t := by
        calc (X.val ∩ Y.val).card ≤ X.val.card := 𝓔                   𝔃                       
          _ = t := X.property
      rw [𝕁                 hle]
    have hM_eq : M X Y = ∑ f : (∀ j ∈ D, Finset Bool),
        wfun f * ((m : ℝ) / (((Tfun f).card + 1 : ℕ) : ℝ)) := by
      by_cases hXY : X = Y
      · subst hXY
        simp only [M, ite_true]
        have hDX : D = X.val := 𝕖                       _
        let swap_sum := ∑ f : (∀ j ∈ D, Finset Bool),
          wfun f * ((m : ℝ) / (((Tfun f).card + 1 : ℕ) : ℝ))
        -- Group by K2 = { j in D.attach | (f j).card = 2 }
        have hgroup :
            (∑ f : (∀ j ∈ D, Finset Bool),
              wfun f / (((Tfun f).card + 1 : ℕ) : ℝ)) = c t := by
          -- Only f with every f j nonempty contribute
          have hcard_eq : D.card = t := by rw [hDX, X.property]
          -- Sum over subsets S of D.attach (representing where f j = {false, true})
          let S_of : (∀ j ∈ D, Finset Bool) → Finset { j // j ∈ D } :=
            fun f => D.attach.filter (fun j => f j.val j.property = {false, true})
          have hfiber :
              (∑ f : (∀ j ∈ D, Finset Bool), wfun f / (((Tfun f).card + 1 : ℕ) : ℝ)) =
              ∑ S ∈ (𝒥           : Finset (Finset { j // j ∈ D })),
                ∑ f ∈ (𝒥           : Finset (∀ j ∈ D, Finset Bool)).filter (fun f => S_of f = S),
                  wfun f / (((Tfun f).card + 1 : ℕ) : ℝ) := by
            rw [← 𝓷                               (g := S_of) (fun _ _ => 𝒦               _)]
          rw [hfiber]
          have hinner : ∀ S : Finset { j // j ∈ D },
              (∑ f ∈ (𝒥           : Finset (∀ j ∈ D, Finset Bool)).filter (fun f => S_of f = S),
                wfun f / (((Tfun f).card + 1 : ℕ) : ℝ)) =
              (2 : ℝ) ^ t * (-1 : ℝ) ^ S.card / ((t + S.card + 1 : ℕ) : ℝ) := by
            intro S
            have hterm : ∀ f ∈ (𝒥           : Finset (∀ j ∈ D, Finset Bool)).filter (fun f => S_of f = S),
                wfun f / (((Tfun f).card + 1 : ℕ) : ℝ) =
                wfun f / ((t + S.card + 1 : ℕ) : ℝ) := by
              intro f hf
              by_cases hw0 : wfun f = 0
              · simp [hw0]
              · have hne_empty : ∀ j ∈ D.attach, f j.val j.property ≠ ∅ := by
                  intro j hj hempty
                  apply hw0
                  apply 𝔍                   hj
                  have h1 : (∅ : Finset Bool) ≠ {false, true} := by decide
                  simp [cXY, hempty, h1]
                have hcard_f : (Tfun f).card = t + S.card := by
                  rw [hTcard f]
                  have hsplit_sum :
                      ∑ j ∈ D.attach, (f j.val j.property).card =
                      ∑ j ∈ D.attach, (1 + if f j.val j.property = {false, true} then 1 else 0) := by
                    refine 𝒢                rfl (fun j hj => ?_)
                    have hne := hne_empty j hj
                    have hall : f j.val j.property = ∅ ∨ f j.val j.property = {true} ∨
                        f j.val j.property = {false} ∨ f j.val j.property = {false, true} := by
                      have : f j.val j.property ∈ ({∅, {true}, {false}, {false, true}} : Finset (Finset Bool)) := by
                        have huniv : (𝒥           : Finset (Finset Bool)) =
                            {∅, {true}, {false}, {false, true}} := by decide
                        rw [← huniv]; exact 𝒦               _
                      simpa using this
                    rcases hall with h | h | h | h
                    · exact False.elim (hne h)
                    · rw [h]; decide
                    · rw [h]; decide
                    · rw [h]; decide
                  rw [hsplit_sum, 𝓁                     , 𝒯               , smul_eq_mul, mul_one,
                    𝓾                 , hcard_eq, ← 𝓍                 ]
                  have hS_eq : S_of f = S := (𝒞.mp                 hf).2
                  rw [← hS_eq]
                rw [hcard_f]
            rw [𝒢                rfl hterm, ← 𝕂             ]
            congr 1
            have hsum_w :
                (∑ f ∈ (𝒥           : Finset (∀ j ∈ D, Finset Bool)).filter (fun f => S_of f = S),
                  wfun f) =
                ∏ j ∈ D.attach,
                  (if j ∈ S then cXY X.val X.val j.val {false, true}
                   else ∑ U ∈ ({ {true}, {false} } : Finset (Finset Bool)), cXY X.val X.val j.val U) := by
              -- Rewrite as product over j in D.attach of sum over allowed U
              have hprod :
                  ∏ j ∈ D.attach,
                    (∑ U : Finset Bool,
                      if (U = {false, true} ↔ j ∈ S) then cXY X.val X.val j.val U else 0) =
                  ∑ f : (∀ j ∈ D, Finset Bool),
                    ∏ j ∈ D.attach,
                      (if (f j.val j.property = {false, true} ↔ j ∈ S) then cXY X.val X.val j.val (f j.val j.property) else 0) := by
                rw [← 𝓦                    , 𝔓               ]
                refine 𝔉              (fun f _ => fun j hj => f ⟨j, hj⟩) ?_ ?_ ?_ ?_
                · intro _ _; exact 𝒦               _
                · intro f₁ _ f₂ _ h
                  funext ⟨j, hj⟩; exact congrFun (congrFun h j) hj
                · intro f _; exact ⟨fun j => f j.val j.property, 𝒦               _, rfl⟩
                · intro _ _; rw [𝓦                    ]
              have hlhs :
                  (∑ f ∈ (𝒥           : Finset (∀ j ∈ D, Finset Bool)).filter (fun f => S_of f = S),
                    wfun f) =
                  ∑ f : (∀ j ∈ D, Finset Bool),
                    ∏ j ∈ D.attach,
                      (if (f j.val j.property = {false, true} ↔ j ∈ S) then cXY X.val X.val j.val (f j.val j.property) else 0) := by
                rw [𝓃                ]
                refine 𝒢                rfl (fun f _ => ?_)
                by_cases hSf : S_of f = S
                · rw [if_pos hSf]
                  refine 𝓘                 rfl (fun j hj => ?_)
                  have hiff : f j.val j.property = {false, true} ↔ j ∈ S := by
                    rw [← hSf]; simp [S_of, hj]
                  rw [if_pos hiff]
                · rw [if_neg hSf]
                  have hex : ∃ j ∈ D.attach, ¬ (f j.val j.property = {false, true} ↔ j ∈ S) := by
                    by_contra hall
                    push Not at hall
                    apply hSf
                    ext j
                    simp [S_of, hall j (𝔂                 D j)]
                  rcases hex with ⟨j, hj, hnot⟩
                  exact (𝔍                   hj (if_neg hnot)).symm
              rw [hlhs, ← hprod]
              refine 𝓘                 rfl (fun j _ => ?_)
              rw [sum_finset_bool]
              have h1 : (∅ : Finset Bool) ≠ {false, true} := by decide
              have h2 : ({true} : Finset Bool) ≠ {false, true} := by decide
              have h3 : ({false} : Finset Bool) ≠ {false, true} := by decide
              have h4 : ({false, true} : Finset Bool) ≠ {true} := by decide
              have h5 : ({false, true} : Finset Bool) ≠ {false} := by decide
              by_cases hjS : j ∈ S
              · simp [hjS, cXY, h1, h2, h3, h4, h5]
              · simp [hjS, cXY, h1, h2, h3]
                by_cases hjX : j.val ∈ X.val <;> simp [hjX]
            rw [hsum_w]
            have heval :
                (∏ j ∈ D.attach,
                  (if j ∈ S then cXY X.val X.val j.val {false, true}
                   else ∑ U ∈ ({ {true}, {false} } : Finset (Finset Bool)), cXY X.val X.val j.val U)) =
                ∏ j ∈ D.attach, (if j ∈ S then (-2 : ℝ) else 2) := by
              refine 𝓘                 rfl (fun j _ => ?_)
              have hjX : j.val ∈ X.val := by rw [← hDX]; exact j.property
              by_cases hjS : j ∈ S
              · have hne1 : ({false, true} : Finset Bool) ≠ {true} := by decide
                have hne2 : ({false, true} : Finset Bool) ≠ {false} := by decide
                simp [hjS, cXY, hjX, hne1, hne2]
              · simp [hjS, cXY, hjX]; norm_num
            rw [heval]
            rw [← 𝔊                                      D.attach (fun j => j ∈ S)]
            have hf1 : D.attach.filter (fun j => j ∈ S) = S := by
              ext j; simp
            have hf2 : D.attach.filter (fun j => j ∉ S) = D.attach \ S := by
              ext j; simp
            rw [hf1, hf2,
              𝓘                 rfl (fun j hj => if_pos hj),
              𝓘                 rfl (fun j hj => if_neg (𝒴.mp                hj).2),
              𝔁                , 𝔁                ]
            have hS_le : S.card ≤ t := by
              calc S.card ≤ D.attach.card := 𝓱                   S
                _ = t := by rw [𝓾                 , hcard_eq]
            have hdiff_card : (D.attach \ S).card = t - S.card := by
              rw [𝒶                           (fun j _ => 𝔂                 D j), 𝓾                 , hcard_eq]
            rw [hdiff_card]
            have hneg2 : (-2 : ℝ) ^ S.card = (-1 : ℝ) ^ S.card * (2 : ℝ) ^ S.card := by
              rw [← mul_pow]; norm_num
            rw [hneg2]
            calc (-1 : ℝ) ^ S.card * (2 : ℝ) ^ S.card * (2 : ℝ) ^ (t - S.card)
                = (2 : ℝ) ^ (S.card + (t - S.card)) * (-1 : ℝ) ^ S.card := by
                  rw [pow_add]; ring
              _ = (2 : ℝ) ^ t * (-1 : ℝ) ^ S.card := by rw [𝕁                 hS_le]
          rw [𝒢                rfl (fun S _ => hinner S)]
          -- Group S by S.card in range (t + 1)
          have hmap : ∀ S ∈ (𝒥           : Finset (Finset { j // j ∈ D })),
              S.card ∈ 𝓌            (t + 1) := by
            intro S _
            rw [𝔖               ]
            have : S.card ≤ D.attach.card := 𝓱                   S
            rw [𝓾                 , hcard_eq] at this
            omega
          rw [← 𝓷                               hmap]
          have hcard_fib : ∀ k ∈ 𝓌            (t + 1),
              ((𝒥           : Finset (Finset { j // j ∈ D })).filter (fun S => S.card = k)).card =
              t.choose k := by
            intro k _
            have h1 : (𝒥           : Finset (Finset { j // j ∈ D })).filter (fun S => S.card = k) =
                (𝒥           : Finset { j // j ∈ D }).powersetCard k := by
              ext S; simp [𝒜                      ]
            rw [h1, 𝓖                       , 𝒹               , 𝕒               , hcard_eq]
          have hsum_k :
              (∑ k ∈ 𝓌            (t + 1),
                ∑ S ∈ (𝒥           : Finset (Finset { j // j ∈ D })).filter (fun S => S.card = k),
                  (2 : ℝ) ^ t * (-1 : ℝ) ^ S.card / ((t + S.card + 1 : ℕ) : ℝ)) =
              (2 : ℝ) ^ t * ∑ k ∈ 𝓌            (t + 1),
                (-1 : ℝ) ^ k * (t.choose k : ℝ) / ((t + k + 1 : ℕ) : ℝ) := by
            rw [𝒿             ]
            refine 𝒢                rfl (fun k hk => ?_)
            have hconst : ∀ S ∈ (𝒥           : Finset (Finset { j // j ∈ D })).filter (fun S => S.card = k),
                (2 : ℝ) ^ t * (-1 : ℝ) ^ S.card / ((t + S.card + 1 : ℕ) : ℝ) =
                (2 : ℝ) ^ t * (-1 : ℝ) ^ k / ((t + k + 1 : ℕ) : ℝ) := by
              intro S hS; rw [(𝒞.mp                 hS).2]
            rw [𝒢                rfl hconst, 𝒯               , nsmul_eq_mul, hcard_fib k hk]
            ring
          rw [hsum_k, beta_alt_sum t t]
          unfold c
          have h2t : t + t + 1 = 2 * t + 1 := by omega
          rw [h2t]
          ring
        calc (m : ℝ) * c t
            = (m : ℝ) * ∑ f : (∀ j ∈ D, Finset Bool), wfun f / (((Tfun f).card + 1 : ℕ) : ℝ) := by
              rw [hgroup]
          _ = ∑ f : (∀ j ∈ D, Finset Bool), wfun f * ((m : ℝ) / (((Tfun f).card + 1 : ℕ) : ℝ)) := by
              rw [𝒿             ]
              refine 𝒢                rfl (fun f _ => by ring)
      · simp only [M, if_neg hXY]
        -- X != Y: find j0 in X \ Y and use involution flipping {true} <-> {false} at j0
        have hex' : ∃ j0 ∈ D, ¬ (j0 ∈ X.val ∧ j0 ∈ Y.val) := by
          by_cases hsub : X.val ⊆ Y.val
          · have heq : X.val = Y.val := 𝔗                              hsub (by rw [X.property, Y.property])
            exact False.elim (hXY (Subtype.ext heq))
          · rw [𝕥                ] at hsub
            rcases hsub with ⟨j0, hj0X, hj0nY⟩
            exact ⟨j0, 𝔪                     _ hj0X, fun h => hj0nY h.2⟩
        rcases hex' with ⟨j0, hj0D, hj0not⟩
        let flipU : Finset Bool → Finset Bool := fun U => U.image (!·)
        have hflip_invol : ∀ U : Finset Bool, flipU (flipU U) = U := by
          intro U
          simp only [flipU, 𝕧                 ]
          have hid : ((fun x : Bool => !x) ∘ (fun x : Bool => !x)) = id := by
            funext x; cases x <;> rfl
          rw [hid, 𝕨              ]
        have hflip_card : ∀ U : Finset Bool, (flipU U).card = U.card := by
          intro U
          exact 𝓨                              U (fun a b h => by cases a <;> cases b <;> simp_all)
        have hflip_cXY : ∀ U : Finset Bool, cXY X.val Y.val j0 (flipU U) = - cXY X.val Y.val j0 U := by
          intro U
          have hall : U = ∅ ∨ U = {true} ∨ U = {false} ∨ U = {false, true} := by
            have : U ∈ ({∅, {true}, {false}, {false, true}} : Finset (Finset Bool)) := by
              have huniv : (𝒥           : Finset (Finset Bool)) =
                  {∅, {true}, {false}, {false, true}} := by decide
              rw [← huniv]; exact 𝒦               _
            simpa using this
          rcases hall with rfl | rfl | rfl | rfl <;> simp [cXY, hj0not, flipU]
          have hne1 : ({true, false} : Finset Bool) ≠ {true} := by decide
          have hne2 : ({false, true} : Finset Bool) ≠ {false} := by decide
          simp [hne1, hne2]
        let inv : (∀ j ∈ D, Finset Bool) → (∀ j ∈ D, Finset Bool) :=
          fun f j hj => if j = j0 then flipU (f j hj) else f j hj
        have hinv_invol : ∀ f, inv (inv f) = f := by
          intro f; funext j hj
          by_cases h : j = j0
          · subst h; simp [inv, hflip_invol]
          · simp [inv, h]
        have hinv_card : ∀ f, (Tfun (inv f)).card = (Tfun f).card := by
          intro f
          rw [hTcard, hTcard]
          refine 𝒢                rfl (fun j _ => ?_)
          by_cases h : j.val = j0
          · simp [inv, h, hflip_card]
          · simp [inv, h]
        have hinv_w : ∀ f, wfun (inv f) = - wfun f := by
          intro f
          unfold wfun
          rw [← 𝔩                     D.attach _ (𝔂                 D ⟨j0, hj0D⟩)]
          rw [← 𝔩                     D.attach _ (𝔂                 D ⟨j0, hj0D⟩)]
          have h1 : cXY X.val Y.val j0 (inv f j0 hj0D) = - cXY X.val Y.val j0 (f j0 hj0D) := by
            simp [inv, hflip_cXY]
          have h2 : ∏ j ∈ D.attach.erase ⟨j0, hj0D⟩, cXY X.val Y.val j.val (inv f j.val j.property) =
              ∏ j ∈ D.attach.erase ⟨j0, hj0D⟩, cXY X.val Y.val j.val (f j.val j.property) := by
            refine 𝓘                 rfl (fun j hj => ?_)
            have hne : j.val ≠ j0 := fun heq => (𝓎                      hj) (Subtype.ext heq)
            simp [inv, hne]
          rw [h1, h2]; ring
        have hsum_neg :
            (∑ f : (∀ j ∈ D, Finset Bool), wfun f * ((m : ℝ) / (((Tfun f).card + 1 : ℕ) : ℝ))) =
            - (∑ f : (∀ j ∈ D, Finset Bool), wfun f * ((m : ℝ) / (((Tfun f).card + 1 : ℕ) : ℝ))) := by
          conv_lhs =>
            rw [← 𝔉              (fun f _ => inv f) (fun _ _ => 𝒦               _)
              (fun f₁ _ f₂ _ h => by
                have := congrArg inv h; rwa [hinv_invol, hinv_invol] at this)
              (fun f _ => ⟨inv f, 𝒦               _, hinv_invol f⟩)
              (fun _ _ => rfl)]
          rw [← 𝕚                     ]
          refine 𝒢                rfl (fun f _ => ?_)
          rw [hinv_w, hinv_card]; ring
        linarith
    rw [hG_eq, hM_eq, ← 𝓩                     ]
    calc |∑ f : (∀ j ∈ D, Finset Bool),
            (wfun f * (∑ i : Fin m, if Tfun f ⊆ A i then (1 : ℝ) else 0) -
             wfun f * ((m : ℝ) / (((Tfun f).card + 1 : ℕ) : ℝ)))|
        ≤ ∑ f : (∀ j ∈ D, Finset Bool),
            |wfun f * (∑ i : Fin m, if Tfun f ⊆ A i then (1 : ℝ) else 0) -
             wfun f * ((m : ℝ) / (((Tfun f).card + 1 : ℕ) : ℝ))| :=
          𝔟                         _ _
      _ = ∑ f : (∀ j ∈ D, Finset Bool),
            |wfun f| * |(∑ i : Fin m, if Tfun f ⊆ A i then (1 : ℝ) else 0) -
              ((m : ℝ) / (((Tfun f).card + 1 : ℕ) : ℝ))| := by
          refine 𝒢                rfl (fun f _ => ?_)
          rw [← mul_sub, abs_mul]
      _ ≤ ∑ f : (∀ j ∈ D, Finset Bool), |wfun f| * g :=
          𝒱                 (fun f _ => mul_le_mul_of_nonneg_left (hf_approx (Tfun f)) (abs_nonneg _))
      _ = (∑ f : (∀ j ∈ D, Finset Bool), |wfun f|) * g := (𝓽              _ _ _).symm
      _ = (4 : ℝ) ^ t * g := by rw [hw_l1]
  -- Now trace(G)^2 <= m * sum_{X, Y} G(X, Y)^2
  let C : Fin m → Fin m → ℝ := fun i j => ∑ X : K, φ i X.val * φ j X.val
  have htr : ∑ X : K, G X X = ∑ i : Fin m, C i i := by
    simp only [G, C]
    exact 𝒽              
  have htr2 : ∑ X : K, ∑ Y : K, (G X Y) ^ 2 = ∑ i : Fin m, ∑ j : Fin m, (C i j) ^ 2 := by
    have hL : ∑ X : K, ∑ Y : K, (G X Y) ^ 2 =
        ∑ X : K, ∑ Y : K, ∑ i : Fin m, ∑ j : Fin m,
          (φ i X.val * φ i Y.val) * (φ j X.val * φ j Y.val) := by
      refine 𝒢                rfl (fun X _ => 𝒢                rfl (fun Y _ => ?_))
      simp only [G, sq, 𝓽             , 𝒿             ]
      exact 𝒽              
    have hR : ∑ i : Fin m, ∑ j : Fin m, (C i j) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, ∑ X : K, ∑ Y : K,
          (φ i X.val * φ j X.val) * (φ i Y.val * φ j Y.val) := by
      refine 𝒢                rfl (fun i _ => 𝒢                rfl (fun j _ => ?_))
      simp only [C, sq, 𝓽             , 𝒿             ]
      exact 𝒽              
    rw [hL, hR]
    calc ∑ X : K, ∑ Y : K, ∑ i : Fin m, ∑ j : Fin m,
            (φ i X.val * φ i Y.val) * (φ j X.val * φ j Y.val)
        = ∑ X : K, ∑ i : Fin m, ∑ Y : K, ∑ j : Fin m,
            (φ i X.val * φ j X.val) * (φ i Y.val * φ j Y.val) := by
          refine 𝒢                rfl (fun X _ => ?_)
          rw [𝒽              ]
          refine 𝒢                rfl (fun i _ => 𝒢                rfl (fun Y _ =>
            𝒢                rfl (fun j _ => by ring)))
      _ = ∑ i : Fin m, ∑ X : K, ∑ j : Fin m, ∑ Y : K,
            (φ i X.val * φ j X.val) * (φ i Y.val * φ j Y.val) := by
          rw [𝒽              ]
          refine 𝒢                rfl (fun i _ => 𝒢                rfl (fun X _ => 𝒽              ))
      _ = ∑ i : Fin m, ∑ j : Fin m, ∑ X : K, ∑ Y : K,
            (φ i X.val * φ j X.val) * (φ i Y.val * φ j Y.val) := by
          refine 𝒢                rfl (fun i _ => 𝒽              )
  have htr_cs : (∑ X : K, G X X) ^ 2 ≤ (m : ℝ) * ∑ X : K, ∑ Y : K, (G X Y) ^ 2 := by
    rw [htr, htr2]
    have hcs := 𝕛                              (𝒥           : Finset (Fin m)) (fun _ => (1 : ℝ)) (fun i => C i i)
    simp only [one_mul, one_pow, 𝒯               , 𝒹               , 𝒾               , nsmul_eq_mul,
      mul_one] at hcs
    calc (∑ i : Fin m, C i i) ^ 2
        ≤ (m : ℝ) * ∑ i : Fin m, (C i i) ^ 2 := hcs
      _ ≤ (m : ℝ) * ∑ i : Fin m, ∑ j : Fin m, (C i j) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
          refine 𝒱                 (fun i _ => ?_)
          exact 𝓹                    (fun j _ => sq_nonneg (C i j)) (𝒦               i)
  -- Now finish the algebraic bound using N = b.choose t >= 2 * m
  let N : ℝ := (b.choose t : ℝ)
  have hN_eq : (𝓓            K : ℝ) = N := by dsimp only [N]; exact_mod_cast hKcard
  have hN_ge : 2 * (m : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast h2m
  have hm_pos : (0 : ℝ) < (m : ℝ) := 𝔀.mpr            hm
  have hN_pos : (0 : ℝ) < N := by linarith
  let E : ℝ := (4 : ℝ) ^ t * g
  have hE_nonneg : 0 ≤ E := mul_nonneg (by positivity) hg_nonneg
  let μ : ℝ := (∑ X : K, G X X) / N
  have htr_mu : ∑ X : K, G X X = N * μ := by
    simp only [μ]; field_simp [ne_of_gt hN_pos]
  have hdiag_var : ∑ X : K, (G X X) ^ 2 ≤ N * μ ^ 2 + N * E ^ 2 := by
    have h1 : ∑ X : K, (G X X - (m : ℝ) * c t) ^ 2 ≤ N * E ^ 2 := by
      calc ∑ X : K, (G X X - (m : ℝ) * c t) ^ 2
          ≤ ∑ _X : K, E ^ 2 := by
            refine 𝒱                 (fun X _ => ?_)
            have h := hGM X X
            simp only [M, ite_true] at h
            rw [← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (G X X - (m : ℝ) * c t)]) h
        _ = N * E ^ 2 := by simp [hN_eq]
    have h2 : ∑ X : K, (G X X - μ) ^ 2 ≤ ∑ X : K, (G X X - (m : ℝ) * c t) ^ 2 := by
      have hid : ∑ X : K, (G X X - (m : ℝ) * c t) ^ 2 =
          ∑ X : K, (G X X - μ) ^ 2 + N * (μ - (m : ℝ) * c t) ^ 2 := by
        have hstep : ∑ X : K, (G X X - (m : ℝ) * c t) ^ 2 =
            ∑ X : K, ((G X X - μ) ^ 2 + 2 * (μ - (m : ℝ) * c t) * (G X X - μ) + (μ - (m : ℝ) * c t) ^ 2) :=
          𝒢                rfl (fun X _ => by ring)
        rw [hstep, 𝓁                     , 𝓁                     , ← 𝒿             ]
        have hzero : ∑ X : K, (G X X - μ) = 0 := by
          rw [𝓩                     , htr_mu, 𝒯               , 𝒹               , nsmul_eq_mul, hN_eq]
          ring
        rw [hzero, mul_zero, add_zero, 𝒯               , 𝒹               , nsmul_eq_mul, hN_eq]
      nlinarith [sq_nonneg (μ - (m : ℝ) * c t)]
    have h3 : ∑ X : K, (G X X) ^ 2 = N * μ ^ 2 + ∑ X : K, (G X X - μ) ^ 2 := by
      have hstep : ∑ X : K, (G X X - μ) ^ 2 =
          ∑ X : K, (G X X) ^ 2 - 2 * μ * (∑ X : K, G X X) + N * μ ^ 2 := by
        have : ∑ X : K, (G X X - μ) ^ 2 =
            ∑ X : K, ((G X X) ^ 2 - 2 * μ * G X X + μ ^ 2) :=
          𝒢                rfl (fun X _ => by ring)
        rw [this, 𝓁                     , 𝓩                     , ← 𝒿             ,
          𝒯               , 𝒹               , nsmul_eq_mul, hN_eq]
      rw [hstep, htr_mu]; ring
    linarith
  have hoff_diag : ∑ X : K, ∑ Y ∈ 𝒥.erase           X, (G X Y) ^ 2 ≤ N * (N - 1) * E ^ 2 := by
    calc ∑ X : K, ∑ Y ∈ 𝒥.erase           X, (G X Y) ^ 2
        ≤ ∑ X : K, ∑ _Y ∈ 𝒥.erase           X, E ^ 2 := by
          refine 𝒱                 (fun X _ => 𝒱                 (fun Y hY => ?_))
          have hne : X ≠ Y := (𝓎                      hY).symm
          have h := hGM X Y
          simp only [M, if_neg hne, sub_zero] at h
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (G X Y)]) h
      _ = N * (N - 1) * E ^ 2 := by
          have hcard_er : ∀ X : K, ((𝒥.erase           X).card : ℝ) = N - 1 := by
            intro X
            rw [𝒵                        (𝒦               X), 𝒹               ,
              Nat.cast_sub (by rw [hKcard]; omega),
              hN_eq, 𝕌           ]
          simp only [𝒯               , nsmul_eq_mul, hcard_er, 𝒹               , hN_eq]
          ring
  have hsum_G2 : ∑ X : K, ∑ Y : K, (G X Y) ^ 2 ≤ N * μ ^ 2 + N ^ 2 * E ^ 2 := by
    have hsplit : ∑ X : K, ∑ Y : K, (G X Y) ^ 2 =
        (∑ X : K, (G X X) ^ 2) + ∑ X : K, ∑ Y ∈ 𝒥.erase           X, (G X Y) ^ 2 := by
      rw [← 𝓁                     ]
      refine 𝒢                rfl (fun X _ => ?_)
      rw [← 𝓮                    _ _ (𝒦               X)]
    rw [hsplit]
    nlinarith
  have hmu_sq : μ ^ 2 ≤ 2 * (m : ℝ) * E ^ 2 := by
    have h1 : (N * μ) ^ 2 ≤ (m : ℝ) * (N * μ ^ 2 + N ^ 2 * E ^ 2) := by
      calc (N * μ) ^ 2 = (∑ X : K, G X X) ^ 2 := by rw [htr_mu]
        _ ≤ (m : ℝ) * ∑ X : K, ∑ Y : K, (G X Y) ^ 2 := htr_cs
        _ ≤ (m : ℝ) * (N * μ ^ 2 + N ^ 2 * E ^ 2) := mul_le_mul_of_nonneg_left hsum_G2 (le_of_lt hm_pos)
    have h2 : N * ((N - (m : ℝ)) * μ ^ 2) ≤ N * ((m : ℝ) * N * E ^ 2) := by nlinarith
    have h3 : (N - (m : ℝ)) * μ ^ 2 ≤ (m : ℝ) * N * E ^ 2 := le_of_mul_le_mul_left h2 hN_pos
    have h4 : (N / 2) * μ ^ 2 ≤ (m : ℝ) * N * E ^ 2 := by
      have : N / 2 ≤ N - (m : ℝ) := by linarith
      nlinarith [sq_nonneg μ]
    have h5 : N * μ ^ 2 ≤ N * (2 * (m : ℝ) * E ^ 2) := by linarith
    exact le_of_mul_le_mul_left h5 hN_pos
  have hmu_ge : (m : ℝ) * c t - E ≤ μ := by
    have hsum_ge : N * ((m : ℝ) * c t - E) ≤ ∑ X : K, G X X := by
      calc N * ((m : ℝ) * c t - E) = ∑ _X : K, ((m : ℝ) * c t - E) := by simp [hN_eq]; ring
        _ ≤ ∑ X : K, G X X := by
          refine 𝒱                 (fun X _ => ?_)
          have h := hGM X X
          simp only [M, ite_true] at h
          linarith [(abs_le.mp h).1]
    rw [htr_mu] at hsum_ge
    exact le_of_mul_le_mul_left hsum_ge hN_pos
  have hmu_le : μ ≤ 𝓑         (2 * (m : ℝ)) * E := by
    have hsq : μ ^ 2 ≤ (𝓑         (2 * (m : ℝ)) * E) ^ 2 := by
      rw [mul_pow, 𝕆            (by positivity)]
      exact hmu_sq
    nlinarith [mul_nonneg (𝕴                (2 * (m : ℝ))) hE_nonneg]
  have hsqrt_le : 𝓑         (2 * (m : ℝ)) + 1 ≤ 4 * 𝓑         (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ 𝓑         (m : ℝ) := by
      rw [𝕷            (by norm_num) (le_of_lt hm_pos)]
      exact_mod_cast hm
    have h2 : 𝓑         (2 * (m : ℝ)) ≤ 3 * 𝓑         (m : ℝ) := by
      rw [𝕵               ]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, 𝕆            (le_of_lt hm_pos)]
      linarith
    linarith
  have hE_ge : c t * 𝓑         (m : ℝ) / 4 ≤ E := by
    have h1 : (m : ℝ) * c t ≤ (𝓑         (2 * (m : ℝ)) + 1) * E := by linarith
    have h2 : (m : ℝ) * c t ≤ (4 * 𝓑         (m : ℝ)) * E := by
      calc (m : ℝ) * c t ≤ (𝓑         (2 * (m : ℝ)) + 1) * E := h1
        _ ≤ (4 * 𝓑         (m : ℝ)) * E := mul_le_mul_of_nonneg_right hsqrt_le hE_nonneg
    have hsqrt_pos : (0 : ℝ) < 𝓑         (m : ℝ) := 𝕳.mpr             hm_pos
    have hmsq : (m : ℝ) = 𝓑         (m : ℝ) * 𝓑         (m : ℝ) := (𝕶                  (le_of_lt hm_pos)).symm
    nth_rewrite 1 [hmsq] at h2
    have h3 : 𝓑         (m : ℝ) * (c t * 𝓑         (m : ℝ)) ≤ 𝓑         (m : ℝ) * (4 * E) := by linarith
    have h4 : c t * 𝓑         (m : ℝ) ≤ 4 * E := le_of_mul_le_mul_left h3 hsqrt_pos
    linarith
  have h4t_pos : (0 : ℝ) < (4 : ℝ) ^ t := by positivity
  rw [div_le_iff₀ (by positivity)]
  calc c t * 𝓑         (m : ℝ) = 4 * (c t * 𝓑         (m : ℝ) / 4) := by ring
    _ ≤ 4 * E := mul_le_mul_of_nonneg_left hE_ge (by norm_num)
    _ = g * (4 * (4 : ℝ) ^ t) := by simp only [E]; ring

/-! ### Part 2b: violation r 29 1 (3 deletions force gap >= 2) -/

def wCount {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (S : Finset (Fin 32)) (a : Fin 32) : ℕ :=
  (𝒥.filter           (fun i : Fin m => ∀ b ∈ S.erase a, (r i a).val < (r i b).val)).card

lemma wins_eq_wCount {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (S : Finset (Fin 32)) (a : Fin 32) :
    wins (fun i y => (r i y).val) S a = (wCount r S a : ℝ) := by
  unfold wCount
  convert wins_eq_card_filter (fun i y => (r i y).val) S a

lemma sum_wCount {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (S : Finset (Fin 32)) (hS : S.Nonempty) :
    ∑ a ∈ S, wCount r S a = m := by
  have hinj : ∀ i : Fin m, 𝓥                  (fun y => (r i y).val) :=
    fun i a b h => (r i).injective (Fin.ext h)
  have h := sum_wins (fun i y => (r i y).val) hinj S hS
  simp_rw [wins_eq_wCount, 𝒾               ] at h
  rw [← 𝔘           ] at h
  exact 𝕀                  h

lemma wCount_le_of_gap {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (S : Finset (Fin 32)) (g : ℕ)
    (hS : S.Nonempty)
    (hbal : ∀ a ∈ S, ∀ b ∈ S,
      |wins (fun i y => (r i y).val) S a - wins (fun i y => (r i y).val) S b| ≤ (g : ℝ))
    (a : Fin 32) (ha : a ∈ S) :
    S.card * wCount r S a ≤ m + g * (S.card - 1) := by
  have hdiff : ∀ b ∈ S, wCount r S a ≤ wCount r S b + g := by
    intro b hb
    have h := hbal a ha b hb
    rw [wins_eq_wCount, wins_eq_wCount] at h
    have h1 : (wCount r S a : ℝ) - (wCount r S b : ℝ) ≤ (g : ℝ) := (abs_le.mp h).2
    have h2 : (wCount r S a : ℝ) ≤ ((wCount r S b + g : ℕ) : ℝ) := by push_cast; linarith
    exact 𝔶.mp           h2
  have hsum := sum_wCount r S hS
  have hle : ∑ b ∈ S.erase a, wCount r S a ≤ ∑ b ∈ S.erase a, (wCount r S b + g) :=
    𝒱                 (fun b hb => hdiff b (𝓋                       hb))
  rw [𝒯               , smul_eq_mul, 𝒵                        ha,
    𝓁                     , 𝒯               , smul_eq_mul, 𝒵                        ha] at hle
  have her : wCount r S a + ∑ b ∈ S.erase a, wCount r S b = m := by
    rw [𝓮                    _ _ ha, hsum]
  have hS1 : 1 ≤ S.card := 𝓪.mpr               hS
  have hmul : S.card * wCount r S a = (S.card - 1) * wCount r S a + wCount r S a := by
    cases h : S.card with
    | zero => omega
    | succ k => simp [𝕊           ]
  rw [mul_comm (S.card - 1) g] at hle
  omega

lemma wCount_ge_of_gap {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (S : Finset (Fin 32)) (g : ℕ)
    (hS : S.Nonempty)
    (hbal : ∀ a ∈ S, ∀ b ∈ S,
      |wins (fun i y => (r i y).val) S a - wins (fun i y => (r i y).val) S b| ≤ (g : ℝ))
    (a : Fin 32) (ha : a ∈ S) :
    m ≤ S.card * wCount r S a + g * (S.card - 1) := by
  have hdiff : ∀ b ∈ S, wCount r S b ≤ wCount r S a + g := by
    intro b hb
    have h := hbal b hb a ha
    rw [wins_eq_wCount, wins_eq_wCount] at h
    have h1 : (wCount r S b : ℝ) - (wCount r S a : ℝ) ≤ (g : ℝ) := (abs_le.mp h).2
    have h2 : (wCount r S b : ℝ) ≤ ((wCount r S a + g : ℕ) : ℝ) := by push_cast; linarith
    exact 𝔶.mp           h2
  have hsum := sum_wCount r S hS
  have hle : ∑ b ∈ S.erase a, wCount r S b ≤ ∑ b ∈ S.erase a, (wCount r S a + g) :=
    𝒱                 (fun b hb => hdiff b (𝓋                       hb))
  rw [𝓁                     , 𝒯               , smul_eq_mul, 𝒯               , smul_eq_mul,
    𝒵                        ha] at hle
  have her : wCount r S a + ∑ b ∈ S.erase a, wCount r S b = m := by
    rw [𝓮                    _ _ ha, hsum]
  have hS1 : 1 ≤ S.card := 𝓪.mpr               hS
  have hmul : S.card * wCount r S a = (S.card - 1) * wCount r S a + wCount r S a := by
    cases h : S.card with
    | zero => omega
    | succ k => simp [𝕊           ]
  rw [mul_comm (S.card - 1) g] at hle
  omega

def beatSet {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (i : Fin m) (a : Fin 32) : Finset (Fin 32) :=
  𝒥.filter           (fun b : Fin 32 => (r i b).val < (r i a).val)

lemma wCount_sdiff_eq {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (D : Finset (Fin 32))
    (a : Fin 32) (ha : a ∉ D) :
    wCount r (𝒥           \ D) a =
      (𝒥.filter           (fun i : Fin m => beatSet r i a ⊆ D)).card := by
  unfold wCount beatSet
  congr 1
  ext i
  simp only [𝒞                , 𝒦              , true_and, 𝔒                ]
  constructor
  · intro h b hb
    by_contra hbD
    have hne : b ≠ a := by intro heq; subst heq; omega
    have hmem : b ∈ (𝒥           \ D).erase a :=
      𝓈.mpr                ⟨hne, 𝒴.mpr                ⟨𝒦               b, hbD⟩⟩
    have := h b hmem
    omega
  · intro h b hb
    have hne : b ≠ a := 𝓎                      hb
    have hbD : b ∉ D := (𝒴.mp                (𝓋                       hb)).2
    have hnotlt : ¬ ((r i b).val < (r i a).val) := fun hlt => hbD (h hlt)
    have hvalne : (r i a).val ≠ (r i b).val := fun heq => hne ((r i).injective (Fin.ext heq)).symm
    omega

def c0 {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (a : Fin 32) : ℕ :=
  (𝒥.filter           (fun i : Fin m => (r i a).val = 0)).card

def c1 {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (x a : Fin 32) : ℕ :=
  (𝒥.filter           (fun i : Fin m => beatSet r i a = {x})).card

def c2 {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (x y a : Fin 32) : ℕ :=
  (𝒥.filter           (fun i : Fin m => beatSet r i a = {x, y})).card

lemma beatSet_card {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (i : Fin m) (a : Fin 32) :
    (beatSet r i a).card = (r i a).val := by
  unfold beatSet
  have hbij : (𝒥.filter           (fun b : Fin 32 => (r i b).val < (r i a).val)).card =
      (𝓌            (r i a).val).card := by
    refine 𝓼               (fun b _ => (r i b).val) ?_ ?_ ?_
    · intro b hb; exact 𝔖.mpr                (𝒞.mp                 hb).2
    · intro b₁ _ b₂ _ h; exact (r i).injective (Fin.ext h)
    · intro k hk
      rw [𝔖               ] at hk
      refine ⟨(r i).symm ⟨k, lt_trans hk (r i a).isLt⟩, ?_, by simp⟩
      exact 𝒞.mpr                 ⟨𝒦               _, by simpa using hk⟩
  rw [hbij, 𝕭                ]

lemma beatSet_eq_empty_iff {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (i : Fin m) (a : Fin 32) :
    beatSet r i a = ∅ ↔ (r i a).val = 0 := by
  rw [← 𝕯                  , beatSet_card]

lemma wCount_univ_eq_c0 {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (a : Fin 32) :
    wCount r 𝒥           a = c0 r a := by
  have h := wCount_sdiff_eq r ∅ a (𝔯                   a)
  rw [𝕣                 ] at h
  rw [h]
  unfold c0
  congr 1; ext i
  simp [𝕡                  , beatSet_eq_empty_iff]

lemma wCount_erase_one {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (x a : Fin 32) (hxa : x ≠ a) :
    wCount r (𝒥.erase           x) a = c0 r a + c1 r x a := by
  have her : 𝒥.erase           x = 𝒥           \ ({x} : Finset (Fin 32)) := by
    ext z; simp [𝓈               , 𝒴               ]
  rw [her, wCount_sdiff_eq r {x} a (by simp [hxa.symm])]
  unfold c0 c1
  rw [← 𝒰                            ]
  · congr 1; ext i
    simp only [𝒞                , 𝒦              , true_and, 𝒸               ,
      𝕠                          , beatSet_eq_empty_iff]
  · rw [𝓏                     ]
    intro i _ h0 h1
    have hcard := beatSet_card r i a
    rw [h0, h1, 𝓚                    ] at hcard
    omega

lemma wCount_sdiff_two {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (x y a : Fin 32)
    (hxy : x ≠ y) (hxa : x ≠ a) (hya : y ≠ a) :
    wCount r (𝒥           \ {x, y}) a = c0 r a + c1 r x a + c1 r y a + c2 r x y a := by
  rw [wCount_sdiff_eq r {x, y} a (by simp [hxa.symm, hya.symm])]
  let F0 := 𝒥.filter           (fun i : Fin m => beatSet r i a = ∅)
  let Fx := 𝒥.filter           (fun i : Fin m => beatSet r i a = {x})
  let Fy := 𝒥.filter           (fun i : Fin m => beatSet r i a = {y})
  let Fxy := 𝒥.filter           (fun i : Fin m => beatSet r i a = {x, y})
  have hc0 : F0.card = c0 r a := by
    unfold F0 c0; congr 1; ext i; simp [beatSet_eq_empty_iff]
  have hd0x : Disjoint F0 Fx := by
    rw [𝓏                     ]; intro i _ h0 hx; rw [h0] at hx; exact (𝓧                         x) hx.symm
  have hd0xy : Disjoint (F0 ∪ Fx) Fy := by
    rw [𝒪                   ]; intro i h1 h2
    simp only [F0, Fx, Fy, 𝒸               , 𝒞                , 𝒦              , true_and] at h1 h2
    rcases h1 with h0 | hx
    · rw [h0] at h2; exact (𝓧                         y) h2.symm
    · rw [hx] at h2; exact hxy (𝓙                          h2)
  have hdall : Disjoint ((F0 ∪ Fx) ∪ Fy) Fxy := by
    rw [𝒪                   ]; intro i h1 h2
    simp only [F0, Fx, Fy, Fxy, 𝒸               , 𝒞                , 𝒦              , true_and] at h1 h2
    have hc := congrArg 𝕄           h2
    rw [𝒻                hxy] at hc
    rcases h1 with (h0 | hx) | hy
    · rw [h0] at hc; simp at hc
    · rw [hx] at hc; simp at hc
    · rw [hy] at hc; simp at hc
  have hunion : 𝒥.filter           (fun i : Fin m => beatSet r i a ⊆ {x, y}) = ((F0 ∪ Fx) ∪ Fy) ∪ Fxy := by
    ext i
    simp only [F0, Fx, Fy, Fxy, 𝒞                , 𝒦              , true_and, 𝒸               ]
    constructor
    · intro hsub
      by_cases hx : x ∈ beatSet r i a <;> by_cases hy : y ∈ beatSet r i a
      · right; ext z; simp only [𝓅                , 𝓂                   ]
        constructor
        · intro hz; simpa using hsub hz
        · rintro (rfl | rfl) <;> assumption
      · left; left; right; ext z; simp only [𝓂                   ]
        constructor
        · intro hz
          rcases (by simpa using hsub hz : z = x ∨ z = y) with rfl | rfl
          · rfl
          · exact False.elim (hy hz)
        · rintro rfl; exact hx
      · left; right; ext z; simp only [𝓂                   ]
        constructor
        · intro hz
          rcases (by simpa using hsub hz : z = x ∨ z = y) with rfl | rfl
          · exact False.elim (hx hz)
          · rfl
        · rintro rfl; exact hy
      · left; left; left; ext z; simp only [𝔯                  , iff_false]
        intro hz
        rcases (by simpa using hsub hz : z = x ∨ z = y) with rfl | rfl
        · exact hx hz
        · exact hy hz
    · rintro (((h | h) | h) | h) <;> rw [h] <;> simp [𝔒                ]
  rw [hunion, 𝒰                             hdall, 𝒰                             hd0xy,
    𝒰                             hd0x, hc0]
  rfl

lemma sum_c2_eq_c1_add_c1 {m : ℕ} (r : Fin m → Fin 32 ≃ Fin 32) (x y : Fin 32) (hxy : x ≠ y) :
    ∑ z ∈ (𝒥           \ {x, y} : Finset (Fin 32)), c2 r x y z = c1 r x y + c1 r y x := by
  have hpart :
      ∑ z ∈ (𝒥           \ {x, y} : Finset (Fin 32)), c2 r x y z =
      (𝒥.filter           (fun i : Fin m => beatSet r i y = {x} ∨ beatSet r i x = {y})).card := by
    unfold c2
    rw [← 𝔐                  ]
    · congr 1; ext i
      simp only [𝓴                 , 𝒴               , 𝒦              , true_and,
        𝓅                , 𝓂                   , 𝒞                ]
      constructor
      · rintro ⟨z, _, hbz⟩
        have hrx : (r i x).val < (r i z).val := by
          have : x ∈ beatSet r i z := by rw [hbz]; simp
          exact (𝒞.mp                 this).2
        have hry : (r i y).val < (r i z).val := by
          have : y ∈ beatSet r i z := by rw [hbz]; simp
          exact (𝒞.mp                 this).2
        have hrz : (r i z).val = 2 := by
          rw [← beatSet_card, hbz, 𝒻                hxy]
        have hne : (r i x).val ≠ (r i y).val := fun h => hxy ((r i).injective (Fin.ext h))
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · left
          have hrx0 : (r i x).val = 0 := by omega
          have hry1 : (r i y).val = 1 := by omega
          ext w
          simp only [beatSet, 𝒞                , 𝒦              , true_and, 𝓂                   ]
          constructor
          · intro hw; exact (r i).injective (Fin.ext (by omega))
          · rintro rfl; omega
        · right
          have hry0 : (r i y).val = 0 := by omega
          have hrx1 : (r i x).val = 1 := by omega
          ext w
          simp only [beatSet, 𝒞                , 𝒦              , true_and, 𝓂                   ]
          constructor
          · intro hw; exact (r i).injective (Fin.ext (by omega))
          · rintro rfl; omega
      · intro h
        refine ⟨(r i).symm ⟨2, by decide⟩, ?_, ?_⟩
        · rcases h with h | h
          · have hy1 : (r i y).val = 1 := by rw [← beatSet_card, h, 𝓚                    ]
            have hx0 : (r i x).val = 0 := by
              have : x ∈ beatSet r i y := by rw [h]; simp
              have := (𝒞.mp                 this).2; omega
            rintro (heq | heq)
            · have := congrArg (fun a => (r i a).val) heq; simp at this; omega
            · have := congrArg (fun a => (r i a).val) heq; simp at this; omega
          · have hx1 : (r i x).val = 1 := by rw [← beatSet_card, h, 𝓚                    ]
            have hy0 : (r i y).val = 0 := by
              have : y ∈ beatSet r i x := by rw [h]; simp
              have := (𝒞.mp                 this).2; omega
            rintro (heq | heq)
            · have := congrArg (fun a => (r i a).val) heq; simp at this; omega
            · have := congrArg (fun a => (r i a).val) heq; simp at this; omega
        · ext w
          simp only [beatSet, 𝒞                , 𝒦              , true_and, Equiv.apply_symm_apply,
            𝓅                , 𝓂                   ]
          rcases h with h | h
          · have hy1 : (r i y).val = 1 := by rw [← beatSet_card, h, 𝓚                    ]
            have hx0 : (r i x).val = 0 := by
              have : x ∈ beatSet r i y := by rw [h]; simp
              have := (𝒞.mp                 this).2; omega
            constructor
            · intro hw
              have h01 : (r i w).val = 0 ∨ (r i w).val = 1 := by omega
              rcases h01 with h0 | h1
              · left; exact (r i).injective (Fin.ext (by omega))
              · right; exact (r i).injective (Fin.ext (by omega))
            · rintro (rfl | rfl) <;> omega
          · have hx1 : (r i x).val = 1 := by rw [← beatSet_card, h, 𝓚                    ]
            have hy0 : (r i y).val = 0 := by
              have : y ∈ beatSet r i x := by rw [h]; simp
              have := (𝒞.mp                 this).2; omega
            constructor
            · intro hw
              have h01 : (r i w).val = 0 ∨ (r i w).val = 1 := by omega
              rcases h01 with h0 | h1
              · right; exact (r i).injective (Fin.ext (by omega))
              · left; exact (r i).injective (Fin.ext (by omega))
            · rintro (rfl | rfl) <;> omega
    · intro z₁ _ z₂ _ hne
      dsimp only [𝔚             ]
      rw [𝓏                     ]
      intro i _ h1 h2
      have hc1 : (r i z₁).val = 2 := by rw [← beatSet_card, h1, 𝒻                hxy]
      have hc2 : (r i z₂).val = 2 := by rw [← beatSet_card, h2, 𝒻                hxy]
      exact hne ((r i).injective (Fin.ext (by omega)))
  rw [hpart]
  unfold c1
  rw [← 𝒰                            ]
  · congr 1; ext i; simp [𝒸               , 𝒞                ]
  · rw [𝓏                     ]
    intro i _ h1 h2
    have hx : (r i x).val < (r i y).val := (𝒞.mp                 (by rw [h1]; simp : x ∈ beatSet r i y)).2
    have hy : (r i y).val < (r i x).val := (𝒞.mp                 (by rw [h2]; simp : y ∈ beatSet r i x)).2
    omega

lemma part2b (r : Fin 1024 → Fin 32 ≃ Fin 32) : violation r 29 1 := by
  by_contra hno
  unfold violation at hno
  push Not at hno
  have hc0 : ∀ a : Fin 32, c0 r a = 32 := by
    intro a
    rw [← wCount_univ_eq_c0]
    have hle := wCount_le_of_gap r 𝒥           1 ⟨a, 𝒦               a⟩
      (fun x hx y hy => by simpa using hno 𝒥           (by simp) x hx y hy) a (𝒦               a)
    have hge := wCount_ge_of_gap r 𝒥           1 ⟨a, 𝒦               a⟩
      (fun x hx y hy => by simpa using hno 𝒥           (by simp) x hx y hy) a (𝒦               a)
    simp only [𝒹               , 𝒾               ] at hle hge
    omega
  have hc1_bounds : ∀ x a : Fin 32, x ≠ a → c1 r x a = 1 ∨ c1 r x a = 2 := by
    intro x a hxa
    have hS : (𝒥.erase           x : Finset (Fin 32)).Nonempty := ⟨a, 𝓈.mpr                ⟨hxa.symm, 𝒦               a⟩⟩
    have hScard : (𝒥.erase           x : Finset (Fin 32)).card = 31 := by
      rw [𝒵                        (𝒦               x), 𝒹               , 𝒾               ]
    have hle := wCount_le_of_gap r (𝒥.erase           x) 1 hS
      (fun u hu v hv => by simpa using hno (𝒥.erase           x) (by omega) u hu v hv)
      a (𝓈.mpr                ⟨hxa.symm, 𝒦               a⟩)
    have hge := wCount_ge_of_gap r (𝒥.erase           x) 1 hS
      (fun u hu v hv => by simpa using hno (𝒥.erase           x) (by omega) u hu v hv)
      a (𝓈.mpr                ⟨hxa.symm, 𝒦               a⟩)
    rw [hScard, wCount_erase_one r x a hxa, hc0 a] at hle hge
    omega
  have hc1_unique : ∀ x : Fin 32, ∃ y : Fin 32, y ≠ x ∧ c1 r x y = 2 := by
    intro x
    have hsum : ∑ a ∈ 𝒥.erase           x, c1 r x a = 32 := by
      have hS : (𝒥.erase           x : Finset (Fin 32)).Nonempty := by
        by_cases hx0 : x = 0
        · refine ⟨1, 𝓈.mpr                ⟨by subst hx0; decide, 𝒦               _⟩⟩
        · refine ⟨0, 𝓈.mpr                ⟨Ne.symm hx0, 𝒦               _⟩⟩
      have h1 := sum_wCount r (𝒥.erase           x) hS
      have h2 : ∑ a ∈ 𝒥.erase           x, wCount r (𝒥.erase           x) a =
          ∑ a ∈ 𝒥.erase           x, (32 + c1 r x a) := by
        refine 𝒢                rfl (fun a ha => ?_)
        rw [wCount_erase_one r x a (𝓎                      ha).symm, hc0 a]
      rw [h2, 𝓁                     , 𝒯               , smul_eq_mul,
        𝒵                        (𝒦               x), 𝒹               , 𝒾               ] at h1
      omega
    by_contra hno2
    push Not at hno2
    have hle1 : ∀ a ∈ 𝒥.erase           x, c1 r x a ≤ 1 := by
      intro a ha
      have hne := 𝓎                      ha
      rcases hc1_bounds x a hne.symm with h1 | h2
      · omega
      · exact False.elim (hno2 a hne h2)
    have hle31 : ∑ a ∈ 𝒥.erase           x, c1 r x a ≤ 31 := by
      calc ∑ a ∈ 𝒥.erase           x, c1 r x a
          ≤ ∑ _a ∈ 𝒥.erase           x, 1 := 𝒱                 hle1
        _ = 31 := by simp [𝒵                       ]
    omega
  let f : Fin 32 → Fin 32 := fun x => Classical.choose (hc1_unique x)
  have hf_ne : ∀ x, f x ≠ x := fun x => (Classical.choose_spec (hc1_unique x)).1
  have hf_val : ∀ x, c1 r x (f x) = 2 := fun x => (Classical.choose_spec (hc1_unique x)).2
  -- From |S| = 30, f is injective, hence bijective!
  have hf_inj : 𝓥                  f := by
    intro x y hxy
    by_contra hne
    let z := f x
    have hzx : z ≠ x := hf_ne x
    have hzy : z ≠ y := by dsimp only [z]; rw [hxy]; exact hf_ne y
    let S : Finset (Fin 32) := 𝒥           \ {x, y}
    have hScard : S.card = 30 := by
      rw [𝒶                           (𝓳                  _), 𝒹               , 𝒾               ,
        𝒻                hne]
    have hzS : z ∈ S := 𝒴.mpr                ⟨𝒦               z, by simp [hzx, hzy]⟩
    have hle := wCount_le_of_gap r S 1 ⟨z, hzS⟩
      (fun u hu v hv => by simpa using hno S (by omega) u hu v hv) z hzS
    rw [hScard, wCount_sdiff_two r x y z hne hzx.symm hzy.symm, hc0 z, hf_val x] at hle
    have hfy : c1 r y z = 2 := by dsimp only [z]; rw [hxy]; exact hf_val y
    omega
  have hf_bij : 𝕏                  f := Finite.injective_iff_bijective.mp hf_inj
  -- Pick x0 = 0, y0 = f x0. Then sum_{z in univ \ {x0, y0}} c2 r x0 y0 z = c1 x0 y0 + c1 y0 x0 >= 3.
  let x0 : Fin 32 := 0
  let y0 : Fin 32 := f x0
  have hx0y0 : x0 ≠ y0 := (hf_ne x0).symm
  have hsum_c2 : 3 ≤ ∑ z ∈ (𝒥           \ {x0, y0} : Finset (Fin 32)), c2 r x0 y0 z := by
    rw [sum_c2_eq_c1_add_c1 r x0 y0 hx0y0, hf_val x0]
    rcases hc1_bounds y0 x0 hx0y0.symm with h1 | h2 <;> omega
  have hc2_le1 : ∀ z ∈ (𝒥           \ {x0, y0} : Finset (Fin 32)), c2 r x0 y0 z ≤ 1 := by
    intro z hz
    let S : Finset (Fin 32) := 𝒥           \ {x0, y0}
    have hScard : S.card = 30 := by
      rw [𝒶                           (𝓳                  _), 𝒹               , 𝒾               ,
        𝒻                hx0y0]
    have hle := wCount_le_of_gap r S 1 ⟨z, hz⟩
      (fun u hu v hv => by simpa using hno S (by omega) u hu v hv) z hz
    have hzx : x0 ≠ z := fun h => (𝒴.mp                hz).2 (by simp [h])
    have hzy : y0 ≠ z := fun h => (𝒴.mp                hz).2 (by simp [h])
    rw [hScard, wCount_sdiff_two r x0 y0 z hx0y0 hzx hzy, hc0 z] at hle
    rcases hc1_bounds x0 z hzx with hx1 | hx2 <;>
    rcases hc1_bounds y0 z hzy with hy1 | hy2 <;> omega
  -- So there are at least 3 distinct z in univ \ {x0, y0} with c2 r x0 y0 z >= 1.
  -- At most one of them is f y0. So there exists z != f y0 with c2 r x0 y0 z >= 1!
  have hex_z : ∃ z ∈ (𝒥           \ {x0, y0} : Finset (Fin 32)), z ≠ f y0 ∧ 1 ≤ c2 r x0 y0 z := by
    by_contra hall
    push Not at hall
    have hle1 : ∑ z ∈ (𝒥           \ {x0, y0} : Finset (Fin 32)), c2 r x0 y0 z ≤ 1 := by
      calc ∑ z ∈ (𝒥           \ {x0, y0} : Finset (Fin 32)), c2 r x0 y0 z
          ≤ ∑ z ∈ (𝒥           \ {x0, y0} : Finset (Fin 32)), if z = f y0 then 1 else 0 := by
            refine 𝒱                 (fun z hz => ?_)
            by_cases hzf : z = f y0
            · rw [if_pos hzf]; exact hc2_le1 z hz
            · rw [if_neg hzf]; have := hall z hz hzf; omega
        _ ≤ 1 := by
            rw [𝕝                 ]
            split_ifs <;> omega
    omega
  rcases hex_z with ⟨z, hzS, hzfy0, hc2pos⟩
  obtain ⟨w, hfw⟩ := hf_bij.2 z
  have hwx0 : w ≠ x0 := by
    intro h; subst h
    exact (𝒴.mp                hzS).2 (by simp [hfw.symm, y0])
  have hwy0 : w ≠ y0 := by
    intro h; subst h
    exact hzfy0 hfw.symm
  have hwz : w ≠ z := by
    rw [← hfw]; exact (hf_ne w).symm
  have hzx0 : x0 ≠ z := fun h => (𝒴.mp                hzS).2 (by simp [h])
  have hzy0 : y0 ≠ z := fun h => (𝒴.mp                hzS).2 (by simp [h])
  let D : Finset (Fin 32) := {x0, y0, w}
  have hDcard : D.card = 3 := by
    rw [𝓗                            (by simp [hx0y0, hwx0.symm]), 𝒻                hwy0.symm]
  let S3 : Finset (Fin 32) := 𝒥           \ D
  have hS3card : S3.card = 29 := by
    rw [𝒶                           (𝓳                  _), 𝒹               , 𝒾               , hDcard]
  have hzS3 : z ∈ S3 := 𝒴.mpr                ⟨𝒦               z, by simp [D, hzx0.symm, hzy0.symm, hwz.symm]⟩
  have hle3 := wCount_le_of_gap r S3 1 ⟨z, hzS3⟩
    (fun u hu v hv => by simpa using hno S3 (by omega) u hu v hv) z hzS3
  rw [hS3card] at hle3
  -- Now lower bound wCount r S3 z >= c0 z + c1 x0 z + c1 y0 z + c1 w z + c2 x0 y0 z >= 32 + 1 + 1 + 2 + 1 = 37!
  have hge37 : 37 ≤ wCount r S3 z := by
    rw [wCount_sdiff_eq r D z (by simp [D, hzx0.symm, hzy0.symm, hwz.symm])]
    let F0 := 𝒥.filter           (fun i : Fin 1024 => beatSet r i z = ∅)
    let Fx := 𝒥.filter           (fun i : Fin 1024 => beatSet r i z = {x0})
    let Fy := 𝒥.filter           (fun i : Fin 1024 => beatSet r i z = {y0})
    let Fw := 𝒥.filter           (fun i : Fin 1024 => beatSet r i z = {w})
    let Fxy := 𝒥.filter           (fun i : Fin 1024 => beatSet r i z = {x0, y0})
    have hsub : (((F0 ∪ Fx) ∪ Fy) ∪ Fw) ∪ Fxy ⊆ 𝒥.filter           (fun i : Fin 1024 => beatSet r i z ⊆ D) := by
      intro i hi
      simp only [F0, Fx, Fy, Fw, Fxy, 𝒸               , 𝒞                , 𝒦              , true_and] at hi ⊢
      rcases hi with (((h | h) | h) | h) | h <;> rw [h] <;> simp [D, 𝔒                ]
    have hd1 : Disjoint F0 Fx := by
      rw [𝓏                     ]; intro i _ h0 h1; rw [h0] at h1; exact (𝓧                         x0) h1.symm
    have hd2 : Disjoint (F0 ∪ Fx) Fy := by
      rw [𝒪                   ]; intro i h1 h2
      simp only [F0, Fx, Fy, 𝒸               , 𝒞                , 𝒦              , true_and] at h1 h2
      rcases h1 with h0 | hx
      · rw [h0] at h2; exact (𝓧                         y0) h2.symm
      · rw [hx] at h2; exact hx0y0 (𝓙                          h2)
    have hd3 : Disjoint ((F0 ∪ Fx) ∪ Fy) Fw := by
      rw [𝒪                   ]; intro i h1 h2
      simp only [F0, Fx, Fy, Fw, 𝒸               , 𝒞                , 𝒦              , true_and] at h1 h2
      rcases h1 with (h0 | hx) | hy
      · rw [h0] at h2; exact (𝓧                         w) h2.symm
      · rw [hx] at h2; exact hwx0 (𝓙                          h2).symm
      · rw [hy] at h2; exact hwy0 (𝓙                          h2).symm
    have hd4 : Disjoint (((F0 ∪ Fx) ∪ Fy) ∪ Fw) Fxy := by
      rw [𝒪                   ]; intro i h1 h2
      simp only [F0, Fx, Fy, Fw, Fxy, 𝒸               , 𝒞                , 𝒦              , true_and] at h1 h2
      have hc := congrArg 𝕄           h2; rw [𝒻                hx0y0] at hc
      rcases h1 with ((h0 | hx) | hy) | hw
      · rw [h0] at hc; simp at hc
      · rw [hx] at hc; simp at hc
      · rw [hy] at hc; simp at hc
      · rw [hw] at hc; simp at hc
    have hcard_le := 𝓔                   hsub
    rw [𝒰                             hd4, 𝒰                             hd3,
      𝒰                             hd2, 𝒰                             hd1] at hcard_le
    have hF0 : F0.card = 32 := by
      have : F0.card = c0 r z := by
        dsimp only [F0]; unfold c0
        rw [𝓍                 , 𝓍                 ]
        refine 𝒢                rfl (fun i _ => ?_)
        simp [beatSet_eq_empty_iff]
      rw [this, hc0 z]
    have hFx : 1 ≤ Fx.card := by
      rcases hc1_bounds x0 z hzx0 with h1 | h2 <;> unfold Fx c1 at * <;> omega
    have hFy : 1 ≤ Fy.card := by
      rcases hc1_bounds y0 z hzy0 with h1 | h2 <;> unfold Fy c1 at * <;> omega
    have hFw : Fw.card = 2 := by
      have : Fw.card = c1 r w z := rfl
      rw [this, ← hfw, hf_val w]
    have hFxy : 1 ≤ Fxy.card := hc2pos
    omega
  omega

/-! ### Part 2a: violation r 1 2 (gap >= 3 for 1024 rows on 32 buckets) -/

def Wsum (r : Fin 1024 → Fin 32 ≃ Fin 32) (a : Fin 32) : ℕ :=
  (𝒥.filter           (fun i : Fin 1024 => (r i a).val = 1)).card

def Esum (r : Fin 1024 → Fin 32 ≃ Fin 32) (a : Fin 32) : ℕ :=
  (𝒥.filter           (fun i : Fin 1024 => (r i a).val = 2)).card

lemma sum_c0_eq (r : Fin 1024 → Fin 32 ≃ Fin 32) : ∑ a : Fin 32, c0 r a = 1024 := by
  unfold c0
  simp_rw [𝓍                 ]
  rw [𝒽              ]
  have hrow : ∀ i : Fin 1024, (∑ a : Fin 32, if (r i a).val = 0 then 1 else 0) = 1 := by
    intro i
    rw [𝓒                    ((r i).symm ⟨0, by decide⟩)]
    · simp
    · intro a _ hne
      rw [if_neg]
      intro h0
      exact hne ((r i).injective (Fin.ext (by simp [h0])))
    · intro h; exact False.elim (h (𝒦               _))
  simp_rw [hrow]; simp

lemma sum_Wsum_eq (r : Fin 1024 → Fin 32 ≃ Fin 32) : ∑ a : Fin 32, Wsum r a = 1024 := by
  unfold Wsum
  simp_rw [𝓍                 ]
  rw [𝒽              ]
  have hrow : ∀ i : Fin 1024, (∑ a : Fin 32, if (r i a).val = 1 then 1 else 0) = 1 := by
    intro i
    rw [𝓒                    ((r i).symm ⟨1, by decide⟩)]
    · simp
    · intro a _ hne
      rw [if_neg]
      intro h1
      exact hne ((r i).injective (Fin.ext (by simp [h1])))
    · intro h; exact False.elim (h (𝒦               _))
  simp_rw [hrow]; simp

lemma sum_Esum_eq (r : Fin 1024 → Fin 32 ≃ Fin 32) : ∑ a : Fin 32, Esum r a = 1024 := by
  unfold Esum
  simp_rw [𝓍                 ]
  rw [𝒽              ]
  have hrow : ∀ i : Fin 1024, (∑ a : Fin 32, if (r i a).val = 2 then 1 else 0) = 1 := by
    intro i
    rw [𝓒                    ((r i).symm ⟨2, by decide⟩)]
    · simp
    · intro a _ hne
      rw [if_neg]
      intro h2
      exact hne ((r i).injective (Fin.ext (by simp [h2])))
    · intro h; exact False.elim (h (𝒦               _))
  simp_rw [hrow]; simp

lemma Wsum_eq_sum_c1 (r : Fin 1024 → Fin 32 ≃ Fin 32) (a : Fin 32) :
    Wsum r a = ∑ x ∈ 𝒥.erase           a, c1 r x a := by
  unfold Wsum c1
  simp_rw [𝓍                 ]
  rw [𝒽              ]
  refine 𝒢                rfl (fun i _ => ?_)
  by_cases h1 : (r i a).val = 1
  · rw [if_pos h1]
    have hcard1 : (beatSet r i a).card = 1 := by rw [beatSet_card, h1]
    rcases 𝔑.mp                  hcard1 with ⟨x0, hx0⟩
    have hx0ne : x0 ≠ a := by
      intro heq; subst heq
      have : x0 ∈ beatSet r i x0 := by rw [hx0]; simp
      have := (𝒞.mp                 this).2; omega
    rw [𝓒                    x0]
    · simp [hx0]
    · intro x _ hne
      rw [if_neg]; intro h; rw [hx0] at h; exact hne (𝓙                          h.symm)
    · intro h; exact False.elim (h (𝓈.mpr                ⟨hx0ne, 𝒦               x0⟩))
  · rw [if_neg h1]
    symm
    refine 𝓉                  (fun x _ => ?_)
    rw [if_neg]; intro h
    have := beatSet_card r i a; rw [h, 𝓚                    ] at this; exact h1 this.symm

def edgeW (r : Fin 1024 → Fin 32 ≃ Fin 32) (a : Fin 32) (e : Finset (Fin 32)) : ℕ :=
  (𝒥.filter           (fun i : Fin 1024 => beatSet r i a = e)).card

lemma Esum_eq_sum_edgeW (r : Fin 1024 → Fin 32 ≃ Fin 32) (a : Fin 32) :
    Esum r a = ∑ e ∈ (𝒥.erase           a).powersetCard 2, edgeW r a e := by
  unfold Esum edgeW
  simp_rw [𝓍                 ]
  rw [𝒽              ]
  refine 𝒢                rfl (fun i _ => ?_)
  by_cases h2 : (r i a).val = 2
  · rw [if_pos h2]
    have hcard2 : (beatSet r i a).card = 2 := by rw [beatSet_card, h2]
    have hmem : beatSet r i a ∈ (𝒥.erase           a).powersetCard 2 := by
      rw [𝒜                      ]
      refine ⟨?_, hcard2⟩
      intro x hx
      have hlt := (𝒞.mp                 hx).2
      exact 𝓈.mpr                ⟨by intro heq; subst heq; omega, 𝒦               x⟩
    rw [𝓒                    (beatSet r i a)]
    · simp
    · intro e _ hne; simp [hne.symm]
    · intro h; exact False.elim (h hmem)
  · rw [if_neg h2]
    symm
    refine 𝓉                  (fun e he => ?_)
    rw [if_neg]; intro h
    have hc := beatSet_card r i a
    rw [h, (𝒜.mp                       he).2] at hc
    exact h2 hc.symm

lemma gain_le_wCount (r : Fin 1024 → Fin 32 ≃ Fin 32) (a : Fin 32)
    (D : Finset (Fin 32)) (haD : a ∉ D) :
    c0 r a + (∑ x ∈ D, c1 r x a) + (∑ e ∈ D.powersetCard 2, edgeW r a e) ≤
      wCount r (𝒥           \ D) a := by
  rw [wCount_sdiff_eq r D a haD]
  let F0 := 𝒥.filter           (fun i : Fin 1024 => (r i a).val = 0)
  let F1 := 𝒥.filter           (fun i : Fin 1024 => (r i a).val = 1 ∧ beatSet r i a ⊆ D)
  let F2 := 𝒥.filter           (fun i : Fin 1024 => (r i a).val = 2 ∧ beatSet r i a ⊆ D)
  have hsub : (F0 ∪ F1) ∪ F2 ⊆ 𝒥.filter           (fun i : Fin 1024 => beatSet r i a ⊆ D) := by
    intro i hi
    simp only [F0, F1, F2, 𝒸               , 𝒞                , 𝒦              , true_and] at hi ⊢
    rcases hi with (h0 | ⟨_, hsub⟩) | ⟨_, hsub⟩
    · rw [(beatSet_eq_empty_iff r i a).mpr h0]; exact 𝕬                   D
    · exact hsub
    · exact hsub
  have hd01 : Disjoint F0 F1 := by
    rw [𝓏                     ]; intro i _ h0 ⟨h1, _⟩; omega
  have hd012 : Disjoint (F0 ∪ F1) F2 := by
    rw [𝒪                   ]; intro i h1 h2
    simp only [F0, F1, F2, 𝒸               , 𝒞                , 𝒦              , true_and] at h1 h2
    rcases h1 with h0 | ⟨h1', _⟩ <;> omega
  have hF1 : F1.card = ∑ x ∈ D, c1 r x a := by
    unfold F1 c1
    simp_rw [𝓍                 ]
    rw [𝒽              ]
    refine 𝒢                rfl (fun i _ => ?_)
    by_cases hc : (r i a).val = 1 ∧ beatSet r i a ⊆ D
    · rw [if_pos hc]
      have hcard1 : (beatSet r i a).card = 1 := by rw [beatSet_card, hc.1]
      rcases 𝔑.mp                  hcard1 with ⟨x0, hx0⟩
      have hx0D : x0 ∈ D := hc.2 (by rw [hx0]; simp)
      rw [𝓒                    x0]
      · simp [hx0]
      · intro x _ hne; rw [if_neg]; intro h; rw [hx0] at h; exact hne (𝓙                          h.symm)
      · intro h; exact False.elim (h hx0D)
    · rw [if_neg hc]
      symm
      refine 𝓉                  (fun x hx => ?_)
      rw [if_neg]; intro h
      apply hc
      refine ⟨by have := beatSet_card r i a; rw [h, 𝓚                    ] at this; exact this.symm,
        by rw [h]; exact 𝒳.mpr                           hx⟩
  have hF2 : F2.card = ∑ e ∈ D.powersetCard 2, edgeW r a e := by
    unfold F2 edgeW
    simp_rw [𝓍                 ]
    rw [𝒽              ]
    refine 𝒢                rfl (fun i _ => ?_)
    by_cases hc : (r i a).val = 2 ∧ beatSet r i a ⊆ D
    · rw [if_pos hc]
      have hmem : beatSet r i a ∈ D.powersetCard 2 :=
        𝒜.mpr                       ⟨hc.2, by rw [beatSet_card, hc.1]⟩
      rw [𝓒                    (beatSet r i a)]
      · simp
      · intro e _ hne; simp [hne.symm]
      · intro h; exact False.elim (h hmem)
    · rw [if_neg hc]
      symm
      refine 𝓉                  (fun e he => ?_)
      rw [if_neg]; intro h
      apply hc
      rcases 𝒜.mp                       he with ⟨hsubD, hcard2⟩
      refine ⟨by have := beatSet_card r i a; rw [h, hcard2] at this; exact this.symm, by rw [h]; exact hsubD⟩
  have hle := 𝓔                   hsub
  rw [𝒰                             hd012, 𝒰                             hd01, hF1, hF2] at hle
  exact hle

lemma avg_d16_bound (r : Fin 1024 → Fin 32 ≃ Fin 32) (a : Fin 32) (B16 : ℕ)
    (hB : ∀ D ∈ (𝒥.erase           a).powersetCard 16,
      (∑ x ∈ D, c1 r x a) + (∑ e ∈ D.powersetCard 2, edgeW r a e) ≤ B16) :
    16 * Wsum r a + 8 * Esum r a ≤ 31 * B16 := by
  let U := 𝒥.erase           a
  have hUcard : U.card = 31 := by
    rw [𝒵                        (𝒦               a), 𝒹               , 𝒾               ]
  have hsum_le :
      (∑ D ∈ U.powersetCard 16, ∑ x ∈ D, c1 r x a) +
      (∑ D ∈ U.powersetCard 16, ∑ e ∈ D.powersetCard 2, edgeW r a e) ≤
      (31 : ℕ).choose 16 * B16 := by
    rw [← 𝓁                     ]
    calc ∑ D ∈ U.powersetCard 16, ((∑ x ∈ D, c1 r x a) + (∑ e ∈ D.powersetCard 2, edgeW r a e))
        ≤ ∑ _D ∈ U.powersetCard 16, B16 := 𝒱                 hB
      _ = (31 : ℕ).choose 16 * B16 := by
          rw [𝒯               , smul_eq_mul, 𝓖                       , hUcard]
  have hW_sum :
      ∑ D ∈ U.powersetCard 16, ∑ x ∈ D, c1 r x a = (30 : ℕ).choose 15 * Wsum r a := by
    rw [Wsum_eq_sum_c1, 𝒿             ]
    have h1 : ∑ D ∈ U.powersetCard 16, ∑ x ∈ D, c1 r x a =
        ∑ D ∈ U.powersetCard 16, ∑ x ∈ U, if x ∈ D then c1 r x a else 0 := by
      refine 𝒢                rfl (fun D hD => ?_)
      rw [← 𝓃                , 𝓿                         ,
        𝓬.mpr                     (𝒜.mp                       hD).1]
    rw [h1, 𝒽              ]
    refine 𝒢                rfl (fun x hx => ?_)
    rw [← 𝓃                , 𝒯               , smul_eq_mul]
    congr 1
    have hbij : ((U.powersetCard 16).filter (fun D => x ∈ D)).card =
        ((U.erase x).powersetCard 15).card := by
      refine 𝓼               (fun D _ => D.erase x) ?_ ?_ ?_
      · intro D hD
        rcases 𝒞.mp                 hD with ⟨hDP, hxD⟩
        rcases 𝒜.mp                       hDP with ⟨hDU, hD16⟩
        rw [𝒜                      ]
        exact ⟨𝕪                         x hDU, by rw [𝒵                        hxD, hD16]⟩
      · intro D₁ hD₁ D₂ hD₂ heq
        have hx1 := (𝒞.mp                 hD₁).2
        have hx2 := (𝒞.mp                 hD₂).2
        rw [← 𝔎                   hx1, ← 𝔎                   hx2, heq]
      · intro B hB
        rcases 𝒜.mp                       hB with ⟨hBU, hB15⟩
        have hxnB : x ∉ B := fun h => (𝓰                   x U) (hBU h)
        refine ⟨insert x B, ?_, 𝔏                   hxnB⟩
        rw [𝒞                , 𝒜                      ]
        refine ⟨⟨𝒷                    hx (𝒩                   hBU (𝕫                   x U)),
          by rw [𝓗                            hxnB, hB15]⟩, 𝓇                      x B⟩
    rw [hbij, 𝓖                       , 𝒵                        hx, hUcard]
  have hE_sum :
      ∑ D ∈ U.powersetCard 16, ∑ e ∈ D.powersetCard 2, edgeW r a e =
      (29 : ℕ).choose 14 * Esum r a := by
    rw [Esum_eq_sum_edgeW, 𝒿             ]
    have h1 : ∑ D ∈ U.powersetCard 16, ∑ e ∈ D.powersetCard 2, edgeW r a e =
        ∑ D ∈ U.powersetCard 16, ∑ e ∈ U.powersetCard 2, if e ⊆ D then edgeW r a e else 0 := by
      refine 𝒢                rfl (fun D hD => ?_)
      rw [← 𝓃                ]
      congr 1; ext e
      simp only [𝒞                , 𝒜                      ]
      constructor
      · intro ⟨heD, he2⟩; exact ⟨⟨𝒩                   heD (𝒜.mp                       hD).1, he2⟩, heD⟩
      · intro ⟨⟨_, he2⟩, heD⟩; exact ⟨heD, he2⟩
    rw [h1, 𝒽              ]
    refine 𝒢                rfl (fun e he => ?_)
    rw [← 𝓃                , 𝒯               , smul_eq_mul]
    congr 1
    rcases 𝒜.mp                       he with ⟨heU, he2⟩
    have hbij : ((U.powersetCard 16).filter (fun D => e ⊆ D)).card =
        ((U \ e).powersetCard 14).card := by
      refine 𝓼               (fun D _ => D \ e) ?_ ?_ ?_
      · intro D hD
        rcases 𝒞.mp                 hD with ⟨hDP, heD⟩
        rcases 𝒜.mp                       hDP with ⟨hDU, hD16⟩
        rw [𝒜                      ]
        exact ⟨𝕢                         hDU (𝔇                  e),
          by rw [𝒶                           heD, hD16, he2]⟩
      · intro D₁ hD₁ D₂ hD₂ heq
        have he1 := (𝒞.mp                 hD₁).2
        have he2' := (𝒞.mp                 hD₂).2
        rw [← 𝓫                            he1, ← 𝓫                            he2', heq]
      · intro B hB
        rcases 𝒜.mp                       hB with ⟨hBU, hB14⟩
        have hdisj : Disjoint B e := by
          rw [𝒪                   ]; intro x hxB hxe
          exact (𝒴.mp                (hBU hxB)).2 hxe
        refine ⟨B ∪ e, ?_, 𝔔                               hdisj⟩
        rw [𝒞                , 𝒜                      ]
        refine ⟨⟨𝓐                   (𝒩                   hBU 𝔭                  ) heU,
          by rw [𝒰                             hdisj, hB14, he2]⟩, 𝓆                        ⟩
    rw [hbij, 𝓖                       , 𝒶                           heU, hUcard, he2]
  rw [hW_sum, hE_sum] at hsum_le
  have h1 : (30 : ℕ).choose 15 = 2 * (29 : ℕ).choose 14 := by decide
  have h2 : 8 * (31 : ℕ).choose 16 = 31 * (29 : ℕ).choose 14 := by decide
  have hpos : 0 < (29 : ℕ).choose 14 := by decide
  nlinarith

-- Graph helper: pad a subset of size <= k inside a larger set P of size >= k to exact size k
lemma exists_superset_card {α : Type*} [DecidableEq α] (S P : Finset α) (k : ℕ)
    (hSP : S ⊆ P) (hSk : S.card ≤ k) (hkP : k ≤ P.card) :
    ∃ D ⊆ P, S ⊆ D ∧ D.card = k := by
  have hdiff : k - S.card ≤ (P \ S).card := by
    rw [𝒶                           hSP]; omega
  obtain ⟨T, hTP, hTk⟩ := 𝓢                            hdiff
  refine ⟨S ∪ T, 𝓐                   hSP (𝒩                   hTP 𝔭                  ),
    𝓀                       , ?_⟩
  have hdisj : Disjoint S T := by
    rw [𝒪                   ]; intro x hxS hxT
    exact (𝒴.mp                (hTP hxT)).2 hxS
  rw [𝒰                             hdisj, hTk]
  omega

-- Sum of edge weights on P is bounded if every 5-subset has <= 1 edge
lemma edges_le_one_of_five (P : Finset (Fin 32)) (ew : Finset (Fin 32) → ℕ)
    (hP5 : 5 ≤ P.card)
    (h5 : ∀ D ∈ P.powersetCard 5, ∑ e ∈ D.powersetCard 2, ew e ≤ 1) :
    ∑ e ∈ P.powersetCard 2, ew e ≤ 1 := by
  by_contra hgt
  push Not at hgt
  by_cases hex2 : ∃ e ∈ P.powersetCard 2, 2 ≤ ew e
  · rcases hex2 with ⟨e, heP, hew2⟩
    rcases 𝒜.mp                       heP with ⟨heSub, heCard⟩
    obtain ⟨D, hDP, heD, hD5⟩ := exists_superset_card e P 5 heSub (by omega) hP5
    have hle := h5 D (𝒜.mpr                       ⟨hDP, hD5⟩)
    have hmem : e ∈ D.powersetCard 2 := 𝒜.mpr                       ⟨heD, heCard⟩
    have hge := 𝓹                    (f := ew) (fun _ _ => 𝔵           _) hmem
    omega
  · push Not at hex2
    have hpos_card : 2 ≤ ((P.powersetCard 2).filter (fun e => 1 ≤ ew e)).card := by
      by_contra hlt
      have hle1 : ((P.powersetCard 2).filter (fun e => 1 ≤ ew e)).card ≤ 1 := by omega
      have hsum_le : ∑ e ∈ P.powersetCard 2, ew e ≤ ((P.powersetCard 2).filter (fun e => 1 ≤ ew e)).card := by
        rw [𝔥                      , 𝓃                ]
        refine 𝒱                 (fun e he => ?_)
        have hlt2 := hex2 e he
        split_ifs <;> omega
      omega
    obtain ⟨e1, he1, e2, he2, hne⟩ := 𝔳.mp                  hpos_card
    rcases 𝒞.mp                 he1 with ⟨he1P, hw1⟩
    rcases 𝒞.mp                 he2 with ⟨he2P, hw2⟩
    rcases 𝒜.mp                       he1P with ⟨h1Sub, h1C⟩
    rcases 𝒜.mp                       he2P with ⟨h2Sub, h2C⟩
    have huCard : (e1 ∪ e2).card ≤ 4 := by
      calc (e1 ∪ e2).card ≤ e1.card + e2.card := 𝓺                    _ _
        _ = 4 := by omega
    obtain ⟨D, hDP, huD, hD5⟩ := exists_superset_card (e1 ∪ e2) P 5
      (𝓐                   h1Sub h2Sub) (by omega) hP5
    have hle := h5 D (𝒜.mpr                       ⟨hDP, hD5⟩)
    have hsub2 : ({e1, e2} : Finset (Finset (Fin 32))) ⊆ D.powersetCard 2 := by
      intro e he
      rcases 𝓅.mp                 he with rfl | he'
      · exact 𝒜.mpr                       ⟨𝒩                   𝓀                        huD, h1C⟩
      · rw [𝓂.mp                    he']
        exact 𝒜.mpr                       ⟨𝒩                   𝓆                         huD, h2C⟩
    have hge : ew e1 + ew e2 ≤ ∑ e ∈ D.powersetCard 2, ew e := by
      rw [← 𝔛               hne]
      exact 𝒲                           hsub2
    omega

-- Sum of edge weights on P is <= P.card / 2 if every 5-subset has <= 2 edges and P.card >= 5
lemma edges_le_half_of_five (P : Finset (Fin 32)) (ew : Finset (Fin 32) → ℕ)
    (hP5 : 5 ≤ P.card)
    (h5 : ∀ D ∈ P.powersetCard 5, ∑ e ∈ D.powersetCard 2, ew e ≤ 2) :
    ∑ e ∈ P.powersetCard 2, ew e ≤ P.card / 2 := by
  let deg : Fin 32 → ℕ := fun v => ∑ e ∈ (P.powersetCard 2).filter (fun e => v ∈ e), ew e
  have hhand : ∑ v ∈ P, deg v = 2 * ∑ e ∈ P.powersetCard 2, ew e := by
    simp only [deg, 𝓃                ]
    rw [𝒽              , 𝒿             ]
    refine 𝒢                rfl (fun e he => ?_)
    rcases 𝒜.mp                       he with ⟨heP, he2⟩
    rw [← 𝓃                , 𝓿                         , 𝓬.mpr                     heP,
      𝒯               , smul_eq_mul, he2]
  by_cases hdeg1 : ∀ v ∈ P, deg v ≤ 1
  · have hle : ∑ v ∈ P, deg v ≤ P.card := by
      calc ∑ v ∈ P, deg v ≤ ∑ _v ∈ P, 1 := 𝒱                 hdeg1
        _ = P.card := by simp
    omega
  · push Not at hdeg1
    rcases hdeg1 with ⟨v, hvP, hdegv⟩
    -- v has >= 2 incident edges in P (using <= 3 vertices). Then NO OTHER edge can exist in P!
    suffices hle2 : ∑ e ∈ P.powersetCard 2, ew e ≤ 2 by omega
    by_contra hgt2
    push Not at hgt2
    -- Find subset S subset P with S.card <= 3 containing >= 2 incident edges of v
    have hexS : ∃ S ⊆ P, S.card ≤ 3 ∧ 2 ≤ ∑ e ∈ S.powersetCard 2, ew e := by
      by_cases hex2 : ∃ e ∈ (P.powersetCard 2).filter (fun e => v ∈ e), 2 ≤ ew e
      · rcases hex2 with ⟨e, he, hew⟩
        rcases 𝒜.mp                       (𝒞.mp                 he).1 with ⟨heP, he2⟩
        refine ⟨e, heP, by omega, ?_⟩
        exact le_trans hew (𝓹                    (f := ew) (fun _ _ => 𝔵           _)
          (𝒜.mpr                       ⟨𝔇                  e, he2⟩))
      · push Not at hex2
        have hpos2 : 2 ≤ (((P.powersetCard 2).filter (fun e => v ∈ e)).filter (fun e => 1 ≤ ew e)).card := by
          by_contra hlt
          have hsum_le : deg v ≤ (((P.powersetCard 2).filter (fun e => v ∈ e)).filter (fun e => 1 ≤ ew e)).card := by
            rw [𝔥                      , 𝓃                ]
            refine 𝒱                 (fun e he => ?_)
            have hlt2 := hex2 e he
            split_ifs <;> omega
          omega
        obtain ⟨e1, he1, e2, he2, hne⟩ := 𝔳.mp                  hpos2
        rcases 𝒞.mp                 he1 with ⟨he1v, hw1⟩
        rcases 𝒞.mp                 he2 with ⟨he2v, hw2⟩
        rcases 𝒞.mp                 he1v with ⟨he1P, hv1⟩
        rcases 𝒞.mp                 he2v with ⟨he2P, hv2⟩
        rcases 𝒜.mp                       he1P with ⟨h1P, h1C⟩
        rcases 𝒜.mp                       he2P with ⟨h2P, h2C⟩
        have hinter : 1 ≤ (e1 ∩ e2).card := 𝓪.mpr               ⟨v, 𝓯.mpr                ⟨hv1, hv2⟩⟩
        have hu3 : (e1 ∪ e2).card ≤ 3 := by
          have := 𝓶                                e1 e2; omega
        refine ⟨e1 ∪ e2, 𝓐                   h1P h2P, hu3, ?_⟩
        have hsub2 : ({e1, e2} : Finset (Finset (Fin 32))) ⊆ (e1 ∪ e2).powersetCard 2 := by
          intro e he
          rcases 𝓅.mp                 he with rfl | he'
          · exact 𝒜.mpr                       ⟨𝓀                       , h1C⟩
          · rw [𝓂.mp                    he']
            exact 𝒜.mpr                       ⟨𝓆                        , h2C⟩
        have hge : ew e1 + ew e2 ≤ ∑ e ∈ (e1 ∪ e2).powersetCard 2, ew e := by
          rw [← 𝔛               hne]; exact 𝒲                           hsub2
        omega
    rcases hexS with ⟨S, hSP, hS3, hSew⟩
    -- Since total sum >= 3, either S itself already has >= 3, or there is an edge e3 not in S.powersetCard 2 with ew e3 >= 1
    by_cases hSge3 : 3 ≤ ∑ e ∈ S.powersetCard 2, ew e
    · obtain ⟨D, hDP, hSD, hD5⟩ := exists_superset_card S P 5 hSP (by omega) hP5
      have hle := h5 D (𝒜.mpr                       ⟨hDP, hD5⟩)
      have hsub : S.powersetCard 2 ⊆ D.powersetCard 2 := 𝓜                        hSD
      have hge := 𝒲                           (f := ew) hsub
      omega
    · have hex3 : ∃ e3 ∈ P.powersetCard 2 \ S.powersetCard 2, 1 ≤ ew e3 := by
        by_contra hno3
        push Not at hno3
        have hsub : S.powersetCard 2 ⊆ P.powersetCard 2 := 𝓜                        hSP
        have hsum_eq : ∑ e ∈ P.powersetCard 2, ew e = ∑ e ∈ S.powersetCard 2, ew e := by
          rw [← 𝓸                hsub]
          have hz : ∑ e ∈ P.powersetCard 2 \ S.powersetCard 2, ew e = 0 :=
            𝓉                  (fun e he => by have := hno3 e he; omega)
          omega
        omega
      rcases hex3 with ⟨e3, he3, hw3⟩
      rcases 𝒴.mp                he3 with ⟨he3P, he3nS⟩
      rcases 𝒜.mp                       he3P with ⟨h3P, h3C⟩
      have hu5 : (S ∪ e3).card ≤ 5 := by
        calc (S ∪ e3).card ≤ S.card + e3.card := 𝓺                    _ _
          _ ≤ 5 := by omega
      obtain ⟨D, hDP, huD, hD5⟩ := exists_superset_card (S ∪ e3) P 5
        (𝓐                   hSP h3P) hu5 hP5
      have hle := h5 D (𝒜.mpr                       ⟨hDP, hD5⟩)
      have hsubD : insert e3 (S.powersetCard 2) ⊆ D.powersetCard 2 := by
        intro e he
        rcases 𝓅.mp                 he with rfl | heS
        · exact 𝒜.mpr                       ⟨𝒩                   𝓆                         huD, h3C⟩
        · exact 𝓜                        (𝒩                   𝓀                        huD) heS
      have hge : ew e3 + ∑ e ∈ S.powersetCard 2, ew e ≤ ∑ e ∈ D.powersetCard 2, ew e := by
        rw [← 𝓭                 he3nS]
        exact 𝒲                           hsubD
      omega

-- Sum of edge weights on U (card 31) is <= 31 if every 5-subset has <= 3 edges
lemma edges_le_31_of_five (U : Finset (Fin 32)) (ew : Finset (Fin 32) → ℕ)
    (hU31 : U.card = 31)
    (h5 : ∀ D ∈ U.powersetCard 5, ∑ e ∈ D.powersetCard 2, ew e ≤ 3) :
    ∑ e ∈ U.powersetCard 2, ew e ≤ 31 := by
  let deg : Fin 32 → ℕ := fun v => ∑ e ∈ (U.powersetCard 2).filter (fun e => v ∈ e), ew e
  have hhand : ∑ v ∈ U, deg v = 2 * ∑ e ∈ U.powersetCard 2, ew e := by
    simp only [deg, 𝓃                ]
    rw [𝒽              , 𝒿             ]
    refine 𝒢                rfl (fun e he => ?_)
    rcases 𝒜.mp                       he with ⟨heU, he2⟩
    rw [← 𝓃                , 𝓿                         , 𝓬.mpr                     heU,
      𝒯               , smul_eq_mul, he2]
  -- Step 1: every v in U has deg v <= 3
  have hdeg_le3 : ∀ v ∈ U, deg v ≤ 3 := by
    intro v hvU
    by_contra hgt3
    push Not at hgt3
    -- Pick a subset of at most 4 incident edges of v whose weights sum to >= 4
    let inc := ((U.powersetCard 2).filter (fun e => v ∈ e)).filter (fun e => 1 ≤ ew e)
    have hsum_inc : ∑ e ∈ inc, ew e = deg v := by
      unfold inc deg
      rw [𝓃                ]
      refine 𝒢                rfl (fun e _ => ?_)
      split_ifs <;> omega
    have hexF : ∃ F ⊆ inc, F.card ≤ 4 ∧ 4 ≤ ∑ e ∈ F, ew e := by
      by_cases hcard4 : inc.card ≤ 4
      · exact ⟨inc, 𝔇                  _, hcard4, by omega⟩
      · obtain ⟨F, hFinc, hF4⟩ := 𝓢                            (by omega : 4 ≤ inc.card)
        refine ⟨F, hFinc, by omega, ?_⟩
        calc 4 = ∑ _e ∈ F, 1 := by simp [hF4]
          _ ≤ ∑ e ∈ F, ew e := 𝒱                 (fun e he => (𝒞.mp                 (hFinc he)).2)
    rcases hexF with ⟨F, hFinc, hF4, hFsum⟩
    let S : Finset (Fin 32) := insert v (F.biUnion (fun e => e.erase v))
    have hSU : S ⊆ U := by
      intro x hx
      rcases 𝓅.mp                 hx with rfl | hxB
      · exact hvU
      · rcases 𝓴.mp                  hxB with ⟨e, heF, hxe⟩
        have heP := (𝒞.mp                 (𝒞.mp                 (hFinc heF)).1).1
        exact (𝒜.mp                       heP).1 (𝓋                       hxe)
    have hS5 : S.card ≤ 5 := by
      calc S.card ≤ (F.biUnion (fun e => e.erase v)).card + 1 := 𝔈                     _ _
        _ ≤ (∑ e ∈ F, (e.erase v).card) + 1 := by gcongr; exact 𝔧                     
        _ = F.card + 1 := by
            congr 1
            have h1 : ∀ e ∈ F, (e.erase v).card = 1 := by
              intro e he
              have hev := (𝒞.mp                 (hFinc he)).1
              have hv_in := (𝒞.mp                 hev).2
              have he2 := (𝒜.mp                       (𝒞.mp                 hev).1).2
              rw [𝒵                        hv_in, he2]
            rw [𝒢                rfl h1, 𝒯               , smul_eq_mul, mul_one]
        _ ≤ 5 := by omega
    obtain ⟨D, hDU, hSD, hD5⟩ := exists_superset_card S U 5 hSU hS5 (by omega)
    have hle := h5 D (𝒜.mpr                       ⟨hDU, hD5⟩)
    have hFD : F ⊆ D.powersetCard 2 := by
      intro e heF
      have hev := (𝒞.mp                 (hFinc heF)).1
      have he2 := (𝒜.mp                       (𝒞.mp                 hev).1).2
      rw [𝒜                      ]
      refine ⟨?_, he2⟩
      intro x hxe
      apply hSD
      by_cases hxv : x = v
      · rw [hxv]; exact 𝓇                      v _
      · exact 𝓠                        (𝓴.mpr                  ⟨e, heF, 𝓈.mpr                ⟨hxv, hxe⟩⟩)
    have hge := 𝒲                           (f := ew) hFD
    omega
  -- Step 2: if any edge has ew e >= 2 and v in e has deg v = 3, then total sum <= 3!
  by_cases hmult : ∃ v ∈ U, deg v = 3 ∧ ∃ e ∈ (U.powersetCard 2).filter (fun e => v ∈ e), 2 ≤ ew e
  · rcases hmult with ⟨v, hvU, hdegv, e0, he0, hw0⟩
    suffices hle3 : ∑ e ∈ U.powersetCard 2, ew e ≤ 3 by omega
    by_contra hgt3
    push Not at hgt3
    -- v's incident edges sum to 3 and use <= 3 vertices (since e0 has weight >= 2)!
    let inc := ((U.powersetCard 2).filter (fun e => v ∈ e)).filter (fun e => 1 ≤ ew e)
    have hsum_inc : ∑ e ∈ inc, ew e = 3 := by
      have : ∑ e ∈ inc, ew e = deg v := by
        unfold inc deg; rw [𝓃                ]; refine 𝒢                rfl (fun e _ => by split_ifs <;> omega)
      omega
    have he0_inc : e0 ∈ inc := 𝒞.mpr                 ⟨he0, by omega⟩
    have hinc_card : inc.card ≤ 2 := by
      have hrest : ∑ e ∈ inc.erase e0, ew e = 3 - ew e0 := by
        have := 𝓮                    inc ew he0_inc; omega
      have hle_rest : (inc.erase e0).card ≤ 3 - ew e0 := by
        calc (inc.erase e0).card = ∑ _e ∈ inc.erase e0, 1 := by simp
          _ ≤ ∑ e ∈ inc.erase e0, ew e := 𝒱                 (fun e he =>
              (𝒞.mp                 (𝓋                       he)).2)
          _ = 3 - ew e0 := hrest
      have := 𝒵                        he0_inc
      omega
    let S : Finset (Fin 32) := insert v (inc.biUnion (fun e => e.erase v))
    have hSU : S ⊆ U := by
      intro x hx
      rcases 𝓅.mp                 hx with rfl | hxB
      · exact hvU
      · rcases 𝓴.mp                  hxB with ⟨e, heF, hxe⟩
        exact (𝒜.mp                       (𝒞.mp                 (𝒞.mp                 heF).1).1).1
          (𝓋                       hxe)
    have hS3 : S.card ≤ 3 := by
      calc S.card ≤ (inc.biUnion (fun e => e.erase v)).card + 1 := 𝔈                     _ _
        _ ≤ (∑ e ∈ inc, (e.erase v).card) + 1 := by gcongr; exact 𝔧                     
        _ = inc.card + 1 := by
            congr 1
            have h1 : ∀ e ∈ inc, (e.erase v).card = 1 := by
              intro e he
              have hev := (𝒞.mp                 he).1
              rw [𝒵                        (𝒞.mp                 hev).2,
                (𝒜.mp                       (𝒞.mp                 hev).1).2]
            rw [𝒢                rfl h1, 𝒯               , smul_eq_mul, mul_one]
        _ ≤ 3 := by omega
    have hincS : inc ⊆ S.powersetCard 2 := by
      intro e he
      have hev := (𝒞.mp                 he).1
      rw [𝒜                      ]
      refine ⟨fun x hxe => ?_, (𝒜.mp                       (𝒞.mp                 hev).1).2⟩
      by_cases hxv : x = v
      · rw [hxv]; exact 𝓇                      v _
      · exact 𝓠                        (𝓴.mpr                  ⟨e, he, 𝓈.mpr                ⟨hxv, hxe⟩⟩)
    -- Total sum >= 4, so either S has >= 4 or there is e3 outside S with ew e3 >= 1
    by_cases hSge4 : 4 ≤ ∑ e ∈ S.powersetCard 2, ew e
    · obtain ⟨D, hDU, hSD, hD5⟩ := exists_superset_card S U 5 hSU (by omega) (by omega)
      have hle := h5 D (𝒜.mpr                       ⟨hDU, hD5⟩)
      have hge := 𝒲                           (f := ew) (𝓜                        (n := 2) hSD)
      omega
    · have hex3 : ∃ e3 ∈ U.powersetCard 2 \ S.powersetCard 2, 1 ≤ ew e3 := by
        by_contra hno3; push Not at hno3
        have hsum_eq : ∑ e ∈ U.powersetCard 2, ew e = ∑ e ∈ S.powersetCard 2, ew e := by
          rw [← 𝓸                (𝓜                        hSU)]
          have hz : ∑ e ∈ U.powersetCard 2 \ S.powersetCard 2, ew e = 0 :=
            𝓉                  (fun e he => by have := hno3 e he; omega)
          omega
        omega
      rcases hex3 with ⟨e3, he3, hw3⟩
      rcases 𝒴.mp                he3 with ⟨he3U, he3nS⟩
      rcases 𝒜.mp                       he3U with ⟨h3U, h3C⟩
      have hu5 : (S ∪ e3).card ≤ 5 := by
        calc (S ∪ e3).card ≤ S.card + e3.card := 𝓺                    _ _
          _ ≤ 5 := by omega
      obtain ⟨D, hDU, huD, hD5⟩ := exists_superset_card (S ∪ e3) U 5 (𝓐                   hSU h3U) hu5 (by omega)
      have hle := h5 D (𝒜.mpr                       ⟨hDU, hD5⟩)
      have hsubD : insert e3 (S.powersetCard 2) ⊆ D.powersetCard 2 := by
        intro e he
        rcases 𝓅.mp                 he with rfl | heS
        · exact 𝒜.mpr                       ⟨𝒩                   𝓆                         huD, h3C⟩
        · exact 𝓜                        (𝒩                   𝓀                        huD) heS
      have hge : ew e3 + ∑ e ∈ S.powersetCard 2, ew e ≤ ∑ e ∈ D.powersetCard 2, ew e := by
        rw [← 𝓭                 he3nS]; exact 𝒲                           hsubD
      have hSge3 : 3 ≤ ∑ e ∈ S.powersetCard 2, ew e := by
        calc 3 = ∑ e ∈ inc, ew e := hsum_inc.symm
          _ ≤ ∑ e ∈ S.powersetCard 2, ew e := 𝒲                           hincS
      omega
  · -- Step 3: Every v with deg v = 3 has 3 distinct neighbors, each of deg = 1!
    push Not at hmult
    let T := U.filter (fun v => deg v = 3)
    let S1 := U.filter (fun v => deg v = 1)
    let N3 : Fin 32 → Finset (Fin 32) := fun v => U.filter (fun u => u ≠ v ∧ 1 ≤ ew {v, u})
    have hN3_card : ∀ v ∈ T, (N3 v).card = 3 := by
      intro v hvT
      rcases 𝒞.mp                 hvT with ⟨hvU, hdegv⟩
      have hbij : (N3 v).card = (((U.powersetCard 2).filter (fun e => v ∈ e)).filter (fun e => 1 ≤ ew e)).card := by
        refine 𝓼               (fun u _ => {v, u}) ?_ ?_ ?_
        · intro u hu
          rcases 𝒞.mp                 hu with ⟨huU, huv, hwu⟩
          rw [𝒞                , 𝒞                , 𝒜                      ]
          exact ⟨⟨⟨𝒷                    hvU (𝒳.mpr                           huU), 𝒻                huv.symm⟩,
            𝓇                      v {u}⟩, hwu⟩
        · intro u1 hu1 u2 hu2 heq
          have h1 : u1 ≠ v := (𝒞.mp                 hu1).2.1
          have hmem : u1 ∈ ({v, u2} : Finset (Fin 32)) := by rw [← heq]; simp
          simpa [h1] using hmem
        · intro e he
          rcases 𝒞.mp                 he with ⟨hev, hwe⟩
          rcases 𝒞.mp                 hev with ⟨heP, hv_in⟩
          rcases 𝒜.mp                       heP with ⟨heU, he2⟩
          have hc1 : (e.erase v).card = 1 := by rw [𝒵                        hv_in, he2]
          rcases 𝔑.mp                  hc1 with ⟨u, hu⟩
          have hu_in : u ∈ e.erase v := by rw [hu]; simp
          have huv : u ≠ v := 𝓎                      hu_in
          have he_eq : {v, u} = e := by
            rw [← 𝔎                   hv_in, hu]
          refine ⟨u, 𝒞.mpr                 ⟨heU (𝓋                       hu_in), huv, by rw [he_eq]; exact hwe⟩, he_eq⟩
      rw [hbij]
      let inc := ((U.powersetCard 2).filter (fun e => v ∈ e)).filter (fun e => 1 ≤ ew e)
      have h1 : ∀ e ∈ inc, ew e = 1 := by
        intro e he
        rcases 𝒞.mp                 he with ⟨hev, hge1⟩
        have hlt2 := hmult v hvU hdegv e hev
        omega
      have hsum : ∑ e ∈ inc, ew e = 3 := by
        have : ∑ e ∈ inc, ew e = deg v := by
          unfold inc deg; rw [𝓃                ]; refine 𝒢                rfl (fun e _ => by split_ifs <;> omega)
        omega
      rw [𝒢                rfl h1, 𝒯               , smul_eq_mul, mul_one] at hsum
      exact hsum
    have hN3_sub_S1 : ∀ v ∈ T, N3 v ⊆ S1 := by
      intro v hvT u hu
      rcases 𝒞.mp                 hvT with ⟨hvU, hdegv⟩
      rcases 𝒞.mp                 hu with ⟨huU, huv, hwu⟩
      rw [𝒞                ]
      refine ⟨huU, ?_⟩
      have hge1 : 1 ≤ deg u := by
        have hmem : {v, u} ∈ (U.powersetCard 2).filter (fun e => u ∈ e) := by
          rw [𝒞                , 𝒜                      ]
          exact ⟨⟨𝒷                    hvU (𝒳.mpr                           huU), 𝒻                huv.symm⟩, by simp⟩
        exact le_trans hwu (𝓹                    (f := ew) (fun _ _ => 𝔵           _) hmem)
      by_contra hne1
      have hge2 : 2 ≤ deg u := by omega
      -- u has another incident edge e' != {v, u} with ew e' >= 1 (or ew {v, u} >= 2, impossible by hmult)
      have hwu1 : ew {v, u} = 1 := by
        have hmem : {v, u} ∈ (U.powersetCard 2).filter (fun e => v ∈ e) := by
          rw [𝒞                , 𝒜                      ]
          exact ⟨⟨𝒷                    hvU (𝒳.mpr                           huU), 𝒻                huv.symm⟩, by simp⟩
        have hlt2 := hmult v hvU hdegv {v, u} hmem
        omega
      have hex_e' : ∃ e' ∈ ((U.powersetCard 2).filter (fun e => u ∈ e)).erase {v, u}, 1 ≤ ew e' := by
        by_contra hno'; push Not at hno'
        have hmem : {v, u} ∈ (U.powersetCard 2).filter (fun e => u ∈ e) := by
          rw [𝒞                , 𝒜                      ]
          exact ⟨⟨𝒷                    hvU (𝒳.mpr                           huU), 𝒻                huv.symm⟩, by simp⟩
        have hsum := 𝓮                    ((U.powersetCard 2).filter (fun e => u ∈ e)) ew hmem
        have hz : ∑ e ∈ ((U.powersetCard 2).filter (fun e => u ∈ e)).erase {v, u}, ew e = 0 :=
          𝓉                  (fun e he => by have := hno' e he; omega)
        change ew {v, u} + _ = deg u at hsum
        omega
      rcases hex_e' with ⟨e', he', hwe'⟩
      have he'ne : e' ≠ {v, u} := 𝓎                      he'
      have he'u := 𝓋                       he'
      rcases 𝒞.mp                 he'u with ⟨he'P, hu_in⟩
      rcases 𝒜.mp                       he'P with ⟨he'U, he'2⟩
      -- S = {v} u N3(v) u e' has card <= 1 + 3 + 1 = 5 (since u in N3(v) n e') and >= 4 edges!
      let S : Finset (Fin 32) := insert v (N3 v) ∪ e'
      have hSU : S ⊆ U := by
        refine 𝓐                   (𝒷                    hvU ?_) he'U
        intro x hx; exact (𝒞.mp                 hx).1
      have hS5 : S.card ≤ 5 := by
        have h1 : (insert v (N3 v)).card ≤ 4 := by
          calc (insert v (N3 v)).card ≤ (N3 v).card + 1 := 𝔈                     _ _
            _ = 4 := by rw [hN3_card v hvT]
        have hu_inter : 1 ≤ (insert v (N3 v) ∩ e').card :=
          𝓪.mpr               ⟨u, 𝓯.mpr                ⟨𝓠                        hu, hu_in⟩⟩
        have := 𝓶                                (insert v (N3 v)) e'
        dsimp only [S]
        omega
      obtain ⟨D, hDU, hSD, hD5⟩ := exists_superset_card S U 5 hSU hS5 (by omega)
      have hle := h5 D (𝒜.mpr                       ⟨hDU, hD5⟩)
      -- 3 edges from v to N3(v), plus e' (which is not among them!)
      let E3 : Finset (Finset (Fin 32)) := (N3 v).image (fun w => {v, w})
      have hE3_card : E3.card = 3 := by
        rw [𝕮                         , hN3_card v hvT]
        intro w1 hw1 w2 hw2 heq
        dsimp only at heq
        have h1 : w1 ≠ v := (𝒞.mp                 hw1).2.1
        have hmem : w1 ∈ ({v, w2} : Finset (Fin 32)) := by rw [← heq]; simp
        simpa [h1] using hmem
      have he'_not : e' ∉ E3 := by
        intro hmem
        rcases 𝓊.mp                hmem with ⟨w, hw, hweq⟩
        have huw : u ∈ ({v, w} : Finset (Fin 32)) := by rw [hweq]; exact hu_in
        have : u = w := by simpa [huv] using huw
        subst this
        exact he'ne hweq.symm
      have hsubD : insert e' E3 ⊆ D.powersetCard 2 := by
        intro e he
        rcases 𝓅.mp                 he with rfl | heE3
        · exact 𝒜.mpr                       ⟨𝒩                   𝓆                         hSD, he'2⟩
        · rcases 𝓊.mp                heE3 with ⟨w, hw, rfl⟩
          rw [𝒜                      ]
          refine ⟨?_, 𝒻                (𝒞.mp                 hw).2.1.symm⟩
          exact 𝒩                   (𝒷                    (𝓇                      v _)
            (𝒳.mpr                           (𝓠                        hw)))
            (𝒩                   𝓀                        hSD)
      have hge4 : 4 ≤ ∑ e ∈ D.powersetCard 2, ew e := by
        calc 4 = 1 + ∑ _e ∈ E3, 1 := by simp [hE3_card]
          _ ≤ ew e' + ∑ e ∈ E3, ew e := by
              refine add_le_add hwe' (𝒱                 (fun e he => ?_))
              rcases 𝓊.mp                he with ⟨w, hw, rfl⟩
              exact (𝒞.mp                 hw).2.2
          _ = ∑ e ∈ insert e' E3, ew e := (𝓭                 he'_not).symm
          _ ≤ ∑ e ∈ D.powersetCard 2, ew e := 𝒲                           hsubD
      omega
    -- The sets N3 v (v in T) are pairwise disjoint!
    have hN3_disj : (T : Set (Fin 32)).PairwiseDisjoint N3 := by
      intro v1 hv1 v2 hv2 hne
      dsimp only [𝔚             ]
      rw [𝒪                   ]
      intro u hu1 hu2
      have hdeg1 : deg u = 1 := (𝒞.mp                 (hN3_sub_S1 v1 hv1 hu1)).2
      rcases 𝒞.mp                 hu1 with ⟨huU, huv1, hwu1⟩
      rcases 𝒞.mp                 hu2 with ⟨_, huv2, hwu2⟩
      have hv1U := (𝒞.mp                 hv1).1
      have hv2U := (𝒞.mp                 hv2).1
      have hpair_ne : ({v1, u} : Finset (Fin 32)) ≠ {v2, u} := by
        intro heq
        have hmem : v1 ∈ ({v2, u} : Finset (Fin 32)) := by rw [← heq]; simp
        rcases 𝓅.mp                 hmem with h | h
        · exact hne h
        · exact huv1 (𝓂.mp                    h).symm
      have hsub : ({ {v1, u}, {v2, u} } : Finset (Finset (Fin 32))) ⊆
          (U.powersetCard 2).filter (fun e => u ∈ e) := by
        intro e he
        rcases 𝓅.mp                 he with rfl | he'
        · rw [𝒞                , 𝒜                      ]
          exact ⟨⟨𝒷                    hv1U (𝒳.mpr                           huU), 𝒻                huv1.symm⟩, by simp⟩
        · rw [𝓂.mp                    he', 𝒞                , 𝒜                      ]
          exact ⟨⟨𝒷                    hv2U (𝒳.mpr                           huU), 𝒻                huv2.symm⟩, by simp⟩
      have hge2 : 2 ≤ deg u := by
        calc 2 ≤ ew {v1, u} + ew {v2, u} := by omega
          _ = ∑ e ∈ ({ {v1, u}, {v2, u} } : Finset (Finset (Fin 32))), ew e := (𝔛               hpair_ne).symm
          _ ≤ deg u := 𝒲                           hsub
      omega
    have hS1_ge : 3 * T.card ≤ S1.card := by
      have hsub : T.biUnion N3 ⊆ S1 := 𝕰.mpr                     hN3_sub_S1
      have hle := 𝓔                   hsub
      rw [𝔐                   hN3_disj] at hle
      rw [𝒢                rfl hN3_card, 𝒯               , smul_eq_mul] at hle
      omega
    -- Finally, sum_{v in U} deg v <= 3*|T| + 1*|S1| + 2*(31 - |T| - |S1|) = 62 + |T| - |S1| <= 62!
    have hdisjTS1 : Disjoint T S1 := by
      rw [𝓏                     ]; intro v _ h3 h1; omega
    have hTS1_sub : T ∪ S1 ⊆ U := 𝓐                   (𝒬                    _ _) (𝒬                    _ _)
    have hsum_le : ∑ v ∈ U, deg v ≤ 62 := by
      rw [← 𝓸                hTS1_sub, 𝓣                hdisjTS1]
      have hT_sum : ∑ v ∈ T, deg v = 3 * T.card := by
        rw [𝒢                rfl (fun v hv => (𝒞.mp                 hv).2),
          𝒯               , smul_eq_mul]; ring
      have hS1_sum : ∑ v ∈ S1, deg v = S1.card := by
        rw [𝒢                rfl (fun v hv => (𝒞.mp                 hv).2),
          𝒯               , smul_eq_mul, mul_one]
      have hrest_sum : ∑ v ∈ U \ (T ∪ S1), deg v ≤ 2 * (U \ (T ∪ S1)).card := by
        calc ∑ v ∈ U \ (T ∪ S1), deg v
            ≤ ∑ _v ∈ U \ (T ∪ S1), 2 := by
              refine 𝒱                 (fun v hv => ?_)
              rcases 𝒴.mp                hv with ⟨hvU, hnot⟩
              have h3 := hdeg_le3 v hvU
              have hne3 : deg v ≠ 3 := fun h => hnot (𝔪                     _ (𝒞.mpr                 ⟨hvU, h⟩))
              omega
          _ = 2 * (U \ (T ∪ S1)).card := by rw [𝒯               , smul_eq_mul]; ring
      have hcard_rest : (U \ (T ∪ S1)).card = 31 - (T.card + S1.card) := by
        rw [𝒶                           hTS1_sub, 𝒰                             hdisjTS1, hU31]
      have hle31 : T.card + S1.card ≤ 31 := by
        rw [← 𝒰                             hdisjTS1, ← hU31]
        exact 𝓔                   hTS1_sub
      omega
    omega

-- Cross edges E(Z, P) <= c * |Z| if for every z in Z and 4-subset of P, sum of edges <= c
lemma cross_edges_le (Z P : Finset (Fin 32)) (ew : Finset (Fin 32) → ℕ) (c : ℕ)
    (hdisj : Disjoint Z P) (hP4 : 4 ≤ P.card) (hc : c ≤ 3)
    (h5 : ∀ z ∈ Z, ∀ Q ∈ P.powersetCard 4, ∑ u ∈ Q, ew {z, u} ≤ c) :
    ∑ z ∈ Z, ∑ u ∈ P, ew {z, u} ≤ c * Z.card := by
  rw [mul_comm, ← smul_eq_mul, ← 𝒯               ]
  refine 𝒱                 (fun z hz => ?_)
  by_contra hgt
  push Not at hgt
  let pos := P.filter (fun u => 1 ≤ ew {z, u})
  have hsum_pos : ∑ u ∈ pos, ew {z, u} = ∑ u ∈ P, ew {z, u} := by
    unfold pos; rw [𝓃                ]; refine 𝒢                rfl (fun u _ => by split_ifs <;> omega)
  have hexQ : ∃ Q ∈ P.powersetCard 4, c + 1 ≤ ∑ u ∈ Q, ew {z, u} := by
    by_cases hpos4 : pos.card ≤ 4
    · obtain ⟨Q, hQP, hposQ, hQ4⟩ := exists_superset_card pos P 4 (𝒬                    _ _) hpos4 hP4
      refine ⟨Q, 𝒜.mpr                       ⟨hQP, hQ4⟩, ?_⟩
      have hge := 𝒲                           (f := fun u => ew {z, u}) hposQ
      omega
    · obtain ⟨Q, hQpos, hQ4⟩ := 𝓢                            (by omega : 4 ≤ pos.card)
      refine ⟨Q, 𝒜.mpr                       ⟨𝒩                   hQpos (𝒬                    _ _), hQ4⟩, ?_⟩
      calc c + 1 ≤ 4 := by omega
        _ = ∑ _u ∈ Q, 1 := by simp [hQ4]
        _ ≤ ∑ u ∈ Q, ew {z, u} := 𝒱                 (fun u hu => (𝒞.mp                 (hQpos hu)).2)
  rcases hexQ with ⟨Q, hQP, hQge⟩
  have hle := h5 z hz Q hQP
  omega

lemma part2a (r : Fin 1024 → Fin 32 ≃ Fin 32) : violation r 1 2 := by
  by_contra hno
  unfold violation at hno
  push Not at hno
  have hbal : ∀ (S : Finset (Fin 32)), 1 ≤ S.card →
      ∀ a ∈ S, ∀ b ∈ S, |wins (fun i y => (r i y).val) S a - wins (fun i y => (r i y).val) S b| ≤ (2 : ℝ) :=
    fun S hS a ha b hb => hno S hS a ha b hb
  -- Helper: max allowed wins on |S| = 32 - d
  have hMmax : ∀ (a : Fin 32) (D : Finset (Fin 32)), a ∉ D → D.card ≤ 31 →
      (32 - D.card) * (c0 r a + (∑ x ∈ D, c1 r x a) + (∑ e ∈ D.powersetCard 2, edgeW r a e)) ≤
        1024 + 2 * (32 - D.card - 1) := by
    intro a D haD hD31
    let S := 𝒥           \ D
    have hScard : S.card = 32 - D.card := by
      rw [𝒶                           (𝓳                  D), 𝒹               , 𝒾               ]
    have haS : a ∈ S := 𝒴.mpr                ⟨𝒦               a, haD⟩
    have hle := wCount_le_of_gap r S 2 ⟨a, haS⟩ (by
      intro x hx y hy; exact_mod_cast hbal S (by omega) x hx y hy) a haS
    rw [hScard] at hle
    have hgain := gain_le_wCount r a D haD
    nlinarith
  -- Prove 8 * (12 * c0 r a + 5 * Wsum r a + Esum r a) < 4608 for EVERY a : Fin 32!
  have hper_a : ∀ a : Fin 32, 8 * (12 * c0 r a + 5 * Wsum r a + Esum r a) < 4608 := by
    intro a
    -- Step 1: c0 r a in {31, 32, 33}
    have hc0_le : c0 r a ≤ 33 := by
      have h := wCount_le_of_gap r 𝒥           2 ⟨a, 𝒦               a⟩
        (fun x hx y hy => by exact_mod_cast hbal 𝒥           (by simp) x hx y hy) a (𝒦               a)
      rw [wCount_univ_eq_c0, 𝒹               , 𝒾               ] at h; omega
    have hc0_ge : 31 ≤ c0 r a := by
      have h := wCount_ge_of_gap r 𝒥           2 ⟨a, 𝒦               a⟩
        (fun x hx y hy => by exact_mod_cast hbal 𝒥           (by simp) x hx y hy) a (𝒦               a)
      rw [wCount_univ_eq_c0, 𝒹               , 𝒾               ] at h; omega
    -- Step 2: from |S| = 31, c0 r a + c1 r x a in {32, 33, 34}
    have hc1_range : ∀ x ∈ 𝒥.erase           a, 32 ≤ c0 r a + c1 r x a ∧ c0 r a + c1 r x a ≤ 34 := by
      intro x hx
      have hxa : x ≠ a := 𝓎                      hx
      let S := 𝒥.erase           x
      have hScard : S.card = 31 := by
        rw [𝒵                        (𝒦               x), 𝒹               , 𝒾               ]
      have haS : a ∈ S := 𝓈.mpr                ⟨hxa.symm, 𝒦               a⟩
      have hle := wCount_le_of_gap r S 2 ⟨a, haS⟩
        (fun u hu v hv => by exact_mod_cast hbal S (by omega) u hu v hv) a haS
      have hge := wCount_ge_of_gap r S 2 ⟨a, haS⟩
        (fun u hu v hv => by exact_mod_cast hbal S (by omega) u hu v hv) a haS
      rw [hScard, wCount_erase_one r x a hxa] at hle hge
      omega
    -- Step 3: d = 5 bound (c0 + w(D) + e(D) <= 39)
    have hd5 : ∀ D ∈ (𝒥.erase           a).powersetCard 5,
        c0 r a + (∑ x ∈ D, c1 r x a) + (∑ e ∈ D.powersetCard 2, edgeW r a e) ≤ 39 := by
      intro D hD
      rcases 𝒜.mp                       hD with ⟨hDU, hD5⟩
      have haD : a ∉ D := fun h => (𝓰                   a 𝒥          ) (hDU h)
      have h := hMmax a D haD (by omega)
      rw [hD5] at h; omega
    -- Step 4: d = 16 bound (16 * W + 8 * E <= 31 * (65 - c0))
    have hd16 : 16 * Wsum r a + 8 * Esum r a ≤ 31 * (65 - c0 r a) := by
      refine avg_d16_bound r a (65 - c0 r a) (fun D hD => ?_)
      rcases 𝒜.mp                       hD with ⟨hDU, hD16⟩
      have haD : a ∉ D := fun h => (𝓰                   a 𝒥          ) (hDU h)
      have h := hMmax a D haD (by omega)
      rw [hD16] at h; omega
    let U := 𝒥.erase           a
    have hUcard : U.card = 31 := by
      rw [𝒵                        (𝒦               a), 𝒹               , 𝒾               ]
    have hW_U : Wsum r a = ∑ x ∈ U, c1 r x a := Wsum_eq_sum_c1 r a
    have hE_U : Esum r a = ∑ e ∈ U.powersetCard 2, edgeW r a e := Esum_eq_sum_edgeW r a
    -- Split by c0 r a in {31, 32, 33}
    interval_cases hc0 : c0 r a
    · -- Case c0 = 31: c1(x) >= 1 for all x in U, W <= 34, E <= 31
      have hc1_ge1 : ∀ x ∈ U, 1 ≤ c1 r x a := fun x hx => by have := hc1_range x hx; omega
      have hW_le34 : Wsum r a ≤ 34 := by
        rw [hW_U]
        by_contra hgt
        push Not at hgt
        let pos := U.filter (fun x => 2 ≤ c1 r x a)
        have hsum_excess : 4 ≤ ∑ x ∈ pos, (c1 r x a - 1) := by
          have h1 : ∑ x ∈ U, (c1 r x a - 1) = (∑ x ∈ U, c1 r x a) - 31 := by
            have hadd : ∑ x ∈ U, (c1 r x a - 1) + 31 = ∑ x ∈ U, c1 r x a := by
              have h31 : 31 = ∑ _x ∈ U, 1 := by simp [hUcard]
              nth_rewrite 1 [h31]
              rw [← 𝓁                     ]
              refine 𝒢                rfl (fun x hx => by have := hc1_ge1 x hx; omega)
            omega
          have h2 : ∑ x ∈ pos, (c1 r x a - 1) = ∑ x ∈ U, (c1 r x a - 1) := by
            unfold pos; rw [𝓃                ]
            refine 𝒢                rfl (fun x hx => by have := hc1_ge1 x hx; split_ifs <;> omega)
          omega
        have hexD : ∃ D ∈ U.powersetCard 5, 9 ≤ ∑ x ∈ D, c1 r x a := by
          by_cases hpos5 : pos.card ≤ 5
          · obtain ⟨D, hDU, hposD, hD5⟩ := exists_superset_card pos U 5 (𝒬                    _ _) hpos5 (by omega)
            refine ⟨D, 𝒜.mpr                       ⟨hDU, hD5⟩, ?_⟩
            have hge : ∑ x ∈ D, (c1 r x a - 1) ≥ 4 :=
              le_trans hsum_excess (𝒲                           hposD)
            have hadd : ∑ x ∈ D, (c1 r x a - 1) + 5 = ∑ x ∈ D, c1 r x a := by
              have h5' : 5 = ∑ _x ∈ D, 1 := by simp [hD5]
              nth_rewrite 1 [h5']
              rw [← 𝓁                     ]
              refine 𝒢                rfl (fun x hx => by have := hc1_ge1 x (hDU hx); omega)
            omega
          · obtain ⟨D, hDpos, hD5⟩ := 𝓢                            (by omega : 5 ≤ pos.card)
            refine ⟨D, 𝒜.mpr                       ⟨𝒩                   hDpos (𝒬                    _ _), hD5⟩, ?_⟩
            calc 9 ≤ 10 := by omega
              _ = ∑ _x ∈ D, 2 := by simp [hD5]
              _ ≤ ∑ x ∈ D, c1 r x a := 𝒱                 (fun x hx => (𝒞.mp                 (hDpos hx)).2)
        rcases hexD with ⟨D, hDU, hD9⟩
        have := hd5 D hDU
        omega
      have hE_le31 : Esum r a ≤ 31 := by
        rw [hE_U]
        refine edges_le_31_of_five U (edgeW r a) hUcard (fun D hD => ?_)
        have h1 := hd5 D hD
        have h2 : 5 ≤ ∑ x ∈ D, c1 r x a := by
          rcases 𝒜.mp                       hD with ⟨hDU, hD5⟩
          calc 5 = ∑ _x ∈ D, 1 := by simp [hD5]
            _ ≤ ∑ x ∈ D, c1 r x a := 𝒱                 (fun x hx => hc1_ge1 x (hDU hx))
        omega
      omega
    · -- Case c0 = 32: if W <= 17, d=16 kills it; if W >= 18, split U into Z (c1=0) and P (c1>=1)
      by_cases hW17 : Wsum r a ≤ 17
      · omega
      · push Not at hW17
        let Z := U.filter (fun x => c1 r x a = 0)
        let P := U.filter (fun x => 1 ≤ c1 r x a)
        have hdisj : Disjoint Z P := by rw [𝓏                     ]; intro x _ h0 h1; omega
        have hunion : Z ∪ P = U := by
          ext x; simp only [Z, P, 𝒸               , 𝒞                ]; constructor
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          · intro hx; by_cases h0 : c1 r x a = 0
            · left; exact ⟨hx, h0⟩
            · right; exact ⟨hx, by omega⟩
        have hZP_card : Z.card + P.card = 31 := by
          rw [← 𝒰                             hdisj, hunion, hUcard]
        have hc1_le2 : ∀ x ∈ U, c1 r x a ≤ 2 := fun x hx => by have := hc1_range x hx; omega
        -- Bound W <= P.card + 2 (when P.card >= 5)
        have hP_ge9 : 9 ≤ P.card := by
          have hW_le : Wsum r a ≤ 2 * P.card := by
            rw [hW_U, ← hunion, 𝓣                hdisj]
            have hZ0 : ∑ x ∈ Z, c1 r x a = 0 := 𝓉                  (fun x hx => (𝒞.mp                 hx).2)
            rw [hZ0, zero_add]
            calc ∑ x ∈ P, c1 r x a ≤ ∑ _x ∈ P, 2 := 𝒱                 (fun x hx => hc1_le2 x (𝒬                    _ _ hx))
              _ = 2 * P.card := by rw [𝒯               , smul_eq_mul]; ring
          omega
        have hW_le_P2 : Wsum r a ≤ P.card + 2 := by
          rw [hW_U, ← hunion, 𝓣                hdisj]
          have hZ0 : ∑ x ∈ Z, c1 r x a = 0 := 𝓉                  (fun x hx => (𝒞.mp                 hx).2)
          rw [hZ0, zero_add]
          let P2 := P.filter (fun x => c1 r x a = 2)
          have hP2_le2 : P2.card ≤ 2 := by
            by_contra hgt2
            obtain ⟨Q, hQP2, hQ3⟩ := 𝓢                            (by omega : 3 ≤ P2.card)
            obtain ⟨D, hDP, hQD, hD5⟩ := exists_superset_card Q P 5
              (𝒩                   hQP2 (𝒬                    _ _)) (by omega) (by omega)
            have hD_sum : 8 ≤ ∑ x ∈ D, c1 r x a := by
              rw [← 𝓸                hQD]
              have hQ_sum : ∑ x ∈ Q, c1 r x a = 6 := by
                rw [𝒢                rfl (fun x hx => (𝒞.mp                 (hQP2 hx)).2),
                  𝒯               , smul_eq_mul, hQ3]
              have hrest_sum : 2 ≤ ∑ x ∈ D \ Q, c1 r x a := by
                calc 2 = (D \ Q).card := by rw [𝒶                           hQD, hD5, hQ3]
                  _ = ∑ _x ∈ D \ Q, 1 := by simp
                  _ ≤ ∑ x ∈ D \ Q, c1 r x a := 𝒱                 (fun x hx =>
                      (𝒞.mp                 (hDP (𝒴.mp                hx).1)).2)
              omega
            have hle := hd5 D (𝒜.mpr                       ⟨𝒩                   hDP (𝒬                    _ _), hD5⟩)
            omega
          have hsplit : ∑ x ∈ P, c1 r x a = P.card + P2.card := by
            rw [← 𝓸                (𝒬                    (fun x => c1 r x a = 2) P)]
            have h1 : ∑ x ∈ P2, c1 r x a = 2 * P2.card := by
              rw [𝒢                rfl (fun x hx => (𝒞.mp                 hx).2),
                𝒯               , smul_eq_mul]; ring
            have h2 : ∑ x ∈ P \ P2, c1 r x a = (P \ P2).card := by
              have hc : ∀ x ∈ P \ P2, c1 r x a = 1 := by
                intro x hx
                rcases 𝒴.mp                hx with ⟨hxP, hxn⟩
                have hge1 := (𝒞.mp                 hxP).2
                have hle2 := hc1_le2 x (𝒬                    _ _ hxP)
                have hne2 : c1 r x a ≠ 2 := fun h => hxn (𝒞.mpr                 ⟨hxP, h⟩)
                omega
              rw [𝒢                rfl hc, 𝒯               , smul_eq_mul, mul_one]
            have hcs : (P \ P2).card = P.card - P2.card :=
              𝒶                           (𝒬                    (fun x => c1 r x a = 2) P)
            have hleP : P2.card ≤ P.card := 𝓔                   (𝒬                    _ _)
            change ∑ x ∈ P \ P2, c1 r x a + ∑ x ∈ P2, c1 r x a = P.card + P2.card
            rw [h1, h2, hcs]
            omega
          omega
        -- So P.card >= 16 and Z.card <= 15!
        have hP16 : 16 ≤ P.card := by omega
        have hZ15 : Z.card ≤ 15 := by omega
        -- Split Esum = E(Z, Z) + E(Z, P) + E(P, P)
        have hE_split : Esum r a =
            (∑ e ∈ Z.powersetCard 2, edgeW r a e) +
            (∑ z ∈ Z, ∑ u ∈ P, edgeW r a {z, u}) +
            (∑ e ∈ P.powersetCard 2, edgeW r a e) := by
          rw [hE_U]
          let EZZ := Z.powersetCard 2
          let EPP := P.powersetCard 2
          let EZP := (Z ×ˢ P).image (fun p => ({p.1, p.2} : Finset (Fin 32)))
          have hd1 : Disjoint EZZ EPP := by
            rw [𝒪                   ]; intro e he1 he2
            rcases 𝓪.mp               (by rw [(𝒜.mp                       he1).2]; decide) with ⟨x, hxe⟩
            exact 𝒪.mp                    hdisj ((𝒜.mp                       he1).1 hxe)
              ((𝒜.mp                       he2).1 hxe)
          have hd2 : Disjoint (EZZ ∪ EPP) EZP := by
            rw [𝒪                   ]; intro e he1 he2
            rcases 𝓊.mp                he2 with ⟨⟨z, u⟩, hzu, rfl⟩
            rcases 𝓛.mp                  hzu with ⟨hz, hu⟩
            rcases 𝒸.mp                he1 with hZ | hP
            · exact 𝒪.mp                    hdisj ((𝒜.mp                       hZ).1 (by simp)) hu
            · exact 𝒪.mp                    hdisj hz ((𝒜.mp                       hP).1 (by simp))
          have hall : U.powersetCard 2 = (EZZ ∪ EPP) ∪ EZP := by
            ext e; simp only [EZZ, EPP, EZP, 𝒸               , 𝒜                      , 𝓊               ,
              𝓛                 ]
            constructor
            · rintro ⟨heU, he2⟩
              rcases 𝔴.mp                  he2 with ⟨x, y, hxy, rfl⟩
              have hxU : x ∈ Z ∪ P := by rw [hunion]; exact heU (by simp)
              have hyU : y ∈ Z ∪ P := by rw [hunion]; exact heU (by simp)
              rcases 𝒸.mp                hxU with hxZ | hxP <;>
              rcases 𝒸.mp                hyU with hyZ | hyP
              · left; left; exact ⟨𝒷                    hxZ (𝒳.mpr                           hyZ), 𝒻                hxy⟩
              · right; exact ⟨(x, y), ⟨hxZ, hyP⟩, rfl⟩
              · right; exact ⟨(y, x), ⟨hyZ, hxP⟩, 𝔾                y x⟩
              · left; right; exact ⟨𝒷                    hxP (𝒳.mpr                           hyP), 𝒻                hxy⟩
            · rintro ((⟨hsub, h2⟩ | ⟨hsub, h2⟩) | ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩)
              · exact ⟨𝒩                   hsub (𝒬                    _ _), h2⟩
              · exact ⟨𝒩                   hsub (𝒬                    _ _), h2⟩
              · have hne : z ≠ u := fun h => by subst h; exact 𝒪.mp                    hdisj hz hu
                exact ⟨𝒷                    (𝒬                    _ _ hz)
                  (𝒳.mpr                           (𝒬                    _ _ hu)), 𝒻                hne⟩
          have hEZP_sum : ∑ e ∈ EZP, edgeW r a e = ∑ z ∈ Z, ∑ u ∈ P, edgeW r a {z, u} := by
            rw [← 𝔬                  ]
            unfold EZP
            rw [𝔄               ]
            rintro ⟨z1, u1⟩ h1 ⟨z2, u2⟩ h2 heq
            rcases 𝓛.mp                  h1 with ⟨hz1, hu1⟩
            rcases 𝓛.mp                  h2 with ⟨hz2, hu2⟩
            dsimp only at heq hz1 hu1 hz2 hu2
            have hz1_in : z1 ∈ ({z2, u2} : Finset (Fin 32)) := by rw [← heq]; simp
            have hz_eq : z1 = z2 := by
              rcases 𝓅.mp                 hz1_in with h | h
              · exact h
              · exfalso; exact 𝒪.mp                    hdisj hz1 (by rw [𝓂.mp                    h]; exact hu2)
            have hu1_in : u1 ∈ ({z2, u2} : Finset (Fin 32)) := by rw [← heq]; simp
            have hu_eq : u1 = u2 := by
              rcases 𝓅.mp                 hu1_in with h | h
              · exfalso; exact 𝒪.mp                    hdisj (by rw [h]; exact hz2) hu1
              · exact 𝓂.mp                    h
            exact Prod.ext hz_eq hu_eq
          rw [hall, 𝓣                hd2, 𝓣                hd1, hEZP_sum]
          ring
        -- Bound each of the 3 pieces!
        have hEPP : ∑ e ∈ P.powersetCard 2, edgeW r a e ≤ P.card / 2 := by
          refine edges_le_half_of_five P (edgeW r a) (by omega) (fun D hD => ?_)
          rcases 𝒜.mp                       hD with ⟨hDP, hD5⟩
          have h1 := hd5 D (𝒜.mpr                       ⟨𝒩                   hDP (𝒬                    _ _), hD5⟩)
          have h2 : 5 ≤ ∑ x ∈ D, c1 r x a := by
            calc 5 = ∑ _x ∈ D, 1 := by simp [hD5]
              _ ≤ ∑ x ∈ D, c1 r x a := 𝒱                 (fun x hx => (𝒞.mp                 (hDP hx)).2)
          omega
        have hEZP : ∑ z ∈ Z, ∑ u ∈ P, edgeW r a {z, u} ≤ 3 * Z.card := by
          refine cross_edges_le Z P (edgeW r a) 3 hdisj (by omega) (by omega) (fun z hz Q hQ => ?_)
          rcases 𝒜.mp                       hQ with ⟨hQP, hQ4⟩
          have hzQ : z ∉ Q := fun h => 𝒪.mp                    hdisj hz (hQP h)
          let D := insert z Q
          have hD5 : D.card = 5 := by rw [𝓗                            hzQ, hQ4]
          have hDU : D ⊆ U := 𝒷                    (𝒬                    _ _ hz)
            (𝒩                   hQP (𝒬                    _ _))
          have h1 := hd5 D (𝒜.mpr                       ⟨hDU, hD5⟩)
          have h2 : 4 ≤ ∑ x ∈ D, c1 r x a := by
            calc 4 = ∑ _u ∈ Q, 1 := by simp [hQ4]
              _ ≤ ∑ u ∈ Q, c1 r u a := 𝒱                 (fun u hu => (𝒞.mp                 (hQP hu)).2)
              _ ≤ ∑ x ∈ D, c1 r x a := 𝒲                           (𝔫                    z Q)
          have h3 : ∑ u ∈ Q, edgeW r a {z, u} ≤ ∑ e ∈ D.powersetCard 2, edgeW r a e := by
            have hinj : Set.InjOn (fun u => ({z, u} : Finset (Fin 32))) Q := by
              intro u1 hu1 u2 hu2 heq
              dsimp only at heq
              have hne1 : u1 ≠ z := fun h => hzQ (h ▸ hu1)
              have hmem : u1 ∈ ({z, u2} : Finset (Fin 32)) := by rw [← heq]; simp
              simpa [hne1] using hmem
            rw [← 𝔄                hinj]
            refine 𝒲                           (fun e he => ?_)
            rcases 𝓊.mp                he with ⟨u, huQ, rfl⟩
            have hne : z ≠ u := fun h => hzQ (h ▸ huQ)
            exact 𝒜.mpr                       ⟨𝒷                    (𝓇                      z Q)
              (𝒳.mpr                           (𝓠                        huQ)), 𝒻                hne⟩
          omega
        have hEZZ : (32 - Z.card) * (32 + ∑ e ∈ Z.powersetCard 2, edgeW r a e) ≤ 1024 + 2 * (31 - Z.card) := by
          have haZ : a ∉ Z := fun h => (𝓰                   a 𝒥          ) (𝒬                    _ _ h)
          have h := hMmax a Z haZ (by omega)
          have hZ0 : ∑ x ∈ Z, c1 r x a = 0 := 𝓉                  (fun x hx => (𝒞.mp                 hx).2)
          rw [hc0, hZ0, add_zero] at h
          have : 32 - Z.card - 1 = 31 - Z.card := by omega
          rw [this] at h
          exact h
        -- Now interval_cases on Z.card <= 15!
        interval_cases hZk : Z.card <;> omega
    · -- Case c0 = 33: if W <= 16, d=16 kills it; if W >= 17, split U into Z (c1=0) and P (c1=1)
      by_cases hW16 : Wsum r a ≤ 16
      · omega
      · push Not at hW16
        let Z := U.filter (fun x => c1 r x a = 0)
        let P := U.filter (fun x => c1 r x a = 1)
        have hc1_le1 : ∀ x ∈ U, c1 r x a ≤ 1 := fun x hx => by have := hc1_range x hx; omega
        have hdisj : Disjoint Z P := by rw [𝓏                     ]; intro x _ h0 h1; omega
        have hunion : Z ∪ P = U := by
          ext x; simp only [Z, P, 𝒸               , 𝒞                ]; constructor
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          · intro hx; have hle1 := hc1_le1 x hx
            by_cases h0 : c1 r x a = 0
            · left; exact ⟨hx, h0⟩
            · right; exact ⟨hx, by omega⟩
        have hZP_card : Z.card + P.card = 31 := by
          rw [← 𝒰                             hdisj, hunion, hUcard]
        have hW_eq_P : Wsum r a = P.card := by
          rw [hW_U, ← hunion, 𝓣                hdisj]
          have hZ0 : ∑ x ∈ Z, c1 r x a = 0 := 𝓉                  (fun x hx => (𝒞.mp                 hx).2)
          have hP1 : ∑ x ∈ P, c1 r x a = P.card := by
            rw [𝒢                rfl (fun x hx => (𝒞.mp                 hx).2),
              𝒯               , smul_eq_mul, mul_one]
          omega
        have hP17 : 17 ≤ P.card := by omega
        have hZ14 : Z.card ≤ 14 := by omega
        have hE_split : Esum r a =
            (∑ e ∈ Z.powersetCard 2, edgeW r a e) +
            (∑ z ∈ Z, ∑ u ∈ P, edgeW r a {z, u}) +
            (∑ e ∈ P.powersetCard 2, edgeW r a e) := by
          rw [hE_U]
          let EZZ := Z.powersetCard 2
          let EPP := P.powersetCard 2
          let EZP := (Z ×ˢ P).image (fun p => ({p.1, p.2} : Finset (Fin 32)))
          have hd1 : Disjoint EZZ EPP := by
            rw [𝒪                   ]; intro e he1 he2
            rcases 𝓪.mp               (by rw [(𝒜.mp                       he1).2]; decide) with ⟨x, hxe⟩
            exact 𝒪.mp                    hdisj ((𝒜.mp                       he1).1 hxe)
              ((𝒜.mp                       he2).1 hxe)
          have hd2 : Disjoint (EZZ ∪ EPP) EZP := by
            rw [𝒪                   ]; intro e he1 he2
            rcases 𝓊.mp                he2 with ⟨⟨z, u⟩, hzu, rfl⟩
            rcases 𝓛.mp                  hzu with ⟨hz, hu⟩
            rcases 𝒸.mp                he1 with hZ | hP
            · exact 𝒪.mp                    hdisj ((𝒜.mp                       hZ).1 (by simp)) hu
            · exact 𝒪.mp                    hdisj hz ((𝒜.mp                       hP).1 (by simp))
          have hall : U.powersetCard 2 = (EZZ ∪ EPP) ∪ EZP := by
            ext e; simp only [EZZ, EPP, EZP, 𝒸               , 𝒜                      , 𝓊               ,
              𝓛                 ]
            constructor
            · rintro ⟨heU, he2⟩
              rcases 𝔴.mp                  he2 with ⟨x, y, hxy, rfl⟩
              have hxU : x ∈ Z ∪ P := by rw [hunion]; exact heU (by simp)
              have hyU : y ∈ Z ∪ P := by rw [hunion]; exact heU (by simp)
              rcases 𝒸.mp                hxU with hxZ | hxP <;>
              rcases 𝒸.mp                hyU with hyZ | hyP
              · left; left; exact ⟨𝒷                    hxZ (𝒳.mpr                           hyZ), 𝒻                hxy⟩
              · right; exact ⟨(x, y), ⟨hxZ, hyP⟩, rfl⟩
              · right; exact ⟨(y, x), ⟨hyZ, hxP⟩, 𝔾                y x⟩
              · left; right; exact ⟨𝒷                    hxP (𝒳.mpr                           hyP), 𝒻                hxy⟩
            · rintro ((⟨hsub, h2⟩ | ⟨hsub, h2⟩) | ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩)
              · exact ⟨𝒩                   hsub (𝒬                    _ _), h2⟩
              · exact ⟨𝒩                   hsub (𝒬                    _ _), h2⟩
              · have hne : z ≠ u := fun h => by subst h; exact 𝒪.mp                    hdisj hz hu
                exact ⟨𝒷                    (𝒬                    _ _ hz)
                  (𝒳.mpr                           (𝒬                    _ _ hu)), 𝒻                hne⟩
          have hEZP_sum : ∑ e ∈ EZP, edgeW r a e = ∑ z ∈ Z, ∑ u ∈ P, edgeW r a {z, u} := by
            rw [← 𝔬                  ]
            unfold EZP
            rw [𝔄               ]
            rintro ⟨z1, u1⟩ h1 ⟨z2, u2⟩ h2 heq
            rcases 𝓛.mp                  h1 with ⟨hz1, hu1⟩
            rcases 𝓛.mp                  h2 with ⟨hz2, hu2⟩
            dsimp only at heq hz1 hu1 hz2 hu2
            have hz1_in : z1 ∈ ({z2, u2} : Finset (Fin 32)) := by rw [← heq]; simp
            have hz_eq : z1 = z2 := by
              rcases 𝓅.mp                 hz1_in with h | h
              · exact h
              · exfalso; exact 𝒪.mp                    hdisj hz1 (by rw [𝓂.mp                    h]; exact hu2)
            have hu1_in : u1 ∈ ({z2, u2} : Finset (Fin 32)) := by rw [← heq]; simp
            have hu_eq : u1 = u2 := by
              rcases 𝓅.mp                 hu1_in with h | h
              · exfalso; exact 𝒪.mp                    hdisj (by rw [h]; exact hz2) hu1
              · exact 𝓂.mp                    h
            exact Prod.ext hz_eq hu_eq
          rw [hall, 𝓣                hd2, 𝓣                hd1, hEZP_sum]
          ring
        have hEPP : ∑ e ∈ P.powersetCard 2, edgeW r a e ≤ 1 := by
          refine edges_le_one_of_five P (edgeW r a) (by omega) (fun D hD => ?_)
          rcases 𝒜.mp                       hD with ⟨hDP, hD5⟩
          have h1 := hd5 D (𝒜.mpr                       ⟨𝒩                   hDP (𝒬                    _ _), hD5⟩)
          have h2 : ∑ x ∈ D, c1 r x a = 5 := by
            rw [𝒢                rfl (fun x hx => (𝒞.mp                 (hDP hx)).2),
              𝒯               , smul_eq_mul, mul_one, hD5]
          omega
        have hEZP : ∑ z ∈ Z, ∑ u ∈ P, edgeW r a {z, u} ≤ 2 * Z.card := by
          refine cross_edges_le Z P (edgeW r a) 2 hdisj (by omega) (by omega) (fun z hz Q hQ => ?_)
          rcases 𝒜.mp                       hQ with ⟨hQP, hQ4⟩
          have hzQ : z ∉ Q := fun h => 𝒪.mp                    hdisj hz (hQP h)
          let D := insert z Q
          have hD5 : D.card = 5 := by rw [𝓗                            hzQ, hQ4]
          have hDU : D ⊆ U := 𝒷                    (𝒬                    _ _ hz)
            (𝒩                   hQP (𝒬                    _ _))
          have h1 := hd5 D (𝒜.mpr                       ⟨hDU, hD5⟩)
          have h2 : 4 ≤ ∑ x ∈ D, c1 r x a := by
            calc 4 = ∑ _u ∈ Q, 1 := by simp [hQ4]
              _ = ∑ u ∈ Q, c1 r u a := 𝒢                rfl (fun u hu => (𝒞.mp                 (hQP hu)).2.symm)
              _ ≤ ∑ x ∈ D, c1 r x a := 𝒲                           (𝔫                    z Q)
          have h3 : ∑ u ∈ Q, edgeW r a {z, u} ≤ ∑ e ∈ D.powersetCard 2, edgeW r a e := by
            have hinj : Set.InjOn (fun u => ({z, u} : Finset (Fin 32))) Q := by
              intro u1 hu1 u2 hu2 heq
              dsimp only at heq
              have hne1 : u1 ≠ z := fun h => hzQ (h ▸ hu1)
              have hmem : u1 ∈ ({z, u2} : Finset (Fin 32)) := by rw [← heq]; simp
              simpa [hne1] using hmem
            rw [← 𝔄                hinj]
            refine 𝒲                           (fun e he => ?_)
            rcases 𝓊.mp                he with ⟨u, huQ, rfl⟩
            have hne : z ≠ u := fun h => hzQ (h ▸ huQ)
            exact 𝒜.mpr                       ⟨𝒷                    (𝓇                      z Q)
              (𝒳.mpr                           (𝓠                        huQ)), 𝒻                hne⟩
          omega
        have hEZZ : (32 - Z.card) * (33 + ∑ e ∈ Z.powersetCard 2, edgeW r a e) ≤ 1024 + 2 * (31 - Z.card) := by
          have haZ : a ∉ Z := fun h => (𝓰                   a 𝒥          ) (𝒬                    _ _ h)
          have h := hMmax a Z haZ (by omega)
          have hZ0 : ∑ x ∈ Z, c1 r x a = 0 := 𝓉                  (fun x hx => (𝒞.mp                 hx).2)
          rw [hc0, hZ0, add_zero] at h
          have : 32 - Z.card - 1 = 31 - Z.card := by omega
          rw [this] at h
          exact h
        interval_cases hZk : Z.card <;> omega
  -- Sum hper_a over all 32 buckets a : Fin 32 to get contradiction!
  have hsum_lt : ∑ a : Fin 32, 8 * (12 * c0 r a + 5 * Wsum r a + Esum r a) <
      ∑ _a : Fin 32, 4608 :=
    𝕜                             𝕕                    (fun a _ => hper_a a)
  have hsum_eq : ∑ a : Fin 32, 8 * (12 * c0 r a + 5 * Wsum r a + Esum r a) = 32 * 4608 := by
    rw [← 𝒿             , 𝓁                     , 𝓁                     ,
      ← 𝒿             , ← 𝒿             , sum_c0_eq, sum_Wsum_eq, sum_Esum_eq]
    norm_num
  simp only [𝒯               , 𝒹               , 𝒾               , smul_eq_mul] at hsum_lt
  omega

end OMA.P_mo_110769

theorem OMA.solution : type_of% @OMA.S_mo_110769.main := by
  refine ⟨OMA.P_mo_110769.part1, fun r => ⟨OMA.P_mo_110769.part2a r, OMA.P_mo_110769.part2b r⟩,
    OMA.P_mo_110769.part3, OMA.P_mo_110769.part4, OMA.P_mo_110769.part5⟩
