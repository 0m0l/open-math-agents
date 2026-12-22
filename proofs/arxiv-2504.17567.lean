import OMAStatements.S_arxiv_2504_17567
open Finset renaming mem_filter → 𝒜,nonempty_iff_ne_empty → 𝒦,mem_powerset → 𝒪,card_pos → 𝒱,sum_congr → 𝒳,mem_image → 𝒴,card_le_card → 𝒶,mem_erase → 𝒹,mem_powersetCard → 𝒽,card_eq_one → 𝒾,mem_singleton → 𝒿,disjoint_left → 𝓀,card_erase_of_mem → 𝓂,univ → 𝓇,mem_image_of_mem → 𝓊,sum_insert → 𝓏,sum_image → 𝓑,subset_univ → 𝓔,card_empty → 𝓚,sum_union → 𝓢,sum_eq_zero → 𝓨,mem_coe → 𝓪,sum_attach → 𝓫,mem_insert → 𝓬,mem_union → 𝓯,mem_sdiff → 𝓰,eq_of_subset_of_card_le → 𝓱,card_image_le → 𝓲,finite_toSet → 𝓵,range → 𝓶,card_sdiff_of_subset → 𝓷,sum_sub_distrib → 𝓼,sum_add_distrib → 𝓽,mem_univ → 𝓿,mul_sum → 𝔂,card_le_univ → 𝔅,sum_powerset_neg_one_pow_card → 𝔇,sum_biUnion → 𝔉,mem_biUnion → 𝔊,sum_ite_eq → 𝔎,card_sdiff_add_card_inter → 𝔏,sum_const → 𝔐,mem_range → 𝔑,Icc → 𝔖,inter_subset_right → 𝔘,card_powersetCard → 𝔙,sum_neg_distrib → 𝔛,one_lt_card_iff → 𝔜,sum_range_succ → 𝔞,card_singleton → 𝔟,sum_singleton → 𝔢,mem_product → 𝔤,card_le_two → 𝔥,card_univ → 𝔨,card_pair → 𝔩,ext_iff → 𝔮,sum_pow_mul_eq_add_pow → 𝕓,sum_mul → 𝕔,sum_ite_eq' → 𝕕,sum_filter_add_sum_filter_not → 𝕖,sum_erase_eq_sub → 𝕗,ssubset_iff_subset_ne → 𝕘,notMem_empty → 𝕙,mem_Icc → 𝕚,insert_subset_iff → 𝕛,image_subset_image → 𝕜,image_subset_iff → 𝕝,image_nonempty → 𝕞,filter_singleton → 𝕟,filter_insert → 𝕠,filter_eq_empty_iff → 𝕡,erase_subset → 𝕢,empty_subset → 𝕣,coe_injective → 𝕤,coe_empty → 𝕥,card_lt_card → 𝕦,card_image_of_injOn → 𝕧,card_eq_zero → 𝕨
open Finset.Nonempty renaming image → 𝓆
open Function renaming onFun → 𝔓
open List renaming getD_eq_default → 𝓴,getD_eq_getElem?_getD → 𝕩
open Nat renaming strong_induction_on → 𝓓,choose → 𝓣,cast_one → 𝔣,lt_of_not_ge → 𝔰,cast_ofNat → 𝔲,sub_zero → 𝔴,zero_le → 𝔶
open Polynomial renaming X → 𝒞,C → 𝒥,coeff_add → 𝒻,finsetSum_coeff → 𝓅,coeff_X_pow → 𝓌,coeff_C_mul → 𝓍,coeff_sub → 𝓻,derivative_X_sub_C → 𝔍,derivative_mul → 𝔒,C_mul → 𝔡,natDegree_le_iff_coeff_eq_zero → 𝔸,natDegree_eq_of_le_of_coeff_ne_zero → 𝔹,eval_sub → 𝔾,eval_ofNat → 𝕀,eval_mul → 𝕁,eval_add → 𝕂,eval_X → 𝕃,eval_C → 𝕄,derivative_add → 𝕆,coeff_one → 𝕊,coeff_mul → 𝕌,X_ne_zero → 𝕍
open Set renaming insert_sdiff_self_of_notMem → 𝒢,mem_insert → 𝒩,subset_insert → 𝒬,sdiff_singleton_eq_self → 𝒯,insert_subset → 𝒰,mem_insert_iff → 𝒲,ssubset_iff_subset_ne → 𝒵,mem_insert_of_mem → 𝒷,ncard_coe_finset → 𝒸,sdiff_subset → 𝓁,mem_singleton_iff → 𝓃,nonempty_iff_ne_empty → 𝓈,toFinite → 𝓉,nonempty_of_ncard_ne_zero → 𝓋,ncard_eq_toFinset_card → 𝓎,ncard_sdiff_singleton_of_mem → 𝓐,univ → 𝓒,ext_iff → 𝓖,ncard_lt_ncard → 𝓗,subset_univ → 𝓙,sdiff_subset_sdiff_right → 𝓛,mem_union → 𝓜,encard_singleton → 𝓥,ncard_insert_of_notMem → 𝓦,insert_sdiff_of_notMem → 𝓧,ncard_le_ncard → 𝓩,disjoint_left → 𝓭,subset_union_right → 𝓮,mem_sdiff → 𝓳,eq_of_subset_of_ncard_le → 𝓸,sdiff_subset_sdiff_left → 𝓹,encard_insert_of_notMem → 𝓺,union_subset → 𝓾,ncard_sdiff → 𝔀,encard_pair → 𝔁,subset_union_left → 𝔃,exists_of_ssubset → 𝔄,insert_eq_of_mem → 𝔈,finite_univ → 𝔗,insert_sdiff_singleton → 𝔚,injOn_singleton → 𝔧,ssubset_insert → 𝔪,ncard_union_eq → 𝔫,ncard_eq_zero → 𝔬,mem_compl_iff → 𝔭,empty_subset → 𝔯,union_empty → 𝔱,ncard_pos → 𝔳,InjOn → 𝔷
open Set.Finite renaming mem_toFinset → 𝔔
open Set.Subset renaming rfl → 𝓘,antisymm → 𝓠


open OMA.S_arxiv_2504_17567
open scoped Classical

namespace DisproofArxiv2504

-- =========================================================================
-- Part 1: Laguerre-Turan inequality for real-rooted polynomials
-- =========================================================================

private noncomputable def ltDisc (p : Polynomial ℝ) (t : ℝ) : ℝ :=
  (p.derivative.eval t) ^ 2 - p.eval t * p.derivative.derivative.eval t

private lemma ltDisc_C (a t : ℝ) : ltDisc (𝒥            a) t = 0 := by
  simp [ltDisc]

private lemma ltDisc_X_sub_C_mul (r : ℝ) (g : Polynomial ℝ) (t : ℝ) :
    ltDisc ((𝒞            - 𝒥            r) * g) t =
      (g.eval t) ^ 2 + (t - r) ^ 2 * ltDisc g t := by
  unfold ltDisc
  have h1 : ((𝒞            - 𝒥            r) * g).derivative =
      g + (𝒞            - 𝒥            r) * g.derivative := by
    rw [𝔒                        , 𝔍                            , one_mul]
  have h2 : ((𝒞            - 𝒥            r) * g).derivative.derivative =
      2 * g.derivative + (𝒞            - 𝒥            r) * g.derivative.derivative := by
    rw [h1, 𝕆                        , 𝔒                        ,
      𝔍                            , one_mul]
    ring
  rw [h2, h1]
  simp only [𝕂                  , 𝕁                  , 𝔾                  ,
    𝕃                , 𝕄                , 𝕀                    ]
  ring

private lemma laguerre_turan_multiset (s : Multiset ℝ) (t : ℝ) :
    ∀ a : ℝ, 0 ≤ ltDisc (𝒥            a * (s.map (fun r => 𝒞            - 𝒥            r)).prod) t := by
  induction s using Multiset.induction_on with
  | empty =>
    intro a
    simp [ltDisc_C]
  | cons r s ih =>
    intro a
    have heq : 𝒥            a * ((r ::ₘ s).map (fun x => 𝒞            - 𝒥            x)).prod =
        (𝒞            - 𝒥            r) *
          (𝒥            a * (s.map (fun x => 𝒞            - 𝒥            x)).prod) := by
      simp only [Multiset.map_cons, Multiset.prod_cons]
      ring
    rw [heq, ltDisc_X_sub_C_mul]
    have hih := ih a
    positivity

private lemma laguerre_turan (f : Polynomial ℝ) (hf : f.Splits) (t : ℝ) :
    0 ≤ (f.derivative.eval t) ^ 2 - f.eval t * f.derivative.derivative.eval t := by
  have heq := hf.eq_prod_roots
  change 0 ≤ ltDisc f t
  rw [heq]
  exact laguerre_turan_multiset f.roots t f.leadingCoeff

-- =========================================================================
-- Part 2: General properties of flats, revPoly, truncHalf, RPoly, invKL
-- =========================================================================

private lemma encard_eq_coe_ncard {α : Type*} {s : Set α} (hs : s.Finite) :
    s.encard = (s.ncard : ℕ∞) := by
  rw [hs.encard_eq_coe_toFinset_card, 𝓎                          s hs]

private lemma coeff_X_pow_mul_eq {R : Type*} [Semiring R] (n : ℕ) (p : Polynomial R) (i : ℕ) :
    (𝒞            ^ n * p).coeff i = if n ≤ i then p.coeff (i - n) else 0 := by
  rw [𝕌                   , Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [𝓌                     , ite_mul, one_mul, zero_mul, 𝕕                 , 𝔑               ]
  split_ifs with h1 h2
  · rfl
  · omega
  · omega
  · rfl

private lemma mem_flats_iff {α : Type*} {M : Matroid α} (hfin : M.Finite) (F : Set α) :
    F ∈ flats M ↔ M.IsFlat F := by
  simp only [flats, hfin, ↓reduceDIte, 𝒜                , 𝒴               ,
    𝒪                  ]
  constructor
  · rintro ⟨_, hF⟩; exact hF
  · intro hF
    have hFfin : F.Finite := hfin.ground_finite.subset hF.subset_ground
    refine ⟨⟨hFfin.toFinset, ?_, by simp⟩, hF⟩
    intro x hx
    simp only [𝔔                      ] at hx ⊢
    exact hF.subset_ground hx

private lemma coeff_revPoly (d : ℕ) (p : Polynomial ℤ) (i : ℕ) :
    (revPoly d p).coeff i = if i ≤ d then p.coeff (d - i) else 0 := by
  unfold revPoly
  simp only [𝓅                         , 𝓍                     , 𝓌                     ,
    mul_ite, mul_one, mul_zero]
  by_cases hi : i ≤ d
  · simp [hi, Nat.lt_succ_of_le hi]
  · simp [hi, show ¬ i < d + 1 by omega]

private lemma coeff_truncHalf (d : ℕ) (p : Polynomial ℤ) (i : ℕ) :
    (truncHalf d p).coeff i = if 2 * i < d then p.coeff i else 0 := by
  unfold truncHalf
  simp only [𝓅                         , 𝓍                     , 𝓌                     ,
    mul_ite, mul_one, mul_zero]
  by_cases hi : 2 * i < d
  · have hid : i < d := by omega
    simp [hi, hid]
  · simp [hi]

private noncomputable def RPoly {α : Type*} (M : Matroid α) : Polynomial ℤ :=
  ∑ F ∈ ((flats M).filter (fun F => F ≠ M.E)).attach,
    𝒥            ((-1 : ℤ) ^ (rk M - flatRk M F.1) * mobius M F.1 M.E) *
      𝒞            ^ (rk M - flatRk M F.1) * invKL (M.restrict F.1)

private lemma RPoly_eq_sum {α : Type*} (M : Matroid α) :
    RPoly M = ∑ F ∈ (flats M).filter (fun F => F ≠ M.E),
      𝒥            ((-1 : ℤ) ^ (rk M - flatRk M F) * mobius M F M.E) *
        𝒞            ^ (rk M - flatRk M F) * invKL (M.restrict F) := by
  unfold RPoly
  exact 𝓫                 _ (fun F =>
    𝒥            ((-1 : ℤ) ^ (rk M - flatRk M F) * mobius M F M.E) *
      𝒞            ^ (rk M - flatRk M F) * invKL (M.restrict F))

private lemma invKL_of_rk_zero {α : Type*} {M : Matroid α} (hfin : M.Finite) (hrk : rk M = 0) :
    invKL M = 1 := by
  rw [invKL]
  simp [hfin, hrk]

private lemma invKL_eq_truncHalf {α : Type*} {M : Matroid α} (hfin : M.Finite) (hrk : 0 < rk M) :
    invKL M = truncHalf (rk M) (revPoly (rk M) (RPoly M) - RPoly M) := by
  rw [invKL]
  simp [hfin, hrk.ne', RPoly]

private lemma invKL_coeff_ge {α : Type*} {M : Matroid α} (hfin : M.Finite)
    {i : ℕ} (hi : rk M ≤ 2 * i) (h0 : 0 < i) : (invKL M).coeff i = 0 := by
  rcases Nat.eq_zero_or_pos (rk M) with h | h
  · rw [invKL_of_rk_zero hfin h, 𝕊                   , if_neg h0.ne']
  · rw [invKL_eq_truncHalf hfin h, coeff_truncHalf, if_neg (by omega)]

private lemma flatRk_le_rk {α : Type*} {M : Matroid α} (hfin : M.Finite) {F : Set α}
    (_hF : F ⊆ M.E) : flatRk M F ≤ rk M := by
  have : M.Finite := hfin
  unfold flatRk rk
  have hle : M.eRk F ≤ M.eRank := M.eRk_le_eRank F
  have htop : M.eRank ≠ ⊤ := M.eRank_ne_top_iff.mpr inferInstance
  exact ENat.toNat_le_of_le_natCast (by simpa [ENat.natCast_toNat htop] using hle)

private lemma rk_restrict_eq {α : Type*} (M : Matroid α) (F : Set α) :
    rk (M.restrict F) = flatRk M F := by
  unfold rk flatRk
  rw [Matroid.eRank_restrict]

private lemma eRank_eq_coe_rk {α : Type*} {M : Matroid α} (hfin : M.Finite) :
    M.eRank = (rk M : ℕ∞) := by
  have : M.Finite := hfin
  unfold rk
  exact (ENat.natCast_toNat (M.eRank_ne_top_iff.mpr inferInstance)).symm

private lemma eRk_eq_coe_flatRk {α : Type*} {M : Matroid α} (hfin : M.Finite) {F : Set α} :
    M.eRk F = (flatRk M F : ℕ∞) := by
  have : M.Finite := hfin
  unfold flatRk
  have htop : M.eRk F ≠ ⊤ := (Matroid.RankFinite.isRkFinite F).eRk_lt_top.ne
  exact (ENat.natCast_toNat htop).symm

private lemma RPoly_coeff_gt {α : Type*} {M : Matroid α} (hfin : M.Finite) :
    ∀ i : ℕ, rk M < i → (RPoly M).coeff i = 0 := by
  intro i hi
  rw [RPoly_eq_sum, 𝓅                         ]
  refine 𝓨                  fun F hF => ?_
  have hmem := 𝒜.mp                 hF
  have hflat : M.IsFlat F := (mem_flats_iff hfin F).mp hmem.1
  have hFfin : (M.restrict F).Finite := ⟨hfin.ground_finite.subset hflat.subset_ground⟩
  have hle : flatRk M F ≤ rk M := flatRk_le_rk hfin hflat.subset_ground
  rw [mul_assoc, 𝓍                     , coeff_X_pow_mul_eq]
  split_ifs with hij
  · rw [invKL_coeff_ge hFfin (by rw [rk_restrict_eq]; omega) (by omega), mul_zero]
  · simp

private lemma invKL_unique {α : Type*} {M : Matroid α} (hfin : M.Finite) (hrk : 0 < rk M)
    (q : Polynomial ℤ)
    (hq_deg : ∀ i, rk M ≤ 2 * i → q.coeff i = 0)
    (hq_pal : ∀ i ≤ rk M, (q + RPoly M).coeff i = (q + RPoly M).coeff (rk M - i)) :
    invKL M = q := by
  ext i
  by_cases hi : 2 * i < rk M
  · rw [invKL_eq_truncHalf hfin hrk, coeff_truncHalf, if_pos hi,
      𝓻                   , coeff_revPoly, if_pos (by omega)]
    have hpal := hq_pal i (by omega)
    simp only [𝒻                   ] at hpal
    have hq_opp : q.coeff (rk M - i) = 0 := hq_deg (rk M - i) (by omega)
    rw [hq_opp, zero_add] at hpal
    omega
  · rw [invKL_eq_truncHalf hfin hrk, coeff_truncHalf, if_neg hi, hq_deg i (by omega)]

private lemma invKL_palindromic {α : Type*} {M : Matroid α} (hfin : M.Finite) :
    ∀ i ≤ rk M, (invKL M + RPoly M).coeff i = (invKL M + RPoly M).coeff (rk M - i) := by
  intro i hi
  rcases lt_trichotomy (2 * i) (rk M) with h1 | h1 | h1
  · rw [𝒻                   , 𝒻                   , invKL_coeff_ge (i := rk M - i) hfin (by omega)
      (by omega), zero_add, invKL_eq_truncHalf hfin (by omega), coeff_truncHalf, if_pos h1,
      𝓻                   , coeff_revPoly, if_pos hi]
    omega
  · rw [show rk M - i = i by omega]
  · rw [𝒻                   , 𝒻                   , invKL_coeff_ge hfin h1.le (by omega), zero_add,
      invKL_eq_truncHalf hfin (by omega), coeff_truncHalf, if_pos (by omega : 2 * (rk M - i) < rk M),
      𝓻                   , coeff_revPoly, if_pos (by omega), show rk M - (rk M - i) = i by omega]
    omega

private lemma isFlat_iff_eRk_lt {α : Type*} {M : Matroid α} (hfin : M.Finite) {F : Set α} :
    M.IsFlat F ↔ F ⊆ M.E ∧ ∀ e ∈ M.E \ F, M.eRk F < M.eRk (insert e F) := by
  have : M.Finite := hfin
  constructor
  · intro hF
    refine ⟨hF.subset_ground, fun e he => ?_⟩
    have hecl : e ∈ M.E \ M.closure F := by rwa [hF.closure]
    rw [Matroid.eRk_insert_eq_add_one hecl, eRk_eq_coe_flatRk hfin]
    norm_cast
    omega
  · rintro ⟨hFE, hgt⟩
    rw [Matroid.isFlat_iff_closure_eq]
    refine subset_antisymm ?_ (M.subset_closure F)
    intro e he
    by_contra heF
    have heE : e ∈ M.E \ F := ⟨M.closure_subset_ground F he, heF⟩
    have hlt := hgt e heE
    have heq : M.eRk (insert e F) = M.eRk F := by
      rw [← M.eRk_closure_eq (insert e F), Matroid.closure_insert_eq_of_mem_closure he,
        M.eRk_closure_eq]
    rw [heq] at hlt
    exact lt_irrefl _ hlt

private lemma isFlat_iff_flatRk_lt {α : Type*} {M : Matroid α} (hfin : M.Finite) {F : Set α} :
    M.IsFlat F ↔ F ⊆ M.E ∧ ∀ e ∈ M.E \ F, flatRk M F < flatRk M (insert e F) := by
  rw [isFlat_iff_eRk_lt hfin]
  constructor
  · rintro ⟨hFE, h⟩
    refine ⟨hFE, fun e he => ?_⟩
    have h1 := h e he
    rw [eRk_eq_coe_flatRk hfin, eRk_eq_coe_flatRk hfin] at h1
    exact ENat.natCast_lt_natCast.mp h1
  · rintro ⟨hFE, h⟩
    refine ⟨hFE, fun e he => ?_⟩
    have h1 := h e he
    rw [eRk_eq_coe_flatRk hfin, eRk_eq_coe_flatRk hfin]
    exact ENat.natCast_lt_natCast.mpr h1

-- =========================================================================
-- Part 3: Combinatorial sum identities, freeOn, addColoop, circuitOn
-- =========================================================================

open Finset in
private lemma sumK {α ι R : Type*} [DecidableEq α] [CommRing R] (x : R) (s : Finset α)
    (E : Finset ι) (f : ι → Finset α) :
    ∑ t ∈ s.powerset, x ^ t.card * ((E.filter fun i => f i ⊆ t).card : R) =
      ∑ i ∈ E, if f i ⊆ s then x ^ (f i).card * (1 + x) ^ (s.card - (f i).card) else 0 := by
  simp_rw [card_filter, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with h
  · have := prod_add (fun _ => x) (fun j => if j ∉ f i then (1:R) else 0) s
    rw [← prod_sdiff h, prod_congr rfl fun j hj => congrArg (x + ·) (if_pos (mem_sdiff.1 hj).2),
      prod_congr rfl fun j hj => congrArg (x + ·) (if_neg (not_not.2 hj))] at this
    simp only [prod_const, prod_boole, add_zero] at this
    rw [← card_sdiff_of_subset h, mul_comm, add_comm 1, this]
    refine sum_congr rfl fun t ht => ?_
    simp only [Nat.cast_ite, 𝔣           , Nat.cast_zero]
    exact congrArg _ (if_congr ⟨fun H j hj hjB => (mem_sdiff.1 hj).2 (H hjB), fun H j hj =>
      by_contra fun hjt => H j (mem_sdiff.2 ⟨h hj, hjt⟩) hj⟩ rfl rfl)
  · exact sum_eq_zero fun t ht => by simp [show ¬f i ⊆ t from fun h' => h (h'.trans (mem_powerset.1 ht))]

open Finset in
private lemma sum_card {α R : Type*} [DecidableEq α] [CommRing R] (x : R) (s : Finset α) :
    ∑ t ∈ s.powerset, x ^ t.card * (t.card : R) = s.card * x * (1 + x) ^ (s.card - 1) := by
  have := sumK x s s singleton
  simp at this
  rw [mul_assoc, ← this]
  exact sum_congr rfl fun t ht => by rw [filter_mem_eq_inter, inter_eq_right.2 (mem_powerset.1 ht)]

-- Free matroid formulas

-- Adding a coloop preserves invKL

private noncomputable def addColoopIndep {α : Type*} (N : Matroid α) (e : α) (hN : N.Finite)
    (he : e ∉ N.E) : IndepMatroid α :=
  IndepMatroid.ofFinite (hN.ground_finite.insert e)
    (fun I => I ⊆ insert e N.E ∧ N.Indep (I \ {e}))
    ⟨𝔯                _, by simp⟩
    (fun I J hJ hIJ => ⟨hIJ.trans hJ.1, hJ.2.subset (𝓹                           hIJ)⟩)
    (fun I J hI hJ hlt => by
      by_cases heJ : e ∈ J
      · by_cases heI : e ∈ I
        · have hIfin : I.Finite := (hN.ground_finite.insert e).subset hI.1
          have hJfin : J.Finite := (hN.ground_finite.insert e).subset hJ.1
          have hlt' : (I \ {e}).ncard < (J \ {e}).ncard := by
            rw [𝓐                                heI, 𝓐                                heJ]
            have hIp : 0 < I.ncard := 𝔳             hIfin |>.mpr ⟨e, heI⟩
            omega
          have hlt_enc : (I \ {e}).encard < (J \ {e}).encard := by
            rw [encard_eq_coe_ncard hIfin.sdiff, encard_eq_coe_ncard hJfin.sdiff]
            exact ENat.natCast_lt_natCast.mpr hlt'
          obtain ⟨x, hxJ, hxind⟩ := hI.2.augment hJ.2 hlt_enc
          have hxe : x ≠ e := fun h => by subst h; exact hxJ.1.2 rfl
          refine ⟨x, hxJ.1.1, fun h => hxJ.2 ⟨h, hxe⟩, 𝒰                 (hJ.1 hxJ.1.1) hI.1, ?_⟩
          rw [𝓧                          _ (by simpa using hxe)]
          exact hxind
        · refine ⟨e, heJ, heI, 𝒰                 (𝒩              e N.E) hI.1, ?_⟩
          rw [𝒢                               heI]
          have hI2 := hI.2
          rwa [𝒯                           heI] at hI2
      · have hIfin : I.Finite := (hN.ground_finite.insert e).subset hI.1
        have hJfin : J.Finite := (hN.ground_finite.insert e).subset hJ.1
        have heI_case : (I \ {e}).ncard < (J \ {e}).ncard := by
          rw [𝒯                           heJ]
          exact lt_of_le_of_lt (𝓩                  𝓁                hIfin) hlt
        have hlt_enc : (I \ {e}).encard < (J \ {e}).encard := by
          rw [encard_eq_coe_ncard hIfin.sdiff, encard_eq_coe_ncard hJfin.sdiff]
          exact ENat.natCast_lt_natCast.mpr heI_case
        obtain ⟨x, hxJ, hxind⟩ := hI.2.augment hJ.2 hlt_enc
        have hxe : x ≠ e := fun h => by subst h; exact hxJ.1.2 rfl
        refine ⟨x, hxJ.1.1, fun h => hxJ.2 ⟨h, hxe⟩, 𝒰                 (hJ.1 hxJ.1.1) hI.1, ?_⟩
        rw [𝓧                          _ (by simpa using hxe)]
        exact hxind)
    (fun I hI => hI.1)

private noncomputable def addColoop {α : Type*} (N : Matroid α) (e : α) (hN : N.Finite)
    (he : e ∉ N.E) : Matroid α :=
  (addColoopIndep N e hN he).matroid

private lemma addColoop_ground {α : Type*} (N : Matroid α) (e : α) (hN : N.Finite)
    (he : e ∉ N.E) : (addColoop N e hN he).E = insert e N.E := rfl

private lemma addColoop_indep_iff {α : Type*} (N : Matroid α) (e : α) (hN : N.Finite)
    (he : e ∉ N.E) (I : Set α) :
    (addColoop N e hN he).Indep I ↔ I ⊆ insert e N.E ∧ N.Indep (I \ {e}) := by
  simp [addColoop, addColoopIndep]

private lemma addColoop_finite {α : Type*} (N : Matroid α) (e : α) (hN : N.Finite)
    (he : e ∉ N.E) : (addColoop N e hN he).Finite :=
  ⟨hN.ground_finite.insert e⟩

private lemma addColoop_eRk {α : Type*} (N : Matroid α) (e : α) (hN : N.Finite)
    (he : e ∉ N.E) {X : Set α} (hX : X ⊆ insert e N.E) :
    (addColoop N e hN he).eRk X = N.eRk (X \ {e}) + if e ∈ X then 1 else 0 := by
  have : N.Finite := hN
  have hXNe : X \ {e} ⊆ N.E := fun x hx => (𝒲.mp                  (hX hx.1)).resolve_left hx.2
  obtain ⟨I, hI⟩ := N.exists_isBasis (X \ {e})
  let I' := if e ∈ X then insert e I else I
  have hI'_ind : (addColoop N e hN he).Indep I' := by
    rw [addColoop_indep_iff]
    by_cases heX : e ∈ X
    · simp only [I', heX, ↓reduceIte]
      have heI : e ∉ I := fun h => he (hI.indep.subset_ground h)
      rw [𝒢                               heI]
      exact ⟨𝒰                 (𝒩              e N.E)
        (hI.indep.subset_ground.trans (𝒬                 e N.E)), hI.indep⟩
    · simp only [I', heX, ↓reduceIte]
      have heI : e ∉ I := fun h => he (hI.indep.subset_ground h)
      rw [𝒯                           heI]
      exact ⟨hI.indep.subset_ground.trans (𝒬                 e N.E), hI.indep⟩
  have hI'_sub : I' ⊆ X := by
    by_cases heX : e ∈ X
    · simp only [I', heX, ↓reduceIte]
      exact 𝒰                 heX (hI.subset.trans 𝓁               )
    · simp only [I', heX, ↓reduceIte]
      exact hI.subset.trans 𝓁               
  have hI'_bas : (addColoop N e hN he).IsBasis I' X := by
    rw [Matroid.isBasis_iff hX]
    refine ⟨hI'_ind, hI'_sub, fun J hJ hIJ hJX => ?_⟩
    have hJN : N.Indep (J \ {e}) := (addColoop_indep_iff N e hN he J).mp hJ |>.2
    have hJsub : J \ {e} ⊆ X \ {e} := 𝓹                           hJX
    have hIJ' : I ⊆ J \ {e} := by
      intro x hx
      refine ⟨hIJ ?_, fun h => by subst h; exact he (hI.indep.subset_ground hx)⟩
      by_cases heX : e ∈ X
      · simp only [I', heX, ↓reduceIte]; exact 𝒷                     e hx
      · simp only [I', heX, ↓reduceIte]; exact hx
    have heq : I = J \ {e} := hI.eq_of_subset_indep hJN hIJ' hJsub
    ext x
    constructor
    · intro hx; exact hIJ hx
    · intro hx
      by_cases hxe : x = e
      · have heX : e ∈ X := by rw [← hxe]; exact hJX hx
        simp [I', hxe, heX]
      · have hxJ : x ∈ J \ {e} := ⟨hx, hxe⟩
        rw [← heq] at hxJ
        by_cases heX : e ∈ X
        · simp [I', heX, hxJ]
        · simp [I', heX, hxJ]
  rw [← hI'_bas.encard_eq_eRk, ← hI.encard_eq_eRk]
  by_cases heX : e ∈ X
  · have heI : e ∉ I := fun h => he (hI.indep.subset_ground h)
    simp only [I', heX, ↓reduceIte, 𝓺                           heI]
  · simp [I', heX]

private lemma addColoop_rk {α : Type*} (N : Matroid α) (e : α) (hN : N.Finite)
    (he : e ∉ N.E) : rk (addColoop N e hN he) = rk N + 1 := by
  have : N.Finite := hN
  have : (addColoop N e hN he).Finite := addColoop_finite N e hN he
  unfold rk
  rw [Matroid.eRank_def, addColoop_ground, addColoop_eRk N e hN he 𝓘             ,
    𝒢                               he, if_pos (𝒩              e N.E), ← Matroid.eRank_def,
    eRank_eq_coe_rk hN]
  norm_cast

private lemma addColoop_isFlat {α : Type*} (N : Matroid α) (e : α) (hN : N.Finite)
    (he : e ∉ N.E) (F : Set α) :
    (addColoop N e hN he).IsFlat F ↔ F ⊆ insert e N.E ∧ N.IsFlat (F \ {e}) := by
  have hMfin := addColoop_finite N e hN he
  rw [isFlat_iff_eRk_lt hMfin, isFlat_iff_eRk_lt hN, addColoop_ground]
  constructor
  · rintro ⟨hFE, hgt⟩
    refine ⟨hFE, fun x hx => (𝒲.mp                  (hFE hx.1)).resolve_left
      (fun h => hx.2 h), fun x hx => ?_⟩
    have hxins : x ∈ insert e N.E \ F := by
      refine ⟨𝒷                     e hx.1, fun h => hx.2 ⟨h, fun hxe => by subst hxe; exact he hx.1⟩⟩
    have hlt := hgt x hxins
    rw [addColoop_eRk N e hN he (𝒰                 (𝒷                     e hx.1) hFE),
      addColoop_eRk N e hN he hFE] at hlt
    have hxe : x ≠ e := fun h => by subst h; exact he hx.1
    rw [𝓧                          F (by simpa using hxe), 𝒲                 ] at hlt
    simp only [hxe.symm, false_or] at hlt
    by_cases heF : e ∈ F
    · simp only [heF, ↓reduceIte] at hlt
      exact ENat.add_lt_add_iff_right (by simp) |>.mp hlt
    · simp only [heF, ↓reduceIte, add_zero] at hlt
      exact hlt
  · rintro ⟨hFE, _, hgt⟩
    refine ⟨hFE, fun x hx => ?_⟩
    rw [addColoop_eRk N e hN he (𝒰                 hx.1 hFE),
      addColoop_eRk N e hN he hFE]
    by_cases hxe : x = e
    · subst hxe
      rw [𝒢                               hx.2, 𝒯                           hx.2,
        if_pos (𝒩              x F), if_neg hx.2, add_zero]
      have hne_top : N.eRk F ≠ ⊤ := by
        have : N.Finite := hN
        exact (Matroid.RankFinite.isRkFinite _).eRk_lt_top.ne
      rw [← ENat.natCast_toNat hne_top]
      exact ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self _)
    · have hxN : x ∈ N.E \ (F \ {e}) :=
        ⟨(𝒲.mp                  hx.1).resolve_left hxe, fun h => hx.2 h.1⟩
      have hlt := hgt x hxN
      rw [𝓧                          F (by simpa using hxe), 𝒲                 ]
      simp only [Ne.symm hxe, false_or]
      by_cases heF : e ∈ F
      · simp only [heF, ↓reduceIte]
        have : N.Finite := hN
        have htop1 : N.eRk (F \ {e}) ≠ ⊤ := (Matroid.RankFinite.isRkFinite _).eRk_lt_top.ne
        have htop2 : N.eRk (insert x (F \ {e})) ≠ ⊤ := (Matroid.RankFinite.isRkFinite _).eRk_lt_top.ne
        rw [← ENat.natCast_toNat htop1, ← ENat.natCast_toNat htop2] at hlt ⊢
        norm_cast at hlt ⊢
        omega
      · simp only [heF, ↓reduceIte, add_zero]
        exact hlt

private lemma addColoop_restrict_notMem {α : Type*} (N : Matroid α) (e : α) (hN : N.Finite)
    (he : e ∉ N.E) {F : Set α} (hF : F ⊆ N.E) :
    (addColoop N e hN he).restrict F = N.restrict F := by
  apply Matroid.ext_indep
  · rfl
  · intro I hI
    simp only [Matroid.restrict_indep_iff, addColoop_indep_iff]
    have heI : e ∉ I := fun h => he (hF (hI h))
    rw [𝒯                           heI]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.trans (hF.trans (𝒬                 e N.E)), h.1⟩, h.2⟩⟩

private lemma addColoop_restrict_mem {α : Type*} (N : Matroid α) (e : α) (hN : N.Finite)
    (he : e ∉ N.E) {F : Set α} (hFE : F ⊆ insert e N.E) (heF : e ∈ F) :
    (addColoop N e hN he).restrict F =
      addColoop (N.restrict (F \ {e})) e ⟨hN.ground_finite.subset
        (fun _x hx => (𝒲.mp                  (hFE hx.1)).resolve_left hx.2)⟩
        (fun h => h.2 rfl) := by
  apply Matroid.ext_indep
  · rw [Matroid.restrict_ground_eq, addColoop_ground, Matroid.restrict_ground_eq,
      𝔚                         , 𝔈                    heF]
  · intro I _
    simp only [Matroid.restrict_indep_iff, addColoop_indep_iff, Matroid.restrict_ground_eq]
    constructor
    · rintro ⟨⟨_, hI⟩, hIF⟩
      have hsub : I ⊆ insert e (F \ {e}) := fun x hx => by
        by_cases hxe : x = e
        · subst hxe; exact 𝒩              _ _
        · exact 𝒷                     _ ⟨hIF hx, hxe⟩
      exact ⟨hsub, hI, fun x hx => ⟨hIF hx.1, hx.2⟩⟩
    · rintro ⟨hIsub, hI, _⟩
      refine ⟨⟨fun x hx => ?_, hI⟩, fun x hx => ?_⟩
      · rcases 𝒲.mp                  (hIsub hx) with rfl | hx'
        · exact 𝒩              _ _
        · exact hFE hx'.1
      · rcases 𝒲.mp                  (hIsub hx) with rfl | hx'
        · exact heF
        · exact hx'.1

private lemma mobius_addColoop {α : Type*} (N : Matroid α) (e : α) (hN : N.Finite)
    (he : e ∉ N.E) :
    ∀ (n : ℕ) {F : Set α}, (addColoop N e hN he).IsFlat F →
      ((insert e N.E) \ F).ncard = n →
      mobius (addColoop N e hN he) F (insert e N.E) =
        if e ∈ F then mobius N (F \ {e}) N.E else - mobius N F N.E := by
  intro n
  induction n using 𝓓                       with
  | h n ih =>
    intro F hF hcard
    have hMfin := addColoop_finite N e hN he
    have htop_flat : (addColoop N e hN he).IsFlat (insert e N.E) := by
      rw [← addColoop_ground N e hN he]; exact (addColoop N e hN he).ground_isFlat
    have hFN : F ⊆ insert e N.E ∧ N.IsFlat (F \ {e}) := (addColoop_isFlat N e hN he F).mp hF
    by_cases heq : F = insert e N.E
    · subst heq
      rw [mobius]
      simp only [hMfin, hF, 𝓘             , and_self, ↓reduceDIte, ↓reduceIte,
        𝒩             , 𝒢                               he]
      rw [mobius]
      simp [hN, N.ground_isFlat]
    · rw [mobius]
      simp only [hMfin, hF, htop_flat, hFN.1, and_self, ↓reduceDIte, heq, ↓reduceIte]
      rw [𝓫                 _ (fun H => mobius (addColoop N e hN he) H (insert e N.E))]
      have htop_N : N.IsFlat N.E := N.ground_isFlat
      by_cases heF : e ∈ F
      · rw [if_pos heF]
        have hFsub : F \ {e} ≠ N.E := by
          intro heq'
          apply heq
          ext x
          by_cases hxe : x = e
          · subst hxe; simp [heF]
          · have hx := 𝓖.mp           heq' x
            simpa [hxe] using hx
        have hsum_eq : (∑ H ∈ (flats (addColoop N e hN he)).filter
            (fun H => F ⊂ H ∧ H ⊆ insert e N.E),
            mobius (addColoop N e hN he) H (insert e N.E)) =
            ∑ H' ∈ (flats N).filter (fun H' => F \ {e} ⊂ H' ∧ H' ⊆ N.E), mobius N H' N.E := by
          have hbij : ((flats (addColoop N e hN he)).filter (fun H => F ⊂ H ∧ H ⊆ insert e N.E)) =
              ((flats N).filter (fun H' => F \ {e} ⊂ H' ∧ H' ⊆ N.E)).image (insert e) := by
            ext H
            simp only [𝒜                , mem_flats_iff hMfin, mem_flats_iff hN,
              addColoop_isFlat, 𝒴               ]
            constructor
            · rintro ⟨⟨hHE, hHflat⟩, hFH, hHsub⟩
              have heH : e ∈ H := hFH.subset heF
              refine ⟨H \ {e}, ⟨hHflat, ?_, ?_⟩, 𝔚.trans                          (by
                rw [𝔈                    heH]) |> fun _ => by simp [heH]⟩
              · rw [𝒵                        ]
                refine ⟨𝓹                           hFH.subset, ?_⟩
                intro heq'
                apply hFH.ne
                ext x
                by_cases hxe : x = e
                · subst hxe; exact iff_of_true heF heH
                · have hx := 𝓖.mp           heq' x
                  simpa [hxe] using hx
              · exact fun x hx => (𝒲.mp                  (hHsub hx.1)).resolve_left hx.2
            · rintro ⟨H', ⟨hH'flat, hFH', hH'N⟩, rfl⟩
              refine ⟨⟨𝒰                 (𝒩              _ _) (hH'N.trans (𝒬                 _ _)),
                by rw [𝒢                               (fun h => he (hH'N h))]; exact hH'flat⟩, ?_,
                𝒰                 (𝒩              _ _) (hH'N.trans (𝒬                 _ _))⟩
              rw [𝒵                        ]
              refine ⟨fun x hx => by
                by_cases hxe : x = e
                · subst hxe; exact 𝒩              _ _
                · exact 𝒷                     _ (hFH'.subset ⟨hx, hxe⟩), ?_⟩
              intro heq'
              apply hFH'.ne
              rw [heq', 𝒢                               (fun h => he (hH'N h))]
          rw [hbij, 𝓑               ]
          · refine 𝒳                rfl fun H' hH' => ?_
            have hmem := 𝒜.mp                 hH'
            have hH'flat := (mem_flats_iff hN H').mp hmem.1
            have heH' : e ∉ H' := fun h => he (hH'flat.subset_ground h)
            have hHflat : (addColoop N e hN he).IsFlat (insert e H') := by
              rw [addColoop_isFlat]
              refine ⟨𝒰                 (𝒩              _ _)
                (hH'flat.subset_ground.trans (𝒬                 _ _)), ?_⟩
              rwa [𝒢                               heH']
            have hlt : ((insert e N.E) \ insert e H').ncard < n := by
              rw [← hcard]
              refine 𝓗                  ?_ ((hN.ground_finite.insert e).sdiff)
              rw [𝒵                        ]
              refine ⟨𝓛                            ?_, ?_⟩
              · intro x hx
                by_cases hxe : x = e
                · subst hxe; exact 𝒩              _ _
                · exact 𝒷                     _ (hmem.2.1.subset ⟨hx, hxe⟩)
              · intro heq'
                obtain ⟨x, hxH', hxF⟩ := 𝔄                     hmem.2.1
                have hxe : x ≠ e := fun h => by subst h; exact he (hH'flat.subset_ground hxH')
                have hxmem : x ∈ insert e N.E \ F := ⟨𝒷                     _ (hH'flat.subset_ground hxH'), fun h => hxF ⟨h, hxe⟩⟩
                rw [← heq'] at hxmem
                exact hxmem.2 (𝒷                     _ hxH')
            have hrec := ih _ hlt hHflat rfl
            rw [hrec, if_pos (𝒩              _ _), 𝒢                               heH']
          · intro A hA B hB heq'
            have hAflat := (mem_flats_iff hN A).mp (𝒜.mp                 hA).1
            have hBflat := (mem_flats_iff hN B).mp (𝒜.mp                 hB).1
            have heA : e ∉ A := fun h => he (hAflat.subset_ground h)
            have heB : e ∉ B := fun h => he (hBflat.subset_ground h)
            have := congrArg (fun S => S \ {e}) heq'
            simpa [𝒢                               heA, 𝒢                               heB] using this
        rw [hsum_eq]
        conv_rhs => rw [mobius]
        simp [hN, hFN.2, htop_N, hFN.2.subset_ground, hFsub]
        symm
        exact 𝓫                 _ (fun H => mobius N H N.E)
      · rw [if_neg heF]
        have hF_N : F ⊆ N.E := fun x hx => (𝒲.mp                  (hFN.1 hx)).resolve_left
          (fun h => by subst h; exact heF hx)
        have hFN_flat : N.IsFlat F := by
          have := hFN.2
          rwa [𝒯                           heF] at this
        -- Split H into e ∈ H and e ∉ H
        let S_in := (flats (addColoop N e hN he)).filter (fun H => (F ⊂ H ∧ H ⊆ insert e N.E) ∧ e ∈ H)
        let S_out := (flats (addColoop N e hN he)).filter (fun H => (F ⊂ H ∧ H ⊆ insert e N.E) ∧ e ∉ H)
        have hpart : (flats (addColoop N e hN he)).filter (fun H => F ⊂ H ∧ H ⊆ insert e N.E) = S_in ∪ S_out := by
          ext H; simp [S_in, S_out]; tauto
        have hdisj : Disjoint S_in S_out := by
          rw [𝓀                   ]; intro H h1 h2
          exact (𝒜.mp                 h2).2.2 (𝒜.mp                 h1).2.2
        rw [hpart, 𝓢                hdisj]
        have h_out : (∑ H ∈ S_out, mobius (addColoop N e hN he) H (insert e N.E)) =
            ∑ H ∈ (flats N).filter (fun H => F ⊂ H ∧ H ⊆ N.E), - mobius N H N.E := by
          have hS_out : S_out = (flats N).filter (fun H => F ⊂ H ∧ H ⊆ N.E) := by
            ext H
            simp only [S_out, 𝒜                , mem_flats_iff hMfin, mem_flats_iff hN,
              addColoop_isFlat]
            constructor
            · rintro ⟨⟨hHE, hHflat⟩, ⟨hFH, _⟩, heH⟩
              rw [𝒯                           heH] at hHflat
              exact ⟨hHflat, hFH, hHflat.subset_ground⟩
            · rintro ⟨hHflat, hFH, hHN⟩
              have heH : e ∉ H := fun h => he (hHN h)
              refine ⟨⟨hHN.trans (𝒬                 _ _), by rwa [𝒯                           heH]⟩,
                ⟨hFH, hHN.trans (𝒬                 _ _)⟩, heH⟩
          rw [hS_out]
          refine 𝒳                rfl fun H hH => ?_
          have hmem := 𝒜.mp                 hH
          have hHflat := (mem_flats_iff hN H).mp hmem.1
          have heH : e ∉ H := fun h => he (hHflat.subset_ground h)
          have hHMflat : (addColoop N e hN he).IsFlat H := by
            rw [addColoop_isFlat]; exact ⟨hHflat.subset_ground.trans (𝒬                 _ _), by rwa [𝒯                           heH]⟩
          have hlt : ((insert e N.E) \ H).ncard < n := by
            rw [← hcard]
            refine 𝓗                  ?_ ((hN.ground_finite.insert e).sdiff)
            rw [𝒵                        ]
            refine ⟨𝓛                            hmem.2.1.subset, ?_⟩
            intro heq'
            obtain ⟨x, hxH, hxF⟩ := 𝔄                     hmem.2.1
            have hxmem : x ∈ insert e N.E \ F := ⟨𝒷                     _ (hHflat.subset_ground hxH), hxF⟩
            rw [← heq'] at hxmem
            exact hxmem.2 hxH
          have hrec := ih _ hlt hHMflat rfl
          rw [hrec, if_neg heH]
        have h_in : (∑ H ∈ S_in, mobius (addColoop N e hN he) H (insert e N.E)) =
            mobius N F N.E + ∑ H ∈ (flats N).filter (fun H => F ⊂ H ∧ H ⊆ N.E), mobius N H N.E := by
          have hS_in : S_in = insert (insert e F)
              (((flats N).filter (fun H => F ⊂ H ∧ H ⊆ N.E)).image (insert e)) := by
            ext H
            simp only [S_in, 𝓬                , 𝒴               , 𝒜                ,
              mem_flats_iff hMfin, mem_flats_iff hN, addColoop_isFlat]
            constructor
            · rintro ⟨⟨hHE, hHflat⟩, ⟨hFH, hHN⟩, heH⟩
              by_cases hHFeq : H \ {e} = F
              · left
                ext x
                by_cases hxe : x = e
                · subst hxe; simp [heH]
                · have hx := 𝓖.mp           hHFeq x
                  simpa [hxe] using hx
              · right
                refine ⟨H \ {e}, ⟨hHflat, ?_, fun x hx => (𝒲.mp                  (hHN hx.1)).resolve_left hx.2⟩, ?_⟩
                · rw [𝒵                        ]
                  refine ⟨fun x hx => ⟨hFH.subset hx, fun h => by subst h; exact heF hx⟩, Ne.symm hHFeq⟩
                · ext x
                  by_cases hxe : x = e
                  · subst hxe; simp [heH]
                  · simp [hxe]
            · rintro (rfl | ⟨H', ⟨hH'flat, hFH', hH'N⟩, rfl⟩)
              · refine ⟨⟨𝒰                 (𝒩              _ _) (hF_N.trans (𝒬                 _ _)),
                  by rwa [𝒢                               heF]⟩,
                  ⟨𝔪                  heF, 𝒰                 (𝒩              _ _) (hF_N.trans (𝒬                 _ _))⟩,
                  𝒩              _ _⟩
              · have heH' : e ∉ H' := fun h => he (hH'N h)
                refine ⟨⟨𝒰                 (𝒩              _ _) (hH'N.trans (𝒬                 _ _)),
                  by rwa [𝒢                               heH']⟩,
                  ⟨Set.ssubset_of_subset_of_ssubset hFH'.subset (𝔪                  heH'),
                   𝒰                 (𝒩              _ _) (hH'N.trans (𝒬                 _ _))⟩,
                  𝒩              _ _⟩
          have hnotmem : insert e F ∉ ((flats N).filter (fun H => F ⊂ H ∧ H ⊆ N.E)).image (insert e) := by
            rw [𝒴               ]
            rintro ⟨H', hH', heq'⟩
            have hH'N := (𝒜.mp                 hH').2.2
            have heH' : e ∉ H' := fun h => he (hH'N h)
            have heqF : H' = F := by
              have := congrArg (fun S => S \ {e}) heq'
              simpa [𝒢                               heH', 𝒢                               heF] using this
            exact (𝒜.mp                 hH').2.1.ne heqF.symm
          rw [hS_in, 𝓏                 hnotmem, 𝓑               ]
          · congr 1
            · have hFe_flat : (addColoop N e hN he).IsFlat (insert e F) := by
                rw [addColoop_isFlat]
                refine ⟨𝒰                 (𝒩              _ _) (hF_N.trans (𝒬                 _ _)), ?_⟩
                rwa [𝒢                               heF]
              have hlt : ((insert e N.E) \ insert e F).ncard < n := by
                rw [← hcard]
                refine 𝓗                  ?_ ((hN.ground_finite.insert e).sdiff)
                rw [𝒵                        ]
                refine ⟨𝓛                            (𝒬                 _ _), ?_⟩
                intro heq'
                have hemem : e ∈ insert e N.E \ F := ⟨𝒩              _ _, heF⟩
                rw [← heq'] at hemem
                exact hemem.2 (𝒩              _ _)
              have hrec := ih _ hlt hFe_flat rfl
              rw [hrec, if_pos (𝒩              _ _), 𝒢                               heF]
            · refine 𝒳                rfl fun H' hH' => ?_
              have hmem := 𝒜.mp                 hH'
              have hH'flat := (mem_flats_iff hN H').mp hmem.1
              have heH' : e ∉ H' := fun h => he (hH'flat.subset_ground h)
              have hHe_flat : (addColoop N e hN he).IsFlat (insert e H') := by
                rw [addColoop_isFlat]
                refine ⟨𝒰                 (𝒩              _ _) (hH'flat.subset_ground.trans (𝒬                 _ _)), ?_⟩
                rwa [𝒢                               heH']
              have hlt : ((insert e N.E) \ insert e H').ncard < n := by
                rw [← hcard]
                refine 𝓗                  ?_ ((hN.ground_finite.insert e).sdiff)
                rw [𝒵                        ]
                refine ⟨𝓛                            (fun x hx => 𝒷                     _ (hmem.2.1.subset hx)), ?_⟩
                intro heq'
                have hemem : e ∈ insert e N.E \ F := ⟨𝒩              _ _, heF⟩
                rw [← heq'] at hemem
                exact hemem.2 (𝒩              _ _)
              have hrec := ih _ hlt hHe_flat rfl
              rw [hrec, if_pos (𝒩              _ _), 𝒢                               heH']
          · intro A hA B hB heq'
            have hAN := (𝒜.mp                 hA).2.2
            have hBN := (𝒜.mp                 hB).2.2
            have := congrArg (fun S => S \ {e}) heq'
            simpa [𝒢                               (fun h => he (hAN h)),
              𝒢                               (fun h => he (hBN h))] using this
        rw [h_in, h_out, 𝔛                     ]
        ring

private lemma invKL_addColoop {α : Type*} :
    ∀ (n : ℕ) (N : Matroid α) (e : α) (hN : N.Finite) (he : e ∉ N.E),
      N.E.ncard = n → invKL (addColoop N e hN he) = invKL N := by
  intro n
  induction n using 𝓓                       with
  | h n ih =>
    intro N e hN he hcard
    have hMfin := addColoop_finite N e hN he
    have hrk : rk (addColoop N e hN he) = rk N + 1 := addColoop_rk N e hN he
    apply invKL_unique hMfin (by omega) (invKL N)
    · intro i hi
      exact invKL_coeff_ge hN (by omega) (by omega)
    · -- Compute RPoly (addColoop N e hN he) = (1 + X) * RPoly N + X * invKL N
      have hR : RPoly (addColoop N e hN he) =
          (1 + 𝒞           ) * RPoly N + 𝒞            * invKL N := by
        rw [RPoly_eq_sum]
        let S_in := (flats (addColoop N e hN he)).filter (fun F => F ≠ (addColoop N e hN he).E ∧ e ∈ F)
        let S_out := (flats (addColoop N e hN he)).filter (fun F => F ≠ (addColoop N e hN he).E ∧ e ∉ F)
        have hpart : (flats (addColoop N e hN he)).filter (fun F => F ≠ (addColoop N e hN he).E) =
            S_in ∪ S_out := by
          ext F; simp [S_in, S_out]; tauto
        have hdisj : Disjoint S_in S_out := by
          rw [𝓀                   ]; intro F h1 h2
          exact (𝒜.mp                 h2).2.2 (𝒜.mp                 h1).2.2
        rw [hpart, 𝓢                hdisj]
        -- Sum over S_in equals RPoly N
        have hS_in : S_in = ((flats N).filter (fun F => F ≠ N.E)).image (insert e) := by
          ext F
          dsimp only [S_in]
          rw [𝒜                , mem_flats_iff hMfin, addColoop_isFlat,
            addColoop_ground, 𝒴               ]
          simp only [𝒜                , mem_flats_iff hN]
          constructor
          · rintro ⟨⟨_, hFflat⟩, hFne, heF⟩
            refine ⟨F \ {e}, ⟨hFflat, ?_⟩, ?_⟩
            · intro heq
              apply hFne
              ext x
              by_cases hxe : x = e
              · subst hxe; simp [heF]
              · have := 𝓖.mp           heq x; simpa [hxe] using this
            · ext x; by_cases hxe : x = e <;> simp [hxe, heF]
          · rintro ⟨F', ⟨hF'flat, hF'ne⟩, rfl⟩
            have heF' : e ∉ F' := fun h => he (hF'flat.subset_ground h)
            refine ⟨⟨𝒰                 (𝒩              _ _)
              (hF'flat.subset_ground.trans (𝒬                 _ _)),
              by rwa [𝒢                               heF']⟩, ?_, 𝒩              _ _⟩
            intro heq
            apply hF'ne
            have := congrArg (fun S => S \ {e}) heq
            simpa [𝒢                               heF', 𝒢                               he] using this
        have hsum_in : (∑ F ∈ S_in,
            𝒥            ((-1 : ℤ) ^ (rk (addColoop N e hN he) - flatRk (addColoop N e hN he) F) *
              mobius (addColoop N e hN he) F (addColoop N e hN he).E) *
            𝒞            ^ (rk (addColoop N e hN he) - flatRk (addColoop N e hN he) F) *
            invKL ((addColoop N e hN he).restrict F)) = RPoly N := by
          rw [hS_in, 𝓑               , RPoly_eq_sum]
          · refine 𝒳                rfl fun F hF => ?_
            have hmem := 𝒜.mp                 hF
            have hFflat := (mem_flats_iff hN F).mp hmem.1
            have heF : e ∉ F := fun h => he (hFflat.subset_ground h)
            have hFe_flat : (addColoop N e hN he).IsFlat (insert e F) := by
              rw [addColoop_isFlat]
              refine ⟨𝒰                 (𝒩              _ _)
                (hFflat.subset_ground.trans (𝒬                 _ _)), ?_⟩
              rwa [𝒢                               heF]
            have hflat_rk : flatRk (addColoop N e hN he) (insert e F) = flatRk N F + 1 := by
              unfold flatRk
              rw [addColoop_eRk N e hN he (𝒰                 (𝒩              _ _)
                (hFflat.subset_ground.trans (𝒬                 _ _))),
                𝒢                               heF, if_pos (𝒩              _ _)]
              have : N.Finite := hN
              have htop : N.eRk F ≠ ⊤ := (Matroid.RankFinite.isRkFinite F).eRk_lt_top.ne
              rw [← ENat.natCast_toNat htop]
              rfl
            have hmob := mobius_addColoop N e hN he _ hFe_flat rfl
            rw [addColoop_ground, hmob, if_pos (𝒩              _ _),
              𝒢                               heF, hrk, hflat_rk]
            have hsub_eq : rk N + 1 - (flatRk N F + 1) = rk N - flatRk N F := by omega
            rw [hsub_eq]
            have hrest : (addColoop N e hN he).restrict (insert e F) =
                addColoop (N.restrict F) e ⟨hN.ground_finite.subset hFflat.subset_ground⟩ heF := by
              have := addColoop_restrict_mem N e hN he
                (𝒰                 (𝒩              _ _)
                  (hFflat.subset_ground.trans (𝒬                 _ _)))
                (𝒩              _ _)
              have hdiff : insert e F \ {e} = F := 𝒢                               heF
              convert this using 2; simp [hdiff]
            have hlt : F.ncard < n := by
              rw [← hcard]
              exact 𝓗                  (𝒵.mpr                        
                ⟨hFflat.subset_ground, hmem.2⟩) hN.ground_finite
            have hinv := ih F.ncard hlt (N.restrict F) e
              ⟨hN.ground_finite.subset hFflat.subset_ground⟩ heF rfl
            rw [hrest, hinv]
          · intro A hA B hB heq'
            have hAN := (mem_flats_iff hN A).mp (𝒜.mp                 hA).1 |>.subset_ground
            have hBN := (mem_flats_iff hN B).mp (𝒜.mp                 hB).1 |>.subset_ground
            have := congrArg (fun S => S \ {e}) heq'
            simpa [𝒢                               (fun h => he (hAN h)),
              𝒢                               (fun h => he (hBN h))] using this
        -- Split S_out into N.E and proper subflats of N
        have hS_out2 : S_out = insert N.E ((flats N).filter (fun F => F ≠ N.E)) := by
          ext F
          rw [𝓬                , 𝒜                , 𝒜                ,
            mem_flats_iff hMfin, addColoop_isFlat, addColoop_ground, mem_flats_iff hN]
          constructor
          · rintro ⟨⟨_, hFflat⟩, _, heF⟩
            rw [𝒯                           heF] at hFflat
            tauto
          · rintro (rfl | ⟨hFflat, _⟩)
            · exact ⟨⟨𝒬                 _ _, by rw [𝒯                           he]; exact N.ground_isFlat⟩,
                fun heq => he (by rw [heq]; exact 𝒩              _ _), he⟩
            · have heF : e ∉ F := fun h => he (hFflat.subset_ground h)
              exact ⟨⟨hFflat.subset_ground.trans (𝒬                 _ _),
                by rwa [𝒯                           heF]⟩,
                fun heq => heF (by rw [heq]; exact 𝒩              _ _), heF⟩
        have hnotmem_out : N.E ∉ (flats N).filter (fun F => F ≠ N.E) := by
          simp
        have hsum_out : (∑ F ∈ S_out,
            𝒥            ((-1 : ℤ) ^ (rk (addColoop N e hN he) - flatRk (addColoop N e hN he) F) *
              mobius (addColoop N e hN he) F (addColoop N e hN he).E) *
            𝒞            ^ (rk (addColoop N e hN he) - flatRk (addColoop N e hN he) F) *
            invKL ((addColoop N e hN he).restrict F)) =
            𝒞            * invKL N + 𝒞            * RPoly N := by
          rw [hS_out2, 𝓏                 hnotmem_out]
          have hNE_term :
              𝒥            ((-1 : ℤ) ^ (rk (addColoop N e hN he) - flatRk (addColoop N e hN he) N.E) *
                mobius (addColoop N e hN he) N.E (addColoop N e hN he).E) *
              𝒞            ^ (rk (addColoop N e hN he) - flatRk (addColoop N e hN he) N.E) *
              invKL ((addColoop N e hN he).restrict N.E) =
              𝒞            * invKL N := by
            have hNE_flat : (addColoop N e hN he).IsFlat N.E := by
              rw [addColoop_isFlat]
              exact ⟨𝒬                 _ _, by rw [𝒯                           he]; exact N.ground_isFlat⟩
            have hflat_NE : flatRk (addColoop N e hN he) N.E = rk N := by
              unfold flatRk rk
              rw [addColoop_eRk N e hN he (𝒬                 _ _),
                𝒯                           he, if_neg he, add_zero, Matroid.eRank_def]
            have hmob_NE : mobius (addColoop N e hN he) N.E (insert e N.E) = -1 := by
              rw [mobius_addColoop N e hN he _ hNE_flat rfl, if_neg he, mobius]
              simp [hN, N.ground_isFlat]
            have hrest_NE : (addColoop N e hN he).restrict N.E = N := by
              rw [addColoop_restrict_notMem N e hN he 𝓘             , Matroid.restrict_ground_eq_self]
            rw [addColoop_ground, hmob_NE, hflat_NE, hrk, hrest_NE]
            simp
          have hrest_out : (∑ F ∈ (flats N).filter (fun F => F ≠ N.E),
              𝒥            ((-1 : ℤ) ^ (rk (addColoop N e hN he) - flatRk (addColoop N e hN he) F) *
                mobius (addColoop N e hN he) F (addColoop N e hN he).E) *
              𝒞            ^ (rk (addColoop N e hN he) - flatRk (addColoop N e hN he) F) *
              invKL ((addColoop N e hN he).restrict F)) =
              𝒞            * RPoly N := by
            rw [RPoly_eq_sum, 𝔂             ]
            refine 𝒳                rfl fun F hF => ?_
            have hmem := 𝒜.mp                 hF
            have hFflat := (mem_flats_iff hN F).mp hmem.1
            have heF : e ∉ F := fun h => he (hFflat.subset_ground h)
            have hFMflat : (addColoop N e hN he).IsFlat F := by
              rw [addColoop_isFlat]
              exact ⟨hFflat.subset_ground.trans (𝒬                 _ _),
                by rwa [𝒯                           heF]⟩
            have hflat_F : flatRk (addColoop N e hN he) F = flatRk N F := by
              unfold flatRk
              rw [addColoop_eRk N e hN he (hFflat.subset_ground.trans (𝒬                 _ _)),
                𝒯                           heF, if_neg heF, add_zero]
            have hmob_F : mobius (addColoop N e hN he) F (insert e N.E) = - mobius N F N.E := by
              rw [mobius_addColoop N e hN he _ hFMflat rfl, if_neg heF]
            have hle : flatRk N F ≤ rk N := flatRk_le_rk hN hFflat.subset_ground
            have hsub_eq : rk N + 1 - flatRk N F = (rk N - flatRk N F) + 1 := by omega
            rw [addColoop_ground, hmob_F, hflat_F, hrk, hsub_eq,
              addColoop_restrict_notMem N e hN he hFflat.subset_ground]
            have hsign : (-1 : ℤ) ^ ((rk N - flatRk N F) + 1) * (- mobius N F N.E) =
                (-1 : ℤ) ^ (rk N - flatRk N F) * mobius N F N.E := by
              rw [pow_succ]; ring
            rw [hsign, pow_succ]
            ring
          rw [hNE_term, hrest_out]
        rw [hsum_in, hsum_out]
        ring
      rw [hR]
      have hY : invKL N + ((1 + 𝒞           ) * RPoly N + 𝒞            * invKL N) =
          (1 + 𝒞           ) * (invKL N + RPoly N) := by ring
      rw [hY]
      intro i hi
      have hmul : ∀ j : ℕ, ((1 + 𝒞           ) * (invKL N + RPoly N)).coeff j =
          (invKL N + RPoly N).coeff j +
            if j = 0 then 0 else (invKL N + RPoly N).coeff (j - 1) := by
        intro j
        have hex : (1 + 𝒞           ) * (invKL N + RPoly N) =
            (invKL N + RPoly N) + 𝒞            ^ 1 * (invKL N + RPoly N) := by ring
        rw [hex, 𝒻                   , coeff_X_pow_mul_eq]
        split_ifs <;> simp_all
      rw [hrk] at hi ⊢
      rw [hmul i, hmul (rk N + 1 - i)]
      have htop0 : (invKL N + RPoly N).coeff (rk N + 1) = 0 := by
        rw [𝒻                   , invKL_coeff_ge hN (by omega) (by omega),
          RPoly_coeff_gt hN (rk N + 1) (by omega), add_zero]
      have hpal := invKL_palindromic hN
      by_cases hi0 : i = 0
      · subst hi0
        simp only [𝔴           , ↓reduceIte, add_zero]
        have hsub : rk N + 1 ≠ 0 := by omega
        rw [if_neg hsub, htop0, zero_add]
        simpa using hpal 0 (𝔶           _)
      · by_cases hi_top : i = rk N + 1
        · subst hi_top
          simp only [Nat.sub_self, ↓reduceIte, add_zero]
          have hne0 : rk N + 1 ≠ 0 := by omega
          rw [if_neg hne0, htop0, zero_add]
          simpa using (hpal 0 (𝔶           _)).symm
        · rw [if_neg hi0, if_neg (by omega)]
          have h1 := hpal i (by omega)
          have h2 := hpal (i - 1) (by omega)
          have hsub : rk N + 1 - i - 1 = rk N - i := by omega
          have hsub2 : rk N - (i - 1) = rk N + 1 - i := by omega
          rw [hsub, ← hsub2]
          omega

private lemma invKL_freeOn {α : Type*} :
    ∀ (n : ℕ) {E : Set α}, E.Finite → E.ncard = n → invKL (Matroid.freeOn E) = 1 := by
  intro n
  induction n with
  | zero =>
    intro E hE h
    rw [𝔬                 hE] at h
    subst h
    exact invKL_of_rk_zero ⟨Set.finite_empty⟩ (by simp [rk])
  | succ n ih =>
    intro E hE h
    obtain ⟨e, he⟩ := 𝓋                             (by omega : E.ncard ≠ 0)
    have hfin : (Matroid.freeOn (E \ {e})).Finite := ⟨hE.diff⟩
    rw [show Matroid.freeOn E = addColoop _ e hfin (by simp) from Matroid.ext_indep
      (by simp [addColoop_ground, he]) fun I _ => by
        rw [addColoop_indep_iff, Matroid.freeOn_ground, Set.insert_diff_singleton,
          𝔈                    he, Matroid.freeOn_indep_iff, Matroid.freeOn_indep_iff]
        exact ⟨fun h => ⟨h, Set.diff_subset_diff_left h⟩, And.left⟩,
      invKL_addColoop _ _ e hfin _ rfl]
    exact ih hE.diff (by rw [Set.ncard_diff_singleton_of_mem he, h]; rfl)

-- Uniform circuit matroid U_{k-1, k}

private noncomputable def circuitOnIndep {α : Type*} (C : Set α) (hC : C.Finite)
    (hC2 : 2 ≤ C.ncard) : IndepMatroid α :=
  IndepMatroid.ofFinite hC
    (fun I => I ⊆ C ∧ I ≠ C)
    ⟨𝔯                _, fun h => by rw [← h, Set.ncard_empty] at hC2; omega⟩
    (fun I J hJ hIJ => ⟨hIJ.trans hJ.1, fun h => by
      subst h; exact hJ.2 (𝓠                   hJ.1 hIJ)⟩)
    (fun I J hI hJ hlt => by
      have hJfin : J.Finite := hC.subset hJ.1
      have hIfin : I.Finite := hC.subset hI.1
      have hJlt : J.ncard < C.ncard := by
        have hle := 𝓩                  hJ.1 hC
        by_contra hge
        have heq : J.ncard = C.ncard := by omega
        exact hJ.2 (𝓸                            hJ.1 (by omega) hC)
      have hIdiff : (J \ I).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
        have hle := 𝓩                  hemp hIfin
        omega
      obtain ⟨e, heJ, heI⟩ := hIdiff
      refine ⟨e, heJ, heI, 𝒰                 (hJ.1 heJ) hI.1, ?_⟩
      intro heq
      have hcard_ins : (insert e I).ncard = I.ncard + 1 := 𝓦                          heI hIfin
      rw [heq] at hcard_ins
      omega)
    (fun I hI => hI.1)

private noncomputable def circuitOn {α : Type*} (C : Set α) (hC : C.Finite)
    (hC2 : 2 ≤ C.ncard) : Matroid α :=
  (circuitOnIndep C hC hC2).matroid

private lemma circuitOn_ground {α : Type*} (C : Set α) (hC : C.Finite) (hC2 : 2 ≤ C.ncard) :
    (circuitOn C hC hC2).E = C := rfl

private lemma circuitOn_indep_iff {α : Type*} (C : Set α) (hC : C.Finite) (hC2 : 2 ≤ C.ncard)
    (I : Set α) : (circuitOn C hC hC2).Indep I ↔ I ⊆ C ∧ I ≠ C := by
  simp [circuitOn, circuitOnIndep]

private lemma circuitOn_finite {α : Type*} (C : Set α) (hC : C.Finite) (hC2 : 2 ≤ C.ncard) :
    (circuitOn C hC hC2).Finite := ⟨hC⟩

private lemma circuitOn_eRk {α : Type*} (C : Set α) (hC : C.Finite) (hC2 : 2 ≤ C.ncard)
    {X : Set α} (hXC : X ⊆ C) :
    (circuitOn C hC hC2).eRk X = if X = C then ((C.ncard - 1 : ℕ) : ℕ∞) else (X.ncard : ℕ∞) := by
  by_cases hX : X = C
  · subst X
    rw [if_pos rfl]
    obtain ⟨e, he⟩ : Set.Nonempty C := 𝓋                             (by omega)
    have hI : (circuitOn C hC hC2).Indep (C \ {e}) := by
      rw [circuitOn_indep_iff]
      refine ⟨𝓁               , fun h => by
        have := Set.mem_sdiff_singleton.mp (by rw [← h] at he; exact he : e ∈ C \ {e})
        exact this.2 rfl⟩
    have hbas : (circuitOn C hC hC2).IsBasis (C \ {e}) C := by
      rw [Matroid.isBasis_iff (by rw [circuitOn_ground])]
      refine ⟨hI, 𝓁               , fun J hJ hIJ hJC => ?_⟩
      have hJne : J ≠ C := (circuitOn_indep_iff C hC hC2 J).mp hJ |>.2
      by_contra hne
      have heJ : e ∈ J := by
        by_contra heJ'
        apply hne
        exact 𝓠                   hIJ (fun x hx => ⟨hJC hx, fun h => by subst h; exact heJ' hx⟩)
      apply hJne
      exact 𝓠                   hJC (fun x hx => by
        by_cases hxe : x = e
        · subst hxe; exact heJ
        · exact hIJ ⟨hx, hxe⟩)
    rw [← hbas.encard_eq_eRk, encard_eq_coe_ncard hC.sdiff, 𝓐                                he]
  · rw [if_neg hX]
    have hI : (circuitOn C hC hC2).Indep X := by
      rw [circuitOn_indep_iff]; exact ⟨hXC, hX⟩
    rw [hI.eRk_eq_encard, encard_eq_coe_ncard (hC.subset hXC)]

private lemma circuitOn_rk {α : Type*} (C : Set α) (hC : C.Finite) (hC2 : 2 ≤ C.ncard) :
    rk (circuitOn C hC hC2) = C.ncard - 1 := by
  unfold rk
  rw [Matroid.eRank_def, circuitOn_ground, circuitOn_eRk C hC hC2 𝓘             , if_pos rfl]
  exact ENat.toNat_natCast _

private lemma circuitOn_isFlat {α : Type*} (C : Set α) (hC : C.Finite) (hC2 : 2 ≤ C.ncard)
    (F : Set α) :
    (circuitOn C hC hC2).IsFlat F ↔ F = C ∨ (F ⊆ C ∧ F.ncard ≤ C.ncard - 2) := by
  have hMfin := circuitOn_finite C hC hC2
  rw [isFlat_iff_eRk_lt hMfin, circuitOn_ground]
  constructor
  · rintro ⟨hFC, hgt⟩
    by_cases hF : F = C
    · exact Or.inl hF
    · right
      refine ⟨hFC, ?_⟩
      by_contra hge
      have hcard : F.ncard = C.ncard - 1 := by
        have hlt := 𝓗                  (𝒵.mpr                         ⟨hFC, hF⟩) hC
        omega
      have hdiff : (C \ F).ncard = 1 := by
        rw [𝔀               hFC (hC.subset hFC)]; omega
      obtain ⟨e, heC, heF⟩ := 𝓋                             (by omega : (C \ F).ncard ≠ 0)
      have hlt := hgt e ⟨heC, heF⟩
      have hins : insert e F = C := by
        have hsub := 𝒰                 heC hFC
        have hcard_ins : (insert e F).ncard = C.ncard := by
          rw [𝓦                          heF (hC.subset hFC)]; omega
        exact 𝓸                            hsub (by omega) hC
      rw [hins, circuitOn_eRk C hC hC2 𝓘             , if_pos rfl,
        circuitOn_eRk C hC hC2 hFC, if_neg hF, hcard] at hlt
      exact lt_irrefl _ hlt
  · rintro (rfl | ⟨hFC, hFcard⟩)
    · exact ⟨𝓘             , fun _ he => False.elim (he.2 he.1)⟩
    · have hFne : F ≠ C := fun h => by subst h; omega
      refine ⟨hFC, fun e he => ?_⟩
      have hsub := 𝒰                 he.1 hFC
      have hins_ne : insert e F ≠ C := by
        intro heq
        have hcard_ins : (insert e F).ncard = F.ncard + 1 :=
          𝓦                          he.2 (hC.subset hFC)
        rw [heq] at hcard_ins
        omega
      rw [circuitOn_eRk C hC hC2 hsub, if_neg hins_ne,
        circuitOn_eRk C hC hC2 hFC, if_neg hFne,
        𝓦                          he.2 (hC.subset hFC)]
      norm_cast
      omega

private lemma circuitOn_restrict_proper {α : Type*} (C : Set α) (hC : C.Finite)
    (hC2 : 2 ≤ C.ncard) {F : Set α} (hFC : F ⊆ C) (hFne : F ≠ C) :
    (circuitOn C hC hC2).restrict F = Matroid.freeOn F := by
  apply Matroid.ext_indep
  · rfl
  · intro I _
    simp only [Matroid.restrict_indep_iff, circuitOn_indep_iff, Matroid.freeOn_indep_iff]
    constructor
    · exact fun h => h.2
    · intro hIF
      exact ⟨⟨hIF.trans hFC, fun heq => hFne (𝓠                   hFC (heq ▸ hIF))⟩, hIF⟩

private lemma mobius_circuitOn {α : Type*} (C : Set α) (hC : C.Finite) (hC2 : 2 ≤ C.ncard) :
    ∀ (n : ℕ) {F : Set α}, F ⊆ C → F.ncard ≤ C.ncard - 2 → (C \ F).ncard = n →
      mobius (circuitOn C hC hC2) F C =
        (-1 : ℤ) ^ (n - 1) * ((n : ℤ) - 1) := by
  intro n
  induction n using 𝓓                       with
  | h n ih =>
    intro F hFC hFle hcard
    have hMfin := circuitOn_finite C hC hC2
    have hFflat : (circuitOn C hC hC2).IsFlat F :=
      (circuitOn_isFlat C hC hC2 F).mpr (Or.inr ⟨hFC, hFle⟩)
    have hCflat : (circuitOn C hC hC2).IsFlat C :=
      (circuitOn_isFlat C hC hC2 C).mpr (Or.inl rfl)
    have hFleC : F.ncard ≤ C.ncard := 𝓩                  hFC hC
    have hn_eq : n = C.ncard - F.ncard := by
      rw [← hcard, 𝔀               hFC (hC.subset hFC)]
    have hn2 : 2 ≤ n := by omega
    have hFne : F ≠ C := fun h => by subst h; simp at hcard; omega
    rw [mobius]
    simp only [hMfin, hFflat, hCflat, hFC, and_self, ↓reduceDIte, hFne, ↓reduceIte]
    rw [𝓫                 _ (fun H => mobius (circuitOn C hC hC2) H C)]
    have hCFfin : (C \ F).Finite := hC.sdiff
    let s := hCFfin.toFinset
    have hs_card : s.card = n := by rw [← hcard, 𝓎                          _ hCFfin]
    have hs_ge2 : 2 ≤ s.card := by omega
    have hfilt : (flats (circuitOn C hC hC2)).filter (fun H => F ⊂ H ∧ H ⊆ C) =
        (s.powerset.filter (fun T => T ≠ ∅ ∧ T.card ≠ n - 1)).image
          (fun T : Finset α => F ∪ (T : Set α)) := by
      ext H
      simp only [𝒜                , mem_flats_iff hMfin, circuitOn_isFlat, 𝒴               ,
        𝒪                  ]
      constructor
      · rintro ⟨hHflat, hFH, hHC⟩
        have hHFfin : (H \ F).Finite := (hC.subset hHC).sdiff
        refine ⟨hHFfin.toFinset, ⟨?_, ?_, ?_⟩, ?_⟩
        · intro x hx
          rw [hCFfin.mem_toFinset]; rw [hHFfin.mem_toFinset] at hx
          exact ⟨hHC hx.1, hx.2⟩
        · intro h0
          obtain ⟨x, hxH, hxF⟩ := 𝔄                     hFH
          have : x ∈ hHFfin.toFinset := hHFfin.mem_toFinset.mpr ⟨hxH, hxF⟩
          rw [h0] at this; exact 𝕙                   x this
        · have hcard_H : hHFfin.toFinset.card = H.ncard - F.ncard := by
            rw [← 𝓎                          _ hHFfin,
              𝔀               hFH.subset (hC.subset (hFH.subset.trans hHC))]
          have hFleH : F.ncard ≤ H.ncard := 𝓩                  hFH.subset (hC.subset hHC)
          rw [hcard_H]
          rcases hHflat with rfl | ⟨_, hHle⟩
          · omega
          · omega
        · ext x
          simp only [𝓜            , 𝓪             , hHFfin.mem_toFinset, 𝓳            ]
          have := hFH.subset
          tauto
      · rintro ⟨T, ⟨hTs, hTne, hTc⟩, rfl⟩
        have hTsub : (T : Set α) ⊆ C \ F := fun x hx => hCFfin.mem_toFinset.mp (hTs hx)
        have hsubC : F ∪ (T : Set α) ⊆ C := 𝓾                hFC (hTsub.trans 𝓁               )
        have hdisj : Disjoint F (T : Set α) := by
          rw [𝓭                ]; intro x hxF hxT; exact (hTsub hxT).2 hxF
        have hcard_FT : (F ∪ (T : Set α)).ncard = F.ncard + T.card := by
          rw [𝔫                  hdisj (hC.subset hFC) (𝓵                   T), 𝒸                   ]
        have hTle : T.card ≤ n := by rw [← hs_card]; exact 𝒶                   hTs
        refine ⟨?_, ?_, hsubC⟩
        · by_cases hTm : T.card = n
          · left
            have hTeq : T = s := 𝓱                              hTs (by omega)
            subst hTeq
            ext x
            simp only [𝓜            , 𝓪             , s, hCFfin.mem_toFinset, 𝓳            ]
            constructor
            · rintro (hx | hx); exact hFC hx; exact hx.1
            · intro hx; by_cases hxF : x ∈ F; exact Or.inl hxF; exact Or.inr ⟨hx, hxF⟩
          · right
            refine ⟨hsubC, ?_⟩
            omega
        · rw [𝒵                        ]
          refine ⟨𝔃                    , ?_⟩
          intro heq'
          obtain ⟨x, hxT⟩ := 𝒦.mpr                            hTne
          have hxF : x ∈ F := by rw [heq']; exact Set.mem_union_right F hxT
          exact (hTsub hxT).2 hxF
    rw [hfilt, 𝓑               ]
    · have hterm : ∀ T ∈ s.powerset.filter (fun T => T ≠ ∅ ∧ T.card ≠ n - 1),
          mobius (circuitOn C hC hC2) (F ∪ (T : Set α)) C =
            - ((-1 : ℤ) ^ (n - T.card) * ((n : ℤ) - 1 - (T.card : ℤ))) := by
        intro T hT
        have hmem := 𝒜.mp                 hT
        have hTs := 𝒪.mp                   hmem.1
        have hTsub : (T : Set α) ⊆ C \ F := fun x hx => hCFfin.mem_toFinset.mp (hTs hx)
        have hsubC : F ∪ (T : Set α) ⊆ C := 𝓾                hFC (hTsub.trans 𝓁               )
        have hTle : T.card ≤ n := by rw [← hs_card]; exact 𝒶                   hTs
        by_cases hTm : T.card = n
        · have hTeq : T = s := 𝓱                              hTs (by omega)
          subst hTeq
          have hFeq : F ∪ (s : Set α) = C := by
            ext x; simp only [𝓜            , 𝓪             , s, hCFfin.mem_toFinset, 𝓳            ]
            constructor
            · rintro (hx | hx); exact hFC hx; exact hx.1
            · intro hx; by_cases hxF : x ∈ F; exact Or.inl hxF; exact Or.inr ⟨hx, hxF⟩
          rw [hFeq, mobius]
          simp only [hMfin, hCflat, 𝓘             , and_self, ↓reduceDIte, ↓reduceIte, hs_card]
          simp
        · have hTpos : 0 < T.card := 𝒱.mpr               (𝒦.mpr                            hmem.2.1)
          have hdisj : Disjoint F (T : Set α) := by
            rw [𝓭                ]; intro x hxF hxT; exact (hTsub hxT).2 hxF
          have hcard_FT : (F ∪ (T : Set α)).ncard = F.ncard + T.card := by
            rw [𝔫                  hdisj (hC.subset hFC) (𝓵                   T), 𝒸                   ]
          have hCF_eq : C \ (F ∪ (T : Set α)) = (s \ T : Finset α) := by
            ext x; simp only [𝓳            , 𝓜            , 𝓪             , 𝓰               ,
              s, hCFfin.mem_toFinset]
            tauto
          have hcard_rem : (C \ (F ∪ (T : Set α))).ncard = n - T.card := by
            rw [hCF_eq, 𝒸                   , 𝓷                           hTs, hs_card]
          have hFTle : (F ∪ (T : Set α)).ncard ≤ C.ncard - 2 := by omega
          have hlt : n - T.card < n := by omega
          have hrec := ih (n - T.card) hlt hsubC hFTle hcard_rem
          rw [hrec]
          have hpow : (-1 : ℤ) ^ (n - T.card) = - (-1 : ℤ) ^ (n - T.card - 1) := by
            have h1 : n - T.card = (n - T.card - 1) + 1 := by omega
            conv_lhs => rw [h1, pow_succ]
            ring
          rw [hpow]
          have hcast : ((n - T.card : ℕ) : ℤ) - 1 = (n : ℤ) - 1 - (T.card : ℤ) := by omega
          rw [hcast]
          ring
      rw [𝒳                rfl hterm, 𝔛                     ]
      let g : Finset α → ℤ := fun T => (-1 : ℤ) ^ (n - T.card) * ((n : ℤ) - 1 - (T.card : ℤ))
      have hg_zero_at : ∀ T ∈ s.powerset, T.card = n - 1 → g T = 0 := by
        intro T _ hTc
        simp only [g, hTc]
        have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
        rw [hcast]
        ring
      have hfull : (∑ T ∈ s.powerset, g T) = 0 := by
        have hsplit : ∀ T ∈ s.powerset, g T =
            (-1 : ℤ) ^ n * ((n : ℤ) - 1) * (-1 : ℤ) ^ T.card -
            (-1 : ℤ) ^ n * ((-1 : ℤ) ^ T.card * (T.card : ℤ)) := by
          intro T hT
          have hle : T.card ≤ n := by rw [← hs_card]; exact 𝒶                   (𝒪.mp                   hT)
          have hpow : (-1 : ℤ) ^ (n - T.card) = (-1 : ℤ) ^ n * (-1 : ℤ) ^ T.card := by
            have hadd : T.card + (n - T.card) = n := Nat.add_sub_cancel' hle
            calc (-1 : ℤ) ^ (n - T.card)
                = (-1 : ℤ) ^ (n - T.card) * ((-1 : ℤ) ^ T.card * (-1 : ℤ) ^ T.card) := by
                    rw [← pow_add, ← two_mul]; simp
              _ = (-1 : ℤ) ^ (T.card + (n - T.card)) * (-1 : ℤ) ^ T.card := by rw [pow_add]; ring
              _ = (-1 : ℤ) ^ n * (-1 : ℤ) ^ T.card := by rw [hadd]
          simp only [g, hpow]
          ring
        rw [𝒳                rfl hsplit, 𝓼                     ,
          ← 𝔂             , ← 𝔂             , 𝔇                                   , sum_card]
        simp [zero_pow (by omega : s.card - 1 ≠ 0), 𝒦.1                            (𝒱.1               (by omega : 0 < s.card))]
      have hsub_empty : (∑ T ∈ s.powerset.filter (fun T => T ≠ ∅ ∧ T.card ≠ n - 1), g T) =
          (∑ T ∈ s.powerset, g T) - g ∅ -
          ∑ T ∈ s.powerset.filter (fun T => T.card = n - 1), g T := by
        have hdisj1 : Disjoint (s.powerset.filter (fun T => T ≠ ∅ ∧ T.card ≠ n - 1))
            (insert ∅ (s.powerset.filter (fun T => T.card = n - 1))) := by
          rw [𝓀                   ]
          intro T hT1 hT2
          have h1 := (𝒜.mp                 hT1).2
          rw [𝓬                , 𝒜                ] at hT2
          rcases hT2 with rfl | h2
          · exact h1.1 rfl
          · exact h1.2 h2.2
        have hunion : s.powerset.filter (fun T => T ≠ ∅ ∧ T.card ≠ n - 1) ∪
            insert ∅ (s.powerset.filter (fun T => T.card = n - 1)) = s.powerset := by
          ext T
          simp only [𝓯               , 𝒜                , 𝓬                , 𝒪                  ]
          constructor
          · rintro (h | (rfl | h))
            · exact h.1
            · exact 𝕣                   s
            · exact h.1
          · intro hT
            by_cases h0 : T = ∅
            · right; left; exact h0
            · by_cases hc : T.card = n - 1
              · right; right; exact ⟨hT, hc⟩
              · left; exact ⟨hT, h0, hc⟩
        have h0not : (∅ : Finset α) ∉ s.powerset.filter (fun T => T.card = n - 1) := by
          rw [𝒜                , 𝓚                ]
          intro h; omega
        have hsum_all := 𝓢                hdisj1 (f := g)
        rw [hunion, 𝓏                 h0not] at hsum_all
        omega
      rw [hsub_empty, hfull, 𝓨                  (fun T hT => hg_zero_at T
        (𝒜.mp                 hT).1 (𝒜.mp                 hT).2)]
      have hg0 : g ∅ = (-1 : ℤ) ^ n * ((n : ℤ) - 1) := by simp [g]
      rw [hg0]
      have hpow : (-1 : ℤ) ^ n = - (-1 : ℤ) ^ (n - 1) := by
        have h1 : n = (n - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ]
        ring
      rw [hpow]
      ring
    · intro T1 hT1 T2 hT2 heq'
      have hT1s := 𝒪.mp                   (𝒜.mp                 hT1).1
      have hT2s := 𝒪.mp                   (𝒜.mp                 hT2).1
      ext x
      by_cases hxF : x ∈ F
      · have hx1 : x ∉ T1 := fun h => (hCFfin.mem_toFinset.mp (hT1s h)).2 hxF
        have hx2 : x ∉ T2 := fun h => (hCFfin.mem_toFinset.mp (hT2s h)).2 hxF
        exact iff_of_false hx1 hx2
      · have h := 𝓖.mp           heq' x
        simpa [𝓜            , hxF] using h

private lemma RPoly_circuitOn {α : Type*} (C : Set α) (hC : C.Finite) (hC2 : 2 ≤ C.ncard) :
    RPoly (circuitOn C hC hC2) =
      ∑ a ∈ 𝓶            (C.ncard - 1),
        𝒥            ((𝓣          C.ncard a : ℤ) * ((C.ncard : ℤ) - 1 - a)) *
          𝒞            ^ (C.ncard - 1 - a) := by
  have hMfin := circuitOn_finite C hC hC2
  have hrk := circuitOn_rk C hC hC2
  rw [RPoly_eq_sum]
  let s := hC.toFinset
  have hs_card : s.card = C.ncard := by rw [𝓎                          _ hC]
  have hfilt : (flats (circuitOn C hC hC2)).filter (fun F => F ≠ (circuitOn C hC hC2).E) =
      (s.powerset.filter (fun T => T.card ≤ C.ncard - 2)).image (fun T : Finset α => (T : Set α)) := by
    ext F
    rw [𝒜                , mem_flats_iff hMfin, circuitOn_isFlat, circuitOn_ground]
    simp only [𝒴               , 𝒜                , 𝒪                  ]
    constructor
    · rintro ⟨(rfl | ⟨hFC, hFle⟩), hFne⟩
      · exact absurd rfl hFne
      · have hFfin : F.Finite := hC.subset hFC
        refine ⟨hFfin.toFinset, ⟨fun x hx => hC.mem_toFinset.mpr (hFC (hFfin.mem_toFinset.mp hx)),
          by rwa [← 𝓎                          _ hFfin]⟩, by simp⟩
    · rintro ⟨T, ⟨hTs, hTle⟩, rfl⟩
      have hTC : (T : Set α) ⊆ C := fun x hx => hC.mem_toFinset.mp (hTs hx)
      have hTcard : (T : Set α).ncard ≤ C.ncard - 2 := by rwa [𝒸                   ]
      refine ⟨Or.inr ⟨hTC, hTcard⟩, fun heq => by
        rw [heq] at hTcard; omega⟩
  rw [hfilt, 𝓑                (fun A _ B _ h => 𝕤                    h)]
  have hterm : ∀ T ∈ s.powerset.filter (fun T => T.card ≤ C.ncard - 2),
      𝒥            ((-1 : ℤ) ^ (rk (circuitOn C hC hC2) - flatRk (circuitOn C hC hC2) T) *
        mobius (circuitOn C hC hC2) T (circuitOn C hC hC2).E) *
      𝒞            ^ (rk (circuitOn C hC hC2) - flatRk (circuitOn C hC hC2) T) *
      invKL ((circuitOn C hC hC2).restrict T) =
      𝒥            (((C.ncard : ℤ) - 1 - (T.card : ℤ))) *
        𝒞            ^ (C.ncard - 1 - T.card) := by
    intro T hT
    have hmem := 𝒜.mp                 hT
    have hTC : (T : Set α) ⊆ C := fun x hx => hC.mem_toFinset.mp ((𝒪.mp                   hmem.1) hx)
    have hTne : (T : Set α) ≠ C := fun h => by
      have : (T : Set α).ncard = C.ncard := congrArg Set.ncard h
      rw [𝒸                   ] at this
      omega
    have hflat : flatRk (circuitOn C hC hC2) T = T.card := by
      unfold flatRk
      rw [circuitOn_eRk C hC hC2 hTC, if_neg hTne, 𝒸                   ]
      simp
    have hmob := mobius_circuitOn C hC hC2 (C.ncard - T.card) hTC (by rw [𝒸                   ]; exact hmem.2)
      (by rw [𝔀               hTC (𝓵                   T), 𝒸                   ])
    have hrest := circuitOn_restrict_proper C hC hC2 hTC hTne
    have hinv : invKL ((circuitOn C hC hC2).restrict T) = 1 := by
      rw [hrest]
      exact invKL_freeOn T.card (𝓵                   T) (𝒸                    T)
    rw [circuitOn_ground, hmob, hflat, hrk, hinv, mul_one]
    have hsub1 : C.ncard - T.card - 1 = C.ncard - 1 - T.card := by omega
    have hcast : ((C.ncard - T.card : ℕ) : ℤ) - 1 = (C.ncard : ℤ) - 1 - (T.card : ℤ) := by
      have : T.card ≤ C.ncard := by rw [← hs_card]; exact 𝒶                   (𝒪.mp                   hmem.1)
      omega
    rw [hsub1, hcast]
    have hsq : (-1 : ℤ) ^ (C.ncard - 1 - T.card) * ((-1 : ℤ) ^ (C.ncard - 1 - T.card) *
        ((C.ncard : ℤ) - 1 - (T.card : ℤ))) = (C.ncard : ℤ) - 1 - (T.card : ℤ) := by
      rw [← mul_assoc, ← pow_add, ← two_mul]
      simp
    rw [hsq]
  rw [𝒳                rfl hterm]
  have hgroup : (∑ T ∈ s.powerset.filter (fun T => T.card ≤ C.ncard - 2),
      𝒥            ((C.ncard : ℤ) - 1 - (T.card : ℤ)) * 𝒞            ^ (C.ncard - 1 - T.card)) =
      ∑ a ∈ 𝓶            (C.ncard - 1),
        ∑ T ∈ s.powersetCard a,
          𝒥            ((C.ncard : ℤ) - 1 - (a : ℤ)) * 𝒞            ^ (C.ncard - 1 - a) := by
    have hbiU : (𝓶            (C.ncard - 1)).biUnion (s.powersetCard) =
        s.powerset.filter (fun T => T.card ≤ C.ncard - 2) := by
      ext T
      simp only [𝔊                 , 𝔑               , 𝒽                      ,
        𝒜                , 𝒪                  ]
      constructor
      · rintro ⟨a, ha, hTs, rfl⟩
        exact ⟨hTs, by omega⟩
      · rintro ⟨hTs, hTle⟩
        exact ⟨T.card, by omega, hTs, rfl⟩
    rw [← hbiU, 𝔉                 ]
    · refine 𝒳                rfl fun a _ => 𝒳                rfl fun T hT => ?_
      rw [(𝒽.mp                       hT).2]
    · intro a _ b _ hab
      dsimp only [𝔓             ]
      rw [𝓀                   ]
      intro T hTa hTb
      exact hab ((𝒽.mp                       hTa).2.symm.trans (𝒽.mp                       hTb).2)
  rw [hgroup]
  refine 𝒳                rfl fun a ha => ?_
  rw [𝔐               , 𝔙                       , hs_card, nsmul_eq_mul, ← mul_assoc,
    ← map_natCast 𝒥           , ← 𝔡               ]

private noncomputable def polyFromList (coeffs : List ℤ) : Polynomial ℤ :=
  ∑ i ∈ 𝓶            coeffs.length, 𝒥            (coeffs.getD i 0) * 𝒞            ^ i

private lemma coeff_polyFromList (coeffs : List ℤ) (i : ℕ) :
    (polyFromList coeffs).coeff i = coeffs.getD i 0 := by
  unfold polyFromList
  simp only [𝓅                         , 𝓍                     , 𝓌                     ,
    mul_ite, mul_one, mul_zero]
  by_cases h : i < coeffs.length
  · simp [h, 𝔎                ]
  · simp [h, 𝔎                , 𝕩                         ]

private def unifQ17List : List ℤ :=
  [16, 119, 544, 1700, 3808, 6188, 7072, 4862]

private def unifQ18List : List ℤ :=
  [17, 135, 663, 2244, 5508, 9996, 13260, 11934, 4862]

private lemma invKL_circuitOn_list {α : Type*} (C : Set α) (hC : C.Finite) (hC2 : 2 ≤ C.ncard)
    (L : List ℤ) (hL : 2 * L.length ≤ C.ncard)
    (hpal : ∀ j ≤ C.ncard - 1, L.getD j 0 + (∑ a ∈ 𝓶            (C.ncard - 1),
        if j = C.ncard - 1 - a then (𝓣          C.ncard a : ℤ) * (C.ncard - 1 - a) else 0) =
      L.getD (C.ncard - 1 - j) 0 + (∑ a ∈ 𝓶            (C.ncard - 1),
        if C.ncard - 1 - j = C.ncard - 1 - a then (𝓣          C.ncard a : ℤ) * (C.ncard - 1 - a)
          else 0)) :
    invKL (circuitOn C hC hC2) = polyFromList L := by
  apply invKL_unique (circuitOn_finite C hC hC2) (by rw [circuitOn_rk]; omega)
  · intro i hi
    rw [coeff_polyFromList]
    exact 𝓴                    _ _ (by rw [circuitOn_rk] at hi; omega)
  · intro i hi
    rw [circuitOn_rk] at hi ⊢
    simp only [𝒻                   , coeff_polyFromList, RPoly_circuitOn, 𝓅                         ,
      𝓍                     , 𝓌                     , mul_ite, mul_one, mul_zero]
    exact hpal i hi

private lemma invKL_circuitPlusFree {α : Type*} :
    ∀ (t : ℕ) (N : Matroid α) (C T : Set α) (hC : C.Finite) (hC2 : 2 ≤ C.ncard),
      N.Finite → N.E = C ∪ T → Disjoint C T → T.ncard = t →
      (∀ I, N.Indep I ↔ I ⊆ C ∪ T ∧ ¬ C ⊆ I) →
      invKL N = invKL (circuitOn C hC hC2) := by
  intro t
  induction t using 𝓓                       with
  | h t ih =>
    intro N C T hC hC2 hN hNE hdisj hTcard hInd
    by_cases ht0 : t = 0
    · have hTe : T = ∅ := 𝔬                 (hN.ground_finite.subset (by rw [hNE]; exact 𝓮                     )) |>.mp (by rw [hTcard, ht0])
      subst hTe
      have heq : N = circuitOn C hC hC2 := by
        apply Matroid.ext_indep
        · rw [hNE, 𝔱              , circuitOn_ground]
        · intro I _
          rw [hInd, 𝔱              , circuitOn_indep_iff]
          constructor
          · rintro ⟨hIC, hnot⟩
            exact ⟨hIC, fun heq => hnot (by rw [heq])⟩
          · rintro ⟨hIC, hne⟩
            exact ⟨hIC, fun hsub => hne (𝓠                   hIC hsub)⟩
      rw [heq]
    · have hTfin : T.Finite := hN.ground_finite.subset (by rw [hNE]; exact 𝓮                     )
      obtain ⟨e, heT⟩ := 𝓋                             (by rw [hTcard]; exact ht0)
      let T' := T \ {e}
      have hT'fin : T'.Finite := hTfin.sdiff
      have hN'fin : (N.restrict (C ∪ T')).Finite :=
        ⟨hN.ground_finite.subset (by rw [hNE]; exact 𝓾                𝔃                     (𝓁.trans                𝓮                     ))⟩
      have heN' : e ∉ (N.restrict (C ∪ T')).E := by
        rw [Matroid.restrict_ground_eq]
        rintro (heC | heT')
        · exact 𝓭.mp                 hdisj heC heT
        · exact heT'.2 rfl
      have hNeq : N = addColoop (N.restrict (C ∪ T')) e hN'fin heN' := by
        apply Matroid.ext_indep
        · rw [hNE, addColoop_ground, Matroid.restrict_ground_eq]
          ext x; simp only [𝓜            , 𝒲                 , 𝓳            , 𝓃                    , T']
          constructor
          · rintro (hx | hx)
            · right; left; exact hx
            · by_cases hxe : x = e
              · left; exact hxe
              · right; right; exact ⟨hx, hxe⟩
          · rintro (rfl | hx | hx)
            · right; exact heT
            · left; exact hx
            · right; exact hx.1
        · intro I _
          rw [hInd, addColoop_indep_iff, Matroid.restrict_ground_eq, Matroid.restrict_indep_iff, hInd]
          have hset : insert e (C ∪ T') = C ∪ T := by
            ext x; simp only [𝒲                 , 𝓜            , 𝓳            , 𝓃                    , T']
            constructor
            · rintro (rfl | hx | hx); exact Or.inr heT; exact Or.inl hx; exact Or.inr hx.1
            · rintro (hx | hx); exact Or.inr (Or.inl hx); by_cases hxe : x = e; exact Or.inl hxe; exact Or.inr (Or.inr ⟨hx, hxe⟩)
          rw [hset]
          constructor
          · rintro ⟨hICT, hnotC⟩
            refine ⟨hICT, ⟨⟨fun x hx => by
              have hx' := hICT hx.1
              rcases hx' with hxC | hxT
              · exact Or.inl hxC
              · exact Or.inr hxT,
              fun hCsub => hnotC (hCsub.trans 𝓁               )⟩,
              fun x hx => by
                have hx' := hICT hx.1
                rcases hx' with hxC | hxT
                · exact Or.inl hxC
                · exact Or.inr (show x ∈ T' from ⟨hxT, hx.2⟩)⟩⟩
          · rintro ⟨hICT, ⟨⟨_, hnotC⟩, _⟩⟩
            refine ⟨hICT, fun hCsub => hnotC (fun x hxC => ?_)⟩
            refine ⟨hCsub hxC, fun hxe => ?_⟩
            subst hxe
            exact 𝓭.mp                 hdisj hxC heT
      have hN'inv := invKL_addColoop (C ∪ T').ncard (N.restrict (C ∪ T')) e hN'fin heN' rfl
      have hT'card : T'.ncard = t - 1 := by
        rw [𝓐                                heT, hTcard]
      have hih := ih (t - 1) (by omega) (N.restrict (C ∪ T')) C T' hC hC2 hN'fin
        Matroid.restrict_ground_eq (hdisj.mono_right 𝓁               ) hT'card
        (fun I => by
          rw [Matroid.restrict_indep_iff, hInd]
          constructor
          · rintro ⟨⟨_, hnot⟩, hIsub⟩; exact ⟨hIsub, hnot⟩
          · rintro ⟨hIsub, hnot⟩
            exact ⟨⟨hIsub.trans (𝓾                𝔃                    
              (𝓁.trans                𝓮                     )), hnot⟩, hIsub⟩)
      rw [hNeq, hN'inv, hih]

-- =========================================================================
-- Part 4: The Ferroni-Matherne-Nepal rank-19 counterexample on Fin 21
-- =========================================================================

private def blk (x : Fin 21) : Fin 6 :=
  if x.1 < 4 then 0
  else if x.1 < 8 then 1
  else if x.1 < 12 then 2
  else if x.1 < 15 then 3
  else if x.1 < 18 then 4
  else 5

private def blockSet (i : Fin 6) : Finset (Fin 21) :=
  𝓇.filter           (fun x => blk x = i)

private lemma blockSet_card (i : Fin 6) :
    (blockSet i).card = if i.1 < 3 then 4 else 3 := by
  fin_cases i <;> decide

private noncomputable def ceM0Indep : IndepMatroid (Fin 21) :=
  IndepMatroid.ofFinite 𝔗              
    (fun I => I.encard ≤ 2 ∧ 𝔷         blk I)
    ⟨by simp, Set.injOn_empty _⟩
    (fun I J hJ hIJ => ⟨(Set.encard_le_encard hIJ).trans hJ.1, hJ.2.mono hIJ⟩)
    (fun I J hI hJ hlt => by
      have hIfin : I.Finite := 𝓉            I
      have hJfin : J.Finite := 𝓉            J
      have hJcard : J.ncard ≤ 2 := by
        rw [← ENat.natCast_le_natCast, ← encard_eq_coe_ncard hJfin]; exact hJ.1
      have hIcard : I.ncard < 2 := by omega
      by_cases hI0 : I = ∅
      · subst hI0
        obtain ⟨e, heJ⟩ := 𝓋                             (by omega : J.ncard ≠ 0)
        refine ⟨e, heJ, Set.notMem_empty e, ?_, ?_⟩
        · simp
        · simp [𝔧                  ]
      · have hI1 : I.ncard = 1 := by
          have := 𝔳             hIfin |>.mpr (𝓈.mpr                         hI0)
          omega
        have hJ2 : J.ncard = 2 := by omega
        obtain ⟨a, rfl⟩ := Set.ncard_eq_one.mp hI1
        obtain ⟨b, c, hbc, rfl⟩ := Set.ncard_eq_two.mp hJ2
        have hblk_bc : blk b ≠ blk c := fun h => hbc (hJ.2 (by simp) (by simp) h)
        by_cases hba : blk b = blk a
        · have hca : blk c ≠ blk a := by rw [← hba]; exact hblk_bc.symm
          have hcna : c ∉ ({a} : Set (Fin 21)) := by
            intro h; rw [𝓃                    ] at h; subst h; exact hca rfl
          refine ⟨c, by simp, hcna, ?_, ?_⟩
          · rw [𝓺                           hcna, 𝓥                   ]; norm_num
          · intro x hx y hy hxy
            simp only [𝒲                 , 𝓃                    ] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · rfl
            · exact absurd hxy hca
            · exact absurd hxy.symm hca
            · rfl
        · have hbna : b ∉ ({a} : Set (Fin 21)) := by
            intro h; rw [𝓃                    ] at h; subst h; exact hba rfl
          refine ⟨b, by simp, hbna, ?_, ?_⟩
          · rw [𝓺                           hbna, 𝓥                   ]; norm_num
          · intro x hx y hy hxy
            simp only [𝒲                 , 𝓃                    ] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · rfl
            · exact absurd hxy hba
            · exact absurd hxy.symm hba
            · rfl)
    (fun I _ => 𝓙               I)

private noncomputable def ceM0 : Matroid (Fin 21) := ceM0Indep.matroid

private noncomputable def ceM : Matroid (Fin 21) := ceM0.dual

private lemma ceM0_ground : ceM0.E = 𝓒        := rfl
private lemma ceM_ground : ceM.E = 𝓒        := rfl

private lemma ceM0_indep_iff (I : Set (Fin 21)) :
    ceM0.Indep I ↔ I.encard ≤ 2 ∧ 𝔷         blk I := by
  simp [ceM0, ceM0Indep]

private lemma ceM0_eRk (U : Set (Fin 21)) :
    ceM0.eRk U = if U = ∅ then 0 else if ∃ x ∈ U, ∃ y ∈ U, blk x ≠ blk y then 2 else 1 := by
  have : ceM0.Finite := ⟨𝔗              ⟩
  by_cases hU0 : U = ∅
  · subst hU0; simp
  · rw [if_neg hU0]
    by_cases h2 : ∃ x ∈ U, ∃ y ∈ U, blk x ≠ blk y
    · rw [if_pos h2]
      obtain ⟨x, hxU, y, hyU, hxy⟩ := h2
      have hne : x ≠ y := fun h => hxy (congrArg blk h)
      have hind : ceM0.Indep ({x, y} : Set (Fin 21)) := by
        rw [ceM0_indep_iff]
        refine ⟨by rw [𝔁               hne], ?_⟩
        intro a ha b hb hab
        simp only [𝒲                 , 𝓃                    ] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · exact absurd hab hxy
        · exact absurd hab.symm hxy
        · rfl
      have hbas : ceM0.IsBasis {x, y} U := by
        rw [Matroid.isBasis_iff (𝓙               U)]
        refine ⟨hind, Set.pair_subset hxU hyU, fun J hJ hxyJ hJU => ?_⟩
        have hJfin : J.Finite := 𝓉            J
        have hJle : J.ncard ≤ 2 := by
          rw [← ENat.natCast_le_natCast, ← encard_eq_coe_ncard hJfin]
          exact (ceM0_indep_iff J).mp hJ |>.1
        have hcard2 : ({x, y} : Set (Fin 21)).ncard = 2 := Set.ncard_pair hne
        exact 𝓸                            hxyJ (by omega) hJfin
      rw [← hbas.encard_eq_eRk, 𝔁               hne]
    · rw [if_neg h2]
      push Not at h2
      obtain ⟨x, hxU⟩ := 𝓈.mpr                         hU0
      have hind : ceM0.Indep ({x} : Set (Fin 21)) := by
        rw [ceM0_indep_iff]
        exact ⟨by simp, 𝔧                   _ _⟩
      have hbas : ceM0.IsBasis {x} U := by
        rw [Matroid.isBasis_iff (𝓙               U)]
        refine ⟨hind, Set.singleton_subset_iff.mpr hxU, fun J hJ hxJ hJU => ?_⟩
        have hJinj := (ceM0_indep_iff J).mp hJ |>.2
        ext y
        constructor
        · intro hy; exact hxJ hy
        · intro hy
          rw [𝓃                    ]
          exact hJinj hy (hxJ rfl) (h2 y (hJU hy) x hxU)
      rw [← hbas.encard_eq_eRk, 𝓥                   ]

private lemma ceM0_eRank : ceM0.eRank = 2 := by
  rw [Matroid.eRank_def, ceM0_ground, ceM0_eRk]
  have hne : (𝓒        : Set (Fin 21)) ≠ ∅ := Set.univ_nonempty.ne_empty
  have h2 : ∃ x ∈ (𝓒        : Set (Fin 21)), ∃ y ∈ (𝓒        : Set (Fin 21)), blk x ≠ blk y :=
    ⟨0, trivial, 4, trivial, by decide⟩
  rw [if_neg hne, if_pos h2]

private lemma ceM_finite : ceM.Finite := ⟨𝔗              ⟩

private lemma ceM_eRank : ceM.eRank = 19 := by
  have h := Matroid.eRank_add_eRank_dual ceM0
  change ceM0.eRank + ceM.eRank = ceM0.E.encard at h
  rw [ceM0_eRank, ceM0_ground] at h
  have h21 : (𝓒        : Set (Fin 21)).encard = 21 := by simp
  rw [h21] at h
  have htop : ceM.eRank ≠ ⊤ := by
    have : ceM.Finite := ceM_finite
    exact ceM.eRank_ne_top_iff.mpr inferInstance
  rw [← ENat.natCast_toNat htop] at h ⊢
  norm_cast at h ⊢
  omega

private lemma ceM_rk : rk ceM = 19 := by
  unfold rk; rw [ceM_eRank]; rfl

private lemma ceM_eRk (A : Set (Fin 21)) :
    ceM.eRk A + 2 = ceM0.eRk Aᶜ + A.encard := by
  have h := Matroid.eRk_dual_add_eRank ceM0 A (𝓙               A)
  change ceM.eRk A + ceM0.eRank = ceM0.eRk (ceM0.E \ A) + A.encard at h
  rw [ceM0_eRank, ceM0_ground, ← Set.compl_eq_univ_sdiff] at h
  exact h

private lemma ceM_isSimple : IsSimple ceM := by
  have : ceM.Finite := ceM_finite
  have hloop : ceM.Loopless := by
    rw [Matroid.loopless_iff_forall_isNonloop]
    intro e _
    rw [← Matroid.indep_singleton, Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_singleton e)]
    have h := ceM_eRk ({e} : Set (Fin 21))
    have h2 : ∃ x ∈ ({e} : Set (Fin 21))ᶜ, ∃ y ∈ ({e} : Set (Fin 21))ᶜ, blk x ≠ blk y := by
      by_cases h0 : (0 : Fin 21) = e
      · exact ⟨4, by simp [← h0], 8, by simp [← h0], by decide⟩
      · by_cases h4 : (4 : Fin 21) = e
        · exact ⟨0, by simp [h0], 8, by simp [← h4], by decide⟩
        · exact ⟨0, by simp [h0], 4, by simp [h4], by decide⟩
    have hne : ({e} : Set (Fin 21))ᶜ ≠ ∅ := by
      obtain ⟨x, hx, _⟩ := h2
      exact 𝓈.mp                         ⟨x, hx⟩
    rw [ceM0_eRk, if_neg hne, if_pos h2, 𝓥                   ] at h
    have htop : ceM.eRk {e} ≠ ⊤ := (Matroid.RankFinite.isRkFinite {e}).eRk_lt_top.ne
    rw [← ENat.natCast_toNat htop] at h ⊢
    rw [𝓥                   ]
    norm_cast at h ⊢
    omega
  refine ⟨hloop, fun e _ f _ hef => ?_⟩
  rw [Matroid.indep_iff_eRk_eq_encard_of_finite (𝓉            {e, f})]
  have h := ceM_eRk ({e, f} : Set (Fin 21))
  have h2 : ∃ x ∈ ({e, f} : Set (Fin 21))ᶜ, ∃ y ∈ ({e, f} : Set (Fin 21))ᶜ, blk x ≠ blk y := by
    have hsub : ∃ x ∈ (blockSet 0 : Set (Fin 21)), x ∉ ({e, f} : Set (Fin 21)) := by
      have hc : ((blockSet 0 \ {e, f} : Finset (Fin 21))).card ≥ 2 := by
        have h0 := blockSet_card 0
        simp at h0
        have hle2 : (({e, f} : Finset (Fin 21))).card ≤ 2 := 𝔥                 
        have hs := 𝔏                                (blockSet 0) {e, f}
        have hinter : (blockSet 0 ∩ {e, f}).card ≤ 2 :=
          (𝒶                   𝔘                        ).trans hle2
        omega
      obtain ⟨x, hx⟩ := 𝒱.mp               (by omega : 0 < (blockSet 0 \ {e, f}).card)
      have hx' := 𝓰.mp                hx
      exact ⟨x, hx'.1, by simpa using hx'.2⟩
    have hsub1 : ∃ y ∈ (blockSet 1 : Set (Fin 21)), y ∉ ({e, f} : Set (Fin 21)) := by
      have hc : ((blockSet 1 \ {e, f} : Finset (Fin 21))).card ≥ 2 := by
        have h1 := blockSet_card 1
        simp at h1
        have hle2 : (({e, f} : Finset (Fin 21))).card ≤ 2 := 𝔥                 
        have hs := 𝔏                                (blockSet 1) {e, f}
        have hinter : (blockSet 1 ∩ {e, f}).card ≤ 2 :=
          (𝒶                   𝔘                        ).trans hle2
        omega
      obtain ⟨y, hy⟩ := 𝒱.mp               (by omega : 0 < (blockSet 1 \ {e, f}).card)
      have hy' := 𝓰.mp                hy
      exact ⟨y, hy'.1, by simpa using hy'.2⟩
    obtain ⟨x, hx0, hxn⟩ := hsub
    obtain ⟨y, hy1, hyn⟩ := hsub1
    have hbx : blk x = 0 := (𝒜.mp                 hx0).2
    have hby : blk y = 1 := (𝒜.mp                 hy1).2
    refine ⟨x, hxn, y, hyn, by rw [hbx, hby]; decide⟩
  have hne : ({e, f} : Set (Fin 21))ᶜ ≠ ∅ := by
    obtain ⟨x, hx, _⟩ := h2
    exact 𝓈.mp                         ⟨x, hx⟩
  rw [ceM0_eRk, if_neg hne, if_pos h2, 𝔁               hef] at h
  have htop : ceM.eRk {e, f} ≠ ⊤ := (Matroid.RankFinite.isRkFinite {e, f}).eRk_lt_top.ne
  rw [← ENat.natCast_toNat htop] at h ⊢
  rw [𝔁               hef]
  norm_cast at h ⊢
  omega

-- Complement of a set in Fin 21 as Finset and its block properties

private def isFlatU (U : Finset (Fin 21)) : Prop :=
  U = ∅ ∨
  ((U.image blk).card = 1 ∧ 2 ≤ U.card) ∨
  (2 ≤ (U.image blk).card ∧ ∀ j : Fin 6, (U.filter (fun x => blk x ≠ j)).card ≠ 1)

private lemma ceM_flatRk_of_compl (U : Finset (Fin 21)) :
    flatRk ceM ((U : Set (Fin 21))ᶜ) =
      if U = ∅ then 19
      else if (U.image blk).card = 1 then 20 - U.card
      else 21 - U.card := by
  have : ceM.Finite := ceM_finite
  have h := ceM_eRk ((U : Set (Fin 21))ᶜ)
  rw [compl_compl] at h
  have hcard_c : ((U : Set (Fin 21))ᶜ).encard = ((21 - U.card : ℕ) : ℕ∞) := by
    have hset : ((U : Set (Fin 21))ᶜ) = ((𝓇           \ U : Finset (Fin 21)) : Set (Fin 21)) := by
      ext x; simp
    rw [hset, Set.encard_coe_eq_coe_finsetCard _,
      𝓷                           (𝓔                  U), 𝔨               , Fintype.card_fin]
  have htop : ceM.eRk ((U : Set (Fin 21))ᶜ) ≠ ⊤ :=
    (Matroid.RankFinite.isRkFinite _).eRk_lt_top.ne
  have hUle : U.card ≤ 21 := by
    have := 𝔅                   U; simpa using this
  rw [hcard_c, eRk_eq_coe_flatRk ceM_finite, ceM0_eRk] at h
  by_cases hU0 : U = ∅
  · subst hU0
    simp only [𝕥               , ↓reduceIte, 𝓚                , 𝔴           ] at h ⊢
    norm_cast at h
    omega
  · have hUne : (U : Set (Fin 21)) ≠ ∅ := by simpa using hU0
    rw [if_neg hU0]
    rw [if_neg hUne] at h
    by_cases himg : (U.image blk).card = 1
    · rw [if_pos himg]
      have hno2 : ¬ ∃ x ∈ (U : Set (Fin 21)), ∃ y ∈ (U : Set (Fin 21)), blk x ≠ blk y := by
        rintro ⟨x, hx, y, hy, hxy⟩
        have h1 : blk x ∈ U.image blk := 𝓊                       blk hx
        have h2 : blk y ∈ U.image blk := 𝓊                       blk hy
        obtain ⟨b, hb⟩ := 𝒾.mp                  himg
        rw [hb, 𝒿                   ] at h1 h2
        exact hxy (h1.trans h2.symm)
      rw [if_neg hno2] at h
      have hUpos : 1 ≤ U.card := 𝒱.mpr               (𝒦.mpr                            hU0)
      have h' : flatRk ceM (U : Set (Fin 21))ᶜ + 2 = 1 + (21 - U.card) := by exact_mod_cast h
      omega
    · rw [if_neg himg]
      have himg_gt1 : 1 < (U.image blk).card := by
        have hpos : 0 < (U.image blk).card :=
          𝒱.mpr               (𝕞.mpr                     (𝒦.mpr                            hU0))
        omega
      have hyes2 : ∃ x ∈ (U : Set (Fin 21)), ∃ y ∈ (U : Set (Fin 21)), blk x ≠ blk y := by
        rw [𝔜                     ] at himg_gt1
        obtain ⟨b1, b2, hb1, hb2, hne⟩ := himg_gt1
        obtain ⟨x, hx, rfl⟩ := 𝒴.mp                hb1
        obtain ⟨y, hy, rfl⟩ := 𝒴.mp                hb2
        exact ⟨x, hx, y, hy, hne⟩
      rw [if_pos hyes2] at h
      have h' : flatRk ceM (U : Set (Fin 21))ᶜ + 2 = 2 + (21 - U.card) := by exact_mod_cast h
      omega

private lemma ceM_isFlat_iff_compl (U : Finset (Fin 21)) :
    ceM.IsFlat ((U : Set (Fin 21))ᶜ) ↔ isFlatU U := by
  rw [isFlat_iff_flatRk_lt ceM_finite, ceM_ground]
  simp only [𝓙              , true_and]
  have hins : ∀ e ∈ (𝓒        : Set (Fin 21)) \ (U : Set (Fin 21))ᶜ,
      insert e ((U : Set (Fin 21))ᶜ) = (((U.erase e : Finset (Fin 21)) : Set (Fin 21))ᶜ) := by
    intro e he
    ext x
    simp only [𝒲                 , 𝔭                , 𝓪             , 𝒹               ]
    by_cases hxe : x = e
    · subst hxe; simp
    · simp [hxe]
  constructor
  · intro hgt
    by_cases hU0 : U = ∅
    · exact Or.inl hU0
    · right
      by_cases himg : (U.image blk).card = 1
      · left
        refine ⟨himg, ?_⟩
        by_contra hlt2
        have hU1 : U.card = 1 := by
          have := 𝒱.mpr               (𝒦.mpr                            hU0)
          omega
        obtain ⟨e, he⟩ := 𝒾.mp                  hU1
        have hemem : e ∈ (𝓒        : Set (Fin 21)) \ (U : Set (Fin 21))ᶜ := by
          simp [he]
        have hrk := hgt e hemem
        rw [hins e hemem, ceM_flatRk_of_compl, ceM_flatRk_of_compl] at hrk
        have hUe : U.erase e = ∅ := by rw [he]; simp
        rw [hUe, if_pos rfl, if_neg hU0, if_pos himg, hU1] at hrk
        omega
      · right
        have himg_ge2 : 2 ≤ (U.image blk).card := by
          have := 𝒱.mpr               (𝓆                     (𝒦.mpr                            hU0) blk)
          omega
        refine ⟨himg_ge2, fun j heq1 => ?_⟩
        obtain ⟨e, he_filt⟩ := 𝒾.mp                  heq1
        have heU : e ∈ U := by
          have : e ∈ U.filter (fun x => blk x ≠ j) := by rw [he_filt]; simp
          exact (𝒜.mp                 this).1
        have hemem : e ∈ (𝓒        : Set (Fin 21)) \ (U : Set (Fin 21))ᶜ := by
          simp [heU]
        have hrk := hgt e hemem
        rw [hins e hemem, ceM_flatRk_of_compl, ceM_flatRk_of_compl] at hrk
        have hUe0 : U.erase e ≠ ∅ := by
          intro h
          have h1 : U.card ≤ 1 := by
            have := 𝓂                        heU
            rw [h, 𝓚                ] at this
            omega
          have : (U.image blk).card ≤ 1 := (𝓲                   ).trans h1
          omega
        have hUe_img : ((U.erase e).image blk).card = 1 := by
          have hsub : (U.erase e).image blk ⊆ {j} := by
            intro b hb
            obtain ⟨x, hx, rfl⟩ := 𝒴.mp                hb
            have hx' := 𝒹.mp                hx
            by_contra hxj
            have hmemf : x ∈ U.filter (fun y => blk y ≠ j) :=
              𝒜.mpr                 ⟨hx'.2, fun h => hxj (by simp [h])⟩
            rw [he_filt, 𝒿                   ] at hmemf
            exact hx'.1 hmemf
          have hpos : 0 < ((U.erase e).image blk).card :=
            𝒱.mpr               (𝓆                     (𝒦.mpr                            hUe0) blk)
          have hle1 : ((U.erase e).image blk).card ≤ 1 :=
            (𝒶                   hsub).trans (by simp)
          omega
        rw [if_neg hUe0, if_pos hUe_img, if_neg hU0, if_neg himg,
          𝓂                        heU] at hrk
        have hUpos : 1 ≤ U.card := 𝒱.mpr               ⟨e, heU⟩
        omega
  · intro hflat e he
    have heU : e ∈ U := by simpa using he
    rw [hins e he, ceM_flatRk_of_compl, ceM_flatRk_of_compl]
    have hUpos : 1 ≤ U.card := 𝒱.mpr               ⟨e, heU⟩
    have hUle21 : U.card ≤ 21 := by have := 𝔅                   U; simpa using this
    rcases hflat with rfl | ⟨himg, hU2⟩ | ⟨himg2, hno1⟩
    · simp at heU
    · rw [if_neg (𝒦.mp                            ⟨e, heU⟩), if_pos himg]
      have hUe_ne : U.erase e ≠ ∅ := by
        intro h
        have := 𝓂                        heU
        rw [h, 𝓚                ] at this
        omega
      have hUe_img : ((U.erase e).image blk).card = 1 := by
        have hle : ((U.erase e).image blk).card ≤ (U.image blk).card :=
          𝒶                   (𝕜                         (𝕢                   e U))
        have hpos : 0 < ((U.erase e).image blk).card :=
          𝒱.mpr               (𝓆                     (𝒦.mpr                            hUe_ne) blk)
        omega
      have hUle4 : U.card ≤ 4 := by
        obtain ⟨i, hi⟩ := 𝒾.mp                  himg
        have hsub : U ⊆ blockSet i := fun x hx =>
          𝒜.mpr                 ⟨𝓿               _, by
            have := 𝓊                       blk hx
            rwa [hi, 𝒿                   ] at this⟩
        have := 𝒶                   hsub
        rw [blockSet_card] at this
        split_ifs at this <;> omega
      rw [if_neg hUe_ne, if_pos hUe_img, 𝓂                        heU]
      omega
    · have hUe_ne : U.erase e ≠ ∅ := by
        intro h
        have hc := 𝓂                        heU
        rw [h, 𝓚                ] at hc
        have : (U.image blk).card ≤ 1 := 𝓲.trans                    (by omega)
        omega
      have himg_ne1 : (U.image blk).card ≠ 1 := by omega
      have hUe_ne1 : ((U.erase e).image blk).card ≠ 1 := by
        intro h1
        obtain ⟨j, hj⟩ := 𝒾.mp                  h1
        have hfilt_eq : U.filter (fun x => blk x ≠ j) = {e} := by
          ext x
          simp only [𝒜                , 𝒿                   ]
          constructor
          · rintro ⟨hxU, hxj⟩
            by_contra hxe
            have hmem : blk x ∈ (U.erase e).image blk :=
              𝓊                       blk (𝒹.mpr                ⟨hxe, hxU⟩)
            rw [hj, 𝒿                   ] at hmem
            exact hxj hmem
          · intro hxe0
            rw [hxe0]
            refine ⟨heU, fun h => ?_⟩
            have hsub : U.image blk ⊆ {j} := by
              intro b hb
              obtain ⟨x, hxU, rfl⟩ := 𝒴.mp                hb
              by_cases hxe : x = e
              · rw [hxe, h]; simp
              · have hmem : blk x ∈ (U.erase e).image blk :=
                  𝓊                       blk (𝒹.mpr                ⟨hxe, hxU⟩)
                rwa [hj] at hmem
            have : (U.image blk).card ≤ 1 := (𝒶                   hsub).trans (by simp)
            omega
        apply hno1 j
        rw [hfilt_eq, 𝔟                    ]
      rw [if_neg hUe_ne, if_neg hUe_ne1, if_neg (𝒦.mp                            ⟨e, heU⟩),
        if_neg himg_ne1, 𝓂                        heU]
      omega

-- Restricting ceM to proper flats

private lemma ceM_restrict_multi_block (U : Finset (Fin 21)) (hge2 : 2 ≤ (U.image blk).card) :
    ceM.restrict ((U : Set (Fin 21))ᶜ) = Matroid.freeOn ((U : Set (Fin 21))ᶜ) := by
  apply Matroid.ext_indep
  · rfl
  · intro I _
    rw [Matroid.restrict_indep_iff, Matroid.freeOn_indep_iff]
    have : ceM.Finite := ceM_finite
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite (𝓉            I)]
    constructor
    · exact fun h => h.2
    · intro hIU
      refine ⟨?_, hIU⟩
      have hsub : (U : Set (Fin 21)) ⊆ Iᶜ := fun x hx hxI => absurd hx (by simpa using hIU hxI)
      have h2 : ∃ x ∈ Iᶜ, ∃ y ∈ Iᶜ, blk x ≠ blk y := by
        have hgt1 : 1 < (U.image blk).card := by omega
        rw [𝔜                     ] at hgt1
        obtain ⟨b1, b2, hb1, hb2, hne⟩ := hgt1
        obtain ⟨x, hx, rfl⟩ := 𝒴.mp                hb1
        obtain ⟨y, hy, rfl⟩ := 𝒴.mp                hb2
        exact ⟨x, hsub hx, y, hsub hy, hne⟩
      have hne : Iᶜ ≠ ∅ := by
        obtain ⟨x, hx, _⟩ := h2; exact 𝓈.mp                         ⟨x, hx⟩
      have h := ceM_eRk I
      rw [ceM0_eRk, if_neg hne, if_pos h2] at h
      have htop : ceM.eRk I ≠ ⊤ := (Matroid.RankFinite.isRkFinite I).eRk_lt_top.ne
      have hItop : I.encard ≠ ⊤ := (𝓉            I).encard_lt_top.ne
      rw [← ENat.natCast_toNat htop, ← ENat.natCast_toNat hItop] at h ⊢
      norm_cast at h ⊢
      omega

private lemma ceM_restrict_single_block (U : Finset (Fin 21)) (i : Fin 6)
    (hUsub : ∀ x ∈ U, blk x = i) (hUne : U.Nonempty) :
    invKL (ceM.restrict ((U : Set (Fin 21))ᶜ)) =
      if i.1 < 3 then polyFromList unifQ17List else polyFromList unifQ18List := by
  let C : Set (Fin 21) := ((blockSet i : Set (Fin 21))ᶜ)
  let T : Set (Fin 21) := (((blockSet i \ U : Finset (Fin 21)) : Set (Fin 21)))
  have hCfin : C.Finite := 𝓉            C
  have hCcard : C.ncard = if i.1 < 3 then 17 else 18 := by
    have hset : C = ((𝓇           \ blockSet i : Finset (Fin 21)) : Set (Fin 21)) := by
      ext x; simp [C]
    rw [hset, 𝒸                   , 𝓷                           (𝓔                  _),
      𝔨               , Fintype.card_fin, blockSet_card]
    split_ifs <;> omega
  have hC2 : 2 ≤ C.ncard := by rw [hCcard]; split_ifs <;> omega
  have hRfin : (ceM.restrict ((U : Set (Fin 21))ᶜ)).Finite := ⟨𝓉            _⟩
  have hRE : (ceM.restrict ((U : Set (Fin 21))ᶜ)).E = C ∪ T := by
    rw [Matroid.restrict_ground_eq]
    ext x
    simp only [C, T, 𝔭                , 𝓪             , 𝓜            , 𝓰               ,
      blockSet, 𝒜                , 𝓿              , true_and]
    constructor
    · intro hxU
      by_cases hbx : blk x = i
      · exact Or.inr ⟨hbx, hxU⟩
      · exact Or.inl hbx
    · rintro (hbx | ⟨_, hxU⟩)
      · exact fun hxU => hbx (hUsub x hxU)
      · exact hxU
  have hdisj : Disjoint C T := by
    rw [𝓭                ]
    intro x hxC hxT
    exact hxC (𝓰.mp                hxT).1
  have hInd : ∀ I, (ceM.restrict ((U : Set (Fin 21))ᶜ)).Indep I ↔ I ⊆ C ∪ T ∧ ¬ C ⊆ I := by
    intro I
    rw [Matroid.restrict_indep_iff, ← hRE, Matroid.restrict_ground_eq]
    have : ceM.Finite := ceM_finite
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite (𝓉            I)]
    have heq : ∀ hIU : I ⊆ (U : Set (Fin 21))ᶜ,
        (ceM.eRk I = I.encard ↔ ¬ C ⊆ I) := by
      intro hIU
      have h := ceM_eRk I
      have hUsubI : (U : Set (Fin 21)) ⊆ Iᶜ := fun x hx hxI => absurd hx (by simpa using hIU hxI)
      have hIne : Iᶜ ≠ ∅ := by
        obtain ⟨u, hu⟩ := hUne
        exact 𝓈.mp                         ⟨u, hUsubI hu⟩
      have htop : ceM.eRk I ≠ ⊤ := (Matroid.RankFinite.isRkFinite I).eRk_lt_top.ne
      have hItop : I.encard ≠ ⊤ := (𝓉            I).encard_lt_top.ne
      rw [ceM0_eRk, if_neg hIne] at h
      by_cases hCI : C ⊆ I
      · have hno2 : ¬ ∃ x ∈ Iᶜ, ∃ y ∈ Iᶜ, blk x ≠ blk y := by
          rintro ⟨x, hx, y, hy, hxy⟩
          have hx' : x ∈ blockSet i := by
            by_contra hxn
            exact hx (hCI (by simpa [C] using hxn))
          have hy' : y ∈ blockSet i := by
            by_contra hyn
            exact hy (hCI (by simpa [C] using hyn))
          exact hxy ((𝒜.mp                 hx').2.trans (𝒜.mp                 hy').2.symm)
        rw [if_neg hno2] at h
        refine iff_of_false ?_ (fun hn => hn hCI)
        intro heq'
        rw [heq', ← ENat.natCast_toNat hItop] at h
        norm_cast at h
        omega
      · have hyes2 : ∃ x ∈ Iᶜ, ∃ y ∈ Iᶜ, blk x ≠ blk y := by
          rw [Set.not_subset] at hCI
          obtain ⟨x, hxC, hxI⟩ := hCI
          obtain ⟨u, hu⟩ := hUne
          refine ⟨x, hxI, u, hUsubI hu, ?_⟩
          have hbx : blk x ≠ i := by simpa [C, blockSet] using hxC
          rw [hUsub u hu]
          exact hbx
        rw [if_pos hyes2] at h
        refine iff_of_true ?_ hCI
        rw [← ENat.natCast_toNat htop, ← ENat.natCast_toNat hItop] at h ⊢
        norm_cast at h ⊢
        omega
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, (heq h2).mp h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨(heq h1).mpr h2, h1⟩
  have hinv := invKL_circuitPlusFree T.ncard (ceM.restrict ((U : Set (Fin 21))ᶜ)) C T
    hCfin hC2 hRfin hRE hdisj rfl hInd
  rw [hinv]
  split_ifs at hCcard ⊢ <;> exact invKL_circuitOn_list _ _ _ _
    (by simp [hCcard, unifQ17List, unifQ18List]) (by rw [hCcard]; decide +kernel)

-- Mobius invariant for ceM

private def crossPairs (U : Finset (Fin 21)) : ℕ :=
  ((U ×ˢ U).filter (fun p => p.1 < p.2 ∧ blk p.1 ≠ blk p.2)).card

private def pAbs (U : Finset (Fin 21)) : ℤ :=
  (-1 : ℤ) ^ U.card * (1 - (U.card : ℤ) + (crossPairs U : ℤ))

private lemma pAbs_empty : pAbs ∅ = 1 := by
  simp [pAbs, crossPairs]

private lemma pAbs_singleton (e : Fin 21) : pAbs {e} = 0 := by
  simp [pAbs, crossPairs]

private lemma pAbs_single_block (U : Finset (Fin 21)) (i : Fin 6) (hU : ∀ x ∈ U, blk x = i) :
    pAbs U = (-1 : ℤ) ^ U.card * (1 - (U.card : ℤ)) := by
  have hcp : crossPairs U = 0 := by
    rw [crossPairs, 𝕨                  , 𝕡                         ]
    intro p hp
    have hp' := 𝔤.mp                  hp
    simp [(hU p.1 hp'.1).trans (hU p.2 hp'.2).symm]
  simp [pAbs, hcp]

private lemma pAbs_nonflat_zero (U : Finset (Fin 21)) (_ : 2 ≤ (U.image blk).card)
    (j : Fin 6) (heq1 : (U.filter (fun x => blk x ≠ j)).card = 1) :
    pAbs U = 0 := by
  obtain ⟨e, he_filt⟩ := 𝒾.mp                  heq1
  have heU : e ∈ U := by
    have : e ∈ U.filter (fun x => blk x ≠ j) := by rw [he_filt]; simp
    exact (𝒜.mp                 this).1
  have hej : blk e ≠ j := by
    have : e ∈ U.filter (fun x => blk x ≠ j) := by rw [he_filt]; simp
    exact (𝒜.mp                 this).2
  have hother : ∀ x ∈ U.erase e, blk x = j := by
    intro x hx
    have hx' := 𝒹.mp                hx
    by_contra hxj
    have hmem : x ∈ U.filter (fun y => blk y ≠ j) := 𝒜.mpr                 ⟨hx'.2, hxj⟩
    rw [he_filt, 𝒿                   ] at hmem
    exact hx'.1 hmem
  have hcp_eq : (U ×ˢ U).filter (fun p => p.1 < p.2 ∧ blk p.1 ≠ blk p.2) =
      (U.erase e).image (fun x => if x < e then (x, e) else (e, x)) := by
    ext p
    simp only [𝒜                , 𝔤                 , 𝒴               , 𝒹               ]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, hlt, hblk⟩
      by_cases h1e : p.1 = e
      · refine ⟨p.2, ⟨ne_of_gt (h1e ▸ hlt), hp2⟩, ?_⟩
        have hnot : ¬ p.2 < e := by omega
        simp [hnot, h1e, Prod.ext_iff]
      · by_cases h2e : p.2 = e
        · refine ⟨p.1, ⟨h1e, hp1⟩, ?_⟩
          have hlt' : p.1 < e := by omega
          simp [hlt', h2e, Prod.ext_iff]
        · exact absurd ((hother p.1 (𝒹.mpr                ⟨h1e, hp1⟩)).trans
            (hother p.2 (𝒹.mpr                ⟨h2e, hp2⟩)).symm) hblk
    · rintro ⟨x, ⟨hxe, hxU⟩, rfl⟩
      have hxj : blk x = j := hother x (𝒹.mpr                ⟨hxe, hxU⟩)
      split_ifs with hlt
      · exact ⟨⟨hxU, heU⟩, hlt, by rw [hxj]; exact hej.symm⟩
      · exact ⟨⟨heU, hxU⟩, lt_of_le_of_ne (not_lt.mp hlt) hxe.symm, by rw [hxj]; exact hej⟩
  have hcp_card : crossPairs U = U.card - 1 := by
    rw [crossPairs, hcp_eq, 𝕧                         , 𝓂                        heU]
    intro x hx y hy heq
    have hx' := 𝒹.mp                hx
    have hy' := 𝒹.mp                hy
    dsimp only at heq
    split_ifs at heq with h1 h2
    · exact (Prod.ext_iff.mp heq).1
    · exact absurd ((Prod.ext_iff.mp heq).1) hx'.1
    · exact absurd ((Prod.ext_iff.mp heq).1.symm) hy'.1
    · exact (Prod.ext_iff.mp heq).2
  have hpos : 1 ≤ U.card := 𝒱.mpr               ⟨e, heU⟩
  simp only [pAbs, hcp_card]
  have hcast : ((U.card - 1 : ℕ) : ℤ) = (U.card : ℤ) - 1 := by omega
  rw [hcast]
  ring

open Finset in
private lemma sum_cross {R : Type*} [CommRing R] (x : R) (s : Finset (Fin 21)) :
    ∑ t ∈ s.powerset, x ^ t.card * (crossPairs t : R) =
      ∑ p ∈ (univ ×ˢ univ).filter (fun p : Fin 21 × Fin 21 => p.1 < p.2 ∧ blk p.1 ≠ blk p.2),
        if {p.1, p.2} ⊆ s then x ^ 2 * (1 + x) ^ (s.card - 2) else 0 := by
  convert sumK x s _ fun p : Fin 21 × Fin 21 => {p.1, p.2} using 3 with t _ p hp
  · unfold crossPairs; congr 2; ext; simp [𝕛                       ]; tauto
  · simp at hp; rw [𝔩                hp.1.ne]

private lemma sum_powerset_pAbs (U : Finset (Fin 21)) (hflat : isFlatU U) (hUne : U.Nonempty) :
    ∑ V ∈ U.powerset, pAbs V = 0 := by
  have h2 : 2 ≤ U.card := by
    rcases hflat with h0 | ⟨_, h⟩ | ⟨h, _⟩
    · exact absurd h0 hUne.ne_empty
    · exact h
    · exact h.trans 𝓲                   
  simp only [pAbs, mul_add, mul_sub, mul_one, 𝓽                     , 𝓼                     ,
    𝔇                                   , sum_card, sum_cross, if_neg hUne.ne_empty]
  simp only [add_neg_cancel, zero_pow (by omega : U.card - 1 ≠ 0), mul_zero, sub_zero, zero_add]
  refine 𝓨                  fun p hp => ?_
  refine ite_eq_right_iff.2 fun h => ?_
  rw [zero_pow, mul_zero]
  intro h2'
  simp only [𝒜                ] at hp
  have hU := (𝓱                              h (by rw [𝔩                hp.2.1.ne]; omega)).symm
  rcases hflat with h0 | ⟨h1, _⟩ | ⟨_, hno⟩
  · exact hUne.ne_empty h0
  · obtain ⟨b, hb⟩ := 𝒾.1                  h1
    have := 𝕝.1                       hb.le
    simp_all
  · exact hno (blk p.1) (by rw [hU]; simp [𝕠                   , 𝕟                      , hp.2.2.symm])

private lemma ceM_mobius_eq_pAbs :
    ∀ (n : ℕ) (U : Finset (Fin 21)), isFlatU U → U.card = n →
      mobius ceM ((U : Set (Fin 21))ᶜ) 𝓒        = pAbs U := by
  intro n
  induction n using 𝓓                       with
  | h n ih =>
    intro U hflat hcard
    have hMfin := ceM_finite
    have hFflat : ceM.IsFlat ((U : Set (Fin 21))ᶜ) := (ceM_isFlat_iff_compl U).mpr hflat
    have htop_flat : ceM.IsFlat (𝓒        : Set (Fin 21)) := by
      rw [← ceM_ground]; exact ceM.ground_isFlat
    by_cases hU0 : U = ∅
    · subst hU0
      rw [pAbs_empty, mobius]
      simp [hMfin, htop_flat]
    · have hFne : ((U : Set (Fin 21))ᶜ) ≠ 𝓒        := by
        intro heq
        apply hU0
        ext x
        have := 𝓖.mp           heq x
        simpa using this
      rw [mobius]
      simp only [hMfin, hFflat, htop_flat, 𝓙              , and_self, ↓reduceDIte, hFne, ↓reduceIte]
      rw [𝓫                 _ (fun H => mobius ceM H 𝓒       )]
      have hfilt : (flats ceM).filter (fun H => ((U : Set (Fin 21))ᶜ) ⊂ H ∧ H ⊆ 𝓒       ) =
          (U.powerset.filter (fun V => V ≠ U ∧ isFlatU V)).image (fun V : Finset (Fin 21) => ((V : Set (Fin 21))ᶜ)) := by
        ext H
        simp only [𝒜                , mem_flats_iff hMfin, 𝒴               , 𝒪                  ]
        constructor
        · rintro ⟨hHflat, hUH, _⟩
          have hHfin : (Hᶜ : Set (Fin 21)).Finite := 𝓉            _
          refine ⟨hHfin.toFinset, ⟨?_, ?_, ?_⟩, ?_⟩
          · intro x hx
            rw [𝔔                      ] at hx
            by_contra hxU
            exact hx (hUH.subset hxU)
          · intro heq
            apply hUH.ne
            rw [← compl_compl H]
            congr 1
            ext x
            simpa using (𝔮.mp              heq x).symm
          · rw [← ceM_isFlat_iff_compl]
            convert hHflat using 1
            ext x; simp
          · ext x; simp
        · rintro ⟨V, ⟨hVU, hVne, hVflat⟩, rfl⟩
          refine ⟨(ceM_isFlat_iff_compl V).mpr hVflat, ⟨?_, 𝓙               _⟩⟩
          rw [𝒵                        ]
          refine ⟨fun x hx hV => hx (hVU hV), ?_⟩
          intro heq
          apply hVne
          ext x
          have := 𝓖.mp           heq x
          exact not_iff_not.mp (by simpa using this.symm)
      rw [hfilt, 𝓑               ]
      · have hterm : ∀ V ∈ U.powerset.filter (fun V => V ≠ U ∧ isFlatU V),
            mobius ceM ((V : Set (Fin 21))ᶜ) 𝓒        = pAbs V := by
          intro V hV
          have hmem := 𝒜.mp                 hV
          have hVU := 𝒪.mp                   hmem.1
          have hlt : V.card < n := by
            rw [← hcard]
            exact 𝕦                   (𝕘.mpr                            ⟨hVU, hmem.2.1⟩)
          exact ih V.card hlt V hmem.2.2 rfl
        rw [𝒳                rfl hterm]
        -- Note pAbs V = 0 on all non-flat V in U.powerset!
        have hzero : ∀ V ∈ U.powerset, ¬ isFlatU V → pAbs V = 0 := by
          intro V _ hVnf
          simp only [isFlatU, not_or, not_and, not_forall, not_not] at hVnf
          rcases hVnf with ⟨hVne, h1, h2⟩
          by_cases himg : (V.image blk).card = 1
          · have hVlt2 : V.card < 2 := 𝔰                (h1 himg)
            have hV1 : V.card = 1 := by
              have := 𝒱.mpr               (𝒦.mpr                            hVne)
              omega
            obtain ⟨e, rfl⟩ := 𝒾.mp                  hV1
            exact pAbs_singleton e
          · have himg2 : 2 ≤ (V.image blk).card := by
              have := 𝒱.mpr               (𝓆                     (𝒦.mpr                            hVne) blk)
              omega
            obtain ⟨j, hj⟩ := h2 himg2
            exact pAbs_nonflat_zero V himg2 j hj
        have hfull := sum_powerset_pAbs U hflat (𝒦.mpr                            hU0)
        have hsplit_sum : (∑ V ∈ U.powerset.filter (fun V => V ≠ U ∧ isFlatU V), pAbs V) + pAbs U =
            ∑ V ∈ U.powerset, pAbs V := by
          have hsub : U.powerset.filter (fun V => V ≠ U ∧ isFlatU V) =
              (U.powerset.filter isFlatU).erase U := by
            ext V; simp only [𝒜                , 𝒹               , 𝒪                  ]; tauto
          rw [hsub]
          have hUin : U ∈ U.powerset.filter isFlatU :=
            𝒜.mpr                 ⟨𝒪.mpr                   Finset.Subset.rfl, hflat⟩
          rw [𝕗                       hUin]
          have hfilt_eq : (∑ V ∈ U.powerset.filter isFlatU, pAbs V) = ∑ V ∈ U.powerset, pAbs V := by
            rw [← 𝕖                                    U.powerset isFlatU]
            have hz : (∑ V ∈ U.powerset.filter (fun V => ¬ isFlatU V), pAbs V) = 0 :=
              𝓨                  fun V hV =>
                hzero V (𝒜.mp                 hV).1 (𝒜.mp                 hV).2
            rw [hz, add_zero]
          rw [hfilt_eq]
          ring
        have hzero_sum : (∑ V ∈ U.powerset.filter (fun V => V ≠ U ∧ isFlatU V), pAbs V) + pAbs U = 0 :=
          hsplit_sum.trans hfull
        rw [neg_eq_iff_add_eq_zero]
        exact hzero_sum
      · intro A _ B _ heq
        ext x
        have := 𝓖.mp           heq x
        exact not_iff_not.mp (by simpa using this)

-- Global algebraic collapse of X^2 * RPoly ceM

private def ceRList : List ℤ :=
  [0, 1288, 17190, 115500, 506889, 1607520, 3881814, 7358960, 11156964, 13673712, 13744874,
    11389626, 7709364, 4205460, 1822689, 613548, 154717, 27513, 3078, 163]

private noncomputable def ceSAll : Finset (Finset (Fin 21)) :=
  (𝓇           : Finset (Fin 21)).powerset.filter (fun U => U ≠ ∅ ∧ isFlatU U)

private noncomputable def ceS1 : Finset (Finset (Fin 21)) :=
  ceSAll.filter (fun U => (U.image blk).card = 1)

private noncomputable def ceS2 : Finset (Finset (Fin 21)) :=
  ceSAll.filter (fun U => (U.image blk).card ≠ 1)

private lemma mem_ceSAll (U : Finset (Fin 21)) : U ∈ ceSAll ↔ U ≠ ∅ ∧ isFlatU U := by
  rw [ceSAll, 𝒜                , 𝒪                  ]
  exact ⟨fun h => h.2, fun h => ⟨𝓔                  _, h⟩⟩

private lemma mem_ceS1 (U : Finset (Fin 21)) :
    U ∈ ceS1 ↔ (U ≠ ∅ ∧ isFlatU U) ∧ (U.image blk).card = 1 := by
  rw [ceS1, 𝒜                , mem_ceSAll]

private lemma mem_ceS2 (U : Finset (Fin 21)) :
    U ∈ ceS2 ↔ (U ≠ ∅ ∧ isFlatU U) ∧ (U.image blk).card ≠ 1 := by
  rw [ceS2, 𝒜                , mem_ceSAll]

private noncomputable def ceSRem : Finset (Finset (Fin 21)) :=
  (𝓇           : Finset (Fin 21)).powerset.filter (fun U => U ≠ ∅ ∧ U ∉ ceSAll)

private lemma mem_ceSRem (U : Finset (Fin 21)) : U ∈ ceSRem ↔ U ≠ ∅ ∧ U ∉ ceSAll := by
  rw [ceSRem, 𝒜                , 𝒪                  ]
  exact ⟨fun h => h.2, fun h => ⟨𝓔                  _, h⟩⟩

private lemma crossPairs_univ : ((𝓇           ×ˢ 𝓇          ).filter fun p : Fin 21 × Fin 21 =>
    p.1 < p.2 ∧ blk p.1 ≠ blk p.2).card = 183 := by decide +kernel

private lemma ce_sum (s : Finset (Fin 21)) :
    (∑ U ∈ s.powerset, 𝒥            ((-1 : ℤ) ^ U.card * pAbs U) * 𝒞            ^ U.card) =
      (𝒞            + 1 : Polynomial ℤ) ^ s.card - (s.card : Polynomial ℤ) * 𝒞            * (1 + 𝒞           ) ^ (s.card - 1) +
      ∑ p ∈ (𝓇           ×ˢ 𝓇          ).filter (fun p : Fin 21 × Fin 21 => p.1 < p.2 ∧ blk p.1 ≠ blk p.2),
        if {p.1, p.2} ⊆ s then 𝒞            ^ 2 * (1 + 𝒞           ) ^ (s.card - 2) else 0 := by
  rw [← sum_cross, ← sum_card, ← 𝕓                            , ← 𝓼                     ,
    ← 𝓽                     ]
  refine 𝒳                rfl fun U _ => ?_
  simp [pAbs, ← mul_assoc, ← mul_pow]; ring

private lemma ce_global_sum :
    (∑ U ∈ (𝓇           : Finset (Fin 21)).powerset,
      𝒥            ((-1 : ℤ) ^ U.card * pAbs U) * 𝒞            ^ U.card) =
      (1 + 𝒞           ) ^ 19 * (1 - 19 * 𝒞            + 163 * 𝒞            ^ 2) := by
  rw [ce_sum]
  simp only [𝓔                 , if_true, 𝔐               , crossPairs_univ]
  simp
  ring

private lemma ce_nonflat_term_zero (U : Finset (Fin 21)) (hU : U ∉ ceSAll) :
    𝒥            ((-1 : ℤ) ^ U.card * pAbs U) * 𝒞            ^ U.card =
      if U = ∅ then 1 else 0 := by
  by_cases hU0 : U = ∅
  · subst hU0; simp [pAbs_empty]
  · rw [if_neg hU0]
    have hU_nf : ¬ isFlatU U := fun h => hU ((mem_ceSAll U).mpr ⟨hU0, h⟩)
    simp only [isFlatU, not_or, not_and, not_forall, not_not] at hU_nf
    rcases hU_nf with ⟨_, h1, h2⟩
    by_cases himg : (U.image blk).card = 1
    · have hlt2 : U.card < 2 := 𝔰                (h1 himg)
      have hpos : 0 < U.card := 𝒱.mpr               (𝒦.mpr                            hU0)
      have hU1 : U.card = 1 := by omega
      obtain ⟨e, rfl⟩ := 𝒾.mp                  hU1
      simp [pAbs_singleton]
    · have hge2 : 2 ≤ (U.image blk).card := by
        have := 𝒱.mpr               (𝓆                     (𝒦.mpr                            hU0) blk)
        omega
      obtain ⟨j, hj⟩ := h2 hge2
      simp [pAbs_nonflat_zero U hge2 j hj]

private lemma ceS2_sum_eq :
    (∑ U ∈ ceS2, 𝒥            ((-1 : ℤ) ^ U.card * pAbs U) * 𝒞            ^ U.card) =
      ((1 + 𝒞           ) ^ 19 * (1 - 19 * 𝒞            + 163 * 𝒞            ^ 2) - 1) -
      ∑ U ∈ ceS1, 𝒥            ((-1 : ℤ) ^ U.card * pAbs U) * 𝒞            ^ U.card := by
  have hpart : ceSAll = ceS1 ∪ ceS2 := by
    ext U; rw [𝓯               , mem_ceSAll, mem_ceS1, mem_ceS2]; tauto
  have hdisj : Disjoint ceS1 ceS2 := by
    rw [𝓀                   ]; intro U h1 h2
    rw [mem_ceS1] at h1; rw [mem_ceS2] at h2
    exact h2.2 h1.2
  have hsplit : (∑ U ∈ (𝓇           : Finset (Fin 21)).powerset,
      𝒥            ((-1 : ℤ) ^ U.card * pAbs U) * 𝒞            ^ U.card) =
      1 + ((∑ U ∈ ceS1, 𝒥            ((-1 : ℤ) ^ U.card * pAbs U) * 𝒞            ^ U.card) +
      (∑ U ∈ ceS2, 𝒥            ((-1 : ℤ) ^ U.card * pAbs U) * 𝒞            ^ U.card)) := by
    have hpart_all : (𝓇           : Finset (Fin 21)).powerset =
        insert ∅ (ceSAll ∪ ceSRem) := by
      ext U
      rw [𝓬                , 𝓯               , 𝒪                  , mem_ceSRem]
      constructor
      · intro hU
        by_cases h0 : U = ∅; exact Or.inl h0
        by_cases ha : U ∈ ceSAll; exact Or.inr (Or.inl ha)
        exact Or.inr (Or.inr ⟨h0, ha⟩)
      · rintro (rfl | _ | _) <;> exact 𝓔                  _
    have h0not : (∅ : Finset (Fin 21)) ∉ ceSAll ∪ ceSRem := by
      rw [𝓯               , mem_ceSAll, mem_ceSRem]
      rintro (⟨h0, _⟩ | ⟨h0, _⟩) <;> exact h0 rfl
    have hdisj_all : Disjoint ceSAll ceSRem := by
      rw [𝓀                   ]; intro U h1 h2
      rw [mem_ceSRem] at h2
      exact h2.2 h1
    have h0val : 𝒥            ((-1 : ℤ) ^ (∅ : Finset (Fin 21)).card * pAbs ∅) *
        𝒞            ^ (∅ : Finset (Fin 21)).card = 1 := by
      simp [pAbs_empty]
    have hrest0 : (∑ U ∈ ceSRem,
        𝒥            ((-1 : ℤ) ^ U.card * pAbs U) * 𝒞            ^ U.card) = 0 := by
      refine 𝓨                  fun U hU => ?_
      have hm := (mem_ceSRem U).mp hU
      rw [ce_nonflat_term_zero U hm.2, if_neg hm.1]
    rw [hpart_all, 𝓏                 h0not, 𝓢                hdisj_all, h0val, hrest0, add_zero,
      hpart, 𝓢                hdisj]
  rw [ce_global_sum] at hsplit
  exact eq_sub_of_add_eq' (eq_sub_of_add_eq' hsplit.symm)

private lemma ceS1_sum_eq :
    (∑ U ∈ ceS1,
      (𝒞            ^ 2 * (𝒥            ((-1 : ℤ) ^ (rk ceM - flatRk ceM ((U : Set (Fin 21))ᶜ)) *
        mobius ceM ((U : Set (Fin 21))ᶜ) ceM.E) *
      𝒞            ^ (rk ceM - flatRk ceM ((U : Set (Fin 21))ᶜ)) *
      invKL (ceM.restrict ((U : Set (Fin 21))ᶜ))) -
      𝒥            ((-1 : ℤ) ^ U.card * pAbs U) * 𝒞            ^ U.card)) =
      3 * ((6 * 𝒞            ^ 2 + 8 * 𝒞            ^ 3 + 3 * 𝒞            ^ 4) *
        (1 + 𝒞            * polyFromList unifQ17List)) +
      3 * ((3 * 𝒞            ^ 2 + 2 * 𝒞            ^ 3) *
        (1 + 𝒞            * polyFromList unifQ18List)) := by
  have hS1_bij : ceS1 = 𝓇.biUnion           (fun i : Fin 6 =>
      (blockSet i).powerset.filter (fun U => 2 ≤ U.card)) := by
    ext U
    rw [mem_ceS1, 𝔊                 ]
    simp only [𝓿              , true_and, 𝒜                , 𝒪                  ,
      isFlatU, blockSet]
    constructor
    · rintro ⟨⟨hUne, rfl | ⟨himg, hU2⟩ | ⟨himg2, _⟩⟩, himg1⟩
      · exact absurd rfl hUne
      · obtain ⟨i, hi⟩ := 𝒾.mp                  himg
        refine ⟨i, fun x hx => ?_, hU2⟩
        simp only [𝒜                , 𝓿              , true_and]
        have : blk x ∈ U.image blk := 𝓊                       blk hx
        rwa [hi, 𝒿                   ] at this
      · omega
    · rintro ⟨i, hUi, hU2⟩
      have hUne : U ≠ ∅ := by intro h; rw [h, 𝓚                ] at hU2; omega
      have himg1 : (U.image blk).card = 1 := by
        have hsub : U.image blk ⊆ {i} := by
          intro b hb
          obtain ⟨x, hx, rfl⟩ := 𝒴.mp                hb
          exact 𝒿.mpr                    (𝒜.mp                 (hUi hx)).2
        have hpos : 0 < (U.image blk).card :=
          𝒱.mpr               (𝓆                     (𝒦.mpr                            hUne) blk)
        have hle : (U.image blk).card ≤ 1 := (𝒶                   hsub).trans (by simp)
        omega
      exact ⟨⟨hUne, Or.inr (Or.inl ⟨himg1, hU2⟩)⟩, himg1⟩
  have hS1_disj : (↑(𝓇           : Finset (Fin 6)) : Set (Fin 6)).PairwiseDisjoint
      (fun i : Fin 6 => (blockSet i).powerset.filter (fun U => 2 ≤ U.card)) := by
    intro i _ j _ hij
    dsimp only [𝔓             ]
    rw [𝓀                   ]
    intro U h1 h2
    have hU2 := (𝒜.mp                 h1).2
    obtain ⟨x, hx⟩ := 𝒱.mp               (by omega : 0 < U.card)
    have hb1 := (𝒜.mp                 ((𝒪.mp                   (𝒜.mp                 h1).1) hx)).2
    have hb2 := (𝒜.mp                 ((𝒪.mp                   (𝒜.mp                 h2).1) hx)).2
    exact hij (hb1.symm.trans hb2)
  rw [hS1_bij, 𝔉                  hS1_disj]
  have hblock : ∀ i : Fin 6,
      (∑ U ∈ (blockSet i).powerset.filter (fun U => 2 ≤ U.card),
        (𝒞            ^ 2 * (𝒥            ((-1 : ℤ) ^ (rk ceM - flatRk ceM ((U : Set (Fin 21))ᶜ)) *
          mobius ceM ((U : Set (Fin 21))ᶜ) ceM.E) *
        𝒞            ^ (rk ceM - flatRk ceM ((U : Set (Fin 21))ᶜ)) *
        invKL (ceM.restrict ((U : Set (Fin 21))ᶜ))) -
        𝒥            ((-1 : ℤ) ^ U.card * pAbs U) * 𝒞            ^ U.card)) =
      if i.1 < 3 then
        (6 * 𝒞            ^ 2 + 8 * 𝒞            ^ 3 + 3 * 𝒞            ^ 4) *
          (1 + 𝒞            * polyFromList unifQ17List)
      else
        (3 * 𝒞            ^ 2 + 2 * 𝒞            ^ 3) *
          (1 + 𝒞            * polyFromList unifQ18List) := by
    intro i
    have hterm : ∀ U ∈ (blockSet i).powerset.filter (fun U => 2 ≤ U.card),
        (𝒞            ^ 2 * (𝒥            ((-1 : ℤ) ^ (rk ceM - flatRk ceM ((U : Set (Fin 21))ᶜ)) *
          mobius ceM ((U : Set (Fin 21))ᶜ) ceM.E) *
        𝒞            ^ (rk ceM - flatRk ceM ((U : Set (Fin 21))ᶜ)) *
        invKL (ceM.restrict ((U : Set (Fin 21))ᶜ))) -
        𝒥            ((-1 : ℤ) ^ U.card * pAbs U) * 𝒞            ^ U.card) =
        𝒥            ((U.card : ℤ) - 1) * 𝒞            ^ U.card *
          (1 + 𝒞            * (if i.1 < 3 then polyFromList unifQ17List else polyFromList unifQ18List)) := by
      intro U hU
      have hmem := 𝒜.mp                 hU
      have hUi := 𝒪.mp                   hmem.1
      have hU2 := hmem.2
      have hUne : U.Nonempty := 𝒱.mp               (by omega)
      have hUne0 : U ≠ ∅ := 𝒦.mp                            hUne
      have hUblk : ∀ x ∈ U, blk x = i := fun x hx => (𝒜.mp                 (hUi hx)).2
      have himg1 : (U.image blk).card = 1 := by
        have hsub : U.image blk ⊆ {i} := fun b hb => by
          obtain ⟨x, hx, rfl⟩ := 𝒴.mp                hb
          exact 𝒿.mpr                    (hUblk x hx)
        have hpos : 0 < (U.image blk).card :=
          𝒱.mpr               (𝓆                     hUne blk)
        have hle : (U.image blk).card ≤ 1 :=
          (𝒶                   hsub).trans (by simp only [𝔟                    , le_refl])
        omega
      have hUflat : isFlatU U := Or.inr (Or.inl ⟨himg1, hU2⟩)
      have hfrk : flatRk ceM ((U : Set (Fin 21))ᶜ) = 20 - U.card := by
        rw [ceM_flatRk_of_compl, if_neg hUne0, if_pos himg1]
      have hmob : mobius ceM ((U : Set (Fin 21))ᶜ) ceM.E = pAbs U := by
        rw [ceM_ground]; exact ceM_mobius_eq_pAbs U.card U hUflat rfl
      have hpabs : pAbs U = (-1 : ℤ) ^ U.card * (1 - (U.card : ℤ)) :=
        pAbs_single_block U i hUblk
      have hinv := ceM_restrict_single_block U i hUblk hUne
      have hUle4 : U.card ≤ 4 := by
        have := 𝒶                   hUi
        rw [blockSet_card] at this
        split_ifs at this <;> omega
      rw [hfrk, hmob, hpabs, hinv, ceM_rk]
      have hsub : 19 - (20 - U.card) = U.card - 1 := by omega
      rw [hsub]
      have hpow1 : (-1 : ℤ) ^ (U.card - 1) * ((-1 : ℤ) ^ U.card * (1 - (U.card : ℤ))) =
          (U.card : ℤ) - 1 := by
        have h1 : U.card = (U.card - 1) + 1 := by omega
        conv_rhs => rw [← mul_one ((U.card : ℤ) - 1)]
        calc (-1 : ℤ) ^ (U.card - 1) * ((-1 : ℤ) ^ U.card * (1 - (U.card : ℤ)))
            = ((-1 : ℤ) ^ (U.card - 1) * (-1 : ℤ) ^ ((U.card - 1) + 1)) * (1 - (U.card : ℤ)) := by
                rw [← h1, mul_assoc]
          _ = (-1 : ℤ) ^ (2 * (U.card - 1) + 1) * (1 - (U.card : ℤ)) := by
                rw [pow_add]; ring
          _ = (-1 : ℤ) * (1 - (U.card : ℤ)) := by
                rw [pow_add, pow_mul]; norm_num
          _ = ((U.card : ℤ) - 1) * 1 := by ring
      have hpow2 : (-1 : ℤ) ^ U.card * ((-1 : ℤ) ^ U.card * (1 - (U.card : ℤ))) =
          1 - (U.card : ℤ) := by
        calc (-1 : ℤ) ^ U.card * ((-1 : ℤ) ^ U.card * (1 - (U.card : ℤ)))
            = ((-1 : ℤ) ^ U.card * (-1 : ℤ) ^ U.card) * (1 - (U.card : ℤ)) := by ring
          _ = 1 - (U.card : ℤ) := by rw [← pow_add, ← two_mul]; simp
      rw [hpow1, hpow2]
      have hXeq : (𝒞            : Polynomial ℤ) ^ (U.card : ℕ) =
          𝒞            * 𝒞            ^ (U.card - 1) := by
        have h1 : U.card = (U.card - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ']
      have hX2 : (𝒞            : Polynomial ℤ) ^ 2 * 𝒞            ^ (U.card - 1) =
          𝒞            * 𝒞            ^ U.card := by
        rw [hXeq]; ring
      calc 𝒞            ^ 2 * (𝒥            ((U.card : ℤ) - 1) * 𝒞            ^ (U.card - 1) *
            (if i.1 < 3 then polyFromList unifQ17List else polyFromList unifQ18List)) -
            𝒥            (1 - (U.card : ℤ)) * 𝒞            ^ U.card
          = 𝒥            ((U.card : ℤ) - 1) * (𝒞            ^ 2 * 𝒞            ^ (U.card - 1)) *
              (if i.1 < 3 then polyFromList unifQ17List else polyFromList unifQ18List) +
              𝒥            ((U.card : ℤ) - 1) * 𝒞            ^ U.card := by
            simp only [map_sub, map_one]; ring
        _ = 𝒥            ((U.card : ℤ) - 1) * 𝒞            ^ U.card *
              (1 + 𝒞            * (if i.1 < 3 then polyFromList unifQ17List else polyFromList unifQ18List)) := by
            rw [hX2]; ring
    rw [𝒳                rfl hterm, ← 𝕔             ]
    have hgroup : (∑ U ∈ (blockSet i).powerset.filter (fun U => 2 ≤ U.card),
        𝒥            ((U.card : ℤ) - 1) * 𝒞            ^ U.card) =
        ∑ m ∈ 𝔖          2 (blockSet i).card,
          𝒥            ((𝓣          (blockSet i).card m : ℤ) * ((m : ℤ) - 1)) * 𝒞            ^ m := by
      have hbiU : (𝔖          2 (blockSet i).card).biUnion ((blockSet i).powersetCard) =
          (blockSet i).powerset.filter (fun U => 2 ≤ U.card) := by
        ext U
        simp only [𝔊                 , 𝕚             , 𝒽                      ,
          𝒜                , 𝒪                  ]
        constructor
        · rintro ⟨m, ⟨hm2, _⟩, hUi, rfl⟩; exact ⟨hUi, hm2⟩
        · rintro ⟨hUi, hU2⟩
          exact ⟨U.card, ⟨hU2, 𝒶                   hUi⟩, hUi, rfl⟩
      rw [← hbiU, 𝔉                 ]
      · refine 𝒳                rfl fun m _ => ?_
        have hsum_c : (∑ U ∈ (blockSet i).powersetCard m,
            𝒥            ((U.card : ℤ) - 1) * 𝒞            ^ U.card) =
            ∑ _U ∈ (blockSet i).powersetCard m,
              𝒥            ((m : ℤ) - 1) * 𝒞            ^ m := by
          refine 𝒳                rfl fun U hU => ?_
          rw [(𝒽.mp                       hU).2]
        rw [hsum_c, 𝔐               , 𝔙                       , nsmul_eq_mul, ← mul_assoc,
          ← map_natCast 𝒥           , ← 𝔡               ]
      · intro a _ b _ hab
        dsimp only [𝔓             ]
        rw [𝓀                   ]; intro U ha hb
        exact hab ((𝒽.mp                       ha).2.symm.trans (𝒽.mp                       hb).2)
    rw [hgroup, blockSet_card i]
    split_ifs
    · have h3 : 𝔖          2 4 = {2, 3, 4} := by decide
      have hc4 : 𝓣          4 2 = 6 ∧ 𝓣          4 3 = 4 ∧ 𝓣          4 4 = 1 := by decide
      rw [h3, 𝓏                 (by decide), 𝓏                 (by decide), 𝔢                   ,
        hc4.1, hc4.2.1, hc4.2.2]
      simp only [𝔲             , 𝔣           , map_mul, map_sub, map_one, map_ofNat]
      ring
    · have h2 : 𝔖          2 3 = {2, 3} := by decide
      have hc3 : 𝓣          3 2 = 3 ∧ 𝓣          3 3 = 1 := by decide
      rw [h2, 𝓏                 (by decide), 𝔢                   , hc3.1, hc3.2]
      simp only [𝔲             , 𝔣           , map_mul, map_sub, map_one, map_ofNat]
      ring
  rw [𝒳                rfl (fun i _ => hblock i), Fin.sum_univ_six]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have hlt0 : (0 : ℕ) < 3 := by omega
  have hlt1 : (1 : ℕ) < 3 := by omega
  have hlt2 : (2 : ℕ) < 3 := by omega
  have hge3 : ¬ ((3 : Fin 6).1 < 3) := by decide
  have hge4 : ¬ ((4 : Fin 6).1 < 3) := by decide
  have hge5 : ¬ ((5 : Fin 6).1 < 3) := by decide
  simp only [hlt0, hlt1, hlt2, hge3, hge4, hge5, ↓reduceIte]
  ring

private lemma ceM_RPoly : RPoly ceM = polyFromList ceRList := by
  apply mul_left_cancel₀ (pow_ne_zero 2 𝕍                   )
  rw [RPoly_eq_sum, 𝔂             ]
  have hfilt : (flats ceM).filter (fun F => F ≠ ceM.E) =
      ceSAll.image (fun U : Finset (Fin 21) => ((U : Set (Fin 21))ᶜ)) := by
    ext F
    rw [𝒜                , mem_flats_iff ceM_finite, ceM_ground, 𝒴               ]
    simp only [mem_ceSAll]
    constructor
    · rintro ⟨hFflat, hFne⟩
      refine ⟨(Fᶜ : Set (Fin 21)).toFinset, ⟨?_, ?_⟩, ?_⟩
      · intro h0
        have hFc : (Fᶜ : Set (Fin 21)) = ∅ := by
          ext x
          have hx := 𝔮.mp              h0 x
          simpa using hx
        apply hFne
        rw [← compl_compl F, hFc, Set.compl_empty]
      · rw [← ceM_isFlat_iff_compl]
        convert hFflat using 1
        ext x; simp
      · ext x; simp
    · rintro ⟨U, ⟨hUne, hUflat⟩, rfl⟩
      refine ⟨(ceM_isFlat_iff_compl U).mpr hUflat, fun heq => hUne ?_⟩
      ext x
      have := 𝓖.mp           heq x
      exact not_iff_not.mp (by simpa using this.symm)
  rw [hfilt, 𝓑                (fun A _ B _ h => by
    ext x; have := 𝓖.mp           h x; exact not_iff_not.mp (by simpa using this))]
  have hpart : ceSAll = ceS1 ∪ ceS2 := by
    ext U; rw [𝓯               , mem_ceSAll, mem_ceS1, mem_ceS2]; tauto
  have hdisj : Disjoint ceS1 ceS2 := by
    rw [𝓀                   ]; intro U h1 h2
    rw [mem_ceS1] at h1; rw [mem_ceS2] at h2
    exact h2.2 h1.2
  rw [hpart, 𝓢                hdisj]
  have hS2_term : ∀ U ∈ ceS2,
      𝒞            ^ 2 * (𝒥            ((-1 : ℤ) ^ (rk ceM - flatRk ceM ((U : Set (Fin 21))ᶜ)) *
        mobius ceM ((U : Set (Fin 21))ᶜ) ceM.E) *
      𝒞            ^ (rk ceM - flatRk ceM ((U : Set (Fin 21))ᶜ)) *
      invKL (ceM.restrict ((U : Set (Fin 21))ᶜ))) =
      𝒥            ((-1 : ℤ) ^ U.card * pAbs U) * 𝒞            ^ U.card := by
    intro U hU
    obtain ⟨⟨hUne, hUflat⟩, himg1⟩ := (mem_ceS2 U).mp hU
    have himg2 : 2 ≤ (U.image blk).card := by
      rcases hUflat with h0 | ⟨h1, _⟩ | ⟨h2, _⟩
      · exact absurd h0 hUne
      · exact absurd h1 himg1
      · exact h2
    have hfrk : flatRk ceM ((U : Set (Fin 21))ᶜ) = 21 - U.card := by
      rw [ceM_flatRk_of_compl, if_neg hUne, if_neg himg1]
    have hmob : mobius ceM ((U : Set (Fin 21))ᶜ) ceM.E = pAbs U := by
      rw [ceM_ground]; exact ceM_mobius_eq_pAbs U.card U hUflat rfl
    have hrest : ceM.restrict ((U : Set (Fin 21))ᶜ) = Matroid.freeOn ((U : Set (Fin 21))ᶜ) :=
      ceM_restrict_multi_block U himg2
    have hinv : invKL (ceM.restrict ((U : Set (Fin 21))ᶜ)) = 1 := by
      rw [hrest]; exact invKL_freeOn _ (𝓉            _) rfl
    have hU2 : 2 ≤ U.card := himg2.trans 𝓲                   
    have hUle21 : U.card ≤ 21 := by have := 𝔅                   U; simpa using this
    rw [hfrk, hmob, hinv, ceM_rk, mul_one]
    have hsub : 19 - (21 - U.card) = U.card - 2 := by omega
    rw [hsub]
    have hpow : (-1 : ℤ) ^ (U.card - 2) = (-1 : ℤ) ^ U.card := by
      have : U.card = (U.card - 2) + 2 := by omega
      conv_rhs => rw [this, pow_add]; norm_num
    rw [hpow]
    have hmulX : 𝒞            ^ 2 * (𝒥            ((-1 : ℤ) ^ U.card * pAbs U) *
        𝒞            ^ (U.card - 2)) =
        𝒥            ((-1 : ℤ) ^ U.card * pAbs U) * 𝒞            ^ (2 + (U.card - 2)) := by
      rw [pow_add]; ring
    rw [hmulX, show 2 + (U.card - 2) = U.card by omega]
  rw [𝒳                rfl hS2_term, ceS2_sum_eq]
  have hS1_split : (∑ U ∈ ceS1,
      𝒞            ^ 2 * (𝒥            ((-1 : ℤ) ^ (rk ceM - flatRk ceM ((U : Set (Fin 21))ᶜ)) *
        mobius ceM ((U : Set (Fin 21))ᶜ) ceM.E) *
      𝒞            ^ (rk ceM - flatRk ceM ((U : Set (Fin 21))ᶜ)) *
      invKL (ceM.restrict ((U : Set (Fin 21))ᶜ)))) =
      (∑ U ∈ ceS1,
        (𝒞            ^ 2 * (𝒥            ((-1 : ℤ) ^ (rk ceM - flatRk ceM ((U : Set (Fin 21))ᶜ)) *
          mobius ceM ((U : Set (Fin 21))ᶜ) ceM.E) *
        𝒞            ^ (rk ceM - flatRk ceM ((U : Set (Fin 21))ᶜ)) *
        invKL (ceM.restrict ((U : Set (Fin 21))ᶜ))) -
        𝒥            ((-1 : ℤ) ^ U.card * pAbs U) * 𝒞            ^ U.card)) +
      ∑ U ∈ ceS1, 𝒥            ((-1 : ℤ) ^ U.card * pAbs U) * 𝒞            ^ U.card := by
    rw [← 𝓽                     ]
    refine 𝒳                rfl fun U _ => ?_
    ring
  rw [hS1_split, ceS1_sum_eq]
  simp [polyFromList, ceRList, unifQ17List, unifQ18List, 𝔞                    ]
  ring

private def ceQList : List ℤ :=
  [163, 1790, 10323, 39217, 106659, 215169, 323646, 350404, 232662, 71162]

private def ceBList : List ℤ :=
  [163, 16110, 371628, 3294228, 13439034, 27111294, 27186264, 12614544, 2093958, 71162]

private lemma ceM_invKL : invKL ceM = polyFromList ceQList := by
  apply invKL_unique ceM_finite (by rw [ceM_rk]; omega) (polyFromList ceQList)
  · intro i hi
    rw [coeff_polyFromList, ceM_rk] at *
    exact 𝓴                    _ _ (by simp [ceQList]; omega)
  · intro i hi
    rw [ceM_rk] at hi ⊢
    simp only [𝒻                   , coeff_polyFromList, ceM_RPoly]
    have : ∀ j ≤ 19, ceQList.getD j 0 + ceRList.getD j 0 =
        ceQList.getD (19 - j) 0 + ceRList.getD (19 - j) 0 := by decide +kernel
    exact this i hi

private lemma ceQ_natDegree : (polyFromList ceQList).natDegree = 9 := by
  apply 𝔹                                             
  · exact 𝔸.2                                         fun N hN => by
      rw [coeff_polyFromList]; exact 𝓴                    _ _ (by simp [ceQList]; omega)
  · rw [coeff_polyFromList]
    decide +kernel

private lemma ceM_hadamardBinom : hadamardBinom (invKL ceM) = polyFromList ceBList := by
  rw [ceM_invKL]
  unfold hadamardBinom
  rw [ceQ_natDegree]
  ext i
  rw [𝓅                         , coeff_polyFromList]
  simp only [𝓍                     , 𝓌                     , mul_ite, mul_one, mul_zero,
    𝔎                , 𝔑               , coeff_polyFromList]
  have hdec : ∀ j : ℕ, j < 10 →
      (𝓣          9 j : ℤ) * ceQList.getD j 0 = ceBList.getD j 0 := by
    decide +kernel
  split_ifs with hi
  · exact hdec i hi
  · exact (𝓴                    _ _ (by simp [ceBList]; omega)).symm

end DisproofArxiv2504

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_17567.main) := by
  intro hmain
  have := DisproofArxiv2504.laguerre_turan _ (DisproofArxiv2504.ceM_hadamardBinom ▸
    hmain DisproofArxiv2504.ceM DisproofArxiv2504.ceM_finite DisproofArxiv2504.ceM_isSimple) (-1)
  simp [DisproofArxiv2504.polyFromList, DisproofArxiv2504.ceBList, 𝔞                    ] at this
  norm_num at this
