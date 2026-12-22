import OMAStatements.S_mo_401213
open Finite renaming of_injective → 𝓴
open Finset renaming mem_filter → 𝒜,mem_univ → 𝒞,univ → 𝒢,card_image_of_injective → 𝒩,range → 𝒪,mem_image → 𝒬,mem_Icc → 𝒯,mem_range → 𝒰,sum_congr → 𝒱,Icc → 𝒳,image_orderEmbOfFin_univ → 𝒴,mem_Ico → 𝒵,sum_filter → 𝒻,sum_le_sum_of_subset → 𝒽,sum_coe_sort → 𝒾,card_le_card → 𝒿,mem_image_of_mem → 𝓀,sum_bij → 𝓁,card_univ → 𝓅,Ico → 𝓈,sum_eq_zero → 𝓉,prod_congr → 𝓌,card_range → 𝓍,sum_sub_distrib → 𝓏,sum_range_succ' → 𝓐,add_sum_erase → 𝓒,notMem_empty → 𝓓,sum_ite_eq' → 𝓖,mem_product → 𝓗,sum_le_sum → 𝓙,sum_insert → 𝓚,not_nonempty_iff_eq_empty → 𝓛,sum_image → 𝓠,sum_empty → 𝓢,card_pos → 𝓦,mul_sum → 𝓧,prod_div_distrib → 𝓫,prod_univ_sum → 𝓯,disjoint_left → 𝓰,card_biUnion → 𝓳,subset_univ → 𝓵,prod_insert → 𝓶,mem_biUnion → 𝓷,sum_const → 𝓺,mem_sigma → 𝓻,mem_erase → 𝓼,sum_comm → 𝓾,min'_mem → 𝓿,max'_mem → 𝔀,min'_le → 𝔁,mem_Ioi → 𝔂,le_max' → 𝔃,Ioi → 𝔅,univ_inter → 𝔤,sum_tsub_distrib → 𝔥,sum_singleton → 𝔦,sum_range_reflect → 𝔧,sum_range_add_sum_Ico → 𝔨,sum_product' → 𝔩,sum_mul → 𝔪,sum_lt_sum → 𝔫,sum_ite_mem → 𝔬,sum_const_zero → 𝔭,sum_apply → 𝔮,sum_add_distrib → 𝔯,single_le_sum → 𝔰,prod_sigma' → 𝔱,prod_range_add_one_eq_factorial → 𝔲,prod_pow_eq_pow_sum → 𝔳,prod_mul_distrib → 𝔴,prod_eq_zero → 𝔵,prod_eq_one → 𝔶,prod_empty → 𝔷,prod_bij → 𝔸,powersetCard → 𝔹,orderEmbOfFin_unique → 𝔾,mem_union → 𝕀,mem_singleton → 𝕁,mem_powerset → 𝕂,mem_insert_self → 𝕃,mem_insert → 𝕄,mem_coe → 𝕆,induction → 𝕊,card_union_le → 𝕌,card_powersetCard → 𝕍,card_le_card_of_injOn → 𝕎,card_filter_le → 𝕏,card → 𝕐
open Finset.Nat renaming sum_antidiagonal_eq_sum_range_succ → 𝒷
open Fintype renaming mem_piFinset → 𝒥,piFinset → 𝒦,card_fin → 𝓃,sum_equiv → 𝓊,prod_sum → 𝔐,piFinset_singleton → 𝔑,piFinset_of_isEmpty → 𝔒,equivFin → 𝔓,card_coe → 𝔔,card → 𝔖
open Function renaming update → 𝒸,update_of_ne → 𝓪,update_self → 𝓬,onFun → 𝓹,comp → 𝓽
open Matrix renaming of_apply → 𝒶,of → 𝒹,det_vandermonde → 𝓎,vandermonde → 𝓔,mul_apply → 𝓜,det_transpose → 𝓮,vandermonde_apply → 𝔗,transpose_apply → 𝔘,submatrix_apply → 𝔙,det_vandermonde_id_eq_superFactorial → 𝔚,det_unique → 𝔛,det_succ_column_zero → 𝔜,det_of_isLowerTriangular → 𝔞,det_mul_row → 𝔟,det_mul → 𝔡,det_eval_matrixOfPolynomials_eq_det_vandermonde → 𝔢,det_apply' → 𝔣
open Nat renaming choose → 𝒲,zero_le → 𝓇,card_congr → 𝓋,card → 𝓑,cast_sub → 𝓣,card_sigma → 𝓨,superFactorial_zero → 𝓭,cast_add → 𝓱,card_Icc → 𝓲,choose_succ_succ → 𝓸,choose_self → 𝔄,sub_self → 𝔇,card_Ico → 𝔈
open Polynomial renaming bernoulli → 𝓂,coeff_bernoulli → 𝓆,bernoulli_succ_eval → 𝓘,bernoulli_zero → 𝓥,eval_one → 𝓩,natDegree_le_iff_coeff_eq_zero → 𝔊,leadingCoeff → 𝔍,le_natDegree_of_ne_zero → 𝔎,Monic → 𝔏


-- Problem: Irreducible dimensions generating function for Lie algebra sl_n
-- Upstream: formal-conjectures statements/mo-401213.lean:0 (declaration OMA.S_mo_401213.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)

namespace Mo401213Proof

open OMA.S_mo_401213
open scoped BigOperators

section Helpers

private lemma lower_fin_lt_card {N : ℕ} (S : Finset (Fin N))
    (hS : ∀ a b : Fin N, a ≤ b → b ∈ S → a ∈ S) (t : Fin N) :
    t ∈ S ↔ t.val < S.card := by
  constructor
  · intro ht
    have hsub : 𝒪            (t.val + 1) ⊆ S.image Fin.val := by
      intro k hk
      rw [𝒰               ] at hk
      rw [𝒬               ]
      refine ⟨⟨k, by omega⟩, hS ⟨k, by omega⟩ t (by change k ≤ t.val; omega) ht, rfl⟩
    have hc := 𝒿                   hsub
    rw [𝓍                ] at hc
    have himg : (S.image Fin.val).card = S.card :=
      𝒩                              S Fin.val_injective
    omega
  · intro hlt
    by_contra hnot
    have hsub : S.image Fin.val ⊆ 𝒪            t.val := by
      intro k hk
      rw [𝒬               ] at hk
      rcases hk with ⟨u, hu, rfl⟩
      rw [𝒰               ]
      by_contra hge
      exact hnot (hS t u (by change t.val ≤ u.val; omega) hu)
    have hc := 𝒿                   hsub
    rw [𝓍                , 𝒩                              S Fin.val_injective] at hc
    omega

private lemma before_refl {n : ℕ} (a : FlagColumns.Column n) : FlagColumns.Before a a :=
  ⟨le_rfl, fun _ => le_rfl⟩

private lemma before_trans {n : ℕ} {a b c : FlagColumns.Column n}
    (hab : FlagColumns.Before a b) (hbc : FlagColumns.Before b c) :
    FlagColumns.Before a c := by
  rcases hab with ⟨h1, h2⟩
  rcases hbc with ⟨h3, h4⟩
  refine ⟨h3.trans h1, fun j => ?_⟩
  exact le_trans (h2 (Fin.castLE h3 j)) (h4 j)

private lemma before_antisymm {n : ℕ} {a b : FlagColumns.Column n}
    (hab : FlagColumns.Before a b) (hba : FlagColumns.Before b a) : a = b := by
  rcases hab with ⟨h1, h2⟩
  rcases hba with ⟨h3, h4⟩
  have hcard : a.val.card = b.val.card := le_antisymm h3 h1
  apply Subtype.ext
  rw [← 𝒴                               a.val rfl, ← 𝒴                               b.val rfl]
  ext x
  simp only [𝒬               , 𝒞              , true_and]
  have heq : ∀ j : Fin b.val.card,
      a.val.orderEmbOfFin rfl (Fin.cast hcard.symm j) = b.val.orderEmbOfFin rfl j := by
    intro j
    apply le_antisymm
    · exact h2 j
    · have h4j := h4 (Fin.cast hcard.symm j)
      simpa [FlagColumns.entries, Fin.castLE] using h4j
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨Fin.cast hcard i, ?_⟩
    exact (heq (Fin.cast hcard i)).symm
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.cast hcard.symm j, heq j⟩

private def colWeight {n : ℕ} (c : FlagColumns.Column n) : ℕ :=
  ∑ x ∈ c.val, x.val

private lemma colWeight_eq_sum_entries {n : ℕ} (c : FlagColumns.Column n) :
    colWeight c = ∑ j : Fin c.val.card, (FlagColumns.entries c j).val := by
  unfold colWeight FlagColumns.entries
  conv_lhs => rw [← 𝒴                               c.val rfl]
  rw [𝓠               ]
  intro i _ j _ hij
  exact (c.val.orderEmbOfFin rfl).injective hij

private lemma colWeight_lt {n : ℕ} {a b : FlagColumns.Column n}
    (hcard : a.val.card = b.val.card) (hab : FlagColumns.Before a b) (hne : a ≠ b) :
    colWeight a < colWeight b := by
  rw [colWeight_eq_sum_entries, colWeight_eq_sum_entries]
  rcases hab with ⟨h1, h2⟩
  have hle : ∀ j : Fin b.val.card,
      (FlagColumns.entries a (Fin.cast hcard.symm j)).val ≤ (FlagColumns.entries b j).val :=
    fun j => h2 j
  have hex : ∃ j : Fin b.val.card,
      (FlagColumns.entries a (Fin.cast hcard.symm j)).val < (FlagColumns.entries b j).val := by
    by_contra hno
    push Not at hno
    apply hne
    apply before_antisymm ⟨h1, h2⟩
    refine ⟨hcard.le, fun i => ?_⟩
    have := hno (Fin.cast hcard i)
    have hle' := hle (Fin.cast hcard i)
    have heq : (FlagColumns.entries b (Fin.cast hcard i)).val = (FlagColumns.entries a i).val := by
      have hi : Fin.cast hcard.symm (Fin.cast hcard i) = i := Fin.ext rfl
      rw [hi] at hle' this
      omega
    have hcast : Fin.castLE hcard.le i = Fin.cast hcard i := Fin.ext rfl
    exact Fin.le_iff_val_le_val.mpr (by rw [hcast, heq])
  calc
    ∑ j : Fin a.val.card, (FlagColumns.entries a j).val
        = ∑ j : Fin b.val.card, (FlagColumns.entries a (Fin.cast hcard.symm j)).val := by
          refine 𝓊                 (Fin.castOrderIso hcard).toEquiv
            (fun j => (FlagColumns.entries a j).val)
            (fun j => (FlagColumns.entries a (Fin.cast hcard.symm j)).val) ?_
          intro j
          congr 2
    _ < ∑ j : Fin b.val.card, (FlagColumns.entries b j).val := by
          obtain ⟨j0, hj0⟩ := hex
          exact 𝔫                 (fun j _ => hle j) ⟨j0, 𝒞               j0, hj0⟩

private lemma entries_bounds {r : ℕ} (c : FlagColumns.Column (r + 1)) (j : Fin c.val.card) :
    j.val ≤ (FlagColumns.entries c j).val ∧
      (FlagColumns.entries c j).val + (c.val.card - 1 - j.val) ≤ r := by
  have hmono : StrictMono (fun k : Fin c.val.card => (FlagColumns.entries c k).val) :=
    fun a b hab => (FlagColumns.entries c).strictMono hab
  have hlow : ∀ k : ℕ, ∀ hk : k < c.val.card, k ≤ (FlagColumns.entries c ⟨k, hk⟩).val := by
    intro k hk
    induction k with
    | zero => exact 𝓇           _
    | succ k ih =>
      have hk0 : k < c.val.card := by omega
      have hlt : (FlagColumns.entries c ⟨k, hk0⟩).val < (FlagColumns.entries c ⟨k + 1, hk⟩).val :=
        hmono (by change k < k + 1; omega)
      have := ih hk0
      omega
  have hup : ∀ d : ℕ, ∀ k : Fin c.val.card,
      c.val.card - 1 - k.val = d → (FlagColumns.entries c k).val + d ≤ r := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have hlt := (FlagColumns.entries c k).isLt
      omega
    | succ d ih =>
      intro k hk
      have hk1 : k.val + 1 < c.val.card := by omega
      let k' : Fin c.val.card := ⟨k.val + 1, hk1⟩
      have hlt : (FlagColumns.entries c k).val < (FlagColumns.entries c k').val :=
        hmono (by change k.val < k.val + 1; omega)
      have ihk := ih k' (by change c.val.card - 1 - (k.val + 1) = d; omega)
      omega
  exact ⟨hlow j.val j.isLt, hup (c.val.card - 1 - j.val) j rfl⟩

private lemma profile_le_power {r : ℕ} (C : Finset (FlagColumns.Column (r + 1)))
    (hC : C ∈ FlagColumns.supports (r + 1)) (i : Fin r) :
    FlagChains.profile FlagColumns.color C i ≤ FlagAnswer.power i := by
  unfold FlagChains.profile FlagAnswer.power
  set F := FlagChains.fiber FlagColumns.color C i
  have hsup : ∀ a ∈ C, ∀ b ∈ C, FlagColumns.Before a b ∨ FlagColumns.Before b a := by
    simp only [FlagColumns.supports, 𝒜                ] at hC
    exact hC.2
  have hcard_eq : ∀ c ∈ F, c.val.card = i.val + 1 := by
    intro c hc
    simp only [F, FlagChains.fiber, 𝒜                ] at hc
    have hcol := congr_arg Fin.val hc.2
    simp only [FlagColumns.color] at hcol
    have hcpos := c.property.1
    omega
  have hinj : Set.InjOn colWeight (F : Set (FlagColumns.Column (r + 1))) := by
    intro a ha b hb heq
    by_contra hne
    have haC : a ∈ C := (𝒜.mp                 ha).1
    have hbC : b ∈ C := (𝒜.mp                 hb).1
    rcases hsup a haC b hbC with hab | hba
    · exact absurd heq (ne_of_lt (colWeight_lt ((hcard_eq a ha).trans (hcard_eq b hb).symm) hab hne))
    · exact absurd heq.symm (ne_of_lt (colWeight_lt ((hcard_eq b hb).trans (hcard_eq a ha).symm) hba (Ne.symm hne)))
  let base : ℕ := ∑ j : Fin (i.val + 1), j.val
  let target : Finset ℕ := 𝒳          base (base + (i.val + 1) * (r - i.val))
  have hmaps : Set.MapsTo colWeight (F : Set (FlagColumns.Column (r + 1))) (target : Set ℕ) := by
    intro c hc
    have hc_card : c.val.card = i.val + 1 := hcard_eq c hc
    rw [𝕆             , 𝒯             , colWeight_eq_sum_entries]
    have heq_sum : ∑ j : Fin c.val.card, (FlagColumns.entries c j).val =
        ∑ j : Fin (i.val + 1), (FlagColumns.entries c (Fin.cast hc_card.symm j)).val := by
      refine 𝓊                 (Fin.castOrderIso hc_card).toEquiv
        (fun j => (FlagColumns.entries c j).val)
        (fun j => (FlagColumns.entries c (Fin.cast hc_card.symm j)).val) ?_
      intro j
      congr 2
    rw [heq_sum]
    constructor
    · refine 𝓙                 fun j _ => ?_
      have hb := (entries_bounds c (Fin.cast hc_card.symm j)).1
      simpa using hb
    · calc
        ∑ j : Fin (i.val + 1), (FlagColumns.entries c (Fin.cast hc_card.symm j)).val
            ≤ ∑ j : Fin (i.val + 1), (j.val + (r - i.val)) := by
              refine 𝓙                 fun j _ => ?_
              have hb := (entries_bounds c (Fin.cast hc_card.symm j)).2
              have hval : (Fin.cast hc_card.symm j).val = j.val := rfl
              have hc1 : c.val.card - 1 - j.val = i.val - j.val := by rw [hc_card]; omega
              omega
        _ = base + (i.val + 1) * (r - i.val) := by
              rw [𝔯                     , 𝓺               , 𝓅               , 𝓃               ,
                smul_eq_mul]
  have hle := 𝕎                            colWeight hmaps hinj
  have htcard : target.card = (i.val + 1) * (r - i.val) + 1 := by
    simp only [target, 𝓲           ]
    omega
  omega

end Helpers

section Part1Comb

private def shape {r : ℕ} (m : Fin r → ℕ) (a : Fin (r + 1)) : ℕ :=
  ∑ i : Fin r, if a.val ≤ i.val then m i else 0

private lemma shape_last {r : ℕ} (m : Fin r → ℕ) : shape m (Fin.last r) = 0 := by
  unfold shape
  apply 𝓉                 
  intro i _
  have hi := i.isLt
  simp [show ¬ (r ≤ i.val) by omega]

private lemma shape_castSucc {r : ℕ} (m : Fin r → ℕ) (a : Fin r) :
    shape m a.castSucc = m a + shape m a.succ := by
  unfold shape
  rw [← 𝓒                    𝒢           _ (𝒞               a)]
  have ha : (if a.castSucc.val ≤ a.val then m a else 0) = m a := by simp
  rw [ha]
  congr 1
  have hzero : (if a.succ.val ≤ a.val then m a else 0) = 0 := by
    simp [show ¬ (a.val + 1 ≤ a.val) by omega]
  rw [← 𝓒                    𝒢           _ (𝒞               a), hzero, zero_add]
  refine 𝒱                rfl fun i hi => ?_
  have hne : i ≠ a := (𝓼.mp                hi).1
  have h1 : (a.castSucc.val ≤ i.val) ↔ (a.succ.val ≤ i.val) := by
    have : i.val ≠ a.val := Fin.val_ne_of_ne hne
    change a.val ≤ i.val ↔ a.val + 1 ≤ i.val
    omega
  simp_rw [h1]

private lemma shape_antitone {r : ℕ} (m : Fin r → ℕ) :
    ∀ a : Fin r, shape m a.succ ≤ shape m a.castSucc := by
  intro a
  rw [shape_castSucc]
  omega

private lemma shape_mono_val {r : ℕ} (m : Fin r → ℕ) {a b : Fin (r + 1)} (hab : a ≤ b) :
    shape m b ≤ shape m a := by
  unfold shape
  refine 𝓙                 fun i _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 (le_trans hab h1)
  · exact 𝓇           _
  · exact le_rfl

private structure WeakChain (r : ℕ) (m : Fin r → ℕ) where
  col : Fin (shape m 0) → FlagColumns.Column (r + 1)
  mono : ∀ t₁ t₂ : Fin (shape m 0), t₁ ≤ t₂ → FlagColumns.Before (col t₁) (col t₂)
  color_eq : ∀ (i : Fin r) (t : Fin (shape m 0)),
    shape m i.succ ≤ t.val → t.val < shape m i.castSucc → FlagColumns.color (col t) = i

private lemma exists_unique_interval {r : ℕ} (m : Fin r → ℕ) (t : Fin (shape m 0)) :
    ∃! i : Fin r, shape m i.succ ≤ t.val ∧ t.val < shape m i.castSucc := by
  have ht0 : t.val < shape m 0 := t.isLt
  have hr : 0 < r := by
    by_contra hr0
    have hr' : r = 0 := by omega
    subst hr'
    have h0 : shape m 0 = 0 := by
      unfold shape
      exact 𝓢               
    omega
  let S : Finset (Fin r) := 𝒢.filter           (fun i : Fin r => t.val < shape m i.castSucc)
  have hS_ne : S.Nonempty := by
    refine ⟨⟨0, hr⟩, 𝒜.mpr                 ⟨𝒞               _, ?_⟩⟩
    exact ht0
  let i0 := S.max' hS_ne
  have hi0_mem := 𝔀               S hS_ne
  have hi0_ub : t.val < shape m i0.castSucc := (𝒜.mp                 hi0_mem).2
  have hi0_lb : shape m i0.succ ≤ t.val := by
    by_cases hlast : i0.val + 1 = r
    · have hsucc : i0.succ = Fin.last r := Fin.ext (by simp [hlast])
      rw [hsucc, shape_last]
      exact 𝓇           _
    · let i1 : Fin r := ⟨i0.val + 1, by omega⟩
      have hlt : i0 < i1 := by change i0.val < i0.val + 1; omega
      have hnot : i1 ∉ S := fun hm => absurd (𝔃              S i1 hm) (not_le_of_gt hlt)
      simp only [S, 𝒜                , 𝒞              , true_and, not_lt] at hnot
      have hcast : i1.castSucc = i0.succ := Fin.ext rfl
      rwa [← hcast]
  refine ⟨i0, ⟨hi0_lb, hi0_ub⟩, ?_⟩
  intro j ⟨hj_lb, hj_ub⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hjlt | hjgt
  · have hle : j.succ ≤ i0.castSucc :=
      Fin.le_iff_val_le_val.mpr (by have : j.val < i0.val := hjlt; change j.val + 1 ≤ i0.val; omega)
    have := shape_mono_val m hle
    omega
  · have hle : i0.succ ≤ j.castSucc :=
      Fin.le_iff_val_le_val.mpr (by have : i0.val < j.val := hjgt; change i0.val + 1 ≤ j.val; omega)
    have := shape_mono_val m hle
    omega

private noncomputable def intervalOf {r : ℕ} (m : Fin r → ℕ) (t : Fin (shape m 0)) : Fin r :=
  Classical.choose (exists_unique_interval m t).exists

private lemma intervalOf_spec {r : ℕ} (m : Fin r → ℕ) (t : Fin (shape m 0)) :
    shape m (intervalOf m t).succ ≤ t.val ∧ t.val < shape m (intervalOf m t).castSucc :=
  Classical.choose_spec (exists_unique_interval m t).exists

private lemma intervalOf_unique {r : ℕ} (m : Fin r → ℕ) (t : Fin (shape m 0)) {i : Fin r}
    (h1 : shape m i.succ ≤ t.val) (h2 : t.val < shape m i.castSucc) :
    intervalOf m t = i :=
  (exists_unique_interval m t).unique (intervalOf_spec m t) ⟨h1, h2⟩

private lemma interval_partition_sum {S : Finset ℕ} (w : ℕ → ℕ)
    (k : ℕ) (hk : k < ∑ s ∈ S, w s) :
    ∃! s ∈ S, (∑ u ∈ S.filter (fun u => u < s), w u) ≤ k ∧
      k < (∑ u ∈ S.filter (fun u => u ≤ s), w u) := by
  have hS_ne : S.Nonempty := by
    by_contra hE
    rw [𝓛.mp                                hE] at hk
    simp at hk
  let T := S.filter (fun s => (∑ u ∈ S.filter (fun u => u < s), w u) ≤ k)
  have hT_ne : T.Nonempty := by
    refine ⟨S.min' hS_ne, 𝒜.mpr                 ⟨𝓿               S hS_ne, ?_⟩⟩
    have hem : S.filter (fun u => u < S.min' hS_ne) = ∅ := by
      ext u
      simp only [𝒜                , 𝓓                  , iff_false, not_and, not_lt]
      intro hu
      exact 𝔁              S u hu
    rw [hem, 𝓢               ]
    exact 𝓇           _
  let s0 := T.max' hT_ne
  have hs0_mem : s0 ∈ T := 𝔀               T hT_ne
  have hs0_S : s0 ∈ S := (𝒜.mp                 hs0_mem).1
  have hs0_lb : (∑ u ∈ S.filter (fun u => u < s0), w u) ≤ k := (𝒜.mp                 hs0_mem).2
  have hs0_ub : k < ∑ u ∈ S.filter (fun u => u ≤ s0), w u := by
    by_cases hgt : (S.filter (fun u => s0 < u)).Nonempty
    · let s1 := (S.filter (fun u => s0 < u)).min' hgt
      have hs1_mem := 𝓿               _ hgt
      have hs1_S : s1 ∈ S := (𝒜.mp                 hs1_mem).1
      have hs0_lt_s1 : s0 < s1 := (𝒜.mp                 hs1_mem).2
      have hs1_not_T : s1 ∉ T := fun hm =>
        absurd (𝔃              T s1 hm) (not_le_of_gt hs0_lt_s1)
      simp only [T, 𝒜                , hs1_S, true_and, not_le] at hs1_not_T
      have hfilt : S.filter (fun u => u < s1) = S.filter (fun u => u ≤ s0) := by
        ext u
        simp only [𝒜                ]
        constructor
        · rintro ⟨hu, hlt⟩
          refine ⟨hu, ?_⟩
          by_contra hgt0
          have hle1 := 𝔁              _ u (𝒜.mpr                 ⟨hu, not_le.mp hgt0⟩)
          exact absurd hle1 (not_le_of_gt hlt)
        · rintro ⟨hu, hle⟩
          exact ⟨hu, lt_of_le_of_lt hle hs0_lt_s1⟩
      rwa [← hfilt]
    · rw [𝓛                               ] at hgt
      have hfilt : S.filter (fun u => u ≤ s0) = S := by
        ext u
        simp only [𝒜                , and_iff_left_iff_imp]
        intro hu
        by_contra hno
        have hu_mem : u ∈ S.filter (fun u => s0 < u) := 𝒜.mpr                 ⟨hu, not_le.mp hno⟩
        rw [hgt] at hu_mem
        exact 𝓓                   u hu_mem
      rwa [hfilt]
  refine ⟨s0, ⟨hs0_S, hs0_lb, hs0_ub⟩, ?_⟩
  intro s1 ⟨_, hs1_lb, hs1_ub⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : S.filter (fun u => u ≤ s1) ⊆ S.filter (fun u => u < s0) := by
      intro u hu
      rw [𝒜                ] at hu ⊢
      exact ⟨hu.1, lt_of_le_of_lt hu.2 hlt⟩
    have hsum := 𝒽                           hsub (f := w)
    omega
  · have hsub : S.filter (fun u => u ≤ s0) ⊆ S.filter (fun u => u < s1) := by
      intro u hu
      rw [𝒜                ] at hu ⊢
      exact ⟨hu.1, lt_of_le_of_lt hu.2 hgt⟩
    have hsum := 𝒽                           hsub (f := w)
    omega

private lemma fiber_weight_inj {r : ℕ} {C : Finset (FlagColumns.Column (r + 1))}
    (hC : C ∈ FlagColumns.supports (r + 1)) (i : Fin r) :
    Set.InjOn colWeight (FlagChains.fiber FlagColumns.color C i : Set (FlagColumns.Column (r + 1))) := by
  have hsup : ∀ a ∈ C, ∀ b ∈ C, FlagColumns.Before a b ∨ FlagColumns.Before b a := by
    simp only [FlagColumns.supports, 𝒜                ] at hC
    exact hC.2
  intro a ha b hb heq
  by_contra hne
  have haC : a ∈ C := (𝒜.mp                 ha).1
  have hbC : b ∈ C := (𝒜.mp                 hb).1
  have ha_card : a.val.card = i.val + 1 := by
    have := congr_arg Fin.val (𝒜.mp                 ha).2
    simp only [FlagColumns.color] at this
    have := a.property.1; omega
  have hb_card : b.val.card = i.val + 1 := by
    have := congr_arg Fin.val (𝒜.mp                 hb).2
    simp only [FlagColumns.color] at this
    have := b.property.1; omega
  rcases hsup a haC b hbC with hab | hba
  · exact absurd heq (ne_of_lt (colWeight_lt (ha_card.trans hb_card.symm) hab hne))
  · exact absurd heq.symm (ne_of_lt (colWeight_lt (hb_card.trans ha_card.symm) hba (Ne.symm hne)))

private lemma fiber_before_iff_weight {r : ℕ} {C : Finset (FlagColumns.Column (r + 1))}
    (hC : C ∈ FlagColumns.supports (r + 1)) (i : Fin r)
    {a b : FlagColumns.Column (r + 1)}
    (ha : a ∈ FlagChains.fiber FlagColumns.color C i)
    (hb : b ∈ FlagChains.fiber FlagColumns.color C i) :
    FlagColumns.Before a b ↔ colWeight a ≤ colWeight b := by
  have hsup : ∀ x ∈ C, ∀ y ∈ C, FlagColumns.Before x y ∨ FlagColumns.Before y x := by
    simp only [FlagColumns.supports, 𝒜                ] at hC
    exact hC.2
  have haC : a ∈ C := (𝒜.mp                 ha).1
  have hbC : b ∈ C := (𝒜.mp                 hb).1
  have hcard : a.val.card = b.val.card := by
    have h1 := congr_arg Fin.val (𝒜.mp                 ha).2
    have h2 := congr_arg Fin.val (𝒜.mp                 hb).2
    simp only [FlagColumns.color] at h1 h2
    have := a.property.1
    have := b.property.1
    omega
  constructor
  · intro hab
    by_cases heq : a = b
    · subst heq; exact le_rfl
    · exact (colWeight_lt hcard hab heq).le
  · intro hle
    by_cases heq : a = b
    · subst heq; exact before_refl a
    · rcases hsup a haC b hbC with hab | hba
      · exact hab
      · exfalso
        have := colWeight_lt hcard.symm hba (Ne.symm heq)
        omega

private noncomputable def beforeSum {r : ℕ} (C : Finset (FlagColumns.Column (r + 1))) (i : Fin r)
    {M : ℕ} (f : FlagChains.Repeats (↥(FlagChains.fiber FlagColumns.color C i)) M)
    (a : ↥(FlagChains.fiber FlagColumns.color C i)) : ℕ := by
  classical
  exact ∑ b : ↥(FlagChains.fiber FlagColumns.color C i),
    if FlagColumns.Before b.1 a.1 ∧ b.1 ≠ a.1 then (f.1 b + 1) else 0

private lemma exists_unique_in_fiber {r : ℕ} (C : Finset (FlagColumns.Column (r + 1)))
    (hC : C ∈ FlagColumns.supports (r + 1)) (i : Fin r) {M : ℕ}
    (f : FlagChains.Repeats (↥(FlagChains.fiber FlagColumns.color C i)) M)
    (k : ℕ) (hk : k < M) :
    ∃! a : ↥(FlagChains.fiber FlagColumns.color C i),
      beforeSum C i f a ≤ k ∧ k < beforeSum C i f a + (f.1 a + 1) := by
  classical
  let F := FlagChains.fiber FlagColumns.color C i
  let S := F.image colWeight
  let w : ℕ → ℕ := fun n =>
    if hn : ∃ b : ↥F, colWeight b.1 = n then f.1 (Classical.choose hn) + 1 else 0
  have hw_at : ∀ a : ↥F, w (colWeight a.1) = f.1 a + 1 := by
    intro a
    have hex : ∃ b : ↥F, colWeight b.1 = colWeight a.1 := ⟨a, rfl⟩
    simp only [w, dif_pos hex]
    have hch := Classical.choose_spec hex
    have heq : Classical.choose hex = a :=
      Subtype.ext (fiber_weight_inj hC i (Classical.choose hex).2 a.2 hch)
    rw [heq]
  have hsum_w : ∑ s ∈ S, w s = M := by
    rw [𝓠                (fiber_weight_inj hC i), ← 𝒾                   F (fun a => w (colWeight a))]
    calc
      ∑ a : ↥F, w (colWeight a.1) = ∑ a : ↥F, (f.1 a + 1) := by
        refine 𝒱                rfl fun a _ => hw_at a
      _ = M := f.2
  have hk' : k < ∑ s ∈ S, w s := hsum_w ▸ hk
  have hpart := interval_partition_sum w k hk'
  have hbefore : ∀ a : ↥F,
      ∑ u ∈ S.filter (fun u => u < colWeight a.1), w u = beforeSum C i f a := by
    intro a
    have hfilt : S.filter (fun u => u < colWeight a.1) =
        (F.filter (fun b => FlagColumns.Before b a.1 ∧ b ≠ a.1)).image colWeight := by
      ext u
      simp only [S, 𝒜                , 𝒬               ]
      constructor
      · rintro ⟨⟨b, hb, rfl⟩, hlt⟩
        refine ⟨b, ⟨hb, ?_, ?_⟩, rfl⟩
        · exact (fiber_before_iff_weight hC i hb a.2).mpr hlt.le
        · intro heq; subst heq; exact lt_irrefl _ hlt
      · rintro ⟨b, ⟨hb, hbef, hne⟩, rfl⟩
        refine ⟨⟨b, hb, rfl⟩, ?_⟩
        have hle := (fiber_before_iff_weight hC i hb a.2).mp hbef
        have hne_w : colWeight b ≠ colWeight a.1 := fun heq =>
          hne (fiber_weight_inj hC i hb a.2 heq)
        omega
    rw [hfilt, 𝓠               ]
    · unfold beforeSum
      rw [← 𝒻                 (p := fun b : ↥F => FlagColumns.Before b.1 a.1 ∧ b.1 ≠ a.1)]
      refine 𝓁              (fun b hb => ⟨b, (𝒜.mp                 hb).1⟩)
        (fun b hb => 𝒜.mpr                 ⟨𝒞               _, (𝒜.mp                 hb).2⟩)
        (fun _ _ _ _ h => congr_arg Subtype.val h)
        (fun b hb => ⟨b.1, 𝒜.mpr                 ⟨b.2, (𝒜.mp                 hb).2⟩, Subtype.ext rfl⟩)
        (fun b hb => hw_at ⟨b, (𝒜.mp                 hb).1⟩)
    · intro x hx y hy
      exact fiber_weight_inj hC i (𝒜.mp                 hx).1 (𝒜.mp                 hy).1
  have hleSum : ∀ a : ↥F,
      ∑ u ∈ S.filter (fun u => u ≤ colWeight a.1), w u = beforeSum C i f a + (f.1 a + 1) := by
    intro a
    have hsplit : S.filter (fun u => u ≤ colWeight a.1) =
        insert (colWeight a.1) (S.filter (fun u => u < colWeight a.1)) := by
      ext u
      simp only [𝒜                , 𝕄                ]
      constructor
      · rintro ⟨hu, hle⟩
        rcases eq_or_lt_of_le hle with rfl | hlt
        · left; rfl
        · right; exact ⟨hu, hlt⟩
      · rintro (rfl | ⟨hu, hlt⟩)
        · exact ⟨𝓀                       _ a.2, le_rfl⟩
        · exact ⟨hu, hlt.le⟩
    rw [hsplit, 𝓚                ]
    · rw [hbefore a, hw_at a, add_comm]
    · simp
  rcases hpart with ⟨s0, ⟨hs0S, hs0_lb, hs0_ub⟩, hs0_uniq⟩
  rcases 𝒬.mp                hs0S with ⟨a0, ha0F, rfl⟩
  let a0' : ↥F := ⟨a0, ha0F⟩
  refine ⟨a0', ⟨?_, ?_⟩, ?_⟩
  · rwa [← hbefore a0']
  · rwa [← hleSum a0']
  · intro a1 ⟨ha1_lb, ha1_ub⟩
    have hs1 := hs0_uniq (colWeight a1.1) ⟨𝓀                       _ a1.2,
      by rwa [hbefore a1], by rwa [hleSum a1]⟩
    exact Subtype.ext (fiber_weight_inj hC i a1.2 ha0F hs1)

private noncomputable def pickInFiber {r : ℕ} (C : Finset (FlagColumns.Column (r + 1)))
    (hC : C ∈ FlagColumns.supports (r + 1)) (i : Fin r) {M : ℕ}
    (f : FlagChains.Repeats (↥(FlagChains.fiber FlagColumns.color C i)) M)
    (k : ℕ) (hk : k < M) : ↥(FlagChains.fiber FlagColumns.color C i) :=
  Classical.choose (exists_unique_in_fiber C hC i f k hk).exists

private lemma pickInFiber_spec {r : ℕ} (C : Finset (FlagColumns.Column (r + 1)))
    (hC : C ∈ FlagColumns.supports (r + 1)) (i : Fin r) {M : ℕ}
    (f : FlagChains.Repeats (↥(FlagChains.fiber FlagColumns.color C i)) M)
    (k : ℕ) (hk : k < M) :
    beforeSum C i f (pickInFiber C hC i f k hk) ≤ k ∧
      k < beforeSum C i f (pickInFiber C hC i f k hk) + (f.1 (pickInFiber C hC i f k hk) + 1) :=
  Classical.choose_spec (exists_unique_in_fiber C hC i f k hk).exists

private lemma pickInFiber_eq_iff {r : ℕ} (C : Finset (FlagColumns.Column (r + 1)))
    (hC : C ∈ FlagColumns.supports (r + 1)) (i : Fin r) {M : ℕ}
    (f : FlagChains.Repeats (↥(FlagChains.fiber FlagColumns.color C i)) M)
    (k : ℕ) (hk : k < M) (a : ↥(FlagChains.fiber FlagColumns.color C i)) :
    pickInFiber C hC i f k hk = a ↔
      beforeSum C i f a ≤ k ∧ k < beforeSum C i f a + (f.1 a + 1) := by
  constructor
  · rintro rfl
    exact pickInFiber_spec C hC i f k hk
  · intro ha
    exact (exists_unique_in_fiber C hC i f k hk).unique (pickInFiber_spec C hC i f k hk) ha

private lemma pickInFiber_mono {r : ℕ} (C : Finset (FlagColumns.Column (r + 1)))
    (hC : C ∈ FlagColumns.supports (r + 1)) (i : Fin r) {M : ℕ}
    (f : FlagChains.Repeats (↥(FlagChains.fiber FlagColumns.color C i)) M)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < M) (hk₂ : k₂ < M) (hle : k₁ ≤ k₂) :
    FlagColumns.Before (pickInFiber C hC i f k₁ hk₁).1 (pickInFiber C hC i f k₂ hk₂).1 := by
  classical
  set a₁ := pickInFiber C hC i f k₁ hk₁
  set a₂ := pickInFiber C hC i f k₂ hk₂
  have h1 := pickInFiber_spec C hC i f k₁ hk₁
  have h2 := pickInFiber_spec C hC i f k₂ hk₂
  have hsup : ∀ x ∈ C, ∀ y ∈ C, FlagColumns.Before x y ∨ FlagColumns.Before y x := by
    simp only [FlagColumns.supports, 𝒜                ] at hC
    exact hC.2
  have ha1C : a₁.1 ∈ C := (𝒜.mp                 a₁.2).1
  have ha2C : a₂.1 ∈ C := (𝒜.mp                 a₂.2).1
  rcases hsup a₁.1 ha1C a₂.1 ha2C with hab | hba
  · exact hab
  · by_cases heq : a₁.1 = a₂.1
    · rw [heq]; exact before_refl _
    · exfalso
      have hsub : beforeSum C i f a₂ + (f.1 a₂ + 1) ≤ beforeSum C i f a₁ := by
        unfold beforeSum
        have hmem : a₂ ∈ 𝒢.filter           (fun b : ↥(FlagChains.fiber FlagColumns.color C i) =>
            FlagColumns.Before b.1 a₁.1 ∧ b.1 ≠ a₁.1) := by
          simp only [𝒜                , 𝒞              , true_and]
          exact ⟨hba, fun h => heq h.symm⟩
        have hle_sum : ∑ b ∈ 𝒢.filter           (fun b : ↥(FlagChains.fiber FlagColumns.color C i) =>
            FlagColumns.Before b.1 a₂.1 ∧ b.1 ≠ a₂.1), (f.1 b + 1) ≤
            ∑ b ∈ (𝒢.filter           (fun b : ↥(FlagChains.fiber FlagColumns.color C i) =>
              FlagColumns.Before b.1 a₁.1 ∧ b.1 ≠ a₁.1)).erase a₂, (f.1 b + 1) := by
          refine 𝒽                           ?_
          intro b hb
          simp only [𝒜                , 𝒞              , true_and, 𝓼               ] at hb ⊢
          refine ⟨fun h => hb.2 (congr_arg Subtype.val h), before_trans hb.1 hba, fun h => ?_⟩
          have hb_eq : b.1 = a₁.1 := h
          have h2a : a₂.1 = a₁.1 := before_antisymm hba (hb_eq ▸ hb.1)
          exact hb.2 (hb_eq.trans h2a.symm)
        have hadd := 𝓒                   
          (𝒢.filter           (fun b : ↥(FlagChains.fiber FlagColumns.color C i) =>
            FlagColumns.Before b.1 a₁.1 ∧ b.1 ≠ a₁.1))
          (fun b => f.1 b + 1) hmem
        simp only [← 𝒻                ]
        omega
      have h1a : beforeSum C i f a₁ ≤ k₁ := h1.1
      have h2b : k₂ < beforeSum C i f a₂ + (f.1 a₂ + 1) := h2.2
      omega

private lemma beforeSum_lt_M {r : ℕ} (C : Finset (FlagColumns.Column (r + 1)))
    (i : Fin r) {M : ℕ}
    (f : FlagChains.Repeats (↥(FlagChains.fiber FlagColumns.color C i)) M)
    (a : ↥(FlagChains.fiber FlagColumns.color C i)) :
    beforeSum C i f a + (f.1 a + 1) ≤ M := by
  classical
  have hnot : a ∉ 𝒢.filter           (fun b : ↥(FlagChains.fiber FlagColumns.color C i) =>
      FlagColumns.Before b.1 a.1 ∧ b.1 ≠ a.1) := by
    simp
  have hsub : insert a (𝒢.filter           (fun b : ↥(FlagChains.fiber FlagColumns.color C i) =>
      FlagColumns.Before b.1 a.1 ∧ b.1 ≠ a.1)) ⊆ 𝒢           := 𝓵                  _
  have hsum := 𝒽                           hsub (f := fun b => f.1 b + 1)
  rw [𝓚                 hnot, f.2] at hsum
  unfold beforeSum
  rw [← 𝒻                ]
  omega

private lemma finite_repeats (β : Type*) [Fintype β] (k : ℕ) :
    Finite (FlagChains.Repeats β k) := by
  refine 𝓴                   (fun f : FlagChains.Repeats β k => fun j : β =>
    (⟨f.1 j, by
      have h := f.2
      have hle : f.1 j + 1 ≤ ∑ x : β, (f.1 x + 1) :=
        𝔰                    (f := fun x : β => f.1 x + 1)
          (fun x _ => 𝓇           _) (𝒞               j)
      omega⟩ : Fin (k + 1))) ?_
  intro a b hab
  apply Subtype.ext
  funext j
  have := congr_arg Fin.val (congr_fun hab j)
  simpa using this

private noncomputable def toWeakCol {r : ℕ} {m : Fin r → ℕ}
    (C : Finset (FlagColumns.Column (r + 1))) (hC : C ∈ FlagColumns.supports (r + 1))
    (f : (i : Fin r) → FlagChains.Repeats (↥(FlagChains.fiber FlagColumns.color C i)) (m i))
    (t : Fin (shape m 0)) : FlagColumns.Column (r + 1) :=
  (pickInFiber C hC (intervalOf m t) (f (intervalOf m t)) (t.val - shape m (intervalOf m t).succ)
    (by
      have hi := intervalOf_spec m t
      have hc := shape_castSucc m (intervalOf m t)
      have h1 := hi.1
      have h2 := hi.2
      omega)).1

private lemma toWeakCol_eq {r : ℕ} {m : Fin r → ℕ}
    (C : Finset (FlagColumns.Column (r + 1))) (hC : C ∈ FlagColumns.supports (r + 1))
    (f : (i : Fin r) → FlagChains.Repeats (↥(FlagChains.fiber FlagColumns.color C i)) (m i))
    (i : Fin r) (t : Fin (shape m 0))
    (hi1 : shape m i.succ ≤ t.val) (hi2 : t.val < shape m i.castSucc) :
    toWeakCol C hC f t = (pickInFiber C hC i (f i) (t.val - shape m i.succ)
      (by have := shape_castSucc m i; omega)).1 := by
  unfold toWeakCol
  have hij : intervalOf m t = i := intervalOf_unique m t hi1 hi2
  subst hij
  rfl

private lemma toWeakCol_mem {r : ℕ} {m : Fin r → ℕ}
    (C : Finset (FlagColumns.Column (r + 1))) (hC : C ∈ FlagColumns.supports (r + 1))
    (f : (i : Fin r) → FlagChains.Repeats (↥(FlagChains.fiber FlagColumns.color C i)) (m i))
    (t : Fin (shape m 0)) : toWeakCol C hC f t ∈ C := by
  unfold toWeakCol
  exact (𝒜.mp                 (pickInFiber C hC _ _ _ _).2).1

private lemma multichain_ext {r : ℕ} {m : Fin r → ℕ}
    {x y : FlagChains.Multichain (FlagColumns.supports (r + 1)) FlagColumns.color m}
    (hC : x.1.1 = y.1.1)
    (hf : ∀ (i : Fin r) (a : FlagColumns.Column (r + 1))
      (hax : a ∈ FlagChains.fiber FlagColumns.color x.1.1 i)
      (hay : a ∈ FlagChains.fiber FlagColumns.color y.1.1 i),
      (x.2 i).1 ⟨a, hax⟩ = (y.2 i).1 ⟨a, hay⟩) : x = y := by
  rcases x with ⟨⟨Cx, hCx⟩, fx⟩
  rcases y with ⟨⟨Cy, hCy⟩, fy⟩
  dsimp at hC hf
  subst hC
  congr 1
  funext i
  exact Subtype.ext (funext fun ⟨a, ha⟩ => hf i a ha ha)

private lemma weakChain_ext {r : ℕ} {m : Fin r → ℕ} {x y : WeakChain r m}
    (h : x.col = y.col) : x = y := by
  cases x; cases y; simp only at h; subst h; rfl

private noncomputable def toWeakChain {r : ℕ} {m : Fin r → ℕ}
    (mc : FlagChains.Multichain (FlagColumns.supports (r + 1)) FlagColumns.color m) :
    WeakChain r m :=
  { col := toWeakCol mc.1.1 mc.1.2 mc.2
    mono := by
      intro t₁ t₂ hle
      let i₁ := intervalOf m t₁
      let i₂ := intervalOf m t₂
      have hi1_lb : shape m i₁.succ ≤ t₁.val := (intervalOf_spec m t₁).1
      have hi1_ub : t₁.val < shape m i₁.castSucc := (intervalOf_spec m t₁).2
      have hi2_lb : shape m i₂.succ ≤ t₂.val := (intervalOf_spec m t₂).1
      have hi2_ub : t₂.val < shape m i₂.castSucc := (intervalOf_spec m t₂).2
      have hlt_i : i₂ ≤ i₁ := by
        by_contra hgt
        have h1 : i₁ < i₂ := not_le.mp hgt
        have hle' : i₁.succ ≤ i₂.castSucc :=
          Fin.le_iff_val_le_val.mpr (by have : i₁.val < i₂.val := h1; show i₁.val + 1 ≤ i₂.val; omega)
        have hsh := shape_mono_val m hle'
        have ht12 : t₁.val ≤ t₂.val := hle
        omega
      rcases eq_or_lt_of_le hlt_i with heq | hlt
      · have hk1 : t₁.val - shape m i₁.succ < m i₁ := by
          have := shape_castSucc m i₁; omega
        have hk2 : t₂.val - shape m i₁.succ < m i₁ := by
          have := shape_castSucc m i₁
          have h2a : shape m i₁.succ ≤ t₂.val := heq ▸ hi2_lb
          have h2b : t₂.val < shape m i₁.castSucc := heq ▸ hi2_ub
          omega
        rw [toWeakCol_eq mc.1.1 mc.1.2 mc.2 i₁ t₁ hi1_lb hi1_ub,
            toWeakCol_eq mc.1.1 mc.1.2 mc.2 i₁ t₂ (heq ▸ hi2_lb) (heq ▸ hi2_ub)]
        exact pickInFiber_mono mc.1.1 mc.1.2 i₁ (mc.2 i₁) hk1 hk2 (by
          have : t₁.val ≤ t₂.val := hle; omega)
      · have h1 := toWeakCol_mem mc.1.1 mc.1.2 mc.2 t₁
        have h2 := toWeakCol_mem mc.1.1 mc.1.2 mc.2 t₂
        have hc1 : FlagColumns.color (toWeakCol mc.1.1 mc.1.2 mc.2 t₁) = i₁ := by
          rw [toWeakCol_eq mc.1.1 mc.1.2 mc.2 i₁ t₁ hi1_lb hi1_ub]
          exact (𝒜.mp                 (pickInFiber mc.1.1 mc.1.2 i₁ (mc.2 i₁) _ _).2).2
        have hc2 : FlagColumns.color (toWeakCol mc.1.1 mc.1.2 mc.2 t₂) = i₂ := by
          rw [toWeakCol_eq mc.1.1 mc.1.2 mc.2 i₂ t₂ hi2_lb hi2_ub]
          exact (𝒜.mp                 (pickInFiber mc.1.1 mc.1.2 i₂ (mc.2 i₂) _ _).2).2
        have hsup : ∀ a ∈ mc.1.1, ∀ b ∈ mc.1.1,
            FlagColumns.Before a b ∨ FlagColumns.Before b a := by
          have hC := mc.1.2
          simp only [FlagColumns.supports, 𝒜                ] at hC
          exact hC.2
        rcases hsup _ h1 _ h2 with hab | hba
        · exact hab
        · exfalso
          have hcard := hba.1
          have h1v := congr_arg Fin.val hc1
          have h2v := congr_arg Fin.val hc2
          simp only [FlagColumns.color] at h1v h2v
          have p1 := (toWeakCol mc.1.1 mc.1.2 mc.2 t₁).property.1
          have p2 := (toWeakCol mc.1.1 mc.1.2 mc.2 t₂).property.1
          have hi_lt : i₂.val < i₁.val := hlt
          omega
    color_eq := by
      intro i t hi1 hi2
      rw [toWeakCol_eq mc.1.1 mc.1.2 mc.2 i t hi1 hi2]
      exact (𝒜.mp                 (pickInFiber mc.1.1 mc.1.2 i (mc.2 i) _ _).2).2 }

private noncomputable def ofWeakChain {r : ℕ} {m : Fin r → ℕ} (wc : WeakChain r m) :
    FlagChains.Multichain (FlagColumns.supports (r + 1)) FlagColumns.color m := by
  classical
  let C : Finset (FlagColumns.Column (r + 1)) := 𝒢.image           wc.col
  have hC : C ∈ FlagColumns.supports (r + 1) := by
    simp only [FlagColumns.supports, 𝒜                , 𝕂                  ,
      𝓵                 , true_and]
    intro a ha b hb
    rcases 𝒬.mp                ha with ⟨t₁, _, rfl⟩
    rcases 𝒬.mp                hb with ⟨t₂, _, rfl⟩
    rcases le_total t₁ t₂ with h12 | h21
    · left; exact wc.mono t₁ t₂ h12
    · right; exact wc.mono t₂ t₁ h21
  let f : (i : Fin r) → FlagChains.Repeats (↥(FlagChains.fiber FlagColumns.color C i)) (m i) :=
    fun i =>
      ⟨fun a => (𝒢.filter           (fun t : Fin (shape m 0) => wc.col t = a.1)).card - 1, by
        have hnon : ∀ a : ↥(FlagChains.fiber FlagColumns.color C i),
            0 < (𝒢.filter           (fun t : Fin (shape m 0) => wc.col t = a.1)).card := by
          intro a
          have haC := (𝒜.mp                 a.2).1
          rcases 𝒬.mp                haC with ⟨t, _, ht⟩
          exact 𝓦.mpr               ⟨t, 𝒜.mpr                 ⟨𝒞               t, ht⟩⟩
        have hsum1 : ∑ a : ↥(FlagChains.fiber FlagColumns.color C i),
            ((𝒢.filter           (fun t : Fin (shape m 0) => wc.col t = a.1)).card - 1 + 1) =
            ∑ a : ↥(FlagChains.fiber FlagColumns.color C i),
              (𝒢.filter           (fun t : Fin (shape m 0) => wc.col t = a.1)).card := by
          refine 𝒱                rfl fun a _ => ?_
          have := hnon a
          omega
        have hcoe := 𝒾                   (FlagChains.fiber FlagColumns.color C i)
          (fun a => (𝒢.filter           (fun t : Fin (shape m 0) => wc.col t = a)).card)
        rw [hsum1, hcoe]
        have hcard_eq : (∑ a ∈ FlagChains.fiber FlagColumns.color C i,
            (𝒢.filter           (fun t : Fin (shape m 0) => wc.col t = a)).card) =
            (𝒢.filter           (fun t : Fin (shape m 0) =>
              FlagColumns.color (wc.col t) = i)).card := by
          rw [← 𝓳                  ]
          · congr 1
            ext t
            simp only [𝓷                 , 𝒜                , 𝒞              , true_and,
              FlagChains.fiber, C, 𝒬               ]
            constructor
            · rintro ⟨a, ⟨⟨u, _, rfl⟩, hcol⟩, hta⟩
              rw [hta]; exact hcol
            · intro hcol
              exact ⟨wc.col t, ⟨⟨t, rfl⟩, hcol⟩, rfl⟩
          · intro a _ b _ hab
            dsimp [𝓹             ]
            rw [𝓰                   ]
            intro t hta htb
            simp only [𝒜                , 𝒞              , true_and] at hta htb
            exact hab (hta.symm.trans htb)
        rw [hcard_eq]
        have hfilt_eq : 𝒢.filter           (fun t : Fin (shape m 0) =>
            FlagColumns.color (wc.col t) = i) =
            𝒢.filter           (fun t : Fin (shape m 0) =>
              shape m i.succ ≤ t.val ∧ t.val < shape m i.castSucc) := by
          ext t
          simp only [𝒜                , 𝒞              , true_and]
          constructor
          · intro hcol
            have hj := intervalOf_spec m t
            have hcolj := wc.color_eq (intervalOf m t) t hj.1 hj.2
            have : intervalOf m t = i := hcolj.symm.trans hcol
            rwa [← this]
          · intro ⟨h1, h2⟩
            exact wc.color_eq i t h1 h2
        rw [hfilt_eq]
        have himg : (𝒢.filter           (fun t : Fin (shape m 0) =>
            shape m i.succ ≤ t.val ∧ t.val < shape m i.castSucc)).image Fin.val =
            𝓈          (shape m i.succ) (shape m i.castSucc) := by
          ext k
          simp only [𝒬               , 𝒜                , 𝒞              , true_and,
            𝒵             ]
          constructor
          · rintro ⟨t, ht, rfl⟩; exact ht
          · rintro ⟨h1, h2⟩
            have hk0 : k < shape m 0 := lt_of_lt_of_le h2 (shape_mono_val m (Fin.zero_le _))
            exact ⟨⟨k, hk0⟩, ⟨h1, h2⟩, rfl⟩
        rw [← 𝒩                              _ Fin.val_injective, himg, 𝔈           ]
        have := shape_castSucc m i
        omega⟩
  exact ⟨⟨C, hC⟩, f⟩

private lemma ofWeakChain_toWeakChain (r : ℕ) (m : Fin r → ℕ)
    (mc : FlagChains.Multichain (FlagColumns.supports (r + 1)) FlagColumns.color m) :
    ofWeakChain (toWeakChain mc) = mc := by
  classical
  rcases mc with ⟨⟨C, hC⟩, f⟩
  have hCeq : 𝒢.image           (toWeakCol C hC f) = C := by
    ext a
    simp only [𝒬               , 𝒞              , true_and]
    constructor
    · rintro ⟨t, rfl⟩
      exact toWeakCol_mem C hC f t
    · intro haC
      let i := FlagColumns.color a
      let a' : ↥(FlagChains.fiber FlagColumns.color C i) :=
        ⟨a, 𝒜.mpr                 ⟨haC, rfl⟩⟩
      let k := beforeSum C i (f i) a'
      have hk_lt : k < m i := by
        have := beforeSum_lt_M C i (f i) a'
        omega
      have ht_lt : shape m i.succ + k < shape m 0 := by
        have h1 := shape_castSucc m i
        have h2 := shape_mono_val m (Fin.zero_le i.castSucc)
        omega
      let t : Fin (shape m 0) := ⟨shape m i.succ + k, ht_lt⟩
      refine ⟨t, ?_⟩
      have hi1 : shape m i.succ ≤ t.val := by show shape m i.succ ≤ shape m i.succ + k; omega
      have hi2 : t.val < shape m i.castSucc := by
        have := shape_castSucc m i
        show shape m i.succ + k < shape m i.castSucc
        omega
      rw [toWeakCol_eq C hC f i t hi1 hi2]
      have hpick : pickInFiber C hC i (f i) (t.val - shape m i.succ)
          (by have := shape_castSucc m i; omega) = a' := by
        rw [pickInFiber_eq_iff]
        have hsub : t.val - shape m i.succ = k := by
          show shape m i.succ + k - shape m i.succ = k
          omega
        rw [hsub]
        exact ⟨le_rfl, by omega⟩
      exact congr_arg Subtype.val hpick
  refine multichain_ext hCeq ?_
  intro i a hax hay
  dsimp [ofWeakChain, toWeakChain]
  let a' : ↥(FlagChains.fiber FlagColumns.color C i) := ⟨a, hay⟩
  let imgMap : Fin ((f i).1 a' + 1) → Fin (shape m 0) := fun k =>
    ⟨shape m i.succ + beforeSum C i (f i) a' + k.val, by
      have h1 := beforeSum_lt_M C i (f i) a'
      have h2 := shape_castSucc m i
      have h3 := shape_mono_val m (Fin.zero_le i.castSucc)
      omega⟩
  have himg : 𝒢.filter           (fun t : Fin (shape m 0) => toWeakCol C hC f t = a) =
      𝒢.image           imgMap := by
    ext t
    simp only [𝒜                , 𝒞              , true_and, 𝒬               ]
    constructor
    · intro ht
      have hcol : FlagColumns.color (toWeakCol C hC f t) = i := by
        rw [ht]; exact (𝒜.mp                 hay).2
      let j := intervalOf m t
      have hj1 : shape m j.succ ≤ t.val := (intervalOf_spec m t).1
      have hj2 : t.val < shape m j.castSucc := (intervalOf_spec m t).2
      have hcolj : FlagColumns.color (toWeakCol C hC f t) = j := by
        rw [toWeakCol_eq C hC f j t hj1 hj2]
        exact (𝒜.mp                 (pickInFiber C hC j (f j) _ _).2).2
      have hij : j = i := hcolj.symm.trans hcol
      have hj1' : shape m i.succ ≤ t.val := hij ▸ hj1
      have hj2' : t.val < shape m i.castSucc := hij ▸ hj2
      rw [toWeakCol_eq C hC f i t hj1' hj2'] at ht
      have hpeq : pickInFiber C hC i (f i) (t.val - shape m i.succ)
          (by have := shape_castSucc m i; omega) = a' := Subtype.ext ht
      rw [pickInFiber_eq_iff] at hpeq
      have h1 := hpeq.1
      have h2 := hpeq.2
      let k : Fin ((f i).1 a' + 1) := ⟨t.val - shape m i.succ - beforeSum C i (f i) a', by omega⟩
      refine ⟨k, Fin.ext ?_⟩
      show shape m i.succ + beforeSum C i (f i) a' + (t.val - shape m i.succ - beforeSum C i (f i) a') = t.val
      omega
    · rintro ⟨k, rfl⟩
      have hi1 : shape m i.succ ≤ (imgMap k).val := by
        show shape m i.succ ≤ shape m i.succ + beforeSum C i (f i) a' + k.val; omega
      have hi2 : (imgMap k).val < shape m i.castSucc := by
        have h1 := beforeSum_lt_M C i (f i) a'
        have h2 := shape_castSucc m i
        show shape m i.succ + beforeSum C i (f i) a' + k.val < shape m i.castSucc
        omega
      rw [toWeakCol_eq C hC f i (imgMap k) hi1 hi2]
      have hpeq : pickInFiber C hC i (f i) ((imgMap k).val - shape m i.succ)
          (by have := shape_castSucc m i; omega) = a' := by
        rw [pickInFiber_eq_iff]
        have hsub : (imgMap k).val - shape m i.succ = beforeSum C i (f i) a' + k.val := by
          show shape m i.succ + beforeSum C i (f i) a' + k.val - shape m i.succ =
            beforeSum C i (f i) a' + k.val
          omega
        rw [hsub]
        exact ⟨Nat.le_add_right _ _, by omega⟩
      exact congr_arg Subtype.val hpeq
  have himg_card : (𝒢.filter           (fun t : Fin (shape m 0) => toWeakCol C hC f t = a)).card =
      (f i).1 a' + 1 := by
    rw [himg, 𝒩                             ]
    · simp only [𝓅               , 𝓃               ]
    · intro k₁ k₂ hk
      exact Fin.ext (by
        have := congr_arg Fin.val hk
        change shape m i.succ + beforeSum C i (f i) a' + k₁.val =
          shape m i.succ + beforeSum C i (f i) a' + k₂.val at this
        omega)
  have hsub : (𝒢.filter           (fun t : Fin (shape m 0) => toWeakCol C hC f t = a)).card - 1 =
      (f i).1 a' := by omega
  convert hsub
  rfl

private lemma toWeakChain_ofWeakChain (r : ℕ) (m : Fin r → ℕ) (wc : WeakChain r m) :
    toWeakChain (ofWeakChain wc) = wc := by
  classical
  rcases wc with ⟨col, hmono, hcol_eq⟩
  apply weakChain_ext
  funext t
  dsimp [toWeakChain]
  let i := intervalOf m t
  have hi1 : shape m i.succ ≤ t.val := (intervalOf_spec m t).1
  have hi2 : t.val < shape m i.castSucc := (intervalOf_spec m t).2
  have hi_le : t.val - shape m i.succ < m i := by
    have := shape_castSucc m i
    omega
  let C := (ofWeakChain ⟨col, hmono, hcol_eq⟩).1.1
  have hC : C ∈ FlagColumns.supports (r + 1) := (ofWeakChain ⟨col, hmono, hcol_eq⟩).1.2
  let f := (ofWeakChain ⟨col, hmono, hcol_eq⟩).2
  change toWeakCol C hC f t = col t
  rw [toWeakCol_eq C hC f i t hi1 hi2]
  have hC_eq : C = 𝒢.image           col := rfl
  have ha_mem : col t ∈ FlagChains.fiber FlagColumns.color C i := by
    rw [hC_eq]
    exact 𝒜.mpr                 ⟨𝓀                       _ (𝒞               t), hcol_eq i t hi1 hi2⟩
  let a : ↥(FlagChains.fiber FlagColumns.color C i) := ⟨col t, ha_mem⟩
  suffices hsuff : pickInFiber C hC i (f i) (t.val - shape m i.succ) hi_le = a by
    exact congr_arg Subtype.val hsuff
  rw [pickInFiber_eq_iff]
  let U : Finset (Fin (shape m 0)) := 𝒢.filter           (fun u =>
    shape m i.succ ≤ u.val ∧ u.val < shape m i.castSucc)
  have hU_col : ∀ u, u ∈ U ↔ FlagColumns.color (col u) = i := by
    intro u
    simp only [U, 𝒜                , 𝒞              , true_and]
    constructor
    · intro hu
      exact hcol_eq i u hu.1 hu.2
    · intro hc
      have hj := intervalOf_spec m u
      have hij : intervalOf m u = i := (hcol_eq (intervalOf m u) u hj.1 hj.2).symm.trans hc
      rwa [← hij]
  let Ult : Finset (Fin (shape m 0)) := U.filter (fun u =>
    FlagColumns.Before (col u) a.1 ∧ col u ≠ a.1)
  let Ueq : Finset (Fin (shape m 0)) := U.filter (fun u => col u = a.1)
  have hUlt_card : Ult.card = beforeSum C i (f i) a := by
    have hbi : Ult = (FlagChains.fiber FlagColumns.color C i |>.filter
        (fun b => FlagColumns.Before b a.1 ∧ b ≠ a.1)).biUnion
        (fun b => 𝒢.filter           (fun u : Fin (shape m 0) => col u = b)) := by
      ext u
      simp only [Ult, 𝒜                , 𝓷                 , 𝒞              , true_and,
        FlagChains.fiber, hC_eq, 𝒬               ]
      constructor
      · rintro ⟨huU, hbef, hne⟩
        exact ⟨col u, ⟨⟨⟨u, rfl⟩, (hU_col u).mp huU⟩, hbef, hne⟩, rfl⟩
      · rintro ⟨b, ⟨⟨_, hcolb⟩, hbef, hne⟩, rfl⟩
        exact ⟨(hU_col u).mpr hcolb, hbef, hne⟩
    rw [hbi, 𝓳                  ]
    · unfold beforeSum
      rw [← 𝒻                ]
      refine 𝓁              (fun b hb => ⟨b, (𝒜.mp                 hb).1⟩)
        (fun b hb => 𝒜.mpr                 ⟨𝒞               _, (𝒜.mp                 hb).2⟩)
        (fun _ _ _ _ h => congr_arg Subtype.val h)
        (fun b hb => ⟨b.1, 𝒜.mpr                 ⟨b.2, (𝒜.mp                 hb).2⟩, Subtype.ext rfl⟩)
        (fun b hb => ?_)
      have hpos : 0 < (𝒢.filter           (fun u : Fin (shape m 0) => col u = b)).card := by
        have hbC := (𝒜.mp                 (𝒜.mp                 hb).1).1
        rw [hC_eq] at hbC
        rcases 𝒬.mp                hbC with ⟨u, _, hu⟩
        exact 𝓦.mpr               ⟨u, 𝒜.mpr                 ⟨𝒞               u, hu⟩⟩
      dsimp [f, ofWeakChain]
      omega
    · intro x _ y _ hxy
      dsimp [𝓹             ]
      rw [𝓰                   ]
      intro u hux huy
      simp only [𝒜                , 𝒞              , true_and] at hux huy
      exact hxy (hux.symm.trans huy)
  have hUeq_card : Ueq.card = (f i).1 a + 1 := by
    have hUeq_eq : Ueq = 𝒢.filter           (fun u : Fin (shape m 0) => col u = a.1) := by
      ext u
      simp only [Ueq, 𝒜                , 𝒞              , true_and, and_iff_right_iff_imp]
      intro hu
      rw [hU_col, hu]
      exact (𝒜.mp                 a.2).2
    rw [hUeq_eq]
    have hpos : 0 < (𝒢.filter           (fun u : Fin (shape m 0) => col u = a.1)).card :=
      𝓦.mpr               ⟨t, 𝒜.mpr                 ⟨𝒞               t, rfl⟩⟩
    dsimp [f, ofWeakChain]
    omega
  have hUlt_sub : Ult ⊆ U.filter (fun u => u.val < t.val) := by
    intro u hu
    simp only [Ult, 𝒜                ] at hu ⊢
    refine ⟨hu.1, ?_⟩
    by_contra hge
    have htu : t ≤ u := Fin.le_iff_val_le_val.mpr (not_lt.mp hge)
    have hba : FlagColumns.Before a.1 (col u) := hmono t u htu
    exact hu.2.2 (before_antisymm hu.2.1 hba)
  have hUle_sub : U.filter (fun u => u.val ≤ t.val) ⊆ Ult ∪ Ueq := by
    intro u hu
    simp only [𝒜                , 𝕀               , Ult, Ueq] at hu ⊢
    have hle_ut : u ≤ t := Fin.le_iff_val_le_val.mpr hu.2
    have hbef : FlagColumns.Before (col u) a.1 := hmono u t hle_ut
    by_cases heq : col u = a.1
    · right; exact ⟨hu.1, heq⟩
    · left; exact ⟨hu.1, hbef, heq⟩
  have hcard_lt : (U.filter (fun u => u.val < t.val)).card = t.val - shape m i.succ := by
    have himg : (U.filter (fun u => u.val < t.val)).image Fin.val =
        𝓈          (shape m i.succ) t.val := by
      ext k
      simp only [𝒬               , 𝒜                , 𝒞              , true_and,
        U, 𝒵             ]
      constructor
      · rintro ⟨u, ⟨⟨h1, _⟩, h3⟩, rfl⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩
        have hk0 : k < shape m 0 := lt_trans h2 t.isLt
        exact ⟨⟨k, hk0⟩, ⟨⟨h1, lt_trans h2 hi2⟩, h2⟩, rfl⟩
    rw [← 𝒩                              _ Fin.val_injective, himg, 𝔈           ]
  have hcard_le : (U.filter (fun u => u.val ≤ t.val)).card = t.val - shape m i.succ + 1 := by
    have himg : (U.filter (fun u => u.val ≤ t.val)).image Fin.val =
        𝒳          (shape m i.succ) t.val := by
      ext k
      simp only [𝒬               , 𝒜                , 𝒞              , true_and,
        U, 𝒯             ]
      constructor
      · rintro ⟨u, ⟨⟨h1, _⟩, h3⟩, rfl⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩
        have hk0 : k < shape m 0 := lt_of_le_of_lt h2 t.isLt
        exact ⟨⟨k, hk0⟩, ⟨⟨h1, lt_of_le_of_lt h2 hi2⟩, h2⟩, rfl⟩
    rw [← 𝒩                              _ Fin.val_injective, himg, 𝓲           ]
    omega
  have h1 := 𝒿                   hUlt_sub
  have h2 := le_trans (𝒿                   hUle_sub) (𝕌                    Ult Ueq)
  omega

private noncomputable def multichainEquivWeakChain (r : ℕ) (m : Fin r → ℕ) :
    FlagChains.Multichain (FlagColumns.supports (r + 1)) FlagColumns.color m ≃ WeakChain r m :=
  ⟨toWeakChain, ofWeakChain, ofWeakChain_toWeakChain r m, toWeakChain_ofWeakChain r m⟩

private structure SubTable (k : ℕ) (lam : Fin k → ℕ) where
  val : (a : Fin k) → Fin (lam a) → Fin k
  row_mono : ∀ a, Monotone (val a)
  col_strict : ∀ (a b : Fin k), a.val + 1 = b.val →
    ∀ (t : ℕ) (ha : t < lam a) (hb : t < lam b), val a ⟨t, ha⟩ < val b ⟨t, hb⟩

private lemma finite_subTable (k : ℕ) (lam : Fin k → ℕ) : Finite (SubTable k lam) := by
  refine 𝓴                   (fun T : SubTable k lam => T.val) ?_
  intro a b hab
  cases a; cases b
  simp only at hab
  subst hab
  rfl

private lemma subTable_ext {k : ℕ} {lam : Fin k → ℕ} {T₁ T₂ : SubTable k lam}
    (h : T₁.val = T₂.val) : T₁ = T₂ := by
  cases T₁; cases T₂; simp only at h; subst h; rfl

private noncomputable def subTableColFun {r : ℕ} {m : Fin r → ℕ}
    (T : SubTable (r + 1) (shape m)) (t : Fin (shape m 0)) :
    Fin ((intervalOf m t).val + 1) → Fin (r + 1) := fun a =>
  let i := intervalOf m t
  let hi := intervalOf_spec m t
  T.val ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.succ_le_of_lt (Nat.lt_succ_of_lt i.isLt))⟩
    ⟨t.val, lt_of_lt_of_le hi.2 (shape_mono_val m (Fin.le_iff_val_le_val.mpr (by
      have ha : a.val < i.val + 1 := a.isLt
      show a.val ≤ i.val; omega)))⟩

private lemma subTableColFun_strictMono {r : ℕ} {m : Fin r → ℕ}
    (T : SubTable (r + 1) (shape m)) (t : Fin (shape m 0)) :
    StrictMono (subTableColFun T t) := by
  intro a b hlt
  have hstep : ∀ d : ℕ, ∀ (a b : Fin ((intervalOf m t).val + 1)), b.val - a.val = d + 1 →
      subTableColFun T t a < subTableColFun T t b := by
    intro d
    induction d with
    | zero =>
      intro a b hd
      have ha : a.val < (intervalOf m t).val + 1 := a.isLt
      have hb : b.val < (intervalOf m t).val + 1 := b.isLt
      have hi : (intervalOf m t).val < r := (intervalOf m t).isLt
      exact T.col_strict ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
        (by show a.val + 1 = b.val; omega) t.val _ _
    | succ d ih =>
      intro a b hd
      have ha : a.val < (intervalOf m t).val + 1 := a.isLt
      have hb : b.val < (intervalOf m t).val + 1 := b.isLt
      have hi : (intervalOf m t).val < r := (intervalOf m t).isLt
      let c : Fin ((intervalOf m t).val + 1) := ⟨a.val + 1, by omega⟩
      have hac : subTableColFun T t a < subTableColFun T t c :=
        T.col_strict ⟨a.val, by omega⟩ ⟨c.val, by omega⟩
          (by show a.val + 1 = a.val + 1; rfl) t.val _ _
      have hcb : subTableColFun T t c < subTableColFun T t b :=
        ih c b (by show b.val - (a.val + 1) = d + 1; omega)
      exact lt_trans hac hcb
  exact hstep (b.val - a.val - 1) a b (by have : a.val < b.val := hlt; omega)

private noncomputable def subTableCol {r : ℕ} {m : Fin r → ℕ}
    (T : SubTable (r + 1) (shape m)) (t : Fin (shape m 0)) : FlagColumns.Column (r + 1) :=
  let s := 𝒢.image           (subTableColFun T t)
  have hs_card : s.card = (intervalOf m t).val + 1 := by
    rw [𝒩                              _ (subTableColFun_strictMono T t).injective,
      𝓅               , 𝓃               ]
  ⟨s, by omega, by have := (intervalOf m t).isLt; omega⟩

private lemma subTableCol_card {r : ℕ} {m : Fin r → ℕ}
    (T : SubTable (r + 1) (shape m)) (t : Fin (shape m 0)) :
    (subTableCol T t).val.card = (intervalOf m t).val + 1 := by
  unfold subTableCol
  dsimp only
  rw [𝒩                              _ (subTableColFun_strictMono T t).injective,
    𝓅               , 𝓃               ]

private lemma subTableCol_entries {r : ℕ} {m : Fin r → ℕ}
    (T : SubTable (r + 1) (shape m)) (t : Fin (shape m 0)) (a : Fin (subTableCol T t).val.card) :
    FlagColumns.entries (subTableCol T t) a =
      T.val ⟨a.val, by have := (subTableCol T t).property.2; omega⟩ ⟨t.val, by
        have hcard := subTableCol_card T t
        have ha : a.val < (subTableCol T t).val.card := a.isLt
        have hi := intervalOf_spec m t
        have hle_fin : (⟨a.val, by have := (subTableCol T t).property.2; omega⟩ : Fin (r + 1)) ≤
            (intervalOf m t).castSucc :=
          Fin.le_iff_val_le_val.mpr (show a.val ≤ (intervalOf m t).val by omega)
        have hle := shape_mono_val m hle_fin
        exact lt_of_lt_of_le hi.2 hle⟩ := by
  have hcard : (subTableCol T t).val.card = (intervalOf m t).val + 1 := subTableCol_card T t
  let g : Fin (subTableCol T t).val.card → Fin (r + 1) := fun b =>
    subTableColFun T t (Fin.cast hcard b)
  have hg_mem : ∀ b, g b ∈ (subTableCol T t).val := fun b => by
    unfold subTableCol
    exact 𝓀                       _ (𝒞               _)
  have hg_strict : StrictMono g := fun b₁ b₂ hlt =>
    subTableColFun_strictMono T t hlt
  have huniq : g = ⇑((subTableCol T t).val.orderEmbOfFin rfl) :=
    𝔾                           rfl hg_mem hg_strict
  have ha := congr_fun huniq a
  change g a = FlagColumns.entries (subTableCol T t) a at ha
  rw [← ha]
  rfl

private noncomputable def weakChainToSubTable {r : ℕ} {m : Fin r → ℕ}
    (wc : WeakChain r m) : SubTable (r + 1) (shape m) :=
  { val := fun a t =>
      if ha : a.val < r then
        let t' : Fin (shape m 0) := ⟨t.val, lt_of_lt_of_le t.isLt (shape_mono_val m (Fin.zero_le a))⟩
        let i := intervalOf m t'
        have hi1 : shape m i.succ ≤ t'.val := (intervalOf_spec m t').1
        have hi2 : t'.val < shape m i.castSucc := (intervalOf_spec m t').2
        have hai : a.val < i.val + 1 := by
          by_contra hle
          have hle' : i.succ ≤ a :=
            Fin.le_iff_val_le_val.mpr (show i.val + 1 ≤ a.val by omega)
          have := shape_mono_val m hle'
          have : t.val < shape m a := t.isLt
          have ht' : t'.val = t.val := rfl
          omega
        have hcard : a.val < (wc.col t').val.card := by
          have hcol := congr_arg Fin.val (wc.color_eq i t' hi1 hi2)
          simp only [FlagColumns.color] at hcol
          have := (wc.col t').property.1
          omega
        FlagColumns.entries (wc.col t') ⟨a.val, hcard⟩
      else
        Fin.elim0 (by
          have hlast : a = Fin.last r := Fin.ext (by rw [Fin.val_last]; have := a.isLt; omega)
          have ht : t.val < shape m a := t.isLt
          have h0 : shape m a = 0 := hlast ▸ shape_last m
          omega)
    row_mono := by
      intro a t₁ t₂ hle
      by_cases ha : a.val < r
      · simp only [dif_pos ha]
        let t₁' : Fin (shape m 0) := ⟨t₁.val, lt_of_lt_of_le t₁.isLt (shape_mono_val m (Fin.zero_le a))⟩
        let t₂' : Fin (shape m 0) := ⟨t₂.val, lt_of_lt_of_le t₂.isLt (shape_mono_val m (Fin.zero_le a))⟩
        have hbef : FlagColumns.Before (wc.col t₁') (wc.col t₂') := wc.mono t₁' t₂' hle
        rcases hbef with ⟨h1, h2⟩
        exact h2 ⟨a.val, by
          let i₂ := intervalOf m t₂'
          have hi2_1 : shape m i₂.succ ≤ t₂'.val := (intervalOf_spec m t₂').1
          have hi2_2 : t₂'.val < shape m i₂.castSucc := (intervalOf_spec m t₂').2
          have hcol := congr_arg Fin.val (wc.color_eq i₂ t₂' hi2_1 hi2_2)
          simp only [FlagColumns.color] at hcol
          have := (wc.col t₂').property.1
          have hai : a.val < i₂.val + 1 := by
            by_contra hno
            have hle_fin : i₂.succ ≤ a :=
              Fin.le_iff_val_le_val.mpr (show i₂.val + 1 ≤ a.val by omega)
            have := shape_mono_val m hle_fin
            have ht2 : t₂.val < shape m a := t₂.isLt
            have ht2' : t₂'.val = t₂.val := rfl
            omega
          omega⟩
      · exfalso
        have hlast : a = Fin.last r := Fin.ext (by rw [Fin.val_last]; have := a.isLt; omega)
        have ht : t₁.val < shape m a := t₁.isLt
        have h0 : shape m a = 0 := hlast ▸ shape_last m
        omega
    col_strict := by
      intro a b hab t ha hb
      have hbr : b.val < r := by
        by_contra hno
        have hlast : b = Fin.last r := Fin.ext (by rw [Fin.val_last]; have := b.isLt; omega)
        have h0 : shape m b = 0 := hlast ▸ shape_last m
        omega
      have har : a.val < r := by omega
      simp only [dif_pos har, dif_pos hbr]
      exact (FlagColumns.entries (wc.col ⟨t, _⟩)).strictMono (by show a.val < b.val; omega) }

private noncomputable def subTableToWeakChain {r : ℕ} {m : Fin r → ℕ}
    (T : SubTable (r + 1) (shape m)) : WeakChain r m :=
  { col := subTableCol T
    mono := by
      intro t₁ t₂ hle
      let i₁ := intervalOf m t₁
      let i₂ := intervalOf m t₂
      have hi1_1 : shape m i₁.succ ≤ t₁.val := (intervalOf_spec m t₁).1
      have hi2_2 : t₂.val < shape m i₂.castSucc := (intervalOf_spec m t₂).2
      have hle_i : i₂ ≤ i₁ := by
        by_contra hgt
        have h1 : i₁ < i₂ := not_le.mp hgt
        have hle_fin : i₁.succ ≤ i₂.castSucc :=
          Fin.le_iff_val_le_val.mpr (show i₁.val + 1 ≤ i₂.val by have : i₁.val < i₂.val := h1; omega)
        have hsh := shape_mono_val m hle_fin
        have : t₁.val ≤ t₂.val := hle
        omega
      have hc1 := subTableCol_card T t₁
      have hc2 := subTableCol_card T t₂
      refine ⟨by have : i₂.val ≤ i₁.val := hle_i; omega, fun j => ?_⟩
      rw [subTableCol_entries T t₁ (Fin.castLE _ j), subTableCol_entries T t₂ j]
      exact T.row_mono ⟨j.val, by have := (subTableCol T t₂).property.2; omega⟩
        (by show t₁.val ≤ t₂.val; exact hle)
    color_eq := by
      intro i t hi1 hi2
      have hc := subTableCol_card T t
      have heq := intervalOf_unique m t hi1 hi2
      exact Fin.ext (by simp [FlagColumns.color, hc, heq]) }

private noncomputable def weakChainEquivSubTable (r : ℕ) (m : Fin r → ℕ) :
    WeakChain r m ≃ SubTable (r + 1) (shape m) := by
  refine ⟨weakChainToSubTable, subTableToWeakChain, ?_, ?_⟩
  · intro wc
    rcases wc with ⟨col, hmono, hcol_eq⟩
    apply weakChain_ext
    funext t
    apply Subtype.ext
    rw [← 𝒴                               (col t).val rfl]
    dsimp only [subTableToWeakChain]
    have hcard_eq : (subTableCol (weakChainToSubTable ⟨col, hmono, hcol_eq⟩) t).val.card = (col t).val.card := by
      rw [subTableCol_card]
      have hi := intervalOf_spec m t
      have := congr_arg Fin.val (hcol_eq (intervalOf m t) t hi.1 hi.2)
      simp only [FlagColumns.color] at this
      have := (col t).property.1
      omega
    rw [← 𝒴                               (subTableCol _ t).val rfl]
    ext x
    simp only [𝒬               , 𝒞              , true_and]
    have hent : ∀ a : Fin (col t).val.card,
        FlagColumns.entries (subTableCol (weakChainToSubTable ⟨col, hmono, hcol_eq⟩) t) (Fin.cast hcard_eq.symm a) =
          FlagColumns.entries (col t) a := by
      intro a
      rw [subTableCol_entries]
      have har : a.val < r := by
        have := (col t).property.2
        have := a.isLt
        omega
      dsimp only [weakChainToSubTable]
      change (if ha : a.val < r then _ else _) = _
      rw [dif_pos har]
      rfl
    constructor
    · rintro ⟨a, rfl⟩
      have hround : Fin.cast hcard_eq.symm (Fin.cast hcard_eq a) = a := Fin.ext rfl
      have ha' := hent (Fin.cast hcard_eq a)
      rw [hround] at ha'
      exact ⟨Fin.cast hcard_eq a, ha'.symm⟩
    · rintro ⟨a, rfl⟩
      exact ⟨Fin.cast hcard_eq.symm a, hent a⟩
  · intro T
    rcases T with ⟨val, hrm, hcs⟩
    apply subTable_ext
    funext a t
    by_cases ha : a.val < r
    · dsimp [weakChainToSubTable, subTableToWeakChain]
      simp only [dif_pos ha]
      rw [subTableCol_entries]
    · exfalso
      have hlast : a = Fin.last r := Fin.ext (by rw [Fin.val_last]; have := a.isLt; omega)
      have ht : t.val < shape m a := t.isLt
      have h0 : shape m a = 0 := hlast ▸ shape_last m
      omega

private lemma subTable_row_ge {k : ℕ} {lam : Fin (k + 1) → ℕ}
    (hlam : ∀ a : Fin k, lam a.succ ≤ lam a.castSucc)
    (T : SubTable (k + 1) lam) (a : Fin (k + 1)) (t : Fin (lam a)) :
    a.val ≤ (T.val a t).val := by
  have hrec : ∀ m : ℕ, ∀ (hm : m < k + 1) (t : Fin (lam ⟨m, hm⟩)),
      m ≤ (T.val ⟨m, hm⟩ t).val := by
    intro m
    induction m with
    | zero => intro _ _; exact 𝓇           _
    | succ m ih =>
      intro hm t
      have hm0 : m < k + 1 := by omega
      have hle : lam ⟨m + 1, hm⟩ ≤ lam ⟨m, hm0⟩ := hlam ⟨m, by omega⟩
      have ht_val : t.val < lam ⟨m + 1, hm⟩ := t.isLt
      have ht0 : t.val < lam ⟨m, hm0⟩ := lt_of_lt_of_le ht_val hle
      have hlt := T.col_strict ⟨m, hm0⟩ ⟨m + 1, hm⟩ rfl t.val ht0 ht_val
      have ihm := ih hm0 ⟨t.val, ht0⟩
      have hlt_v : (T.val ⟨m, hm0⟩ ⟨t.val, ht0⟩).val < (T.val ⟨m + 1, hm⟩ ⟨t.val, ht_val⟩).val := hlt
      have hteq : (⟨t.val, ht_val⟩ : Fin (lam ⟨m + 1, hm⟩)) = t := Fin.ext rfl
      rw [hteq] at hlt_v
      omega
  exact hrec a.val a.isLt t

private noncomputable def toBranch {k : ℕ} (lam : Fin (k + 1) → ℕ)
    (hlam : ∀ a : Fin k, lam a.succ ≤ lam a.castSucc) (T : SubTable (k + 1) lam) :
    (ν : ↥(𝒦                (fun a : Fin k => 𝒳          (lam a.succ) (lam a.castSucc)))) ×
      SubTable k ν.1 := by
  classical
  let S : (a : Fin k) → Finset (Fin (lam a.castSucc)) := fun a =>
    𝒢.filter           (fun t : Fin (lam a.castSucc) => (T.val a.castSucc t).val < k)
  let νFun : Fin k → ℕ := fun a => (S a).card
  have hS_lower : ∀ a : Fin k, ∀ u v : Fin (lam a.castSucc), u ≤ v → v ∈ S a → u ∈ S a := by
    intro a u v huv hv
    simp only [S, 𝒜                , 𝒞              , true_and] at hv ⊢
    exact lt_of_le_of_lt (T.row_mono a.castSucc huv) hv
  have hS_iff : ∀ (a : Fin k) (t : Fin (lam a.castSucc)),
      (T.val a.castSucc t).val < k ↔ t.val < νFun a :=
    fun a t => by simpa [S, νFun] using lower_fin_lt_card (S a) (hS_lower a) t
  have hν_mem : νFun ∈ 𝒦                (fun a : Fin k => 𝒳          (lam a.succ) (lam a.castSucc)) := by
    rw [𝒥                   ]
    intro a
    rw [𝒯             ]
    constructor
    · have hsub : 𝒪            (lam a.succ) ⊆ (S a).image Fin.val := by
        intro t ht
        rw [𝒰               ] at ht
        rw [𝒬               ]
        have ht0 : t < lam a.castSucc := lt_of_lt_of_le ht (hlam a)
        refine ⟨⟨t, ht0⟩, 𝒜.mpr                 ⟨𝒞               _, ?_⟩, rfl⟩
        have hlt := T.col_strict a.castSucc a.succ rfl t ht0 ht
        have hlt_k := (T.val a.succ ⟨t, ht⟩).isLt
        exact lt_of_lt_of_le hlt (by omega)
      have hc := 𝒿                   hsub
      rw [𝓍                , 𝒩                              _ Fin.val_injective] at hc
      exact hc
    · exact (𝕏                     _ _).trans (by simp)
  let T' : SubTable k νFun :=
    { val := fun a t =>
        have ht0 : t.val < lam a.castSucc :=
          lt_of_lt_of_le t.isLt ((𝒯.mp              (𝒥.mp                    hν_mem a)).2)
        ⟨(T.val a.castSucc ⟨t.val, ht0⟩).val, (hS_iff a ⟨t.val, ht0⟩).mpr t.isLt⟩
      row_mono := by
        intro a t₁ t₂ hle
        exact T.row_mono a.castSucc (Fin.le_iff_val_le_val.mpr hle)
      col_strict := by
        intro a b hab t ha hb
        exact T.col_strict a.castSucc b.castSucc (by simpa using hab) t _ _ }
  exact ⟨⟨νFun, hν_mem⟩, T'⟩

private noncomputable def ofBranch {k : ℕ} (lam : Fin (k + 1) → ℕ)
    (x : (ν : ↥(𝒦                (fun a : Fin k => 𝒳          (lam a.succ) (lam a.castSucc)))) ×
      SubTable k ν.1) : SubTable (k + 1) lam :=
  let νFun := x.1.1
  let hν_mem := x.1.2
  let T' := x.2
  { val := fun a t =>
      if ha : a.val < k then
        let a' : Fin k := ⟨a.val, ha⟩
        if ht : t.val < νFun a' then
          (T'.val a' ⟨t.val, ht⟩).castSucc
        else
          Fin.last k
      else
        Fin.last k
    row_mono := by
      intro a t₁ t₂ hle
      by_cases ha : a.val < k
      · simp only [dif_pos ha]
        split_ifs with h1 h2 h2
        · exact Fin.le_iff_val_le_val.mpr (T'.row_mono ⟨a.val, ha⟩ hle)
        · exact Fin.le_last _
        · exfalso; have : t₁.val ≤ t₂.val := hle; omega
        · exact le_rfl
      · simp only [dif_neg ha]; exact le_rfl
    col_strict := by
      intro a b hab t ha hb
      have har : a.val < k := by have := b.isLt; omega
      have hν := 𝒯.mp              (𝒥.mp                    hν_mem ⟨a.val, har⟩)
      have hb_eq : (⟨a.val, har⟩ : Fin k).succ = b := Fin.ext (by simpa using hab)
      have hta : t < νFun ⟨a.val, har⟩ := lt_of_lt_of_le (hb_eq ▸ hb) hν.1
      simp only [dif_pos har, dif_pos hta]
      by_cases hbr : b.val < k
      · simp only [dif_pos hbr]
        split_ifs with htb
        · exact T'.col_strict ⟨a.val, har⟩ ⟨b.val, hbr⟩ (by simpa using hab) t hta htb
        · exact Fin.castSucc_lt_last _
      · simp only [dif_neg hbr]
        exact Fin.castSucc_lt_last _ }

private lemma ofBranch_toBranch {k : ℕ} (lam : Fin (k + 1) → ℕ)
    (hlam : ∀ a : Fin k, lam a.succ ≤ lam a.castSucc) (T : SubTable (k + 1) lam) :
    ofBranch lam (toBranch lam hlam T) = T := by
  classical
  apply subTable_ext
  funext a t
  induction a using Fin.lastCases with
  | last =>
    dsimp [ofBranch, toBranch]
    have hnot : ¬ k < k := Nat.lt_irrefl k
    rw [dif_neg hnot]
    have hge := subTable_row_ge hlam T (Fin.last k) t
    have hlt := (T.val (Fin.last k) t).isLt
    rw [Fin.val_last] at hge
    exact Fin.ext (by rw [Fin.val_last]; omega)
  | cast a' =>
    dsimp [ofBranch, toBranch]
    have ha : a'.val < k := a'.isLt
    rw [dif_pos ha]
    set S := 𝒢.filter           (fun u : Fin (lam a'.castSucc) => (T.val a'.castSucc u).val < k)
    have hS_lower : ∀ u v : Fin (lam a'.castSucc), u ≤ v → v ∈ S → u ∈ S := by
      intro u v huv hv
      simp only [S, 𝒜                , 𝒞              , true_and] at hv ⊢
      exact lt_of_le_of_lt (T.row_mono a'.castSucc huv) hv
    have hiff := lower_fin_lt_card S hS_lower t
    split_ifs with ht
    · apply Fin.ext; rfl
    · apply Fin.ext
      have hge : k ≤ (T.val a'.castSucc t).val :=
        not_lt.mp (fun hlt => ht (hiff.mp (𝒜.mpr                 ⟨𝒞               _, hlt⟩)))
      have hlt := (T.val a'.castSucc t).isLt
      rw [Fin.val_last]
      omega

private lemma toBranch_ofBranch {k : ℕ} (lam : Fin (k + 1) → ℕ)
    (hlam : ∀ a : Fin k, lam a.succ ≤ lam a.castSucc)
    (x : (ν : ↥(𝒦                (fun a : Fin k => 𝒳          (lam a.succ) (lam a.castSucc)))) ×
      SubTable k ν.1) :
    toBranch lam hlam (ofBranch lam x) = x := by
  classical
  rcases x with ⟨⟨νFun, hν_mem⟩, T'⟩
  have hν_eq : (toBranch lam hlam (ofBranch lam ⟨⟨νFun, hν_mem⟩, T'⟩)).1.1 = νFun := by
    funext a
    dsimp [toBranch, ofBranch]
    have ha : a.val < k := a.isLt
    have himg : (𝒢.filter           (fun t : Fin (lam a.castSucc) =>
        (if ha' : a.val < k then
          if ht : t.val < νFun a then
            (T'.val a ⟨t.val, ht⟩).castSucc
          else Fin.last k
        else Fin.last k).val < k)).image Fin.val =
        𝒪            (νFun a) := by
      ext u
      simp only [𝒬               , 𝒜                , 𝒞              , true_and, 𝒰               ,
        dif_pos ha]
      constructor
      · rintro ⟨t, ht, rfl⟩
        by_contra hge
        simp only [dif_neg hge, Fin.val_last, lt_self_iff_false] at ht
      · intro hu
        have hle := (𝒯.mp              (𝒥.mp                    hν_mem a)).2
        refine ⟨⟨u, lt_of_lt_of_le hu hle⟩, ?_, rfl⟩
        rw [dif_pos hu]
        exact (T'.val a ⟨u, hu⟩).isLt
    have hcard := congr_arg 𝕐           himg
    rw [𝒩                              _ Fin.val_injective, 𝓍                ] at hcard
    exact hcard
  have hbranch_ext : ∀ (x y : (ν : ↥(𝒦                (fun a : Fin k => 𝒳          (lam a.succ) (lam a.castSucc)))) × SubTable k ν.1),
      x.1.1 = y.1.1 → (∀ (a : Fin k) (t : ℕ) (htx : t < x.1.1 a) (hty : t < y.1.1 a),
        x.2.val a ⟨t, htx⟩ = y.2.val a ⟨t, hty⟩) → x = y := by
    rintro ⟨⟨νx, hx⟩, ⟨vx, hrx, hcx⟩⟩ ⟨⟨νy, hy⟩, ⟨vy, hry, hcy⟩⟩ hν hval
    dsimp at hν hval
    subst hν
    congr 1
    congr 1
    funext a ⟨t, ht⟩
    exact hval a t ht ht
  refine hbranch_ext _ _ hν_eq fun a t htx hty => ?_
  apply Fin.ext
  dsimp [toBranch, ofBranch]
  have ha : a.val < k := a.isLt
  rw [dif_pos ha, dif_pos hty]
  rfl

private noncomputable def subTableEquivBranch {k : ℕ} (lam : Fin (k + 1) → ℕ)
    (hlam : ∀ a : Fin k, lam a.succ ≤ lam a.castSucc) :
    SubTable (k + 1) lam ≃
      (ν : ↥(𝒦                (fun a : Fin k => 𝒳          (lam a.succ) (lam a.castSucc)))) ×
        SubTable k ν.1 :=
  ⟨toBranch lam hlam, ofBranch lam, ofBranch_toBranch lam hlam, toBranch_ofBranch lam hlam⟩

private def gtCountInc : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 1
  | n + 1, μ =>
    ∑ ν ∈ 𝒦                (fun i : Fin n => 𝒳          (μ i.castSucc) (μ i.succ)),
      gtCountInc n ν

private lemma card_subTable_eq_gtCountInc :
    ∀ (k : ℕ) (lam : Fin k → ℕ), Antitone lam →
      𝓑        (SubTable k lam) = gtCountInc k (lam ∘ Fin.rev) := by
  intro k
  induction k with
  | zero =>
    intro lam _
    have huniq : Unique (SubTable 0 lam) :=
      { default :=
          { val := fun a => Fin.elim0 a
            row_mono := fun a => Fin.elim0 a
            col_strict := fun a => Fin.elim0 a }
        uniq := fun T => by
          cases T
          congr 1
          funext a
          exact Fin.elim0 a }
    letI := huniq
    simp [gtCountInc]
  | succ k ih =>
    intro lam hlam
    have hlam' : ∀ a : Fin k, lam a.succ ≤ lam a.castSucc :=
      fun a => hlam (Fin.castSucc_le_succ a)
    have hcard := 𝓋              (subTableEquivBranch lam hlam')
    have : ∀ ν : ↥(𝒦                (fun a : Fin k => 𝒳          (lam a.succ) (lam a.castSucc))),
        Finite (SubTable k ν.1) := fun ν => finite_subTable k ν.1
    rw [hcard, 𝓨             , 𝒾                  
      (𝒦                (fun a : Fin k => 𝒳          (lam a.succ) (lam a.castSucc)))
      (fun ν => 𝓑        (SubTable k ν))]
    unfold gtCountInc
    refine 𝓁              (fun ν _ => ν ∘ Fin.rev) ?_ ?_ ?_ ?_
    · intro ν hν
      rw [𝒥                   ] at hν ⊢
      intro i
      have hi := 𝒯.mp              (hν (Fin.rev i))
      have h1 : (lam ∘ Fin.rev) i.castSucc = lam (Fin.rev i).succ :=
        congrArg lam (Fin.ext (by simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; have := i.isLt; omega))
      have h2 : (lam ∘ Fin.rev) i.succ = lam (Fin.rev i).castSucc :=
        congrArg lam (Fin.ext (by simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; have := i.isLt; omega))
      rw [h1, h2]
      exact 𝒯.mpr              hi
    · intro ν₁ _ ν₂ _ heq
      funext a
      have := congr_fun heq (Fin.rev a)
      simpa [𝓽            ] using this
    · intro ν' hν'
      refine ⟨ν' ∘ Fin.rev, ?_, ?_⟩
      · rw [𝒥                   ] at hν' ⊢
        intro a
        have ha := 𝒯.mp              (hν' (Fin.rev a))
        have h1 : (lam ∘ Fin.rev) (Fin.rev a).castSucc = lam a.succ :=
          congrArg lam (Fin.ext (by simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; have := a.isLt; omega))
        have h2 : (lam ∘ Fin.rev) (Fin.rev a).succ = lam a.castSucc :=
          congrArg lam (Fin.ext (by simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; have := a.isLt; omega))
        rw [h1, h2] at ha
        exact 𝒯.mpr              ha
      · funext i
        simp [𝓽            ]
    · intro ν hν
      rw [𝒥                   ] at hν
      have hν_anti : Antitone ν := by
        rcases k with _ | n
        · intro a; exact Fin.elim0 a
        · intro a b hab
          have hmono : Monotone (fun i : Fin (n + 1) => -(ν i : ℤ)) := by
            rw [Fin.monotone_iff_le_succ]
            intro c
            have ha1 := (𝒯.mp              (hν c.castSucc)).1
            have ha2 := (𝒯.mp              (hν c.succ)).2
            have hcast : c.castSucc.succ = c.succ.castSucc := Fin.ext rfl
            rw [← hcast] at ha2
            have := le_trans ha2 ha1
            omega
          have h1 : -(ν a : ℤ) ≤ -(ν b : ℤ) := hmono hab
          omega
      exact ih ν hν_anti

end Part1Comb

section Part1Det

private lemma det_sum_rows {n : ℕ} (s : Fin n → Finset ℕ) (f : Fin n → ℕ → Fin n → ℚ) :
    (𝒹         fun i j => ∑ k ∈ s i, f i k j).det =
      ∑ y ∈ 𝒦                s, (𝒹         fun i j => f i (y i) j).det := by
  rw [← 𝓮                    (𝒹         fun i j => ∑ k ∈ s i, f i k j)]
  simp_rw [← 𝓮                    (𝒹         fun i j => f i _ j)]
  simp only [𝔣                , 𝔘                     , 𝒶              ]
  conv_lhs =>
    arg 2; ext σ
    rw [𝓯                   , 𝓧             ]
  rw [𝓾              ]

private lemma bernoulli_natDegree (k : ℕ) : (𝓂                    k).natDegree = k := by
  apply le_antisymm
  · rw [𝔊                                        ]
    intro N hN
    rw [𝓆                         , if_neg (not_le.mpr hN)]
  · apply 𝔎                                 
    rw [𝓆                         , if_pos le_rfl, 𝔇           , _root_.bernoulli_zero,
      𝔄              ]
    norm_num

private lemma bernoulli_monic (k : ℕ) : (𝓂                    k).Monic := by
  rw [𝔏               , 𝔍                      , bernoulli_natDegree, 𝓆                         ,
    if_pos le_rfl, 𝔇           , _root_.bernoulli_zero, 𝔄              ]
  norm_num

private lemma gtCountInc_eq_vandermonde :
    ∀ (n : ℕ) (μ : Fin (n + 1) → ℕ), Monotone μ →
      (gtCountInc (n + 1) μ : ℚ) * (n.superFactorial : ℚ) =
        (𝓔                  (fun i : Fin (n + 1) => (μ i + i.val : ℚ))).det := by
  intro n
  induction n with
  | zero =>
    intro μ _
    unfold gtCountInc
    have hem : 𝒦                (fun i : Fin 0 => 𝒳          (μ i.castSucc) (μ i.succ)) =
        𝒢           := 𝔒                           _
    rw [hem]
    simp [gtCountInc, 𝓭                      , 𝔛                ]
  | succ n ih =>
    intro μ hμ
    let x : Fin (n + 2) → ℕ := fun i => μ i + i.val
    have hx_le : ∀ i : Fin (n + 1), x i.castSucc ≤ x i.succ := by
      intro i
      have hi := hμ (Fin.castSucc_le_succ i)
      change μ i.castSucc + i.val ≤ μ i.succ + (i.val + 1)
      omega
    let M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℚ :=
      𝒹         fun i j => (𝓂                    j.val).eval (x i : ℚ)
    have hM_det : (𝓔                  (fun i => (x i : ℚ))).det = M.det :=
      𝔢                                                      (fun i => (x i : ℚ))
        (fun j => 𝓂                    j.val)
        (fun j => bernoulli_natDegree j.val)
        (fun j => bernoulli_monic j.val)
    let B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℚ :=
      𝒹         fun i k =>
        Fin.cases (if k = 0 then 1 else 0)
          (fun i' => (if k = i'.succ then 1 else 0) - (if k = i'.castSucc then 1 else 0)) i
    have hB_tri : B.IsLowerTriangular := by
      intro i k hik
      refine Fin.cases (fun hik0 => ?_) (fun i' hik1 => ?_) i hik
      · simp only [B, 𝒶              , Fin.cases_zero]
        have hk0 : k ≠ 0 := by intro h; subst h; exact Fin.not_lt_zero _ hik0
        exact if_neg hk0
      · simp only [B, 𝒶              , Fin.cases_succ]
        have hk1 : k ≠ i'.succ := by
          intro h; subst h; exact lt_irrefl _ hik1
        have hk2 : k ≠ i'.castSucc := by
          intro h; subst h
          exact lt_irrefl _ (lt_trans (Fin.castSucc_lt_succ) hik1)
        simp [hk1, hk2]
    have hB_diag : ∀ i : Fin (n + 2), B i i = 1 := by
      intro i
      refine Fin.cases (by simp [B]) (fun i' => ?_) i
      simp only [B, 𝒶              , Fin.cases_succ, if_true]
      have hne : i'.succ ≠ i'.castSucc := by
        intro h; exact absurd (congr_arg Fin.val h) (by simp)
      simp [hne]
    have hB_det : B.det = 1 := by
      rw [𝔞                               B hB_tri]
      exact 𝔶                  fun i _ => hB_diag i
    have hBM_00 : (B * M) 0 0 = 1 := by
      simp only [𝓜               , B, M, 𝒶              , Fin.cases_zero, ite_mul, one_mul,
        zero_mul, 𝓖                 , 𝒞              , if_true, Fin.val_zero,
        𝓥                        , 𝓩                  ]
    have hBM_succ0 : ∀ i' : Fin (n + 1), (B * M) i'.succ 0 = 0 := by
      intro i'
      simp only [𝓜               , B, M, 𝒶              , Fin.cases_succ, sub_mul, ite_mul,
        one_mul, zero_mul, 𝓏                     , 𝓖                 , 𝒞              , if_true,
        Fin.val_zero, 𝓥                        , 𝓩                  , sub_self]
    have hBM_sub : (B * M).submatrix Fin.succ Fin.succ =
        𝒹         fun i' j' : Fin (n + 1) =>
          (j'.val + 1 : ℚ) * ∑ k ∈ 𝓈          (x i'.castSucc) (x i'.succ), (k : ℚ) ^ j'.val := by
      ext i' j'
      simp only [𝔙                     , 𝓜               , B, M, 𝒶              , Fin.cases_succ,
        sub_mul, ite_mul, one_mul, zero_mul, 𝓏                     , 𝓖                 ,
        𝒞              , if_true, Fin.val_succ]
      rw [𝓘                             , 𝓘                             ]
      have hsub := 𝔨                            (fun k : ℕ => (k : ℚ) ^ j'.val) (hx_le i')
      have hdiff : ∑ k ∈ 𝒪            (x i'.succ), (k : ℚ) ^ j'.val -
          ∑ k ∈ 𝒪            (x i'.castSucc), (k : ℚ) ^ j'.val =
          ∑ k ∈ 𝓈          (x i'.castSucc) (x i'.succ), (k : ℚ) ^ j'.val := by linarith
      rw [← hdiff]
      ring
    have hBM_det : (B * M).det = ((B * M).submatrix Fin.succ Fin.succ).det := by
      rw [𝔜                          , Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul, hBM_00, Fin.succAbove_zero, hBM_succ0,
        mul_zero, zero_mul, 𝔭                    , add_zero]
    have hmul_det : M.det = ((B * M).submatrix Fin.succ Fin.succ).det := by
      rw [← hBM_det, 𝔡             , hB_det, one_mul]
    have hmul_row := 𝔟                  (fun j' : Fin (n + 1) => (j'.val + 1 : ℚ))
      (𝒹         fun i' j' : Fin (n + 1) =>
        ∑ k ∈ 𝓈          (x i'.castSucc) (x i'.succ), (k : ℚ) ^ j'.val)
    rw [hBM_sub] at hmul_det
    change M.det = (𝒹         fun i' j' : Fin (n + 1) =>
      (j'.val + 1 : ℚ) * (𝒹         fun i' j' : Fin (n + 1) =>
        ∑ k ∈ 𝓈          (x i'.castSucc) (x i'.succ), (k : ℚ) ^ j'.val) i' j').det at hmul_det
    rw [hmul_row] at hmul_det
    have hfact : (∏ j' : Fin (n + 1), (j'.val + 1 : ℚ)) = ((n + 1).factorial : ℚ) := by
      rw [Fin.prod_univ_eq_prod_range (fun k => (k + 1 : ℚ)) (n + 1)]
      norm_cast
      exact 𝔲                                      (n + 1)
    rw [hfact, det_sum_rows] at hmul_det
    have hsum_eq : (∑ y ∈ 𝒦                (fun i' : Fin (n + 1) =>
        𝓈          (x i'.castSucc) (x i'.succ)),
        (𝒹         fun i' j' : Fin (n + 1) => (y i' : ℚ) ^ j'.val).det) =
        ∑ ν ∈ 𝒦                (fun i' : Fin (n + 1) => 𝒳          (μ i'.castSucc) (μ i'.succ)),
          (gtCountInc (n + 1) ν : ℚ) * (n.superFactorial : ℚ) := by
      refine 𝓁              (fun y _ => fun i' => y i' - i'.val) ?_ ?_ ?_ ?_
      · intro y hy
        rw [𝒥                   ] at hy ⊢
        intro i'
        have hi := 𝒵.mp              (hy i')
        change x i'.castSucc ≤ y i' ∧ y i' < x i'.succ at hi
        rw [𝒯             ]
        show μ i'.castSucc ≤ y i' - i'.val ∧ y i' - i'.val ≤ μ i'.succ
        have : x i'.castSucc = μ i'.castSucc + i'.val := rfl
        have : x i'.succ = μ i'.succ + (i'.val + 1) := rfl
        omega
      · intro y₁ hy₁ y₂ hy₂ heq
        rw [𝒥                   ] at hy₁ hy₂
        funext i'
        have h1 := (𝒵.mp              (hy₁ i')).1
        have h2 := (𝒵.mp              (hy₂ i')).1
        have he := congr_fun heq i'
        have hx : i'.val ≤ x i'.castSucc := by change i'.val ≤ μ i'.castSucc + i'.val; omega
        omega
      · intro ν hν
        rw [𝒥                   ] at hν
        refine ⟨fun i' => ν i' + i'.val, ?_, ?_⟩
        · rw [𝒥                   ]
          intro i'
          have hi := 𝒯.mp              (hν i')
          rw [𝒵             ]
          change μ i'.castSucc + i'.val ≤ ν i' + i'.val ∧ ν i' + i'.val < μ i'.succ + (i'.val + 1)
          omega
        · funext i'; simp
      · intro y hy
        rw [𝒥                   ] at hy
        have hν_mono : Monotone (fun i' => y i' - i'.val) := by
          rw [Fin.monotone_iff_le_succ]
          intro a
          have ha1 := 𝒵.mp              (hy a.castSucc)
          have ha2 := 𝒵.mp              (hy a.succ)
          have hμ_eq : μ a.castSucc.succ = μ a.succ.castSucc := congrArg μ (Fin.ext rfl)
          have h1 : y a.castSucc < μ a.succ.castSucc + (a.val + 1) := by
            have h1' : y a.castSucc < μ a.castSucc.succ + (a.val + 1) := ha1.2
            linarith
          have h2 : μ a.succ.castSucc + (a.val + 1) ≤ y a.succ := ha2.1
          show y a.castSucc - a.val ≤ y a.succ - (a.val + 1)
          omega
        have hcast_eq : (fun i' : Fin (n + 1) => (y i' : ℚ)) =
            fun i' => ((y i' - i'.val : ℕ) + i'.val : ℚ) := by
          funext i'
          have hi := (𝒵.mp              (hy i')).1
          have hx : i'.val ≤ x i'.castSucc := by change i'.val ≤ μ i'.castSucc + i'.val; omega
          have hle : i'.val ≤ y i' := le_trans hx hi
          norm_cast
          omega
        have hvand : (𝒹         fun i' j' : Fin (n + 1) => (y i' : ℚ) ^ j'.val) =
            𝓔                  (fun i' => ((y i' - i'.val : ℕ) + i'.val : ℚ)) := by
          ext i' j'
          simp only [𝒶              , 𝔗                       ]
          rw [congr_fun hcast_eq i']
        rw [hvand, ← ih _ hν_mono]
    have hsf : ((n + 1).factorial : ℚ) * (n.superFactorial : ℚ) = ((n + 1).superFactorial : ℚ) := by
      norm_cast
    have hgt : (gtCountInc (n + 2) μ : ℚ) =
        ∑ ν ∈ 𝒦                (fun i' : Fin (n + 1) => 𝒳          (μ i'.castSucc) (μ i'.succ)),
          (gtCountInc (n + 1) ν : ℚ) := by
      norm_cast
    have hx_cast : (fun i : Fin (n + 2) => (x i : ℚ)) = fun i => (μ i : ℚ) + i.val := by
      funext i; simp [x]
    rw [hgt, ← hsf, ← hx_cast, hM_det]
    rw [hsum_eq, ← 𝔪             ] at hmul_det
    linarith [hmul_det]

private lemma card_Icc_fin {r : ℕ} (p q : Fin r) (hpq : p ≤ q) :
    (𝒳          p q).card = q.val - p.val + 1 := by
  have himg : (𝒳          p q).image Fin.val = 𝒳          p.val q.val := by
    ext k
    simp only [𝒬               , 𝒯             ]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · rintro ⟨h1, h2⟩
      exact ⟨⟨k, lt_of_le_of_lt h2 q.isLt⟩, ⟨h1, h2⟩, rfl⟩
  rw [← 𝒩                              _ Fin.val_injective, himg, 𝓲           ]
  have : p.val ≤ q.val := hpq
  omega

private lemma shape_sub_shape {r : ℕ} (m : Fin r → ℕ) (p q : Fin r) (hpq : p ≤ q) :
    shape m p.castSucc - shape m q.succ = ∑ i ∈ 𝒳          p q, m i := by
  unfold shape
  have h1 : ∀ i ∈ (𝒢           : Finset (Fin r)),
      (if q.succ.val ≤ i.val then m i else 0) ≤
        (if p.castSucc.val ≤ i.val then m i else 0) := by
    intro i _
    split_ifs with hq hp
    · exact le_rfl
    · exfalso; apply hp; change p.val ≤ i.val; change q.val + 1 ≤ i.val at hq; have : p.val ≤ q.val := hpq; omega
    · exact 𝓇           _
    · exact le_rfl
  rw [← 𝔥                       𝒢           h1]
  trans ∑ i : Fin r, (if i ∈ 𝒳          p q then m i else 0)
  · refine 𝒱                rfl fun i _ => ?_
    simp only [𝒯             , Fin.val_castSucc, Fin.val_succ, Fin.le_def]
    have hpq' : p.val ≤ q.val := hpq
    split_ifs <;> omega
  · rw [𝔬                 , 𝔤                ]

private lemma superFactorial_pos (n : ℕ) : 0 < n.superFactorial := by
  induction n with
  | zero => simp [𝓭                      ]
  | succ n ih =>
    rw [Nat.superFactorial_succ]
    exact Nat.mul_pos (Nat.factorial_pos _) ih

private lemma gtCountInc_eq_weyl (r : ℕ) (m : Fin r → ℕ) :
    (gtCountInc (r + 1) (shape m ∘ Fin.rev) : ℚ) = FlagWeyl.weyl m := by
  have hmono : Monotone (shape m ∘ Fin.rev) := by
    intro a b hab
    exact shape_mono_val m (Fin.rev_le_rev.mpr hab)
  have hv := gtCountInc_eq_vandermonde r (shape m ∘ Fin.rev) hmono
  have hsf := 𝔚                                           (R := ℚ) r
  have hsf_pos : (0 : ℚ) < (r.superFactorial : ℚ) := by
    norm_cast
    exact superFactorial_pos r
  rw [← hsf, 𝓎                     , 𝓎                     ] at hv
  have hweyl_eq : FlagWeyl.weyl m =
      (∏ i : Fin (r + 1), ∏ j ∈ 𝔅          i,
        (((shape m (Fin.rev j) : ℚ) + j.val) - ((shape m (Fin.rev i) : ℚ) + i.val))) /
      (∏ i : Fin (r + 1), ∏ j ∈ 𝔅          i, ((j.val : ℚ) - i.val)) := by
    rw [← 𝓫                      ]
    simp_rw [← 𝓫                      ]
    unfold FlagWeyl.weyl
    rw [𝔱                 ]
    refine 𝔸               (fun I _ =>
        (⟨Fin.rev I.val.2.succ, Fin.rev I.val.1.castSucc⟩ : (i : Fin (r + 1)) × Fin (r + 1)))
      ?_ ?_ ?_ ?_
    · intro I _
      rw [𝓻               ]
      exact ⟨𝒞               _, 𝔂.mpr              (Fin.rev_lt_rev.mpr (Fin.lt_def.mpr
        (by show I.val.1.val < I.val.2.val + 1; have := I.2; omega)))⟩
    · intro I₁ _ I₂ _ heq
      have hfst := congr_arg Sigma.fst heq
      have hsnd := Fin.rev_injective (eq_of_heq (Sigma.ext_iff.mp heq).2)
      have h1 : I₁.val.1 = I₂.val.1 := Fin.ext (by simpa using congr_arg Fin.val hsnd)
      have h2 : I₁.val.2 = I₂.val.2 := by
        apply Fin.ext
        have := congr_arg Fin.val (Fin.rev_injective hfst)
        change I₁.val.2.val + 1 = I₂.val.2.val + 1 at this
        omega
      exact Subtype.ext (Prod.ext h1 h2)
    · rintro ⟨i, j⟩ hij
      rw [𝓻               , 𝔂             , Fin.lt_def] at hij
      have hlt : i.val < j.val := hij.2
      let p : Fin r := ⟨r - j.val, by have := j.isLt; omega⟩
      let q : Fin r := ⟨r - i.val - 1, by have := j.isLt; omega⟩
      have hpq : p ≤ q := Fin.le_iff_val_le_val.mpr (by show r - j.val ≤ r - i.val - 1; omega)
      refine ⟨⟨(p, q), hpq⟩, 𝒞               _, ?_⟩
      have hi_eq : Fin.rev q.succ = i := by
        apply Fin.ext
        rw [Fin.val_rev]
        change r + 1 - (r - i.val - 1 + 1 + 1) = i.val
        have := j.isLt; omega
      have hj_eq : Fin.rev p.castSucc = j := by
        apply Fin.ext
        rw [Fin.val_rev]
        change r + 1 - (r - j.val + 1) = j.val
        have := j.isLt; omega
      exact Sigma.ext hi_eq (heq_of_eq hj_eq)
    · intro I _
      have hpq : I.val.1 ≤ I.val.2 := I.2
      have hcells : (FlagWeyl.cells I).card = I.val.2.val - I.val.1.val + 1 :=
        card_Icc_fin I.val.1 I.val.2 hpq
      have hdiff_shape : shape m I.val.1.castSucc - shape m I.val.2.succ =
          ∑ k ∈ FlagWeyl.cells I, m k := shape_sub_shape m I.val.1 I.val.2 hpq
      have hle_shape : shape m I.val.2.succ ≤ shape m I.val.1.castSucc :=
        shape_mono_val m (Fin.le_iff_val_le_val.mpr (by
          change I.val.1.val ≤ I.val.2.val + 1; have : I.val.1.val ≤ I.val.2.val := hpq; omega))
      have hrev1 : Fin.rev (Fin.rev I.val.1.castSucc) = I.val.1.castSucc := Fin.rev_rev _
      have hrev2 : Fin.rev (Fin.rev I.val.2.succ) = I.val.2.succ := Fin.rev_rev _
      have h1 : I.val.2.val < r := I.val.2.isLt
      have h2 : I.val.1.val ≤ I.val.2.val := hpq
      have hv1 : (Fin.rev I.val.1.castSucc).val = r - I.val.1.val := by
        rw [Fin.val_rev]; change r + 1 - (I.val.1.val + 1) = r - I.val.1.val; omega
      have hv2 : (Fin.rev I.val.2.succ).val = r - (I.val.2.val + 1) := by
        rw [Fin.val_rev]; change r + 1 - (I.val.2.val + 1 + 1) = r - (I.val.2.val + 1); omega
      rw [hrev1, hrev2, hv1, hv2, hcells]
      have hnum : (∑ k ∈ FlagWeyl.cells I, (m k : ℚ)) =
          (shape m I.val.1.castSucc : ℚ) - (shape m I.val.2.succ : ℚ) := by
        have hnat : (∑ k ∈ FlagWeyl.cells I, m k) =
            shape m I.val.1.castSucc - shape m I.val.2.succ := hdiff_shape.symm
        calc
          (∑ k ∈ FlagWeyl.cells I, (m k : ℚ))
              = ((∑ k ∈ FlagWeyl.cells I, m k : ℕ) : ℚ) := by norm_cast
          _ = ((shape m I.val.1.castSucc - shape m I.val.2.succ : ℕ) : ℚ) := by rw [hnat]
          _ = (shape m I.val.1.castSucc : ℚ) - (shape m I.val.2.succ : ℚ) := 𝓣            hle_shape
      rw [hnum]
      have hc1 : ((r - I.val.1.val : ℕ) : ℚ) = (r : ℚ) - (I.val.1.val : ℚ) := 𝓣            (by omega)
      have hc2 : ((r - (I.val.2.val + 1) : ℕ) : ℚ) = (r : ℚ) - ((I.val.2.val : ℚ) + 1) := by
        rw [𝓣            (by omega)]; push_cast; rfl
      have hc3 : ((I.val.2.val - I.val.1.val + 1 : ℕ) : ℚ) = (I.val.2.val : ℚ) - (I.val.1.val : ℚ) + 1 := by
        rw [𝓱           , 𝓣            h2, Nat.cast_one]
      congr 1
      · rw [hc1, hc2, hc3]; ring
      · rw [hc1, hc2, hc3]; ring
  rw [hweyl_eq]
  rw [eq_div_iff (by rw [← 𝓎                     , hsf]; exact ne_of_gt hsf_pos)]
  exact hv

private lemma part1_main (r : ℕ) (m : Fin r → ℕ) :
    (𝓑        (FlagChains.Multichain (FlagColumns.supports (r + 1)) FlagColumns.color m) : ℚ) =
      FlagWeyl.weyl m := by
  have h1 := 𝓋              (multichainEquivWeakChain r m)
  have h2 := 𝓋              (weakChainEquivSubTable r m)
  have hanti : Antitone (shape m) := fun a b hab => shape_mono_val m hab
  have h3 := card_subTable_eq_gtCountInc (r + 1) (shape m) hanti
  rw [h1, h2, h3]
  exact gtCountInc_eq_weyl r m

end Part1Det

section Part2Gen

private noncomputable def repCard (p k : ℕ) : ℕ :=
  𝓑        (FlagChains.Repeats (Fin p) k)

private noncomputable def S_ps : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 0 else 1

private lemma repCard_eq_coeff (p : ℕ) :
    ∀ k : ℕ, (repCard p k : ℤ) = PowerSeries.coeff k (S_ps ^ p) := by
  induction p with
  | zero =>
    intro k
    by_cases hk : k = 0
    · subst hk
      have h0 : Unique (FlagChains.Repeats (Fin 0) 0) :=
        { default := ⟨Fin.elim0, by simp⟩
          uniq := fun f => Subtype.ext (funext fun a => Fin.elim0 a) }
      letI := h0
      simp [repCard]
    · have h0 : IsEmpty (FlagChains.Repeats (Fin 0) k) :=
        ⟨fun f => hk (by simpa using f.2.symm)⟩
      letI := h0
      simp [repCard, hk]
  | succ p ih =>
    intro k
    let D := 𝒳          1 k
    have heq : FlagChains.Repeats (Fin (p + 1)) k ≃
        (a : ↥D) × FlagChains.Repeats (Fin p) (k - a.1) := by
      refine
        { toFun := fun f =>
            let a := f.1 0 + 1
            have ha : a ∈ D := by
              rw [𝒯             ]
              have hsum := f.2
              rw [Fin.sum_univ_succ] at hsum
              omega
            ⟨⟨a, ha⟩, ⟨fun j => f.1 j.succ, by
              have hsum := f.2
              rw [Fin.sum_univ_succ] at hsum
              dsimp [a]
              omega⟩⟩
          invFun := fun ⟨⟨a, ha⟩, g⟩ =>
            ⟨Fin.cons (a - 1) g.1, by
              rw [𝒯             ] at ha
              rw [Fin.sum_univ_succ]
              simp only [Fin.cons_zero, Fin.cons_succ]
              have hg2 : ∑ j : Fin p, (g.1 j + 1) = k - a := g.2
              rw [hg2]
              omega⟩
          left_inv := fun f => by
            apply Subtype.ext
            funext j
            refine Fin.cases ?_ (fun j' => ?_) j
            · simp
            · simp
          right_inv := fun ⟨⟨a, ha⟩, g⟩ => by
            have h1 : a - 1 + 1 = a := by
              rw [𝒯             ] at ha
              omega
            have hs : ∀ (x y : (a : ↥D) × FlagChains.Repeats (Fin p) (k - a.1)),
                x.1 = y.1 → (∀ j, x.2.1 j = y.2.1 j) → x = y := by
              rintro ⟨⟨ax, hax⟩, ⟨gx, hgx⟩⟩ ⟨⟨ay, hay⟩, ⟨gy, hgy⟩⟩ hxy hfg
              cases hxy
              congr 1
              exact Subtype.ext (funext hfg)
            refine hs _ _ (Subtype.ext h1) fun j => ?_
            simp }
    have : ∀ a : ↥D, Finite (FlagChains.Repeats (Fin p) (k - a.1)) :=
      fun a => finite_repeats (Fin p) (k - a.1)
    have hcard := 𝓋              heq
    rw [𝓨             , 𝒾                   D (fun a => 𝓑        (FlagChains.Repeats (Fin p) (k - a)))] at hcard
    have hpow : PowerSeries.coeff k (S_ps ^ (p + 1)) =
        PowerSeries.coeff k (S_ps * S_ps ^ p) := by rw [pow_succ']
    rw [hpow, PowerSeries.coeff_mul, 𝒷                                            
      (fun a b => PowerSeries.coeff a S_ps * PowerSeries.coeff b (S_ps ^ p))]
    have hD_sum : (repCard (p + 1) k : ℤ) =
        ∑ a ∈ 𝒪            (k + 1),
          (if a = 0 then (0 : ℤ) else 1) * (repCard p (k - a) : ℤ) := by
      unfold repCard
      rw [hcard]
      push_cast
      have hD_eq : D = (𝒪            (k + 1)).filter (fun a => 0 < a) := by
        ext a
        simp only [D, 𝒯             , 𝒜                , 𝒰               ]
        omega
      rw [hD_eq, 𝒻                ]
      refine 𝒱                rfl fun a _ => ?_
      by_cases ha : a = 0 <;> simp [ha]
    rw [hD_sum]
    refine 𝒱                rfl fun a _ => ?_
    rw [← ih (k - a)]
    congr 1
    simp [S_ps, PowerSeries.coeff_mk]

private lemma one_sub_X_mul_S : (1 - PowerSeries.X) * S_ps = (PowerSeries.X : PowerSeries ℤ) := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  rcases n with _ | n
  · simp [S_ps, PowerSeries.coeff_mk]
  · rw [PowerSeries.coeff_succ_X_mul]
    rcases n with _ | n
    · simp [S_ps, PowerSeries.coeff_mk]
    · simp [S_ps, PowerSeries.coeff_mk, PowerSeries.coeff_X]

private lemma coeff_one_sub_X_pow (P k : ℕ) :
    PowerSeries.coeff k ((1 - PowerSeries.X : PowerSeries ℤ) ^ P) =
      (-1 : ℤ) ^ k * (𝒲          P k : ℤ) := by
  induction P generalizing k with
  | zero =>
    rcases k with _ | k
    · simp
    · simp [Nat.choose_eq_zero_of_lt (Nat.succ_pos k)]
  | succ P ih =>
    rw [pow_succ', sub_mul, one_mul, map_sub]
    rcases k with _ | k
    · simp [ih 0]
    · rw [PowerSeries.coeff_succ_X_mul, ih (k + 1), ih k]
      rw [𝓸                   , 𝓱           , pow_succ (-1 : ℤ) k]
      ring

private lemma coeff_1d_identity (p P D : ℕ) (hpP : p ≤ P) :
    ∑ u ∈ 𝒪            (D + 1),
      ((-1 : ℤ) ^ (D - u) * (𝒲          P (D - u) : ℤ)) * (repCard p u : ℤ) =
    ∑ A : Finset (Fin (P - p)), if D = p + A.card then (-1 : ℤ) ^ A.card else 0 := by
  have hps : (1 - PowerSeries.X : PowerSeries ℤ) ^ P * S_ps ^ p =
      (1 - PowerSeries.X : PowerSeries ℤ) ^ (P - p) * (PowerSeries.X : PowerSeries ℤ) ^ p := by
    have hP : P = (P - p) + p := (Nat.sub_add_cancel hpP).symm
    conv_lhs => rw [hP, pow_add, mul_assoc, ← mul_pow, one_sub_X_mul_S]
  have hcoeff := congr_arg (PowerSeries.coeff D) hps
  rw [PowerSeries.coeff_mul, 𝒷                                            
    (fun a b => PowerSeries.coeff a ((1 - PowerSeries.X : PowerSeries ℤ) ^ P) *
      PowerSeries.coeff b (S_ps ^ p))] at hcoeff
  have h2 : ∑ u ∈ 𝒪            (D + 1),
      PowerSeries.coeff (D - u) ((1 - PowerSeries.X : PowerSeries ℤ) ^ P) *
        PowerSeries.coeff u (S_ps ^ p) =
      ∑ u ∈ 𝒪            (D + 1),
        PowerSeries.coeff u ((1 - PowerSeries.X : PowerSeries ℤ) ^ P) *
          PowerSeries.coeff (D - u) (S_ps ^ p) := by
    have hr := 𝔧                        (fun u => PowerSeries.coeff u ((1 - PowerSeries.X : PowerSeries ℤ) ^ P) *
      PowerSeries.coeff (D - u) (S_ps ^ p)) (D + 1)
    rw [← hr]
    refine 𝒱                rfl fun u hu => ?_
    rw [𝒰               ] at hu
    have hsub : D + 1 - 1 - u = D - u := by omega
    have hsub2 : D - (D - u) = u := by omega
    rw [hsub, hsub2]
  have hlhs : ∑ u ∈ 𝒪            (D + 1),
      ((-1 : ℤ) ^ (D - u) * (𝒲          P (D - u) : ℤ)) * (repCard p u : ℤ) =
      PowerSeries.coeff D ((1 - PowerSeries.X : PowerSeries ℤ) ^ (P - p) *
        (PowerSeries.X : PowerSeries ℤ) ^ p) := by
    rw [← hcoeff, ← h2]
    refine 𝒱                rfl fun u _ => ?_
    rw [coeff_one_sub_X_pow, repCard_eq_coeff]
  rw [hlhs]
  by_cases hpD : p ≤ D
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hpD
    rw [PowerSeries.coeff_mul_X_pow, coeff_one_sub_X_pow]
    have hfilt : (∑ A : Finset (Fin (P - p)),
        if k + p = p + A.card then (-1 : ℤ) ^ A.card else 0) =
        ∑ A ∈ 𝒢.filter           (fun A : Finset (Fin (P - p)) => A.card = k),
          (-1 : ℤ) ^ k := by
      rw [← 𝒻                ]
      refine 𝒱                (by ext A; simp [eq_comm, add_comm]) fun A hA => ?_
      rw [𝒜                ] at hA
      rw [hA.2]
    rw [hfilt, 𝓺               , nsmul_eq_mul]
    have hcard : (𝒢.filter           (fun A : Finset (Fin (P - p)) => A.card = k)).card =
        𝒲          (P - p) k := by
      have : 𝒢.filter           (fun A : Finset (Fin (P - p)) => A.card = k) =
          𝔹                   k (𝒢           : Finset (Fin (P - p))) := by
        ext A; simp
      rw [this, 𝕍                       , 𝓅               , 𝓃               ]
    rw [hcard, mul_comm]
  · have hzero_lhs : PowerSeries.coeff D ((1 - PowerSeries.X : PowerSeries ℤ) ^ (P - p) *
        (PowerSeries.X : PowerSeries ℤ) ^ p) = 0 := by
      rw [PowerSeries.coeff_mul, 𝒷                                            
        (fun a b => PowerSeries.coeff a ((1 - PowerSeries.X : PowerSeries ℤ) ^ (P - p)) *
          PowerSeries.coeff b ((PowerSeries.X : PowerSeries ℤ) ^ p))]
      apply 𝓉                 
      intro a ha
      rw [𝒰               ] at ha
      rw [PowerSeries.coeff_X_pow, if_neg (by omega), mul_zero]
    rw [hzero_lhs]
    symm
    apply 𝓉                 
    intro A _
    rw [if_neg (by omega)]

private lemma mv_coeff_one_sub_X_pow_mul {r : ℕ} (i : Fin r) (P : ℕ)
    (h : MvPowerSeries (Fin r) ℤ) (d : Fin r →₀ ℕ) :
    MvPowerSeries.coeff d (((1 : MvPowerSeries (Fin r) ℤ) - MvPowerSeries.X i) ^ P * h) =
      ∑ k ∈ 𝒪            (d i + 1),
        ((-1 : ℤ) ^ k * (𝒲          P k : ℤ)) * MvPowerSeries.coeff (d - Finsupp.single i k) h := by
  induction P generalizing d with
  | zero =>
    simp only [pow_zero, one_mul]
    rw [𝓐                     ]
    have hzero : ∑ k ∈ 𝒪            (d i),
        ((-1 : ℤ) ^ (k + 1) * (𝒲          0 (k + 1) : ℤ)) *
          MvPowerSeries.coeff (d - Finsupp.single i (k + 1)) h = 0 := by
      apply 𝓉                 
      intro k _
      simp [Nat.choose_zero_succ]
    rw [hzero, zero_add]
    simp
  | succ P ih =>
    rw [pow_succ', mul_assoc, sub_mul, one_mul, map_sub]
    have hX : MvPowerSeries.coeff d
        (MvPowerSeries.X i * ((1 - MvPowerSeries.X i) ^ P * h)) =
        if 1 ≤ d i then
          MvPowerSeries.coeff (d - Finsupp.single i 1) ((1 - MvPowerSeries.X i) ^ P * h)
        else 0 := by
      have hX_def : (MvPowerSeries.X i : MvPowerSeries (Fin r) ℤ) =
          MvPowerSeries.monomial (Finsupp.single i 1) 1 := rfl
      rw [hX_def, MvPowerSeries.coeff_monomial_mul]
      have hle_iff : Finsupp.single i 1 ≤ d ↔ 1 ≤ d i := by
        rw [Finsupp.le_def]
        constructor
        · intro hle
          simpa using hle i
        · intro hdi j
          by_cases hj : i = j
          · subst hj; simpa using hdi
          · simp [hj]
      simp [hle_iff]
    rw [hX, ih d]
    rcases hd : d i with _ | u
    · simp
    · have h1 : 1 ≤ u + 1 := by omega
      rw [if_pos h1, ih (d - Finsupp.single i (1 : ℕ))]
      have hdu : ((d - Finsupp.single i (1 : ℕ) : Fin r →₀ ℕ) i) = u := by
        simp [Finsupp.tsub_apply, hd]
      rw [hdu]
      have hsub_single : ∀ k : ℕ, d - Finsupp.single i 1 - Finsupp.single i k =
          d - Finsupp.single i (k + 1) := by
        intro k
        ext j
        simp only [Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs <;> omega
      simp_rw [hsub_single]
      rw [𝓐                      (fun k => ((-1 : ℤ) ^ k * (𝒲          P k : ℤ)) *
          MvPowerSeries.coeff (d - Finsupp.single i k) h) (u + 1)]
      rw [𝓐                      (fun k => ((-1 : ℤ) ^ k * (𝒲          (P + 1) k : ℤ)) *
          MvPowerSeries.coeff (d - Finsupp.single i k) h) (u + 1)]
      have hsum_diff : (∑ k ∈ 𝒪            (u + 1),
          ((-1 : ℤ) ^ (k + 1) * (𝒲          P (k + 1) : ℤ)) *
            MvPowerSeries.coeff (d - Finsupp.single i (k + 1)) h) -
          (∑ k ∈ 𝒪            (u + 1),
            ((-1 : ℤ) ^ k * (𝒲          P k : ℤ)) *
              MvPowerSeries.coeff (d - Finsupp.single i (k + 1)) h) =
          ∑ k ∈ 𝒪            (u + 1),
            ((-1 : ℤ) ^ (k + 1) * (𝒲          (P + 1) (k + 1) : ℤ)) *
              MvPowerSeries.coeff (d - Finsupp.single i (k + 1)) h := by
        rw [← 𝓏                     ]
        refine 𝒱                rfl fun k _ => ?_
        rw [𝓸                   , 𝓱           , pow_succ (-1 : ℤ) k]
        ring
      have h0 : ((-1 : ℤ) ^ 0 * (𝒲          P 0 : ℤ)) *
          MvPowerSeries.coeff (d - Finsupp.single i 0) h =
          ((-1 : ℤ) ^ 0 * (𝒲          (P + 1) 0 : ℤ)) *
          MvPowerSeries.coeff (d - Finsupp.single i 0) h := by simp
      linarith

private lemma mv_coeff_prod_one_sub_X_pow_mul {r : ℕ} (s : Finset (Fin r)) (P : Fin r → ℕ)
    (h : MvPowerSeries (Fin r) ℤ) (d : Fin r →₀ ℕ) :
    MvPowerSeries.coeff d ((∏ i ∈ s, (1 - MvPowerSeries.X i) ^ P i) * h) =
      ∑ k ∈ 𝒦                (fun i : Fin r => if i ∈ s then 𝒪            (d i + 1) else {0}),
        (∏ i ∈ s, (-1 : ℤ) ^ (k i) * (𝒲          (P i) (k i) : ℤ)) *
          MvPowerSeries.coeff (d - ∑ i ∈ s, Finsupp.single i (k i)) h := by
  classical
  induction s using 𝕊                generalizing d with
  | empty =>
    simp only [𝔷                , one_mul, 𝓓                  , ↓reduceIte, 𝓢               ,
      tsub_zero]
    have hsing : 𝒦                (fun _ : Fin r => ({0} : Finset ℕ)) = {0} :=
      𝔑                          0
    rw [hsing, 𝔦                   ]
  | insert a s ha ih =>
    rw [𝓶                  ha, mul_assoc, mv_coeff_one_sub_X_pow_mul a (P a)]
    simp_rw [ih]
    have hd_sub : ∀ (ka : ℕ) (i : Fin r), i ∈ s → (d - Finsupp.single a ka) i = d i := by
      intro ka i hi
      have hne : a ≠ i := fun h => ha (h ▸ hi)
      simp [Finsupp.tsub_apply, hne]
    have hpi_congr : ∀ ka : ℕ,
        𝒦                (fun i : Fin r => if i ∈ s then 𝒪            ((d - Finsupp.single a ka) i + 1) else {0}) =
        𝒦                (fun i : Fin r => if i ∈ s then 𝒪            (d i + 1) else {0}) := by
      intro ka
      congr 1
      funext i
      split_ifs with hi
      · rw [hd_sub ka i hi]
      · rfl
    simp_rw [hpi_congr, 𝓧             ]
    rw [← 𝔩                  ]
    refine 𝓁              (fun (p : ℕ × (Fin r → ℕ)) _ => 𝒸               p.2 a p.1) ?_ ?_ ?_ ?_
    · rintro ⟨ka, ks⟩ hp
      rw [𝓗                 , 𝒥                   ] at hp
      rw [𝒥                   ]
      intro i
      by_cases hia : i = a
      · subst hia
        simp only [𝓬                   , 𝕃                     , ↓reduceIte]
        exact hp.1
      · have hi_mem : (i ∈ insert a s) ↔ (i ∈ s) := by simp [hia]
        simp only [𝓪                     hia, hi_mem]
        exact hp.2 i
    · rintro ⟨ka₁, ks₁⟩ hp₁ ⟨ka₂, ks₂⟩ hp₂ heq
      rw [𝓗                 , 𝒥                   ] at hp₁ hp₂
      have hka : ka₁ = ka₂ := by
        have := congr_fun heq a
        simpa using this
      have hks : ks₁ = ks₂ := by
        funext i
        by_cases hia : i = a
        · have h1 := hp₁.2 i
          have h2 := hp₂.2 i
          subst hia
          simp only [ha, ↓reduceIte, 𝕁                   ] at h1 h2
          exact h1.trans h2.symm
        · have := congr_fun heq i
          simpa [hia] using this
      exact Prod.ext hka hks
    · intro k hk
      rw [𝒥                   ] at hk
      refine ⟨(k a, 𝒸               k a 0), ?_, ?_⟩
      · rw [𝓗                 ]
        constructor
        · simpa using hk a
        · rw [𝒥                   ]
          intro i
          by_cases hia : i = a
          · subst hia; simp [ha]
          · have hi := hk i
            have hi_mem : (i ∈ insert a s) ↔ (i ∈ s) := by simp [hia]
            simpa [hia, hi_mem] using hi
      · funext i
        by_cases hia : i = a <;> simp [hia]
    · rintro ⟨ka, ks⟩ hp
      rw [𝓶                  ha, 𝓚                 ha]
      have hupd_a : 𝒸               ks a ka a = ka := 𝓬                    _ _ _
      have hupd_s : ∀ i ∈ s, 𝒸               ks a ka i = ks i := fun i hi =>
        𝓪                     (fun (h : i = a) => ha (h ▸ hi)) _ _
      rw [hupd_a]
      have hprod_eq : (∏ i ∈ s, (-1 : ℤ) ^ (𝒸               ks a ka i) * (𝒲          (P i) (𝒸               ks a ka i) : ℤ)) =
          ∏ i ∈ s, (-1 : ℤ) ^ (ks i) * (𝒲          (P i) (ks i) : ℤ) :=
        𝓌                 rfl fun i hi => by rw [hupd_s i hi]
      have hsum_eq : (∑ i ∈ s, Finsupp.single i (𝒸               ks a ka i)) =
          ∑ i ∈ s, Finsupp.single i (ks i) :=
        𝒱                rfl fun i hi => by rw [hupd_s i hi]
      rw [hprod_eq, hsum_eq]
      have hsub : d - Finsupp.single a ka - ∑ i ∈ s, Finsupp.single i (ks i) =
          d - (Finsupp.single a ka + ∑ i ∈ s, Finsupp.single i (ks i)) := by
        ext j; simp [Finsupp.tsub_apply]; omega
      rw [hsub]
      ring

private lemma part2_main (r : ℕ) (d : Fin r →₀ ℕ) :
    (FlagAnswer.cleared r).coeff d =
      ∑ C ∈ FlagColumns.supports (r + 1),
        ∑ A : (i : Fin r) → Finset (Fin (FlagAnswer.power i - FlagChains.profile FlagColumns.color C i)),
          if (∀ i, d i = FlagChains.profile FlagColumns.color C i + (A i).card) then
            (-1 : ℤ) ^ (∑ i, (A i).card) else 0 := by
  classical
  change MvPowerSeries.coeff d
      ((∏ i : Fin r, (1 - MvPowerSeries.X i) ^ FlagAnswer.power i) * FlagAnswer.series r) = _
  rw [mv_coeff_prod_one_sub_X_pow_mul 𝒢           FlagAnswer.power (FlagAnswer.series r) d]
  have hpi : 𝒦                (fun i : Fin r =>
      if i ∈ (𝒢           : Finset (Fin r)) then 𝒪            (d i + 1) else {0}) =
      𝒦                (fun i : Fin r => 𝒪            (d i + 1)) := by
    congr 1; funext i; simp
  rw [hpi]
  have hrew : (∑ k ∈ 𝒦                (fun i : Fin r => 𝒪            (d i + 1)),
      (∏ i : Fin r, (-1 : ℤ) ^ (k i) * (𝒲          (FlagAnswer.power i) (k i) : ℤ)) *
        MvPowerSeries.coeff (d - ∑ i : Fin r, Finsupp.single i (k i)) (FlagAnswer.series r)) =
      ∑ u ∈ 𝒦                (fun i : Fin r => 𝒪            (d i + 1)),
        (∏ i : Fin r, (-1 : ℤ) ^ (d i - u i) * (𝒲          (FlagAnswer.power i) (d i - u i) : ℤ)) *
          ∑ C ∈ FlagColumns.supports (r + 1),
            ∏ i : Fin r, (repCard (FlagChains.profile FlagColumns.color C i) (u i) : ℤ) := by
    refine 𝓁              (fun k _ => fun i => d i - k i) ?_ ?_ ?_ ?_
    · intro k hk
      rw [𝒥                   ] at hk ⊢
      intro i
      have := 𝒰.mp                (hk i)
      rw [𝒰               ]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [𝒥                   ] at hk₁ hk₂
      funext i
      have h1 := 𝒰.mp                (hk₁ i)
      have h2 := 𝒰.mp                (hk₂ i)
      have := congr_fun heq i
      omega
    · intro u hu
      rw [𝒥                   ] at hu
      refine ⟨fun i => d i - u i, ?_, ?_⟩
      · rw [𝒥                   ]
        intro i
        have := 𝒰.mp                (hu i)
        rw [𝒰               ]
        omega
      · funext i
        have hi := 𝒰.mp                (hu i)
        dsimp only
        omega
    · intro k hk
      rw [𝒥                   ] at hk
      have hsub_eq : ∀ i, d i - (d i - k i) = k i := fun i => by
        have := 𝒰.mp                (hk i)
        omega
      simp_rw [hsub_eq]
      congr 1
      have hd_eq : (fun i => (d - ∑ j : Fin r, Finsupp.single j (k j)) i) = fun i => d i - k i := by
        funext i
        simp [Finsupp.tsub_apply, 𝔮               , Finsupp.single_apply]
      have hser : MvPowerSeries.coeff (d - ∑ i : Fin r, Finsupp.single i (k i)) (FlagAnswer.series r) =
          ⌊FlagWeyl.weyl (fun i => d i - k i)⌋ := by
        change (FlagAnswer.series r) (d - ∑ i : Fin r, Finsupp.single i (k i)) = _
        unfold FlagAnswer.series
        rw [hd_eq]
      have hfin : ∀ C : ↥(FlagColumns.supports (r + 1)),
          Finite ((i : Fin (r + 1 - 1)) →
            FlagChains.Repeats (↥(FlagChains.fiber FlagColumns.color C.1 i)) ((fun i => d i - k i) i)) :=
        fun C =>
          letI : ∀ i : Fin (r + 1 - 1),
              Finite (FlagChains.Repeats (↥(FlagChains.fiber FlagColumns.color C.1 i)) ((fun i => d i - k i) i)) :=
            fun i => finite_repeats _ _
          Pi.finite
      letI := hfin
      have hcard_sig : 𝓑        (FlagChains.Multichain (FlagColumns.supports (r + 1)) FlagColumns.color (fun i => d i - k i)) =
          ∑ C ∈ FlagColumns.supports (r + 1),
            𝓑        ((i : Fin r) → FlagChains.Repeats (↥(FlagChains.fiber FlagColumns.color C i)) (d i - k i)) := by
        rw [𝓨             ]
        exact 𝒾                   (FlagColumns.supports (r + 1))
          (fun C => 𝓑        ((i : Fin r) → FlagChains.Repeats (↥(FlagChains.fiber FlagColumns.color C i)) (d i - k i)))
      rw [hser, ← part1_main r (fun i => d i - k i), Int.floor_natCast, hcard_sig]
      push_cast
      refine 𝒱                rfl fun C _ => ?_
      rw [Nat.card_pi]
      push_cast
      refine 𝓌                 rfl fun i _ => ?_
      unfold repCard FlagChains.profile
      have heqv := 𝔓                (↥(FlagChains.fiber FlagColumns.color C i))
      have hcard_eq : 𝔖            (↥(FlagChains.fiber FlagColumns.color C i)) =
          (FlagChains.fiber FlagColumns.color C i).card := 𝔔                _
      let eRep : FlagChains.Repeats (↥(FlagChains.fiber FlagColumns.color C i)) (d i - k i) ≃
          FlagChains.Repeats (Fin (FlagChains.fiber FlagColumns.color C i).card) (d i - k i) :=
        { toFun := fun g => ⟨fun j => g.1 (heqv.symm (Fin.cast hcard_eq.symm j)), by
            have hsum := 𝓊                 (heqv.trans (Fin.castOrderIso hcard_eq).toEquiv).symm
              (fun j => g.1 (heqv.symm (Fin.cast hcard_eq.symm j)) + 1)
              (fun a => g.1 a + 1) (fun j => rfl)
            exact hsum.trans g.2⟩
          invFun := fun g => ⟨fun a => g.1 (Fin.cast hcard_eq (heqv a)), by
            have hsum := 𝓊                 (heqv.trans (Fin.castOrderIso hcard_eq).toEquiv)
              (fun a => g.1 (Fin.cast hcard_eq (heqv a)) + 1)
              (fun j => g.1 j + 1) (fun a => rfl)
            exact hsum.trans g.2⟩
          left_inv := fun g => Subtype.ext (funext fun a => by simp)
          right_inv := fun g => Subtype.ext (funext fun j => by simp) }
      rw [𝓋              eRep]
  rw [hrew]
  simp_rw [𝓧             ]
  rw [𝓾              ]
  refine 𝒱                rfl fun C hC => ?_
  have hprod_sum : (∑ u ∈ 𝒦                (fun i : Fin r => 𝒪            (d i + 1)),
      (∏ i : Fin r, (-1 : ℤ) ^ (d i - u i) * (𝒲          (FlagAnswer.power i) (d i - u i) : ℤ)) *
        (∏ i : Fin r, (repCard (FlagChains.profile FlagColumns.color C i) (u i) : ℤ))) =
      ∏ i : Fin r, ∑ u ∈ 𝒪            (d i + 1),
        ((-1 : ℤ) ^ (d i - u) * (𝒲          (FlagAnswer.power i) (d i - u) : ℤ)) *
          (repCard (FlagChains.profile FlagColumns.color C i) u : ℤ) := by
    simp_rw [← 𝔴                      ]
    exact (𝓯                    (fun i : Fin r => 𝒪            (d i + 1))
      (fun i u => ((-1 : ℤ) ^ (d i - u) * (𝒲          (FlagAnswer.power i) (d i - u) : ℤ)) *
        (repCard (FlagChains.profile FlagColumns.color C i) u : ℤ))).symm
  rw [hprod_sum]
  have h1d : (∏ i : Fin r, ∑ u ∈ 𝒪            (d i + 1),
      ((-1 : ℤ) ^ (d i - u) * (𝒲          (FlagAnswer.power i) (d i - u) : ℤ)) *
        (repCard (FlagChains.profile FlagColumns.color C i) u : ℤ)) =
      ∏ i : Fin r, ∑ A : Finset (Fin (FlagAnswer.power i - FlagChains.profile FlagColumns.color C i)),
        if d i = FlagChains.profile FlagColumns.color C i + A.card then (-1 : ℤ) ^ A.card else 0 :=
    𝓌                 rfl fun i _ =>
      coeff_1d_identity (FlagChains.profile FlagColumns.color C i) (FlagAnswer.power i) (d i)
        (profile_le_power C hC i)
  rw [h1d, 𝔐               ]
  refine 𝒱                rfl fun A _ => ?_
  by_cases hA : ∀ i : Fin r, d i = FlagChains.profile FlagColumns.color C i + (A i).card
  · rw [if_pos hA]
    have hprod_ite : ∏ i : Fin r,
        (if d i = FlagChains.profile FlagColumns.color C i + (A i).card then (-1 : ℤ) ^ (A i).card else 0) =
        ∏ i : Fin r, (-1 : ℤ) ^ (A i).card :=
      𝓌                 rfl fun i _ => if_pos (hA i)
    rw [hprod_ite, 𝔳                         ]
  · rw [if_neg hA]
    push Not at hA
    obtain ⟨i0, hi0⟩ := hA
    exact 𝔵                   (𝒞               i0) (if_neg hi0)

end Part2Gen

end Mo401213Proof

theorem OMA.solution : type_of% @OMA.S_mo_401213.main :=
  ⟨Mo401213Proof.part1_main, Mo401213Proof.part2_main⟩
