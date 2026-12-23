import OMAReductions.R_Erdos643_erdos_643_variants_exact_t_ge_four_R1
import Mathlib
open Finset renaming mem_filter → 𝒜,mem_powersetCard → 𝒞,univ → 𝒥,disjoint_left → 𝒩,mem_image → 𝒪,mem_sdiff → 𝒰,not_nonempty_iff_eq_empty → 𝒱,disjoint_union_right → 𝒲,sum_le_sum → 𝒳,mem_univ → 𝒴,card_le_card_of_injOn → 𝒵,insert_erase → 𝒶,card_le_card → 𝒷,card_filter_add_card_filter_not → 𝒹,mem_union → 𝒻,mem_union_right → 𝒽,mem_union_left → 𝒾,mem_erase → 𝒿,card_erase_of_mem → 𝓀,mem_insert_self → 𝓁,card_insert_of_notMem → 𝓃,filter_subset → 𝓅,disjoint_union_left → 𝓆,sum_congr → 𝓇,mem_insert_of_mem → 𝓈,card_pos → 𝓉,union_comm → 𝓌,mem_insert → 𝓍,disjoint_of_subset_left → 𝓏,card_union_le → 𝓐,mem_product → 𝓒,mem_biUnion → 𝓓,card_filter → 𝓔,card_image_of_injOn → 𝓖,mem_singleton_self → 𝓗,mem_sigma → 𝓙,not_disjoint_iff → 𝓚,sum_comm → 𝓛,mul_sum → 𝓠,sum_const_nat → 𝓢,mem_singleton → 𝓣,sum_le_sum_of_subset_of_nonneg → 𝓥,subset_univ → 𝓦,disjoint_singleton_right → 𝓨,disjoint_of_subset_right → 𝓩,card_biUnion_le_card_mul → 𝓪,union_sdiff_cancel_left → 𝓫,eq_of_subset_of_card_le → 𝓬,card_image_of_injective → 𝓭,disjoint_insert_right → 𝓯,singleton_subset_iff → 𝓰,disjoint_insert_left → 𝓱,subset_union_right → 𝓲,card_powersetCard → 𝓳,sum_sub_distrib → 𝓴,sum_add_distrib → 𝓵,singleton_union → 𝓶,card_le_one_iff → 𝓷,card_biUnion_le → 𝓸,card_filter_le → 𝓹,union_insert → 𝓻,notMem_erase → 𝓼,insert_union → 𝓽,erase_subset → 𝓾,erase_insert → 𝓿,disjoint_map → 𝔀,card_le_univ → 𝔁,card_eq_one → 𝔄,card_attach → 𝔅,sum_nonneg → 𝔉,sum_filter → 𝔊,card_sigma → 𝔍,mem_inter → 𝔎,card_univ → 𝔏,sup_le → 𝔑,map → 𝔖,union_subset → 𝔟,sum_union → 𝔡,sum_mul_sq_le_sq_mul_sq → 𝔢,sum_mul → 𝔣,sum_lt_sum_of_nonempty → 𝔤,sum_fiberwise → 𝔥,sum_div → 𝔦,sum_const → 𝔧,subtype_map_of_mem → 𝔨,subset_union_left → 𝔩,single_le_sum → 𝔪,pair_comm → 𝔫,one_lt_card → 𝔬,map_union → 𝔭,map_injective → 𝔮,le_sup → 𝔯,inter_eq_right → 𝔰,insert_subset → 𝔱,filter_subset_filter → 𝔲,filter_mem_eq_inter → 𝔳,filter_filter → 𝔴,equivFinOfCardEq → 𝔵,eq_empty_iff_forall_notMem → 𝔶,disjoint_singleton → 𝔷,disjoint_injOn_union_left → 𝔸,disjoint_iff_inter_eq_empty → 𝔹,card_union_of_disjoint → 𝔾,card_singleton → 𝕀,card_sdiff_of_subset → 𝕁,card_product → 𝕂,card_pair → 𝕃,card_nbij' → 𝕄,card_nbij → 𝕆,card_map → 𝕊,card_le_three → 𝕌,card_le_card_sdiff_add_card → 𝕍,card_insert_le → 𝕎,card_image_le → 𝕏,card_eq_zero → 𝕐,card_eq_two → 𝕒,card_eq_sum_card_fiberwise → 𝕓
open Fintype renaming card → 𝒬,card_fin → 𝓎,card_coe → 𝓧,card_prod → 𝔃,card_fun → 𝔈,equivOfCardEq → 𝔛,card_subtype_compl → 𝔜,bijective_iff_injective_and_card → 𝔞
open Function renaming update_of_ne → 𝒢,update → 𝒦,update_comm → 𝓜,Injective → 𝓺,comp_apply → 𝔚
open Nat renaming mul_le_mul_right → 𝒯,mul_le_mul_left → 𝒸,pow_le_pow_left → 𝓊,add_le_add_left → 𝓑,sub_le → 𝓘,choose_le_pow → 𝓮,sub_le_iff_le_add → 𝔂,pow_le_pow_right → 𝔇,mul_le_mul → 𝔒,add_le_add → 𝔓,mul_assoc → 𝔔,mul_comm → 𝔗
open Real renaming log → 𝓂,tendsto_pow_log_div_mul_add_atTop → 𝕔,tendsto_log_atTop → 𝕕,log_nonneg → 𝕖
open Set renaming InjOn → 𝓋


/-!
# Erdős 643: the star deficit bound

The proof follows Huang–Ma–Yang, arXiv:2609.37744, Section 3.2.
The auxiliary crude bound on induced hypergraphs uses a tripartite
specialization of the z95 method in arXiv:2610.34038, Section 2,
together with rainbow coloring and coordinate-shift partitioning.

Credit: @justusklocke-cloud
-/

open Finset
open scoped BigOperators

namespace Erdos643CommonFiller

open scoped BigOperators

theorem z46 {V : Type*} [DecidableEq V] {F : Finset (Finset V)}
    (hfree : ¬ F.HasRepeatedDisjointUnion) {v : V} {S T U X : Finset V}
    (hvS : v ∉ S) (hvT : v ∉ T) (hvU : v ∉ U) (hT : T.Nonempty)
    (hST : Disjoint S T) (hSU : Disjoint S U) (hTU : Disjoint T U)
    (hXS : Disjoint X S) (hXT : Disjoint X T) (hXU : Disjoint X U)
    (hA : S ∪ T ∈ F) (hC : S ∪ U ∈ F) :
    ¬ (insert v (X ∪ U) ∈ F ∧ insert v (X ∪ T) ∈ F) := by
  rintro ⟨hB,hD⟩
  have hvA : v ∉ S ∪ T := by simp [hvS, hvT]
  have hvC : v ∉ S ∪ U := by simp [hvS, hvU]
  have hAB : Disjoint (S ∪ T) (insert v (X ∪ U)) := by
    simp [𝓯                           , hvA, 𝓆                         ,
      𝒲                          , hXS.symm, hSU, hXT.symm, hTU]
  have hCD : Disjoint (S ∪ U) (insert v (X ∪ T)) := by
    simp [𝓯                           , hvC, 𝓆                         ,
      𝒲                          , hXS.symm, hST, hXU.symm, hTU.symm]
  have heq : (S ∪ T) ∪ insert v (X ∪ U) = (S ∪ U) ∪ insert v (X ∪ T) := by
    ext x
    simp only [𝒻               , 𝓍                ]
    tauto
  obtain ⟨x, hx⟩ := hT
  have hxS : x ∉ S := fun h => 𝒩.mp                    hST h hx
  have hxX : x ∉ X := fun h => 𝒩.mp                    hXT h hx
  have hxU : x ∉ U := 𝒩.mp                    hTU hx
  have hxv : x ≠ v := fun h => hvT (h ▸ hx)
  have hAC : S ∪ T ≠ S ∪ U := by
    intro h
    have hj : x ∈ S ∪ U := h ▸ 𝒽                      S hx
    exact (𝒻.mp                hj).elim hxS hxU
  have hBD : insert v (X ∪ U) ≠ insert v (X ∪ T) := by
    intro h
    have hj : x ∈ insert v (X ∪ U) := h.symm ▸
      𝓈                        (𝒽                      X hx)
    simp [hxv, hxX, hxU] at hj
  have off_ne_center {A B : Finset V} (hv : v ∉ A) : A ≠ insert v B := by
    intro h
    exact hv (h.symm ▸ 𝓁                      v B)
  exact hfree ⟨_, hA, _, hB, _, hC, _, hD, hAB, hCD, heq,
    off_ne_center hvA, off_ne_center hvC, hAC, off_ne_center hvA,
    (off_ne_center hvC).symm, hBD⟩

/-- The two sets of missing extensions cover every admissible filler. -/
theorem z37 {V : Type*} [DecidableEq V] {F : Finset (Finset V)}
    (hfree : ¬ F.HasRepeatedDisjointUnion) {v : V} {S T U Y : Finset V} (k : ℕ)
    (hvS : v ∉ S) (hvT : v ∉ T) (hvU : v ∉ U) (hT : T.Nonempty)
    (hST : Disjoint S T) (hSU : Disjoint S U) (hTU : Disjoint T U)
    (hYS : Disjoint Y S) (hYT : Disjoint Y T) (hYU : Disjoint Y U)
    (hA : S ∪ T ∈ F) (hC : S ∪ U ∈ F) :
    let P := Y.powersetCard k
    P.card ≤ (P.filter (fun X => insert v (X ∪ T) ∉ F)).card +
      (P.filter (fun X => insert v (X ∪ U) ∉ F)).card := by
  dsimp only
  let P := Y.powersetCard k
  let missT := P.filter (fun X => insert v (X ∪ T) ∉ F)
  let missU := P.filter (fun X => insert v (X ∪ U) ∉ F)
  have hcover : P ⊆ missT ∪ missU := by
    intro X hX
    have hXY := (𝒞.mp                       hX).1
    have hmiss := z46 hfree hvS hvT hvU hT hST hSU hTU
      (hYS.mono_left hXY) (hYT.mono_left hXY) (hYU.mono_left hXY) hA hC
    by_cases hXT : insert v (X ∪ T) ∈ F
    · exact 𝒽                      _ (𝒜.mpr                 ⟨hX, fun h => hmiss ⟨h, hXT⟩⟩)
    · exact 𝒾                     _ (𝒜.mpr                 ⟨hX, hXT⟩)
  exact (𝒷                   hcover).trans (𝓐                    missT missU)

/-- Count incidences between z87 small sets and missing star links. -/
theorem z39 {V : Type*} [DecidableEq V] {M Q : Finset (Finset V)}
    {r i b : ℕ} (hM : ∀ A ∈ M, A.card = r) (hQ : ∀ T ∈ Q, T.card = i)
    (hmiss : ∀ T ∈ Q, b ≤ 2 * (M.filter (fun A => T ⊆ A)).card) :
    Q.card * b ≤ 2 * M.card * r.choose i := by
  have hswap : (∑ T ∈ Q, (M.filter (fun A => T ⊆ A)).card) =
      ∑ A ∈ M, (Q.filter (fun T => T ⊆ A)).card := by
    simp_rw [𝓔                 ]
    exact 𝓛              
  have hbound (A : Finset V) (hA : A ∈ M) :
      (Q.filter (fun T => T ⊆ A)).card ≤ r.choose i := by
    calc
      (Q.filter (fun T => T ⊆ A)).card ≤ (A.powersetCard i).card := by
        apply 𝒷                  
        intro T hT
        obtain ⟨hTQ, hTA⟩ := 𝒜.mp                 hT
        exact 𝒞.mpr                       ⟨hTA, hQ T hTQ⟩
      _ = r.choose i := by rw [𝓳                       , hM A hA]
  calc
    Q.card * b = ∑ _ ∈ Q, b := by simp
    _ ≤ ∑ T ∈ Q, 2 * (M.filter (fun A => T ⊆ A)).card := 𝒳                 hmiss
    _ = 2 * ∑ A ∈ M, (Q.filter (fun T => T ⊆ A)).card := by rw [← 𝓠             , hswap]
    _ ≤ 2 * ∑ _ ∈ M, r.choose i := 𝒸                   2 (𝒳                 hbound)
    _ = 2 * M.card * r.choose i := by simp [𝔔            ]

end Erdos643CommonFiller

namespace Erdos643MissingLinkMap

/-- Adjoining the fixed remainder `T` injects missing fillers into missing star
links containing `T`. -/
theorem z38 {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) {Y T : Finset α} {v : α} {k i r : ℕ}
    (hYT : Disjoint Y T) (hvY : v ∉ Y) (hvT : v ∉ T)
    (hT : T.card = i) (hki : k + i = r - 1) :
    let P := Y.powersetCard k
    let M := ((𝒥.erase           v).powersetCard (r - 1)).filter fun A => insert v A ∉ F
    (P.filter fun X => insert v (X ∪ T) ∉ F).card ≤ (M.filter fun A => T ⊆ A).card := by
  apply 𝒵                            (fun X => X ∪ T)
  · intro X hX
    obtain ⟨hXP, hmiss⟩ := 𝒜.mp                 hX
    obtain ⟨hXY, hXcard⟩ := 𝒞.mp                       hXP
    have hvX : v ∉ X := fun h => hvY (hXY h)
    have hnot : v ∉ X ∪ T := by simp [hvX, hvT]
    have hsub : X ∪ T ⊆ 𝒥.erase           v := by
      intro x hx
      refine 𝒿.mpr                ⟨?_, 𝒴               _⟩
      rintro rfl
      exact hnot hx
    have hcard : (X ∪ T).card = r - 1 := by
      rw [𝔾                             (𝓏                              hXY hYT), hXcard, hT, hki]
    exact 𝒜.mpr                
      ⟨𝒜.mpr                 ⟨𝒞.mpr                       ⟨hsub, hcard⟩, hmiss⟩,
        𝓲                        ⟩
  · intro X hX Z hZ heq
    have hXY := (𝒞.mp                       (𝒜.mp                 hX).1).1
    have hZY := (𝒞.mp                       (𝒜.mp                 hZ).1).1
    have hx : Disjoint X T := 𝓏                              hXY hYT
    have hz : Disjoint Z T := 𝓏                              hZY hYT
    exact 𝔸                                T hx.symm hz.symm heq

end Erdos643MissingLinkMap

namespace Erdos643CommonFiller

/-- When two off-star edges have disjoint remainders, at least one remainder
has many missing star completions. -/
theorem z3
    {V : Type*} [Fintype V] [DecidableEq V] {F : Finset (Finset V)} {v : V}
    {S T U : Finset V} {t i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t - 1)
    (hS : S.card = t - i) (hT : T.card = i) (hU : U.card = i)
    (hvS : v ∉ S) (hvT : v ∉ T) (hvU : v ∉ U)
    (hST : Disjoint S T) (hSU : Disjoint S U) (hTU : Disjoint T U)
    (hfree : ¬ F.HasRepeatedDisjointUnion) (hA : S ∪ T ∈ F) (hC : S ∪ U ∈ F) :
    let M := ((𝒥.erase           v).powersetCard (t - 1)).filter (fun E => insert v E ∉ F)
    let B := (𝒬            V - 2 * t).choose (t - 1 - i)
    B ≤ 2 * (M.filter (fun E => T ⊆ E)).card ∨
    B ≤ 2 * (M.filter (fun E => U ⊆ E)).card := by
  let M := ((𝒥.erase           v).powersetCard (t - 1)).filter (fun E => insert v E ∉ F)
  let k := t - 1 - i
  let B := (𝒬            V - 2 * t).choose k
  let D := insert v ((S ∪ T) ∪ U)
  let Y := 𝒥           \ D
  have hD : D.card ≤ 2 * t := by
    have h1 := 𝕎                     v ((S ∪ T) ∪ U)
    have h2 := 𝓐                    (S ∪ T) U
    have h3 := 𝓐                    S T
    change (insert v ((S ∪ T) ∪ U)).card ≤ 2 * t
    omega
  have hY : 𝒬            V - 2 * t ≤ Y.card := by
    dsimp [Y]
    rw [𝕁                           (𝓦                  _), 𝔏               ]
    exact Nat.sub_le_sub_left hD _
  have hchoose : B ≤ (Y.powersetCard k).card := by
    rw [𝓳                       ]
    exact Nat.choose_le_choose k hY
  have hYdis : Disjoint Y ((S ∪ T) ∪ U) := by
    apply 𝒩.mpr                   
    intro x hx hy
    exact (𝒰.mp                hx).2 (𝓈                        hy)
  obtain ⟨hYST, hYU⟩ := 𝒲.mp                           hYdis
  obtain ⟨hYS, hYT⟩ := 𝒲.mp                           hYST
  have hvY : v ∉ Y := by
    intro hv
    exact (𝒰.mp                hv).2 (𝓁                      v _)
  have hTne : T.Nonempty := 𝓉.mp               (by omega)
  have hmissing := hchoose.trans (z37 hfree k hvS hvT hvU hTne hST hSU hTU
    hYS hYT hYU hA hC)
  have hmissT := Erdos643MissingLinkMap.z38 (r := t) (k := k) F hYT hvY hvT hT (by dsimp [k]; omega)
  have hmissU := Erdos643MissingLinkMap.z38 (r := t) (k := k) F hYU hvY hvU hU (by dsimp [k]; omega)
  have hsum := hmissing.trans (𝔓              hmissT hmissU)
  change B ≤ (M.filter (fun E => T ⊆ E)).card + (M.filter (fun E => U ⊆ E)).card at hsum
  change B ≤ 2 * (M.filter (fun E => T ⊆ E)).card ∨ B ≤ 2 * (M.filter (fun E => U ⊆ E)).card
  omega

end Erdos643CommonFiller

namespace Erdos643ExceptionalBounds

theorem z5 {n t i m q : ℕ} (ht : 4 ≤ t) (hn : 6 * t ≤ n)
    (hi : i ≤ t - 1)
    (hinc : q * (n - 2 * t).choose (t - 1 - i) ≤ 2 * m * (t - 1).choose i) :
    q * n ^ (t - 1 - i) ≤ t ^ (2 * t) * m := by
  let r := t - 1
  let k := r - i
  let b := (n - 2 * t).choose k
  change q * b ≤ 2 * m * r.choose i at hinc
  change q * n ^ k ≤ t ^ (2 * t) * m
  have hk : k ≤ r := 𝓘          _ _
  have hr : r ≤ t := 𝓘          _ _
  have hbase : n ≤ 2 * ((n - 2 * t) + 1 - k) := by omega
  have hfac : ((n - 2 * t) + 1 - k) ^ k ≤ k.factorial * b := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.pow_sub_le_descFactorial _ _
  have hpowers : n ^ k ≤ 2 ^ k * (k.factorial * b) := by
    calc
      n ^ k ≤ (2 * ((n - 2 * t) + 1 - k)) ^ k := 𝓊                   hbase k
      _ = 2 ^ k * ((n - 2 * t) + 1 - k) ^ k := by rw [mul_pow]
      _ ≤ 2 ^ k * (k.factorial * b) := 𝒸                   _ hfac
  have htpos : 0 < t := by omega
  have htwo : 2 * 2 ^ k ≤ t ^ t := by
    calc
      2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
      _ ≤ t ^ (k + 1) := 𝓊                   (by omega) _
      _ ≤ t ^ t := 𝔇                    htpos (by dsimp [r] at hk; omega)
  have hfact : k.factorial ≤ t ^ k :=
    (Nat.factorial_le_pow k).trans (𝓊                   (hk.trans hr) _)
  have hchoose : r.choose i ≤ t ^ i :=
    (𝓮                 r i).trans (𝓊                   hr _)
  have hparts : k.factorial * r.choose i ≤ t ^ t := by
    have hsum : k + i = r := Nat.sub_add_cancel hi
    calc
      k.factorial * r.choose i ≤ t ^ k * t ^ i := 𝔒              hfact hchoose
      _ = t ^ r := by rw [← pow_add, hsum]
      _ ≤ t ^ t := 𝔇                    htpos hr
  have hcoeff : (2 * 2 ^ k) * (k.factorial * r.choose i) ≤ t ^ (2 * t) := by
    calc
      _ ≤ t ^ t * t ^ t := 𝔒              htwo hparts
      _ = _ := by rw [← pow_add, show t + t = 2 * t by omega]
  calc
    q * n ^ k ≤ q * (2 ^ k * (k.factorial * b)) := 𝒸                   q hpowers
    _ = (2 ^ k * k.factorial) * (q * b) := by ring
    _ ≤ (2 ^ k * k.factorial) * (2 * m * r.choose i) := 𝒸                   _ hinc
    _ = ((2 * 2 ^ k) * (k.factorial * r.choose i)) * m := by ring
    _ ≤ t ^ (2 * t) * m := 𝒯                    m hcoeff

theorem z11 {n t i m q : ℕ} (ht : 4 ≤ t) (hn : 6 * t ≤ n)
    (hi : i ≤ t - 1)
    (hinc : q * (n - 2 * t).choose (t - 1 - i) ≤ 2 * m * (t - 1).choose i) :
    q * n ^ (t - 1 - i) ≤ (4 * t ^ (2 * t)) * m :=
  (z5 ht hn hi hinc).trans
    (𝒯                    m (Nat.le_mul_of_pos_left _ (by decide)))

end Erdos643ExceptionalBounds

namespace Erdos643StarLinks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All links of the prescribed size away from the star center. -/
def z91 (v : V) (r : ℕ) : Finset (Finset V) :=
  (𝒥.erase           v).powersetCard r

/-- Links whose corresponding edge at the center is absent. -/
def z83 (F : Finset (Finset V)) (v : V) (t : ℕ) : Finset (Finset V) :=
  (z91 v (t - 1)).filter fun E => insert v E ∉ F

/-- Remainders with at least half as many missing completions as the guaranteed filler count. -/
def z87 (F : Finset (Finset V)) (v : V) (t i : ℕ) : Finset (Finset V) :=
  (z91 v i).filter fun T =>
    (𝒬            V - 2 * t).choose (t - 1 - i) ≤
      2 * ((z83 F v t).filter fun E => T ⊆ E).card

theorem z74 (F : Finset (Finset V)) (v : V) (t : ℕ) :
    (z83 F v t).IsUniform (t - 1) := by
  intro E hE
  exact (𝒞.mp                       (𝒜.mp                 hE).1).2

theorem z51 (F : Finset (Finset V)) (v : V) (t i : ℕ) :
    (z87 F v t i).IsUniform i := by
  intro E hE
  exact (𝒞.mp                       (𝒜.mp                 hE).1).2

theorem z84 {F : Finset (Finset V)} {t : ℕ} (v : V) (hF : F.IsUniform t) :
    (z83 F v t).card =
      (𝒬            V - 1).choose (t - 1) - (F.filter (fun E => v ∈ E)).card := by
  let L := z91 v (t - 1)
  have hlcard : L.card = (𝒬            V - 1).choose (t - 1) := by
    simp [L, z91, 𝓀                        (𝒴               v)]
  have hpresent : (L.filter (fun E => insert v E ∈ F)).card =
      (F.filter (fun E => v ∈ E)).card := by
    apply 𝕄                 (insert v) (fun E => E.erase v)
    · intro E hE
      exact 𝒜.mpr                 ⟨(𝒜.mp                 hE).2, 𝓁                      _ _⟩
    · intro E hE
      obtain ⟨hEF, hv⟩ := 𝒜.mp                 hE
      refine 𝒜.mpr                
        ⟨𝒞.mpr                       ⟨?_, ?_⟩, by simpa [𝒶                   hv] using hEF⟩
      · intro x hx
        exact 𝒿.mpr                ⟨(𝒿.mp                hx).1, 𝒴               _⟩
      · rw [𝓀                        hv, hF E hEF]
    · intro E hE
      have hs := (𝒞.mp                       (𝒜.mp                 hE).1).1
      apply 𝓿                  
      intro hv
      exact (𝒿.mp                (hs hv)).1 rfl
    · intro E hE
      exact 𝒶                   (𝒜.mp                 hE).2
  have hsplit := 𝒹                                      (s := L) (fun E => insert v E ∈ F)
  rw [hpresent, hlcard] at hsplit
  change (L.filter (fun E => insert v E ∉ F)).card = _
  omega

theorem z21 (F : Finset (Finset V)) (v : V) (t : ℕ) :
    z87 F v t (t - 1) = z83 F v t := by
  ext T
  constructor
  · intro hT
    obtain ⟨hbase,hcount⟩ := 𝒜.mp                 hT
    have hpos : 0 < ((z83 F v t).filter (fun E => T ⊆ E)).card := by
      have hconst : (𝒬            V - 2 * t).choose (t - 1 - (t - 1)) = 1 := by simp
      rw [hconst] at hcount
      omega
    obtain ⟨E,hE⟩ := 𝓉.mp               hpos
    obtain ⟨hEM,hTE⟩ := 𝒜.mp                 hE
    have heq : T = E := 𝓬                              hTE (by
      rw [z74 F v t E hEM, (𝒞.mp                       hbase).2])
    exact heq ▸ hEM
  · intro hT
    have htL := (𝒜.mp                 hT).1
    have hpos : 0 < ((z83 F v t).filter (fun E => T ⊆ E)).card :=
      𝓉.mpr               ⟨T,𝒜.mpr                 ⟨hT,Finset.Subset.refl _⟩⟩
    refine 𝒜.mpr                 ⟨htL, ?_⟩
    simp only [Nat.sub_self, Nat.choose_zero_right]
    omega

end Erdos643StarLinks

namespace Erdos643DeficitStructure

open Finset Erdos643StarLinks Erdos643CommonFiller

variable {V : Type*} [Fintype V] [DecidableEq V]

def z50 (F : Finset (Finset V)) (v : V) (t : ℕ) : Finset V :=
  (𝒥.erase           v).filter (fun u => {u} ∈ z87 F v t 1)

theorem z26 (F : Finset (Finset V)) (v : V) (t : ℕ) :
    (z50 F v t).card = (z87 F v t 1).card := by
  apply 𝕆                (fun u : V => ({u} : Finset V))
  · intro u hu
    exact (𝒜.mp                 hu).2
  · intro u _ w _ heq
    change ({u} : Finset V) = {w} at heq
    have hu : u ∈ ({w} : Finset V) := heq ▸ 𝓗                         u
    exact 𝓣.mp                    hu
  · intro T hT
    obtain ⟨u,rfl⟩ := 𝔄.mp                  (z51 F v t 1 T hT)
    have hsubset := (𝒞.mp                       (𝒜.mp                 hT).1).1
    exact ⟨u, 𝒜.mpr                 ⟨hsubset (𝓗                         u), hT⟩, rfl⟩

theorem z0
    {F : Finset (Finset V)} {v : V} {t : ℕ} (ht : 2 ≤ t)
    (hfree : ¬ F.HasRepeatedDisjointUnion) {S : Finset V} (hS : S.card = t - 1) :
    let H := F.filter (fun E => v ∉ E)
    let U := z50 F v t
    ((𝒥.filter           (fun x => x ∉ S ∧ insert x S ∈ H)) \ U).card ≤ 1 := by
  let H := F.filter (fun E => v ∉ E)
  let U := z50 F v t
  change ((𝒥.filter           (fun x => x ∉ S ∧ insert x S ∈ H)) \ U).card ≤ 1
  apply 𝓷.mpr                     
  intro x y hx hy
  by_contra hxy
  obtain ⟨hx,hxU⟩ := 𝒰.mp                hx
  obtain ⟨hy,hyU⟩ := 𝒰.mp                hy
  obtain ⟨hxS,hxH⟩ := (𝒜.mp                 hx).2
  obtain ⟨hyS,hyH⟩ := (𝒜.mp                 hy).2
  obtain ⟨hxF,hvxS⟩ := 𝒜.mp                 hxH
  obtain ⟨hyF,hvyS⟩ := 𝒜.mp                 hyH
  have hvS : v ∉ S := fun h => hvxS (𝓈                        h)
  have hxv : x ≠ v := fun h => hvxS (h ▸ 𝓁                      _ _)
  have hyv : y ≠ v := fun h => hvyS (h ▸ 𝓁                      _ _)
  have hxF' : S ∪ ({x} : Finset V) ∈ F := by simpa [𝓌                ] using hxF
  have hyF' : S ∪ ({y} : Finset V) ∈ F := by simpa [𝓌                ] using hyF
  have hQ := z3 (T := ({x} : Finset V))
    (U := ({y} : Finset V)) (i := 1) (by omega) (by omega) hS (by simp) (by simp)
    hvS (by simp [Ne.symm hxv]) (by simp [Ne.symm hyv])
    (𝓨.mpr                               hxS) (𝓨.mpr                               hyS)
    (𝔷.mpr                         hxy) hfree hxF' hyF'
  have exceptional_of_count {u : V} (hu : u ≠ v)
      (hcount : (𝒬            V - 2 * t).choose (t - 1 - 1) ≤
        2 * ((z83 F v t).filter (fun E => ({u} : Finset V) ⊆ E)).card) :
      u ∈ U := by
    have hu' : u ∈ (𝒥           : Finset V).erase v :=
      𝒿.mpr                ⟨hu, 𝒴               u⟩
    refine 𝒜.mpr                 ⟨hu', 𝒜.mpr                 ⟨?_, hcount⟩⟩
    exact 𝒞.mpr                       ⟨𝓰.mpr                           hu', by simp⟩
  exact hQ.elim (fun h => hxU (exceptional_of_count hxv h)) (fun h => hyU (exceptional_of_count hyv h))

end Erdos643DeficitStructure



/- Passing from the numerical star deficit in Huang–Ma–Yang to the finite bound. -/

open Filter
open scoped Topology

namespace Erdos643DeficitBridge

theorem z24 (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ (n : ℝ) * 𝓂        n →
      4 * c ^ 2 * m ≤ n ^ 2 := by
  have hlim : Tendsto (fun x : ℝ => 𝓂        x / x) atTop (𝓝 0) := by
    simpa only [mul_one, one_mul, add_zero, pow_one] using
      𝕔                                      1 0 1 (by norm_num)
  have hnat := hlim.comp tendsto_natCast_atTop_atTop
  have hscaled : Tendsto
      (fun n : ℕ => (4 * (c : ℝ) ^ 2) * (𝓂        n / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, 𝔚                  ] using hnat.const_mul (4 * (c : ℝ) ^ 2)
  have hlt : ∀ᶠ n : ℕ in atTop,
      (4 * (c : ℝ) ^ 2) * (𝓂        n / (n : ℝ)) < 1 :=
    hscaled.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [hlt, eventually_gt_atTop (0 : ℕ)] with n hn hnp m hm
  have hpos : (0 : ℝ) < n := by exact_mod_cast hnp
  have hnr : (4 * (c : ℝ) ^ 2) * 𝓂        n ≤ n := by
    rw [← mul_div_assoc] at hn
    simpa only [one_mul] using (div_lt_iff₀ hpos).mp hn |>.le
  have hreal : 4 * (c : ℝ) ^ 2 * (m : ℝ) ≤ (n : ℝ) ^ 2 := by
    calc
      _ ≤ (4 * (c : ℝ) ^ 2) * ((n : ℝ) * 𝓂        n) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = (n : ℝ) * ((4 * (c : ℝ) ^ 2) * 𝓂        n) := by ring
      _ ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left hnr hpos.le
      _ = _ := by ring
  exact_mod_cast hreal

end Erdos643DeficitBridge


namespace Erdos643SmallDensity

theorem z48 {r : ℕ} (hr : 4 ≤ r) {C B : ℝ} (hC : 0 < C) (hB : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {n q m : ℝ}, 0 < n → 0 ≤ q → 0 ≤ m →
        q * n ^ (r - 2) ≤ C * m → m ≤ δ * n ^ (r - 1) →
        q ≤ n / (50 * (r : ℝ) ^ (4 * r + 3)) ∧ q ^ (r - 1) ≤ m / B := by
  let k := r - 2
  let A : ℝ := 50 * (r : ℝ) ^ (4 * r + 3)
  let δ : ℝ := min 1 (min (1 / (A * C)) (1 / (B * C ^ (k + 1))))
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hA : 0 < A := by dsimp [A]; positivity
  have hAC : 0 < A * C := mul_pos hA hC
  have hBC : 0 < B * C ^ (k + 1) := mul_pos hB (pow_pos hC _)
  have hδ : 0 < δ := by
    exact lt_min (by norm_num) (lt_min (one_div_pos.mpr hAC) (one_div_pos.mpr hBC))
  have hδone : δ ≤ 1 := min_le_left _ _
  have hδA : δ ≤ 1 / (A * C) := (min_le_right _ _).trans (min_le_left _ _)
  have hδB : δ ≤ 1 / (B * C ^ (k + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, ?_⟩
  intro n q m hn hq hm hqm hmd
  have hk : k ≠ 0 := by dsimp [k]; omega
  have hkr : k + 1 = r - 1 := by dsimp [k]; omega
  have hqlinear : q ≤ C * δ * n := by
    apply (mul_le_mul_iff_left₀ (pow_pos hn k)).mp
    calc
      q * n ^ k ≤ C * m := hqm
      _ ≤ C * (δ * n ^ (r - 1)) := mul_le_mul_of_nonneg_left hmd hC.le
      _ = (C * δ * n) * n ^ k := by rw [← hkr, pow_succ]; ring
  have hqpower : q ^ (k + 1) ≤ ((C * δ) ^ k * C) * m := by
    calc
      q ^ (k + 1) = q * q ^ k := pow_succ' _ _
      _ ≤ q * (C * δ * n) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hqlinear k) hq
      _ = (C * δ) ^ k * (q * n ^ k) := by rw [mul_pow]; ring
      _ ≤ (C * δ) ^ k * (C * m) :=
        mul_le_mul_of_nonneg_left hqm (pow_nonneg (mul_nonneg hC.le hδ.le) _)
      _ = ((C * δ) ^ k * C) * m := by ring
  have hcoefficient : ((C * δ) ^ k * C) * B ≤ 1 := by
    calc
      ((C * δ) ^ k * C) * B = δ ^ k * (B * C ^ (k + 1)) := by
        rw [mul_pow, pow_succ]
        ring
      _ ≤ δ * (B * C ^ (k + 1)) :=
        mul_le_mul_of_nonneg_right (pow_le_of_le_one hδ.le hδone hk) hBC.le
      _ ≤ 1 := (le_div_iff₀ hBC).mp hδB
  change q ≤ n / A ∧ q ^ (r - 1) ≤ m / B
  constructor
  · apply (le_div_iff₀ hA).mpr
    have hcoefficient' := (le_div_iff₀ hAC).mp hδA
    calc
      q * A ≤ (C * δ * n) * A := mul_le_mul_of_nonneg_right hqlinear hA.le
      _ = (δ * (A * C)) * n := by ring
      _ ≤ 1 * n := mul_le_mul_of_nonneg_right hcoefficient' hn.le
      _ = n := one_mul _
  · rw [← hkr]
    apply (le_div_iff₀ hB).mpr
    calc
      q ^ (k + 1) * B ≤ (((C * δ) ^ k * C) * m) * B :=
        mul_le_mul_of_nonneg_right hqpower hB.le
      _ = (((C * δ) ^ k * C) * B) * m := by ring
      _ ≤ 1 * m := mul_le_mul_of_nonneg_right hcoefficient hm
      _ = m := one_mul _

end Erdos643SmallDensity



namespace Erdos643DeficitApplication

open Filter
open Erdos643StarLinks Erdos643DeficitStructure
open Erdos643CommonFiller Erdos643ExceptionalBounds

/-- The specialization of Lemma 3.3 needed for the exact bound. -/
def z49 (K : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ᶠ n : ℕ in atTop,
    ∀ F : Finset (Finset (Fin n)), F.IsUniform t → ¬ F.HasRepeatedDisjointUnion →
      ∀ (v : Fin n) (U : Finset (Fin n)), U ⊆ 𝒥.erase           v →
        let H := F.filter (fun E => v ∉ E)
        let m := (n - 1).choose (t - 1) - (F.filter (fun E => v ∈ E)).card
        m ≤ H.card →
        (U.card : ℝ) ≤ (n : ℝ) / (50 * (t : ℝ) ^ (4 * t + 3)) →
        (U.card : ℝ) ^ (t - 1) ≤ (m : ℝ) / ((3 * t * (1 + 2 * K t) : ℕ) : ℝ) →
        (∀ S : Finset (Fin n), S.card = t - 1 →
          ((𝒥.filter           (fun x => x ∉ S ∧ insert x S ∈ H)) \ U).card ≤ 1) →
        (m : ℝ) ≤ (n : ℝ) * 𝓂        n

theorem z25 {K : ℕ → ℕ} (hEstimate : z49 K) :
    OMA.R_Erdos643_erdos_643_variants_exact_t_ge_four_R1.H2 := by
  intro t ht
  let c := 4 * t ^ (2 * t)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcReal : 0 < (c : ℝ) := by exact_mod_cast hc
  have hbReal : (0 : ℝ) < ((3 * t * (1 + 2 * K t) : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < 3 * t * (1 + 2 * K t) by positivity)
  obtain ⟨δ, hδ, hdensity⟩ := Erdos643SmallDensity.z48 ht hcReal hbReal
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop (6 * t), hEstimate t ht,
    Erdos643DeficitBridge.z24 c] with n hn hEstimate hEnd
  intro F hF hfree hLarge v
  dsimp only
  intro hNear
  let S := (n - 1).choose (t - 1)
  let H := F.filter (fun E => v ∉ E)
  let M := z83 F v t
  let U := z50 F v t
  let m := S - (F.filter (fun E => v ∈ E)).card
  change (m : ℝ) ≤ δ * (S : ℝ) at hNear
  change 4 * c ^ 2 * m ≤ n ^ 2
  have hMS : M.card = m := by simpa [M,m,S] using z84 v hF
  have hsplit : (F.filter (fun E => v ∈ E)).card + H.card = F.card :=
    𝒹                                      (s := F) (fun E => v ∈ E)
  have hlarge : S + (n - 1) / t ≤ F.card := hLarge
  have hmH : m ≤ H.card := by
    dsimp only [m]
    rw [𝔂                    , Nat.add_comm, hsplit]
    exact (Nat.le_add_right _ _).trans hlarge
  have hSle : S ≤ n ^ (t - 1) :=
    (𝓮                 (n - 1) (t - 1)).trans (𝓊                   (𝓘          _ _) _)
  have hSreal : (S : ℝ) ≤ (n : ℝ) ^ (t - 1) := by exact_mod_cast hSle
  have hNear' : (m : ℝ) ≤ δ * (n : ℝ) ^ (t - 1) :=
    hNear.trans (mul_le_mul_of_nonneg_left hSreal hδ.le)
  have hinc : (z87 F v t 1).card * (n - 2 * t).choose (t - 1 - 1) ≤
      2 * M.card * (t - 1).choose 1 := by
    apply z39 (z74 F v t) (z51 F v t 1)
    intro T hT
    simpa only [𝓎               ] using (𝒜.mp                 hT).2
  rw [hMS] at hinc
  have hq := z11 ht hn (show 1 ≤ t - 1 by omega) hinc
  rw [← z26 F v t, show t - 1 - 1 = t - 2 by omega] at hq
  have hUbound : U.card * n ^ (t - 2) ≤ c * m := hq
  have hUboundReal : (U.card : ℝ) * (n : ℝ) ^ (t - 2) ≤ (c : ℝ) * (m : ℝ) := by
    exact_mod_cast hUbound
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hUSize,hUPower⟩ := hdensity hnpos (by positivity) (by positivity) hUboundReal hNear'
  have hUsubset : U ⊆ 𝒥.erase           v := 𝓅                    _ _
  have hLog : (m : ℝ) ≤ (n : ℝ) * 𝓂        n :=
    hEstimate F hF hfree v U hUsubset hmH hUSize hUPower
      (fun S hS => z0 (by omega) hfree hS)
  exact hEnd m hLog

end Erdos643DeficitApplication



namespace Erdos643DeficitLinkDegree

open Finset Erdos643StarLinks Erdos643CommonFiller

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Remainders of size `i` that complete the fixed vertices to an off-star edge. -/
def z93 (F : Finset (Finset V)) (v : V) (S : Finset V) (i : ℕ) :
    Finset (Finset V) :=
  (z91 v i).filter fun T => Disjoint S T ∧ S ∪ T ∈ F ∧ v ∉ S ∪ T

/-- The largest number of ways to extend a set of size `t - i`. -/
def z96 (F : Finset (Finset V)) (v : V) (t i : ℕ) : ℕ :=
  (z91 v (t - i)).sup fun S => (z93 F v S i).card

theorem z67 {F : Finset (Finset V)} {v : V} {S T : Finset V} {i : ℕ} :
    T ∈ z93 F v S i ↔
      T.card = i ∧ Disjoint S T ∧ S ∪ T ∈ F ∧ v ∉ S ∪ T := by
  simp only [z93, z91, 𝒜                , 𝒞                      ]
  constructor
  · rintro ⟨⟨_, hcard⟩, h⟩
    exact ⟨hcard, h⟩
  · rintro ⟨hcard, hd, he, hv⟩
    have hsub : T ⊆ 𝒥.erase           v := by
      intro x hx
      refine 𝒿.mpr                ⟨?_, 𝒴               _⟩
      rintro rfl
      exact hv (𝒽                      _ hx)
    exact ⟨⟨hsub, hcard⟩, hd, he, hv⟩

theorem z43 {F : Finset (Finset V)} {v : V} {S : Finset V} {t i : ℕ}
    (hS : S.card = t - i) (hv : v ∉ S) :
    (z93 F v S i).card ≤ z96 F v t i := by
  unfold z96
  apply 𝔯             (f := fun T => (z93 F v T i).card)
  exact 𝒞.mpr                       ⟨fun x hx => 𝒿.mpr               
    ⟨fun heq => hv (heq ▸ hx), 𝒴               _⟩, hS⟩

theorem z27 {F : Finset (Finset V)} {v : V} {S T W : Finset V}
    {t i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t - 1) (hS : S.card = t - i)
    (hfree : ¬ F.HasRepeatedDisjointUnion)
    (hT : T ∈ z93 F v S i \ z87 F v t i)
    (hW : W ∈ z93 F v S i \ z87 F v t i) :
    ¬ Disjoint T W := by
  intro hTW
  obtain ⟨hTmem, hTgood⟩ := 𝒰.mp                hT
  obtain ⟨hWmem, hWgood⟩ := 𝒰.mp                hW
  obtain ⟨hTc, hST, hTE, hvST⟩ := z67.mp hTmem
  obtain ⟨hWc, hSW, hWE, hvSW⟩ := z67.mp hWmem
  have hvS : v ∉ S := fun hv => hvST (𝒾                     _ hv)
  have hvT : v ∉ T := fun hv => hvST (𝒽                      _ hv)
  have hvW : v ∉ W := fun hv => hvSW (𝒽                      _ hv)
  rcases z3 hi hit hS hTc hWc hvS hvT hvW
    hST hSW hTW hfree hTE hWE with hbad | hbad
  · exact hTgood (𝒜.mpr                 ⟨(𝒜.mp                 hTmem).1, hbad⟩)
  · exact hWgood (𝒜.mpr                 ⟨(𝒜.mp                 hWmem).1, hbad⟩)

/-- Fixing one vertex of a remainder injects into a link of one lower order. -/
theorem z6 {F : Finset (Finset V)} {v x : V}
    {S : Finset V} {t i : ℕ}
    (hi : 1 ≤ i) (hit : i ≤ t) (hS : S.card = t - i) :
    ((z93 F v S i).filter (fun T => x ∈ T)).card ≤ z96 F v t (i - 1) := by
  let K := (z93 F v S i).filter (fun T => x ∈ T)
  change K.card ≤ _
  by_cases hk : K.Nonempty
  · obtain ⟨T₀, hT₀⟩ := hk
    obtain ⟨hT₀m, hx₀⟩ := 𝒜.mp                 hT₀
    obtain ⟨_, hd₀, _, hv₀⟩ := z67.mp hT₀m
    have hxS : x ∉ S := fun h => 𝒩.mp                    hd₀ h hx₀
    have hv : v ∉ insert x S := by
      intro hv
      refine hv₀ ?_
      rcases 𝓍.mp                 hv with heq | hvs
      · exact 𝒽                      _ (heq.symm ▸ hx₀)
      · exact 𝒾                     _ hvs
    have hcard : (insert x S).card = t - (i - 1) := by
      rw [𝓃                            hxS, hS]
      omega
    refine (𝒵                            (fun T => T.erase x) ?_ ?_).trans
      (z43 (F := F) (v := v) hcard hv)
    · intro T hTk
      obtain ⟨hT, hx⟩ := 𝒜.mp                 hTk
      obtain ⟨hc, hd, he, hvE⟩ := z67.mp hT
      have hE : insert x S ∪ T.erase x = S ∪ T := by
        rw [𝓽                  , ← 𝓻                  , 𝒶                   hx]
      exact z67.mpr ⟨by rw [𝓀                        hx, hc],
        𝓱.mpr                           ⟨𝓼                   x T,
          𝓩                               (𝓾                   _ _) hd⟩,
        hE.symm ▸ he, hE.symm ▸ hvE⟩
    · intro T hT W hW heq
      have hxT := (𝒜.mp                 hT).2
      have hxW := (𝒜.mp                 hW).2
      change T.erase x = W.erase x at heq
      rw [← 𝒶                   hxT, ← 𝒶                   hxW, heq]
  · simp [𝒱.mp                                hk]

/-- A nonexceptional link can be covered by the vertices in any of its remainders. -/
theorem z35 {F : Finset (Finset V)} {v : V} {S : Finset V}
    {t i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t - 1) (hS : S.card = t - i)
    (hfree : ¬ F.HasRepeatedDisjointUnion) :
    (z93 F v S i \ z87 F v t i).card ≤ i * z96 F v t (i - 1) := by
  let K := z93 F v S i
  let G := K \ z87 F v t i
  change G.card ≤ _
  by_cases hg : G.Nonempty
  · obtain ⟨T₀, hT₀⟩ := hg
    let M (x : V) := K.filter (fun T => x ∈ T)
    have hs : G ⊆ T₀.biUnion M := by
      intro T hT
      obtain ⟨x, hx₀, hx⟩ := 𝓚.mp                      
        (z27 hi hit hS hfree hT₀ hT)
      exact 𝓓.mpr                  ⟨x, hx₀,
        𝒜.mpr                 ⟨(𝒰.mp                hT).1, hx⟩⟩
    have hTc := (z67.mp (𝒰.mp                hT₀).1).1
    calc
      G.card ≤ (T₀.biUnion M).card := 𝒷                   hs
      _ ≤ ∑ x ∈ T₀, (M x).card := 𝓸                     
      _ ≤ ∑ _x ∈ T₀, z96 F v t (i - 1) :=
        𝒳                 (fun _ _ => z6 hi (by omega) hS)
      _ = _ := by rw [𝓢                    (fun _ _ => rfl), hTc]
  · simp [𝒱.mp                                hg]

theorem z71 (F : Finset (Finset V)) (v : V) (t : ℕ) :
    z96 F v t 0 ≤ 1 := by
  apply 𝔑            
  intro S _
  have hsub : z93 F v S 0 ⊆ {∅} := by
    intro T hT
    simpa using 𝕐.mp                   (z67.mp hT).1
  simpa using 𝒷                   hsub

theorem z76 {F : Finset (Finset V)} {v : V} {t i : ℕ}
    (hi : 1 ≤ i) (hit : i ≤ t - 1) (hfree : ¬ F.HasRepeatedDisjointUnion) :
    z96 F v t i ≤ (z87 F v t i).card + i * z96 F v t (i - 1) := by
  apply 𝔑            
  intro S hS
  have hgood := z35 (v := v) hi hit (𝒞.mp                       hS).2 hfree
  have hcard := 𝕍                                  (s := z93 F v S i)
    (t := z87 F v t i)
  omega

end Erdos643DeficitLinkDegree


namespace Erdos643DeficitLinkDegree

open Finset Erdos643StarLinks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The degree recurrence with the baseline power removed before scaling. -/
theorem z63 {F : Finset (Finset V)} {v : V} {t n c m : ℕ}
    (htn : t ≤ n) (hfree : ¬ F.HasRepeatedDisjointUnion)
    (hQ : ∀ j, 1 ≤ j → j ≤ t - 1 →
      (z87 F v t j).card * n ^ (t - 1 - j) ≤ c * m)
    {i : ℕ} (hi : i ≤ t - 1) :
    z96 F v t i * n ^ (t - 1 - i) ≤ i * c * m + t ^ i * n ^ (t - 1 - i) := by
  let A (j : ℕ) := z96 F v t j - t ^ j
  have hrestore (j : ℕ) : z96 F v t j ≤ A j + t ^ j := by
    dsimp [A]
    omega
  have hscaled (j : ℕ) (hj : j ≤ t - 1) : A j * n ^ (t - 1 - j) ≤ j * c * m := by
    induction j with
    | zero =>
      have hzero := z71 F v t
      have hz : A 0 = 0 := by
        simp [A, Nat.sub_eq_zero_of_le hzero]
      simp [hz]
    | succ j ih =>
      have hj' : j ≤ t - 1 := by omega
      have hprev := ih hj'
      have hsucc := z76 (v := v) (show 1 ≤ j + 1 by omega) hj hfree
      simp only [Nat.add_sub_cancel] at hsucc
      have htj : j + 1 ≤ t := by omega
      have hc : (j + 1) * t ^ j ≤ t ^ (j + 1) := by
        rw [pow_succ']
        exact 𝒯                    _ htj
      have hAj : A (j + 1) ≤ (z87 F v t (j + 1)).card + (j + 1) * A j := by
        dsimp only [A]
        apply 𝔂.mpr                    
        have hprevBound := 𝒸                   (j + 1) (hrestore j)
        rw [Nat.mul_add] at hprevBound
        dsimp only [A] at hprevBound
        omega
      let k := t - 1 - (j + 1)
      have hk : t - 1 - j = k + 1 := by dsimp [k]; omega
      rw [hk, pow_succ'] at hprev
      change A (j + 1) * n ^ k ≤ (j + 1) * c * m
      calc
        _ ≤ ((z87 F v t (j + 1)).card + (j + 1) * A j) * n ^ k :=
          𝒯                    _ hAj
        _ = (z87 F v t (j + 1)).card * n ^ k + (j + 1) * (A j * n ^ k) := by ring
        _ ≤ c * m + n * (A j * n ^ k) :=
          𝔓              (hQ (j + 1) (by omega) hj)
            (𝒯                    _ (htj.trans htn))
        _ = c * m + A j * (n * n ^ k) := by ring
        _ ≤ c * m + j * c * m := 𝓑                   hprev _
        _ = _ := by ring
  calc
    _ ≤ (A i + t ^ i) * n ^ (t - 1 - i) := 𝒯                    _ (hrestore i)
    _ = A i * n ^ (t - 1 - i) + t ^ i * n ^ (t - 1 - i) := by ring
    _ ≤ _ := Nat.add_le_add_right (hscaled i hi) _

end Erdos643DeficitLinkDegree


namespace Erdos643Rectangle

theorem z34 {V : Type*} [DecidableEq V] {F : Finset (Finset V)}
    (hfree : ¬ F.HasRepeatedDisjointUnion) {S₁ S₂ T U : Finset V}
    (hS : Disjoint S₁ S₂) (hR : Disjoint T U) (hSneq : S₁ ≠ S₂) (hRneq : T ≠ U)
    (hS₁ : Disjoint S₁ (T ∪ U)) (hS₂ : Disjoint S₂ (T ∪ U))
    (hA : S₁ ∪ T ∈ F) (hB : S₂ ∪ U ∈ F) (hC : S₁ ∪ U ∈ F) :
    S₂ ∪ T ∉ F := by
  intro hD
  have hRightT : T ⊆ T ∪ U := 𝔩                       
  have hRightU : U ⊆ T ∪ U := 𝓲                        
  have proj₁ {S R : Finset V} (hSd : Disjoint S (T ∪ U)) (hRsub : R ⊆ T ∪ U) :
      (S ∪ R) \ (T ∪ U) = S := by
    ext x
    simp only [𝒰               , 𝒻               ]
    constructor
    · rintro ⟨hx, hn⟩
      exact hx.elim id (fun hr => (hn (𝒻.mp                (hRsub hr))).elim)
    · intro hx
      exact ⟨Or.inl hx, fun hr => 𝒩.mp                    hSd hx (𝒻.mpr                hr)⟩
  have proj₂ {S R : Finset V} (hSd : Disjoint S (T ∪ U)) (hRsub : R ⊆ T ∪ U) :
      (S ∪ R) ∩ (T ∪ U) = R := by
    ext x
    simp only [𝔎               , 𝒻               ]
    constructor
    · rintro ⟨hx, hr⟩
      exact hx.elim (fun hs => (𝒩.mp                    hSd hs (𝒻.mpr                hr)).elim) id
    · intro hx
      exact ⟨Or.inr hx, 𝒻.mp                (hRsub hx)⟩
  have left_ne {S₁' S₂' R₁ R₂ : Finset V}
      (h₁ : Disjoint S₁' (T ∪ U)) (h₂ : Disjoint S₂' (T ∪ U))
      (hR₁ : R₁ ⊆ T ∪ U) (hR₂ : R₂ ⊆ T ∪ U) (hne : S₁' ≠ S₂') :
      S₁' ∪ R₁ ≠ S₂' ∪ R₂ := by
    intro heq
    exact hne ((proj₁ h₁ hR₁).symm.trans ((congrArg (fun E => E \ (T ∪ U)) heq).trans (proj₁ h₂ hR₂)))
  have right_ne {S₁' S₂' R₁ R₂ : Finset V}
      (h₁ : Disjoint S₁' (T ∪ U)) (h₂ : Disjoint S₂' (T ∪ U))
      (hR₁ : R₁ ⊆ T ∪ U) (hR₂ : R₂ ⊆ T ∪ U) (hne : R₁ ≠ R₂) :
      S₁' ∪ R₁ ≠ S₂' ∪ R₂ := by
    intro heq
    exact hne ((proj₂ h₁ hR₁).symm.trans ((congrArg (fun E => E ∩ (T ∪ U)) heq).trans (proj₂ h₂ hR₂)))
  obtain ⟨hS₁T,hS₁U⟩ := 𝒲.mp                           hS₁
  obtain ⟨hS₂T,hS₂U⟩ := 𝒲.mp                           hS₂
  have hAB : Disjoint (S₁ ∪ T) (S₂ ∪ U) := by
    simp [𝓆                         , 𝒲                          , hS, hS₁U, hS₂T.symm, hR]
  have hCD : Disjoint (S₁ ∪ U) (S₂ ∪ T) := by
    simp [𝓆                         , 𝒲                          , hS, hS₁T, hS₂U.symm, hR.symm]
  have hUnion : (S₁ ∪ T) ∪ (S₂ ∪ U) = (S₁ ∪ U) ∪ (S₂ ∪ T) := by
    ext x
    simp only [𝒻               ]
    tauto
  exact hfree ⟨_, hA, _, hB, _, hC, _, hD, hAB, hCD, hUnion,
    left_ne hS₁ hS₂ hRightT hRightU hSneq,
    left_ne hS₁ hS₂ hRightU hRightT hSneq,
    right_ne hS₁ hS₁ hRightT hRightU hRneq,
    left_ne hS₁ hS₂ hRightT hRightT hSneq,
    left_ne hS₂ hS₁ hRightU hRightU hSneq.symm,
    right_ne hS₂ hS₂ hRightU hRightT hRneq.symm⟩

end Erdos643Rectangle

namespace Erdos643

theorem z8
    {α : Type*} [DecidableEq α] (H : Finset (Finset α))
    (hunif : ∀ E ∈ H, E.card = 2)
    (hinter : ∀ E ∈ H, ∀ F ∈ H, E ≠ F → (E ∩ F).Nonempty) :
    H.card ≤ 3 ∨ ∃ x, ∀ E ∈ H, x ∈ E := by
  classical
  by_cases hsmall : H.card ≤ 3
  · exact Or.inl hsmall
  by_cases hcommon : ∃ x, ∀ E ∈ H, x ∈ E
  · exact Or.inr hcommon
  have hshared {E F : Finset α} (hE : E ∈ H) (hF : F ∈ H) (hne : E ≠ F) :
      ∃ x, x ∈ E ∧ x ∈ F := by
    obtain ⟨x, hx⟩ := hinter E hE F hF hne
    exact ⟨x, 𝔎.mp                hx⟩
  have hpair {E : Finset α} (hE : E ∈ H) {x y : α} (hx : x ∈ E) (hy : y ∈ E)
      (hne : x ≠ y) : E = {x, y} := by
    apply (𝓬                              ?_ ?_).symm
    · exact 𝔱                    hx (𝓰.mpr                           hy)
    · rw [hunif E hE, 𝕃                hne]
  have horient {E : Finset α} (hE : E ∈ H) {x : α} (hx : x ∈ E) :
      ∃ a, a ≠ x ∧ E = {x, a} := by
    obtain ⟨a, b, hab, rfl⟩ := 𝕒.mp                  (hunif E hE)
    rcases (show x = a ∨ x = b by simpa using hx) with rfl | rfl
    · exact ⟨b, hab.symm, rfl⟩
    · exact ⟨a, hab, 𝔫                _ _⟩
  obtain ⟨E, hE, F, hF, hEF⟩ := 𝔬.mp                  (show 1 < H.card by omega)
  obtain ⟨x, hxE, hxF⟩ := hshared hE hF hEF
  obtain ⟨a, hax, hEa⟩ := horient hE hxE
  obtain ⟨b, hbx, hFb⟩ := horient hF hxF
  have hab : a ≠ b := by
    intro heq
    apply hEF
    rw [hEa, hFb, heq]
  have havoids {K : Finset α} (hK : K ∈ H) (hxK : x ∉ K) : K = {a, b} := by
    have hKE : K ≠ E := fun heq => hxK (heq.symm ▸ hxE)
    have hKF : K ≠ F := fun heq => hxK (heq.symm ▸ hxF)
    obtain ⟨u, huK, huE⟩ := hshared hK hE hKE
    obtain ⟨v, hvK, hvF⟩ := hshared hK hF hKF
    have hua : u = a := (show u = x ∨ u = a by simpa [hEa] using huE).resolve_left
      (fun heq => hxK (heq ▸ huK))
    have hvb : v = b := (show v = x ∨ v = b by simpa [hFb] using hvF).resolve_left
      (fun heq => hxK (heq ▸ hvK))
    exact hpair hK (hua ▸ huK) (hvb ▸ hvK) hab
  have hmissing : ∃ G ∈ H, x ∉ G := by
    by_contra hm
    exact hcommon ⟨x, fun K hK => not_not.mp (fun hxK => hm ⟨K, hK, hxK⟩)⟩
  obtain ⟨G, hG, hxG⟩ := hmissing
  have hGab := havoids hG hxG
  have htriangle : H ⊆ ({{x, a}, {x, b}, {a, b}} : Finset (Finset α)) := by
    intro K hK
    by_cases hxK : x ∈ K
    · have hKG : K ≠ G := fun heq => hxG (heq ▸ hxK)
      obtain ⟨w, hwK, hwG⟩ := hshared hK hG hKG
      rcases (show w = a ∨ w = b by simpa [hGab] using hwG) with rfl | rfl
      · simp [hpair hK hxK hwK hax.symm]
      · simp [hpair hK hxK hwK hbx.symm]
    · simp [havoids hK hxK]
  exact Or.inl ((𝒷                   htriangle).trans 𝕌                   )

end Erdos643

namespace Erdos643PathCountUpper

open Finset Erdos643StarLinks

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem z68 {S : Finset V} {z : V} (hcard : S.card = 2)
    (hz : z ∈ S) : ∃ x : V, x ≠ z ∧ S = insert z {x} := by
  have hsingle : (S.erase z).card = 1 := by rw [𝓀                        hz, hcard]
  obtain ⟨x,hx⟩ := 𝔄.mp                  hsingle
  have hxmem : x ∈ S.erase z := hx.symm ▸ 𝓗                         x
  exact ⟨x, (𝒿.mp                hxmem).1,
    (𝒶                   hz).symm.trans (congrArg (insert z) hx)⟩

/-- A pair of disjoint remainders has at most three common two-sets, or those
two-sets share a vertex and the outside-neighbor estimate bounds their number. -/
theorem z44 {F : Finset (Finset V)} {v : V} {t : ℕ}
    {T W U : Finset V} (ht : 4 ≤ t) (hT : T.card = t - 2) (hTW : Disjoint T W)
    (hfree : ¬ F.HasRepeatedDisjointUnion)
    (hOutside : ∀ S : Finset V, S.card = t - 1 →
      ((𝒥.filter           (fun x => x ∉ S ∧ insert x S ∈ F.filter (fun E => v ∉ E))) \ U).card ≤ 1) :
    let H := F.filter (fun E => v ∉ E)
    ((z91 v 2).filter (fun S => Disjoint S (T ∪ W) ∧ S ∪ T ∈ H ∧ S ∪ W ∈ H)).card ≤
      U.card + 3 := by
  classical
  let H := F.filter (fun E => v ∉ E)
  let C := (z91 v 2).filter (fun S => Disjoint S (T ∪ W) ∧ S ∪ T ∈ H ∧ S ∪ W ∈ H)
  have get {S : Finset V} (hS : S ∈ C) :
      S.card = 2 ∧ Disjoint S (T ∪ W) ∧ S ∪ T ∈ H ∧ S ∪ W ∈ H := by
    obtain ⟨hlink,hcond⟩ := 𝒜.mp                 hS
    exact ⟨(𝒞.mp                       hlink).2, hcond⟩
  have hTWne : T ≠ W := by
    intro heq
    obtain ⟨x,hx⟩ := 𝓉.mp               (show 0 < T.card by omega)
    exact 𝒩.mp                    hTW hx (heq ▸ hx)
  have hinter (S₁ : Finset V) (h₁ : S₁ ∈ C) (S₂ : Finset V) (h₂ : S₂ ∈ C) (hne : S₁ ≠ S₂) :
      (S₁ ∩ S₂).Nonempty := by
    by_contra hno
    have hd := 𝔹.mpr                                 
      (𝒱.mp                                hno)
    obtain ⟨_,hs₁,h₁T,h₁W⟩ := get h₁
    obtain ⟨_,hs₂,h₂T,h₂W⟩ := get h₂
    exact Erdos643Rectangle.z34 hfree hd hTW hne hTWne hs₁ hs₂
      (𝒜.mp                 h₁T).1 (𝒜.mp                 h₂W).1
      (𝒜.mp                 h₁W).1 (𝒜.mp                 h₂T).1
  change C.card ≤ U.card + 3
  rcases Erdos643.z8 C (fun S hS => (get hS).1) hinter with hsmall | ⟨z,hz⟩
  · omega
  by_cases hC : C.Nonempty
  · obtain ⟨S₀,hS₀⟩ := hC
    have hzT : z ∉ T := fun h => 𝒩.mp                    (get hS₀).2.1
      (hz S₀ hS₀) (𝒾                     W h)
    let S := insert z T
    have hS : S.card = t - 1 := by
      dsimp [S]
      rw [𝓃                            hzT, hT]
      omega
    let N := 𝒥.filter           (fun x => x ∉ S ∧ insert x S ∈ H)
    have hnU : (N \ U).card ≤ 1 := hOutside S hS
    have hsub : N ⊆ U ∪ (N \ U) := by
      intro x hx
      by_cases h : x ∈ U
      · exact 𝒾                     _ h
      · exact 𝒽                      _ (𝒰.mpr                ⟨hx, h⟩)
    have hN : N.card ≤ U.card + 1 :=
      ((𝒷                   hsub).trans (𝓐                    _ _)).trans (𝓑                   hnU _)
    have other (p : {P : Finset V // P ∈ C}) : ∃ x, x ≠ z ∧ p.val = insert z {x} :=
      z68 (get p.property).1 (hz p.val p.property)
    let f (p : {P : Finset V // P ∈ C}) := Classical.choose (other p)
    have hf (p : {P : Finset V // P ∈ C}) : f p ≠ z ∧ p.val = insert z {f p} :=
      Classical.choose_spec (other p)
    have hInjCount : C.attach.card ≤ N.card := by
      apply 𝒵                            f
      · intro p _
        have hxP : f p ∈ p.val := by rw [(hf p).2]; simp
        have hxT : f p ∉ T := fun hx =>
          𝒩.mp                    (get p.property).2.1 hxP (𝒾                     W hx)
        have hxS : f p ∉ S := by simp [S, (hf p).1, hxT]
        have hEdge : insert (f p) S = p.val ∪ T := by
          rw [(hf p).2]
          ext y
          simp only [S, 𝓍                , 𝒻               , 𝓣                   ]
          tauto
        exact 𝒜.mpr                 ⟨𝒴               _, hxS, hEdge ▸ (get p.property).2.2.1⟩
      · intro p _ q _ heq
        apply Subtype.ext
        exact (hf p).2.trans ((congrArg (fun x => insert z ({x} : Finset V)) heq).trans (hf q).2.symm)
    rw [𝔅                 ] at hInjCount
    omega
  · simp [𝒱.mp                                hC]

end Erdos643PathCountUpper

namespace Erdos643PathCountUpper

open Finset Erdos643StarLinks

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ordered disjoint z87 remainders, together with their common two-set. -/
def z85 (F : Finset (Finset V)) (v : V) (t : ℕ) :
    Finset (Σ _ : Finset V × Finset V, Finset V) :=
  let Q := z87 F v t (t - 2)
  let H := F.filter (fun E => v ∉ E)
  ((Q ×ˢ Q).filter (fun p => Disjoint p.1 p.2)).sigma fun p =>
    (z91 v 2).filter fun S =>
      Disjoint S (p.1 ∪ p.2) ∧ S ∪ p.1 ∈ H ∧ S ∪ p.2 ∈ H

/-- Summing the common-neighborhood bound over all ordered pairs. -/
theorem z45 {F : Finset (Finset V)} {v : V} {t : ℕ} {U : Finset V}
    (ht : 4 ≤ t) (hfree : ¬ F.HasRepeatedDisjointUnion)
    (hOutside : ∀ S : Finset V, S.card = t - 1 →
      ((𝒥.filter           (fun x => x ∉ S ∧ insert x S ∈ F.filter (fun E => v ∉ E))) \ U).card ≤ 1) :
    (z85 F v t).card ≤ (z87 F v t (t - 2)).card ^ 2 * (U.card + 3) := by
  classical
  unfold z85
  dsimp only
  rw [𝔍                ]
  let Q := z87 F v t (t - 2)
  let pairs := (Q ×ˢ Q).filter (fun p => Disjoint p.1 p.2)
  have hcount : pairs.card ≤ Q.card ^ 2 := by
    simpa [pairs, pow_two] using 𝓹                     (s := Q ×ˢ Q) (fun p => Disjoint p.1 p.2)
  have hbound (p : Finset V × Finset V) (hp : p ∈ pairs) :
      ((z91 v 2).filter (fun S =>
         Disjoint S (p.1 ∪ p.2) ∧ (S ∪ p.1) ∈ F.filter (fun E => v ∉ E) ∧
           (S ∪ p.2) ∈ F.filter (fun E => v ∉ E))).card ≤ U.card + 3 := by
    obtain ⟨hpQ, hdisj⟩ := 𝒜.mp                 hp
    exact z44 ht (z51 F v t (t - 2) p.1
      (𝓒.mp                  hpQ).1) hdisj hfree hOutside
  calc
    _ ≤ ∑ _p ∈ pairs, (U.card + 3) := 𝒳                 hbound
    _ = pairs.card * (U.card + 3) := 𝓢                    (fun _ _ => rfl)
    _ ≤ _ := 𝒯                    _ hcount

end Erdos643PathCountUpper


/- Disjoint ordered pairs of z87 remainders in a fixed link. -/

namespace Erdos643DeficitPairs

open Finset Erdos643StarLinks Erdos643DeficitLinkDegree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exceptional remainders in the off-star link of a fixed set. -/
def z73 (F : Finset (Finset V)) (v : V) (t : ℕ) (S : Finset V) (i : ℕ) :
    Finset (Finset V) :=
  (z93 F v S i).filter fun T => T ∈ z87 F v t i

/-- Ordered pairs of disjoint z87 remainders in the link. -/
def z69 (F : Finset (Finset V)) (v : V) (t : ℕ) (S : Finset V) (i : ℕ) :
    Finset (Finset V × Finset V) :=
  let K := z73 F v t S i
  (K ×ˢ K).filter fun p => Disjoint p.1 p.2

/-- Count all ordered pairs, then z95 every intersecting pair to a shared
vertex in its first remainder. -/
theorem z17 {F : Finset (Finset V)} {v : V} {t i : ℕ}
    {S : Finset V} (hi : 1 ≤ i) (hit : i ≤ t) (hS : S.card = t - i) :
    let K := z73 F v t S i
    (K.card : ℝ) ^ 2 - (t : ℝ) * (z96 F v t (i - 1) : ℝ) * (K.card : ℝ) ≤
      ((z69 F v t S i).card : ℝ) := by
  let K := z73 F v t S i
  let Δ := z96 F v t (i - 1)
  let overlaps (T : Finset V) := K.filter fun W => ¬ Disjoint T W
  have hK : K ⊆ z93 F v S i := 𝓅                    _ _
  have hoverlaps (T : Finset V) (hT : T ∈ K) : (overlaps T).card ≤ i * Δ := by
    let C (x : V) := K.filter fun W => x ∈ W
    have hcover : overlaps T ⊆ T.biUnion C := by
      intro W hW
      obtain ⟨hWK, hNot⟩ := 𝒜.mp                 hW
      obtain ⟨x, hxT, hxW⟩ := 𝓚.mp                       hNot
      exact 𝓓.mpr                  ⟨x, hxT, 𝒜.mpr                 ⟨hWK, hxW⟩⟩
    have hC (x : V) : (C x).card ≤ Δ :=
      (𝒷                   (𝔲                           (fun W => x ∈ W) hK)).trans
        (z6 hi hit hS)
    have hTc := (z67.mp (hK hT)).1
    calc
      (overlaps T).card ≤ (T.biUnion C).card := 𝒷                   hcover
      _ ≤ T.card * Δ := 𝓪                               T C Δ (fun x _ => hC x)
      _ = i * Δ := by rw [hTc]
  let bad := (K ×ˢ K).filter fun p => ¬ Disjoint p.1 p.2
  let B (T : Finset V) := (overlaps T).image fun W => (T, W)
  have hbadCover : bad ⊆ K.biUnion B := by
    rintro ⟨T, W⟩ h
    obtain ⟨hTW, hnd⟩ := 𝒜.mp                 h
    obtain ⟨hT, hW⟩ := 𝓒.mp                  hTW
    exact 𝓓.mpr                  ⟨T, hT,
      𝒪.mpr                ⟨W, 𝒜.mpr                 ⟨hW, hnd⟩, rfl⟩⟩
  have hbad : bad.card ≤ t * Δ * K.card := by
    calc
      bad.card ≤ (K.biUnion B).card := 𝒷                   hbadCover
      _ ≤ K.card * (i * Δ) := 𝓪                               K B (i * Δ)
        (fun T hT => 𝕏.trans                    (hoverlaps T hT))
      _ ≤ K.card * (t * Δ) := 𝒸                   _ (𝒯                    _ hit)
      _ = _ := 𝔗            _ _
  have hsplit := 𝒹                                      (s := K ×ˢ K)
    (fun p => Disjoint p.1 p.2)
  change (z69 F v t S i).card + bad.card = (K ×ˢ K).card at hsplit
  rw [𝕂                  ] at hsplit
  have hnat : K.card ^ 2 ≤ (z69 F v t S i).card + t * Δ * K.card := by
    rw [pow_two, ← hsplit]
    exact 𝓑                   hbad _
  apply (sub_le_iff_le_add).mpr
  exact_mod_cast hnat

end Erdos643DeficitPairs



namespace Erdos643DeficitLocalLower

open Finset Erdos643StarLinks Erdos643DeficitLinkDegree Erdos643PathCountUpper
open Erdos643DeficitPairs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- At a vertex, retain links whose matching star edge is present. -/
def z90 (F : Finset (Finset V)) (v : V) (t : ℕ) (u : V) :
    Finset (Finset V) :=
  z93 F v {u} (t - 1) \ z87 F v t (t - 1)

/-- A bucket of good links that all contain another given vertex. -/
def z89 (F : Finset (Finset V)) (v : V) (t : ℕ) (u x : V) :
    Finset (Finset V) :=
  (z90 F v t u).filter (fun T => x ∈ T)

theorem z82 {F : Finset (Finset V)} {v u : V} {t : ℕ} {T₀ : Finset V}
    (ht : 4 ≤ t) (hfree : ¬ F.HasRepeatedDisjointUnion) (hT₀ : T₀ ∈ z90 F v t u) :
    (z90 F v t u).card ≤ ∑ x ∈ T₀, (z89 F v t u x).card := by
  have hsub : z90 F v t u ⊆ T₀.biUnion (z89 F v t u) := by
    intro T hT
    have hinter := z27 (show 1 ≤ t - 1 by omega) (le_refl (t - 1))
      (show ({u} : Finset V).card = t - (t - 1) by simp; omega) hfree hT₀ hT
    obtain ⟨x, hx₀, hx⟩ := 𝓚.mp                       hinter
    exact 𝓓.mpr                  ⟨x, hx₀, 𝒜.mpr                 ⟨hT, hx⟩⟩
  exact (𝒷                   hsub).trans 𝓸                     

theorem z52 {F : Finset (Finset V)} {v u x : V} {t : ℕ} (ht : 4 ≤ t) :
    (z89 F v t u x).card ≤ (z93 F v (insert x {u}) (t - 2)).card := by
  apply 𝒵                            (fun T => T.erase x)
  · intro T hT
    obtain ⟨hG, hx⟩ := 𝒜.mp                 hT
    obtain ⟨hc, hd, he, hv⟩ := z67.mp (𝒰.mp                hG).1
    have hE : insert x ({u} : Finset V) ∪ T.erase x = {u} ∪ T := by
      rw [𝓽                  , ← 𝓻                  , 𝒶                   hx]
    refine z67.mpr ⟨?_, ?_, hE.symm ▸ he, hE.symm ▸ hv⟩
    · rw [𝓀                        hx, hc]
      omega
    · exact 𝓱.mpr                           ⟨𝓼                   x T,
        𝓩                               (𝓾                   _ _) hd⟩
  · intro T hT W hW heq
    change T.erase x = W.erase x at heq
    have hxT := (𝒜.mp                 hT).2
    have hxW := (𝒜.mp                 hW).2
    rw [← 𝒶                   hxT, ← 𝒶                   hxW, heq]

theorem z4 {F : Finset (Finset V)} {v u x : V} {t : ℕ}
    (ht : 4 ≤ t) (hxu : x ≠ u) (hfree : ¬ F.HasRepeatedDisjointUnion) :
    (z89 F v t u x).card ≤
      (z73 F v t (insert x {u}) (t - 2)).card +
        t * z96 F v t (t - 3) := by
  let S : Finset V := insert x {u}
  let L := z93 F v S (t - 2)
  let Q := z87 F v t (t - 2)
  have hS : S.card = t - (t - 2) := by
    have hc : S.card = 2 := by simp [S, hxu]
    omega
  have hGood := z35 (v := v) (show 1 ≤ t - 2 by omega)
    (show t - 2 ≤ t - 1 by omega) hS hfree
  have hN : t - 2 - 1 = t - 3 := by omega
  rw [hN] at hGood
  have hSplit : (L.filter (fun T => T ∈ Q)).card + (L \ Q).card = L.card := by
    rw [show L \ Q = L.filter (fun T => T ∉ Q) by ext T; simp]
    exact 𝒹                                      (s := L) _
  change (L \ Q).card ≤ (t - 2) * z96 F v t (t - 3) at hGood
  have hGood' := hGood.trans (𝒯                    (z96 F v t (t - 3)) (𝓘          t 2))
  have hG := z52 (F := F) (v := v) (u := u) (x := x) ht
  change (z89 F v t u x).card ≤ L.card at hG
  change (z89 F v t u x).card ≤ (L.filter (fun T => T ∈ Q)).card +
    t * z96 F v t (t - 3)
  omega

theorem z42 {F : Finset (Finset V)} {v u : V} {t : ℕ}
    {T₀ : Finset V} (hT₀ : T₀ ∈ z90 F v t u) :
    (∑ x ∈ T₀, (z69 F v t (insert x {u}) (t - 2)).card) ≤
      ((z85 F v t).filter (fun p => u ∈ p.2)).card := by
  let L (x : V) := z69 F v t (insert x {u}) (t - 2)
  let Q := z87 F v t (t - 2)
  let f (a : Σ _ : V, Finset V × Finset V) :
      Σ _ : Finset V × Finset V, Finset V := ⟨a.2, insert a.1 {u}⟩
  have hne : ∀ x ∈ T₀, x ≠ u := by
    intro x hx heq
    obtain ⟨_, hd, _, _⟩ := z67.mp (𝒰.mp                hT₀).1
    exact 𝒩.mp                    hd (by simp) (heq ▸ hx)
  change (∑ x ∈ T₀, (L x).card) ≤ _
  rw [← 𝔍                ]
  apply 𝒵                            f
  · rintro ⟨x, T, W⟩ ha
    obtain ⟨hx, hp⟩ := 𝓙.mp                ha
    change (T,W) ∈ ((z73 F v t (insert x {u}) (t - 2)) ×ˢ
      (z73 F v t (insert x {u}) (t - 2))).filter (fun p => Disjoint p.1 p.2) at hp
    obtain ⟨hpL, hd⟩ := 𝒜.mp                 hp
    obtain ⟨hT, hW⟩ := 𝓒.mp                  hpL
    obtain ⟨hTL, hTQ⟩ := 𝒜.mp                 hT
    obtain ⟨hWL, hWQ⟩ := 𝒜.mp                 hW
    obtain ⟨_, hST, heT, hvT⟩ := z67.mp hTL
    obtain ⟨_, hSW, heW, hvW⟩ := z67.mp hWL
    let S : Finset V := insert x {u}
    have hSsub : S ⊆ 𝒥.erase           v := by
      intro y hy
      refine 𝒿.mpr                ⟨?_, 𝒴               _⟩
      rintro rfl
      exact hvT (𝒾                     _ hy)
    have hS2 : S.card = 2 := by simp [S, hne x hx]
    have hSp : S ∈ z91 v 2 := 𝒞.mpr                       ⟨hSsub, hS2⟩
    apply 𝒜.mpr                
    refine ⟨?_, by simp [f]⟩
    change (⟨(T, W), S⟩ : Σ _ : Finset V × Finset V, Finset V) ∈ z85 F v t
    apply 𝓙.mpr               
    exact ⟨𝒜.mpr                 ⟨𝓒.mpr                  ⟨hTQ, hWQ⟩, hd⟩,
      𝒜.mpr                 ⟨hSp, 𝒲.mpr                           ⟨hST, hSW⟩,
        𝒜.mpr                 ⟨heT, hvT⟩, 𝒜.mpr                 ⟨heW, hvW⟩⟩⟩
  · rintro ⟨x,p⟩ hx ⟨y,q⟩ hy heq
    have hpq : p = q := congrArg Sigma.fst heq
    have hm : (insert x {u} : Finset V) = insert y {u} := congrArg
      (fun a : Σ _ : Finset V × Finset V, Finset V => a.2) heq
    have hxmem : x ∈ (insert y {u} : Finset V) := hm ▸ 𝓁                      x {u}
    have hxy : x = y := by
      rcases 𝓍.mp                 hxmem with h | h
      · exact h
      · exact False.elim (hne x (𝓙.mp                hx).1 (𝓣.mp                    h))
    subst y
    subst q
    rfl

end Erdos643DeficitLocalLower



/- The ordered-pair lower bound from Claim 3.7 of Huang–Ma–Yang. -/

namespace Erdos643DeficitClaim37Algebra

open scoped BigOperators

/-- Removing at most `b` possible remainders and at most `b` partners per
remaining remainder costs at most `3 * b * g` ordered pairs. -/
theorem z54 {g k a b : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hremove : g ≤ k + b) (hpairs : k ^ 2 - b * k ≤ a) :
    g ^ 2 - 3 * b * g ≤ a := by
  by_cases hsmall : g ≤ 2 * b
  · have hneg := mul_nonneg hg (show 0 ≤ 3 * b - g by linarith)
    nlinarith only [hneg, ha]
  · have hmono := mul_nonneg (show 0 ≤ k - (g - b) by linarith)
      (show 0 ≤ k + (g - b) - b by linarith)
    calc
      g ^ 2 - 3 * b * g ≤ (g - b) ^ 2 - b * (g - b) := by nlinarith [sq_nonneg b]
      _ ≤ k ^ 2 - b * k := by nlinarith only [hmono]
      _ ≤ a := hpairs

/-- A covered mass squared, divided by an upper bound on the number of
buckets, is bounded by the sum of squared bucket sizes. -/
theorem z15 {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (hcard : (s.card : ℝ) ≤ r)
    (hcover : d ≤ ∑ i ∈ s, g i) :
    d ^ 2 / r ≤ ∑ i ∈ s, (g i) ^ 2 := by
  have hcauchy : (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (g i) ^ 2 := by
    simpa using 𝔢                              s (fun _ => (1 : ℝ)) g
  apply (div_le_iff₀ hr).mpr
  calc
    d ^ 2 ≤ (∑ i ∈ s, g i) ^ 2 := pow_le_pow_left₀ hd hcover _
    _ ≤ (s.card : ℝ) * ∑ i ∈ s, (g i) ^ 2 := hcauchy
    _ ≤ r * ∑ i ∈ s, (g i) ^ 2 :=
      mul_le_mul_of_nonneg_right hcard (𝔉                 fun _ _ => sq_nonneg _)
    _ = (∑ i ∈ s, (g i) ^ 2) * r := mul_comm _ _

/-- Combining the ordered-pair bound in each bucket with Cauchy–Schwarz. -/
theorem z23 {ι : Type*} (s : Finset ι) (g k a : ι → ℝ)
    {r d b : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hcard : (s.card : ℝ) ≤ r) (hcover : d ≤ ∑ i ∈ s, g i)
    (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ d) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hremove : ∀ i ∈ s, g i ≤ k i + b)
    (hpairs : ∀ i ∈ s, (k i) ^ 2 - b * k i ≤ a i) :
    d ^ 2 / r - 3 * b * r * d ≤ ∑ i ∈ s, a i := by
  have hsum : (∑ i ∈ s, g i) ≤ r * d := by
    calc
      (∑ i ∈ s, g i) ≤ ∑ _i ∈ s, d := 𝒳                 fun i hi => (hg i hi).2
      _ = (s.card : ℝ) * d := by simp
      _ ≤ r * d := mul_le_mul_of_nonneg_right hcard hd
  have hcost : 3 * b * (∑ i ∈ s, g i) ≤ 3 * b * (r * d) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  calc
    d ^ 2 / r - 3 * b * r * d ≤ (∑ i ∈ s, (g i) ^ 2) - 3 * b * (∑ i ∈ s, g i) := by
      rw [mul_assoc (3 * b) r d]
      exact sub_le_sub (z15 s g hr hd hcard hcover) hcost
    _ = ∑ i ∈ s, ((g i) ^ 2 - 3 * b * g i) := by rw [𝓴                     , 𝓠             ]
    _ ≤ ∑ i ∈ s, a i := 𝒳                 fun i hi =>
      z54 (hg i hi).1 hb (ha i hi) (hremove i hi) (hpairs i hi)

/-- Summing the local lower bounds and using the two vertices of each path
gives the global lower bound, once the degree error is small relative to the
covered mass. -/
theorem z55 {ι : Type*} (s : Finset ι) (d a : ι → ℝ)
    {r n m Δ p : ℝ} (hr : 0 < r) (hn : 0 < n) (hm : 0 ≤ m)
    (hcard : (s.card : ℝ) ≤ n)
    (hmass : m / (3 * r) ≤ ∑ i ∈ s, d i)
    (hsmall : 6 * r ^ 3 * n * Δ ≤ ∑ i ∈ s, d i)
    (hlocal : ∀ i ∈ s, (d i) ^ 2 / r - 3 * r ^ 2 * Δ * d i ≤ a i)
    (hdouble : ∑ i ∈ s, a i ≤ 2 * p) :
    m ^ 2 / (36 * r ^ 3 * n) ≤ p := by
  let D := ∑ i ∈ s, d i
  have hD : 0 ≤ D := (div_nonneg hm (by positivity)).trans hmass
  have hcs := z15 s d hn hD hcard (le_refl D)
  have hprincipal : D ^ 2 / (r * n) ≤ (∑ i ∈ s, (d i) ^ 2) / r := by
    rw [mul_comm r n, ← div_div]
    exact div_le_div_of_nonneg_right hcs hr.le
  have hscaled : D ^ 2 / (r * n) - 3 * r ^ 2 * Δ * D ≤ 2 * p := by
    calc
      _ ≤ (∑ i ∈ s, (d i) ^ 2) / r - 3 * r ^ 2 * Δ * D :=
        sub_le_sub_right hprincipal _
      _ = ∑ i ∈ s, ((d i) ^ 2 / r - 3 * r ^ 2 * Δ * d i) := by
        rw [𝓴                     , 𝔦             , ← 𝓠             ]
      _ ≤ ∑ i ∈ s, a i := 𝒳                 hlocal
      _ ≤ 2 * p := hdouble
  have hloss : 3 * r ^ 2 * Δ * D ≤ D ^ 2 / (2 * r * n) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = (6 * r ^ 3 * n * Δ) * D := by ring
      _ ≤ D * D := mul_le_mul_of_nonneg_right hsmall hD
      _ = D ^ 2 := (pow_two _).symm
  have hquarter : D ^ 2 / (4 * r * n) ≤ p := by
    have h1 : D ^ 2 / (r * n) = 2 * (D ^ 2 / (2 * r * n)) := by field_simp
    have h2 : D ^ 2 / (2 * r * n) = 2 * (D ^ 2 / (4 * r * n)) := by field_simp; norm_num
    linarith only [hscaled, hloss, h1, h2]
  calc
    m ^ 2 / (36 * r ^ 3 * n) = (m / (3 * r)) ^ 2 / (4 * r * n) := by field_simp; ring
    _ ≤ D ^ 2 / (4 * r * n) := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg hm (by positivity)) hmass _) (by positivity)
    _ ≤ p := hquarter

/-- A bound of the form `Δ ≤ C * m / n^2 + B` supplies the error estimate
in `z55` under explicit thresholds on `n` and `log n`. -/
theorem z57 {r n m C B Δ D : ℝ} (hr : 0 < r) (hn : 0 < n)
    (hm : 0 ≤ m) (hnC : 36 * r ^ 4 * C ≤ n) (hnB : 36 * r ^ 4 * B ≤ 𝓂        n)
    (hlog : n * 𝓂        n ≤ m) (hΔ : Δ ≤ C * m / n ^ 2 + B)
    (hD : m / (3 * r) ≤ D) :
    6 * r ^ 3 * n * Δ ≤ D := by
  have hlinear : 36 * r ^ 4 * C * (m / n) ≤ m := by
    calc
      _ ≤ n * (m / n) := mul_le_mul_of_nonneg_right hnC (div_nonneg hm hn.le)
      _ = m := by field_simp
  have hconstant : 36 * r ^ 4 * B * n ≤ m := by
    calc
      _ ≤ 𝓂        n * n := mul_le_mul_of_nonneg_right hnB hn.le
      _ = n * 𝓂        n := mul_comm _ _
      _ ≤ m := hlog
  calc
    6 * r ^ 3 * n * Δ ≤ 6 * r ^ 3 * n * (C * m / n ^ 2 + B) :=
      mul_le_mul_of_nonneg_left hΔ (by positivity)
    _ = (36 * r ^ 4 * C * (m / n) + 36 * r ^ 4 * B * n) / (6 * r) := by
      field_simp
      ring
    _ ≤ (m + m) / (6 * r) := div_le_div_of_nonneg_right
      (add_le_add hlinear hconstant) (by positivity)
    _ = m / (3 * r) := by field_simp; ring
    _ ≤ D := hD

open Filter

/-- The degree-error estimate is uniform in every deficit above `n log n`
for all sufficiently large natural orders. -/
theorem z13 {r : ℝ} (hr : 0 < r) (C B : ℝ) :
    ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n ∧
      ∀ {m Δ D : ℝ}, 0 ≤ m → (n : ℝ) * 𝓂        n ≤ m →
        Δ ≤ C * m / (n : ℝ) ^ 2 + B → m / (3 * r) ≤ D →
        6 * r ^ 3 * (n : ℝ) * Δ ≤ D := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := 𝕕.comp                      hcast
  filter_upwards [hcast.eventually_gt_atTop 0, hcast.eventually_ge_atTop (36 * r ^ 4 * C),
    hlog.eventually_ge_atTop (36 * r ^ 4 * B)] with n hn hnC hnB
  exact ⟨hn, fun hm hlarge hΔ hmass => z57 hr hn hm hnC hnB hlarge hΔ hmass⟩

end Erdos643DeficitClaim37Algebra





/- The incidence mass bound in Claim 3.6 of Huang–Ma–Yang. -/

open Finset
open scoped BigOperators

namespace Erdos643DeficitClaim36

/-- If each link has at most one extension outside `U`, every such extension is determined
by its erased link. Edges with two or more outside vertices contribute twice, while edges
with a single outside vertex contribute a link in `U`. -/
theorem z19 {α : Type*} [DecidableEq α]
    (H M : Finset (Finset α)) (U : Finset α) (r : ℕ)
    (hunif : ∀ E ∈ H, E.card = r)
    (houtside : ∀ (S : Finset α), S.card = r - 1 → ∀ x y : α,
      x ∉ U → y ∉ U → x ∉ S → y ∉ S →
      insert x S ∈ H → insert y S ∈ H → x = y) :
    let B := ∑ E ∈ H, (E.filter (fun x => E.erase x ∉ M)).card
    let HI := H.filter (fun E => E ⊆ U)
    2 * H.card ≤ 2 * B + M.card + U.card.choose (r - 1) + 2 * HI.card := by
  classical
  let clean := H.filter (fun E => ∀ x ∈ E, E.erase x ∈ M)
  let dirty : Finset (Σ _ : Finset α, α) :=
    H.sigma (fun E => E.filter (fun x => E.erase x ∉ M))
  let outside : Finset (Σ _ : Finset α, α) := clean.sigma (fun E => E \ U)
  let single := clean.filter (fun E => (E \ U).card = 1)
  let inside := clean.filter (fun E => E ⊆ U)
  have hH : H.card ≤ clean.card + dirty.card := by
    have hcover : H ⊆ clean ∪ dirty.image Sigma.fst := by
      intro E hE
      by_cases hclean : ∀ x ∈ E, E.erase x ∈ M
      · exact mem_union_left _ (mem_filter.mpr ⟨hE, hclean⟩)
      · push Not at hclean
        obtain ⟨x, hx, hm⟩ := hclean
        have hdirty : (⟨E, x⟩ : Σ _ : Finset α, α) ∈ dirty :=
          mem_sigma.mpr ⟨hE, mem_filter.mpr ⟨hx, hm⟩⟩
        exact mem_union_right _ (mem_image.mpr ⟨_, hdirty, rfl⟩)
    exact (card_le_card hcover).trans
      ((card_union_le _ _).trans (𝓑                   card_image_le _))
  have herase {E G : Finset α} {x y : α} (hE : E ∈ H) (hG : G ∈ H)
      (hx : x ∈ E \ U) (hy : y ∈ G \ U) (heq : E.erase x = G.erase y) :
      x = y ∧ E = G := by
    obtain ⟨hxE, hxU⟩ := mem_sdiff.mp hx
    obtain ⟨hyG, hyU⟩ := mem_sdiff.mp hy
    have hinx : insert x (E.erase x) = E := insert_erase hxE
    have hiny : insert y (E.erase x) = G := by rw [heq, insert_erase hyG]
    have hny : y ∉ E.erase x := by rw [heq]; exact notMem_erase _ _
    have hcard : (E.erase x).card = r - 1 := by rw [card_erase_of_mem hxE, hunif E hE]
    have hxy := houtside (E.erase x) hcard x y hxU hyU (notMem_erase _ _) hny
      (hinx.symm ▸ hE) (hiny.symm ▸ hG)
    exact ⟨hxy, hinx.symm.trans (hxy ▸ hiny)⟩
  have hout : outside.card ≤ M.card := by
    apply card_le_card_of_injOn (fun p => p.1.erase p.2)
    · intro p hp
      obtain ⟨hE, hx⟩ := mem_sigma.mp hp
      exact (mem_filter.mp hE).2 _ (mem_sdiff.mp hx).1
    · rintro ⟨E, x⟩ ha ⟨G, y⟩ hb heq
      obtain ⟨hE, hx⟩ := mem_sigma.mp ha
      obtain ⟨hG, hy⟩ := mem_sigma.mp hb
      obtain ⟨rfl, rfl⟩ := herase (mem_filter.mp hE).1 (mem_filter.mp hG).1 hx hy heq
      rfl
  have hsingle : single.card ≤ U.card.choose (r - 1) := by
    rw [← card_powersetCard]
    have hrep {E : Finset α} (hE : E ∈ single) :
        ∃ x ∈ E \ U, E.erase x = E ∩ U := by
      obtain ⟨x, hx⟩ := card_eq_one.mp (mem_filter.mp hE).2
      have hxEU : x ∈ E \ U := by simp [hx]
      refine ⟨x, hxEU, ?_⟩
      ext y
      simp only [mem_erase, mem_inter]
      constructor
      · rintro ⟨hyx, hyE⟩
        refine ⟨hyE, ?_⟩
        by_contra hyU
        exact hyx (by simpa [hx] using (mem_sdiff.mpr ⟨hyE, hyU⟩ : y ∈ E \ U))
      · rintro ⟨hyE, hyU⟩
        exact ⟨fun heq => (mem_sdiff.mp hxEU).2 (heq ▸ hyU), hyE⟩
    apply card_le_card_of_injOn (fun E => E ∩ U)
    · intro E hE
      obtain ⟨x, hx, heq⟩ := hrep hE
      exact mem_powersetCard.mpr ⟨inter_subset_right, by
        change (E ∩ U).card = r - 1
        rw [← heq, card_erase_of_mem (mem_sdiff.mp hx).1,
          hunif E (mem_filter.mp (mem_filter.mp hE).1).1]⟩
    · intro E hE G hG hEq
      obtain ⟨x, hx, he⟩ := hrep hE
      obtain ⟨y, hy, hg⟩ := hrep hG
      exact (herase (mem_filter.mp (mem_filter.mp hE).1).1
        (mem_filter.mp (mem_filter.mp hG).1).1 hx hy (he.trans (hEq.trans hg.symm))).2
  have hinside : inside.card ≤ (H.filter (fun E => E ⊆ U)).card := by
    apply card_le_card
    intro E hE
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hE).1).1, (mem_filter.mp hE).2⟩
  have hclean : 2 * clean.card ≤ outside.card + single.card + 2 * inside.card := by
    change _ ≤ (clean.sigma (fun E => E \ U)).card + _ + _
    rw [card_sigma]
    have hsingleSum : single.card = ∑ E ∈ clean, if (E \ U).card = 1 then 1 else 0 := by
      exact card_filter _ _
    have hinsideSum : inside.card = ∑ E ∈ clean, if E ⊆ U then 1 else 0 := by
      exact card_filter _ _
    rw [hsingleSum, hinsideSum, 𝓠             , ← 𝓵                     ,
      ← 𝓵                     ]
    calc
      2 * clean.card = ∑ _ ∈ clean, 2 := by simp [mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro E _
        by_cases hs : E ⊆ U
        · simp [hs]
        have hpos : 0 < (E \ U).card := by
          apply card_pos.mpr
          exact sdiff_nonempty.mpr hs
        by_cases h1 : (E \ U).card = 1
        · simp [h1]
        · have h2 : 2 ≤ (E \ U).card := by omega
          exact h2.trans (by simp [h1, hs])
  have hdirty : dirty.card = ∑ E ∈ H, (E.filter (fun x => E.erase x ∉ M)).card :=
    card_sigma _ _
  dsimp only
  omega

/-- Claim 3.6 with an explicit allowable cost for the edges supported on `U`. -/
theorem z36 {α : Type*} [DecidableEq α]
    (H M : Finset (Finset α)) (U : Finset α) (r : ℕ) (hr : 3 ≤ r)
    (hunif : ∀ E ∈ H, E.card = r)
    (houtside : ∀ (S : Finset α), S.card = r - 1 → ∀ x y : α,
      x ∉ U → y ∉ U → x ∉ S → y ∉ S →
      insert x S ∈ H → insert y S ∈ H → x = y)
    (hdensity : (2 * r - 1) * M.card ≤ 2 * r * H.card)
    (hsmall : 3 * r * (U.card.choose (r - 1) + 2 * (H.filter (fun E => E ⊆ U)).card) ≤
      M.card) :
    M.card ≤ 3 * r * ∑ E ∈ H, (E.filter (fun x => E.erase x ∉ M)).card := by
  have hc := z19 H M U r hunif houtside
  dsimp only at hc
  have hdensity' : 2 * r * M.card ≤ 2 * r * H.card + M.card := by
    rw [Nat.sub_mul, Nat.one_mul] at hdensity
    omega
  have hcount := 𝒸                   (3 * r) hc
  have hdensityScaled := 𝒸                   3 hdensity'
  have hrm := 𝒯                    M.card hr
  nlinarith only [hcount, hdensityScaled, hsmall, hrm]

/-- The same bound with any uniform estimate of order `U.card ^ (r - 1)`
for the induced family. -/
theorem z9 {α : Type*} [DecidableEq α]
    (H M : Finset (Finset α)) (U : Finset α) (r C : ℕ) (hr : 3 ≤ r)
    (hunif : ∀ E ∈ H, E.card = r)
    (houtside : ∀ (S : Finset α), S.card = r - 1 → ∀ x y : α,
      x ∉ U → y ∉ U → x ∉ S → y ∉ S →
      insert x S ∈ H → insert y S ∈ H → x = y)
    (hdensity : (2 * r - 1) * M.card ≤ 2 * r * H.card)
    (hinduced : (H.filter (fun E => E ⊆ U)).card ≤ C * U.card ^ (r - 1))
    (hsmall : 3 * r * (1 + 2 * C) * U.card ^ (r - 1) ≤ M.card) :
    M.card ≤ 3 * r * ∑ E ∈ H, (E.filter (fun x => E.erase x ∉ M)).card := by
  apply z36 H M U r hr hunif houtside hdensity
  have hcost : U.card.choose (r - 1) + 2 * (H.filter (fun E => E ⊆ U)).card ≤
      (1 + 2 * C) * U.card ^ (r - 1) := by
    nlinarith only [hinduced, 𝓮                 U.card (r - 1)]
  exact (𝒸                   (3 * r) hcost).trans (by simpa [𝔔            ] using hsmall)

/-- Count nonmissing one-vertex deletions either by the edge or by the deleted vertex. -/
theorem z18 {α : Type*} [DecidableEq α]
    (H M : Finset (Finset α)) (W : Finset α) (hW : ∀ E ∈ H, E ⊆ W) :
    (∑ E ∈ H, (E.filter (fun x => E.erase x ∉ M)).card) =
    ∑ x ∈ W, (((H.filter (fun E => x ∈ E)).image (fun E => E.erase x)) \ M).card := by
  have himage (x : α) : ((H.filter (fun E => x ∈ E)).image (fun E => E.erase x)) \ M =
      (H.filter (fun E => x ∈ E ∧ E.erase x ∉ M)).image (fun E => E.erase x) := by
    ext S
    simp only [𝒰               , 𝒪               , 𝒜                ]
    constructor
    · rintro ⟨⟨E, ⟨hE, hx⟩, rfl⟩, hM⟩
      exact ⟨E, ⟨hE, hx, hM⟩, rfl⟩
    · rintro ⟨E, ⟨hE, hx, hM⟩, rfl⟩
      exact ⟨⟨E, ⟨hE, hx⟩, rfl⟩, hM⟩
  have himageCard (x : α) :
      (((H.filter (fun E => x ∈ E)).image (fun E => E.erase x)) \ M).card =
      (H.filter (fun E => x ∈ E ∧ E.erase x ∉ M)).card := by
    rw [himage]
    apply card_image_of_injOn
    intro E hE G hG heq
    have hE' := (mem_filter.mp hE).2.1
    have hG' := (mem_filter.mp hG).2.1
    change E.erase x = G.erase x at heq
    exact (insert_erase hE').symm.trans (by rw [heq, insert_erase hG'])
  classical
  calc
    _ = ∑ E ∈ H, ∑ x ∈ W, if x ∈ E ∧ E.erase x ∉ M then 1 else 0 := by
      apply sum_congr rfl
      intro E hE
      rw [← card_filter]
      congr 1
      ext x
      simp only [mem_filter]
      exact ⟨fun h => ⟨hW E hE h.1, h⟩, And.right⟩
    _ = ∑ x ∈ W, ∑ E ∈ H, if x ∈ E ∧ E.erase x ∉ M then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [himageCard, card_filter]

end Erdos643DeficitClaim36


/- Counting paths by the vertices of their two-element middle sets. -/

open scoped BigOperators

namespace Erdos643DeficitMiddleCounting

/-- Reindex the number of incidences between a finite family and its middle sets. -/
theorem z30 {V P : Type*} [DecidableEq V]
    (paths : Finset P) (middle : P → Finset V) (W : Finset V) (k : ℕ)
    (hW : ∀ p ∈ paths, middle p ⊆ W) (hcard : ∀ p ∈ paths, (middle p).card = k) :
    (∑ x ∈ W, (paths.filter (fun p => x ∈ middle p)).card) = k * paths.card := by
  calc
    _ = ∑ x ∈ W, ∑ p ∈ paths, if x ∈ middle p then 1 else 0 := by
      simp only [𝓔                 ]
    _ = ∑ p ∈ paths, ∑ x ∈ W, if x ∈ middle p then 1 else 0 := 𝓛              
    _ = ∑ _p ∈ paths, k := by
      apply 𝓇                rfl
      intro p hp
      rw [← 𝓔                 , 𝔳                         ,
        𝔰.mpr                     (hW p hp), hcard p hp]
    _ = _ := by simp [𝔗           ]

/-- A path with a two-element middle set contributes two to the sum over vertices. -/
theorem z14 {V P : Type*} [Fintype V] [DecidableEq V]
    (paths : Finset P) (middle : P → Finset V)
    (hcard : ∀ p ∈ paths, (middle p).card = 2) :
    (∑ x ∈ 𝒥          , (paths.filter (fun p => x ∈ middle p)).card) = 2 * paths.card :=
  z30 paths middle 𝒥           2 (fun _ _ => 𝓦                  _) hcard

/-- The incidence identity in the real numbers, for the quadratic estimate. -/
theorem z7 {V P : Type*} [Fintype V] [DecidableEq V]
    (paths : Finset P) (middle : P → Finset V)
    (hcard : ∀ p ∈ paths, (middle p).card = 2) :
    (∑ x ∈ 𝒥          , ((paths.filter (fun p => x ∈ middle p)).card : ℝ)) =
      2 * (paths.card : ℝ) := by
  exact_mod_cast z14 paths middle hcard

end Erdos643DeficitMiddleCounting


/- The numerical conclusion of the star-deficit path count in Lemma 3.3. -/

namespace Erdos643DeficitFinalAlgebra

/-- The upper and lower counts in Lemma 3.3 contradict the assumed size of the
z87 vertex set once the order of the hypergraph exceeds the indicated
threshold. -/
theorem z33 {r : ℕ} (hr : 0 < r) {n m u o : ℝ}
    (hn : 600 * (r : ℝ) ^ (4 * r + 3) < n) (hm : 0 < m)
    (hu : u ≤ n / (50 * (r : ℝ) ^ (4 * r + 3)))
    (hUpper : o ≤ (r : ℝ) ^ (4 * r) * (m ^ 2 / n ^ 2) * (u + 3))
    (hLower : m ^ 2 / (40 * (r : ℝ) ^ 3 * n) ≤ o) : False := by
  let R : ℝ := (r : ℝ) ^ (4 * r)
  let D : ℝ := (r : ℝ) ^ (4 * r + 3)
  let K : ℝ := m ^ 2 / (40 * (r : ℝ) ^ 3 * n ^ 2)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hD : 0 < D := pow_pos hr' _
  have hn' : 0 < n := (mul_pos (by norm_num) hD).trans hn
  have hK : 0 < K := by dsimp [K]; positivity
  have hprod : D = R * (r : ℝ) ^ 3 := pow_add _ _ _
  have hcomp : K * n ≤ K * (40 * D * (u + 3)) := by
    calc
      K * n = m ^ 2 / (40 * (r : ℝ) ^ 3 * n) := by
        dsimp [K]
        field_simp
      _ ≤ o := hLower
      _ ≤ R * (m ^ 2 / n ^ 2) * (u + 3) := hUpper
      _ = K * (40 * D * (u + 3)) := by
        rw [hprod]
        dsimp [K]
        field_simp
  have hcount : n ≤ 40 * D * (u + 3) := (mul_le_mul_iff_right₀ hK).mp hcomp
  have hu' : u * (50 * D) ≤ n := (le_div_iff₀ (mul_pos (by norm_num) hD)).mp hu
  have hsmall : 40 * D * (u + 3) < n := by
    change 600 * D < n at hn
    nlinarith only [hu', hn]
  exact (not_lt_of_ge hcount) hsmall

/-- Conditional on the two path counts, the star deficit is at most
`n * Real.log n`. -/
theorem z56 {r : ℕ} (hr : 0 < r) {n m u : ℝ}
    (hn : 600 * (r : ℝ) ^ (4 * r + 3) < n)
    (hu : u ≤ n / (50 * (r : ℝ) ^ (4 * r + 3)))
    (hCounts : n * 𝓂        n < m → ∃ o : ℝ,
      o ≤ (r : ℝ) ^ (4 * r) * (m ^ 2 / n ^ 2) * (u + 3) ∧
      m ^ 2 / (40 * (r : ℝ) ^ 3 * n) ≤ o) :
    m ≤ n * 𝓂        n := by
  by_contra! hlarge
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hpow : (1 : ℝ) ≤ (r : ℝ) ^ (4 * r + 3) := one_le_pow₀ hr'
  have hn' : 1 ≤ n := by linarith
  have hm : 0 < m := (mul_nonneg (by linarith) (𝕖               hn')).trans_lt hlarge
  obtain ⟨o, hUpper, hLower⟩ := hCounts hlarge
  exact z33 hr hn hm hu hUpper hLower

end Erdos643DeficitFinalAlgebra


namespace Erdos643DeficitPaths

open Finset Erdos643StarLinks Erdos643DeficitLinkDegree Erdos643PathCountUpper
open Erdos643DeficitPairs Erdos643DeficitLocalLower Erdos643DeficitClaim37Algebra

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem z66 {F : Finset (Finset V)} {v u : V} {t : ℕ} (ht : 4 ≤ t)
    (hfree : ¬ F.HasRepeatedDisjointUnion) :
    let d : ℝ := (z90 F v t u).card
    let Δ : ℝ := z96 F v t (t - 3)
    d ^ 2 / (t : ℝ) - 3 * (t : ℝ) ^ 2 * Δ * d ≤
      (((z85 F v t).filter (fun p => u ∈ p.2)).card : ℝ) := by
  classical
  let G := z90 F v t u
  let Δ : ℝ := z96 F v t (t - 3)
  change (G.card : ℝ) ^ 2 / (t : ℝ) - 3 * (t : ℝ) ^ 2 * Δ * G.card ≤ _
  by_cases hG : G.Nonempty
  · obtain ⟨T₀,hT₀⟩ := hG
    have hTm := z67.mp (𝒰.mp                hT₀).1
    have hcx : ∀ x ∈ T₀, x ≠ u := by
      intro x hx heq
      exact 𝒩.mp                    hTm.2.1 (by simp) (heq ▸ hx)
    have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    have hTcard : (T₀.card : ℝ) ≤ t := by
      exact_mod_cast (hTm.1.le.trans (𝓘          t 1))
    let g (x : V) : ℝ := (z89 F v t u x).card
    let k (x : V) : ℝ := (z73 F v t (insert x {u}) (t - 2)).card
    let a (x : V) : ℝ := (z69 F v t (insert x {u}) (t - 2)).card
    have hcover : (G.card : ℝ) ≤ ∑ x ∈ T₀, g x := by
      dsimp only [G, g]
      exact_mod_cast (z82 ht hfree hT₀)
    have hg : ∀ x ∈ T₀, 0 ≤ g x ∧ g x ≤ (G.card : ℝ) := by
      intro x _
      exact ⟨by dsimp [g]; positivity,
        by dsimp only [g, z89, G]; exact_mod_cast (𝓹                     (s := G) (fun T => x ∈ T))⟩
    have hremove : ∀ x ∈ T₀, g x ≤ k x + (t : ℝ) * Δ := by
      intro x hx
      dsimp only [g, k, Δ]
      exact_mod_cast (z4 (v := v) ht (hcx x hx) hfree)
    have hpairs : ∀ x ∈ T₀, (k x) ^ 2 - ((t : ℝ) * Δ) * k x ≤ a x := by
      intro x hx
      have hsize : (insert x ({u} : Finset V)).card = t - (t - 2) := by
        rw [𝓃                            (by simp [hcx x hx]), 𝕀                    ]
        omega
      simpa only [show t - 2 - 1 = t - 3 by omega] using z17
        (F := F) (v := v) (show 1 ≤ t - 2 by omega) (𝓘          t 2) hsize
    have hlow := z23 T₀ g k a htpos (by positivity)
      (show 0 ≤ (t : ℝ) * Δ by dsimp [Δ]; positivity) hTcard hcover hg
      (fun x _ => by dsimp [a]; positivity) hremove hpairs
    have hpath : (∑ x ∈ T₀, a x) ≤ (((z85 F v t).filter (fun p => u ∈ p.2)).card : ℝ) := by
      dsimp only [a]
      exact_mod_cast (z42 hT₀)
    rw [show 3 * ((t : ℝ) * Δ) * (t : ℝ) * (G.card : ℝ) =
      3 * (t : ℝ) ^ 2 * Δ * G.card by ring] at hlow
    exact hlow.trans hpath
  · have hz := 𝒱.mp                                hG
    simp [hz]

theorem z22 {F : Finset (Finset V)} {v u : V} {t : ℕ}
    (hF : F.IsUniform t) :
    z93 F v {u} (t - 1) =
      ((F.filter (fun E => v ∉ E)).filter (fun E => u ∈ E)).image (fun E => E.erase u) := by
  ext T
  constructor
  · intro hT
    obtain ⟨_, hd, he, hv⟩ := z67.mp hT
    have hu : u ∉ T := fun h => 𝒩.mp                    hd (by simp) h
    refine 𝒪.mpr                ⟨insert u T, ?_, 𝓿                   hu⟩
    rw [𝓶                     ] at he hv
    exact 𝒜.mpr                 ⟨𝒜.mpr                 ⟨he, hv⟩, by simp⟩
  · intro hT
    obtain ⟨E,hE,rfl⟩ := 𝒪.mp                hT
    obtain ⟨hIn,hu⟩ := 𝒜.mp                 hE
    obtain ⟨hEF,hv⟩ := 𝒜.mp                 hIn
    have hEq : ({u} : Finset V) ∪ E.erase u = E := by
      rw [𝓶                     , 𝒶                   hu]
    apply z67.mpr
    refine ⟨by rw [𝓀                        hu, hF E hEF], ?_, hEq.symm ▸ hEF, hEq.symm ▸ hv⟩
    simp

theorem z61 {F : Finset (Finset V)} {v : V} {t : ℕ}
    (hF : F.IsUniform t) :
    let H := F.filter (fun E => v ∉ E)
    let M := z83 F v t
    (∑ E ∈ H, (E.filter (fun u => E.erase u ∉ M)).card) =
      ∑ u ∈ (𝒥           : Finset V), (z90 F v t u).card := by
  dsimp only
  rw [Erdos643DeficitClaim36.z18 _ _ 𝒥          
    (fun E _ => 𝓦                  E)]
  apply 𝓇                rfl
  intro u _
  simp only [z90, z21, z22 hF]

end Erdos643DeficitPaths


namespace Erdos643DeficitPaths

open Finset Filter Erdos643StarLinks Erdos643DeficitLinkDegree Erdos643PathCountUpper
open Erdos643DeficitLocalLower Erdos643DeficitClaim37Algebra
open Erdos643CommonFiller Erdos643ExceptionalBounds

/- A coefficient depending only on the uniformity for the induced-family edge bound. -/
def z80 (K : ℕ → ℕ) : Prop :=
  ∀ t : ℕ, 4 ≤ t → ∀ (n : ℕ) (U : Finset (Fin n)) (G : Finset (Finset (Fin n))),
    G.IsUniform t → ¬ G.HasRepeatedDisjointUnion → (∀ E ∈ G, E ⊆ U) →
      G.card ≤ K t * U.card ^ (t - 1)

private theorem z58 {n t : ℕ} {F : Finset (Finset (Fin n))} {v : Fin n}
    (ht : 4 ≤ t) (hn : 6 * t ≤ n) (i : ℕ) (hi : i ≤ t - 1) :
    (z87 F v t i).card * n ^ (t - 1 - i) ≤ t ^ (2 * t) * (z83 F v t).card := by
  apply z5 ht hn hi
  apply z39 (z74 F v t) (z51 F v t i)
  intro T hT
  simpa only [𝓎               ] using (𝒜.mp                 hT).2

theorem z70 {n t : ℕ} {F : Finset (Finset (Fin n))} {v : Fin n}
    {U : Finset (Fin n)} (ht : 4 ≤ t) (hn : 6 * t ≤ n)
    (hfree : ¬ F.HasRepeatedDisjointUnion)
    (hOutside : ∀ S : Finset (Fin n), S.card = t - 1 →
      ((𝒥.filter           (fun x => x ∉ S ∧ insert x S ∈ F.filter (fun E => v ∉ E))) \ U).card ≤ 1) :
    let m : ℝ := (z83 F v t).card
    ((z85 F v t).card : ℝ) ≤
      (t : ℝ) ^ (4 * t) * (m ^ 2 / (n : ℝ) ^ 2) * ((U.card : ℝ) + 3) := by
  dsimp only
  let m : ℝ := (z83 F v t).card
  let q : ℝ := (z87 F v t (t - 2)).card
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq := z58 (F := F) (v := v) ht hn (t - 2) (by omega)
  rw [show t - 1 - (t - 2) = 1 by omega, pow_one] at hq
  have hq' : q * (n : ℝ) ≤ (t : ℝ) ^ (2 * t) * m := by
    dsimp only [q, m]
    exact_mod_cast hq
  have hqle : q ≤ (t : ℝ) ^ (2 * t) * m / (n : ℝ) := (le_div_iff₀ hnpos).mpr hq'
  have hcount : ((z85 F v t).card : ℝ) ≤ q ^ 2 * ((U.card : ℝ) + 3) := by
    dsimp only [q]
    exact_mod_cast (z45 (v := v) ht hfree hOutside)
  calc
    _ ≤ q ^ 2 * ((U.card : ℝ) + 3) := hcount
    _ ≤ ((t : ℝ) ^ (2 * t) * m / (n : ℝ)) ^ 2 * ((U.card : ℝ) + 3) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by dsimp [q]; positivity) hqle _) (by positivity)
    _ = _ := by
      rw [div_pow, mul_pow, ← pow_mul]
      congr 1
      rw [show 2 * t * 2 = 4 * t by omega]
      ring

theorem z62 {n t : ℕ} {F : Finset (Finset (Fin n))} {v : Fin n}
    (ht : 4 ≤ t) (hn : 6 * t ≤ n) (hfree : ¬ F.HasRepeatedDisjointUnion) :
    (z96 F v t (t - 3) : ℝ) ≤
      ((t - 3 : ℕ) : ℝ) * (t : ℝ) ^ (2 * t) * ((z83 F v t).card : ℝ) /
      (n : ℝ) ^ 2 + (t : ℝ) ^ (t - 3) := by
  have hbound := z63 (F := F) (v := v) (m := (z83 F v t).card)
    (c := t ^ (2 * t)) (show t ≤ n by omega) hfree
    (fun j _ hj => z58 ht hn j hj) (i := t - 3) (by omega)
  rw [show t - 1 - (t - 3) = 2 by omega] at hbound
  have hcast : (z96 F v t (t - 3) : ℝ) * (n : ℝ) ^ 2 ≤
      ((t - 3 : ℕ) : ℝ) * (t : ℝ) ^ (2 * t) * ((z83 F v t).card : ℝ) +
        (t : ℝ) ^ (t - 3) * (n : ℝ) ^ 2 := by exact_mod_cast hbound
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdiv := (le_div_iff₀ (pow_pos hnpos 2)).mpr hcast
  calc
    _ ≤ _ := hdiv
    _ = _ := by field_simp

theorem z75 {K : ℕ → ℕ} (hinduced : z80 K)
    {n t : ℕ} {F : Finset (Finset (Fin n))} {v : Fin n} {U : Finset (Fin n)}
    (ht : 4 ≤ t) (hF : F.IsUniform t) (hfree : ¬ F.HasRepeatedDisjointUnion)
    (hOutside : ∀ S : Finset (Fin n), S.card = t - 1 →
      ((𝒥.filter           (fun x => x ∉ S ∧ insert x S ∈ F.filter (fun E => v ∉ E))) \ U).card ≤ 1)
    (hm : (z83 F v t).card ≤ (F.filter (fun E => v ∉ E)).card)
    (hsmall : 3 * t * (1 + 2 * K t) * U.card ^ (t - 1) ≤ (z83 F v t).card) :
    ((z83 F v t).card : ℝ) / (3 * (t : ℝ)) ≤
      ∑ u ∈ (𝒥           : Finset (Fin n)), ((z90 F v t u).card : ℝ) := by
  let H := F.filter (fun E => v ∉ E)
  let M := z83 F v t
  let I := H.filter (fun E => E ⊆ U)
  have hH : H.IsUniform t := fun E hE => hF E (𝒜.mp                 hE).1
  have hIsub : I ⊆ F := fun E hE => (𝒜.mp                 (𝒜.mp                 hE).1).1
  have hIfree : ¬ I.HasRepeatedDisjointUnion := by
    intro hI
    obtain ⟨A,hA,B,hB,C,hC,D,hD,hRest⟩ := hI
    exact hfree ⟨A,hIsub hA,B,hIsub hB,C,hIsub hC,D,hIsub hD,hRest⟩
  have hI := hinduced t ht n U I (fun E hE => hF E (hIsub hE)) hIfree
    (fun E hE => (𝒜.mp                 hE).2)
  have hOut : ∀ (S : Finset (Fin n)), S.card = t - 1 → ∀ x y : Fin n,
      x ∉ U → y ∉ U → x ∉ S → y ∉ S → insert x S ∈ H → insert y S ∈ H → x = y := by
    intro S hS x y hxU hyU hxS hyS hx hy
    have hcount := hOutside S hS
    let L := (𝒥.filter           (fun x => x ∉ S ∧ insert x S ∈ H)) \ U
    have hxL : x ∈ L := 𝒰.mpr               
      ⟨𝒜.mpr                 ⟨𝒴               _, hxS, hx⟩, hxU⟩
    have hyL : y ∈ L := 𝒰.mpr               
      ⟨𝒜.mpr                 ⟨𝒴               _, hyS, hy⟩, hyU⟩
    exact 𝓷.mp                      hcount hxL hyL
  have hden : (2 * t - 1) * M.card ≤ 2 * t * H.card :=
    (𝒯                    M.card (𝓘          _ _)).trans (𝒸                   _ hm)
  have hmass := Erdos643DeficitClaim36.z9 H M U t (K t)
    (show 3 ≤ t by omega) hH hOut hden hI hsmall
  rw [z61 hF] at hmass
  apply (div_le_iff₀ (show (0 : ℝ) < 3 * (t : ℝ) by exact_mod_cast (show 0 < 3 * t by omega))).mpr
  rw [mul_comm]
  exact_mod_cast hmass

end Erdos643DeficitPaths


namespace Erdos643DeficitPaths

open Finset Filter Erdos643StarLinks Erdos643DeficitLinkDegree Erdos643PathCountUpper
open Erdos643DeficitLocalLower Erdos643DeficitClaim37Algebra Erdos643DeficitFinalAlgebra

/-- The full star-deficit estimate follows from a coarse bound on induced subgraphs. -/
theorem z59 {K : ℕ → ℕ} (hinduced : z80 K) :
    Erdos643DeficitApplication.z49 K := by
  intro t ht
  have htpos : 0 < t := by omega
  have htr : (0 : ℝ) < t := by exact_mod_cast htpos
  let C : ℝ := ((t - 3 : ℕ) : ℝ) * (t : ℝ) ^ (2 * t)
  let B : ℝ := (t : ℝ) ^ (t - 3)
  filter_upwards [eventually_ge_atTop (6 * t), eventually_gt_atTop (600 * t ^ (4 * t + 3)),
    z13 htr C B] with n hn hthreshold herror
  intro F hF hfree v U _
  dsimp only
  intro hmH hU hUcost hOut
  let M := z83 F v t
  let m := (n - 1).choose (t - 1) - (F.filter (fun E => v ∈ E)).card
  have hM : M.card = m := by simpa [M, m] using z84 v hF
  have hUpper := z70 (v := v) ht hn hfree hOut
  change ((z85 F v t).card : ℝ) ≤
    (t : ℝ) ^ (4 * t) * ((M.card : ℝ) ^ 2 / (n : ℝ) ^ 2) * ((U.card : ℝ) + 3) at hUpper
  rw [hM] at hUpper
  change (m : ℝ) ≤ (n : ℝ) * 𝓂        n
  refine z56 htpos (by exact_mod_cast hthreshold) hU ?_
  intro hlarge
  let P := z85 F v t
  refine ⟨(P.card : ℝ), hUpper, ?_⟩
  let d (u : Fin n) : ℝ := (z90 F v t u).card
  let a (u : Fin n) : ℝ := ((P.filter (fun p => u ∈ p.2)).card : ℝ)
  let Δ : ℝ := z96 F v t (t - 3)
  let V : Finset (Fin n) := 𝒥          
  let b : ℕ := 3 * t * (1 + 2 * K t)
  have hb' : 0 < b := by dsimp only [b]; positivity
  have hb : (0 : ℝ) < b := by exact_mod_cast hb'
  have hcostReal : (U.card : ℝ) ^ (t - 1) ≤ (m : ℝ) / (b : ℝ) := hUcost
  have hsmall : b * U.card ^ (t - 1) ≤ M.card := by
    rw [hM]
    have this := (le_div_iff₀ hb).mp hcostReal
    rw [mul_comm] at this
    exact_mod_cast this
  have hmass : (m : ℝ) / (3 * (t : ℝ)) ≤ ∑ u ∈ V, d u := by
    rw [← hM]
    exact z75 hinduced ht hF hfree hOut (hM ▸ hmH) hsmall
  have hdeg : Δ ≤ C * (m : ℝ) / (n : ℝ) ^ 2 + B := by
    have hD := z62 (v := v) ht hn hfree
    change Δ ≤ C * (M.card : ℝ) / (n : ℝ) ^ 2 + B at hD
    simpa only [hM] using hD
  have herr := herror.2 (by positivity : 0 ≤ (m : ℝ)) hlarge.le hdeg hmass
  have hlocal : ∀ u ∈ V, (d u) ^ 2 / (t : ℝ) - 3 * (t : ℝ) ^ 2 * Δ * d u ≤ a u :=
    fun u _ => z66 (v := v) (u := u) ht hfree
  have hmid (p) (hp : p ∈ P) : p.2.card = 2 := by
    change p ∈ z85 F v t at hp
    unfold z85 at hp
    exact (𝒞.mp                       (𝒜.mp                 (𝓙.mp                hp).2).1).2
  have hdouble : (∑ u ∈ V, a u) ≤ 2 * (P.card : ℝ) :=
    (Erdos643DeficitMiddleCounting.z7 P Sigma.snd hmid).le
  have hncard : (V.card : ℝ) ≤ n := by simp [V]
  have hLower := z55 V d a htr herror.1 (show 0 ≤ (m : ℝ) by positivity)
    hncard hmass herr hlocal hdouble
  have hden : 36 * (t : ℝ) ^ 3 * (n : ℝ) ≤ 40 * (t : ℝ) ^ 3 * (n : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      herror.1.le
  have hdenpos : 0 < 36 * (t : ℝ) ^ 3 * (n : ℝ) :=
    mul_pos (mul_pos (by norm_num) (pow_pos htr _)) herror.1
  exact (div_le_div_of_nonneg_left (sq_nonneg (m : ℝ)) hdenpos hden).trans hLower

theorem z53 {K : ℕ → ℕ} (hinduced : z80 K) :
    OMA.R_Erdos643_erdos_643_variants_exact_t_ge_four_R1.H2 :=
  Erdos643DeficitApplication.z25 (z59 hinduced)

end Erdos643DeficitPaths

/- Total z95 for disjoint-union-free tripartite triples. -/

open scoped BigOperators

namespace Erdos643.CrudeBound

abbrev z94 (α : Type*) := Fin 3 → α
abbrev z86 (α : Type*) := Fin 3 × α

variable {α : Type*} [DecidableEq α]

def z81 [Fintype α] (H : Finset (z94 α)) (e : z94 α) : Finset (z86 α) :=
  𝒥.filter           fun p => p.2 ≠ e p.1 ∧ 𝒦               e p.1 p.2 ∈ H

def z88 (H : Finset (z94 α)) (i : Fin 3) (x y : α) : Finset (z94 α) :=
  H.filter fun u => u i = x ∧ 𝒦               u i y ∈ H

def z92 (H : Finset (z94 α)) (e : z94 α) (p q : z86 α) : Prop :=
  p.1 ≠ q.1 ∧ 𝒦               (𝒦               e p.1 p.2) q.1 q.2 ∈ H

def z41 {ι : Type*} (H : Finset (ι → α)) : Prop :=
  ∀ e ∈ H, ∀ f ∈ H, ∀ g ∈ H, ∀ h ∈ H,
    (∀ i, e i ≠ f i) →
    (∀ i, (e i = g i ∧ f i = h i) ∨ (e i = h i ∧ f i = g i)) →
    (e = g ∧ f = h) ∨ (e = h ∧ f = g)

abbrev z60 (H : Finset (z94 α)) : Prop := z41 H

variable [Fintype α]

noncomputable def z95 (H : Finset (z94 α)) (e : z94 α) : ℝ :=
  ∑ p ∈ z81 H e, 1 / ((z88 H p.1 (e p.1) p.2).card : ℝ)

theorem z78 (H : Finset (z94 α)) :
    (∑ e ∈ H, z95 H e) = ∑ p : z86 α, ∑ x : α,
      if x ≠ p.2 ∧ (z88 H p.1 x p.2).Nonempty then (1 : ℝ) else 0 := by
  classical
  simp only [z95, z81, 𝔊                ]
  rw [𝓛              ]
  apply 𝓇                rfl
  intro p _
  rw [← 𝔥                    H (fun e => e p.1)]
  apply 𝓇                rfl
  intro x _
  have hreplace : (∑ e ∈ H.filter (fun e => e p.1 = x),
      if p.2 ≠ e p.1 ∧ 𝒦               e p.1 p.2 ∈ H then
        1 / ((z88 H p.1 (e p.1) p.2).card : ℝ) else 0) =
      ∑ e ∈ H.filter (fun e => e p.1 = x),
        if p.2 ≠ x ∧ 𝒦               e p.1 p.2 ∈ H then
          1 / ((z88 H p.1 x p.2).card : ℝ) else 0 := by
    apply 𝓇                rfl
    intro e he
    rw [(𝒜.mp                 he).2]
  rw [hreplace]
  by_cases hne : x ≠ p.2
  · simp only [ne_eq, hne, Ne.symm hne, not_false_eq_true, true_and]
    rw [← 𝔊                ]
    change (∑ _ ∈ (H.filter (fun e => e p.1 = x)).filter
        (fun e => 𝒦               e p.1 p.2 ∈ H),
      1 / ((z88 H p.1 x p.2).card : ℝ)) = _
    rw [𝔴                   ]
    change (∑ _ ∈ z88 H p.1 x p.2,
      1 / ((z88 H p.1 x p.2).card : ℝ)) = _
    rw [𝔧               , nsmul_eq_mul]
    by_cases hpositive : (z88 H p.1 x p.2).Nonempty
    · have hcard : ((z88 H p.1 x p.2).card : ℝ) ≠ 0 := by
        exact_mod_cast hpositive.card_ne_zero
      simp [hpositive, hcard, div_eq_mul_inv]
    · have hempty : z88 H p.1 x p.2 = ∅ := 𝒱.mp                                hpositive
      simp [hempty]
  · have heq : x = p.2 := not_ne_iff.mp hne
    simp [heq]

theorem z79 (H : Finset (z94 α)) :
    (∑ e ∈ H, z95 H e) ≤ 3 * (𝒬            α : ℝ) ^ 2 := by
  classical
  rw [z78]
  calc
    _ ≤ ∑ _ : z86 α, ∑ _ : α, (1 : ℝ) := by
      refine 𝒳                 fun p _ => 𝒳                 fun x _ => ?_
      split <;> norm_num
    _ = _ := by simp [𝔃                , pow_two, mul_assoc]

theorem z64 (H : Finset (z94 α)) :
    (H.filter fun e => ¬ (z81 H e).Nonempty).card ≤ (𝒬            α) ^ 2 := by
  classical
  have hcap : (H.filter fun e => ¬ (z81 H e).Nonempty).card ≤
      (𝒥           : Finset (α × α)).card := by
    apply 𝒵                            (fun e : z94 α => (e 0, e 1))
    · intro e _
      exact 𝒴               _
    · intro e he f hf heq
      by_contra hne
      have h0 : e 0 = f 0 := congrArg Prod.fst heq
      have h1 : e 1 = f 1 := congrArg Prod.snd heq
      have h2 : f 2 ≠ e 2 := by
        intro h
        apply hne
        funext i
        fin_cases i
        · exact h0
        · exact h1
        · exact h.symm
      have hup : 𝒦               e 2 (f 2) = f := by
        funext i
        fin_cases i
        · simpa using h0
        · simpa using h1
        · simp
      have hfH := (𝒜.mp                 hf).1
      have htag : ((2 : Fin 3), f 2) ∈ z81 H e := by
        simp [z81, h2, hup, hfH]
      exact (𝒜.mp                 he).2 ⟨_, htag⟩
  simpa [𝔃                , pow_two] using hcap

theorem z31 (H : Finset (z94 α))
    (hpoint : ∀ e ∈ H, (z81 H e).Nonempty → 1 ≤ z95 H e) :
    H.card ≤ 4 * (𝒬            α) ^ 2 := by
  classical
  let active := H.filter fun e => (z81 H e).Nonempty
  have hactive : (active.card : ℝ) ≤ 3 * (𝒬            α : ℝ) ^ 2 := calc
    (active.card : ℝ) = ∑ _ ∈ active, (1 : ℝ) := by simp
    _ ≤ ∑ e ∈ active, z95 H e := by
      apply 𝒳                
      intro e he
      exact hpoint e (𝒜.mp                 he).1 (𝒜.mp                 he).2
    _ ≤ ∑ e ∈ H, z95 H e := by
      apply 𝓥                                     (𝓅                    _ _)
      intro e _ _
      exact 𝔉                 fun _ _ => by positivity
    _ ≤ _ := z79 H
  have hactive' : active.card ≤ 3 * (𝒬            α) ^ 2 := by exact_mod_cast hactive
  have hpartition := 𝒹                                      (s := H)
    (fun e => (z81 H e).Nonempty)
  have hinactive := z64 H
  change active.card + (H.filter fun e => ¬ (z81 H e).Nonempty).card = H.card at hpartition
  omega

theorem z2 [AddGroup α] {k C : ℕ}
    (F : Finset (Sum (Fin k) (Fin 3) → α)) (hF : z41 F)
    (hbase : ∀ H : Finset (z94 α), z60 H →
      H.card ≤ C * (𝒬            α) ^ 2) :
    F.card ≤ C * (𝒬            α) ^ (k + 2) := by
  classical
  let shift (e : Sum (Fin k) (Fin 3) → α) (i : Fin k) := e (.inl i) - e (.inr 0)
  let project (e : Sum (Fin k) (Fin 3) → α) : z94 α := fun i => e (.inr i)
  have hfiber (σ : Fin k → α) :
      (F.filter fun e => shift e = σ).card ≤ C * (𝒬            α) ^ 2 := by
    let fiber := F.filter fun e => shift e = σ
    have hcoord {e f : Sum (Fin k) (Fin 3) → α} (he : e ∈ fiber) (hf : f ∈ fiber)
        (i : Fin k) : e (.inl i) = f (.inl i) ↔ project e 0 = project f 0 := by
      have hshift := (𝒜.mp                 he).2.trans (𝒜.mp                 hf).2.symm
      have hi := congrFun hshift i
      change e (.inl i) - project e 0 = f (.inl i) - project f 0 at hi
      constructor
      · intro h
        rw [h] at hi
        simp only [sub_eq_add_neg] at hi
        exact neg_injective (add_left_cancel hi)
      · intro h
        rw [h] at hi
        simp only [sub_eq_add_neg] at hi
        exact add_right_cancel hi
    have hinj : 𝓋         project fiber := by
      intro e he f hf h
      funext i
      rcases i with i | i
      · exact (hcoord he hf i).mpr (congrFun h 0)
      · exact congrFun h i
    have hfree : z60 (fiber.image project) := by
      intro E hE G hG A hA B hB HD HUnion
      obtain ⟨e, he, rfl⟩ := 𝒪.mp                hE
      obtain ⟨g, hg, rfl⟩ := 𝒪.mp                hG
      obtain ⟨a, ha, rfl⟩ := 𝒪.mp                hA
      obtain ⟨b, hb, rfl⟩ := 𝒪.mp                hB
      have hd : ∀ i, e i ≠ g i := by
        intro i
        rcases i with i | i
        · exact fun hi => HD 0 ((hcoord he hg i).mp hi)
        · exact HD i
      have hu : ∀ i, (e i = a i ∧ g i = b i) ∨ (e i = b i ∧ g i = a i) := by
        intro i
        rcases i with i | i
        · rcases HUnion 0 with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact Or.inl ⟨(hcoord he ha i).mpr h₁, (hcoord hg hb i).mpr h₂⟩
          · exact Or.inr ⟨(hcoord he hb i).mpr h₁, (hcoord hg ha i).mpr h₂⟩
        · exact HUnion i
      rcases hF e (𝒜.mp                 he).1 g (𝒜.mp                 hg).1
          a (𝒜.mp                 ha).1 b (𝒜.mp                 hb).1 hd hu with
          ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inl ⟨congrArg project h₁, congrArg project h₂⟩
      · exact Or.inr ⟨congrArg project h₁, congrArg project h₂⟩
    rw [← 𝓖                          hinj]
    exact hbase _ hfree
  have hcount := 𝕓                                 (s := F) (t := 𝒥          )
    (f := shift) (fun _ _ => 𝒴               _)
  calc
    F.card = ∑ σ : Fin k → α, (F.filter fun e => shift e = σ).card := hcount
    _ ≤ ∑ _ : Fin k → α, C * (𝒬            α) ^ 2 := 𝒳                 fun σ _ => hfiber σ
    _ = _ := by simp [pow_add, Nat.mul_left_comm]

theorem z1 [AddGroup α] {k C : ℕ}
    (F : Finset (Fin (k + 3) → α)) (hF : z41 F)
    (hbase : ∀ H : Finset (z94 α), z60 H →
      H.card ≤ C * (𝒬            α) ^ 2) :
    F.card ≤ C * (𝒬            α) ^ (k + 2) := by
  classical
  let coord : Sum (Fin k) (Fin 3) ≃ Fin (k + 3) := finSumFinEquiv
  let rearrange (e : Fin (k + 3) → α) : Sum (Fin k) (Fin 3) → α := e ∘ coord
  have hinj : 𝓺                  rearrange := by
    intro e f heq
    funext i
    simpa [rearrange] using congrFun heq (coord.symm i)
  have hfree : z41 (F.image rearrange) := by
    intro E hE G hG A hA B hB HD HUnion
    obtain ⟨e, he, rfl⟩ := 𝒪.mp                hE
    obtain ⟨g, hg, rfl⟩ := 𝒪.mp                hG
    obtain ⟨a, ha, rfl⟩ := 𝒪.mp                hA
    obtain ⟨b, hb, rfl⟩ := 𝒪.mp                hB
    have hd : ∀ i, e i ≠ g i := by
      intro i
      simpa [rearrange] using HD (coord.symm i)
    have hu : ∀ i, (e i = a i ∧ g i = b i) ∨ (e i = b i ∧ g i = a i) := by
      intro i
      simpa [rearrange] using HUnion (coord.symm i)
    rcases hF e he g hg a ha b hb hd hu with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl ⟨congrArg rearrange h₁, congrArg rearrange h₂⟩
    · exact Or.inr ⟨congrArg rearrange h₁, congrArg rearrange h₂⟩
  rw [← 𝓭                              F hinj]
  exact z2 _ hfree hbase

end Erdos643.CrudeBound

namespace Erdos643.CrudeBound

variable {α : Type*} [DecidableEq α] [Fintype α]

private theorem z29 {P I : Type*} [DecidableEq P] [DecidableEq I]
    (A : Finset P) (tag : P → I) (R : P → P → Prop) (hne : A.Nonempty)
    (hsymm : ∀ ⦃p q⦄, R p q → R q p) (hdiff : ∀ p q, R p q → tag p ≠ tag q)
    (hconcentrated : ∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, R p q → R p r → tag q = tag r) :
    letI : DecidableRel R := Classical.decRel _
    1 ≤ ∑ p ∈ A, 1 / (((A.filter (R p)).card : ℝ) + 1) := by
  classical
  let neighbors (p : P) := A.filter (R p)
  let weight (p : P) : ℝ := 1 / ((neighbors p).card + 1)
  change 1 ≤ ∑ p ∈ A, weight p
  by_cases he : ∃ p ∈ A, ∃ q ∈ A, R p q
  · obtain ⟨p, hp, q, hq, hpq⟩ := he
    let active (i j : I) := A.filter fun x => tag x = i ∧ ∃ y ∈ A, tag y = j ∧ R x y
    let L := active (tag p) (tag q)
    let K := active (tag q) (tag p)
    have hpL : p ∈ L := 𝒜.mpr                 ⟨hp, rfl, q, hq, rfl, hpq⟩
    have hqK : q ∈ K := 𝒜.mpr                 ⟨hq, rfl, p, hp, rfl, hsymm hpq⟩
    have hsub (i j : I) {x : P} (hx : x ∈ active i j) : neighbors x ⊆ active j i := by
      intro y hy
      obtain ⟨hxA, hxi, z, hzA, hzj, hxz⟩ := 𝒜.mp                 hx
      obtain ⟨hyA, hxy⟩ := 𝒜.mp                 hy
      have hyj : tag y = j := (hconcentrated x hxA y hyA z hzA hxy hxz).trans hzj
      exact 𝒜.mpr                 ⟨hyA, hyj, x, hxA, hxi, hsymm hxy⟩
    have hcharge (i j : I) :
        ((active i j).card : ℝ) / ((active j i).card + 1) ≤
          ∑ x ∈ active i j, weight x := by
      calc
        _ = ∑ _x ∈ active i j, 1 / (((active j i).card : ℝ) + 1) := by
          simp [div_eq_mul_inv]
        _ ≤ _ := by
          apply 𝒳                
          intro x hx
          apply one_div_le_one_div_of_le (by positivity)
          gcongr
          exact hsub i j hx
    have hdis : Disjoint L K := by
      refine 𝒩.mpr                    ?_
      intro x hx hy
      exact hdiff p q hpq
        ((𝒜.mp                 hx).2.1.symm.trans (𝒜.mp                 hy).2.1)
    have hcover : L ∪ K ⊆ A :=
      𝔟                   (𝓅                    _ _) (𝓅                    _ _)
    have ha : (1 : ℝ) ≤ L.card := by exact_mod_cast 𝓉.mpr               ⟨p, hpL⟩
    have hb : (1 : ℝ) ≤ K.card := by exact_mod_cast 𝓉.mpr               ⟨q, hqK⟩
    let a : ℝ := L.card
    let b : ℝ := K.card
    have hpos : 0 < (a + 1) * (b + 1) := by positivity
    have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
    have hfrac : 1 ≤ a / (b + 1) + b / (a + 1) := by
      calc
        (1 : ℝ) = ((a + 1) * (b + 1)) / ((a + 1) * (b + 1)) :=
          (div_self (ne_of_gt hpos)).symm
        _ ≤ (a * (a + 1) + b * (b + 1)) / ((a + 1) * (b + 1)) := by
          apply div_le_div_of_nonneg_right _ hpos.le
          nlinarith only [hab, sq_nonneg (a - b)]
        _ = _ := by
          have ha' : (a + 1) ≠ 0 := by positivity
          have hb' : (b + 1) ≠ 0 := by positivity
          field_simp
    calc
      1 ≤ a / (b + 1) + b / (a + 1) := hfrac
      _ ≤ (∑ x ∈ L, weight x) + (∑ x ∈ K, weight x) :=
        add_le_add (hcharge _ _) (hcharge _ _)
      _ = ∑ x ∈ L ∪ K, weight x := (𝔡                hdis).symm
      _ ≤ _ := 𝓥                                     hcover fun _ _ _ => by
        dsimp [weight]
        positivity
  · obtain ⟨p, hp⟩ := hne
    have hempty : neighbors p = ∅ := by
      apply 𝔶.mpr                                
      intro q hq
      obtain ⟨hqA, hpq⟩ := 𝒜.mp                 hq
      exact he ⟨p, hp, q, hqA, hpq⟩
    calc
      1 = weight p := by simp [weight, hempty]
      _ ≤ _ := 𝔪                    (f := weight) (fun _ _ => by
        dsimp [weight]
        positivity) hp

private theorem z47 {H : Finset (z94 α)} {e : z94 α}
    {p : z86 α} :
    p ∈ z81 H e ↔ p.2 ≠ e p.1 ∧ 𝒦               e p.1 p.2 ∈ H := by
  simp [z81]

omit [DecidableEq α] [Fintype α] in
private theorem z77 {H : Finset (z94 α)} {e : z94 α}
    {p q : z86 α} (h : z92 H e p q) : z92 H e q p := by
  obtain ⟨hne, hmem⟩ := h
  exact ⟨hne.symm, 𝓜                    hne _ _ _ ▸ hmem⟩

private theorem z40 {H : Finset (z94 α)} {e : z94 α}
    (hfree : z60 H) {p q r : z86 α}
    (hp : p ∈ z81 H e) (hq : q ∈ z81 H e) (hr : r ∈ z81 H e)
    (hpq : z92 H e p q) (hpr : z92 H e p r) : q.1 = r.1 := by
  obtain ⟨hpVal, _⟩ := z47.mp hp
  obtain ⟨hqVal, hqH⟩ := z47.mp hq
  obtain ⟨hrVal, hrH⟩ := z47.mp hr
  obtain ⟨hpq, hpqH⟩ := hpq
  obtain ⟨hpr, hprH⟩ := hpr
  by_contra hqr
  have hrq : r.1 ≠ q.1 := fun h => hqr h.symm
  let qe := 𝒦               e q.1 q.2
  let re := 𝒦               e r.1 r.2
  let pqe := 𝒦               (𝒦               e p.1 p.2) q.1 q.2
  let pre := 𝒦               (𝒦               e p.1 p.2) r.1 r.2
  have hcases (i : Fin 3) : i = p.1 ∨ i = q.1 ∨ i = r.1 := by omega
  have hdiag : ∀ i, qe i ≠ pre i := by
    intro i
    rcases hcases i with rfl | rfl | rfl
    · simpa [qe, pre, 𝒢                     hpq, 𝒢                     hpr] using hpVal.symm
    · simpa [qe, pre, 𝒢                     hqr, 𝒢                     hpq.symm] using hqVal
    · simpa [qe, pre, 𝒢                     hrq] using hrVal.symm
  have hswap : ∀ i, (qe i = pqe i ∧ pre i = re i) ∨ (qe i = re i ∧ pre i = pqe i) := by
    intro i
    rcases hcases i with rfl | rfl | rfl
    · exact Or.inr (by simp [qe, re, pre, pqe, 𝒢                     hpq,
        𝒢                     hpr])
    · exact Or.inl (by simp [qe, re, pre, pqe, 𝒢                     hqr,
        𝒢                     hpq.symm])
    · exact Or.inl (by simp [qe, re, pre, pqe, 𝒢                     hrq,
        𝒢                     hpr.symm])
  rcases hfree qe hqH pre hprH pqe hpqH re hrH hdiag hswap with ⟨heq, _⟩ | ⟨heq, _⟩
  · exact hpVal.symm (by simpa [qe, pqe, 𝒢                     hpq] using congrFun heq p.1)
  · exact hqVal (by simpa [qe, re, 𝒢                     hqr] using congrFun heq q.1)

private theorem z28 {H : Finset (z94 α)} {e u : z94 α}
    (hfree : z60 H) (he : e ∈ H) {p : z86 α}
    (hp : p ∈ z81 H e)
    (hu : u ∈ z88 H p.1 (e p.1) p.2) {j k : Fin 3}
    (hj : u j ≠ e j) (hk : u k ≠ e k) : j = k := by
  obtain ⟨hpVal, hpH⟩ := z47.mp hp
  obtain ⟨huH, hui, hpuH⟩ := 𝒜.mp                 hu
  change u p.1 = e p.1 at hui
  by_contra hjk
  have hjp : j ≠ p.1 := fun h => hj (h ▸ hui)
  have hkp : k ≠ p.1 := fun h => hk (h ▸ hui)
  let pe := 𝒦               e p.1 p.2
  let pu := 𝒦               u p.1 p.2
  have hcases (i : Fin 3) : i = p.1 ∨ i = j ∨ i = k := by omega
  have hdiag : ∀ i, e i ≠ pu i := by
    intro i
    rcases hcases i with rfl | rfl | rfl
    · simpa [pu] using hpVal.symm
    · simpa [pu, 𝒢                     hjp] using hj.symm
    · simpa [pu, 𝒢                     hkp] using hk.symm
  have hswap : ∀ i, (e i = u i ∧ pu i = pe i) ∨ (e i = pe i ∧ pu i = u i) := by
    intro i
    by_cases hi : i = p.1
    · subst i
      exact Or.inl (by simpa [pu, pe] using hui.symm)
    · exact Or.inr (by simp [pu, pe, 𝒢                     hi])
  rcases hfree e he pu hpuH u huH pe hpH hdiag hswap with ⟨heq, _⟩ | ⟨heq, _⟩
  · exact hj.symm (congrFun heq j)
  · exact hpVal.symm (by simpa [pe] using congrFun heq p.1)

/-- A common link contains the root triple and one triple for each local neighbor. -/
theorem z20 {H : Finset (z94 α)} {e : z94 α}
    (hfree : z60 H) (he : e ∈ H) {p : z86 α}
    (hp : p ∈ z81 H e) :
    letI : DecidableRel (z92 H e) := Classical.decRel _
    (z88 H p.1 (e p.1) p.2).card =
      ((z81 H e).filter (z92 H e p)).card + 1 := by
  classical
  let N := (z81 H e).filter (z92 H e p)
  let extend (q : z86 α) := 𝒦               e q.1 q.2
  change (z88 H p.1 (e p.1) p.2).card = N.card + 1
  have hnot : e ∉ N.image extend := by
    intro hem
    obtain ⟨q, hq, heq⟩ := 𝒪.mp                hem
    have hqVal := (z47.mp (𝒜.mp                 hq).1).1
    exact hqVal (by simpa [extend] using congrFun heq q.1)
  have hinj : 𝓋         extend N := by
    intro q hq r hr heq
    have hqVal := (z47.mp (𝒜.mp                 hq).1).1
    have hcoord : q.1 = r.1 := by
      by_contra hn
      exact hqVal (by simpa [extend, 𝒢                     hn] using congrFun heq q.1)
    exact Prod.ext hcoord (by simpa [extend, hcoord] using congrFun heq q.1)
  have hlink : z88 H p.1 (e p.1) p.2 = insert e (N.image extend) := by
    ext u
    constructor
    · intro hu
      by_cases hue : u = e
      · simp [hue]
      have huH := (𝒜.mp                 hu).1
      have hup := (𝒜.mp                 hu).2
      have hex : ∃ j, u j ≠ e j := by
        by_contra! hEq
        exact hue (funext hEq)
      obtain ⟨j, hj⟩ := hex
      let q : z86 α := (j, u j)
      have hcoord : p.1 ≠ q.1 := by
        change p.1 ≠ j
        intro h
        exact hj (by simpa [h] using hup.1)
      have hrepresent : extend q = u := by
        funext k
        by_cases hk : k = j
        · simp [extend, q, hk]
        · change 𝒦               e j (u j) k = u k
          rw [𝒢                     hk]
          by_contra hbad
          exact hk (z28 hfree he hp hu (Ne.symm hbad) hj)
      have hq : q ∈ z81 H e := by
        refine z47.mpr ⟨hj, ?_⟩
        change extend q ∈ H
        rw [hrepresent]
        exact huH
      have hAdj : z92 H e p q := by
        refine ⟨hcoord, ?_⟩
        rw [𝓜                    hcoord]
        change 𝒦               (extend q) p.1 p.2 ∈ H
        rw [hrepresent]
        exact hup.2
      exact 𝓈                        <|
        𝒪.mpr                ⟨q, 𝒜.mpr                 ⟨hq, hAdj⟩, hrepresent⟩
    · intro hu
      rcases 𝓍.mp                 hu with rfl | himage
      · exact 𝒜.mpr                 ⟨he, rfl, (z47.mp hp).2⟩
      obtain ⟨q, hq, rfl⟩ := 𝒪.mp                himage
      obtain ⟨hqA, hqAdj⟩ := 𝒜.mp                 hq
      refine 𝒜.mpr                
        ⟨(z47.mp hqA).2, 𝒢                     hqAdj.1 _ _, ?_⟩
      change 𝒦               (𝒦               e q.1 q.2) p.1 p.2 ∈ H
      rw [← 𝓜                    hqAdj.1]
      exact hqAdj.2
  rw [hlink, 𝓃                            hnot, 𝓖                          hinj]

/-- Each triple admitting a one-coordinate alternative contributes at least one. -/
theorem z16 {H : Finset (z94 α)} {e : z94 α}
    (hfree : z60 H) (he : e ∈ H) (hA : (z81 H e).Nonempty) :
    1 ≤ z95 H e := by
  classical
  have hbound := z29 (z81 H e) Prod.fst (z92 H e) hA
    (by intro _ _ h; exact z77 h) (fun _ _ h => h.1)
    (fun _ hp _ hq _ hr hpq hpr => z40 hfree hp hq hr hpq hpr)
  refine hbound.trans_eq ?_
  unfold z95
  apply 𝓇                rfl
  intro p hp
  rw [z20 hfree he hp, Nat.cast_add, Nat.cast_one]

end Erdos643.CrudeBound

/- Averaging over colorings finds a large multipartite subfamily. -/

namespace Erdos643Rainbow

open Finset
open scoped BigOperators Classical

/-- Some coloring with `r` colors is injective on at least a fraction
`1 / r^r` of the edges of an `r`-uniform family. -/
theorem z32 {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 0 < r) {H : Finset (Finset V)} (hH : H.IsUniform r) :
    ∃ c : V → Fin r, H.card ≤ (H.filter fun (E : Finset V) => 𝓋         c (↑E : Set V)).card * r ^ r := by
  by_cases hHne : H.Nonempty
  · let n := 𝒬            V
    let X : Finset (V → Fin r) := 𝒥          
    let count (c : V → Fin r) := (H.filter fun (E : Finset V) => 𝓋         c (↑E : Set V)).card
    have hrn : r ≤ n := by
      obtain ⟨E, hE⟩ := hHne
      rw [← hH E hE]
      exact 𝔁                   _
    have rainbow_count (E : Finset V) (hE : E ∈ H) :
        r ^ (n - r) ≤ (X.filter fun c => 𝓋         c (↑E : Set V)).card := by
      let encode : E ≃ Fin r := 𝔵                       (hH E hE)
      let Outside := {x : V // x ∉ E}
      let paint (f : Outside → Fin r) (x : V) : Fin r :=
        if hx : x ∈ E then encode ⟨x, hx⟩ else f ⟨x, hx⟩
      have hOutside : 𝒬            Outside = n - r := by
        change 𝒬            {x : V // ¬ x ∈ E} = 𝒬            V - r
        rw [𝔜                         , ← hH E hE, 𝓧               ]
      have hcard : (𝒥           : Finset (Outside → Fin r)).card = r ^ (n - r) := by
        rw [𝔏               , 𝔈               , 𝓎               , hOutside]
      rw [← hcard]
      apply 𝒵                            paint
      · intro f _
        apply 𝒜.mpr                
        refine ⟨𝒴               _, ?_⟩
        intro x hx y hy heq
        change x ∈ E at hx
        change y ∈ E at hy
        have henc : encode ⟨x, hx⟩ = encode ⟨y, hy⟩ := by
          simpa only [paint, dif_pos hx, dif_pos hy] using heq
        exact congrArg Subtype.val (encode.injective henc)
      · intro f _ g _ hfg
        funext x
        simpa only [paint, dif_neg x.property] using congrFun hfg (x : V)
    have hsum : H.card * r ^ (n - r) ≤ ∑ c ∈ X, count c := by
      calc
        H.card * r ^ (n - r) = ∑ _E ∈ H, r ^ (n - r) := by simp
        _ ≤ ∑ E ∈ H, (X.filter fun c => 𝓋         c (↑E : Set V)).card :=
          𝒳                 rainbow_count
        _ = ∑ c ∈ X, count c := by
          simp_rw [count, 𝓔                 ]
          exact 𝓛              
    have hX : X.card = r ^ r * r ^ (n - r) := by
      dsimp [X]
      rw [𝔈               , 𝓎               , ← pow_add, Nat.add_sub_cancel' hrn]
    by_contra! h
    have hXne : X.Nonempty := ⟨fun _ => ⟨0, hr⟩, 𝒴               _⟩
    have hlt : (∑ c ∈ X, count c * r ^ r) < ∑ _c ∈ X, H.card :=
      𝔤                             hXne fun c _ => h c
    rw [← 𝔣             , 𝓢                    (fun _ _ => rfl)] at hlt
    have hlow : X.card * H.card ≤ (∑ c ∈ X, count c) * r ^ r := by
      calc
        X.card * H.card = (H.card * r ^ (n - r)) * r ^ r := by rw [hX]; ac_rfl
        _ ≤ _ := 𝒯                    _ hsum
    exact (not_lt_of_ge hlow) hlt
  · exact ⟨fun _ => ⟨0, hr⟩, by simp [𝒱.mp                                hHne]⟩

end Erdos643Rainbow

/- Encoding each rainbow edge by its unique vertex of each color. -/

namespace Erdos643RainbowTuples

open Erdos643.CrudeBound

/-- On a rainbow edge of size `r`, each of the `r` colors occurs exactly once. -/
noncomputable def z65 {V : Type*} [DecidableEq V] {r : ℕ}
    (c : V → Fin r) (E : Finset V) (hEc : E.card = r) (hEr : 𝓋         c (E : Set V)) :
    E ≃ Fin r :=
  Equiv.ofBijective (fun x : E => c x)
    ((𝔞                                        _).2
      ⟨fun x y h => Subtype.ext (hEr x.property y.property h),
        by rw [𝓧               , hEc, 𝓎               ]⟩)

/-- The tuple encoding preserves the number of edges and the absence of
repeated disjoint unions. The coordinates may be relabeled by an embedding. -/
theorem z10 {V W : Type*} [DecidableEq V] [DecidableEq W]
    {r : ℕ} (hr : 0 < r) (c : V → Fin r) (emb : V ↪ W) {H : Finset (Finset V)}
    (hH : H.IsUniform r) (hrainbow : ∀ E ∈ H, 𝓋         c (E : Set V))
    (hfree : ¬ H.HasRepeatedDisjointUnion) :
    ∃ F : Finset (Fin r → W), F.card = H.card ∧ z41 F := by
  let colors (E : H) := z65 c E.1 (hH E.1 E.2) (hrainbow E.1 E.2)
  let atColor (E : H) (i : Fin r) : V := ((colors E).symm i).1
  let tuple (E : H) (i : Fin r) : W := emb (atColor E i)
  have hmem (E : H) (x : V) : x ∈ E.1 ↔ atColor E (c x) = x := by
    constructor
    · intro hx
      exact congrArg Subtype.val ((colors E).symm_apply_apply ⟨x, hx⟩)
    · intro he
      rw [← he]
      exact ((colors E).symm (c x)).property
  have hinj : 𝓺                  tuple := by
    intro E D h
    apply Subtype.ext
    ext x
    simp only [hmem]
    rw [emb.injective (congrFun h (c x))]
  let F := H.attach.image tuple
  refine ⟨F, by rw [𝓭                              _ hinj, 𝔅                 ], ?_⟩
  intro a ha b hb d hd e he hab hmatch
  obtain ⟨A, _, rfl⟩ := 𝒪.mp                ha
  obtain ⟨B, _, rfl⟩ := 𝒪.mp                hb
  obtain ⟨D, _, rfl⟩ := 𝒪.mp                hd
  obtain ⟨E, _, rfl⟩ := 𝒪.mp                he
  have matching (i : Fin r) :
      (atColor A i = atColor D i ∧ atColor B i = atColor E i) ∨
      (atColor A i = atColor E i ∧ atColor B i = atColor D i) := by
    rcases hmatch i with h | h
    · exact Or.inl ⟨emb.injective h.1, emb.injective h.2⟩
    · exact Or.inr ⟨emb.injective h.1, emb.injective h.2⟩
  have hab' (i : Fin r) : atColor A i ≠ atColor B i :=
    fun heq => hab i (congrArg (fun x => emb x) heq)
  have hde' (i : Fin r) : atColor D i ≠ atColor E i := by
    intro heq
    rcases matching i with h | h
    · exact hab' i (h.1.trans (heq.trans h.2.symm))
    · exact hab' i (h.1.trans (heq.symm.trans h.2.symm))
  have disjoint_of_coordinate_ne {I J : H} (hne : ∀ i, atColor I i ≠ atColor J i) :
      Disjoint I.1 J.1 := by
    apply 𝒩.mpr                   
    intro x hxI hxJ
    exact hne (c x) (((hmem I x).mp hxI).trans ((hmem J x).mp hxJ).symm)
  have habDis := disjoint_of_coordinate_ne hab'
  have hdeDis := disjoint_of_coordinate_ne hde'
  have hunion : A.1 ∪ B.1 = D.1 ∪ E.1 := by
    ext x
    simp only [𝒻               , hmem]
    rcases matching (c x) with h | h
    · rw [h.1, h.2]
    · rw [h.1, h.2, or_comm]
  have disjoint_ne {I J : H} (hdis : Disjoint I.1 J.1) : I.1 ≠ J.1 := by
    intro heq
    have hx := ((colors I).symm (⟨0, hr⟩ : Fin r)).property
    exact 𝒩.mp                    hdis hx (heq ▸ hx)
  have hcancel {I J K L : H} (heq : I.1 = K.1) (hIJ : Disjoint I.1 J.1)
      (hKL : Disjoint K.1 L.1) (hu : I.1 ∪ J.1 = K.1 ∪ L.1) :
      tuple I = tuple K ∧ tuple J = tuple L := by
    rw [← heq] at hu hKL
    have hdiff := congrArg (fun S : Finset V => S \ I.1) hu
    rw [𝓫                              hIJ, 𝓫                              hKL] at hdiff
    exact ⟨congrArg tuple (Subtype.ext heq), congrArg tuple (Subtype.ext hdiff)⟩
  by_contra hn
  have hswapRight : A.1 ∪ B.1 = E.1 ∪ D.1 := hunion.trans (𝓌                 _ _)
  have hswapLeft : B.1 ∪ A.1 = D.1 ∪ E.1 := (𝓌                 _ _).trans hunion
  have hswapBoth : B.1 ∪ A.1 = E.1 ∪ D.1 := (𝓌                 _ _).trans hswapRight
  exact hfree ⟨_, A.2, _, B.2, _, D.2, _, E.2, habDis, hdeDis, hunion,
    disjoint_ne habDis, disjoint_ne hdeDis,
    fun h => hn (Or.inl (hcancel h habDis hdeDis hunion)),
    fun h => hn (Or.inr (hcancel h habDis hdeDis.symm hswapRight)),
    fun h => hn (Or.inr (hcancel h habDis.symm hdeDis hswapLeft).symm),
    fun h => hn (Or.inl (hcancel h habDis.symm hdeDis.symm hswapBoth).symm)⟩

end Erdos643RainbowTuples

/- Transfer the ambient hypergraph bound to an arbitrary finite vertex set. -/

universe u

namespace Erdos643DeficitInducedBound

/-- Restrict the ambient vertex type to `U` before applying the bound. -/
theorem z12 {K : ℕ → ℕ}
    (hambient : ∀ (α : Type u) [Fintype α] [DecidableEq α],
      ∀ t : ℕ, 4 ≤ t → ∀ H : Finset (Finset α),
        H.IsUniform t → ¬ H.HasRepeatedDisjointUnion →
          H.card ≤ K t * 𝒬            α ^ (t - 1))
    {V : Type u} [DecidableEq V] {t : ℕ} (ht : 4 ≤ t)
    {U : Finset V} {G : Finset (Finset V)} (hunif : G.IsUniform t)
    (hfree : ¬ G.HasRepeatedDisjointUnion) (hU : ∀ E ∈ G, E ⊆ U) :
    G.card ≤ K t * U.card ^ (t - 1) := by
  let inclusion : U ↪ V := Function.Embedding.subtype _
  let restrictEdge (E : Finset V) : Finset U := E.subtype (· ∈ U)
  let restricted := G.image restrictEdge
  have hmap (E : Finset V) (hE : E ∈ G) : (restrictEdge E).map inclusion = E :=
    𝔨                         (fun _ hx => hU E hE hx)
  have hmem (A : Finset U) (hA : A ∈ restricted) : A.map inclusion ∈ G := by
    obtain ⟨E, hE, rfl⟩ := 𝒪.mp                hA
    simpa only [hmap E hE] using hE
  have hcard : restricted.card = G.card := by
    apply 𝓖                         
    intro E hE F hF heq
    exact (hmap E hE).symm.trans ((congrArg (𝔖          inclusion) heq).trans (hmap F hF))
  have hunif' : restricted.IsUniform t := by
    intro A hA
    simpa only [𝕊              ] using hunif _ (hmem A hA)
  have hfree' : ¬ restricted.HasRepeatedDisjointUnion := by
    rintro ⟨A, hA, B, hB, C, hC, D, hD, hAB, hCD, hEq, hnAB, hnCD, hnAC, hnAD, hnBC, hnBD⟩
    have hEq' : A.map inclusion ∪ B.map inclusion = C.map inclusion ∪ D.map inclusion := by
      simpa only [𝔭               ] using congrArg (𝔖          inclusion) hEq
    have hinj := 𝔮                    inclusion
    exact hfree ⟨_, hmem A hA, _, hmem B hB, _, hmem C hC, _, hmem D hD,
      (𝔀                   inclusion).mpr hAB, (𝔀                   inclusion).mpr hCD,
      hEq', hinj.ne hnAB, hinj.ne hnCD, hinj.ne hnAC, hinj.ne hnAD, hinj.ne hnBC, hinj.ne hnBD⟩
  simpa only [hcard, 𝓧               ] using hambient U t ht restricted hunif' hfree'

end Erdos643DeficitInducedBound

/- A crude ambient bound on uniform disjoint-union-free families. -/

namespace Erdos643CrudeAmbient

open Erdos643.CrudeBound

theorem z72 (V : Type*) [Fintype V] [DecidableEq V]
    (t : ℕ) (ht : 4 ≤ t) (H : Finset (Finset V))
    (hH : H.IsUniform t) (hfree : ¬ H.HasRepeatedDisjointUnion) :
    H.card ≤ (4 * t ^ t) * 𝒬            V ^ (t - 1) := by
  classical
  by_cases hne : H.Nonempty
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 3 := ⟨t - 3, by omega⟩
    let n := 𝒬            V
    have hn : n ≠ 0 := by
      obtain ⟨E, hE⟩ := hne
      have hle := 𝔁                   E
      rw [hH E hE] at hle
      change k + 3 ≤ n at hle
      omega
    let _ : NeZero n := ⟨hn⟩
    let emb : V ↪ ZMod n := (𝔛                     (ZMod.card n).symm).toEmbedding
    obtain ⟨c, hcount⟩ := Erdos643Rainbow.z32 (by omega : 0 < k + 3) hH
    let G := H.filter fun (E : Finset V) => 𝓋         c (E : Set V)
    have hG : G.IsUniform (k + 3) := fun E hE => hH E (𝒜.mp                 hE).1
    have hrainbow : ∀ E ∈ G, 𝓋         c (E : Set V) := fun _ hE => (𝒜.mp                 hE).2
    have hGfree : ¬ G.HasRepeatedDisjointUnion := by
      rintro ⟨A, hA, B, hB, C, hC, D, hD, hrest⟩
      exact hfree ⟨A, (𝒜.mp                 hA).1, B, (𝒜.mp                 hB).1,
        C, (𝒜.mp                 hC).1, D, (𝒜.mp                 hD).1, hrest⟩
    obtain ⟨F, hcard, hF⟩ := Erdos643RainbowTuples.z10
      (by omega : 0 < k + 3) c emb hG hrainbow hGfree
    have hbound : F.card ≤ 4 * n ^ (k + 2) := by
      have htup := z1 (C := 4) F hF fun L hL =>
        z31 L fun _ he hA => z16 hL he hA
      rwa [ZMod.card] at htup
    calc
      H.card ≤ G.card * (k + 3) ^ (k + 3) := hcount
      _ = F.card * (k + 3) ^ (k + 3) := by rw [hcard]
      _ ≤ (4 * n ^ (k + 2)) * (k + 3) ^ (k + 3) := 𝒯                    _ hbound
      _ = _ := by change _ = (4 * (k + 3) ^ (k + 3)) * n ^ (k + 2); ac_rfl
  · simp [𝒱.mp                                hne]

end Erdos643CrudeAmbient

theorem OMA.solution : OMA.R_Erdos643_erdos_643_variants_exact_t_ge_four_R1.H2 := by
  apply Erdos643DeficitPaths.z53 (K := fun t => 4 * t ^ t)
  intro t ht _n _U _G hunif hfree hU
  exact Erdos643DeficitInducedBound.z12
    Erdos643CrudeAmbient.z72 ht hunif hfree hU
