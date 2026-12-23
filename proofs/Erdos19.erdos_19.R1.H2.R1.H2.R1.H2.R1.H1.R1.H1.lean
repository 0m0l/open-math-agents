import OMAReductions.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Analysis.Matrix.Spectrum
open Finset renaming mem_filter → 𝒜,mem_of_mem_erase → 𝒞,mem_univ → 𝒢,mem_inter → 𝒥,univ → 𝒦,mem_erase → 𝒩,card_le_card → 𝒪,mem_singleton → 𝒬,mem_insert → 𝒯,card_erase_of_mem → 𝒰,sum_le_sum → 𝒱,sum_congr → 𝒲,mem_image → 𝒳,card_pos → 𝒴,card_pair → 𝒵,mem_sdiff → 𝒶,disjoint_left → 𝒷,add_sum_erase → 𝒸,mem_biUnion → 𝒹,sum_add_distrib → 𝒻,card_sdiff_of_subset → 𝒽,mul_sum → 𝒾,exists_max_image → 𝒿,disjoint_iff_inter_eq_empty → 𝓀,card_biUnion → 𝓁,subset_univ → 𝓃,card_filter_add_card_filter_not → 𝓅,mem_product → 𝓇,card_univ → 𝓊,sum_nonneg → 𝓋,sum_const → 𝓍,sum_ite_eq' → 𝓎,not_nonempty_iff_eq_empty → 𝓏,mem_coe → 𝓑,card_insert_of_notMem → 𝓒,not_disjoint_iff_nonempty_inter → 𝓓,sum_subset → 𝓗,card_eq_one → 𝓚,sum_ite_eq → 𝓛,sum_apply → 𝓠,card_biUnion_le → 𝓦,card → 𝓧,sum_mul → 𝓨,sum_eq_zero_iff_of_nonneg → 𝓬,card_image_of_injective → 𝓮,sum_comm → 𝓯,nonempty_iff_ne_empty → 𝓰,card_le_card_of_injOn → 𝓱,card_erase_add_one → 𝓴,exists_min_image → 𝓶,sum_sub_distrib → 𝓸,sum_eq_single → 𝓹,single_le_sum → 𝓺,filter_subset → 𝓻,card_product → 𝓽,card_le_univ → 𝓾,card_eq_zero → 𝓿,sum_eq_zero → 𝔀,card_empty → 𝔂,sum_boole → 𝔄,card_bij → 𝔅,univ_inter → 𝔡,union_subset → 𝔢,sum_union → 𝔣,sum_singleton → 𝔤,sum_pos' → 𝔥,sum_pair → 𝔦,sum_le_sum_of_subset_of_nonneg → 𝔧,sum_empty → 𝔨,sum_div → 𝔩,sum_const_zero → 𝔪,sum_coe_sort → 𝔫,sdiff_empty → 𝔬,mem_union_right → 𝔭,mem_union_left → 𝔮,mem_union → 𝔯,mem_attach → 𝔰,insert_erase → 𝔱,image_subset_iff → 𝔲,filter_mem_eq_inter → 𝔳,eq_of_subset_of_card_le → 𝔴,empty_subset → 𝔵,disjoint_filter → 𝔶,card_union_le → 𝔷,card_image_of_injOn → 𝔸
open Fintype renaming card_fin → 𝓈,card_coe → 𝓉,sum_sigma → 𝓖,card → 𝓢,card_sigma → 𝓼,equivFin → 𝔁,linearIndependent_iff → 𝔑,exists_pair_of_one_lt_card → 𝔒,equivFinOfCardEq → 𝔓,card_sum → 𝔔,card_le_one_iff_subsingleton → 𝔖
open Function renaming Injective → 𝓆
open Matrix renaming mulVec_smul → 𝓔,trace → 𝓥,mulVec → 𝓩,conjTranspose_apply → 𝓳,mul_assoc → 𝔃,diag → 𝔉,trace_mul_cycle → 𝔗,trace_diagonal → 𝔘,one_mul → 𝔙,mul_one → 𝔚,mul_apply → 𝔛,mulVec_sum → 𝔜,diagonal_mul_diagonal → 𝔞,diagonal → 𝔟
open Nat renaming mul_le_mul_left → 𝓌,not_lt_zero → 𝓐,mul_le_mul → 𝓘,le_of_mul_le_mul_right → 𝓜,card_eq_fintype_card → 𝓣,sub_le_sub_right → 𝓫,zero_le → 𝓲,cast_nonneg → 𝔇,mul_comm → 𝔊,add_comm → 𝔍,mul_pos → 𝔎,add_mul → 𝔏,card → 𝔐
open Real renaming sqrt → 𝓂,sq_sqrt → 𝓭,sqrt_pos → 𝓷,sqrt_sq → 𝔹,sqrt_mul → 𝔾,sqrt_le_sqrt → 𝕀,mul_self_sqrt → 𝕁
open Set renaming ncard_image_of_injective → 𝓙,ncard_coe_finset → 𝓪,ncard_univ → 𝓵,univ → 𝔈


/-! Reuses the merged proof in proofs/Erdos19.erdos_19.R1.H2.R1.H2.lean,
   commit 3b00d33f1d5fcf513a4004e2cab734e7098aa6e6, and the critical-subfamily lemma
   of reductions/Erdos19.erdos_19.R1.lean. Both sources are licensed under Apache-2.0. -/

namespace E19ThreeStarCutoff

open Finset
open scoped Classical

def Star {n : ℕ} (K : Finset (Finset (Fin n))) (T : Finset (Fin n)) (p : Fin n) :
    Finset (Finset (Fin n)) :=
  (K.erase T).filter (fun A => p ∈ A)

private lemma star_erase_subset_compl {n : ℕ} {K : Finset (Finset (Fin n))} {T A : Finset (Fin n)}
    (hT : T ∈ K) (hlin : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ 1)
    {p : Fin n} (hpT : p ∈ T) (hA : A ∈ Star K T p) :
    A.erase p ⊆ 𝒦           \ T := by
  obtain ⟨hAe, hpA⟩ := 𝒜.mp                 hA
  obtain ⟨hAT, hAK⟩ := 𝒩.mp                hAe
  intro q hq
  obtain ⟨hqp, hqA⟩ := 𝒩.mp                hq
  refine 𝒶.mpr                ⟨𝒢               q, ?_⟩
  intro hqT
  have hsub : ({p, q} : Finset (Fin n)) ⊆ T ∩ A := by
    intro z hz
    simp only [𝒯                , 𝒬                   ] at hz
    rcases hz with rfl | rfl
    · exact 𝒥.mpr                ⟨hpT, hpA⟩
    · exact 𝒥.mpr                ⟨hqT, hqA⟩
  have h2 : 2 ≤ (T ∩ A).card := by
    have hpair : ({p, q} : Finset (Fin n)).card = 2 := 𝒵                (Ne.symm hqp)
    exact hpair ▸ 𝒪                   hsub
  have := hlin T hT A hAK hAT.symm
  omega

private lemma star_sum_budget {n r : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hT : T ∈ K) (hTcard : T.card = r)
    (hlin : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ 1)
    {p : Fin n} (hpT : p ∈ T) :
    ∑ A ∈ Star K T p, (A.card - 1) ≤ n - r := by
  have hpw : ((Star K T p : Set (Finset (Fin n)))).PairwiseDisjoint (fun A => A.erase p) := by
    intro A hA B hB hAB
    have hAK : A ∈ K := 𝒞                       (𝒜.mp                 hA).1
    have hBK : B ∈ K := 𝒞                       (𝒜.mp                 hB).1
    have hpA : p ∈ A := (𝒜.mp                 hA).2
    have hpB : p ∈ B := (𝒜.mp                 hB).2
    change Disjoint (A.erase p) (B.erase p)
    rw [𝒷                   ]
    intro q hqA hqB
    obtain ⟨hqp, hqA'⟩ := 𝒩.mp                hqA
    obtain ⟨_, hqB'⟩ := 𝒩.mp                hqB
    have hsub : ({p, q} : Finset (Fin n)) ⊆ A ∩ B := by
      intro z hz
      simp only [𝒯                , 𝒬                   ] at hz
      rcases hz with rfl | rfl
      · exact 𝒥.mpr                ⟨hpA, hpB⟩
      · exact 𝒥.mpr                ⟨hqA', hqB'⟩
    have h2 : 2 ≤ (A ∩ B).card := by
      have hpair : ({p, q} : Finset (Fin n)).card = 2 := 𝒵                (Ne.symm hqp)
      exact hpair ▸ 𝒪                   hsub
    have := hlin A hAK B hBK hAB
    omega
  have hsub : (Star K T p).biUnion (fun A => A.erase p) ⊆ 𝒦           \ T := by
    intro q hq
    obtain ⟨A, hA, hqA⟩ := 𝒹.mp                  hq
    exact star_erase_subset_compl hT hlin hpT hA hqA
  have hcard : (𝒦           \ T).card = n - r := by
    rw [𝒽                           (𝓃                  T), 𝓊               ,
      𝓈               , hTcard]
  calc ∑ A ∈ Star K T p, (A.card - 1)
      = ∑ A ∈ Star K T p, (A.erase p).card := by
        refine 𝒲                rfl fun A hA => ?_
        exact (𝒰                        (𝒜.mp                 hA).2).symm
    _ = ((Star K T p).biUnion (fun A => A.erase p)).card := (𝓁                   hpw).symm
    _ ≤ (𝒦           \ T).card := 𝒪                   hsub
    _ = n - r := hcard

private lemma star_card_mul_le {n r : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hT : T ∈ K) (hTcard : T.card = r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ 1)
    {p : Fin n} (hpT : p ∈ T) :
    (Star K T p).card * (r - 1) ≤ n - r := by
  calc (Star K T p).card * (r - 1)
      = ∑ _A ∈ Star K T p, (r - 1) := by simp
    _ ≤ ∑ A ∈ Star K T p, (A.card - 1) := by
        refine 𝒱                 fun A hA => ?_
        have hAK : A ∈ K := 𝒞                       (𝒜.mp                 hA).1
        have := hsize A hAK
        omega
    _ ≤ n - r := star_sum_budget hT hTcard hlin hpT

private lemma star_hit_le_card_sub_one {n : ℕ} {K : Finset (Finset (Fin n))} {T A : Finset (Fin n)}
    (hT : T ∈ K) (hlin : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ 1)
    {x y : Fin n} (hxT : x ∈ T) (hyT : y ∈ T) (hxy : x ≠ y) (hA : A ∈ Star K T x) :
    ((Star K T y).filter (fun B => (A ∩ B).Nonempty)).card ≤ A.card - 1 := by
  let H := (Star K T y).filter (fun B => (A ∩ B).Nonempty)
  have hsubA : A.erase x ⊆ 𝒦           \ T := star_erase_subset_compl hT hlin hxT hA
  have hxA : x ∈ A := (𝒜.mp                 hA).2
  have hwitness : ∀ B ∈ H, ∃ q ∈ A.erase x, q ∈ B := by
    intro B hB
    obtain ⟨hBy, q, hq⟩ := 𝒜.mp                 hB
    obtain ⟨hqA, hqB⟩ := 𝒥.mp                hq
    have hqx : q ≠ x := by
      intro hq_eq
      subst q
      have hsub : ({x, y} : Finset (Fin n)) ⊆ T ∩ B := by
        intro z hz
        simp only [𝒯                , 𝒬                   ] at hz
        rcases hz with rfl | rfl
        · exact 𝒥.mpr                ⟨hxT, hqB⟩
        · exact 𝒥.mpr                ⟨hyT, (𝒜.mp                 hBy).2⟩
      have h2 : 2 ≤ (T ∩ B).card := by
        have hpair : ({x, y} : Finset (Fin n)).card = 2 := 𝒵                hxy
        exact hpair ▸ 𝒪                   hsub
      obtain ⟨hBT, hBK⟩ := 𝒩.mp                (𝒜.mp                 hBy).1
      have := hlin T hT B hBK hBT.symm
      omega
    exact ⟨q, 𝒩.mpr                ⟨hqx, hqA⟩, hqB⟩
  let f : Finset (Fin n) → Fin n := fun B =>
    if h : B ∈ H then (hwitness B h).choose else x
  have hf_mem : ∀ B ∈ H, f B ∈ A.erase x := by
    intro B hB
    simp only [f, dif_pos hB]
    exact (hwitness B hB).choose_spec.1
  have hf_inB : ∀ B ∈ H, f B ∈ B := by
    intro B hB
    simp only [f, dif_pos hB]
    exact (hwitness B hB).choose_spec.2
  have hf_inj : Set.InjOn f (H : Set (Finset (Fin n))) := by
    intro B₁ hB₁ B₂ hB₂ hEq
    by_contra hne
    have hB₁y : B₁ ∈ Star K T y := (𝒜.mp                 hB₁).1
    have hB₂y : B₂ ∈ Star K T y := (𝒜.mp                 hB₂).1
    have hB₁K : B₁ ∈ K := 𝒞                       (𝒜.mp                 hB₁y).1
    have hB₂K : B₂ ∈ K := 𝒞                       (𝒜.mp                 hB₂y).1
    have hyB₁ : y ∈ B₁ := (𝒜.mp                 hB₁y).2
    have hyB₂ : y ∈ B₂ := (𝒜.mp                 hB₂y).2
    have hq_notT : f B₁ ∉ T := (𝒶.mp                (hsubA (hf_mem B₁ hB₁))).2
    have hqy : f B₁ ≠ y := fun h => hq_notT (h ▸ hyT)
    have hqB₂ : f B₁ ∈ B₂ := hEq ▸ hf_inB B₂ hB₂
    have hsub : ({y, f B₁} : Finset (Fin n)) ⊆ B₁ ∩ B₂ := by
      intro z hz
      simp only [𝒯                , 𝒬                   ] at hz
      rcases hz with rfl | rfl
      · exact 𝒥.mpr                ⟨hyB₁, hyB₂⟩
      · exact 𝒥.mpr                ⟨hf_inB B₁ hB₁, hqB₂⟩
    have h2 : 2 ≤ (B₁ ∩ B₂).card := by
      have hpair : ({y, f B₁} : Finset (Fin n)).card = 2 := 𝒵                hqy.symm
      exact hpair ▸ 𝒪                   hsub
    have := hlin B₁ hB₁K B₂ hB₂K hne
    omega
  calc H.card
      = (H.image f).card := (𝔸                          hf_inj).symm
    _ ≤ (A.erase x).card := 𝒪                   (𝔲.mpr                       hf_mem)
    _ = A.card - 1 := 𝒰                        hxA

lemma greedy_three_star_bound {n r : ℕ} {K : Finset (Finset (Fin n))} {T : Finset (Fin n)}
    (hr : 2 ≤ r) (hT : T ∈ K) (hTcard : T.card = r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).card ≤ 1)
    (htri : ¬ ∃ S ⊆ K, S.card = 3 ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B)
    {x y z : Fin n} (hxT : x ∈ T) (hyT : y ∈ T) (hzT : z ∈ T)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxne : (Star K T x).Nonempty) :
    ∃ a : ℕ, r - 1 ≤ a ∧ (Star K T x).card * a ≤ n - r ∧
      (a < (Star K T y).card →
        ((Star K T y).card - a) * ((Star K T z).card - a) + a * (r - 1) ≤ n - r) := by
  obtain ⟨A, hA, hAmin⟩ := 𝓶                       (Star K T x) 𝓧           hxne
  let a := A.card - 1
  have hAK : A ∈ K := 𝒞                       (𝒜.mp                 hA).1
  have ha_ge : r - 1 ≤ a := by have := hsize A hAK; omega
  have ha_bud : (Star K T x).card * a ≤ n - r := by
    calc (Star K T x).card * a
        = ∑ _E ∈ Star K T x, a := by simp
      _ ≤ ∑ E ∈ Star K T x, (E.card - 1) := by
          refine 𝒱                 fun E hE => ?_
          have := hAmin E hE; omega
      _ ≤ n - r := star_sum_budget hT hTcard hlin hxT
  refine ⟨a, ha_ge, ha_bud, ?_⟩
  intro hay
  let H₂ := (Star K T y).filter (fun B => (A ∩ B).Nonempty)
  let F₂ := (Star K T y).filter (fun B => ¬ (A ∩ B).Nonempty)
  have hpart₂ : H₂.card + F₂.card = (Star K T y).card :=
    𝓅                                      _
  have hH₂_le : H₂.card ≤ a := star_hit_le_card_sub_one hT hlin hxT hyT hxy hA
  have hF₂_ne : F₂.Nonempty := 𝒴.mp               (by omega)
  obtain ⟨B, hB, hBmin⟩ := 𝓶                       F₂ 𝓧           hF₂_ne
  have hBy : B ∈ Star K T y := (𝒜.mp                 hB).1
  have hBK : B ∈ K := 𝒞                       (𝒜.mp                 hBy).1
  have hAB_disj : Disjoint A B :=
    𝓀.mpr                                 
      (𝓏.mp                                (𝒜.mp                 hB).2)
  let b := B.card - 1
  have hb_ge : r - 1 ≤ b := by have := hsize B hBK; omega
  have hbud_y : F₂.card * b + H₂.card * (r - 1) ≤ n - r := by
    have hdisjHF : Disjoint H₂ F₂ := 𝔶.mpr                      fun _ _ h1 h2 => h2 h1
    have hunionHF : H₂ ∪ F₂ = Star K T y := by
      ext E
      simp only [H₂, F₂, 𝔯               , 𝒜                ]
      tauto
    have hsumF : F₂.card * b ≤ ∑ E ∈ F₂, (E.card - 1) := by
      calc F₂.card * b = ∑ _E ∈ F₂, b := by simp
        _ ≤ ∑ E ∈ F₂, (E.card - 1) := 𝒱                 fun E hE => by
            have := hBmin E hE; omega
    have hsumH : H₂.card * (r - 1) ≤ ∑ E ∈ H₂, (E.card - 1) := by
      calc H₂.card * (r - 1) = ∑ _E ∈ H₂, (r - 1) := by simp
        _ ≤ ∑ E ∈ H₂, (E.card - 1) := 𝒱                 fun E hE => by
            have hEK : E ∈ K := 𝒞                       (𝒜.mp                 (𝒜.mp                 hE).1).1
            have := hsize E hEK; omega
    have htot := star_sum_budget hT hTcard hlin hyT
    rw [← hunionHF, 𝔣                hdisjHF] at htot
    omega
  have hbud_ab : ((Star K T y).card - a) * b + a * (r - 1) ≤ n - r := by
    have hsplit : F₂.card = ((Star K T y).card - a) + (a - H₂.card) := by omega
    have hmono : (a - H₂.card) * (r - 1) ≤ (a - H₂.card) * b :=
      𝓌                   (a - H₂.card) hb_ge
    have hmul : F₂.card * b = ((Star K T y).card - a) * b + (a - H₂.card) * b := by
      rw [hsplit, 𝔏          ]
    have ha_split : a * (r - 1) = (a - H₂.card) * (r - 1) + H₂.card * (r - 1) := by
      rw [← 𝔏          , Nat.sub_add_cancel hH₂_le]
    omega
  have hz_le : (Star K T z).card ≤ a + b := by
    by_contra hbig_z
    push Not at hbig_z
    let H₃A := (Star K T z).filter (fun C => (A ∩ C).Nonempty)
    let H₃B := (Star K T z).filter (fun C => (B ∩ C).Nonempty)
    have hH₃A : H₃A.card ≤ a := star_hit_le_card_sub_one hT hlin hxT hzT hxz hA
    have hH₃B : H₃B.card ≤ b := star_hit_le_card_sub_one hT hlin hyT hzT hyz hBy
    have hU_le : (H₃A ∪ H₃B).card ≤ a + b := (𝔷                    H₃A H₃B).trans (by omega)
    have hsubU : H₃A ∪ H₃B ⊆ Star K T z :=
      𝔢                   (𝓻                    _ _) (𝓻                    _ _)
    have hsdiff_pos : 0 < (Star K T z \ (H₃A ∪ H₃B)).card := by
      rw [𝒽                           hsubU]
      omega
    obtain ⟨C, hC⟩ := 𝒴.mp               hsdiff_pos
    obtain ⟨hCz, hCnot⟩ := 𝒶.mp                hC
    have hCK : C ∈ K := 𝒞                       (𝒜.mp                 hCz).1
    have hAC_disj : Disjoint A C := by
      rw [𝓀                                 ]
      by_contra hne
      have hne' : (A ∩ C).Nonempty := 𝓰.mpr                            hne
      exact hCnot (𝔮                     _ (𝒜.mpr                 ⟨hCz, hne'⟩))
    have hBC_disj : Disjoint B C := by
      rw [𝓀                                 ]
      by_contra hne
      have hne' : (B ∩ C).Nonempty := 𝓰.mpr                            hne
      exact hCnot (𝔭                      _ (𝒜.mpr                 ⟨hCz, hne'⟩))
    have hne_self : ∀ E ∈ K, ¬ Disjoint E E := fun E hE hd => by
      have he : E = ∅ := disjoint_self.mp hd
      have := hsize E hE
      rw [he, 𝔂                ] at this
      omega
    have hAB_ne : A ≠ B := fun h => hne_self A hAK (h ▸ hAB_disj)
    have hAC_ne : A ≠ C := fun h => hne_self A hAK (h ▸ hAC_disj)
    have hBC_ne : B ≠ C := fun h => hne_self B hBK (h ▸ hBC_disj)
    apply htri
    refine ⟨{A, B, C}, ?_, ?_, ?_⟩
    · intro Z hZ
      simp only [𝒯                , 𝒬                   ] at hZ
      rcases hZ with rfl | rfl | rfl <;> assumption
    · rw [𝓒                            (by simp [hAB_ne, hAC_ne]), 𝒵                hBC_ne]
    · intro X hX Y hY hXY
      simp only [𝒯                , 𝒬                   ] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
      · exact (hXY rfl).elim
      · exact hAB_disj
      · exact hAC_disj
      · exact hAB_disj.symm
      · exact (hXY rfl).elim
      · exact hBC_disj
      · exact hAC_disj.symm
      · exact hBC_disj.symm
      · exact (hXY rfl).elim
  have hsub_le : (Star K T z).card - a ≤ b := by omega
  have hmul_le : ((Star K T y).card - a) * ((Star K T z).card - a) ≤ ((Star K T y).card - a) * b :=
    𝓌                   _ hsub_le
  omega

private lemma arith_r3 (n e₁ e₂ e₃ a₁ a₃ : ℕ)
    (hgap : 11 ≤ n)
    (he₂₁ : e₂ ≤ e₁) (he₃₂ : e₃ ≤ e₂)
    (hsum : n ≤ e₁ + e₂ + e₃)
    (he₁_cap : e₁ * 2 ≤ n - 3) (he₂_cap : e₂ * 2 ≤ n - 3)
    (ha₁_ge : 2 ≤ a₁) (ha₁_bud : e₁ * a₁ ≤ n - 3)
    (hfwd : a₁ < e₂ → (e₂ - a₁) * (e₃ - a₁) + a₁ * 2 ≤ n - 3)
    (ha₃_ge : 2 ≤ a₃) (ha₃_bud : e₃ * a₃ ≤ n - 3)
    (hbwd : a₃ < e₂ → (e₂ - a₃) * (e₁ - a₃) + a₃ * 2 ≤ n - 3) :
    n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 15 := by
  have ha₁_eq : a₁ = 2 := by
    by_contra hne
    have hge : 3 ≤ a₁ := by omega
    have h1 : 3 * e₁ ≤ e₁ * a₁ := by rw [𝔊           ]; exact 𝓌                   e₁ hge
    omega
  subst ha₁_eq
  by_cases h15 : n ≤ 15
  · by_cases h14 : n = 14
    · subst h14
      exfalso
      have he1 : e₁ = 5 := by omega
      have he2 : e₂ = 5 := by omega
      have he3_cases : e₃ = 4 ∨ e₃ = 5 := by omega
      rcases he3_cases with he3 | he3
      · have ha3_le : 4 * a₃ ≤ 11 := by rw [← he3]; exact ha₃_bud
        have ha3 : a₃ = 2 := by omega
        have hb := hbwd (by omega)
        rw [he1, he2, ha3] at hb
        omega
      · have hf := hfwd (by omega)
        rw [he2, he3] at hf
        omega
    · omega
  · exfalso
    have hn16 : 16 ≤ n := by omega
    have he₃_ge3 : 3 ≤ e₃ := by omega
    by_cases he3_3 : e₃ = 3
    · subst he3_3
      have he12 : 2 * e₁ = n - 3 ∧ 2 * e₂ = n - 3 := by omega
      have ha3_le : 3 * a₃ ≤ n - 3 := by omega
      have ha3_lt : a₃ < e₂ := by omega
      have hb := hbwd ha3_lt
      have he1_sub : 3 ≤ e₁ - a₃ := by omega
      have hmul : (e₂ - a₃) * 3 ≤ (e₂ - a₃) * (e₁ - a₃) := 𝓌                   _ he1_sub
      omega
    · by_cases he3_4 : e₃ = 4
      · subst he3_4
        have ha3_le : 4 * a₃ ≤ n - 3 := by omega
        have ha3_lt : a₃ < e₂ := by omega
        have hb := hbwd ha3_lt
        have he1_sub : 3 ≤ e₁ - a₃ := by omega
        have hmul : (e₂ - a₃) * 3 ≤ (e₂ - a₃) * (e₁ - a₃) := 𝓌                   _ he1_sub
        omega
      · by_cases he3_5 : e₃ = 5
        · subst he3_5
          have hf := hfwd (by omega)
          by_cases hn20 : 20 ≤ n
          · omega
          · have ha3_le : 5 * a₃ ≤ n - 3 := by omega
            have ha3_ub : a₃ ≤ 3 := by omega
            have ha3_lt : a₃ < e₂ := by omega
            have hb := hbwd ha3_lt
            have he2_ub : e₂ ≤ 6 := by omega
            interval_cases e₂ <;> interval_cases a₃ <;> omega
        · have he3_6 : 6 ≤ e₃ := by omega
          have hf := hfwd (by omega)
          have hu : (4 : ℤ) ≤ (e₂ : ℤ) - 2 := by omega
          have hv : (4 : ℤ) ≤ (e₃ : ℤ) - 2 := by omega
          have huv : (n : ℤ) - 5 ≤ 2 * (((e₂ : ℤ) - 2) + ((e₃ : ℤ) - 2)) := by omega
          have hfZ : ((e₂ : ℤ) - 2) * ((e₃ : ℤ) - 2) + 4 ≤ (n : ℤ) - 3 := by
            zify [show 2 ≤ e₂ by omega, show 2 ≤ e₃ by omega, show 3 ≤ n by omega] at hf
            linarith
          nlinarith only [hu, hv, huv, hfZ]

private lemma arith_r4_caseA (n r e₁ e₂ e₃ : ℕ)
    (hrZ : (4 : ℤ) ≤ r) (hnZ : 2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2 ≤ (n : ℤ))
    (he₁_capZ : (e₁ : ℤ) * ((r : ℤ) - 1) ≤ (n : ℤ) - r)
    (hsumZ : (n : ℤ) ≤ (e₁ : ℤ) + e₂ + ((r : ℤ) - 2) * e₃)
    (he₃₂Z : (e₃ : ℤ) ≤ e₂)
    (hfZ : ((e₂ : ℤ) - ((r : ℤ) - 1)) * ((e₃ : ℤ) - ((r : ℤ) - 1)) + ((r : ℤ) - 1) ^ 2 ≤ (n : ℤ) - r)
    (hA : 2 * r ≤ e₃) : False := by
  set u : ℤ := (e₂ : ℤ) - ((r : ℤ) - 1)
  set v : ℤ := (e₃ : ℤ) - ((r : ℤ) - 1)
  have hv_ge : (r : ℤ) + 1 ≤ v := by omega
  have hu_nonneg : 0 ≤ u := by omega
  have he₂_low : ((r : ℤ) - 1) ^ 2 * (e₂ : ℤ) ≥ ((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) := by
    have h1 : (n : ℤ) ≤ (e₁ : ℤ) + ((r : ℤ) - 1) * e₂ := by nlinarith only [hsumZ, he₃₂Z, hrZ]
    nlinarith only [h1, he₁_capZ, hrZ]
  have hu_id : ((r : ℤ) - 1) ^ 2 * u =
      ((r : ℤ) - 1) ^ 2 * (e₂ : ℤ) - ((r : ℤ) - 1) ^ 3 := by ring
  have hu_low : ((r : ℤ) - 1) ^ 2 * u ≥
      ((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) - ((r : ℤ) - 1) ^ 3 := by linarith [he₂_low, hu_id]
  have hmul_uv : ((r : ℤ) - 1) ^ 2 * (u * v) ≥
      ((r : ℤ) + 1) * (((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) - ((r : ℤ) - 1) ^ 3) := by
    have hnn : 0 ≤ ((r : ℤ) - 1) ^ 2 * u := by nlinarith only [hu_nonneg, hrZ]
    have h1 : ((r : ℤ) - 1) ^ 2 * u * ((r : ℤ) + 1) ≤ ((r : ℤ) - 1) ^ 2 * u * v := by
      nlinarith only [hnn, hv_ge]
    have h2 : ((r : ℤ) + 1) * (((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) - ((r : ℤ) - 1) ^ 3) ≤
        ((r : ℤ) + 1) * (((r : ℤ) - 1) ^ 2 * u) := by nlinarith only [hu_low, hrZ]
    linarith
  have hprod_scaled : ((r : ℤ) - 1) ^ 2 * (u * v) ≤
      ((r : ℤ) - 1) ^ 2 * ((n : ℤ) - r - ((r : ℤ) - 1) ^ 2) := by
    have hnn : (0 : ℤ) ≤ ((r : ℤ) - 1) ^ 2 := by nlinarith only [hrZ]
    have hp : u * v ≤ (n : ℤ) - r - ((r : ℤ) - 1) ^ 2 := by linarith [hfZ]
    nlinarith only [hnn, hp]
  have hgap : ((r : ℤ) + 1) * (((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) - ((r : ℤ) - 1) ^ 3) -
      ((r : ℤ) - 1) ^ 2 * ((n : ℤ) - r - ((r : ℤ) - 1) ^ 2) =
      ((r : ℤ) - 3) * ((n : ℤ) - (2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2)) +
      ((r : ℤ) - 2) * ((r : ℤ) ^ 2 - (r : ℤ) + 2) := by ring
  have hpos_gap : (0 : ℤ) <
      ((r : ℤ) - 3) * ((n : ℤ) - (2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2)) +
      ((r : ℤ) - 2) * ((r : ℤ) ^ 2 - (r : ℤ) + 2) := by
    have h1 : 0 ≤ ((r : ℤ) - 3) * ((n : ℤ) - (2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2)) := by
      nlinarith only [hrZ, hnZ]
    have h2 : (0 : ℤ) < ((r : ℤ) - 2) * ((r : ℤ) ^ 2 - (r : ℤ) + 2) := by
      have hq : (0 : ℤ) < (r : ℤ) ^ 2 - (r : ℤ) + 2 := by nlinarith only [hrZ]
      nlinarith only [hrZ, hq]
    linarith
  linarith

private lemma arith_r4_caseB (n r e₁ e₂ e₃ : ℕ)
    (hr : 4 ≤ r) (hrn : r ≤ n) (hrZ : (4 : ℤ) ≤ r)
    (he₃₂ : e₃ ≤ e₂)
    (he₁_capZ : (e₁ : ℤ) * ((r : ℤ) - 1) ≤ (n : ℤ) - r)
    (hsumZ : (n : ℤ) ≤ (e₁ : ℤ) + e₂ + ((r : ℤ) - 2) * e₃)
    (hfZ : ((e₂ : ℤ) - ((r : ℤ) - 1)) * ((e₃ : ℤ) - ((r : ℤ) - 1)) + ((r : ℤ) - 1) ^ 2 ≤ (n : ℤ) - r)
    (hbwd_ex : 0 < e₃ → ∃ a₃ : ℕ, r - 1 ≤ a₃ ∧ e₃ * a₃ ≤ n - r ∧
      (a₃ < e₂ → (e₂ - a₃) * (e₁ - a₃) + a₃ * (r - 1) ≤ n - r))
    (hB : e₃ = 2 * r - 1) : False := by
  have he₃_pos : 0 < e₃ := by omega
  have he3Z : (e₃ : ℤ) = 2 * (r : ℤ) - 1 := by omega
  have hre2 : (r : ℤ) * (e₂ : ℤ) ≤ (n : ℤ) - 1 := by
    have h1 : (r : ℤ) * ((e₂ : ℤ) - ((r : ℤ) - 1)) + ((r : ℤ) - 1) ^ 2 ≤ (n : ℤ) - r := by
      have : (e₃ : ℤ) - ((r : ℤ) - 1) = r := by linarith
      rw [this] at hfZ
      linarith
    linarith
  by_cases he2_big : 2 * r ≤ e₂
  · have hn_ge : 2 * (r : ℤ) ^ 2 + 1 ≤ (n : ℤ) := by
      have h2r : 2 * (r : ℤ) ≤ e₂ := by exact_mod_cast he2_big
      nlinarith only [hre2, h2r, hrZ]
    have hstep1 : ((r : ℤ) - 1) * (e₂ : ℤ) ≥
        ((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) - ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 1) := by
      have hs : (n : ℤ) ≤ (e₁ : ℤ) + e₂ + ((r : ℤ) - 2) * (2 * (r : ℤ) - 1) := by rw [← he3Z]; exact hsumZ
      nlinarith only [hs, he₁_capZ, hrZ]
    have hstep2 : ((r : ℤ) - 1) * ((n : ℤ) - 1) ≥
        (r : ℤ) * ((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) ^ 2 -
        (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 1) := by
      have hm1 : (r : ℤ) * (((r : ℤ) - 1) * (e₂ : ℤ)) ≤ ((r : ℤ) - 1) * ((n : ℤ) - 1) := by
        nlinarith only [hre2, hrZ]
      have hm2 : (r : ℤ) * (((r : ℤ) - 2) * (n : ℤ) + (r : ℤ) -
          ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 1)) ≤
          (r : ℤ) * (((r : ℤ) - 1) * (e₂ : ℤ)) := by
        nlinarith only [hstep1, hrZ]
      linarith
    have hdiff_id : ((r : ℤ) ^ 2 - 3 * (r : ℤ) + 1) * (2 * (r : ℤ) ^ 2 + 1) -
        ((r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 1) - (r : ℤ) ^ 2 + (r : ℤ) - 1) =
        (r : ℤ) ^ 3 - 3 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2 := by ring
    have hdiff_pos : (0 : ℤ) < (r : ℤ) ^ 3 - 3 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2 := by
      have hq : (4 : ℤ) ≤ (r : ℤ) * ((r : ℤ) - 3) := by nlinarith only [hrZ]
      have hq2 : (r : ℤ) ^ 3 - 3 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2 =
          (r : ℤ) * ((r : ℤ) * ((r : ℤ) - 3) - 2) + 2 := by ring
      nlinarith only [hq, hq2, hrZ]
    have hcoef : (0 : ℤ) < (r : ℤ) ^ 2 - 3 * (r : ℤ) + 1 := by nlinarith only [hrZ]
    have hstep3 : ((r : ℤ) ^ 2 - 3 * (r : ℤ) + 1) * (n : ℤ) ≤
        (r : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 1) - (r : ℤ) ^ 2 + (r : ℤ) - 1 := by
      linarith [hstep2]
    have hstep4 : ((r : ℤ) ^ 2 - 3 * (r : ℤ) + 1) * (2 * (r : ℤ) ^ 2 + 1) ≤
        ((r : ℤ) ^ 2 - 3 * (r : ℤ) + 1) * (n : ℤ) := by nlinarith only [hcoef, hn_ge]
    linarith
  · have he2_eq : e₂ = 2 * r - 1 := by omega
    have he2Z : (e₂ : ℤ) = 2 * (r : ℤ) - 1 := by omega
    have hn_eq : (n : ℤ) = 2 * (r : ℤ) ^ 2 - (r : ℤ) + 1 := by
      have hlo : 2 * (r : ℤ) ^ 2 - (r : ℤ) + 1 ≤ (n : ℤ) := by
        rw [he2Z] at hre2; linarith
      have hs : (n : ℤ) ≤ (e₁ : ℤ) + ((r : ℤ) - 1) * (2 * (r : ℤ) - 1) := by
        rw [he2Z, he3Z] at hsumZ; linarith
      have hhi : ((r : ℤ) - 2) * (n : ℤ) ≤
          ((r : ℤ) - 2) * (2 * (r : ℤ) ^ 2 - (r : ℤ) + 1) + 1 := by
        have hm : ((r : ℤ) - 1) * (n : ℤ) ≤
            ((n : ℤ) - r) + ((r : ℤ) - 1) ^ 2 * (2 * (r : ℤ) - 1) := by
          nlinarith only [hs, he₁_capZ, hrZ]
        linarith
      by_contra hne
      have hgt : 2 * (r : ℤ) ^ 2 - (r : ℤ) + 2 ≤ (n : ℤ) := by omega
      nlinarith only [hhi, hgt, hrZ]
    have he1_eq : (e₁ : ℤ) = 2 * (r : ℤ) := by
      have hlo : 2 * (r : ℤ) ≤ (e₁ : ℤ) := by rw [he2Z, he3Z, hn_eq] at hsumZ; linarith
      have hhi : (e₁ : ℤ) * ((r : ℤ) - 1) ≤ 2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 1 := by
        rw [hn_eq] at he₁_capZ; linarith
      by_contra hne
      have hgt : 2 * (r : ℤ) + 1 ≤ (e₁ : ℤ) := by omega
      nlinarith only [hhi, hgt, hrZ]
    obtain ⟨a₃, ha₃_ge, ha₃_bud, hbwd⟩ := hbwd_ex he₃_pos
    have ha₃_eq : a₃ = r - 1 := by
      by_contra hne
      have hge : (r : ℤ) ≤ a₃ := by omega
      have hbudZ : (2 * (r : ℤ) - 1) * (a₃ : ℤ) ≤ (n : ℤ) - r := by
        have h := ha₃_bud; zify [hrn] at h; rw [he3Z] at h; exact h
      nlinarith only [hbudZ, hge, hn_eq, hrZ]
    subst ha₃_eq
    have hb := hbwd (by omega)
    have hbZ : ((e₂ : ℤ) - ((r : ℤ) - 1)) * ((e₁ : ℤ) - ((r : ℤ) - 1)) +
        ((r : ℤ) - 1) ^ 2 ≤ (n : ℤ) - r := by
      zify [show r - 1 ≤ e₂ by omega, show r - 1 ≤ e₁ by omega, show 1 ≤ r by omega, hrn] at hb
      have hsq : ((r : ℤ) - 1) * ((r : ℤ) - 1) = ((r : ℤ) - 1) ^ 2 := by ring
      linarith [hb, hsq]
    rw [he1_eq, he2Z, hn_eq] at hbZ
    nlinarith only [hbZ, hrZ]

private lemma arith_r4_caseC (n r e₁ e₂ e₃ : ℕ)
    (hr : 4 ≤ r) (hrn : r ≤ n) (hrZ : (4 : ℤ) ≤ r)
    (hnZ : 2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2 ≤ (n : ℤ))
    (he₂₁ : e₂ ≤ e₁) (_he₃₂ : e₃ ≤ e₂)
    (he₁_cap : e₁ * (r - 1) ≤ n - r) (he₂_cap : e₂ * (r - 1) ≤ n - r)
    (hsum : n ≤ e₁ + e₂ + (r - 2) * e₃)
    (he₁_capZ : (e₁ : ℤ) * ((r : ℤ) - 1) ≤ (n : ℤ) - r)
    (he₂_capZ : (e₂ : ℤ) * ((r : ℤ) - 1) ≤ (n : ℤ) - r)
    (hsumZ : (n : ℤ) ≤ (e₁ : ℤ) + e₂ + ((r : ℤ) - 2) * e₃)
    (hbwd_ex : 0 < e₃ → ∃ a₃ : ℕ, r - 1 ≤ a₃ ∧ e₃ * a₃ ≤ n - r ∧
      (a₃ < e₂ → (e₂ - a₃) * (e₁ - a₃) + a₃ * (r - 1) ≤ n - r))
    (hC : e₃ = 2 * r - 2) : False := by
  have he₃_pos : 0 < e₃ := by omega
  have he3Z : (e₃ : ℤ) = 2 * (r : ℤ) - 2 := by omega
  have hbound_n : ((r : ℤ) - 3) * ((n : ℤ) - (2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2)) ≤ 2 := by
    have h1 : ((r : ℤ) - 3) * (n : ℤ) + 2 * (r : ℤ) ≤
        ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 2) := by
      rw [he3Z] at hsumZ
      nlinarith only [hsumZ, he₁_capZ, he₂_capZ, hrZ]
    linarith
  by_cases hbase : (n : ℤ) = 2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2
  · have he1_le : (e₁ : ℤ) ≤ 2 * (r : ℤ) - 1 := by
      by_contra hgt
      have hge : 2 * (r : ℤ) ≤ e₁ := by omega
      rw [hbase] at he₁_capZ
      nlinarith only [he₁_capZ, hge, hrZ]
    have he2_le : (e₂ : ℤ) ≤ 2 * (r : ℤ) - 1 := by omega
    have he1_eq : (e₁ : ℤ) = 2 * (r : ℤ) - 1 := by rw [he3Z, hbase] at hsumZ; linarith
    have he2_eq : (e₂ : ℤ) = 2 * (r : ℤ) - 1 := by rw [he3Z, hbase] at hsumZ; linarith
    obtain ⟨a₃, ha₃_ge, ha₃_bud, hbwd⟩ := hbwd_ex he₃_pos
    have ha₃_eq : a₃ = r - 1 := by
      by_contra hne
      have hge : (r : ℤ) ≤ a₃ := by omega
      have hbudZ : (2 * (r : ℤ) - 2) * (a₃ : ℤ) ≤ (n : ℤ) - r := by
        have h := ha₃_bud; zify [hrn] at h; rw [he3Z] at h; exact h
      nlinarith only [hbudZ, hge, hbase, hrZ]
    subst ha₃_eq
    have hb := hbwd (by omega)
    have hbZ : ((e₂ : ℤ) - ((r : ℤ) - 1)) * ((e₁ : ℤ) - ((r : ℤ) - 1)) +
        ((r : ℤ) - 1) ^ 2 ≤ (n : ℤ) - r := by
      zify [show r - 1 ≤ e₂ by omega, show r - 1 ≤ e₁ by omega, show 1 ≤ r by omega, hrn] at hb
      have hsq : ((r : ℤ) - 1) * ((r : ℤ) - 1) = ((r : ℤ) - 1) ^ 2 := by ring
      linarith [hb, hsq]
    rw [he1_eq, he2_eq, hbase] at hbZ
    nlinarith only [hbZ, hrZ]
  · have hngt : 2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 3 ≤ (n : ℤ) := by omega
    have hr_le5 : r ≤ 5 := by
      by_contra h6
      have h6Z : (6 : ℤ) ≤ r := by omega
      nlinarith only [hbound_n, hngt, h6Z]
    interval_cases r
    · have hn28 : n = 27 ∨ n = 28 := by omega
      rcases hn28 with rfl | rfl
      · omega
      · have he1_eq : e₁ = 8 := by omega
        have he2_eq : e₂ = 8 := by omega
        obtain ⟨a₃, ha₃_ge, ha₃_bud, hbwd⟩ := hbwd_ex he₃_pos
        have ha3_le : a₃ ≤ 4 := by
          have he3_6 : e₃ = 6 := by omega
          have h6 : 6 * a₃ ≤ 24 := by rw [← he3_6]; exact ha₃_bud
          omega
        have hb := hbwd (by omega)
        rw [he1_eq, he2_eq] at hb
        interval_cases a₃ <;> omega
    · have hn43 : n = 43 := by omega
      subst hn43
      omega

private lemma arith_r4 (n r e₁ e₂ e₃ a₁ : ℕ)
    (hr : 4 ≤ r) (hrn : r ≤ n) (hn_big : 2 * r * r - 2 * r + 2 ≤ n)
    (he₂₁ : e₂ ≤ e₁) (he₃₂ : e₃ ≤ e₂)
    (hsum : n ≤ e₁ + e₂ + (r - 2) * e₃)
    (he₁_cap : e₁ * (r - 1) ≤ n - r) (he₂_cap : e₂ * (r - 1) ≤ n - r)
    (ha₁_ge : r - 1 ≤ a₁) (ha₁_bud : e₁ * a₁ ≤ n - r)
    (hfwd : a₁ < e₂ → (e₂ - a₁) * (e₃ - a₁) + a₁ * (r - 1) ≤ n - r)
    (hbwd_ex : 0 < e₃ → ∃ a₃ : ℕ, r - 1 ≤ a₃ ∧ e₃ * a₃ ≤ n - r ∧
      (a₃ < e₂ → (e₂ - a₃) * (e₁ - a₃) + a₃ * (r - 1) ≤ n - r)) : False := by
  have hre₁ : n ≤ r * e₁ := by
    have h1 : (r - 2) * e₃ ≤ (r - 2) * e₁ := 𝓌                   (r - 2) (he₃₂.trans he₂₁)
    have h2 : e₁ + e₁ + (r - 2) * e₁ = r * e₁ := by
      have : 2 + (r - 2) = r := by omega
      calc e₁ + e₁ + (r - 2) * e₁ = (2 + (r - 2)) * e₁ := by ring
        _ = r * e₁ := by rw [this]
    omega
  have ha₁_eq : a₁ = r - 1 := by
    by_contra hne
    have hge : r ≤ a₁ := by omega
    have : r * e₁ ≤ e₁ * a₁ := by rw [𝔊           ]; exact 𝓌                   e₁ hge
    omega
  subst ha₁_eq
  have h2rr_ge : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
  have hrZ : (4 : ℤ) ≤ r := by exact_mod_cast hr
  have hnZ : 2 * (r : ℤ) ^ 2 - 2 * (r : ℤ) + 2 ≤ (n : ℤ) := by
    have h := hn_big
    zify [h2rr_ge] at h
    nlinarith only [h]
  have he₁_capZ : (e₁ : ℤ) * ((r : ℤ) - 1) ≤ (n : ℤ) - r := by
    have h := he₁_cap; zify [show 1 ≤ r by omega, hrn] at h; exact h
  have he₂_capZ : (e₂ : ℤ) * ((r : ℤ) - 1) ≤ (n : ℤ) - r := by
    have h := he₂_cap; zify [show 1 ≤ r by omega, hrn] at h; exact h
  have hsumZ : (n : ℤ) ≤ (e₁ : ℤ) + e₂ + ((r : ℤ) - 2) * e₃ := by
    have h := hsum; zify [show 2 ≤ r by omega] at h; exact h
  have he₃₂Z : (e₃ : ℤ) ≤ e₂ := by exact_mod_cast he₃₂
  have he₃_low : 2 * r - 2 ≤ e₃ := by
    have hstep : ((r : ℤ) - 1) * ((r : ℤ) - 2) * (e₃ : ℤ) ≥
        ((r : ℤ) - 3) * (n : ℤ) + 2 * (r : ℤ) := by
      nlinarith only [hsumZ, he₁_capZ, he₂_capZ, hrZ]
    have hbase : ((r : ℤ) - 3) * (n : ℤ) + 2 * (r : ℤ) ≥
        ((r : ℤ) - 1) * ((r : ℤ) - 2) * (2 * (r : ℤ) - 2) - 2 := by
      nlinarith only [hnZ, hrZ]
    have hden : (6 : ℤ) ≤ ((r : ℤ) - 1) * ((r : ℤ) - 2) := by nlinarith only [hrZ]
    by_contra hlt
    have hle : (e₃ : ℤ) ≤ 2 * (r : ℤ) - 3 := by omega
    nlinarith only [hstep, hbase, hden, hle]
  have hf := hfwd (by omega)
  have hfZ : ((e₂ : ℤ) - ((r : ℤ) - 1)) * ((e₃ : ℤ) - ((r : ℤ) - 1)) +
      ((r : ℤ) - 1) ^ 2 ≤ (n : ℤ) - r := by
    zify [show r - 1 ≤ e₂ by omega, show r - 1 ≤ e₃ by omega, show 1 ≤ r by omega, hrn] at hf
    have hsq : ((r : ℤ) - 1) * ((r : ℤ) - 1) = ((r : ℤ) - 1) ^ 2 := by ring
    linarith [hf, hsq]
  by_cases hA : 2 * r ≤ e₃
  · exact arith_r4_caseA n r e₁ e₂ e₃ hrZ hnZ he₁_capZ hsumZ he₃₂Z hfZ hA
  · by_cases hB : e₃ = 2 * r - 1
    · exact arith_r4_caseB n r e₁ e₂ e₃ hr hrn hrZ he₃₂ he₁_capZ hsumZ hfZ hbwd_ex hB
    · exact arith_r4_caseC n r e₁ e₂ e₃ hr hrn hrZ hnZ he₂₁ he₃₂ he₁_cap he₂_cap hsum
        he₁_capZ he₂_capZ hsumZ hbwd_ex (by omega)

theorem critical_no_tri_upper_bound {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hgap : r * r + r - 1 ≤ n)
    (hwit : ∃ T ∈ K, T.card = r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hdeg : ∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card)
    (htri : ¬ ∃ S ⊆ K, S.card = 3 ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) :
    (r = 3 ∧ (n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 15)) ∨ (4 ≤ r ∧ n ≤ 2 * r * r - 2 * r + 1) := by
  obtain ⟨T, hT, hTcard⟩ := hwit
  have hr_le_n : r ≤ n := by
    calc r = T.card := hTcard.symm
      _ ≤ (𝒦           : Finset (Fin n)).card := 𝓾                   T
      _ = n := by simp
  let Hit := (K.erase T).filter (fun A => (T ∩ A).Nonempty)
  have hHit_ge : n ≤ Hit.card := hdeg T hT
  have hHit_sub : Hit ⊆ T.biUnion (Star K T) := by
    intro A hA
    obtain ⟨hAe, p, hp⟩ := 𝒜.mp                 hA
    obtain ⟨hpT, hpA⟩ := 𝒥.mp                hp
    exact 𝒹.mpr                  ⟨p, hpT, 𝒜.mpr                 ⟨hAe, hpA⟩⟩
  have hsum_ge : n ≤ ∑ p ∈ T, (Star K T p).card :=
    hHit_ge.trans ((𝒪                   hHit_sub).trans 𝓦                     )
  have hTne : T.Nonempty := 𝒴.mp               (by omega)
  obtain ⟨p₁, hp₁T, hp₁max⟩ := 𝒿                       T (fun p => (Star K T p).card) hTne
  have hT₁_card : (T.erase p₁).card = r - 1 := by rw [𝒰                        hp₁T, hTcard]
  have hT₁ne : (T.erase p₁).Nonempty := 𝒴.mp               (by omega)
  obtain ⟨p₂, hp₂T₁, hp₂max⟩ := 𝒿                       (T.erase p₁) (fun p => (Star K T p).card) hT₁ne
  obtain ⟨hp₂₁, hp₂T⟩ := 𝒩.mp                hp₂T₁
  have hT₂_card : ((T.erase p₁).erase p₂).card = r - 2 := by
    rw [𝒰                        hp₂T₁, hT₁_card]; omega
  have hT₂ne : ((T.erase p₁).erase p₂).Nonempty := 𝒴.mp               (by omega)
  obtain ⟨p₃, hp₃T₂, hp₃max⟩ :=
    𝒿                       ((T.erase p₁).erase p₂) (fun p => (Star K T p).card) hT₂ne
  obtain ⟨hp₃₂, hp₃T₁⟩ := 𝒩.mp                hp₃T₂
  obtain ⟨hp₃₁, hp₃T⟩ := 𝒩.mp                hp₃T₁
  have he₂₁ : (Star K T p₂).card ≤ (Star K T p₁).card := hp₁max p₂ hp₂T
  have he₃₂ : (Star K T p₃).card ≤ (Star K T p₂).card := hp₂max p₃ hp₃T₁
  have hsum_top3 : n ≤ (Star K T p₁).card + (Star K T p₂).card + (r - 2) * (Star K T p₃).card := by
    have hs₁ : ∑ p ∈ T, (Star K T p).card =
        (Star K T p₁).card + ∑ p ∈ T.erase p₁, (Star K T p).card :=
      (𝒸                    T (fun p => (Star K T p).card) hp₁T).symm
    have hs₂ : ∑ p ∈ T.erase p₁, (Star K T p).card =
        (Star K T p₂).card + ∑ p ∈ (T.erase p₁).erase p₂, (Star K T p).card :=
      (𝒸                    (T.erase p₁) (fun p => (Star K T p).card) hp₂T₁).symm
    have hs₃ : ∑ p ∈ (T.erase p₁).erase p₂, (Star K T p).card ≤ (r - 2) * (Star K T p₃).card := by
      calc ∑ p ∈ (T.erase p₁).erase p₂, (Star K T p).card
          ≤ ∑ _p ∈ (T.erase p₁).erase p₂, (Star K T p₃).card :=
            𝒱                 fun p hp => hp₃max p hp
        _ = (r - 2) * (Star K T p₃).card := by simp [hT₂_card]
    omega
  have he₁_cap : (Star K T p₁).card * (r - 1) ≤ n - r := star_card_mul_le hT hTcard hsize hlin hp₁T
  have he₂_cap : (Star K T p₂).card * (r - 1) ≤ n - r := star_card_mul_le hT hTcard hsize hlin hp₂T
  have he₁_pos : (Star K T p₁).Nonempty := by
    apply 𝒴.mp              
    by_contra h0
    have hz1 : (Star K T p₁).card = 0 := by omega
    have hz2 : (Star K T p₂).card = 0 := by omega
    have hz3 : (Star K T p₃).card = 0 := by omega
    rw [hz1, hz2, hz3] at hsum_top3
    simp at hsum_top3
    omega
  obtain ⟨a₁, ha₁_ge, ha₁_bud, hfwd⟩ :=
    greedy_three_star_bound (by omega : 2 ≤ r) hT hTcard hsize hlin htri
      hp₁T hp₂T hp₃T hp₂₁.symm hp₃₁.symm hp₃₂.symm he₁_pos
  have hbwd_ex : 0 < (Star K T p₃).card →
      ∃ a₃ : ℕ, r - 1 ≤ a₃ ∧ (Star K T p₃).card * a₃ ≤ n - r ∧
        (a₃ < (Star K T p₂).card →
          ((Star K T p₂).card - a₃) * ((Star K T p₁).card - a₃) + a₃ * (r - 1) ≤ n - r) :=
    fun hpos => greedy_three_star_bound (by omega : 2 ≤ r) hT hTcard hsize hlin htri
      hp₃T hp₂T hp₁T hp₃₂ hp₃₁ hp₂₁ (𝒴.mp               hpos)
  by_cases hr3 : r = 3
  · left
    subst hr3
    have hgap11 : 11 ≤ n := by omega
    have he₃_pos : 0 < (Star K T p₃).card := by omega
    obtain ⟨a₃, ha₃_ge, ha₃_bud, hbwd⟩ := hbwd_ex he₃_pos
    exact ⟨rfl, arith_r3 n (Star K T p₁).card (Star K T p₂).card (Star K T p₃).card a₁ a₃
      hgap11 he₂₁ he₃₂ (by simpa using hsum_top3) he₁_cap he₂_cap
      ha₁_ge ha₁_bud hfwd ha₃_ge ha₃_bud hbwd⟩
  · right
    refine ⟨by omega, ?_⟩
    by_contra hbig
    push Not at hbig
    exact arith_r4 n r (Star K T p₁).card (Star K T p₂).card (Star K T p₃).card a₁
      (by omega) hr_le_n (by omega) he₂₁ he₃₂ hsum_top3 he₁_cap he₂_cap
      ha₁_ge ha₁_bud hfwd hbwd_ex

end E19ThreeStarCutoff

namespace E19Part3

open Finset
open scoped Classical

private lemma pairwise_inter_degree_le {n : ℕ} (M : Finset (Finset (Fin n)))
    (W : Finset (Fin n)) (hW : W.card = 12)
    (hsubW : ∀ A ∈ M, A ⊆ W)
    (hsize : ∀ A ∈ M, 3 ≤ A.card)
    (hlin : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card ≤ 1)
    (x : Fin n) (hxW : x ∈ W) :
    (M.filter (fun A => x ∈ A)).card ≤ 5 := by
  let Sx := M.filter (fun A => x ∈ A)
  have hpw : (Sx : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A.erase x) := by
    intro A hA B hB hAB
    obtain ⟨hAM, hxA⟩ := 𝒜.mp                 hA
    obtain ⟨hBM, hxB⟩ := 𝒜.mp                 hB
    change Disjoint (A.erase x) (B.erase x)
    rw [𝒷                   ]
    intro y hyA hyB
    obtain ⟨hyx, hyA'⟩ := 𝒩.mp                hyA
    obtain ⟨_, hyB'⟩ := 𝒩.mp                hyB
    have h2 : ({x, y} : Finset (Fin n)) ⊆ A ∩ B := by
      intro z hz
      simp only [𝒯                , 𝒬                   ] at hz
      rcases hz with rfl | rfl
      · exact 𝒥.mpr                ⟨hxA, hxB⟩
      · exact 𝒥.mpr                ⟨hyA', hyB'⟩
    have hc := 𝒪                   h2
    rw [𝒵                (Ne.symm hyx)] at hc
    have := hlin A hAM B hBM hAB
    omega
  have hsub : Sx.biUnion (fun A => A.erase x) ⊆ W.erase x := by
    intro y hy
    obtain ⟨A, hA, hyA⟩ := 𝒹.mp                  hy
    obtain ⟨hyx, hyA'⟩ := 𝒩.mp                hyA
    exact 𝒩.mpr                ⟨hyx, hsubW A (𝒜.mp                 hA).1 hyA'⟩
  have hbud : 2 * Sx.card ≤ 11 := by
    calc 2 * Sx.card = ∑ _A ∈ Sx, 2 := by simp [mul_comm]
      _ ≤ ∑ A ∈ Sx, (A.erase x).card := by
          refine 𝒱                 fun A hA => ?_
          obtain ⟨hAM, hxA⟩ := 𝒜.mp                 hA
          rw [𝒰                        hxA]
          have := hsize A hAM
          omega
      _ = (Sx.biUnion (fun A => A.erase x)).card := (𝓁                   hpw).symm
      _ ≤ (W.erase x).card := 𝒪                   hsub
      _ = 11 := by rw [𝒰                        hxW, hW]
  dsimp [Sx] at hbud
  omega

lemma ordered_pairs_le {n : ℕ} (M : Finset (Finset (Fin n)))
    (W : Finset (Fin n)) (hsubW : ∀ A ∈ M, A ⊆ W)
    (hlin : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card ≤ 1) :
    ∑ A ∈ M, A.card * (A.card - 1) ≤ W.card * (W.card - 1) := by
  let offDiagW : Finset (Fin n × Fin n) := (W ×ˢ W).filter (fun p => p.1 ≠ p.2)
  let pairsOf (A : Finset (Fin n)) : Finset (Fin n × Fin n) :=
    (A ×ˢ A).filter (fun p => p.1 ≠ p.2)
  have hcard_off : ∀ S : Finset (Fin n), ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).card =
      S.card * (S.card - 1) := by
    intro S
    have hdiag : ((S ×ˢ S).filter (fun p => p.1 = p.2)).card = S.card := by
      refine 𝔅               (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        exact (𝓇.mp                  (𝒜.mp                 hp).1).1
      · intro p₁ hp₁ p₂ hp₂ hEq
        have he1 : p₁.1 = p₁.2 := (𝒜.mp                 hp₁).2
        have he2 : p₂.1 = p₂.2 := (𝒜.mp                 hp₂).2
        exact Prod.ext hEq (by rw [← he1, ← he2, hEq])
      · intro x hx
        refine ⟨(x, x), 𝒜.mpr                 ⟨𝓇.mpr                  ⟨hx, hx⟩, rfl⟩, rfl⟩
    have hsplit := 𝓅                                      (s := S ×ˢ S) (p := fun p : Fin n × Fin n => p.1 = p.2)
    have hprod : (S ×ˢ S).card = S.card * S.card := 𝓽                   S S
    have hsub1 : S.card * S.card = S.card * (S.card - 1) + S.card := by
      cases hc : S.card with
      | zero => simp
      | succ k => simp [Nat.mul_succ, 𝔍           ]
    have heq_f : (S ×ˢ S).filter (fun p : Fin n × Fin n => ¬ p.1 = p.2) =
        (S ×ˢ S).filter (fun p : Fin n × Fin n => p.1 ≠ p.2) := rfl
    rw [heq_f, hdiag, hprod] at hsplit
    omega
  have hpw : (M : Set (Finset (Fin n))).PairwiseDisjoint pairsOf := by
    intro A hA B hB hAB
    change Disjoint (pairsOf A) (pairsOf B)
    rw [𝒷                   ]
    intro p hpA hpB
    obtain ⟨hpAA, hne⟩ := 𝒜.mp                 hpA
    obtain ⟨hpBB, _⟩ := 𝒜.mp                 hpB
    obtain ⟨hp1A, hp2A⟩ := 𝓇.mp                  hpAA
    obtain ⟨hp1B, hp2B⟩ := 𝓇.mp                  hpBB
    have h2 : ({p.1, p.2} : Finset (Fin n)) ⊆ A ∩ B := by
      intro z hz
      simp only [𝒯                , 𝒬                   ] at hz
      rcases hz with rfl | rfl
      · exact 𝒥.mpr                ⟨hp1A, hp1B⟩
      · exact 𝒥.mpr                ⟨hp2A, hp2B⟩
    have hc := 𝒪                   h2
    rw [𝒵                hne] at hc
    have := hlin A hA B hB hAB
    omega
  have hsub : M.biUnion pairsOf ⊆ offDiagW := by
    intro p hp
    obtain ⟨A, hA, hpA⟩ := 𝒹.mp                  hp
    obtain ⟨hpAA, hne⟩ := 𝒜.mp                 hpA
    obtain ⟨hp1, hp2⟩ := 𝓇.mp                  hpAA
    exact 𝒜.mpr                 ⟨𝓇.mpr                  ⟨hsubW A hA hp1, hsubW A hA hp2⟩, hne⟩
  calc ∑ A ∈ M, A.card * (A.card - 1)
      = ∑ A ∈ M, (pairsOf A).card := by
        refine 𝒲                rfl fun A _ => (hcard_off A).symm
    _ = (M.biUnion pairsOf).card := (𝓁                   hpw).symm
    _ ≤ offDiagW.card := 𝒪                   hsub
    _ = W.card * (W.card - 1) := hcard_off W

private lemma pairwise_inter_prod_bound {n : ℕ} (M : Finset (Finset (Fin n)))
    (W : Finset (Fin n)) (hsubW : ∀ A ∈ M, A ⊆ W)
    (hlin : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card ≤ 1)
    (hinter : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).Nonempty)
    {A : Finset (Fin n)} (hAM : A ∈ M) {u v : Fin n} (huA : u ∈ A) (hvA : v ∈ A) (huv : u ≠ v)
    (F : Finset (Fin n))
    (hFsub : F ⊆ W \ A)
    (hFavoid : ∀ B ∈ M.erase A, ∀ C ∈ M.erase A, u ∈ B → v ∈ C → ∀ w ∈ B ∩ C, w ∉ F) :
    ((M.erase A).filter (fun B => u ∈ B)).card * ((M.erase A).filter (fun C => v ∈ C)).card ≤
      (W \ A).card - F.card := by
  let Su := (M.erase A).filter (fun B => u ∈ B)
  let Sv := (M.erase A).filter (fun C => v ∈ C)
  let Target := (W \ A) \ F
  have hmem_pair : ∀ p ∈ Su ×ˢ Sv, ∃ w ∈ Target, w ∈ p.1 ∩ p.2 := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := 𝓇.mp                  hp
    obtain ⟨hp1e, hu1⟩ := 𝒜.mp                 hp1
    obtain ⟨hp2e, hv2⟩ := 𝒜.mp                 hp2
    obtain ⟨h1A, h1M⟩ := 𝒩.mp                hp1e
    obtain ⟨h2A, h2M⟩ := 𝒩.mp                hp2e
    have h12 : p.1 ≠ p.2 := by
      intro hEq
      have h2 : ({u, v} : Finset (Fin n)) ⊆ A ∩ p.1 := by
        intro z hz
        simp only [𝒯                , 𝒬                   ] at hz
        rcases hz with rfl | rfl
        · exact 𝒥.mpr                ⟨huA, hu1⟩
        · exact 𝒥.mpr                ⟨hvA, hEq ▸ hv2⟩
      have hc := 𝒪                   h2
      rw [𝒵                huv] at hc
      have := hlin A hAM p.1 h1M h1A.symm
      omega
    obtain ⟨w, hw⟩ := hinter p.1 h1M p.2 h2M h12
    obtain ⟨hw1, hw2⟩ := 𝒥.mp                hw
    have hwW : w ∈ W := hsubW p.1 h1M hw1
    have hwnA : w ∉ A := by
      intro hwA
      by_cases hwu : w = u
      · subst w
        have h2 : ({u, v} : Finset (Fin n)) ⊆ A ∩ p.2 := by
          intro z hz
          simp only [𝒯                , 𝒬                   ] at hz
          rcases hz with rfl | rfl
          · exact 𝒥.mpr                ⟨huA, hw2⟩
          · exact 𝒥.mpr                ⟨hvA, hv2⟩
        have hc := 𝒪                   h2
        rw [𝒵                huv] at hc
        have := hlin A hAM p.2 h2M h2A.symm
        omega
      · have h2 : ({u, w} : Finset (Fin n)) ⊆ A ∩ p.1 := by
          intro z hz
          simp only [𝒯                , 𝒬                   ] at hz
          rcases hz with rfl | rfl
          · exact 𝒥.mpr                ⟨huA, hu1⟩
          · exact 𝒥.mpr                ⟨hwA, hw1⟩
        have hc := 𝒪                   h2
        rw [𝒵                (Ne.symm hwu)] at hc
        have := hlin A hAM p.1 h1M h1A.symm
        omega
    have hwnF : w ∉ F := hFavoid p.1 hp1e p.2 hp2e hu1 hv2 w hw
    exact ⟨w, 𝒶.mpr                ⟨𝒶.mpr                ⟨hwW, hwnA⟩, hwnF⟩, hw⟩
  choose f hfT hfI using hmem_pair
  have hcard : (Su ×ˢ Sv).card ≤ Target.card := by
    refine 𝓱                           
      (fun p => if hp : p ∈ Su ×ˢ Sv then f p hp else u) ?_ ?_
    · intro p hp
      have hp' : p ∈ Su ×ˢ Sv := 𝓑.mp              hp
      simp only [dif_pos hp']
      exact 𝓑.mpr              (hfT p hp')
    · intro p₁ hp₁ p₂ hp₂ hEq
      have hp₁' : p₁ ∈ Su ×ˢ Sv := 𝓑.mp              hp₁
      have hp₂' : p₂ ∈ Su ×ˢ Sv := 𝓑.mp              hp₂
      simp only [dif_pos hp₁', dif_pos hp₂'] at hEq
      set w := f p₁ hp₁'
      have hwT : w ∈ Target := hfT p₁ hp₁'
      have hwnA : w ∉ A := (𝒶.mp                (𝒶.mp                hwT).1).2
      have hwu : w ≠ u := fun h => hwnA (h ▸ huA)
      have hwv : w ≠ v := fun h => hwnA (h ▸ hvA)
      obtain ⟨hp1a, hp1b⟩ := 𝓇.mp                  hp₁'
      obtain ⟨hp2a, hp2b⟩ := 𝓇.mp                  hp₂'
      obtain ⟨h1aM, hu1a⟩ := 𝒜.mp                 hp1a
      obtain ⟨h1bM, hv1b⟩ := 𝒜.mp                 hp1b
      obtain ⟨h2aM, hu2a⟩ := 𝒜.mp                 hp2a
      obtain ⟨h2bM, hv2b⟩ := 𝒜.mp                 hp2b
      obtain ⟨hw1a, hw1b⟩ := 𝒥.mp                (hfI p₁ hp₁')
      have hw2_inter : w ∈ p₂.1 ∩ p₂.2 := hEq ▸ hfI p₂ hp₂'
      obtain ⟨hw2a, hw2b⟩ := 𝒥.mp                hw2_inter
      have heq1 : p₁.1 = p₂.1 := by
        by_contra hne
        have h2 : ({u, w} : Finset (Fin n)) ⊆ p₁.1 ∩ p₂.1 := by
          intro z hz
          simp only [𝒯                , 𝒬                   ] at hz
          rcases hz with rfl | rfl
          · exact 𝒥.mpr                ⟨hu1a, hu2a⟩
          · exact 𝒥.mpr                ⟨hw1a, hw2a⟩
        have hc := 𝒪                   h2
        rw [𝒵                (Ne.symm hwu)] at hc
        have := hlin p₁.1 (𝒞                       h1aM) p₂.1 (𝒞                       h2aM) hne
        omega
      have heq2 : p₁.2 = p₂.2 := by
        by_contra hne
        have h2 : ({v, w} : Finset (Fin n)) ⊆ p₁.2 ∩ p₂.2 := by
          intro z hz
          simp only [𝒯                , 𝒬                   ] at hz
          rcases hz with rfl | rfl
          · exact 𝒥.mpr                ⟨hv1b, hv2b⟩
          · exact 𝒥.mpr                ⟨hw1b, hw2b⟩
        have hc := 𝒪                   h2
        rw [𝒵                (Ne.symm hwv)] at hc
        have := hlin p₁.2 (𝒞                       h1bM) p₂.2 (𝒞                       h2bM) hne
        omega
      exact Prod.ext heq1 heq2
  rw [𝓽                  ] at hcard
  rwa [𝒽                           hFsub] at hcard

private lemma pairwise_inter_sum_eq {n : ℕ} (M : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card ≤ 1)
    (hinter : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).Nonempty)
    {A : Finset (Fin n)} (hAM : A ∈ M) :
    M.card = 1 + ∑ u ∈ A, ((M.erase A).filter (fun B => u ∈ B)).card := by
  have hpw : (A : Set (Fin n)).PairwiseDisjoint
      (fun u => (M.erase A).filter (fun B => u ∈ B)) := by
    intro u hu v hv huv
    change Disjoint _ _
    rw [𝒷                   ]
    intro B hBu hBv
    obtain ⟨hBe, huB⟩ := 𝒜.mp                 hBu
    obtain ⟨_, hvB⟩ := 𝒜.mp                 hBv
    obtain ⟨hBA, hBM⟩ := 𝒩.mp                hBe
    have h2 : ({u, v} : Finset (Fin n)) ⊆ A ∩ B := by
      intro z hz
      simp only [𝒯                , 𝒬                   ] at hz
      rcases hz with rfl | rfl
      · exact 𝒥.mpr                ⟨hu, huB⟩
      · exact 𝒥.mpr                ⟨hv, hvB⟩
    have hc := 𝒪                   h2
    rw [𝒵                huv] at hc
    have := hlin A hAM B hBM hBA.symm
    omega
  have hunion : A.biUnion (fun u => (M.erase A).filter (fun B => u ∈ B)) = M.erase A := by
    ext B
    simp only [𝒹                 , 𝒜                ]
    constructor
    · rintro ⟨_, _, hBe, _⟩; exact hBe
    · intro hBe
      obtain ⟨hBA, hBM⟩ := 𝒩.mp                hBe
      obtain ⟨u, hu⟩ := hinter A hAM B hBM hBA.symm
      obtain ⟨huA, huB⟩ := 𝒥.mp                hu
      exact ⟨u, huA, hBe, huB⟩
  have heq : (M.erase A).card = ∑ u ∈ A, ((M.erase A).filter (fun B => u ∈ B)).card := by
    calc (M.erase A).card
        = (A.biUnion (fun u => (M.erase A).filter (fun B => u ∈ B))).card :=
          congrArg 𝓧           hunion.symm
      _ = ∑ u ∈ A, ((M.erase A).filter (fun B => u ∈ B)).card := 𝓁                   hpw
  have hadd := 𝓴                         hAM
  omega

/-- Any pairwise-intersecting linear family M of >=3-sets inside a 12-set W has |M| <= 11. -/
theorem pairwise_inter_12_le_11 {n : ℕ} (M : Finset (Finset (Fin n)))
    (W : Finset (Fin n)) (hW : W.card = 12)
    (hsubW : ∀ A ∈ M, A ⊆ W)
    (hsize : ∀ A ∈ M, 3 ≤ A.card)
    (hlin : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card ≤ 1)
    (hinter : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).Nonempty) :
    M.card ≤ 11 := by
  by_cases hall5 : ∀ A ∈ M, 5 ≤ A.card
  · have hp := ordered_pairs_le M W hsubW hlin
    rw [hW] at hp
    have hlo : 20 * M.card ≤ ∑ A ∈ M, A.card * (A.card - 1) := by
      calc 20 * M.card = ∑ _A ∈ M, 20 := by simp [mul_comm]
        _ ≤ ∑ A ∈ M, A.card * (A.card - 1) := by
            refine 𝒱                 fun A hA => ?_
            have h5 := hall5 A hA
            exact 𝓘              h5 (by omega : 4 ≤ A.card - 1)
    omega
  · push Not at hall5
    obtain ⟨A, hAM, hAlt5⟩ := hall5
    have hAge3 := hsize A hAM
    have hAne : A.Nonempty := 𝒴.mp               (by omega)
    let deg (u : Fin n) := ((M.erase A).filter (fun B => u ∈ B)).card
    obtain ⟨u₁, hu₁A, hu₁max⟩ := 𝒿                       A deg hAne
    have hA₁ne : (A.erase u₁).Nonempty := 𝒴.mp               (by rw [𝒰                        hu₁A]; omega)
    obtain ⟨u₂, hu₂A₁, hu₂max⟩ := 𝒿                       (A.erase u₁) deg hA₁ne
    obtain ⟨hu₂₁, hu₂A⟩ := 𝒩.mp                hu₂A₁
    have hx₁_le : deg u₁ ≤ 4 := by
      have htot := pairwise_inter_degree_le M W hW hsubW hsize hlin u₁ (hsubW A hAM hu₁A)
      have hsub : insert A ((M.erase A).filter (fun B => u₁ ∈ B)) ⊆ M.filter (fun B => u₁ ∈ B) := by
        intro B hB
        rcases 𝒯.mp                 hB with rfl | hB
        · exact 𝒜.mpr                 ⟨hAM, hu₁A⟩
        · obtain ⟨hBe, huB⟩ := 𝒜.mp                 hB
          exact 𝒜.mpr                 ⟨𝒞                       hBe, huB⟩
      have hnot : A ∉ (M.erase A).filter (fun B => u₁ ∈ B) := by simp
      have hc := 𝒪                   hsub
      rw [𝓒                            hnot] at hc
      dsimp [deg]
      omega
    have hx₂_le_x₁ : deg u₂ ≤ deg u₁ := hu₁max u₂ hu₂A
    have hprod : deg u₁ * deg u₂ ≤ 12 - A.card := by
      have h1 := pairwise_inter_prod_bound M W hsubW hlin hinter hAM hu₁A hu₂A hu₂₁.symm ∅
        (𝔵                   _) (fun _ _ _ _ _ _ _ _ hw => by simp at hw)
      have hWA : (W \ A).card = 12 - A.card := by
        rw [𝒽                           (hsubW A hAM), hW]
      simpa [deg, hWA] using h1
    have hsum : M.card ≤ 1 + deg u₁ + (A.card - 1) * deg u₂ := by
      rw [pairwise_inter_sum_eq M hlin hinter hAM]
      have hsplit : ∑ u ∈ A, deg u = deg u₁ + ∑ u ∈ A.erase u₁, deg u :=
        (𝒸                    A deg hu₁A).symm
      have hrest : ∑ u ∈ A.erase u₁, deg u ≤ (A.card - 1) * deg u₂ := by
        calc ∑ u ∈ A.erase u₁, deg u ≤ ∑ _u ∈ A.erase u₁, deg u₂ :=
              𝒱                 fun u hu => hu₂max u hu
          _ = (A.card - 1) * deg u₂ := by rw [𝓍               , 𝒰                        hu₁A, smul_eq_mul]
      dsimp [deg] at hsplit hrest ⊢
      omega
    set x₁ := deg u₁
    set x₂ := deg u₂
    have hA_cases : A.card = 3 ∨ A.card = 4 := by omega
    rcases hA_cases with hA3 | hA4
    · rw [hA3] at hprod hsum
      interval_cases x₁ <;> omega
    · rw [hA4] at hprod hsum
      interval_cases x₁ <;> omega

/-- If M also avoids a partition P of the 12-set W into 6 disjoint pairs, then |M| <= 10. -/
theorem pairwise_inter_12_avoid_pairs_le_10 {n : ℕ} (M : Finset (Finset (Fin n)))
    (W : Finset (Fin n)) (hW : W.card = 12)
    (hsubW : ∀ A ∈ M, A ⊆ W)
    (hsize : ∀ A ∈ M, 3 ≤ A.card)
    (hlin : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).card ≤ 1)
    (hinter : ∀ A ∈ M, ∀ B ∈ M, A ≠ B → (A ∩ B).Nonempty)
    (partner : Fin n → Fin n)
    (hpart_mem : ∀ x ∈ W, partner x ∈ W)
    (hpart_invol : ∀ x ∈ W, partner (partner x) = x)
    (havoid : ∀ A ∈ M, ∀ x ∈ A, partner x ∉ A) :
    M.card ≤ 10 := by
  by_cases hall5 : ∀ A ∈ M, 5 ≤ A.card
  · have hp := ordered_pairs_le M W hsubW hlin
    rw [hW] at hp
    have hlo : 20 * M.card ≤ ∑ A ∈ M, A.card * (A.card - 1) := by
      calc 20 * M.card = ∑ _A ∈ M, 20 := by simp [mul_comm]
        _ ≤ ∑ A ∈ M, A.card * (A.card - 1) := by
            refine 𝒱                 fun A hA => ?_
            have h5 := hall5 A hA
            exact 𝓘              h5 (by omega : 4 ≤ A.card - 1)
    omega
  · push Not at hall5
    obtain ⟨A, hAM, hAlt5⟩ := hall5
    have hAge3 := hsize A hAM
    have hAne : A.Nonempty := 𝒴.mp               (by omega)
    let deg (u : Fin n) := ((M.erase A).filter (fun B => u ∈ B)).card
    obtain ⟨u₁, hu₁A, hu₁max⟩ := 𝒿                       A deg hAne
    have hA₁ne : (A.erase u₁).Nonempty := 𝒴.mp               (by rw [𝒰                        hu₁A]; omega)
    obtain ⟨u₂, hu₂A₁, hu₂max⟩ := 𝒿                       (A.erase u₁) deg hA₁ne
    obtain ⟨hu₂₁, hu₂A⟩ := 𝒩.mp                hu₂A₁
    have hx₁_le : deg u₁ ≤ 4 := by
      have htot := pairwise_inter_degree_le M W hW hsubW hsize hlin u₁ (hsubW A hAM hu₁A)
      have hsub : insert A ((M.erase A).filter (fun B => u₁ ∈ B)) ⊆ M.filter (fun B => u₁ ∈ B) := by
        intro B hB
        rcases 𝒯.mp                 hB with rfl | hB
        · exact 𝒜.mpr                 ⟨hAM, hu₁A⟩
        · obtain ⟨hBe, huB⟩ := 𝒜.mp                 hB
          exact 𝒜.mpr                 ⟨𝒞                       hBe, huB⟩
      have hnot : A ∉ (M.erase A).filter (fun B => u₁ ∈ B) := by simp
      have hc := 𝒪                   hsub
      rw [𝓒                            hnot] at hc
      dsimp [deg]
      omega
    have hx₂_le_x₁ : deg u₂ ≤ deg u₁ := hu₁max u₂ hu₂A
    let F : Finset (Fin n) := {partner u₁, partner u₂}
    have hp12 : partner u₁ ≠ partner u₂ := by
      intro hEq
      have hu1W := hsubW A hAM hu₁A
      have hu2W := hsubW A hAM hu₂A
      have h1 := hpart_invol u₁ hu1W
      have h2 := hpart_invol u₂ hu2W
      rw [hEq] at h1
      exact hu₂₁.symm (h1.symm.trans h2)
    have hFcard : F.card = 2 := 𝒵                hp12
    have hFsub : F ⊆ W \ A := by
      intro z hz
      simp only [F, 𝒯                , 𝒬                   ] at hz
      rcases hz with rfl | rfl
      · exact 𝒶.mpr                ⟨hpart_mem u₁ (hsubW A hAM hu₁A), havoid A hAM u₁ hu₁A⟩
      · exact 𝒶.mpr                ⟨hpart_mem u₂ (hsubW A hAM hu₂A), havoid A hAM u₂ hu₂A⟩
    have hFavoid : ∀ B ∈ M.erase A, ∀ C ∈ M.erase A, u₁ ∈ B → u₂ ∈ C → ∀ w ∈ B ∩ C, w ∉ F := by
      intro B hBe C hCe hu1B hu2C w hw hwF
      obtain ⟨hwB, hwC⟩ := 𝒥.mp                hw
      simp only [F, 𝒯                , 𝒬                   ] at hwF
      rcases hwF with rfl | rfl
      · exact havoid B (𝒞                       hBe) u₁ hu1B hwB
      · exact havoid C (𝒞                       hCe) u₂ hu2C hwC
    have hprod : deg u₁ * deg u₂ ≤ 10 - A.card := by
      have h1 := pairwise_inter_prod_bound M W hsubW hlin hinter hAM hu₁A hu₂A hu₂₁.symm F hFsub hFavoid
      have hWA : (W \ A).card = 12 - A.card := by
        rw [𝒽                           (hsubW A hAM), hW]
      rw [hWA, hFcard] at h1
      dsimp [deg] at h1 ⊢
      omega
    have hsum : M.card ≤ 1 + deg u₁ + (A.card - 1) * deg u₂ := by
      rw [pairwise_inter_sum_eq M hlin hinter hAM]
      have hsplit : ∑ u ∈ A, deg u = deg u₁ + ∑ u ∈ A.erase u₁, deg u :=
        (𝒸                    A deg hu₁A).symm
      have hrest : ∑ u ∈ A.erase u₁, deg u ≤ (A.card - 1) * deg u₂ := by
        calc ∑ u ∈ A.erase u₁, deg u ≤ ∑ _u ∈ A.erase u₁, deg u₂ :=
              𝒱                 fun u hu => hu₂max u hu
          _ = (A.card - 1) * deg u₂ := by rw [𝓍               , 𝒰                        hu₁A, smul_eq_mul]
      dsimp [deg] at hsplit hrest ⊢
      omega
    set x₁ := deg u₁
    set x₂ := deg u₂
    have hA_cases : A.card = 3 ∨ A.card = 4 := by omega
    rcases hA_cases with hA3 | hA4
    · rw [hA3] at hprod hsum
      interval_cases x₁ <;> omega
    · rw [hA4] at hprod hsum
      interval_cases x₁ <;> omega

/-- At `n = 2*r^2 - 2*r + 1` (r >= 3) and `K.card = 2*n`, no block in K can intersect all other 2n-1 blocks. -/
theorem steiner_boundary_no_universal {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hn : n = 2 * r * r - 2 * r + 1) (hK : K.card = 2 * n)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {A₀ : Finset (Fin n)} (hA₀ : A₀ ∈ K)
    (hmeet : ∀ B ∈ K.erase A₀, (A₀ ∩ B).Nonempty) : False := by
  have hpairs : ∑ A ∈ K, A.card * (A.card - 1) ≤ n * (n - 1) := by
    have h := ordered_pairs_le K 𝒦           (fun _ _ => 𝓃                  _) hlin
    simpa [𝓊               , 𝓈               ] using h
  have hnr : n - 1 = 2 * r * (r - 1) := by
    have h1 : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
    have h2 : 1 ≤ r := by omega
    have h3 : 1 ≤ n := by omega
    zify [h1, h2, h3] at hn ⊢
    nlinarith only [hn]
  have htot_eq : n * (n - 1) = K.card * (r * (r - 1)) := by
    rw [hK, hnr]
    ring
  have hterm_ge : ∀ A ∈ K, r * (r - 1) ≤ A.card * (A.card - 1) := by
    intro A hA
    have := hsize A hA
    exact 𝓘              this (𝓫                    this 1)
  have hA₀_eq : A₀.card * (A₀.card - 1) = r * (r - 1) := by
    have hsplit : ∑ A ∈ K, A.card * (A.card - 1) =
        A₀.card * (A₀.card - 1) + ∑ A ∈ K.erase A₀, A.card * (A.card - 1) :=
      (𝒸                    K (fun A => A.card * (A.card - 1)) hA₀).symm
    have hrest : (K.card - 1) * (r * (r - 1)) ≤ ∑ A ∈ K.erase A₀, A.card * (A.card - 1) := by
      calc (K.card - 1) * (r * (r - 1))
          = (K.erase A₀).card * (r * (r - 1)) := by rw [𝒰                        hA₀]
        _ = ∑ _A ∈ K.erase A₀, r * (r - 1) := by simp
        _ ≤ ∑ A ∈ K.erase A₀, A.card * (A.card - 1) :=
            𝒱                 fun A hA => hterm_ge A (𝒞                       hA)
    have hge := hterm_ge A₀ hA₀
    have hKpos : 1 ≤ K.card := 𝒴.mpr               ⟨A₀, hA₀⟩
    have hmul : K.card * (r * (r - 1)) = r * (r - 1) + (K.card - 1) * (r * (r - 1)) := by
      cases hc : K.card with
      | zero => omega
      | succ k => simp [Nat.succ_mul, 𝔍           ]
    omega
  have hA₀_card : A₀.card = r := by
    have hge := hsize A₀ hA₀
    by_contra hne
    have hgt : r + 1 ≤ A₀.card := by omega
    have h1 : (r + 1) * r ≤ A₀.card * (A₀.card - 1) :=
      𝓘              hgt (by omega : r ≤ A₀.card - 1)
    have h2 : r * (r - 1) < (r + 1) * r := by
      have h3 : 1 ≤ r := by omega
      zify [h3]
      nlinarith only [hr]
    omega
  -- Bound each vertex star degree on A0
  have hstar_le : ∀ v ∈ A₀, ((K.erase A₀).filter (fun B => v ∈ B)).card ≤ 2 * r - 1 := by
    intro v hvA₀
    let Sv := (K.erase A₀).filter (fun B => v ∈ B)
    have hpw : (Sv : Set (Finset (Fin n))).PairwiseDisjoint (fun B => B.erase v) := by
      intro B hB C hC hBC
      obtain ⟨hBe, hvB⟩ := 𝒜.mp                 hB
      obtain ⟨hCe, hvC⟩ := 𝒜.mp                 hC
      change Disjoint (B.erase v) (C.erase v)
      rw [𝒷                   ]
      intro y hyB hyC
      obtain ⟨hyv, hyB'⟩ := 𝒩.mp                hyB
      obtain ⟨_, hyC'⟩ := 𝒩.mp                hyC
      have h2 : ({v, y} : Finset (Fin n)) ⊆ B ∩ C := by
        intro z hz
        simp only [𝒯                , 𝒬                   ] at hz
        rcases hz with rfl | rfl
        · exact 𝒥.mpr                ⟨hvB, hvC⟩
        · exact 𝒥.mpr                ⟨hyB', hyC'⟩
      have hc := 𝒪                   h2
      rw [𝒵                (Ne.symm hyv)] at hc
      have := hlin B (𝒞                       hBe) C (𝒞                       hCe) hBC
      omega
    have hsub : Sv.biUnion (fun B => B.erase v) ⊆ 𝒦           \ A₀ := by
      intro y hy
      obtain ⟨B, hB, hyB⟩ := 𝒹.mp                  hy
      obtain ⟨hBe, hvB⟩ := 𝒜.mp                 hB
      obtain ⟨hBA₀, hBK⟩ := 𝒩.mp                hBe
      obtain ⟨hyv, hyB'⟩ := 𝒩.mp                hyB
      refine 𝒶.mpr                ⟨𝒢               y, fun hyA₀ => ?_⟩
      have h2 : ({v, y} : Finset (Fin n)) ⊆ A₀ ∩ B := by
        intro z hz
        simp only [𝒯                , 𝒬                   ] at hz
        rcases hz with rfl | rfl
        · exact 𝒥.mpr                ⟨hvA₀, hvB⟩
        · exact 𝒥.mpr                ⟨hyA₀, hyB'⟩
      have hc := 𝒪                   h2
      rw [𝒵                (Ne.symm hyv)] at hc
      have := hlin A₀ hA₀ B hBK hBA₀.symm
      omega
    have hbud : Sv.card * (r - 1) ≤ n - r := by
      calc Sv.card * (r - 1) = ∑ _B ∈ Sv, (r - 1) := by simp
        _ ≤ ∑ B ∈ Sv, (B.erase v).card := by
            refine 𝒱                 fun B hB => ?_
            obtain ⟨hBe, hvB⟩ := 𝒜.mp                 hB
            rw [𝒰                        hvB]
            have := hsize B (𝒞                       hBe)
            omega
        _ = (Sv.biUnion (fun B => B.erase v)).card := (𝓁                   hpw).symm
        _ ≤ (𝒦           \ A₀).card := 𝒪                   hsub
        _ = n - r := by
            rw [𝒽                           (𝓃                  A₀), 𝓊               ,
              𝓈               , hA₀_card]
    have hnr2 : n - r = (2 * r - 1) * (r - 1) := by
      have h1 : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
      have h2 : r ≤ n := by
        zify [h1] at hn
        have : (r : ℤ) ≤ 2 * (r : ℤ) * (r : ℤ) - 2 * (r : ℤ) + 1 := by nlinarith only [hr]
        omega
      zify [h1, h2, (show 1 ≤ 2 * r by omega), (show 1 ≤ r by omega)] at hn ⊢
      nlinarith only [hn]
    rw [hnr2] at hbud
    exact 𝓜                          hbud (by omega)
  have hcover : K.erase A₀ ⊆ A₀.biUnion (fun v => (K.erase A₀).filter (fun B => v ∈ B)) := by
    intro B hBe
    obtain ⟨v, hv⟩ := hmeet B hBe
    obtain ⟨hvA₀, hvB⟩ := 𝒥.mp                hv
    exact 𝒹.mpr                  ⟨v, hvA₀, 𝒜.mpr                 ⟨hBe, hvB⟩⟩
  have hcard_le : 2 * n - 1 ≤ r * (2 * r - 1) := by
    calc 2 * n - 1 = (K.erase A₀).card := by rw [𝒰                        hA₀, hK]
      _ ≤ (A₀.biUnion (fun v => (K.erase A₀).filter (fun B => v ∈ B))).card :=
          𝒪                   hcover
      _ ≤ ∑ v ∈ A₀, ((K.erase A₀).filter (fun B => v ∈ B)).card := 𝓦                     
      _ ≤ ∑ _v ∈ A₀, (2 * r - 1) := 𝒱                 hstar_le
      _ = r * (2 * r - 1) := by rw [𝓍               , hA₀_card, smul_eq_mul]
  have h1 : 2 * r ≤ 2 * r * r := by nlinarith
  zify [h1, (show 1 ≤ 2 * n by omega), (show 1 ≤ 2 * r by omega)] at hn hcard_le
  nlinarith

/-- At n = 15, r = 3, any linear hypergraph K with min block size >= 3, a 3-block T,
    and no 3 pairwise disjoint blocks has `K.card <= 27`.
    Takes the 3-star budget lemma as a parameter to avoid duplicating `Star` machinery. -/
theorem n15_card_le_27 (K : Finset (Finset (Fin 15)))
    (hwit : ∃ T ∈ K, T.card = 3)
    (hsize : ∀ A ∈ K, 3 ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (htri : ¬ ∃ S ⊆ K, S.card = 3 ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B)
    (hgreedy : ∀ {T : Finset (Fin 15)}, T ∈ K → T.card = 3 →
      ∀ {p₁ p₂ p₃ : Fin 15}, p₁ ∈ T → p₂ ∈ T → p₃ ∈ T → p₁ ≠ p₂ → p₁ ≠ p₃ → p₂ ≠ p₃ →
      ((K.erase T).filter (fun A => p₁ ∈ A)).Nonempty →
      ∃ a : ℕ, 2 ≤ a ∧ ((K.erase T).filter (fun A => p₁ ∈ A)).card * a ≤ 12 ∧
        (a < ((K.erase T).filter (fun A => p₂ ∈ A)).card →
          (((K.erase T).filter (fun A => p₂ ∈ A)).card - a) *
            (((K.erase T).filter (fun A => p₃ ∈ A)).card - a) + a * 2 ≤ 12)) :
    K.card ≤ 27 := by
  obtain ⟨T, hT, hTcard⟩ := hwit
  let Star (p : Fin 15) : Finset (Finset (Fin 15)) := (K.erase T).filter (fun A => p ∈ A)
  let Hit := (K.erase T).filter (fun A => (T ∩ A).Nonempty)
  let Disj := (K.erase T).filter (fun A => Disjoint T A)
  let W : Finset (Fin 15) := 𝒦           \ T
  have hW_card : W.card = 12 := by
    rw [𝒽                           (𝓃                  T), 𝓊               , 𝓈               , hTcard]
  have hpart : (K.erase T).card = Hit.card + Disj.card := by
    have hdisj_eq : Disj = (K.erase T).filter (fun A => ¬ (T ∩ A).Nonempty) := by
      ext A
      simp only [Disj, 𝒜                , 𝓏                               ,
        𝓀                                 ]
    rw [hdisj_eq]
    exact (𝓅                                      (s := K.erase T)
      (p := fun A => (T ∩ A).Nonempty)).symm
  have hKcard : K.card = 1 + Hit.card + Disj.card := by
    have := 𝓴                         hT
    omega
  have hDisj_subW : ∀ A ∈ Disj, A ⊆ W := by
    intro A hA v hv
    have hd : Disjoint T A := (𝒜.mp                 hA).2
    exact 𝒶.mpr                ⟨𝒢               v, fun hvT => 𝒷.mp                    hd hvT hv⟩
  have hDisj_size : ∀ A ∈ Disj, 3 ≤ A.card := fun A hA =>
    hsize A (𝒞                       (𝒜.mp                 hA).1)
  have hDisj_lin : ∀ A ∈ Disj, ∀ B ∈ Disj, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB =>
    hlin A (𝒞                       (𝒜.mp                 hA).1)
      B (𝒞                       (𝒜.mp                 hB).1)
  have hDisj_inter : ∀ A ∈ Disj, ∀ B ∈ Disj, A ≠ B → (A ∩ B).Nonempty := by
    intro A hA B hB hAB
    by_contra hnot
    have hAB_disj : Disjoint A B :=
      𝓀.mpr                                  (𝓏.mp                                hnot)
    obtain ⟨hAe, hTA⟩ := 𝒜.mp                 hA
    obtain ⟨hBe, hTB⟩ := 𝒜.mp                 hB
    obtain ⟨hAT, hAK⟩ := 𝒩.mp                hAe
    obtain ⟨hBT, hBK⟩ := 𝒩.mp                hBe
    apply htri
    refine ⟨{T, A, B}, ?_, ?_, ?_⟩
    · intro Z hZ
      simp only [𝒯                , 𝒬                   ] at hZ
      rcases hZ with rfl | rfl | rfl <;> assumption
    · rw [𝓒                            (by simp [hAT.symm, hBT.symm]), 𝒵                hAB]
    · intro X hX Y hY hXY
      simp only [𝒯                , 𝒬                   ] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
      · exact (hXY rfl).elim
      · exact hTA
      · exact hTB
      · exact hTA.symm
      · exact (hXY rfl).elim
      · exact hAB_disj
      · exact hTB.symm
      · exact hAB_disj.symm
      · exact (hXY rfl).elim
  have hDisj_le11 : Disj.card ≤ 11 :=
    pairwise_inter_12_le_11 Disj W hW_card hDisj_subW hDisj_size hDisj_lin hDisj_inter
  -- Pick top 3 vertices p1, p2, p3 of T ordered by Star degree
  have hTne : T.Nonempty := 𝒴.mp               (by omega)
  obtain ⟨p₁, hp₁T, hp₁max⟩ := 𝒿                       T (fun p => (Star p).card) hTne
  have hT₁_card : (T.erase p₁).card = 2 := by rw [𝒰                        hp₁T, hTcard]
  obtain ⟨p₂, hp₂T₁, hp₂max⟩ := 𝒿                       (T.erase p₁) (fun p => (Star p).card)
    (𝒴.mp               (by omega))
  obtain ⟨hp₂₁, hp₂T⟩ := 𝒩.mp                hp₂T₁
  have hT₂_card : ((T.erase p₁).erase p₂).card = 1 := by
    rw [𝒰                        hp₂T₁, hT₁_card]
  obtain ⟨p₃, hp₃_eq⟩ := 𝓚.mp                  hT₂_card
  have hp₃T₂ : p₃ ∈ (T.erase p₁).erase p₂ := by rw [hp₃_eq]; simp
  obtain ⟨hp₃₂, hp₃T₁⟩ := 𝒩.mp                hp₃T₂
  obtain ⟨hp₃₁, hp₃T⟩ := 𝒩.mp                hp₃T₁
  have he₂₁ : (Star p₂).card ≤ (Star p₁).card := hp₁max p₂ hp₂T
  have he₃₂ : (Star p₃).card ≤ (Star p₂).card := hp₂max p₃ hp₃T₁
  have hHit_le : Hit.card ≤ (Star p₁).card + (Star p₂).card + (Star p₃).card := by
    have hsub : Hit ⊆ T.biUnion Star := by
      intro A hA
      obtain ⟨hAe, p, hp⟩ := 𝒜.mp                 hA
      obtain ⟨hpT, hpA⟩ := 𝒥.mp                hp
      exact 𝒹.mpr                  ⟨p, hpT, 𝒜.mpr                 ⟨hAe, hpA⟩⟩
    have hsum : ∑ p ∈ T, (Star p).card = (Star p₁).card + (Star p₂).card + (Star p₃).card := by
      rw [← 𝒸                    T (fun p => (Star p).card) hp₁T,
          ← 𝒸                    (T.erase p₁) (fun p => (Star p).card) hp₂T₁, hp₃_eq,
          𝔤                   , add_assoc]
    calc Hit.card ≤ (T.biUnion Star).card := 𝒪                   hsub
      _ ≤ ∑ p ∈ T, (Star p).card := 𝓦                     
      _ = (Star p₁).card + (Star p₂).card + (Star p₃).card := hsum
  -- Pairwise disjointness and subset W for Star p1
  have hpw₁ : (Star p₁ : Set (Finset (Fin 15))).PairwiseDisjoint (fun A => A.erase p₁) := by
    intro A hA B hB hAB
    obtain ⟨hAe, hpA⟩ := 𝒜.mp                 hA
    obtain ⟨hBe, hpB⟩ := 𝒜.mp                 hB
    change Disjoint (A.erase p₁) (B.erase p₁)
    rw [𝒷                   ]
    intro q hqA hqB
    obtain ⟨hqp, hqA'⟩ := 𝒩.mp                hqA
    obtain ⟨_, hqB'⟩ := 𝒩.mp                hqB
    have h2 : ({p₁, q} : Finset (Fin 15)) ⊆ A ∩ B := by
      intro z hz
      simp only [𝒯                , 𝒬                   ] at hz
      rcases hz with rfl | rfl
      · exact 𝒥.mpr                ⟨hpA, hpB⟩
      · exact 𝒥.mpr                ⟨hqA', hqB'⟩
    have hc := 𝒪                   h2
    rw [𝒵                (Ne.symm hqp)] at hc
    have := hlin A (𝒞                       hAe) B (𝒞                       hBe) hAB
    omega
  have hsubW₁ : ∀ A ∈ Star p₁, A.erase p₁ ⊆ W := by
    intro A hA q hq
    obtain ⟨hAe, hpA⟩ := 𝒜.mp                 hA
    obtain ⟨hAT, hAK⟩ := 𝒩.mp                hAe
    obtain ⟨hqp, hqA⟩ := 𝒩.mp                hq
    refine 𝒶.mpr                ⟨𝒢               q, fun hqT => ?_⟩
    have h2 : ({p₁, q} : Finset (Fin 15)) ⊆ T ∩ A := by
      intro z hz
      simp only [𝒯                , 𝒬                   ] at hz
      rcases hz with rfl | rfl
      · exact 𝒥.mpr                ⟨hp₁T, hpA⟩
      · exact 𝒥.mpr                ⟨hqT, hqA⟩
    have hc := 𝒪                   h2
    rw [𝒵                (Ne.symm hqp)] at hc
    have := hlin T hT A hAK hAT.symm
    omega
  have hbiU_sub : (Star p₁).biUnion (fun A => A.erase p₁) ⊆ W := by
    intro q hq
    obtain ⟨A, hA, hqA⟩ := 𝒹.mp                  hq
    exact hsubW₁ A hA hqA
  have hge2₁ : ∀ A ∈ Star p₁, 2 ≤ (A.erase p₁).card := by
    intro A hA
    obtain ⟨hAe, hpA⟩ := 𝒜.mp                 hA
    rw [𝒰                        hpA]
    have := hsize A (𝒞                       hAe)
    omega
  have he₁_cap : 2 * (Star p₁).card ≤ 12 := by
    calc 2 * (Star p₁).card = ∑ _A ∈ Star p₁, 2 := by simp [mul_comm]
      _ ≤ ∑ A ∈ Star p₁, (A.erase p₁).card := 𝒱                 hge2₁
      _ = ((Star p₁).biUnion (fun A => A.erase p₁)).card := (𝓁                   hpw₁).symm
      _ ≤ W.card := 𝒪                   hbiU_sub
      _ = 12 := hW_card
  by_cases he₁5 : (Star p₁).card ≤ 5
  · omega
  · have he₁6 : (Star p₁).card = 6 := by omega
    -- First bound Hit.card <= 16 using hgreedy!
    obtain ⟨a, ha_ge, ha_bud, h3star⟩ :=
      hgreedy hT hTcard hp₁T hp₂T hp₃T hp₂₁.symm hp₃₁.symm hp₃₂.symm
        (𝒴.mp               (by change 0 < (Star p₁).card; omega))
    have ha2 : a = 2 := by
      dsimp [Star] at he₁6
      rw [he₁6] at ha_bud
      omega
    have hHit_le16 : Hit.card ≤ 16 := by
      dsimp [Star] at h3star he₁6 he₂₁ he₃₂ hHit_le
      rw [ha2] at h3star
      by_cases he2_le4 : ((K.erase T).filter (fun A => p₂ ∈ A)).card ≤ 4
      · omega
      · have hgt2 : 2 < ((K.erase T).filter (fun A => p₂ ∈ A)).card := by omega
        have hmul := h3star hgt2
        have he2_cases : ((K.erase T).filter (fun A => p₂ ∈ A)).card = 5 ∨
            ((K.erase T).filter (fun A => p₂ ∈ A)).card = 6 := by omega
        rcases he2_cases with h5 | h6
        · rw [h5] at hmul; omega
        · rw [h6] at hmul; omega
    -- Second: since |Star p1| = 6, A.erase p1 partitions W into 6 disjoint pairs -> Disj.card <= 10!
    have hsum12 : ∑ A ∈ Star p₁, (A.erase p₁).card = 12 := by
      have hlo : 12 ≤ ∑ A ∈ Star p₁, (A.erase p₁).card := by
        calc 12 = ∑ _A ∈ Star p₁, 2 := by simp [he₁6]
          _ ≤ ∑ A ∈ Star p₁, (A.erase p₁).card := 𝒱                 hge2₁
      have hhi : ∑ A ∈ Star p₁, (A.erase p₁).card ≤ 12 := by
        rw [← 𝓁                   hpw₁]
        exact (𝒪                   hbiU_sub).trans hW_card.le
      omega
    have heq2 : ∀ A ∈ Star p₁, (A.erase p₁).card = 2 := by
      intro A hA
      by_contra hne2
      have hgt2 : 3 ≤ (A.erase p₁).card := by have := hge2₁ A hA; omega
      have hsplit : ∑ B ∈ Star p₁, (B.erase p₁).card =
          (A.erase p₁).card + ∑ B ∈ (Star p₁).erase A, (B.erase p₁).card :=
        (𝒸                    (Star p₁) (fun B => (B.erase p₁).card) hA).symm
      have hrest : 10 ≤ ∑ B ∈ (Star p₁).erase A, (B.erase p₁).card := by
        calc 10 = ∑ _B ∈ (Star p₁).erase A, 2 := by
              rw [𝓍               , 𝒰                        hA, he₁6]; simp
          _ ≤ ∑ B ∈ (Star p₁).erase A, (B.erase p₁).card :=
              𝒱                 fun B hB => hge2₁ B (𝒞                       hB)
      omega
    have hbiU_eq : (Star p₁).biUnion (fun A => A.erase p₁) = W := by
      refine 𝔴                              hbiU_sub ?_
      rw [𝓁                   hpw₁, hsum12, hW_card]
    have hcover_W : ∀ x ∈ W, ∃ A ∈ Star p₁, x ∈ A.erase p₁ := by
      intro x hxW
      rw [← hbiU_eq] at hxW
      exact 𝒹.mp                  hxW
    have hpair_W : ∀ x ∈ W, ∃ y ∈ W, y ≠ x ∧ ∃ A ∈ Star p₁, A.erase p₁ = {x, y} := by
      intro x hxW
      obtain ⟨A, hA, hxA⟩ := hcover_W x hxW
      have hc1 : ((A.erase p₁).erase x).card = 1 := by
        rw [𝒰                        hxA, heq2 A hA]
      obtain ⟨y, hy_eq⟩ := 𝓚.mp                  hc1
      have hy_mem : y ∈ (A.erase p₁).erase x := by rw [hy_eq]; simp
      obtain ⟨hyx, hyA⟩ := 𝒩.mp                hy_mem
      have hAe : A.erase p₁ = {x, y} := by
        rw [← 𝔱                   hxA, hy_eq]
      exact ⟨y, hsubW₁ A hA hyA, hyx, A, hA, hAe⟩
    let partner : Fin 15 → Fin 15 := fun x =>
      if hx : x ∈ W then Classical.choose (hpair_W x hx) else x
    have hpart_spec : ∀ x (hx : x ∈ W),
        partner x ∈ W ∧ partner x ≠ x ∧ ∃ A ∈ Star p₁, A.erase p₁ = {x, partner x} := by
      intro x hx
      simpa [partner, dif_pos hx] using Classical.choose_spec (hpair_W x hx)
    have hpart_invol : ∀ x ∈ W, partner (partner x) = x := by
      intro x hx
      obtain ⟨hyW, hyx, A, hA, hAe⟩ := hpart_spec x hx
      obtain ⟨_, hzy, B, hB, hBe⟩ := hpart_spec (partner x) hyW
      have hAB : A = B := by
        by_contra hne
        have hdis := hpw₁ hA hB hne
        have h1 : partner x ∈ A.erase p₁ := by rw [hAe]; simp
        have h2 : partner x ∈ B.erase p₁ := by rw [hBe]; simp
        exact 𝒷.mp                    hdis h1 h2
      subst hAB
      have hmem : partner (partner x) ∈ ({x, partner x} : Finset (Fin 15)) := by
        rw [← hAe, hBe]; simp
      simp only [𝒯                , 𝒬                   ] at hmem
      rcases hmem with h1 | h2
      · exact h1
      · exact (hzy h2).elim
    have havoid : ∀ D ∈ Disj, ∀ x ∈ D, partner x ∉ D := by
      intro D hD x hxD hpxD
      have hxW : x ∈ W := hDisj_subW D hD hxD
      obtain ⟨_, hpx_ne, A, hA, hAe⟩ := hpart_spec x hxW
      obtain ⟨hAe_er, hpA⟩ := 𝒜.mp                 hA
      have hAK : A ∈ K := 𝒞                       hAe_er
      have hDK : D ∈ K := 𝒞                       (𝒜.mp                 hD).1
      have hTD : Disjoint T D := (𝒜.mp                 hD).2
      have hDA : D ≠ A := by
        intro hEq
        exact 𝒷.mp                    hTD hp₁T (hEq ▸ hpA)
      have hxA : x ∈ A := 𝒞                       (by rw [hAe]; simp)
      have hpxA : partner x ∈ A := 𝒞                       (by rw [hAe]; simp)
      have h2 : ({x, partner x} : Finset (Fin 15)) ⊆ D ∩ A := by
        intro z hz
        simp only [𝒯                , 𝒬                   ] at hz
        rcases hz with rfl | rfl
        · exact 𝒥.mpr                ⟨hxD, hxA⟩
        · exact 𝒥.mpr                ⟨hpxD, hpxA⟩
      have hc := 𝒪                   h2
      rw [𝒵                (Ne.symm hpx_ne)] at hc
      have := hlin D hDK A hAK hDA
      omega
    have hDisj_le10 : Disj.card ≤ 10 :=
      pairwise_inter_12_avoid_pairs_le_10 Disj W hW_card hDisj_subW hDisj_size hDisj_lin
        hDisj_inter partner (fun x hx => (hpart_spec x hx).1) hpart_invol havoid
    omega

end E19Part3

namespace E19TutteBerge

open Finset
open scoped Classical

/-- Disjointness simple graph on `K`. -/
def disjGraph {n : ℕ} (K : Finset (Finset (Fin n))) : SimpleGraph K where
  Adj A B := A ≠ B ∧ Disjoint A.val B.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Join of `G` with a clique `Fin d`. -/
def joinClique {V : Type*} (G : SimpleGraph V) (d : ℕ) : SimpleGraph (V ⊕ Fin d) where
  Adj x y := match x, y with
    | Sum.inl a, Sum.inl b => G.Adj a b
    | Sum.inr i, Sum.inr j => i ≠ j
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
  symm := ⟨by
    intro x y h
    cases x <;> cases y <;> simp only at h ⊢
    · exact G.adj_symm h
    · exact h.symm⟩
  loopless := ⟨by
    intro x h
    cases x <;> simp only at h
    · exact G.loopless.irrefl _ h
    · exact h rfl⟩

theorem matching_or_component_partition {n : ℕ} (K : Finset (Finset (Fin n)))
    (hgt : n < K.card) (hle : K.card ≤ 2 * n) :
    (∃ L R : Fin (K.card - n) → Finset (Fin n), (∀ i, L i ∈ K) ∧ (∀ i, R i ∈ K) ∧
      𝓆                  L ∧ 𝓆                  R ∧ (∀ i j, L i ≠ R j) ∧
      ∀ i, Disjoint (L i) (R i)) ∨
    (∃ (S : Finset (Finset (Fin n))) (m : ℕ) (V : Fin m → Finset (Finset (Fin n))),
      S ⊆ K ∧
      (∀ c, (V c).Nonempty) ∧
      (∀ c, V c ⊆ K \ S) ∧
      (𝒦.biUnion           V = K \ S) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B) ∧
      (n + 1 ≤ ∑ c : Fin m, ((V c).card + 1) / 2) ∧
      (∑ c : Fin m, (V c).card + S.card = K.card)) := by
  let G := disjGraph K
  let d := 2 * n - K.card
  let G' := joinClique G d
  by_cases hpm : ∃ M : SimpleGraph.Subgraph G', M.IsPerfectMatching
  · left
    obtain ⟨M, hM⟩ := hpm
    have hex : ∀ x : K ⊕ Fin d, ∃! y, M.Adj x y := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
    choose partner hpart_adj hpart_uniq using hex
    have hpart_symm : ∀ x, partner (partner x) = x := by
      intro x
      exact (hpart_uniq (partner x) x (M.adj_symm (hpart_adj x))).symm
    have hpart_inj : 𝓆                  partner := by
      intro x y h
      calc x = partner (partner x) := (hpart_symm x).symm
        _ = partner (partner y) := congrArg partner h
        _ = y := hpart_symm y
    have hpart_ne : ∀ x, partner x ≠ x := by
      intro x hEq
      have hadj := hpart_adj x
      rw [hEq] at hadj
      exact M.loopless.irrefl x hadj
    -- X = elements of K matched to another element of K
    let X : Finset K := 𝒦.filter           (fun a : K => ∃ b : K, partner (Sum.inl a) = Sum.inl b)
    let Y : Finset K := 𝒦.filter           (fun a : K => ∃ j : Fin d, partner (Sum.inl a) = Sum.inr j)
    have hXY_card : X.card + Y.card = K.card := by
      have hYeq : Y = 𝒦.filter           (fun a : K => ¬ ∃ b : K, partner (Sum.inl a) = Sum.inl b) := by
        ext a
        simp only [Y, 𝒜                , 𝒢              , true_and]
        cases h : partner (Sum.inl a) with
        | inl b => simp
        | inr j => simp
      rw [hYeq]
      have h := 𝓅                                      (s := (𝒦           : Finset K))
        (p := fun a : K => ∃ b : K, partner (Sum.inl a) = Sum.inl b)
      simpa [X, 𝓉               ] using h
    have hY_le : Y.card ≤ d := by
      by_cases hYne : Y.Nonempty
      · obtain ⟨a₀, ha₀⟩ := hYne
        obtain ⟨j₀, _⟩ := (𝒜.mp                 ha₀).2
        have hY_in : ∀ a ∈ Y, ∃ j : Fin d, partner (Sum.inl a) = Sum.inr j := fun a ha =>
          (𝒜.mp                 ha).2
        choose f hf using hY_in
        have hcard : Y.card ≤ (𝒦           : Finset (Fin d)).card := by
          refine 𝓱                            (fun a => if ha : a ∈ Y then f a ha else j₀) ?_ ?_
          · intro a _; exact 𝓑.mpr              (𝒢               _)
          · intro a₁ ha₁ a₂ ha₂ hEq
            have ha₁' : a₁ ∈ Y := 𝓑.mp              ha₁
            have ha₂' : a₂ ∈ Y := 𝓑.mp              ha₂
            simp only [dif_pos ha₁', dif_pos ha₂'] at hEq
            have h1 := hf a₁ ha₁'
            have h2 := hf a₂ ha₂'
            rw [hEq] at h1
            exact Sum.inl.inj (hpart_inj (h1.trans h2.symm))
        simpa using hcard
      · rw [𝓏.mp                                hYne, 𝔂                ]
        exact 𝓲           d
    have hX_ge : 2 * (K.card - n) ≤ X.card := by omega
    -- Restrict partner to a fixed-point-free involution g on X
    have hX_pair : ∀ a ∈ X, ∃ b ∈ X, partner (Sum.inl a) = Sum.inl b := by
      intro a ha
      obtain ⟨b, hb⟩ := (𝒜.mp                 ha).2
      have hbX : b ∈ X := by
        refine 𝒜.mpr                 ⟨𝒢               b, a, ?_⟩
        rw [← hb, hpart_symm]
      exact ⟨b, hbX, hb⟩
    choose g hgX hg_eq using hX_pair
    -- Order K via Fintype.equivFin K and keep left endpoints `e a < e (g a)`
    let eK : K ≃ Fin K.card := 𝔓                        (𝓉                K)
    let LeftSet : Finset K := X.filter (fun a => ∃ ha : a ∈ X, eK a < eK (g a ha))
    let RightSet : Finset K := X.filter (fun a => ∃ ha : a ∈ X, eK (g a ha) < eK a)
    have hg_inv : ∀ a (ha : a ∈ X), g (g a ha) (hgX a ha) = a := by
      intro a ha
      have h1 := hg_eq (g a ha) (hgX a ha)
      rw [← hg_eq a ha, hpart_symm] at h1
      exact Sum.inl.inj h1.symm
    have hg_ne : ∀ a (ha : a ∈ X), g a ha ≠ a := by
      intro a ha hEq
      have h1 := hg_eq a ha
      rw [hEq] at h1
      exact hpart_ne (Sum.inl a) h1
    have hLR_card : LeftSet.card = RightSet.card := by
      refine 𝔅               (fun a ha => g a (𝒜.mp                 ha).1) ?_ ?_ ?_
      · intro a ha
        obtain ⟨haX, _, hlt⟩ := 𝒜.mp                 ha
        refine 𝒜.mpr                 ⟨hgX a haX, hgX a haX, ?_⟩
        rw [hg_inv a haX]
        exact hlt
      · intro a₁ ha₁ a₂ ha₂ hEq
        have h1 := (𝒜.mp                 ha₁).1
        have h2 := (𝒜.mp                 ha₂).1
        calc a₁ = g (g a₁ h1) (hgX a₁ h1) := (hg_inv a₁ h1).symm
          _ = g (g a₂ h2) (hgX a₂ h2) := by
              congr 1
          _ = a₂ := hg_inv a₂ h2
      · intro b hb
        obtain ⟨hbX, _, hlt⟩ := 𝒜.mp                 hb
        refine ⟨g b hbX, 𝒜.mpr                 ⟨hgX b hbX, hgX b hbX, ?_⟩, hg_inv b hbX⟩
        rw [hg_inv b hbX]
        exact hlt
    have hLR_sum : LeftSet.card + RightSet.card = X.card := by
      have hReq : RightSet = X.filter (fun a => ¬ ∃ ha : a ∈ X, eK a < eK (g a ha)) := by
        ext a
        simp only [RightSet, 𝒜                ]
        constructor
        · rintro ⟨haX, _, hlt⟩
          refine ⟨haX, ?_⟩
          rintro ⟨_, hlt'⟩
          exact lt_asymm hlt hlt'
        · rintro ⟨haX, hnot⟩
          refine ⟨haX, haX, ?_⟩
          have hne : eK a ≠ eK (g a haX) := fun h => hg_ne a haX (eK.injective h).symm
          have hge : ¬ eK a < eK (g a haX) := fun h => hnot ⟨haX, h⟩
          exact lt_of_le_of_ne (not_lt.mp hge) hne.symm
      rw [hReq]
      exact 𝓅                                      (s := X)
        (p := fun a => ∃ ha : a ∈ X, eK a < eK (g a ha))
    have hL_ge : K.card - n ≤ LeftSet.card := by omega
    let eL : Fin LeftSet.card ≃ LeftSet := (LeftSet.equivFin).symm
    let inc : Fin (K.card - n) → LeftSet := fun i => eL (Fin.castLE hL_ge i)
    have hinc_inj : 𝓆                  inc := eL.injective.comp (Fin.castLE_injective hL_ge)
    let Lfun : Fin (K.card - n) → Finset (Fin n) := fun i => (inc i).1.1
    let Rfun : Fin (K.card - n) → Finset (Fin n) :=
      fun i => (g (inc i).1 (𝒜.mp                 (inc i).2).1).1
    refine ⟨Lfun, Rfun, fun i => (inc i).1.2,
      fun i => (g (inc i).1 (𝒜.mp                 (inc i).2).1).2, ?_, ?_, ?_, ?_⟩
    · intro i j hEq
      exact hinc_inj (Subtype.ext (Subtype.ext hEq))
    · intro i j hEq
      have hgi : g (inc i).1 (𝒜.mp                 (inc i).2).1 =
          g (inc j).1 (𝒜.mp                 (inc j).2).1 := Subtype.ext hEq
      have hiX := (𝒜.mp                 (inc i).2).1
      have hjX := (𝒜.mp                 (inc j).2).1
      have h1 := hg_eq (inc i).1 hiX
      have h2 := hg_eq (inc j).1 hjX
      rw [hgi] at h1
      exact hinc_inj (Subtype.ext (Sum.inl.inj (hpart_inj (h1.trans h2.symm))))
    · intro i j hEq
      have heqK : (inc i).1 = g (inc j).1 (𝒜.mp                 (inc j).2).1 := Subtype.ext hEq
      obtain ⟨hiX, _, hlti⟩ := 𝒜.mp                 (inc i).2
      obtain ⟨hjX, _, hltj⟩ := 𝒜.mp                 (inc j).2
      have hgj_R : g (inc j).1 hjX ∈ RightSet := by
        refine 𝒜.mpr                 ⟨hgX _ hjX, hgX _ hjX, ?_⟩
        rw [hg_inv _ hjX]
        exact hltj
      rw [← heqK] at hgj_R
      obtain ⟨_, _, hlti'⟩ := 𝒜.mp                 hgj_R
      exact lt_asymm hlti hlti'
    · intro i
      have hiX := (𝒜.mp                 (inc i).2).1
      have hadjM := hpart_adj (Sum.inl (inc i).1)
      have hadjG' := M.adj_sub hadjM
      rw [hg_eq (inc i).1 hiX] at hadjG'
      have hadjG : G.Adj (inc i).1 (g (inc i).1 hiX) := hadjG'
      exact hadjG.2
  · right
    have hviol_ex : ∃ U' : Set (K ⊕ Fin d), G'.IsTutteViolator U' := by
      by_contra hno
      push Not at hno
      exact hpm ((SimpleGraph.tutte (G := G')).mpr hno)
    obtain ⟨U', hviol⟩ := hviol_ex
    -- Step 1: All vertices of `Fin d` must lie in `U'`
    have hinr_sub : ∀ j : Fin d, Sum.inr j ∈ U' := by
      by_contra hnot
      push Not at hnot
      obtain ⟨j₀, hj₀⟩ := hnot
      let H := ((⊤ : G'.Subgraph).deleteVerts U').coe
      have hconn : ∀ v w : ((⊤ : G'.Subgraph).deleteVerts U').verts, H.Reachable v w := by
        intro v w
        have hmem : Sum.inr j₀ ∈ ((⊤ : G'.Subgraph).deleteVerts U').verts := by
          simp [hj₀]
        let z₀ : ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨Sum.inr j₀, hmem⟩
        have hadj_z : ∀ x : ((⊤ : G'.Subgraph).deleteVerts U').verts, x ≠ z₀ → H.Adj x z₀ := by
          intro x hxz
          have hne : x.1 ≠ Sum.inr j₀ := fun h => hxz (Subtype.ext h)
          have hxnotU : x.1 ∉ U' := by simpa using x.2
          have hgadj : G'.Adj x.1 (Sum.inr j₀) := by
            cases hx : x.1 with
            | inl a => trivial
            | inr j => exact fun h => hne (by rw [hx, h])
          simpa [H, z₀] using And.intro hxnotU (And.intro hj₀ hgadj)
        have hreach_z : ∀ x, H.Reachable x z₀ := by
          intro x
          by_cases hx : x = z₀
          · rw [hx]
          · exact (hadj_z x hx).reachable
        exact (hreach_z v).trans (hreach_z w).symm
      have hsub_cc : Subsingleton H.ConnectedComponent := by
        refine ⟨fun c₁ c₂ => ?_⟩
        induction c₁ using SimpleGraph.ConnectedComponent.ind with
        | _ v =>
          induction c₂ using SimpleGraph.ConnectedComponent.ind with
          | _ w => exact SimpleGraph.ConnectedComponent.sound (hconn v w)
      have hodd_le1 : H.oddComponents.ncard ≤ 1 := by
        calc H.oddComponents.ncard
            ≤ (𝔈        : Set H.ConnectedComponent).ncard := Set.ncard_le_ncard (Set.subset_univ _)
          _ = 𝔐        H.ConnectedComponent := 𝓵              _
          _ = 𝓢            H.ConnectedComponent := 𝓣                       
          _ ≤ 1 := 𝔖.mpr                                    hsub_cc
      have hviol' : U'.ncard < H.oddComponents.ncard := hviol
      have hU0 : U'.ncard = 0 := by omega
      have hodd1 : H.oddComponents.ncard = 1 := by omega
      have hUemp : U' = ∅ := (Set.ncard_eq_zero (Set.toFinite U')).mp hU0
      have hcard_H : 𝔐        ((⊤ : G'.Subgraph).deleteVerts U').verts = 2 * n := by
        have hv_eq : ((⊤ : G'.Subgraph).deleteVerts U').verts = 𝔈        := by
          simp [hUemp]
        rw [hv_eq, Nat.card_coe_set_eq, 𝓵             , 𝓣                       ,
          𝔔               , 𝓉               , 𝓈               ]
        omega
      have hodd_card := (SimpleGraph.odd_ncard_oddComponents (G := H)).mp (by rw [hodd1]; exact odd_one)
      rw [hcard_H] at hodd_card
      exact (Nat.not_even_iff_odd.mpr hodd_card) (even_two_mul n)
    -- Step 2: Project U' onto S <= K
    let S_K : Finset K := 𝒦.filter           (fun a : K => Sum.inl a ∈ U')
    let S : Finset (Finset (Fin n)) := S_K.image Subtype.val
    have hS_sub : S ⊆ K := by
      intro A hA
      obtain ⟨a, _, rfl⟩ := 𝒳.mp                hA
      exact a.2
    have hS_card : S.card = S_K.card := 𝓮                              S_K Subtype.val_injective
    have hU'_card : U'.ncard = S.card + d := by
      rw [hS_card]
      have hUeq : U' = (Sum.inl '' (S_K : Set K)) ∪ (Sum.inr '' (𝔈        : Set (Fin d))) := by
        ext x
        cases x with
        | inl a => simp [S_K]
        | inr j => simp [hinr_sub j]
      rw [hUeq, Set.ncard_union_eq]
      · rw [𝓙                            _ Sum.inl_injective,
            𝓙                            _ Sum.inr_injective,
            𝓪                   , 𝓵             , 𝓣                       , 𝓈               ]
      · rw [Set.disjoint_left]
        rintro _ ⟨a, _, rfl⟩ ⟨j, _, h⟩
        exact Sum.inl_ne_inr h.symm
    -- Step 3: Connected components of H := ((top).deleteVerts U').coe
    let H := ((⊤ : G'.Subgraph).deleteVerts U').coe
    let m := 𝓢            H.ConnectedComponent
    let eCC : Fin m ≃ H.ConnectedComponent := (𝔁                H.ConnectedComponent).symm
    -- Each vertex v of H is necessarily of the form Sum.inl a with a not in S_K
    have hv_inl : ∀ v : ((⊤ : G'.Subgraph).deleteVerts U').verts, ∃ a : K, v.1 = Sum.inl a ∧ a ∉ S_K := by
      intro v
      cases hv : v.1 with
      | inl a =>
        refine ⟨a, rfl, ?_⟩
        intro haS
        have hvU : Sum.inl a ∉ U' := by
          have := v.2
          simp [hv] at this
          exact this
        exact hvU (𝒜.mp                 haS).2
      | inr j =>
        have hvU : Sum.inr j ∉ U' := by
          have := v.2
          simp [hv] at this
          exact this
        exact (hvU (hinr_sub j)).elim
    let blockOf (v : ((⊤ : G'.Subgraph).deleteVerts U').verts) : Finset (Fin n) :=
      match v.1 with
      | Sum.inl a => a.1
      | Sum.inr _ => ∅
    have hblock_inj : 𝓆                  blockOf := by
      intro v₁ v₂ hEq
      obtain ⟨a₁, ha₁, _⟩ := hv_inl v₁
      obtain ⟨a₂, ha₂, _⟩ := hv_inl v₂
      have h1 : blockOf v₁ = a₁.1 := by simp [blockOf, ha₁]
      have h2 : blockOf v₂ = a₂.1 := by simp [blockOf, ha₂]
      have haEq : a₁ = a₂ := Subtype.ext (by rw [← h1, ← h2, hEq])
      exact Subtype.ext (by rw [ha₁, ha₂, haEq])
    let V (c : Fin m) : Finset (Finset (Fin n)) :=
      (𝒦.filter           (fun v => H.connectedComponentMk v = eCC c)).image blockOf
    have hV_card : ∀ c, (V c).card = (𝒦.filter           (fun v => H.connectedComponentMk v = eCC c)).card :=
      fun c => 𝓮                              _ hblock_inj
    have hV_supp_ncard : ∀ c, (V c).card = (eCC c).supp.ncard := by
      intro c
      rw [hV_card c, ← 𝓪                   ]
      congr 1
      ext v
      simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
    refine ⟨S, m, V, hS_sub, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- Nonempty
      intro c
      obtain ⟨v, hv⟩ := (eCC c).exists_rep
      exact ⟨blockOf v, 𝒳.mpr                ⟨v, 𝒜.mpr                 ⟨𝒢               v, hv⟩, rfl⟩⟩
    · -- V c <= K \ S
      intro c A hA
      obtain ⟨v, _, rfl⟩ := 𝒳.mp                hA
      obtain ⟨a, ha, hanS⟩ := hv_inl v
      have hb : blockOf v = a.1 := by simp [blockOf, ha]
      rw [hb]
      refine 𝒶.mpr                ⟨a.2, ?_⟩
      intro haS
      obtain ⟨b, hbS, hba⟩ := 𝒳.mp                haS
      have hEq : a = b := Subtype.ext hba.symm
      exact hanS (hEq ▸ hbS)
    · -- biUnion V = K \ S
      ext A
      simp only [𝒹                 , 𝒢              , true_and, 𝒶               ]
      constructor
      · rintro ⟨c, hA⟩
        obtain ⟨v, _, rfl⟩ := 𝒳.mp                hA
        obtain ⟨a, ha, hanS⟩ := hv_inl v
        have hb : blockOf v = a.1 := by simp [blockOf, ha]
        rw [hb]
        refine ⟨a.2, ?_⟩
        intro haS
        obtain ⟨b, hbS, hba⟩ := 𝒳.mp                haS
        exact hanS ((Subtype.ext hba.symm : a = b) ▸ hbS)
      · rintro ⟨hAK, hAnS⟩
        let a : K := ⟨A, hAK⟩
        have ha_notU : Sum.inl a ∉ U' := by
          intro hU
          exact hAnS (𝒳.mpr                ⟨a, 𝒜.mpr                 ⟨𝒢               a, hU⟩, rfl⟩)
        let v : ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨Sum.inl a, by simp [ha_notU]⟩
        refine ⟨eCC.symm (H.connectedComponentMk v), ?_⟩
        refine 𝒳.mpr                ⟨v, 𝒜.mpr                 ⟨𝒢               v, by simp⟩, ?_⟩
        simp [blockOf, v, a]
    · -- Pairwise disjoint V c1, V c2
      intro c₁ c₂ hne
      rw [𝒷                   ]
      intro A hA₁ hA₂
      obtain ⟨v₁, hv₁, rfl⟩ := 𝒳.mp                hA₁
      obtain ⟨v₂, hv₂, hEq⟩ := 𝒳.mp                hA₂
      have hvEq : v₁ = v₂ := hblock_inj hEq.symm
      have hc₁ := (𝒜.mp                 hv₁).2
      have hc₂ := (𝒜.mp                 hv₂).2
      rw [hvEq] at hc₁
      exact hne (eCC.injective (hc₁.symm.trans hc₂))
    · -- No disjoint pairs across distinct components
      intro c₁ c₂ hne A hA B hB hDisj
      obtain ⟨v₁, hv₁, rfl⟩ := 𝒳.mp                hA
      obtain ⟨v₂, hv₂, rfl⟩ := 𝒳.mp                hB
      obtain ⟨a₁, ha₁, _⟩ := hv_inl v₁
      obtain ⟨a₂, ha₂, _⟩ := hv_inl v₂
      have hb₁ : blockOf v₁ = a₁.1 := by simp [blockOf, ha₁]
      have hb₂ : blockOf v₂ = a₂.1 := by simp [blockOf, ha₂]
      rw [hb₁, hb₂] at hDisj
      have ha_ne : a₁ ≠ a₂ := by
        intro hEq
        have hvEq : v₁ = v₂ := Subtype.ext (by rw [ha₁, ha₂, hEq])
        have hc₁ := (𝒜.mp                 hv₁).2
        have hc₂ := (𝒜.mp                 hv₂).2
        rw [hvEq] at hc₁
        exact hne (eCC.injective (hc₁.symm.trans hc₂))
      have hadj : H.Adj v₁ v₂ := by
        have hv1U : v₁.1 ∉ U' := by simpa using v₁.2
        have hv2U : v₂.1 ∉ U' := by simpa using v₂.2
        have hg : G'.Adj v₁.1 v₂.1 := by
          rw [ha₁, ha₂]
          exact (⟨ha_ne, hDisj⟩ : G.Adj a₁ a₂)
        simpa [H] using And.intro hv1U (And.intro hv2U hg)
      have hcc_eq : H.connectedComponentMk v₁ = H.connectedComponentMk v₂ :=
        SimpleGraph.ConnectedComponent.sound hadj.reachable
      have hc₁ := (𝒜.mp                 hv₁).2
      have hc₂ := (𝒜.mp                 hv₂).2
      exact hne (eCC.injective (hc₁.symm.trans (hcc_eq.trans hc₂)))
    · -- Tutte-Berge lower bound: n + 1 <= sum_c (|V c| + 1) / 2
      have hsum_V : ∑ c : Fin m, (V c).card = K.card - S.card := by
        have hpw : ((𝒦           : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint V := by
          intro c₁ _ c₂ _ hne
          change Disjoint (V c₁) (V c₂)
          rw [𝒷                   ]
          intro A hA₁ hA₂
          obtain ⟨v₁, hv₁, rfl⟩ := 𝒳.mp                hA₁
          obtain ⟨v₂, hv₂, hEq⟩ := 𝒳.mp                hA₂
          have hvEq : v₁ = v₂ := hblock_inj hEq.symm
          have hc₁ := (𝒜.mp                 hv₁).2
          have hc₂ := (𝒜.mp                 hv₂).2
          rw [hvEq] at hc₁
          exact hne (eCC.injective (hc₁.symm.trans hc₂))
        have hbiU : 𝒦.biUnion           V = K \ S := by
          ext A
          simp only [𝒹                 , 𝒢              , true_and, 𝒶               ]
          constructor
          · rintro ⟨c, hA⟩
            obtain ⟨v, _, rfl⟩ := 𝒳.mp                hA
            obtain ⟨a, ha, hanS⟩ := hv_inl v
            have hb : blockOf v = a.1 := by simp [blockOf, ha]
            rw [hb]
            refine ⟨a.2, ?_⟩
            intro haS
            obtain ⟨b, hbS, hba⟩ := 𝒳.mp                haS
            exact hanS ((Subtype.ext hba.symm : a = b) ▸ hbS)
          · rintro ⟨hAK, hAnS⟩
            let a : K := ⟨A, hAK⟩
            have ha_notU : Sum.inl a ∉ U' := by
              intro hU
              exact hAnS (𝒳.mpr                ⟨a, 𝒜.mpr                 ⟨𝒢               a, hU⟩, rfl⟩)
            let v : ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨Sum.inl a, by simp [ha_notU]⟩
            refine ⟨eCC.symm (H.connectedComponentMk v), ?_⟩
            refine 𝒳.mpr                ⟨v, 𝒜.mpr                 ⟨𝒢               v, by simp⟩, ?_⟩
            simp [blockOf, v, a]
        rw [← 𝓁                   hpw, hbiU, 𝒽                           hS_sub]
      have hodd_count : ∑ c : Fin m, (if Odd (V c).card then 1 else 0) = H.oddComponents.ncard := by
        rw [𝔄               , Nat.cast_id]
        have hEq : H.oddComponents = eCC '' ((𝒦.filter           (fun c : Fin m => Odd (V c).card)) : Set (Fin m)) := by
          ext cc
          simp only [Set.mem_image, 𝓑             , 𝒜                , 𝒢              , true_and]
          constructor
          · intro hcc
            refine ⟨eCC.symm cc, ?_, by simp⟩
            rw [hV_supp_ncard]
            simpa using hcc
          · rintro ⟨c, hc, rfl⟩
            rw [hV_supp_ncard] at hc
            exact hc
        rw [hEq, 𝓙                            _ eCC.injective, 𝓪                   ]
      have h2sum : 2 * ∑ c : Fin m, ((V c).card + 1) / 2 =
          ∑ c : Fin m, (V c).card + ∑ c : Fin m, (if Odd (V c).card then 1 else 0) := by
        rw [𝒾             , ← 𝒻                     ]
        refine 𝒲                rfl fun c _ => ?_
        by_cases ho : Odd (V c).card
        · obtain ⟨t, ht⟩ := ho
          rw [if_pos ⟨t, ht⟩, ht]
          omega
        · rw [if_neg ho]
          have hev : Even (V c).card := Nat.not_odd_iff_even.mp ho
          obtain ⟨t, ht⟩ := hev
          rw [ht]
          omega
      have hviol' : S.card + d < H.oddComponents.ncard := by
        rw [← hU'_card]
        exact hviol
      have hS_le : S.card ≤ K.card := 𝒪                   hS_sub
      rw [hsum_V, hodd_count] at h2sum
      omega
    · -- sum_c |V c| + S.card = K.card
      have hpw : ((𝒦           : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint V := by
        intro c₁ _ c₂ _ hne
        change Disjoint (V c₁) (V c₂)
        rw [𝒷                   ]
        intro A hA₁ hA₂
        obtain ⟨v₁, hv₁, rfl⟩ := 𝒳.mp                hA₁
        obtain ⟨v₂, hv₂, hEq⟩ := 𝒳.mp                hA₂
        have hvEq : v₁ = v₂ := hblock_inj hEq.symm
        have hc₁ := (𝒜.mp                 hv₁).2
        have hc₂ := (𝒜.mp                 hv₂).2
        rw [hvEq] at hc₁
        exact hne (eCC.injective (hc₁.symm.trans hc₂))
      have hbiU : 𝒦.biUnion           V = K \ S := by
        ext A
        simp only [𝒹                 , 𝒢              , true_and, 𝒶               ]
        constructor
        · rintro ⟨c, hA⟩
          obtain ⟨v, _, rfl⟩ := 𝒳.mp                hA
          obtain ⟨a, ha, hanS⟩ := hv_inl v
          have hb : blockOf v = a.1 := by simp [blockOf, ha]
          rw [hb]
          refine ⟨a.2, ?_⟩
          intro haS
          obtain ⟨b, hbS, hba⟩ := 𝒳.mp                haS
          exact hanS ((Subtype.ext hba.symm : a = b) ▸ hbS)
        · rintro ⟨hAK, hAnS⟩
          let a : K := ⟨A, hAK⟩
          have ha_notU : Sum.inl a ∉ U' := by
            intro hU
            exact hAnS (𝒳.mpr                ⟨a, 𝒜.mpr                 ⟨𝒢               a, hU⟩, rfl⟩)
          let v : ((⊤ : G'.Subgraph).deleteVerts U').verts := ⟨Sum.inl a, by simp [ha_notU]⟩
          refine ⟨eCC.symm (H.connectedComponentMk v), ?_⟩
          refine 𝒳.mpr                ⟨v, 𝒜.mpr                 ⟨𝒢               v, by simp⟩, ?_⟩
          simp [blockOf, v, a]
      rw [← 𝓁                   hpw, hbiU, 𝒽                           hS_sub]
      have hS_le : S.card ≤ K.card := 𝒪                   hS_sub
      omega

end E19TutteBerge

namespace E19SpectralTB

open Finset Matrix
open scoped Classical

/-- Elementary Cauchy-Schwarz on a Finset: (sum f)^2 <= |s| * sum (f^2). -/
private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have h0 : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    𝓋                 fun _ _ => 𝓋                 fun _ _ => sq_nonneg _
  have hexp : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    have h1 : ∀ x y : α, (f x - f y) ^ 2 = (f x) ^ 2 + (f y) ^ 2 - 2 * (f x * f y) :=
      fun x y => by ring
    simp_rw [h1, 𝓸                     , 𝒻                     , 𝓍               , nsmul_eq_mul,
      ← 𝒾             , ← 𝓨             , sq]
    ring
  linarith

/-- Component S-matrix on a block Finset `C`. -/
private noncomputable def S_mat {n : ℕ} (C : Finset (Finset (Fin n))) : Matrix C C ℝ := fun A B =>
  if A = B then (A.1.card : ℝ) - 1
  else if Disjoint A.1 B.1 then -1
  else 0

/-- Normalized component matrix `M = D^{-1/2} S D^{-1/2}` on a block Finset `C`. -/
private noncomputable def M_mat {n : ℕ} (C : Finset (Finset (Fin n))) : Matrix C C ℝ := fun A B =>
  S_mat C A B / (𝓂         ((A.1.card : ℝ) - 1) * 𝓂         ((B.1.card : ℝ) - 1))

/-- Diagonal congruence scaling `y ↦ D^{-1/2} y`. -/
private noncomputable def scaleVec {n : ℕ} (C : Finset (Finset (Fin n))) (y : C → ℝ) : C → ℝ :=
  fun A => y A / 𝓂         ((A.1.card : ℝ) - 1)

private lemma M_mat_isHermitian {n : ℕ} (C : Finset (Finset (Fin n))) :
    (M_mat C).IsHermitian := by
  ext A B
  rw [𝓳                         , star_trivial]
  dsimp [M_mat, S_mat]
  by_cases hAB : A = B
  · subst hAB; simp
  · have hBA : B ≠ A := Ne.symm hAB
    simp only [hAB, hBA, ite_false]
    by_cases hd : Disjoint A.1 B.1
    · simp [hd, hd.symm, mul_comm]
    · have hd' : ¬ Disjoint B.1 A.1 := fun h => hd h.symm
      simp [hd, hd']

private lemma scaleVec_quad_eq {n : ℕ} (C : Finset (Finset (Fin n))) (y : C → ℝ) :
    dotProduct (scaleVec C y) (S_mat C *ᵥ scaleVec C y) = dotProduct y (M_mat C *ᵥ y) := by
  simp only [dotProduct, 𝓩            , scaleVec, M_mat, 𝒾             ]
  refine 𝒲                rfl fun A _ => 𝒲                rfl fun B _ => ?_
  ring

private lemma quad_abs_le_S_mat {n : ℕ} (C : Finset (Finset (Fin n))) (v : C → ℝ) :
    dotProduct (fun A => |v A|) (S_mat C *ᵥ fun A => |v A|) ≤ dotProduct v (S_mat C *ᵥ v) := by
  simp only [dotProduct, 𝓩            , 𝒾             ]
  refine 𝒱                 fun A _ => 𝒱                 fun B _ => ?_
  by_cases hAB : A = B
  · subst hAB
    have h1 : |v A| * (S_mat C A A * |v A|) = S_mat C A A * |v A| ^ 2 := by ring
    have h2 : v A * (S_mat C A A * v A) = S_mat C A A * (v A) ^ 2 := by ring
    rw [h1, h2, sq_abs]
  · have hS_le0 : S_mat C A B ≤ 0 := by
      dsimp [S_mat]
      rw [if_neg hAB]
      split_ifs <;> norm_num
    have habs : v A * v B ≤ |v A| * |v B| := by
      rw [← abs_mul]
      exact le_abs_self _
    have h1 : |v A| * (S_mat C A B * |v B|) = S_mat C A B * (|v A| * |v B|) := by ring
    have h2 : v A * (S_mat C A B * v B) = S_mat C A B * (v A * v B) := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonpos_left habs hS_le0

/-- Orthonormality of eigenvectorBasis in dotProduct form. -/
private lemma eigvec_ortho {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) (j k : α) :
    dotProduct (⇑(hA.eigenvectorBasis j)) (⇑(hA.eigenvectorBasis k)) = if j = k then 1 else 0 := by
  have h1 := (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal) j k
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h1
  exact h1

/-- Basis expansion of a vector y : α → ℝ in the eigenvectorBasis. -/
private lemma eigvec_repr {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) (y : α → ℝ) :
    ∑ j : α, (dotProduct (⇑(hA.eigenvectorBasis j)) y) • ⇑(hA.eigenvectorBasis j) = y := by
  let ey : EuclideanSpace ℝ α := WithLp.toLp 2 y
  have h1 := hA.eigenvectorBasis.sum_repr' ey
  have hinner : ∀ j : α, @inner ℝ _ _ (hA.eigenvectorBasis j) ey =
      dotProduct (⇑(hA.eigenvectorBasis j)) y := by
    intro j
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  ext a
  have ha := congrArg (fun z : EuclideanSpace ℝ α => z a) h1
  simpa [ey, hinner, 𝓠               , Pi.smul_apply, smul_eq_mul] using ha

/-- Quadratic form on a linear combination of eigenvectors. -/
private lemma hermitian_quad_lincomb {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) (c : α → ℝ) :
    let u : α → ℝ := ∑ j : α, c j • ⇑(hA.eigenvectorBasis j)
    dotProduct u (A *ᵥ u) = ∑ j : α, hA.eigenvalues j * (c j) ^ 2 := by
  intro u
  have hAu : A *ᵥ u = ∑ k : α, (c k * hA.eigenvalues k) • ⇑(hA.eigenvectorBasis k) := by
    dsimp [u]
    rw [𝔜                ]
    refine 𝒲                rfl fun k _ => ?_
    rw [𝓔                 , hA.mulVec_eigenvectorBasis k, smul_smul]
  rw [hAu]
  dsimp [u]
  rw [sum_dotProduct]
  refine 𝒲                rfl fun j _ => ?_
  rw [dotProduct_sum]
  have hinner : ∀ k : α,
      dotProduct (c j • ⇑(hA.eigenvectorBasis j)) ((c k * hA.eigenvalues k) • ⇑(hA.eigenvectorBasis k)) =
        if j = k then hA.eigenvalues j * (c j) ^ 2 else 0 := by
    intro k
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, eigvec_ortho hA j k]
    by_cases hjk : j = k
    · subst hjk; simp; ring
    · simp [hjk]
  simp_rw [hinner, 𝓛                , 𝒢              , ite_true]

/-- Parseval on a linear combination of eigenvectors. -/
private lemma hermitian_norm_sq_lincomb {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) (c : α → ℝ) :
    let u : α → ℝ := ∑ j : α, c j • ⇑(hA.eigenvectorBasis j)
    dotProduct u u = ∑ j : α, (c j) ^ 2 := by
  intro u
  dsimp [u]
  rw [sum_dotProduct]
  refine 𝒲                rfl fun j _ => ?_
  rw [dotProduct_sum]
  have hinner : ∀ k : α,
      dotProduct (c j • ⇑(hA.eigenvectorBasis j)) (c k • ⇑(hA.eigenvectorBasis k)) =
        if j = k then (c j) ^ 2 else 0 := by
    intro k
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, eigvec_ortho hA j k]
    by_cases hjk : j = k
    · subst hjk; simp; ring
    · simp [hjk]
  simp_rw [hinner, 𝓛                , 𝒢              , ite_true]

/-- Rayleigh lower bound: if all eigenvalues >= t, then t * (y^T y) <= y^T A y. -/
private lemma hermitian_quad_ge_of_eigs_ge {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) {t : ℝ} (ht : ∀ j, t ≤ hA.eigenvalues j)
    (y : α → ℝ) :
    t * dotProduct y y ≤ dotProduct y (A *ᵥ y) := by
  let c : α → ℝ := fun j => dotProduct (⇑(hA.eigenvectorBasis j)) y
  have hy : y = ∑ j : α, c j • ⇑(hA.eigenvectorBasis j) := (eigvec_repr hA y).symm
  conv_lhs => rw [hy]
  conv_rhs => rw [hy]
  rw [hermitian_norm_sq_lincomb hA c, hermitian_quad_lincomb hA c, 𝒾             ]
  refine 𝒱                 fun j _ => mul_le_mul_of_nonneg_right (ht j) (sq_nonneg _)

/-- Trace of A * A equals both sum of squared entries and sum of squared eigenvalues. -/
private lemma hermitian_sum_sq_entries_eq_sum_sq_eigs {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsHermitian) :
    ∑ a : α, ∑ b : α, (A a b) ^ 2 = ∑ j : α, (hA.eigenvalues j) ^ 2 := by
  have hsymm : ∀ a b : α, A b a = A a b := by
    intro a b
    have h := congrFun (congrFun hA a) b
    simpa [𝓳                         ] using h
  have htr1 : 𝓥            (A * A) = ∑ a : α, ∑ b : α, (A a b) ^ 2 := by
    simp only [𝓥           , 𝔉          , 𝔛               ]
    refine 𝒲                rfl fun a _ => 𝒲                rfl fun b _ => ?_
    rw [hsymm a b, sq]
  have htr2 : 𝓥            (A * A) = ∑ j : α, (hA.eigenvalues j) ^ 2 := by
    let U : Matrix α α ℝ := hA.eigenvectorUnitary
    let D : Matrix α α ℝ := 𝔟               hA.eigenvalues
    have hspec : A = U * D * star U := by
      have h := hA.spectral_theorem
      simpa [U, D, Unitary.conjStarAlgAut_apply] using h
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hAA : A * A = U * (D * D) * star U := by
      rw [hspec]
      calc (U * D * star U) * (U * D * star U)
          = U * D * (star U * U) * D * star U := by simp only [𝔃               ]
        _ = U * (D * D) * star U := by rw [hUU, 𝔚             ]; simp only [𝔃               ]
    rw [hAA, 𝔗                     , hUU, 𝔙             ]
    simp only [D, 𝔞                           , 𝔘                    , sq]
  exact htr1.symm.trans htr2

/-- Pure 6-line discriminant algebra:
    if c >= 2, p >= 1, k >= 2p + 1, and (c*k + lam)^2 <= p*(c^2*k + c*k + k*lam - lam^2),
    then 4 * c * (c + 1) <= 2 * p + 1. -/
private lemma spectral_discriminant_bound (c p k : ℕ) (lam : ℝ)
    (hc : 2 ≤ c) (hp : 1 ≤ p) (hk : 2 * p + 1 ≤ k)
    (hineq : ((c : ℝ) * k + lam) ^ 2 ≤
      (p : ℝ) * ((c : ℝ) ^ 2 * k + (c : ℝ) * k + (k : ℝ) * lam - lam ^ 2)) :
    4 * c * (c + 1) ≤ 2 * p + 1 := by
  have hcr : (2 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hpr : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hkr : 2 * (p : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
  set cr : ℝ := (c : ℝ)
  set pr : ℝ := (p : ℝ)
  set kr : ℝ := (k : ℝ)
  set Q : ℝ := pr * (cr ^ 2 * kr + cr * kr + kr * lam - lam ^ 2) - (cr * kr + lam) ^ 2
  have hQ : 0 ≤ Q := by dsimp [Q]; linarith
  have hident : 4 * (pr + 1) * Q + (2 * (pr + 1) * lam - kr * (pr - 2 * cr)) ^ 2 =
      pr * kr * (kr * (pr - 4 * cr * (cr + 1)) + 4 * (pr + 1) * cr * (cr + 1)) := by
    dsimp [Q]; ring
  have hnonneg : 0 ≤ pr * kr * (kr * (pr - 4 * cr * (cr + 1)) + 4 * (pr + 1) * cr * (cr + 1)) := by
    rw [← hident]
    have h1 : 0 ≤ 4 * (pr + 1) * Q := mul_nonneg (by linarith) hQ
    have h2 : 0 ≤ (2 * (pr + 1) * lam - kr * (pr - 2 * cr)) ^ 2 := sq_nonneg _
    linarith
  have hpk_pos : 0 < pr * kr := mul_pos (by linarith) (by linarith)
  have hlin : 0 ≤ kr * (pr - 4 * cr * (cr + 1)) + 4 * (pr + 1) * cr * (cr + 1) :=
    nonneg_of_mul_nonneg_right hnonneg hpk_pos
  have hA : 4 * cr * (cr + 1) ≤ 2 * pr + 1 := by
    by_cases hbig : 4 * cr * (cr + 1) ≤ pr
    · linarith
    · push Not at hbig
      have hmul : (2 * pr + 1) * (4 * cr * (cr + 1) - pr) ≤ kr * (4 * cr * (cr + 1) - pr) :=
        mul_le_mul_of_nonneg_right hkr (by linarith)
      have hstep : kr * (4 * cr * (cr + 1) - pr) ≤ 4 * (pr + 1) * cr * (cr + 1) := by linarith
      have hcomb : (2 * pr + 1) * (4 * cr * (cr + 1) - pr) ≤ 4 * (pr + 1) * cr * (cr + 1) :=
        hmul.trans hstep
      have hfact : pr * (4 * cr * (cr + 1) - (2 * pr + 1)) ≤ 0 := by linarith
      have hle0 : 4 * cr * (cr + 1) - (2 * pr + 1) ≤ 0 :=
        nonpos_of_mul_nonpos_right hfact (by linarith)
      linarith
  have hA_nat : ((4 * c * (c + 1) : ℕ) : ℝ) ≤ ((2 * p + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast hA_nat

/-- Shared component identities for `M_mat C`: diagonal trace, 1^T M 1, W2 <= W1/(r-1), tr(M^2). -/
private lemma component_M_identities {n r : ℕ} (hr : 3 ≤ r) (C : Finset (Finset (Fin n)))
    (hsize : ∀ A ∈ C, r ≤ A.card) :
    let hM := M_mat_isHermitian C
    let W₁ : ℝ := ∑ A : C, ∑ B : C,
      if A ≠ B ∧ Disjoint A.1 B.1 then
        1 / (𝓂         ((A.1.card : ℝ) - 1) * 𝓂         ((B.1.card : ℝ) - 1))
      else 0
    let W₂ : ℝ := ∑ A : C, ∑ B : C,
      if A ≠ B ∧ Disjoint A.1 B.1 then
        1 / (((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1))
      else 0
    (∑ j : C, hM.eigenvalues j = (C.card : ℝ)) ∧
    (∑ j : C, (hM.eigenvalues j) ^ 2 = (C.card : ℝ) + W₂) ∧
    (dotProduct (fun _ : C => (1 : ℝ)) (M_mat C *ᵥ fun _ : C => (1 : ℝ)) = (C.card : ℝ) - W₁) ∧
    (((r - 1 : ℕ) : ℝ) * W₂ ≤ W₁) := by
  intro hM W₁ W₂
  have hd_ge : ∀ A : C, ((r - 1 : ℕ) : ℝ) ≤ (A.1.card : ℝ) - 1 := by
    intro A
    have h1 : r ≤ A.1.card := hsize A.1 A.2
    have h2 : (r : ℝ) ≤ (A.1.card : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp; linarith
  have hd_pos : ∀ A : C, 0 < (A.1.card : ℝ) - 1 := by
    intro A
    have h1 := hd_ge A
    have h2 : (2 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r - 1 by omega)
    linarith
  have hdiag1 : ∀ A : C, M_mat C A A = 1 := by
    intro A
    dsimp [M_mat, S_mat]
    rw [if_pos rfl, 𝕁                  (hd_pos A).le, div_self (hd_pos A).ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · have htr : 𝓥            (M_mat C) = ∑ j : C, hM.eigenvalues j := by
      simpa using hM.trace_eq_sum_eigenvalues
    rw [← htr]
    simp only [𝓥           , 𝔉          , hdiag1, 𝓍               , nsmul_eq_mul, mul_one,
      𝓊               , 𝓉               ]
  · rw [← hermitian_sum_sq_entries_eq_sum_sq_eigs hM]
    have hterm : ∀ A B : C, (M_mat C A B) ^ 2 = (if A = B then (1 : ℝ) else 0) +
        (if A ≠ B ∧ Disjoint A.1 B.1 then
          1 / (((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1))
        else 0) := by
      intro A B
      by_cases hAB : A = B
      · subst hAB; rw [hdiag1 A]; simp
      · rw [if_neg hAB, zero_add]
        dsimp [M_mat, S_mat]
        rw [if_neg hAB]
        by_cases hd : Disjoint A.1 B.1
        · rw [if_pos hd, if_pos ⟨hAB, hd⟩]
          simp only [div_pow, neg_sq, one_pow, mul_pow,
            𝓭            (hd_pos A).le, 𝓭            (hd_pos B).le]
        · rw [if_neg hd, if_neg (fun h => hd h.2)]
          simp
    simp_rw [hterm, 𝒻                     , 𝓛                , 𝒢              , ite_true,
      𝓍               , nsmul_eq_mul, mul_one, 𝓊               , 𝓉               ]
    rfl
  · have hterm : ∀ A B : C, M_mat C A B = (if A = B then (1 : ℝ) else 0) -
        (if A ≠ B ∧ Disjoint A.1 B.1 then
          1 / (𝓂         ((A.1.card : ℝ) - 1) * 𝓂         ((B.1.card : ℝ) - 1))
        else 0) := by
      intro A B
      by_cases hAB : A = B
      · subst hAB; rw [hdiag1 A]; simp
      · rw [if_neg hAB, zero_sub]
        dsimp [M_mat, S_mat]
        rw [if_neg hAB]
        by_cases hd : Disjoint A.1 B.1
        · rw [if_pos hd, if_pos ⟨hAB, hd⟩, neg_div]
        · rw [if_neg hd, if_neg (fun h => hd h.2)]
          simp
    simp only [dotProduct, 𝓩            , one_mul, mul_one, hterm, 𝓸                     ,
      𝓛                , 𝒢              , ite_true, 𝓍               , nsmul_eq_mul,
      𝓊               , 𝓉               ]
    rfl
  · dsimp [W₁, W₂]
    rw [𝒾             ]
    refine 𝒱                 fun A _ => ?_
    rw [𝒾             ]
    refine 𝒱                 fun B _ => ?_
    by_cases h : A ≠ B ∧ Disjoint A.1 B.1
    · rw [if_pos h, if_pos h]
      have hc_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r - 1 by omega)
      set cr : ℝ := ((r - 1 : ℕ) : ℝ)
      have hAc : cr ≤ (A.1.card : ℝ) - 1 := hd_ge A
      have hBc : cr ≤ (B.1.card : ℝ) - 1 := hd_ge B
      have hsA : 0 < 𝓂         ((A.1.card : ℝ) - 1) := 𝓷.mpr             (hd_pos A)
      have hsB : 0 < 𝓂         ((B.1.card : ℝ) - 1) := 𝓷.mpr             (hd_pos B)
      have hs_pos : 0 < 𝓂         ((A.1.card : ℝ) - 1) * 𝓂         ((B.1.card : ℝ) - 1) :=
        mul_pos hsA hsB
      have hprod_ge : cr ≤ 𝓂         ((A.1.card : ℝ) - 1) * 𝓂         ((B.1.card : ℝ) - 1) := by
        have hsq : cr ^ 2 ≤ ((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1) := by nlinarith
        have hsr := 𝕀                 hsq
        rw [𝔹            hc_pos.le, 𝔾             (hd_pos A).le] at hsr
        exact hsr
      have hden : ((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1) =
          (𝓂         ((A.1.card : ℝ) - 1) * 𝓂         ((B.1.card : ℝ) - 1)) ^ 2 := by
        rw [mul_pow, 𝓭            (hd_pos A).le, 𝓭            (hd_pos B).le]
      rw [hden, mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hs_pos) hs_pos]
      nlinarith
    · rw [if_neg h, if_neg h, mul_zero]

/-- Case 0 component bound: if all eigenvalues of `M_mat C` are >= 0, then (|C|+1)/2 <= |posSet|. -/
private lemma case0_pos_ge {n r : ℕ} (hr : 3 ≤ r) (C : Finset (Finset (Fin n)))
    (hCne : C.Nonempty) (hsize : ∀ A ∈ C, r ≤ A.card)
    (heig_ge0 : ∀ j : C, 0 ≤ (M_mat_isHermitian C).eigenvalues j) :
    (C.card + 1) / 2 ≤ (𝒦.filter           (fun j : C => 0 < (M_mat_isHermitian C).eigenvalues j)).card := by
  set hM := M_mat_isHermitian C
  set posSet : Finset C := 𝒦.filter           (fun j : C => 0 < hM.eigenvalues j)
  obtain ⟨htr1_all, htr2_all, h1M1, hW2_le⟩ := component_M_identities hr C hsize
  set W₁ : ℝ := ∑ A : C, ∑ B : C,
    if A ≠ B ∧ Disjoint A.1 B.1 then
      1 / (𝓂         ((A.1.card : ℝ) - 1) * 𝓂         ((B.1.card : ℝ) - 1))
    else 0
  set W₂ : ℝ := ∑ A : C, ∑ B : C,
    if A ≠ B ∧ Disjoint A.1 B.1 then
      1 / (((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1))
    else 0
  have hray : 0 ≤ (C.card : ℝ) - W₁ := by
    rw [← h1M1]
    have h := hermitian_quad_ge_of_eigs_ge hM heig_ge0 (fun _ : C => (1 : ℝ))
    simpa using h
  have h2W2 : 2 * W₂ ≤ W₁ := by
    have hcr2 : (2 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ r - 1 by omega)
    have hW2_nn : 0 ≤ W₂ := 𝓋                 fun A _ => 𝓋                 fun B _ => by
      split_ifs
      · have hA : (1 : ℝ) ≤ (A.1.card : ℝ) := by exact_mod_cast (show 1 ≤ A.1.card by have := hsize A.1 A.2; omega)
        have hB : (1 : ℝ) ≤ (B.1.card : ℝ) := by exact_mod_cast (show 1 ≤ B.1.card by have := hsize B.1 B.2; omega)
        exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))
      · exact le_rfl
    nlinarith
  have htr1 : ∑ j ∈ posSet, hM.eigenvalues j = (C.card : ℝ) := by
    rw [← htr1_all]
    refine 𝓗                 (𝓃                  _) fun j _ hjn => ?_
    simp only [posSet, 𝒜                , 𝒢              , true_and, not_lt] at hjn
    linarith [heig_ge0 j]
  have htr2 : ∑ j ∈ posSet, (hM.eigenvalues j) ^ 2 = (C.card : ℝ) + W₂ := by
    rw [← htr2_all]
    refine 𝓗                 (𝓃                  _) fun j _ hjn => ?_
    simp only [posSet, 𝒜                , 𝒢              , true_and, not_lt] at hjn
    have h0 : hM.eigenvalues j = 0 := le_antisymm hjn (heig_ge0 j)
    simp [h0]
  have hcs := sq_sum_le_card_mul_sum_sq posSet hM.eigenvalues
  rw [htr1, htr2] at hcs
  have hk_pos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast 𝒴.mpr               hCne
  have h32 : 2 * (C.card : ℝ) ≤ 3 * (posSet.card : ℝ) := by nlinarith
  have h32_nat : 2 * C.card ≤ 3 * posSet.card := by exact_mod_cast h32
  have hk1 : 1 ≤ C.card := 𝒴.mpr               hCne
  omega

/-- Case 1 component bound: if `M_mat C` has a unique negative eigenvalue j0 and `2*p + 1 <= |C|`,
    then `2 * r * r - 2 * r <= p`. -/
private lemma case1_disc_ge {n r : ℕ} (hr : 3 ≤ r) (C : Finset (Finset (Fin n)))
    (hsize : ∀ A ∈ C, r ≤ A.card)
    (j₀ : C)
    (hj₀_neg : (M_mat_isHermitian C).eigenvalues j₀ < 0)
    (hother_nn : ∀ j : C, j ≠ j₀ → 0 ≤ (M_mat_isHermitian C).eigenvalues j)
    (hk_ge : 2 * (𝒦.filter           (fun j : C => 0 < (M_mat_isHermitian C).eigenvalues j)).card + 1 ≤ C.card) :
    2 * r * r - 2 * r ≤ (𝒦.filter           (fun j : C => 0 < (M_mat_isHermitian C).eigenvalues j)).card := by
  set hM := M_mat_isHermitian C
  set posSet : Finset C := 𝒦.filter           (fun j : C => 0 < hM.eigenvalues j)
  set p : ℕ := posSet.card
  set k : ℕ := C.card
  set μ₁ : ℝ := -hM.eigenvalues j₀
  have hμ₁_pos : 0 < μ₁ := by dsimp [μ₁]; linarith
  obtain ⟨htr1_all, htr2_all, h1M1, hW2_le⟩ := component_M_identities hr C hsize
  set W₁ : ℝ := ∑ A : C, ∑ B : C,
    if A ≠ B ∧ Disjoint A.1 B.1 then
      1 / (𝓂         ((A.1.card : ℝ) - 1) * 𝓂         ((B.1.card : ℝ) - 1))
    else 0
  set W₂ : ℝ := ∑ A : C, ∑ B : C,
    if A ≠ B ∧ Disjoint A.1 B.1 then
      1 / (((A.1.card : ℝ) - 1) * ((B.1.card : ℝ) - 1))
    else 0
  have heig_ge : ∀ j : C, -μ₁ ≤ hM.eigenvalues j := by
    intro j
    by_cases hj : j = j₀
    · subst hj; dsimp [μ₁]; linarith
    · linarith [hother_nn j hj]
  have hray : -μ₁ * (k : ℝ) ≤ (k : ℝ) - W₁ := by
    rw [← h1M1]
    have h := hermitian_quad_ge_of_eigs_ge hM heig_ge (fun _ : C => (1 : ℝ))
    have h11 : dotProduct (fun _ : C => (1 : ℝ)) (fun _ : C => (1 : ℝ)) = (k : ℝ) := by
      simp [dotProduct, k]
    rwa [h11] at h
  have hW1_le : W₁ ≤ (k : ℝ) + (k : ℝ) * μ₁ := by linarith
  have hpos_sub : posSet ⊆ 𝒦.erase           j₀ := by
    intro j hj
    refine 𝒩.mpr                ⟨fun hEq => ?_, 𝒢               j⟩
    subst hEq
    have := (𝒜.mp                 hj).2
    linarith
  have htr1 : ∑ j ∈ posSet, hM.eigenvalues j = (k : ℝ) + μ₁ := by
    have hsplit : ∑ j : C, hM.eigenvalues j =
        hM.eigenvalues j₀ + ∑ j ∈ 𝒦.erase           j₀, hM.eigenvalues j :=
      (𝒸                    𝒦           hM.eigenvalues (𝒢               j₀)).symm
    have heq : ∑ j ∈ 𝒦.erase           j₀, hM.eigenvalues j = ∑ j ∈ posSet, hM.eigenvalues j := by
      symm
      refine 𝓗                 hpos_sub fun j hj hjn => ?_
      have hne : j ≠ j₀ := (𝒩.mp                hj).1
      simp only [posSet, 𝒜                , 𝒢              , true_and, not_lt] at hjn
      linarith [hother_nn j hne]
    rw [heq] at hsplit
    dsimp [μ₁]; linarith
  have htr2 : ∑ j ∈ posSet, (hM.eigenvalues j) ^ 2 = (k : ℝ) + W₂ - μ₁ ^ 2 := by
    have hsplit : ∑ j : C, (hM.eigenvalues j) ^ 2 =
        (hM.eigenvalues j₀) ^ 2 + ∑ j ∈ 𝒦.erase           j₀, (hM.eigenvalues j) ^ 2 :=
      (𝒸                    𝒦           (fun j => (hM.eigenvalues j) ^ 2) (𝒢               j₀)).symm
    have heq : ∑ j ∈ 𝒦.erase           j₀, (hM.eigenvalues j) ^ 2 =
        ∑ j ∈ posSet, (hM.eigenvalues j) ^ 2 := by
      symm
      refine 𝓗                 hpos_sub fun j hj hjn => ?_
      have hne : j ≠ j₀ := (𝒩.mp                hj).1
      simp only [posSet, 𝒜                , 𝒢              , true_and, not_lt] at hjn
      have h0 : hM.eigenvalues j = 0 := le_antisymm hjn (hother_nn j hne)
      simp [h0]
    rw [heq] at hsplit
    have hsq : (hM.eigenvalues j₀) ^ 2 = μ₁ ^ 2 := by dsimp [μ₁]; ring
    linarith
  have hp_ge1 : 1 ≤ p := by
    by_contra hp0
    have hpe : posSet = ∅ := 𝓿.mp                   (by omega)
    rw [hpe, 𝔨               ] at htr1
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := 𝔇               k
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq posSet hM.eigenvalues
  rw [htr1, htr2] at hcs
  let c_nat : ℕ := r - 1
  have hc_ge2 : 2 ≤ c_nat := by omega
  let lam : ℝ := (c_nat : ℝ) * μ₁
  have hineq : ((c_nat : ℝ) * k + lam) ^ 2 ≤
      (p : ℝ) * ((c_nat : ℝ) ^ 2 * k + (c_nat : ℝ) * k + (k : ℝ) * lam - lam ^ 2) := by
    have hc_pos : (0 : ℝ) < (c_nat : ℝ) := by exact_mod_cast (show 0 < c_nat by omega)
    have hcs_mul : (c_nat : ℝ) ^ 2 * ((k : ℝ) + μ₁) ^ 2 ≤
        (c_nat : ℝ) ^ 2 * ((p : ℝ) * ((k : ℝ) + W₂ - μ₁ ^ 2)) :=
      mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    have hw_bound : (c_nat : ℝ) ^ 2 * W₂ ≤ (c_nat : ℝ) * (k : ℝ) + (k : ℝ) * lam := by
      have h1 : (c_nat : ℝ) * ((c_nat : ℝ) * W₂) ≤ (c_nat : ℝ) * W₁ :=
        mul_le_mul_of_nonneg_left hW2_le hc_pos.le
      have h2 : (c_nat : ℝ) * W₁ ≤ (c_nat : ℝ) * ((k : ℝ) + (k : ℝ) * μ₁) :=
        mul_le_mul_of_nonneg_left hW1_le hc_pos.le
      dsimp [lam]; nlinarith
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := 𝔇               p
    have hlhs : ((c_nat : ℝ) * k + lam) ^ 2 = (c_nat : ℝ) ^ 2 * ((k : ℝ) + μ₁) ^ 2 := by
      dsimp [lam]; ring
    have hrhs_diff :
        (p : ℝ) * ((c_nat : ℝ) ^ 2 * k + (c_nat : ℝ) * k + (k : ℝ) * lam - lam ^ 2) -
        (c_nat : ℝ) ^ 2 * ((p : ℝ) * ((k : ℝ) + W₂ - μ₁ ^ 2)) =
        (p : ℝ) * ((c_nat : ℝ) * (k : ℝ) + (k : ℝ) * lam - (c_nat : ℝ) ^ 2 * W₂) := by
      dsimp [lam]; ring
    nlinarith
  have hdisc := spectral_discriminant_bound c_nat p k lam hc_ge2 hp_ge1 hk_ge hineq
  have hc_eq : c_nat + 1 = r := by dsimp [c_nat]; omega
  rw [hc_eq] at hdisc
  have h2rr : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
  have h4eq : 4 * (r - 1) * r = 2 * (2 * r * r - 2 * r) := by
    zify [h2rr, (show 1 ≤ r by omega)]; ring
  dsimp [c_nat] at hdisc
  omega

/-- Global Gram identity on a component partition `V : Fin m -> Finset (Finset (Fin n))`. -/
private lemma gram_identity {n : ℕ} {K : Finset (Finset (Fin n))}
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {m : ℕ} (V : Fin m → Finset (Finset (Fin n)))
    (hVK : ∀ c, ∀ A ∈ V c, A ∈ K)
    (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
    (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B)
    (x : (c : Fin m) → V c → ℝ) :
    ∑ i : Fin n, (∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0)) ^ 2 =
      (∑ c : Fin m, ∑ A : V c, x c A) ^ 2 +
        ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) := by
  have hinter_eq : ∀ (c₁ : Fin m) (A : V c₁) (c₂ : Fin m) (B : V c₂),
      (∑ i : Fin n, (if i ∈ A.1 then (1 : ℝ) else 0) * (if i ∈ B.1 then (1 : ℝ) else 0)) =
        1 + (if h : c₁ = c₂ then S_mat (V c₁) A (h ▸ B) else 0) := by
    intro c₁ A c₂ B
    have hcard_inter :
        (∑ i : Fin n, (if i ∈ A.1 then (1 : ℝ) else 0) * (if i ∈ B.1 then (1 : ℝ) else 0)) =
          ((A.1 ∩ B.1).card : ℝ) := by
      have h1 : ∀ i : Fin n,
          (if i ∈ A.1 then (1 : ℝ) else 0) * (if i ∈ B.1 then (1 : ℝ) else 0) =
            if i ∈ A.1 ∩ B.1 then 1 else 0 := by
        intro i
        by_cases h1 : i ∈ A.1 <;> by_cases h2 : i ∈ B.1 <;> simp [h1, h2]
      simp_rw [h1, 𝔄               , 𝔳                         , 𝔡                ]
    rw [hcard_inter]
    by_cases hc : c₁ = c₂
    · subst hc
      simp only [dif_pos rfl, S_mat]
      by_cases hAB : A = B
      · subst hAB; simp
      · simp only [hAB, ite_false]
        by_cases hd : Disjoint A.1 B.1
        · simp [hd, 𝓀.mp                                  hd]
        · simp only [hd, ite_false, add_zero]
          have hne : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
          have hle1 : (A.1 ∩ B.1).card ≤ 1 := hlin A.1 (hVK c₁ A.1 A.2) B.1 (hVK c₁ B.1 B.2) hne
          have hge1 : 1 ≤ (A.1 ∩ B.1).card :=
            𝒴.mpr               (𝓓.mp                                      hd)
          have h1 : (A.1 ∩ B.1).card = 1 := by omega
          simp [h1]
    · simp only [dif_neg hc, add_zero]
      have hne : A.1 ≠ B.1 := fun hEq =>
        𝒷.mp                    (hV_disj c₁ c₂ hc) A.2 (hEq ▸ B.2)
      have hnd : ¬ Disjoint A.1 B.1 := hV_meet c₁ c₂ hc A.1 A.2 B.1 B.2
      have hle1 : (A.1 ∩ B.1).card ≤ 1 := hlin A.1 (hVK c₁ A.1 A.2) B.1 (hVK c₂ B.1 B.2) hne
      have hge1 : 1 ≤ (A.1 ∩ B.1).card :=
        𝒴.mpr               (𝓓.mp                                      hnd)
      have h1 : (A.1 ∩ B.1).card = 1 := by omega
      simp [h1]
  -- Expand LHS using sigma type for clean double-sum exchange
  let I := Σ c : Fin m, V c
  let xv (p : I) : ℝ := x p.1 p.2
  have hL : ∑ i : Fin n, (∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0)) ^ 2 =
      ∑ p : I, ∑ q : I, xv p * xv q *
        (∑ i : Fin n, (if i ∈ p.2.1 then (1 : ℝ) else 0) * (if i ∈ q.2.1 then (1 : ℝ) else 0)) := by
    have hflat : ∀ i : Fin n, (∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0)) =
        ∑ p : I, xv p * (if i ∈ p.2.1 then 1 else 0) :=
      fun i => (𝓖                 (fun p : I => xv p * (if i ∈ p.2.1 then (1 : ℝ) else 0))).symm
    simp_rw [hflat, sq, 𝓨             , 𝒾             ]
    rw [𝓯              ]
    refine 𝒲                rfl fun p _ => ?_
    rw [𝓯              ]
    refine 𝒲                rfl fun q _ => ?_
    refine 𝒲                rfl fun i _ => by ring
  rw [hL]
  have hinner : ∀ p q : I,
      xv p * xv q *
        (∑ i : Fin n, (if i ∈ p.2.1 then (1 : ℝ) else 0) * (if i ∈ q.2.1 then (1 : ℝ) else 0)) =
      xv p * xv q + xv p * xv q * (if h : p.1 = q.1 then S_mat (V p.1) p.2 (h ▸ q.2) else 0) := by
    intro p q
    rw [hinter_eq p.1 p.2 q.1 q.2, mul_add, mul_one]
  simp_rw [hinner, 𝒻                     ]
  congr 1
  · have hsum_flat : (∑ c : Fin m, ∑ A : V c, x c A) = ∑ p : I, xv p :=
      (𝓖                 xv).symm
    rw [hsum_flat, sq, 𝓨             ]
    refine 𝒲                rfl fun p _ => (𝒾              _ _ _).symm
  · rw [𝓖                ]
    refine 𝒲                rfl fun c₁ _ => ?_
    simp only [dotProduct, 𝓩            , 𝒾             ]
    refine 𝒲                rfl fun A _ => ?_
    rw [𝓖                ]
    have hcollapse : ∀ c₂ : Fin m,
        (∑ B : V c₂, xv ⟨c₁, A⟩ * xv ⟨c₂, B⟩ *
          (if h : c₁ = c₂ then S_mat (V c₁) A (h ▸ B) else 0)) =
          if c₂ = c₁ then ∑ B : V c₁, x c₁ A * (S_mat (V c₁) A B * x c₁ B) else 0 := by
      intro c₂
      by_cases hc : c₂ = c₁
      · subst c₂
        simp only [ite_true, ↓reduceDIte, xv]
        refine 𝒲                rfl fun B _ => by ring
      · have hc' : c₁ ≠ c₂ := Ne.symm hc
        rw [if_neg hc]
        refine 𝔀                  fun B _ => ?_
        rw [dif_neg hc', mul_zero]
    rw [𝒲                rfl fun c₂ _ => hcollapse c₂]
    rw [𝓎                  𝒦           c₁]
    simp only [𝒢              , ite_true]

/-- Total positive eigenvalues across all components <= n. -/
private lemma sum_pos_eigs_le_n {n : ℕ} {K : Finset (Finset (Fin n))}
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {m : ℕ} (V : Fin m → Finset (Finset (Fin n)))
    (hVK : ∀ c, ∀ A ∈ V c, A ∈ K)
    (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
    (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B) :
    ∑ c : Fin m, (𝒦.filter           (fun j : V c => 0 < (M_mat_isHermitian (V c)).eigenvalues j)).card ≤ n := by
  let posSet (c : Fin m) : Finset (V c) :=
    𝒦.filter           (fun j : V c => 0 < (M_mat_isHermitian (V c)).eigenvalues j)
  let Idx := Σ c : Fin m, {j : V c // j ∈ posSet c}
  let Tvec (idx : Idx) (i : Fin n) : ℝ :=
    ∑ A : V idx.1,
      scaleVec (V idx.1) (⇑((M_mat_isHermitian (V idx.1)).eigenvectorBasis idx.2.1)) A *
        (if i ∈ A.1 then 1 else 0)
  have hli : LinearIndependent ℝ Tvec := by
    rw [𝔑                            ]
    intro g hrel
    let coeff (c : Fin m) (j : V c) : ℝ :=
      if hj : j ∈ posSet c then g ⟨c, ⟨j, hj⟩⟩ else 0
    let y (c : Fin m) : V c → ℝ :=
      ∑ j : V c, coeff c j • ⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)
    let x (c : Fin m) : V c → ℝ := scaleVec (V c) (y c)
    have hinc_eq : ∀ i : Fin n,
        (∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0)) =
          ∑ idx : Idx, g idx * Tvec idx i := by
      intro i
      rw [𝓖                ]
      refine 𝒲                rfl fun c _ => ?_
      simp_rw [Tvec, 𝒾             ]
      have hcomm :
          (∑ j : {j : V c // j ∈ posSet c}, ∑ A : V c,
            g ⟨c, j⟩ * (scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j.1)) A *
              (if i ∈ A.1 then 1 else 0))) =
          ∑ A : V c, ∑ j : {j : V c // j ∈ posSet c},
            g ⟨c, j⟩ * (scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j.1)) A *
              (if i ∈ A.1 then 1 else 0)) := 𝓯              
      rw [hcomm]
      refine 𝒲                rfl fun A _ => ?_
      have hxA : x c A = ∑ j : {j : V c // j ∈ posSet c},
          g ⟨c, j⟩ * scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j.1)) A := by
        dsimp [x, scaleVec, y]
        rw [𝓠               , 𝔩             ]
        have hsub_eq : ∑ j : V c, (coeff c j • ⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)) A /
            𝓂         ((A.1.card : ℝ) - 1) =
            ∑ j ∈ posSet c, (coeff c j • ⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)) A /
              𝓂         ((A.1.card : ℝ) - 1) := by
          symm
          refine 𝓗                 (𝓃                  _) fun j _ hjn => ?_
          simp [coeff, hjn]
        change (∑ j : V c, (coeff c j • ⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)) A /
            𝓂         ((A.1.card : ℝ) - 1)) = _
        rw [hsub_eq, ← 𝔫                   (posSet c)]
        refine 𝒲                rfl fun j _ => ?_
        simp only [coeff, j.2, dif_pos, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
      rw [hxA, 𝓨             ]
      refine 𝒲                rfl fun j _ => by ring
    have hinc0 : ∀ i : Fin n, ∑ c : Fin m, ∑ A : V c, x c A * (if i ∈ A.1 then 1 else 0) = 0 := by
      intro i
      rw [hinc_eq i]
      simpa only [𝓠               , Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hrel i
    have hgr := gram_identity hlin V hVK hV_disj hV_meet x
    simp only [hinc0, sq, mul_zero, 𝔪                    ] at hgr
    have hsum_quad : ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) =
        ∑ c : Fin m, ∑ j : V c, (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 := by
      refine 𝒲                rfl fun c _ => ?_
      rw [scaleVec_quad_eq (V c) (y c)]
      exact hermitian_quad_lincomb (M_mat_isHermitian (V c)) (coeff c)
    have hterm_nn : ∀ c : Fin m, ∀ j : V c,
        0 ≤ (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 := by
      intro c j
      by_cases hj : j ∈ posSet c
      · exact mul_nonneg ((𝒜.mp                 hj).2).le (sq_nonneg _)
      · simp [coeff, hj]
    have hsum0 : ∑ c : Fin m, ∑ j : V c, (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 = 0 := by
      have hnn : 0 ≤ ∑ c : Fin m, ∑ j : V c, (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 :=
        𝓋                 fun c _ => 𝓋                 fun j _ => hterm_nn c j
      have hsq : 0 ≤ (∑ c : Fin m, ∑ A : V c, x c A) * (∑ c : Fin m, ∑ A : V c, x c A) :=
        mul_self_nonneg _
      rw [hsum_quad] at hgr
      linarith
    intro idx
    rcases idx with ⟨c, ⟨j, hj⟩⟩
    have hc0 : ∑ j' : V c, (M_mat_isHermitian (V c)).eigenvalues j' * (coeff c j') ^ 2 = 0 :=
      (𝓬                                fun c' _ =>
        𝓋                 fun j' _ => hterm_nn c' j').mp hsum0 c (𝒢               c)
    have hj0 : (M_mat_isHermitian (V c)).eigenvalues j * (coeff c j) ^ 2 = 0 :=
      (𝓬                                fun j' _ => hterm_nn c j').mp hc0 j (𝒢               j)
    have heig : 0 < (M_mat_isHermitian (V c)).eigenvalues j := (𝒜.mp                 hj).2
    have hcj0 : coeff c j = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hj0).resolve_left heig.ne')
    simpa [coeff, hj] using hcj0
  have hcard := hli.fintype_card_le_finrank
  simpa only [Idx, 𝓼                 , 𝓉               , Module.finrank_fin_fun] using hcard

/-- Total negative eigenvalues across all components <= 1. -/
private lemma sum_neg_eigs_le_one {n : ℕ} {K : Finset (Finset (Fin n))}
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {m : ℕ} (V : Fin m → Finset (Finset (Fin n)))
    (hVK : ∀ c, ∀ A ∈ V c, A ∈ K)
    (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
    (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B) :
    ∑ c : Fin m, (𝒦.filter           (fun j : V c => (M_mat_isHermitian (V c)).eigenvalues j < 0)).card ≤ 1 := by
  let negSet (c : Fin m) : Finset (V c) :=
    𝒦.filter           (fun j : V c => (M_mat_isHermitian (V c)).eigenvalues j < 0)
  have hpsd : ∀ x : (c : Fin m) → V c → ℝ,
      0 ≤ (∑ c : Fin m, ∑ A : V c, x c A) ^ 2 +
            ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) := by
    intro x
    rw [← gram_identity hlin V hVK hV_disj hV_meet x]
    exact 𝓋                 fun _ _ => sq_nonneg _
  by_contra hgt1
  push Not at hgt1
  let NegIdx := Σ c : Fin m, {j : V c // j ∈ negSet c}
  have hcard_gt : 1 < 𝓢            NegIdx := by
    have hEq : 𝓢            NegIdx = ∑ c : Fin m, (negSet c).card := by
      simp [NegIdx, 𝓼                 , 𝓉               ]
    rw [hEq]
    exact hgt1
  obtain ⟨idx₁, idx₂, hne⟩ := 𝔒                                  hcard_gt
  rcases idx₁ with ⟨c₁, ⟨j₁, hj₁⟩⟩
  rcases idx₂ with ⟨c₂, ⟨j₂, hj₂⟩⟩
  have hlam₁ : (M_mat_isHermitian (V c₁)).eigenvalues j₁ < 0 := (𝒜.mp                 hj₁).2
  have hlam₂ : (M_mat_isHermitian (V c₂)).eigenvalues j₂ < 0 := (𝒜.mp                 hj₂).2
  let v₁ : V c₁ → ℝ := scaleVec (V c₁) (⇑((M_mat_isHermitian (V c₁)).eigenvectorBasis j₁))
  let v₂ : V c₂ → ℝ := scaleVec (V c₂) (⇑((M_mat_isHermitian (V c₂)).eigenvectorBasis j₂))
  let s₁ : ℝ := ∑ A : V c₁, v₁ A
  let s₂ : ℝ := ∑ A : V c₂, v₂ A
  -- Choose (α, β) ≠ (0, 0) with α*s₁ + β*s₂ = 0
  have hex_ab : ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ α * s₁ + β * s₂ = 0 := by
    by_cases hs : s₁ = 0 ∧ s₂ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hs.1, hs.2]⟩
    · refine ⟨s₂, -s₁, ?_, by ring⟩
      by_contra hboth
      push Not at hboth
      exact hs ⟨by linarith, hboth.1⟩
  obtain ⟨α, β, hab, hzero⟩ := hex_ab
  by_cases hc : c₁ = c₂
  · subst hc
    have hjne : j₁ ≠ j₂ := by
      intro hEq; subst hEq; exact hne rfl
    let coeff : V c₁ → ℝ := fun j => (if j = j₁ then α else 0) + (if j = j₂ then β else 0)
    let x : (c : Fin m) → V c → ℝ := fun c =>
      if h : c = c₁ then h ▸ scaleVec (V c₁) (∑ j : V c₁, coeff j • ⇑((M_mat_isHermitian (V c₁)).eigenvectorBasis j)) else 0
    have hvec_eq : scaleVec (V c₁) (∑ j : V c₁, coeff j • ⇑((M_mat_isHermitian (V c₁)).eigenvectorBasis j)) =
        fun A => α * v₁ A + β * v₂ A := by
      ext A
      dsimp [scaleVec, v₁, v₂, coeff]
      rw [𝓠               ]
      simp only [Pi.smul_apply, smul_eq_mul, add_mul, ite_mul, zero_mul,
        𝒻                     , 𝓎                 , ite_true, 𝔰                ]
      ring
    have hx_sum : ∑ c : Fin m, ∑ A : V c, x c A = 0 := by
      rw [𝓹                    c₁ (fun c _ hnc => by simp [x, hnc]) (fun h => (h (𝒢               _)).elim)]
      simp only [x, dif_pos rfl, hvec_eq, 𝒻                     , ← 𝒾             ]
      exact hzero
    have hx_quad : ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) < 0 := by
      rw [𝓹                    c₁ (fun c _ hnc => by simp [x, hnc]) (fun h => (h (𝒢               _)).elim)]
      simp only [x, dif_pos rfl]
      rw [scaleVec_quad_eq, hermitian_quad_lincomb]
      have hterm : ∀ j : V c₁, (M_mat_isHermitian (V c₁)).eigenvalues j * (coeff j) ^ 2 =
          (if j = j₁ then (M_mat_isHermitian (V c₁)).eigenvalues j₁ * α ^ 2 else 0) +
          (if j = j₂ then (M_mat_isHermitian (V c₁)).eigenvalues j₂ * β ^ 2 else 0) := by
        intro j
        by_cases h1 : j = j₁
        · subst h1; simp [coeff, hjne]
        · by_cases h2 : j = j₂
          · subst h2; simp [coeff, h1]
          · simp [coeff, h1, h2]
      simp_rw [hterm, 𝒻                     , 𝓎                 , 𝒢              , ite_true]
      rcases hab with ha | hb
      · have h1 := mul_neg_of_neg_of_pos hlam₁ (sq_pos_of_ne_zero ha)
        have h2 := mul_nonpos_of_nonpos_of_nonneg hlam₂.le (sq_nonneg β)
        linarith
      · have h1 := mul_nonpos_of_nonpos_of_nonneg hlam₁.le (sq_nonneg α)
        have h2 := mul_neg_of_neg_of_pos hlam₂ (sq_pos_of_ne_zero hb)
        linarith
    have hbad := hpsd x
    rw [hx_sum] at hbad
    linarith
  · -- Distinct components c1 != c2
    let x : (c : Fin m) → V c → ℝ := fun c =>
      if h1 : c = c₁ then h1 ▸ (α • v₁)
      else if h2 : c = c₂ then h2 ▸ (β • v₂)
      else 0
    have hx_sum : ∑ c : Fin m, ∑ A : V c, x c A = 0 := by
      have hterm : ∀ c : Fin m, (∑ A : V c, x c A) =
          (if c = c₁ then α * s₁ else 0) + (if c = c₂ then β * s₂ else 0) := by
        intro c
        by_cases h1 : c = c₁
        · subst h1; simp [x, hc, s₁, ← 𝒾             ]
        · by_cases h2 : c = c₂
          · subst h2; simp [x, h1, s₂, ← 𝒾             ]
          · simp [x, h1, h2]
      simp_rw [hterm, 𝒻                     , 𝓎                 , 𝒢              , ite_true]
      exact hzero
    have hquad_v : ∀ (c : Fin m) (j : V c),
        dotProduct (scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j)))
          (S_mat (V c) *ᵥ scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j))) =
        (M_mat_isHermitian (V c)).eigenvalues j := by
      intro c j
      rw [scaleVec_quad_eq, (M_mat_isHermitian (V c)).mulVec_eigenvectorBasis j,
        dotProduct_smul, eigvec_ortho (M_mat_isHermitian (V c)) j j]
      simp
    have hx_quad : ∑ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) < 0 := by
      have hterm : ∀ c : Fin m, dotProduct (x c) (S_mat (V c) *ᵥ x c) =
          (if c = c₁ then (M_mat_isHermitian (V c₁)).eigenvalues j₁ * α ^ 2 else 0) +
          (if c = c₂ then (M_mat_isHermitian (V c₂)).eigenvalues j₂ * β ^ 2 else 0) := by
        intro c
        by_cases h1 : c = c₁
        · subst c
          simp only [ite_true, if_neg hc, add_zero, x, dif_pos rfl]
          rw [𝓔                 , smul_dotProduct, dotProduct_smul, hquad_v c₁ j₁]
          simp only [smul_eq_mul]; ring
        · by_cases h2 : c = c₂
          · subst c
            simp only [if_neg h1, ite_true, zero_add, x, dif_neg h1, ↓reduceDIte]
            rw [𝓔                 , smul_dotProduct, dotProduct_smul, hquad_v c₂ j₂]
            simp only [smul_eq_mul]; ring
          · simp [x, h1, h2]
      simp_rw [hterm, 𝒻                     , 𝓎                 , 𝒢              , ite_true]
      rcases hab with ha | hb
      · have h1 := mul_neg_of_neg_of_pos hlam₁ (sq_pos_of_ne_zero ha)
        have h2 := mul_nonpos_of_nonpos_of_nonneg hlam₂.le (sq_nonneg β)
        linarith
      · have h1 := mul_nonpos_of_nonpos_of_nonneg hlam₁.le (sq_nonneg α)
        have h2 := mul_neg_of_neg_of_pos hlam₂ (sq_pos_of_ne_zero hb)
        linarith
    have hbad := hpsd x
    rw [hx_sum] at hbad
    linarith

/-- If component c0 has a negative eigenvalue, then every other component c != c0 has ALL eigenvalues strictly positive! -/
private lemma other_component_strictly_pos {n r : ℕ} (hr : 3 ≤ r) {K : Finset (Finset (Fin n))}
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    {m : ℕ} (V : Fin m → Finset (Finset (Fin n)))
    (hVK : ∀ c, ∀ A ∈ V c, A ∈ K)
    (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
    (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B)
    (c₀ : Fin m) (j₀ : V c₀)
    (hj₀_neg : (M_mat_isHermitian (V c₀)).eigenvalues j₀ < 0)
    (c : Fin m) (hcne : c ≠ c₀)
    (hc_nn : ∀ j : V c, 0 ≤ (M_mat_isHermitian (V c)).eigenvalues j) :
    ∀ j : V c, 0 < (M_mat_isHermitian (V c)).eigenvalues j := by
  have hd_pos : ∀ (c' : Fin m) (A : V c'), 0 < (A.1.card : ℝ) - 1 := by
    intro c' A
    have h1 : (r : ℝ) ≤ (A.1.card : ℝ) := by exact_mod_cast hsize A.1 (hVK c' A.1 A.2)
    have h2 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hpsd : ∀ x : (c' : Fin m) → V c' → ℝ,
      0 ≤ (∑ c' : Fin m, ∑ A : V c', x c' A) ^ 2 +
            ∑ c' : Fin m, dotProduct (x c') (S_mat (V c') *ᵥ x c') := by
    intro x
    rw [← gram_identity hlin V hVK hV_disj hV_meet x]
    exact 𝓋                 fun _ _ => sq_nonneg _
  intro j
  by_contra hle0
  push Not at hle0
  have heq0 : (M_mat_isHermitian (V c)).eigenvalues j = 0 := le_antisymm hle0 (hc_nn j)
  let z : V c → ℝ := scaleVec (V c) (⇑((M_mat_isHermitian (V c)).eigenvectorBasis j))
  let w : V c₀ → ℝ := scaleVec (V c₀) (⇑((M_mat_isHermitian (V c₀)).eigenvectorBasis j₀))
  let az : V c → ℝ := fun A => |z A|
  let aw : V c₀ → ℝ := fun A => |w A|
  have hz_quad : dotProduct z (S_mat (V c) *ᵥ z) = 0 := by
    rw [scaleVec_quad_eq, (M_mat_isHermitian (V c)).mulVec_eigenvectorBasis j, heq0,
      zero_smul, dotProduct_zero]
  have hw_quad : dotProduct w (S_mat (V c₀) *ᵥ w) < 0 := by
    rw [scaleVec_quad_eq, (M_mat_isHermitian (V c₀)).mulVec_eigenvectorBasis j₀,
      dotProduct_smul, eigvec_ortho (M_mat_isHermitian (V c₀)) j₀ j₀]
    simpa using hj₀_neg
  have haz_quad : dotProduct az (S_mat (V c) *ᵥ az) ≤ 0 := (quad_abs_le_S_mat (V c) z).trans hz_quad.le
  have haw_quad : dotProduct aw (S_mat (V c₀) *ᵥ aw) < 0 :=
    lt_of_le_of_lt (quad_abs_le_S_mat (V c₀) w) hw_quad
  have hsum_pos : ∀ (c' : Fin m) (j' : V c'),
      0 < ∑ A : V c', |scaleVec (V c') (⇑((M_mat_isHermitian (V c')).eigenvectorBasis j')) A| := by
    intro c' j'
    have hnz : ∃ A : V c', scaleVec (V c') (⇑((M_mat_isHermitian (V c')).eigenvectorBasis j')) A ≠ 0 := by
      by_contra hall0
      push Not at hall0
      have hortho := eigvec_ortho (M_mat_isHermitian (V c')) j' j'
      have hb0 : ∀ A : V c', ⇑((M_mat_isHermitian (V c')).eigenvectorBasis j') A = 0 := by
        intro A
        have hA := hall0 A
        dsimp [scaleVec] at hA
        exact (div_eq_zero_iff.mp hA).resolve_right (𝓷.mpr             (hd_pos c' A)).ne'
      simp [dotProduct, hb0] at hortho
    obtain ⟨A, hA⟩ := hnz
    exact 𝔥               (fun _ _ => abs_nonneg _) ⟨A, 𝒢               A, abs_pos.mpr hA⟩
  let Saz : ℝ := ∑ A : V c, az A
  let Saw : ℝ := ∑ A : V c₀, aw A
  have hSaz_pos : 0 < Saz := hsum_pos c j
  let u : (c' : Fin m) → V c' → ℝ := fun c' =>
    if h1 : c' = c₀ then h1 ▸ (Saz • aw)
    else if h2 : c' = c then h2 ▸ ((-Saw) • az)
    else 0
  have hu_sum0 : ∑ c' : Fin m, ∑ A : V c', u c' A = 0 := by
    have hterm : ∀ c' : Fin m, (∑ A : V c', u c' A) =
        (if c' = c₀ then Saz * Saw else 0) + (if c' = c then (-Saw) * Saz else 0) := by
      intro c'
      by_cases h1 : c' = c₀
      · subst c'
        simp only [ite_true, if_neg hcne.symm, add_zero, u, dif_pos rfl, Pi.smul_apply, smul_eq_mul,
          ← 𝒾             ]
        rfl
      · by_cases h2 : c' = c
        · subst c'
          simp only [if_neg h1, ite_true, zero_add, u, dif_neg h1, ↓reduceDIte, Pi.smul_apply,
            smul_eq_mul, ← 𝒾             ]
          rfl
        · simp [u, h1, h2]
    simp_rw [hterm, 𝒻                     , 𝓎                 , 𝒢              , ite_true]
    ring
  have hu_quad_neg : ∑ c' : Fin m, dotProduct (u c') (S_mat (V c') *ᵥ u c') < 0 := by
    have hterm : ∀ c' : Fin m, dotProduct (u c') (S_mat (V c') *ᵥ u c') =
        (if c' = c₀ then Saz ^ 2 * dotProduct aw (S_mat (V c₀) *ᵥ aw) else 0) +
        (if c' = c then Saw ^ 2 * dotProduct az (S_mat (V c) *ᵥ az) else 0) := by
      intro c'
      by_cases h1 : c' = c₀
      · subst c'
        simp only [ite_true, if_neg hcne.symm, add_zero, u, dif_pos rfl]
        rw [𝓔                 , smul_dotProduct, dotProduct_smul]
        simp only [smul_eq_mul]; ring
      · by_cases h2 : c' = c
        · subst c'
          simp only [if_neg h1, ite_true, zero_add, u, dif_neg h1, ↓reduceDIte]
          rw [𝓔                 , smul_dotProduct, dotProduct_smul]
          simp only [smul_eq_mul]; ring
        · simp [u, h1, h2]
    simp_rw [hterm, 𝒻                     , 𝓎                 , 𝒢              , ite_true]
    have h1 := mul_neg_of_pos_of_neg (sq_pos_of_pos hSaz_pos) haw_quad
    have h2 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg Saw) haz_quad
    linarith
  have hbad := hpsd u
  rw [hu_sum0] at hbad
  linarith

/-- Main Normalized Spectral Tutte-Berge Theorem. -/
theorem spectral_tutte_berge_bound {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r)
    (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hK2n : K.card ≤ 2 * n)
    (S : Finset (Finset (Fin n))) (m : ℕ) (V : Fin m → Finset (Finset (Fin n)))
    (hV_ne : ∀ c, (V c).Nonempty)
    (hV_sub : ∀ c, V c ⊆ K \ S)
    (hV_disj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (V c₁) (V c₂))
    (hV_meet : ∀ c₁ c₂, c₁ ≠ c₂ → ∀ A ∈ V c₁, ∀ B ∈ V c₂, ¬ Disjoint A B)
    (hTB : n + 1 ≤ ∑ c : Fin m, ((V c).card + 1) / 2)
    (hSum : ∑ c : Fin m, (V c).card + S.card = K.card) :
    ∃ (c₀ : Fin m) (p : ℕ),
      2 * r * r - 2 * r ≤ p ∧
      (∑ c ∈ 𝒦.erase           c₀, (V c).card) + p ≤ n ∧
      1 ≤ ∑ c ∈ 𝒦.erase           c₀, (V c).card ∧
      2 * p + 1 ≤ (V c₀).card ∧
      n + 1 ≤ ((V c₀).card + 1) / 2 + ∑ c ∈ 𝒦.erase           c₀, (V c).card ∧
      (V c₀).card + (∑ c ∈ 𝒦.erase           c₀, (V c).card) + S.card = K.card := by
  have hVK : ∀ c, ∀ A ∈ V c, A ∈ K := fun c A hA => (𝒶.mp                (hV_sub c hA)).1
  let posSet (c : Fin m) : Finset (V c) :=
    𝒦.filter           (fun j : V c => 0 < (M_mat_isHermitian (V c)).eigenvalues j)
  let negSet (c : Fin m) : Finset (V c) :=
    𝒦.filter           (fun j : V c => (M_mat_isHermitian (V c)).eigenvalues j < 0)
  have hsum_pos_le : ∑ c : Fin m, (posSet c).card ≤ n :=
    sum_pos_eigs_le_n hlin V hVK hV_disj hV_meet
  have hsum_neg_le : ∑ c : Fin m, (negSet c).card ≤ 1 :=
    sum_neg_eigs_le_one hlin V hVK hV_disj hV_meet
  -- Exclude Case 0 (all negSet empty)
  have hex_neg : ∃ c₀ : Fin m, (negSet c₀).card = 1 := by
    by_contra hno
    have hall0 : ∀ c : Fin m, (negSet c).card = 0 := by
      intro c
      have hle : (negSet c).card ≤ 1 :=
        (𝓺                    (f := fun c' => (negSet c').card)
          (fun _ _ => 𝓲           _) (𝒢               c)).trans hsum_neg_le
      have hne1 : (negSet c).card ≠ 1 := fun h => hno ⟨c, h⟩
      omega
    have hcontra : n + 1 ≤ n := by
      calc n + 1 ≤ ∑ c : Fin m, ((V c).card + 1) / 2 := hTB
        _ ≤ ∑ c : Fin m, (posSet c).card := by
            refine 𝒱                 fun c _ => case0_pos_ge hr (V c) (hV_ne c)
              (fun A hA => hsize A (hVK c A hA)) fun j => ?_
            by_contra hlt
            push Not at hlt
            have hjmem : j ∈ negSet c := 𝒜.mpr                 ⟨𝒢               j, hlt⟩
            have hpos := 𝒴.mpr               ⟨j, hjmem⟩
            have := hall0 c
            omega
        _ ≤ n := hsum_pos_le
    omega
  obtain ⟨c₀, hc₀_neg1⟩ := hex_neg
  obtain ⟨j₀, hj₀_eq⟩ := 𝓚.mp                  hc₀_neg1
  have hj₀_neg : (M_mat_isHermitian (V c₀)).eigenvalues j₀ < 0 :=
    (𝒜.mp                 (by rw [hj₀_eq]; simp : j₀ ∈ negSet c₀)).2
  have hother_neg0 : ∀ c : Fin m, c ≠ c₀ → (negSet c).card = 0 := by
    intro c hcne
    have htwo : (negSet c₀).card + (negSet c).card ≤ ∑ c' : Fin m, (negSet c').card := by
      have hs := 𝔧                                     (f := fun c' => (negSet c').card)
        (𝓃                  ({c₀, c} : Finset (Fin m)))
        (fun _ _ _ => 𝓲           _)
      rw [𝔦               hcne.symm] at hs
      exact hs
    omega
  have hother_pos : ∀ c : Fin m, c ≠ c₀ → (posSet c).card = (V c).card := by
    intro c hcne
    have hc_nn : ∀ j : V c, 0 ≤ (M_mat_isHermitian (V c)).eigenvalues j := by
      intro j
      by_contra hlt
      push Not at hlt
      have hjmem : j ∈ negSet c := 𝒜.mpr                 ⟨𝒢               j, hlt⟩
      have hpos := 𝒴.mpr               ⟨j, hjmem⟩
      have := hother_neg0 c hcne
      omega
    have hall := other_component_strictly_pos hr hsize hlin V hVK hV_disj hV_meet c₀ j₀ hj₀_neg c hcne hc_nn
    have hfilt : posSet c = 𝒦           := by ext j; simp [posSet, hall j]
    rw [hfilt, 𝓊               , 𝓉               ]
  let k : ℕ := (V c₀).card
  let R : ℕ := ∑ c ∈ 𝒦.erase           c₀, (V c).card
  let p : ℕ := (posSet c₀).card
  have hRp_le : R + p ≤ n := by
    have hsplit : ∑ c : Fin m, (posSet c).card =
        (posSet c₀).card + ∑ c ∈ 𝒦.erase           c₀, (posSet c).card :=
      (𝒸                    𝒦           (fun c => (posSet c).card) (𝒢               c₀)).symm
    have hrest : ∑ c ∈ 𝒦.erase           c₀, (posSet c).card = R :=
      𝒲                rfl fun c hc => hother_pos c (𝒩.mp                hc).1
    dsimp [p]
    omega
  have hkRS : k + R + S.card = K.card := by
    have hsplit : ∑ c : Fin m, (V c).card =
        (V c₀).card + ∑ c ∈ 𝒦.erase           c₀, (V c).card :=
      (𝒸                    𝒦           (fun c => (V c).card) (𝒢               c₀)).symm
    dsimp [k, R]
    omega
  have hTB_split : n + 1 ≤ (k + 1) / 2 + R := by
    have hsplit : ∑ c : Fin m, ((V c).card + 1) / 2 =
        ((V c₀).card + 1) / 2 + ∑ c ∈ 𝒦.erase           c₀, ((V c).card + 1) / 2 :=
      (𝒸                    𝒦           (fun c => ((V c).card + 1) / 2) (𝒢               c₀)).symm
    have hrest : ∑ c ∈ 𝒦.erase           c₀, ((V c).card + 1) / 2 ≤ R := by
      refine 𝒱                 fun c _ => ?_
      have := 𝒴.mpr               (hV_ne c)
      omega
    dsimp [k]
    omega
  have hR_ge1 : 1 ≤ R := by omega
  have hk_ge : 2 * p + 1 ≤ k := by omega
  have hp_ge : 2 * r * r - 2 * r ≤ p := by
    refine case1_disc_ge hr (V c₀) (fun A hA => hsize A (hVK c₀ A hA)) j₀ hj₀_neg ?_ hk_ge
    intro j hjne
    have hnot : j ∉ negSet c₀ := by rw [hj₀_eq]; simp [hjne]
    simp only [negSet, 𝒜                , 𝒢              , true_and, not_lt] at hnot
    exact hnot
  exact ⟨c₀, p, hp_ge, hRp_le, hR_ge1, hk_ge, hTB_split, hkRS⟩

end E19SpectralTB

private theorem criticalMatching {n r : ℕ} (K : Finset (Finset (Fin n)))
    (hr : 3 ≤ r) (hwit : ∃ T ∈ K, T.card = r) (hsize : ∀ A ∈ K, r ≤ A.card)
    (hlin : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hcrit : ∀ T ∈ K, n ≤ ((K.erase T).filter fun A => (T ∩ A).Nonempty).card)
    (htri : ¬ ∃ S ⊆ K, S.card = 3 ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B) :
    ∃ l v : Fin (K.card - n) → Finset (Fin n), (∀ i, l i ∈ K) ∧ (∀ i, v i ∈ K) ∧
      𝓆                  l ∧ 𝓆                  v ∧ (∀ i j, l i ≠ v j) ∧ ∀ i, Disjoint (l i) (v i) := by
  classical
  have hn : 1 ≤ n := by
    obtain ⟨T, _, hT⟩ := hwit
    have ht := 𝓾                   T
    simp only [𝓈               ] at ht
    omega
  by_cases hKn : K.card ≤ n
  · refine ⟨fun i => (𝓐               i.1 (by have := i.2; omega)).elim,
            fun i => (𝓐               i.1 (by have := i.2; omega)).elim,
            fun i => (𝓐               i.1 (by have := i.2; omega)).elim,
            fun i => (𝓐               i.1 (by have := i.2; omega)).elim,
            fun i => (𝓐               i.1 (by have := i.2; omega)).elim,
            fun i => (𝓐               i.1 (by have := i.2; omega)).elim,
            fun i => (𝓐               i.1 (by have := i.2; omega)).elim,
            fun i => (𝓐               i.1 (by have := i.2; omega)).elim⟩
  · push Not at hKn
    have hcases : n ≤ 2 * r * r - 2 * r ∨ n = 2 * r * r - 2 * r + 1 ∨ (r = 3 ∧ n = 15) := by
      by_cases hgap : r * r + r - 1 ≤ n
      · have hband := E19ThreeStarCutoff.critical_no_tri_upper_bound K hr hgap hwit hsize hlin hcrit htri
        rcases hband with ⟨rfl, hn3⟩ | ⟨_hr4, hn_le⟩
        · rcases hn3 with rfl | rfl | rfl | rfl
          · left; omega
          · left; omega
          · right; left; omega
          · right; right; exact ⟨rfl, rfl⟩
        · by_cases heq : n = 2 * r * r - 2 * r + 1
          · right; left; exact heq
          · left; omega
      · left
        have h₁ := Nat.mul_le_mul_right r hr
        have h₂ : 2 * r * r = 2 * (r * r) := by ring
        omega
    -- Derive K.card <= 2 * n (and <= 27 for r = 3, n = 15)
    have hK2n : K.card ≤ 2 * n := by
      rcases hcases with hlt | hbd | ⟨hr3, hn15⟩
      · have hp := E19Part3.ordered_pairs_le K 𝒦           (fun _ _ => 𝓃                  _) hlin
        simp only [𝓊               , 𝓈               ] at hp
        have hlo : K.card * (r * (r - 1)) ≤ ∑ A ∈ K, A.card * (A.card - 1) := by
          calc K.card * (r * (r - 1)) = ∑ _A ∈ K, r * (r - 1) := by simp
            _ ≤ ∑ A ∈ K, A.card * (A.card - 1) := 𝒱                 fun A hA =>
                𝓘              (hsize A hA) (𝓫                    (hsize A hA) 1)
        have hnr : n - 1 ≤ 2 * (r * (r - 1)) := by
          have h1 : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
          have h2 : 1 ≤ r := by omega
          have h3 : 1 ≤ n := by
            have : 12 ≤ r * r + r := by nlinarith only [hr]
            omega
          zify [h1, h2, h3] at hlt ⊢
          nlinarith only [hlt, hr]
        have hmul : K.card * (r * (r - 1)) ≤ (2 * n) * (r * (r - 1)) := by
          calc K.card * (r * (r - 1)) ≤ n * (n - 1) := hlo.trans hp
            _ ≤ n * (2 * (r * (r - 1))) := 𝓌                   n hnr
            _ = (2 * n) * (r * (r - 1)) := by ring
        have hpos : 0 < r * (r - 1) := 𝔎           (by omega) (by omega)
        exact 𝓜                          hmul hpos
      · have hp := E19Part3.ordered_pairs_le K 𝒦           (fun _ _ => 𝓃                  _) hlin
        simp only [𝓊               , 𝓈               ] at hp
        have hlo : K.card * (r * (r - 1)) ≤ ∑ A ∈ K, A.card * (A.card - 1) := by
          calc K.card * (r * (r - 1)) = ∑ _A ∈ K, r * (r - 1) := by simp
            _ ≤ ∑ A ∈ K, A.card * (A.card - 1) := 𝒱                 fun A hA =>
                𝓘              (hsize A hA) (𝓫                    (hsize A hA) 1)
        have hnr : n - 1 = 2 * (r * (r - 1)) := by
          have h1 : 2 * r ≤ 2 * r * r := by nlinarith only [hr]
          have h2 : 1 ≤ r := by omega
          have h3 : 1 ≤ n := by omega
          zify [h1, h2, h3] at hbd ⊢
          nlinarith only [hbd]
        have hmul : K.card * (r * (r - 1)) ≤ (2 * n) * (r * (r - 1)) := by
          calc K.card * (r * (r - 1)) ≤ n * (n - 1) := hlo.trans hp
            _ = (2 * n) * (r * (r - 1)) := by rw [hnr]; ring
        have hpos : 0 < r * (r - 1) := 𝔎           (by omega) (by omega)
        exact 𝓜                          hmul hpos
      · subst hr3; subst hn15
        have hle27 : K.card ≤ 27 := by
          refine E19Part3.n15_card_le_27 K hwit hsize hlin htri ?_
          intro T hT hTcard p₁ p₂ p₃ hp₁ hp₂ hp₃ h12 h13 h23 hne
          exact E19ThreeStarCutoff.greedy_three_star_bound (n := 15) (r := 3) (K := K)
            (by omega) hT hTcard hsize hlin htri hp₁ hp₂ hp₃ h12 h13 h23 hne
        omega
    rcases E19TutteBerge.matching_or_component_partition K hKn hK2n with hmatch | htb
    · exact hmatch
    · exfalso
      obtain ⟨S, m, V, hS_sub, hV_ne, hV_sub, hV_union, hV_disj, hV_meet, hTB, hSum⟩ := htb
      obtain ⟨c₀, p, hp_ge, hRp_le, hR_ge1, hk_ge, hTB_split, hkRS⟩ :=
        E19SpectralTB.spectral_tutte_berge_bound K hr hsize hlin hK2n S m V
          hV_ne hV_sub hV_disj hV_meet hTB hSum
      set k := (V c₀).card
      set R := ∑ c ∈ 𝒦.erase           c₀, (V c).card
      rcases hcases with hlt | hbd | ⟨hr3, hn15⟩
      · -- Regime 1: n <= 2*r*r - 2*r contradicts 2*r*r - 2*r + 1 <= p + R <= n
        omega
      · -- Regime 2: n = 2*r*r - 2*r + 1 forces R = 1, S = empty, K.card = 2*n
        have hR1 : R = 1 := by omega
        have hS0 : S.card = 0 := by omega
        have hKeq : K.card = 2 * n := by omega
        have hSemp : S = ∅ := 𝓿.mp                   hS0
        have hex_c1 : ∃ c₁ ∈ 𝒦.erase           c₀, 1 ≤ (V c₁).card := by
          by_contra hno
          push Not at hno
          have hR0 : R = 0 := 𝔀                  fun c hc => Nat.lt_one_iff.mp (hno c hc)
          omega
        obtain ⟨c₁, hc₁_er, hc₁_pos⟩ := hex_c1
        have hc₁_card : (V c₁).card = 1 := by
          have hle : (V c₁).card ≤ R :=
            𝓺                    (f := fun c => (V c).card) (fun _ _ => 𝓲           _) hc₁_er
          omega
        obtain ⟨A₀, hA₀_eq⟩ := 𝓚.mp                  hc₁_card
        have hA₀_V : A₀ ∈ V c₁ := by rw [hA₀_eq]; simp
        have hA₀_K : A₀ ∈ K := (𝒶.mp                (hV_sub c₁ hA₀_V)).1
        have hmeet_all : ∀ B ∈ K.erase A₀, (A₀ ∩ B).Nonempty := by
          intro B hBe
          obtain ⟨hBA₀, hBK⟩ := 𝒩.mp                hBe
          have hB_sdiff : B ∈ K \ S := by rw [hSemp, 𝔬                 ]; exact hBK
          rw [← hV_union] at hB_sdiff
          obtain ⟨c₂, _, hB_V⟩ := 𝒹.mp                  hB_sdiff
          have hc_ne : c₁ ≠ c₂ := by
            intro hEq
            subst hEq
            rw [hA₀_eq] at hB_V
            exact hBA₀ (𝒬.mp                    hB_V)
          exact 𝓓.mp                                      (hV_meet c₁ c₂ hc_ne A₀ hA₀_V B hB_V)
        exact E19Part3.steiner_boundary_no_universal K hr hbd hKeq hsize hlin hA₀_K hmeet_all
      · -- Regime 3: r = 3, n = 15 forces K.card >= 28, contradicting E19Part3.n15_card_le_27
        subst hr3; subst hn15
        have hK_ge28 : 28 ≤ K.card := by omega
        have hK_le27 : K.card ≤ 27 := by
          refine E19Part3.n15_card_le_27 K hwit hsize hlin htri ?_
          intro T hT hTcard p₁ p₂ p₃ hp₁ hp₂ hp₃ h12 h13 h23 hne
          exact E19ThreeStarCutoff.greedy_three_star_bound (n := 15) (r := 3) (K := K)
            (by omega) hT hTcard hsize hlin htri hp₁ hp₂ hp₃ h12 h13 h23 hne
        omega


open Finset

private theorem critical {n : ℕ} (hn : 0 < n) (H : Finset (Finset (Fin n)))
    (bad : ¬ ∃ c : H → Fin n, ∀ A B : H, A ≠ B →
      (A.val ∩ B.val).Nonempty → c A ≠ c B) :
    ∃ K ⊆ H, K.Nonempty ∧
      (¬ ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B) ∧
      ∀ T ∈ K, n ≤ ((K.erase T).filter (fun A => (T ∩ A).Nonempty)).card := by
  classical
  let Good (J : Finset (Finset (Fin n))) : Prop :=
    ∃ c : J → Fin n, ∀ A B : J, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B
  let candidates := H.powerset.filter (fun J => ¬ Good J)
  have hm : H ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, bad⟩
  obtain ⟨K,hK,hmin⟩ := exists_min_image candidates 𝓧           ⟨H,hm⟩
  obtain ⟨hsub,hbad⟩ := mem_filter.mp hK
  have neK : K.Nonempty := by
    by_contra! empty
    subst K
    exact hbad ⟨fun A => False.elim (notMem_empty A.val A.property),
      fun A => False.elim (notMem_empty A.val A.property)⟩
  refine ⟨K,mem_powerset.mp hsub,neK,hbad,?_⟩
  intro T hT
  have smaller : Good (K.erase T) := by
    by_contra b
    have hm' : K.erase T ∈ candidates := mem_filter.mpr
      ⟨mem_powerset.mpr (Subset.trans (erase_subset T K) (mem_powerset.mp hsub)), b⟩
    exact (Nat.not_lt_of_ge (hmin _ hm')) (card_erase_lt_of_mem hT)
  obtain ⟨c,hc⟩ := smaller
  let f (A : Finset (Fin n)) : Fin n :=
    if h : A ∈ K.erase T then c ⟨A,h⟩ else ⟨0,hn⟩
  let N := (K.erase T).filter (fun A => (T ∩ A).Nonempty)
  by_contra! few
  have short : (N.image f).card < (univ : Finset (Fin n)).card := by
    simpa using (card_image_le.trans_lt few)
  obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card short
  have fresh (A : Finset (Fin n)) (hA : A ∈ K.erase T) (hi : (T ∩ A).Nonempty) :
      z ≠ f A := by
    intro eq
    exact hz (eq ▸ mem_image_of_mem f (mem_filter.mpr ⟨hA,hi⟩ : A ∈ N))
  apply hbad
  refine ⟨fun A => if A.val = T then z else f A.val, ?_⟩
  intro A B hne hi
  have ne : A.val ≠ B.val := fun h => hne (Subtype.ext h)
  by_cases ha : A.val = T
  · have hb : B.val ≠ T := fun h => ne (ha.trans h.symm)
    simpa only [if_pos ha,if_neg hb] using
      fresh B.val (mem_erase.mpr ⟨hb,B.property⟩) (ha ▸ hi)
  · have ma := mem_erase.mpr ⟨ha,A.property⟩
    by_cases hb : B.val = T
    · have hi' : (T ∩ A.val).Nonempty := by simpa only [← hb,inter_comm] using hi
      simpa only [if_neg ha,if_pos hb] using (fresh A.val ma hi').symm
    · have mb := mem_erase.mpr ⟨hb,B.property⟩
      simpa only [if_neg ha,if_neg hb,f,dif_pos ma,dif_pos mb] using
        hc ⟨A.val,ma⟩ ⟨B.val,mb⟩ (fun eq => ne (congrArg (fun X : K.erase T => X.val) eq)) hi

private theorem pairsFromColors {n t : ℕ} (K : Finset (Finset (Fin n)))
    (f : Finset (Fin n) → Fin n)
    (sep : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → f A = f B → Disjoint A B)
    (tri : ¬ ∃ S ⊆ K, S.card = 3 ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B)
    (ht : n + t ≤ K.card) :
    ∃ l v : Fin t → Finset (Fin n), (∀ i, l i ∈ K) ∧ (∀ i, v i ∈ K) ∧
      𝓆                  l ∧ 𝓆                  v ∧ (∀ i j, l i ≠ v j) ∧ ∀ i, Disjoint (l i) (v i) := by
  classical
  let F (z : Fin n) := K.filter fun A => f A = z
  have bound (z : Fin n) : (F z).card ≤ 2 := by
    by_contra! h
    obtain ⟨S,sub,card⟩ := exists_subset_card_eq (show 3 ≤ (F z).card by omega)
    refine tri ⟨S, sub.trans (filter_subset _ _), card, ?_⟩
    intro A ha B hb ne
    obtain ⟨ak, az⟩ := mem_filter.mp (sub ha)
    obtain ⟨bk, bz⟩ := mem_filter.mp (sub hb)
    exact sep A ak B bk ne (az.trans bz.symm)
  let D := univ.filter fun z => 1 < (F z).card
  have sum := card_eq_sum_card_fiberwise (s := K) (t := univ) (f := f) (fun _ _ => mem_univ _)
  have budget : K.card ≤ n + D.card := by
    calc
      K.card = ∑ z, (F z).card := sum
      _ ≤ ∑ z : Fin n, (1 + if 1 < (F z).card then 1 else 0) := by
        refine sum_le_sum fun z _ => ?_
        have hz := bound z
        split_ifs <;> omega
      _ = n + D.card := by simp [sum_add_distrib, D]
  let e : Fin t ↪ D := (Fin.castLEEmb (show t ≤ 𝓢            D by simp only [𝓉               ]; omega)).trans
    (𝔁                D).symm.toEmbedding
  have pick (i : Fin t) : ∃ A B, A ∈ K ∧ B ∈ K ∧ f A = (e i).val ∧ f B = (e i).val ∧ A ≠ B := by
    obtain ⟨A, ha, B, hb, ne⟩ := one_lt_card.mp (mem_filter.mp (e i).property).2
    obtain ⟨ak, az⟩ := mem_filter.mp ha
    obtain ⟨bk, bz⟩ := mem_filter.mp hb
    exact ⟨A, B, ak, bk, az, bz, ne⟩
  choose l v hl hv cl cv ne using pick
  have idx {i j : Fin t} (h : (e i).val = (e j).val) : i = j := e.injective (Subtype.ext h)
  refine ⟨l,v,hl,hv,fun i j h => idx ((cl i).symm.trans ((congrArg f h).trans (cl j))),
    fun i j h => idx ((cv i).symm.trans ((congrArg f h).trans (cv j))), ?_, ?_⟩
  · intro i j h
    obtain rfl := idx ((cl i).symm.trans ((congrArg f h).trans (cv j)))
    exact ne i h
  · exact fun i => sep _ (hl i) _ (hv i) (ne i) ((cl i).trans (cv i).symm)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro n r m d K hr hd size lin tri count _ maximal
  exfalso
  have hn : 0 < n := by
    obtain ⟨T, hT⟩ := card_pos.mp (show 0 < K.card by omega)
    have h₁ := size T hT
    have h₂ := card_le_univ T
    simp only [𝓈               ] at h₂
    omega
  have colors : ∃ c : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
    by_contra fail
    obtain ⟨J, sub, nonempty, bad, deg⟩ := critical hn K fail
    obtain ⟨T, hT, least⟩ := exists_min_image J 𝓧           nonempty
    have minsize := size T (sub hT)
    have noThree : ¬ ∃ S ⊆ J, S.card = 3 ∧ ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B := by
      rintro ⟨S, hS, rest⟩
      exact tri ⟨S, hS.trans sub, rest⟩
    obtain ⟨l,v,hl,hv,il,iv,apart,dis⟩ :=
      criticalMatching J (hr.trans minsize) ⟨T,hT,rfl⟩ least
        (fun A ha B hb => lin A (sub ha) B (sub hb)) deg noThree
    exact bad (E19PairColor.color_of_pairs J l v hl hv il iv apart dis (by omega))
  obtain ⟨c,hc⟩ := colors
  let f (A : Finset (Fin n)) := if h : A ∈ K then c ⟨A,h⟩ else ⟨0,hn⟩
  apply maximal (pairsFromColors K f ?_ tri (by omega))
  intro A ha B hb ne eq
  by_contra h
  have hne : (⟨A,ha⟩ : K) ≠ ⟨B,hb⟩ := fun e => ne (congrArg Subtype.val e)
  exact hc ⟨A,ha⟩ ⟨B,hb⟩ hne (not_disjoint_iff_nonempty_inter.mp h) (by simpa [f,ha,hb] using eq)
