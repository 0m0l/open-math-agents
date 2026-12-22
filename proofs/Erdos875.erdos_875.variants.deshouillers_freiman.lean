import FormalConjectures.ErdosProblems.«875»
import Mathlib
open Finset renaming mem_range → 𝒜,mem_image → 𝒝,range → 𝒞,powersetCard → 𝒠,mem_filter → 𝒡,image → 𝒢,filter → 𝒣,card_le_card → 𝒤,card_union_of_disjoint → 𝒧,mem_powersetCard → 𝒨,Ico → 𝒩,card_insert_of_notMem → 𝒪,mem_sdiff → 𝒬,sum_le_sum → 𝒭,card_range → 𝒯,sum_add_distrib → 𝒰,disjoint_left → 𝒱,card_image_of_injOn → 𝒲,exists_subset_card_eq → 𝒳,mem_of_mem_erase → 𝒴,card_image_of_injective → 𝒶,mem_Ico → 𝒷,sum_const → 𝒸,card_erase_of_mem → 𝒹,mem_insert → 𝒺,mem_union → 𝒻,card_pos → 𝒽,mem_coe → 𝒾,union_subset → 𝒿,sum_range_add → 𝓀,coe_subset → 𝓁,sum_union → 𝓃,mem_Icc → 𝓄,Icc → 𝓅,min'_le → 𝓆,card_union_le → 𝓇,max'_mem → 𝓈,mem_erase → 𝓉,filter_subset → 𝓌,sum_image → 𝓍,powersetCard_nonempty → 𝓎,mem_product → 𝓏,card_sdiff_add_card_eq_card → 𝓐,sum_congr → 𝓑,single_le_sum → 𝓒,sum_Ico_eq_sum_range → 𝓓,image_subset_image → 𝓖,mem_union_left → 𝓗,biUnion_subset → 𝓘,card_image_le → 𝓙,sum_insert → 𝓚,mem_union_right → 𝓛,mem_inter → 𝓜,sum_range_succ → 𝓠,min'_mem → 𝓡,eq_of_subset_of_card_le → 𝓣,card_le_card_of_injOn → 𝓩,mul_sum → 𝓬,le_max' → 𝓭,add_sum_erase → 𝓮,card_biUnion → 𝓰,sum_range_reflect → 𝓲,mem_image_of_mem → 𝓴,card_sdiff_add_card_inter → 𝓵,Ico_subset_Ico → 𝓷,sum_singleton → 𝓸,sum_erase_add → 𝓹,sdiff_subset → 𝓺,erase_subset → 𝓻,add_mem_add → 𝓼,range_orderEmbOfFin → 𝓽,sum_le_card_nsmul → 𝔀,orderEmbOfFin_mem → 𝔁,sum_empty → 𝔅,induction_on_max → 𝔆,sum_range_succ' → 𝔇,mem_insert_self → 𝔈,mem_singleton → 𝔎,card_filter_add_card_filter_not → 𝔏,card_product → 𝔐,sum_sdiff → 𝔘,card_le_mul_card_image → 𝔚,sum_pair → 𝔜,sum_le_sum_of_subset → 𝔞,card_sdiff_of_subset → 𝔟,sum_Ico_consecutive → 𝔡,sdiff_subset_sdiff → 𝔣,nonempty_range_iff → 𝔤,mem_insert_of_mem → 𝔦,card_nsmul_le_sum → 𝔧,exists_min_image → 𝔨,subset_insert → 𝔫,insert_erase → 𝔯,empty_subset → 𝔰,card_eq_zero → 𝔱,mem_biUnion → 𝔴,card_eq_one → 𝔵,range_zero → 𝔹,card_empty → 𝔺,card_pair → 𝔿,mem_add → 𝕄,mem_Ioc → 𝕅,Ioc → 𝕐,union_subset_union → 𝕠,union_assoc → 𝕡,sum_sub_distrib → 𝕢,sum_range_id_mul_two → 𝕣,sum_nat_mod → 𝕤,sum_lt_sum_of_nonempty → 𝕥,sum_filter → 𝕦,sum_Ico_eq_sub → 𝕧,sum_Icc_succ_top → 𝕨,subset_image_iff → 𝕩,singleton_subset_iff → 𝕪,singleton_inj → 𝕫,sdiff_inter_self_left → 𝕬,sdiff_eq_empty_iff_subset → 𝕭,range_eq_Ico → 𝕮,range_add_one → 𝕯,pred_card_le_card_erase → 𝕰,powersetCard_mono → 𝕱,powersetCard_eq_empty → 𝕲,orderEmbOfFin_zero → 𝕳,orderEmbOfFin_last → 𝕴,not_nonempty_iff_eq_empty → 𝕵,not_disjoint_iff → 𝕶,nonempty_iff_ne_empty → 𝕷,ne_of_mem_erase → 𝕸,mem_zero → 𝕹,mem_singleton_self → 𝕺,inter_subset_left → 𝕻,inter_comm → 𝕼,insert_subset_insert → 𝕽,image_insert → 𝕾,image_congr → 𝕿,gcd_eq_zero_iff → 𝖀,gcd_dvd → 𝖁,filter_congr → 𝖂,exists_max_image → 𝖃,dvd_sum → 𝖄,dvd_gcd → 𝖅,card_singleton → 𝖆,card_filter → 𝖇,card_eq_two → 𝖈,card_eq_sum_card_fiberwise → 𝖉,card_biUnion_le_card_mul → 𝖊,card_biUnion_le → 𝖋,card → 𝖌
open Function renaming Injective → 𝓱
open Int renaming toNat_of_nonneg → 𝓥,gcdB → 𝔉,card_Icc → 𝔙,emod_add_mul_ediv → 𝔳,natCast_nonneg → 𝕁,emod_lt_of_pos → 𝕂,natCast_dvd → 𝕌,emod_nonneg → 𝕍,gcdA → 𝕝
open Nat renaming mul_le_mul_left → 𝒥,mul_le_mul_right → 𝒦,zero_le → 𝒼,mul_le_mul → 𝓂,mul_comm → 𝓊,strong_induction_on → 𝓔,add_le_add_right → 𝓢,le_induction → 𝓦,exists_eq_add_of_le → 𝓧,sub_mod_eq_zero_of_mod_eq → 𝓨,card_Ico → 𝓪,dvd_of_mod_eq_zero → 𝓫,mul_add → 𝓯,mul_div_cancel' → 𝓳,card_Icc → 𝓶,succ_mul → 𝓾,mul_div_le → 𝓿,le_of_mul_le_mul_left → 𝔂,eq_of_mul_eq_mul_left → 𝔃,lt_trichotomy → 𝔄,le_mul_of_pos_right → 𝔊,mul_zero → 𝔋,lt_or_ge → 𝔌,le_mul_of_pos_left → 𝔍,lt_mul_div_succ → 𝔒,div_mul_le_self → 𝔓,le_of_dvd → 𝔔,modEq_iff_dvd' → 𝔕,eq_zero_or_pos → 𝔖,add_sub_cancel → 𝔗,lt_succ_self → 𝔝,div_add_mod → 𝔢,mul_lt_mul_of_pos_right → 𝔥,gcd_pos_of_pos_left → 𝔩,add_sub_cancel_left → 𝔪,mul_succ → 𝔬,cast_sub → 𝔭,mod_eq_zero_of_dvd → 𝔮,le_div_iff_mul_le → 𝔲,mul_pos → 𝔶,mul_one → 𝔷,div_le_div_right → 𝔸,pow_le_pow_left → 𝔾,cast_injective → 𝕀,gcd_dvd_right → 𝕃,le_of_not_lt → 𝕇,mul_mod_mod → 𝕈,le_add_left → 𝕉,div_le_self → 𝕊,add_le_add → 𝕎,mul_assoc → 𝕏,zero_mul → 𝕑,zero_add → 𝕒,sub_zero → 𝕓,sub_self → 𝕔,le_total → 𝕕,add_comm → 𝕖,sub_mul → 𝕗,one_mul → 𝕘,mod_mod → 𝕙,div_pos → 𝕚,mod_lt → 𝕛
open Real renaming sqrt → 𝔛,sq_sqrt → 𝖍,exists_int_int_abs_mul_sub_le → 𝖎
open Set renaming disjoint_left → 𝓋,InjOn → 𝔑,range → 𝕆


section
namespace OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1

open Finset Erdos875

def H1 : Prop :=
  ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ A : Finset ℕ, (A : Set ℕ) ⊆ Set.Icc 1 N →
    IsAdmissible (A : Set ℕ) → 4 * N ≤ A.card * (A.card + 3) →
    (∀ g : ℕ, 2 ≤ g → ∃ a ∈ A, ¬ g ∣ a) →
    ∀ d : ℕ, 2 ≤ d → ∃ a ∈ A, ∃ b ∈ A, a % d ≠ b % d

def H2 : Prop :=
  ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N → ∀ A : Finset ℕ, (A : Set ℕ) ⊆ Set.Icc 1 N →
    IsAdmissible (A : Set ℕ) →
    100 * N ≤ A.card * (25 * A.card + 51) → (A.card - 1) * (A.card + 1) ≤ 4 * N →
    (∀ d : ℕ, 2 ≤ d → ∃ a ∈ A, ∃ b ∈ A, a % d ≠ b % d) →
    ∀ a ∈ A, ∀ b ∈ A, 20 * (b - a) ≤ 21 * A.card

def H3 : Prop :=
  ∀ (B : Finset ℕ) (hB : B.Nonempty), 20 ≤ B.card →
    ∀ L M : ℕ,
    (∀ T ∈ B.powersetCard (B.card / 2), L ≤ ∑ x ∈ T, x ∧ ∑ x ∈ T, x ≤ M) →
    (∃ T ∈ B.powersetCard (B.card / 2), ∑ x ∈ T, x = L) →
    (∃ T ∈ B.powersetCard (B.card / 2), ∑ x ∈ T, x = M) →
    10 * ((B.max' hB - B.min' hB) - (B.card - 1)) ≤ B.card →
    2 * ((M - L + 1) - ((B.powersetCard (B.card / 2)).image (fun T => ∑ x ∈ T, x)).card) ≤
      (M - L) - (B.card / 2) * (B.card - B.card / 2) +
        ((B.max' hB - B.min' hB) - (B.card - 1))

lemma admissible_subset {A B : Finset ℕ} (hsub : B ⊆ A)
    (hadm : IsAdmissible (A : Set ℕ)) : IsAdmissible (B : Set ℕ) := by
  intro r hr s hs hrs
  refine 𝓋.mpr fun x hxr hxs => ?_
  obtain ⟨T₁, hT₁, hc₁, hs₁⟩ := hxr
  obtain ⟨T₂, hT₂, hc₂, hs₂⟩ := hxs
  exact 𝓋.mp (hadm hr hs hrs)
    ⟨T₁, hT₁.trans (𝓁.mpr hsub), hc₁, hs₁⟩
    ⟨T₂, hT₂.trans (𝓁.mpr hsub), hc₂, hs₂⟩

lemma exists_min_excess_subset {A : Finset ℕ} {N : ℕ}
    (hgt : 4 * N < A.card * (A.card + 2)) :
    ∃ B ⊆ A, 4 * N < B.card * (B.card + 2) ∧ (B.card - 1) * (B.card + 1) ≤ 4 * N := by
  induction hn : A.card using 𝓔 generalizing A with
  | h n ih =>
    subst hn
    by_cases hle : (A.card - 1) * (A.card + 1) ≤ 4 * N
    · exact ⟨A, Subset.rfl, hgt, hle⟩
    · have hne : A.Nonempty := by
        by_contra h
        rw [𝕵] at h
        simp [h] at hgt
      obtain ⟨a, ha⟩ := hne
      have hcard : (A.erase a).card = A.card - 1 := 𝒹 ha
      have hpos : 0 < A.card := 𝒽.mpr ⟨a, ha⟩
      have hlt : (A.erase a).card < A.card := by omega
      have hgt' : 4 * N < (A.erase a).card * ((A.erase a).card + 2) := by
        rw [hcard]
        have h1 : A.card - 1 + 2 = A.card + 1 := by omega
        rw [h1]
        omega
      obtain ⟨B, hBsub, hBgt, hBle⟩ := ih (A.erase a).card hlt hgt' rfl
      exact ⟨B, hBsub.trans (𝓻 a A), hBgt, hBle⟩

lemma card_rSums_ge (A : Finset ℕ) :
    ∀ r ≤ A.card, r * (A.card - r) + 1 ≤ ((A.powersetCard r).image (fun T => ∑ x ∈ T, x)).card := by
  induction A using 𝔆 with
  | empty =>
    intro r hr
    have hr0 : r = 0 := Nat.le_zero.mp hr
    subst hr0
    simp
  | insert a A hmax ih =>
    intro r hr
    have ha : a ∉ A := fun h => (hmax a h).false
    have hcard : (insert a A).card = A.card + 1 := 𝒪 ha
    rw [hcard] at hr ⊢
    by_cases hr0 : r = 0
    · subst hr0; simp
    by_cases hrmax : r = A.card + 1
    · subst hrmax
      have hne : ((insert a A).powersetCard (A.card + 1)).Nonempty :=
        𝓎.mpr (by rw [hcard])
      have hpos := 𝒽.mpr (hne.image (fun T => ∑ x ∈ T, x))
      simp only [𝕔, 𝔋, zero_add]
      exact hpos
    have hrA : r ≤ A.card := by omega
    set S := ((insert a A).powersetCard r).image (fun T => ∑ x ∈ T, x)
    set S0 := (A.powersetCard r).image (fun T => ∑ x ∈ T, x)
    have hS0_sub : S0 ⊆ S := by
      intro s hs
      obtain ⟨T, hT, rfl⟩ := 𝒝.mp hs
      rw [𝒨] at hT
      exact 𝒝.mpr ⟨T, 𝒨.mpr ⟨hT.1.trans (𝔫 a A), hT.2⟩, rfl⟩

    have hS0_ne : S0.Nonempty := (𝓎.mpr hrA).image _
    set m0 := S0.max' hS0_ne
    obtain ⟨T0, hT0_mem, hT0_sum⟩ := 𝒝.mp (𝓈 S0 hS0_ne)
    change ∑ x ∈ T0, x = m0 at hT0_sum
    rw [𝒨] at hT0_mem
    let E := T0.image (fun b => a + (m0 - b))
    have hE_card : E.card = r := by
      rw [𝒲]
      · exact hT0_mem.2
      · intro x hx y hy hxy
        dsimp only at hxy
        have hbx : x ≤ m0 := by
          rw [← hT0_sum]
          exact 𝓒 (f := fun z => z) (fun _ _ => 𝒼 _) hx
        have hby : y ≤ m0 := by
          rw [← hT0_sum]
          exact 𝓒 (f := fun z => z) (fun _ _ => 𝒼 _) hy
        omega
    have hE_sub : E ⊆ S := by
      intro s hs
      obtain ⟨b, hb, rfl⟩ := 𝒝.mp hs
      have hba : a ∉ T0.erase b := fun h => ha (hT0_mem.1 (𝒴 h))
      refine 𝒝.mpr ⟨insert a (T0.erase b), 𝒨.mpr ⟨?_, ?_⟩, ?_⟩
      · intro z hz
        rcases 𝒺.mp hz with rfl | hz'
        · exact 𝔈 _ _
        · exact 𝔦 (hT0_mem.1 (𝒴 hz'))
      · rw [𝒪 hba, 𝒹 hb, hT0_mem.2]
        omega
      · rw [𝓚 hba]
        have hsum := 𝓮 T0 (fun x => x) hb
        omega
    have hdisj : Disjoint S0 E := by
      refine 𝒱.mpr fun s hs0 hsE => ?_
      have hle : s ≤ m0 := 𝓭 S0 s hs0
      obtain ⟨b, hb, rfl⟩ := 𝒝.mp hsE
      have hbA : b ∈ A := hT0_mem.1 hb
      have hlt : b < a := hmax b hbA
      have hbm : b ≤ m0 := by
        rw [← hT0_sum]
        exact 𝓒 (f := fun z => z) (fun _ _ => 𝒼 _) hb
      omega
    have hstep : S0.card + E.card ≤ S.card := by
      rw [← 𝒧 hdisj]
      exact 𝒤 (𝒿 hS0_sub hE_sub)
    have hih : r * (A.card - r) + 1 ≤ S0.card := ih r hrA
    rw [hE_card] at hstep
    have hmul : r * (A.card + 1 - r) = r * (A.card - r) + r := by
      have : A.card + 1 - r = (A.card - r) + 1 := by omega
      rw [this, 𝓯, 𝔷]
    omega

lemma straus_packing_bound {A : Finset ℕ} {N : ℕ}
    (hsub : (A : Set ℕ) ⊆ Set.Icc 1 N) (hadm : IsAdmissible (A : Set ℕ))
    (t : ℕ) (ht : t ≤ A.card) :
    ∑ r ∈ 𝓅 1 t, (r * (A.card - r) + 1) ≤ t * N := by
  let S (r : ℕ) : Finset ℕ := (A.powersetCard r).image (fun T => ∑ x ∈ T, x)
  have hS_sub : ∀ r ∈ 𝓅 1 t, S r ⊆ 𝓅 1 (t * N) := by
    intro r hr s hs
    rw [𝓄] at hr
    obtain ⟨T, hT, rfl⟩ := 𝒝.mp hs
    rw [𝒨] at hT
    have hTne : T.Nonempty := 𝒽.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := hTne
    have h1 : 1 ≤ ∑ x ∈ T, x := by
      have hx1 : 1 ≤ x₀ := (hsub (hT.1 hx₀)).1
      exact le_trans hx1 (𝓒 (f := fun x => x) (fun _ _ => 𝒼 _) hx₀)
    have h2 : ∑ x ∈ T, x ≤ t * N := calc
      ∑ x ∈ T, x ≤ ∑ _x ∈ T, N := 𝒭 fun x hx => (hsub (hT.1 hx)).2
      _ = T.card * N := by simp
      _ = r * N := by rw [hT.2]
      _ ≤ t * N := 𝒦 N hr.2
    exact 𝓄.mpr ⟨h1, h2⟩
  have hdisj : (𝓅 1 t : Set ℕ).PairwiseDisjoint S := by
    intro r hr s hs hrs
    rw [𝒾, 𝓄] at hr hs
    refine 𝒱.mpr fun x hxr hxs => ?_
    obtain ⟨T₁, hT₁, rfl⟩ := 𝒝.mp hxr
    obtain ⟨T₂, hT₂, hsum⟩ := 𝒝.mp hxs
    rw [𝒨] at hT₁ hT₂
    have hdisj_set := hadm hr.1 hs.1 hrs
    exact 𝓋.mp hdisj_set
      ⟨T₁, 𝓁.mpr hT₁.1, hT₁.2, rfl⟩
      ⟨T₂, 𝓁.mpr hT₂.1, hT₂.2, hsum⟩
  have hcard_biUnion :
      ∑ r ∈ 𝓅 1 t, (S r).card ≤ t * N := by
    rw [← 𝓰 hdisj]
    calc ((𝓅 1 t).biUnion S).card
      _ ≤ (𝓅 1 (t * N)).card := 𝒤 (𝓘.mpr hS_sub)
      _ = t * N := by simp
  calc ∑ r ∈ 𝓅 1 t, (r * (A.card - r) + 1)
    _ ≤ ∑ r ∈ 𝓅 1 t, (S r).card := by
        apply 𝒭
        intro r hr
        rw [𝓄] at hr
        exact card_rSums_ge A r (hr.2.trans ht)
    _ ≤ t * N := hcard_biUnion

lemma sum_Icc_quadratic (k t : ℕ) (ht : t ≤ k) :
    6 * ∑ r ∈ 𝓅 1 t, (r * (k - r) + 1) =
      3 * k * t * (t + 1) - t * (t + 1) * (2 * t + 1) + 6 * t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have htk : t ≤ k := by omega
    rw [𝕨 (Nat.succ_pos t), 𝓯, ih htk]
    have hle1 : t * (t + 1) * (2 * t + 1) ≤ 3 * k * t * (t + 1) := by
      rcases t with _ | t
      · simp
      · calc (t + 1) * (t + 1 + 1) * (2 * (t + 1) + 1)
          _ ≤ (t + 1) * (t + 1 + 1) * (3 * k) := 𝒥 _ (by omega)
          _ = 3 * k * (t + 1) * (t + 1 + 1) := by ring
    have hle2 : (t + 1) * (t + 2) * (2 * (t + 1) + 1) ≤ 3 * k * (t + 1) * (t + 2) := by
      calc (t + 1) * (t + 2) * (2 * (t + 1) + 1)
        _ ≤ (t + 1) * (t + 2) * (3 * k) := 𝒥 _ (by omega)
        _ = 3 * k * (t + 1) * (t + 2) := by ring
    zify [hle1, hle2, ht, htk]
    ring

lemma straus_bound {A : Finset ℕ} {N : ℕ}
    (hsub : (A : Set ℕ) ⊆ Set.Icc 1 N) (hadm : IsAdmissible (A : Set ℕ)) :
    3 * A.card ^ 2 ≤ 16 * N + 27 := by
  set k := A.card
  by_cases hk : k < 4
  · nlinarith
  set t := 3 * k / 4
  have ht_le : t ≤ k := by omega
  have ht_ge : 3 * k ≤ 4 * t + 3 := by omega
  have ht_up : 4 * t ≤ 3 * k := by omega
  have hpack : ∑ r ∈ 𝓅 1 t, (r * (k - r) + 1) ≤ t * N :=
    straus_packing_bound hsub hadm t ht_le
  have hquad := sum_Icc_quadratic k t ht_le
  have hle : t * (t + 1) * (2 * t + 1) ≤ 3 * k * t * (t + 1) := by
    calc t * (t + 1) * (2 * t + 1)
      _ ≤ t * (t + 1) * (3 * k) := 𝒥 _ (by omega)
      _ = 3 * k * t * (t + 1) := by ring
  have h6 : 3 * k * t * (t + 1) - t * (t + 1) * (2 * t + 1) ≤ 6 * t * N := by
    have hmul : 6 * ∑ r ∈ 𝓅 1 t, (r * (k - r) + 1) ≤ 6 * t * N := by
      calc 6 * ∑ r ∈ 𝓅 1 t, (r * (k - r) + 1)
        _ ≤ 6 * (t * N) := 𝒥 6 hpack
        _ = 6 * t * N := by ring
    omega
  have hdiv : t * (3 * k * (t + 1) - (t + 1) * (2 * t + 1)) ≤ t * (6 * N) := by
    have hmul1 : t * (3 * k * (t + 1)) = 3 * k * t * (t + 1) := by ring
    have hmul2 : t * ((t + 1) * (2 * t + 1)) = t * (t + 1) * (2 * t + 1) := by ring
    have hmul3 : t * (6 * N) = 6 * t * N := by ring
    rw [Nat.mul_sub_left_distrib, hmul1, hmul2, hmul3]
    exact h6
  have ht_pos : 0 < t := by omega
  have hcancel : 3 * k * (t + 1) - (t + 1) * (2 * t + 1) ≤ 6 * N := 𝔂 hdiv ht_pos
  have hsub_le : (t + 1) * (2 * t + 1) ≤ 3 * k * (t + 1) := by
    calc (t + 1) * (2 * t + 1)
      _ ≤ (t + 1) * (3 * k) := 𝒥 _ (by omega)
      _ = 3 * k * (t + 1) := by ring
  have hlin : 3 * k * (t + 1) ≤ 6 * N + (t + 1) * (2 * t + 1) := by omega
  have hlin_z : 3 * (k : ℤ) * ((t : ℤ) + 1) ≤ 6 * (N : ℤ) + ((t : ℤ) + 1) * (2 * (t : ℤ) + 1) := by
    exact_mod_cast hlin
  have hprod : (0 : ℤ) ≤ (3 * (k : ℤ) - 4 * (t : ℤ)) * (4 * (t : ℤ) + 3 - 3 * (k : ℤ)) :=
    mul_nonneg (by omega) (by omega)
  have h9 : (9 : ℤ) * (k : ℤ) ^ 2 ≤ 48 * (N : ℤ) + 8 := by nlinarith
  have h9_nat : 9 * k ^ 2 ≤ 48 * N + 8 := by exact_mod_cast h9
  omega

lemma gcd_one_of_admissible {A : Finset ℕ} {N : ℕ} (hN : 400 ≤ N)
    (hsub : (A : Set ℕ) ⊆ Set.Icc 1 N) (hadm : IsAdmissible (A : Set ℕ))
    (hgt : 4 * N < A.card * (A.card + 2)) :
    ∀ g : ℕ, 2 ≤ g → ∃ a ∈ A, ¬ g ∣ a := by
  intro g hg
  by_contra hdiv
  push Not at hdiv
  have hg_pos : 0 < g := by omega
  let A' := A.image (· / g)
  have hcard : A'.card = A.card := by
    rw [𝒲]
    intro x hx y hy hxy
    dsimp only at hxy
    rw [← 𝓳 (hdiv x hx), ← 𝓳 (hdiv y hy), hxy]
  have hsub' : (A' : Set ℕ) ⊆ Set.Icc 1 (N / g) := by
    intro y hy
    rw [𝒾] at hy
    obtain ⟨x, hx, rfl⟩ := 𝒝.mp hy
    have hxIcc := hsub hx
    have hxd := hdiv x hx
    exact ⟨𝕚 (𝔔 hxIcc.1 hxd) hg_pos, 𝔸 hxIcc.2⟩
  have hadm' : IsAdmissible (A' : Set ℕ) := by
    intro r hr s hs hrs
    refine 𝓋.mpr fun z hzr hzs => ?_
    obtain ⟨T₁, hT₁, hc₁, hs₁⟩ := hzr
    obtain ⟨T₂, hT₂, hc₂, hs₂⟩ := hzs
    let U₁ := T₁.image (g * ·)
    let U₂ := T₂.image (g * ·)
    have hUsub : ∀ T : Finset ℕ, (T : Set ℕ) ⊆ (A' : Set ℕ) → (T.image (g * ·) : Set ℕ) ⊆ (A : Set ℕ) := by
      intro T hT u hu
      rw [𝒾] at hu ⊢
      obtain ⟨y, hy, rfl⟩ := 𝒝.mp hu
      have hyA' : y ∈ A' := hT hy
      obtain ⟨x, hx, rfl⟩ := 𝒝.mp hyA'
      rw [𝓳 (hdiv x hx)]
      exact hx
    have hUcard : ∀ T : Finset ℕ, (T.image (g * ·)).card = T.card := fun T => 𝒶 T (fun x y h => 𝔃 hg_pos h)
    have hUsum : ∀ T : Finset ℕ, ∑ u ∈ T.image (g * ·), u = g * ∑ y ∈ T, y := fun T => by
      rw [𝓍 (fun x _ y _ h => 𝔃 hg_pos h), 𝓬]
    have hdisj := hadm hr hs hrs
    exact 𝓋.mp hdisj
      ⟨U₁, hUsub T₁ hT₁, by rw [hUcard, hc₁], by rw [hUsum, hs₁]⟩
      ⟨U₂, hUsub T₂ hT₂, by rw [hUcard, hc₂], by rw [hUsum, hs₂]⟩
  have hstraus := straus_bound hsub' hadm'
  rw [hcard] at hstraus
  have hNg : N / g ≤ N / 2 := Nat.div_le_div_left hg (by decide)
  have hN2 : 2 * (N / 2) ≤ N := 𝓿 N 2
  have hk_big : 200 ≤ A.card := by nlinarith
  nlinarith

theorem main : H1 → H2 → H3 → type_of% @Erdos875.erdos_875.variants.deshouillers_freiman := by
  intro h1 h2 h3
  obtain ⟨N₁, hN₁⟩ := h1
  obtain ⟨N₂, hN₂⟩ := h2
  refine ⟨max (max N₁ N₂) 2500, fun N hN A hAsub hAadm => ?_⟩
  have hN_N1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_N2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_2500 : 2500 ≤ N := le_trans (le_max_right _ _) hN
  by_contra hnot
  push Not at hnot
  have hgt_nat : 4 * N < A.card * (A.card + 2) := by
    have hsq : (2 * 𝔛 ((N : ℝ) + 1 / 4)) ^ 2 < ((A.card : ℝ) + 1) ^ 2 := by
      have hpos : 0 ≤ 2 * 𝔛 ((N : ℝ) + 1 / 4) := by positivity
      nlinarith only [hnot, hpos]
    have hrt : (2 * 𝔛 ((N : ℝ) + 1 / 4)) ^ 2 = 4 * (N : ℝ) + 1 := by
      have hnn : (0 : ℝ) ≤ (N : ℝ) + 1 / 4 := by positivity
      calc (2 * 𝔛 ((N         : ℝ) + 1 / 4)) ^ 2
        _ = 4 * (𝔛 ((N         : ℝ) + 1 / 4)) ^ 2 := by ring
        _ = 4 * ((N : ℝ) + 1 / 4) := by rw [𝖍 hnn]
        _ = 4 * (N : ℝ) + 1 := by ring
    have hreal : (4 * N : ℝ) < (A.card * (A.card + 2) : ℝ) := by
      nlinarith only [hsq, hrt]
    exact_mod_cast hreal
  obtain ⟨A', hA'sub, hA'gt, hA'le⟩ := exists_min_excess_subset hgt_nat
  have hA'Icc : (A' : Set ℕ) ⊆ Set.Icc 1 N := (𝓁.mpr hA'sub).trans hAsub
  have hA'adm : IsAdmissible (A' : Set ℕ) := admissible_subset hA'sub hAadm
  have hgcd : ∀ g : ℕ, 2 ≤ g → ∃ a ∈ A', ¬ g ∣ a :=
    gcd_one_of_admissible (by omega) hA'Icc hA'adm hA'gt
  have hA'gt3 : 4 * N ≤ A'.card * (A'.card + 3) := by
    have hmul : A'.card * (A'.card + 2) ≤ A'.card * (A'.card + 3) := 𝒥 A'.card (by omega)
    omega
  have hA'gt100 : 100 * N ≤ A'.card * (25 * A'.card + 51) := by
    have heq : A'.card * (25 * A'.card + 51) = 25 * (A'.card * (A'.card + 2)) + A'.card := by ring
    omega
  have hprim : ∀ d : ℕ, 2 ≤ d → ∃ a ∈ A', ∃ b ∈ A', a % d ≠ b % d :=
    hN₁ N hN_N1 A' hA'Icc hA'adm hA'gt3 hgcd
  have hdiam : ∀ a ∈ A', ∀ b ∈ A', 20 * (b - a) ≤ 21 * A'.card :=
    hN₂ N hN_N2 A' hA'Icc hA'adm hA'gt100 hA'le hprim
  have hk_ge : 99 ≤ A'.card := by
    by_contra hlt
    have hle : A'.card * (A'.card + 2) ≤ 98 * 100 := 𝓂 (by omega) (by omega)
    omega
  have hA'ne : A'.Nonempty := 𝒽.mp (by omega)
  let a₁ := A'.min' hA'ne
  have ha₁_mem : a₁ ∈ A' := 𝓡 A' hA'ne
  let B := A'.erase a₁
  have hB_card : B.card = A'.card - 1 := 𝒹 ha₁_mem
  have hm_ge : 98 ≤ B.card := by omega
  have hB_ne : B.Nonempty := 𝒽.mp (by omega)
  set m := B.card
  set r := m / 2
  set g := (B.max' hB_ne - B.min' hB_ne) - (m - 1)
  have hB_sub : B ⊆ A' := 𝓻 a₁ A'
  have hg_bound : 10 * g ≤ m := by
    have hd := hdiam (B.min' hB_ne) (hB_sub (𝓡 B hB_ne))
      (B.max' hB_ne) (hB_sub (𝓈 B hB_ne))
    have hm1 : m + 1 = A'.card := by omega
    have hgap_le : B.max' hB_ne - B.min' hB_ne ≥ m - 1 := by
      have hsub_icc : B ⊆ 𝓅 (B.min' hB_ne) (B.max' hB_ne) := fun x hx =>
        𝓄.mpr ⟨𝓆 B x hx, 𝓭 B x hx⟩
      have hc := 𝒤 hsub_icc
      rw [𝓶] at hc
      have hminle : B.min' hB_ne ≤ B.max' hB_ne := 𝓆 B _ (𝓈 B hB_ne)
      omega
    omega
  
  let S := (B.powersetCard r).image (fun T => ∑ x ∈ T, x)
  have hr_le : r ≤ m := 𝕊 m 2
  have hS_ne : S.Nonempty := (𝓎.mpr hr_le).image _
  let L := S.min' hS_ne
  let M := S.max' hS_ne
  have hLM_bounds : ∀ T ∈ B.powersetCard r, L ≤ ∑ x ∈ T, x ∧ ∑ x ∈ T, x ≤ M := by
    intro T hT
    have hmem : ∑ x ∈ T, x ∈ S := 𝒝.mpr ⟨T, hT, rfl⟩
    exact ⟨𝓆 S _ hmem, 𝓭 S _ hmem⟩
  have hL_ex : ∃ T ∈ B.powersetCard r, ∑ x ∈ T, x = L :=
    𝒝.mp (𝓡 S hS_ne)
  have hM_ex : ∃ T ∈ B.powersetCard r, ∑ x ∈ T, x = M :=
    𝒝.mp (𝓈 S hS_ne)
  have hholes : 2 * ((M - L + 1) - S.card) ≤ (M - L) - r * (m - r) + g :=
    h3 B hB_ne (by omega) L M hLM_bounds hL_ex hM_ex hg_bound
  
  have hS_lb : r * (m - r) + 1 ≤ S.card := card_rSums_ge B r hr_le
  have hS_sub_icc : S ⊆ 𝓅 L M := fun s hs =>
    𝓄.mpr ⟨𝓆 S s hs, 𝓭 S s hs⟩
  have hS_ub : S.card ≤ M - L + 1 := by
    have := 𝒤 hS_sub_icc
    rw [𝓶] at this
    have hLleM : L ≤ M := 𝓆 S M (𝓈 S hS_ne)
    omega
  have hspan_lb : r * (m - r) ≤ M - L := by omega
  
  have ha₁_lt : a₁ < B.min' hB_ne := by
    have hmemB : B.min' hB_ne ∈ B := 𝓡 B hB_ne
    have hne : B.min' hB_ne ≠ a₁ := (𝓉.mp hmemB).1
    have hle : a₁ ≤ B.min' hB_ne := 𝓆 A' _ (hB_sub hmemB)
    omega
  have hBmax_le : B.max' hB_ne ≤ N := (hA'Icc (hB_sub (𝓈 B hB_ne))).2
  have hgap_ge : m - 1 ≤ B.max' hB_ne - B.min' hB_ne := by
    have hsub_icc : B ⊆ 𝓅 (B.min' hB_ne) (B.max' hB_ne) := fun x hx =>
      𝓄.mpr ⟨𝓆 B x hx, 𝓭 B x hx⟩
    have hc := 𝒤 hsub_icc
    rw [𝓶] at hc
    have hminle : B.min' hB_ne ≤ B.max' hB_ne := 𝓆 B _ (𝓈 B hB_ne)
    omega
  have ha1_m_g : a₁ + m + g ≤ N := by
    have hminle : B.min' hB_ne ≤ B.max' hB_ne := 𝓆 B _ (𝓈 B hB_ne)
    omega
  have hN_le : N ≤ r * (m - r) + m := by
    have hm1 : A'.card = m + 1 := by omega
    rw [hm1] at hA'gt
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · have hr_eq : r = t := by omega
      have hmr_eq : m - r = t := by omega
      rw [hmr_eq, hr_eq]
      have heq : (m + 1) * (m + 1 + 2) = 4 * (t * t + m) + 3 := by rw [ht]; ring
      omega
    · have hr_eq : r = t := by omega
      have hmr_eq : m - r = t + 1 := by omega
      rw [hmr_eq, hr_eq]
      have heq : (m + 1) * (m + 1 + 2) = 4 * (t * (t + 1) + m) + 4 := by rw [ht]; ring
      omega
  have ha1_g_le : a₁ + g ≤ r * (m - r) := by omega
  
  have hcard_sum : M + a₁ - L + 1 < S.card + (S.image (· + a₁)).card := by
    have hinj : (S.image (· + a₁)).card = S.card := 𝒶 S (fun x y h => by omega)
    have hLleM : L ≤ M := 𝓆 S M (𝓈 S hS_ne)
    rw [hinj]
    omega
  have hS_big : S ⊆ 𝓅 L (M + a₁) := fun s hs => by
    have h := 𝓄.mp (hS_sub_icc hs)
    exact 𝓄.mpr ⟨h.1, by omega⟩
  have hSa_big : S.image (· + a₁) ⊆ 𝓅 L (M + a₁) := fun s hs => by
    obtain ⟨x, hx, rfl⟩ := 𝒝.mp hs
    have h := 𝓄.mp (hS_sub_icc hx)
    exact 𝓄.mpr ⟨by omega, by omega⟩
  have hnot_disj : ¬ Disjoint S (S.image (· + a₁)) := by
    intro hdisj
    have hu := 𝒤 (𝒿 hS_big hSa_big)
    rw [𝒧 hdisj, 𝓶] at hu
    have hLleM : L ≤ M := 𝓆 S M (𝓈 S hS_ne)
    omega
  rw [𝕶] at hnot_disj
  obtain ⟨y, hyS, hySa⟩ := hnot_disj
  obtain ⟨x, hxS, rfl⟩ := 𝒝.mp hySa
  obtain ⟨T₁, hT₁, hsum₁⟩ := 𝒝.mp hxS
  obtain ⟨T₂, hT₂, hsum₂⟩ := 𝒝.mp hyS
  rw [𝒨] at hT₁ hT₂
  have ha₁_not_T₁ : a₁ ∉ T₁ := fun h => (𝓉.mp (hT₁.1 h)).1 rfl
  have hr_pos : 1 ≤ r := by omega
  have hdisj_adm := hA'adm hr_pos (show 1 ≤ r + 1 by omega) (show r ≠ r + 1 by omega)
  exact 𝓋.mp hdisj_adm
    ⟨T₂, 𝓁.mpr (hT₂.1.trans hB_sub), hT₂.2, hsum₂⟩
    ⟨insert a₁ T₁,
      fun z hz => by
        rw [𝒾] at hz ⊢
        rcases 𝒺.mp hz with rfl | hz'
        · exact ha₁_mem
        · exact hB_sub (hT₁.1 hz'),
      by rw [𝒪 ha₁_not_T₁, hT₁.2],
      by rw [𝓚 ha₁_not_T₁, hsum₁, 𝕖]⟩

end OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1
end

section
namespace OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1

open Finset

def H1 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, (A : Set ℕ) ⊆ Set.Icc 1 N →
    Erdos875.IsAdmissible (A : Set ℕ) → 4 * N ≤ A.card * (A.card + 3) →
    ∃ q u r : ℕ, 1 ≤ q ∧ 100 * u ≤ A.card ∧ 32 * r ≤ u ∧
      (∀ a ∈ A, ∀ b ∈ A, a % q = b % q) ∧
      ∃ x ∈ A, ∃ y ∈ A, (A.filter (· < x)).card = u ∧ (A.filter (y < ·)).card = u ∧
        y ≤ x + q * (A.card - 2 * u - 1 + r)

def H2 : Prop :=
  ∀ (n s g : ℕ) (b : ℕ → ℕ), (∀ i, i + 1 < n → b i < b (i + 1)) →
    b (n - 1) = b 0 + (n - 1) + g → g + 1 ≤ s → s + g + 1 ≤ n →
    ∀ v : ℕ, ∑ i ∈ 𝒞 s, b i + 2 * (g + 1) ^ 2 ≤ v →
      v + 2 * (g + 1) ^ 2 ≤ ∑ i ∈ 𝒩 (n - s) n, b i →
      ∃ I : Finset ℕ, I ⊆ 𝒞 n ∧ I.card = s ∧ ∑ i ∈ I, b i = v

lemma grow {n : ℕ} {b : ℕ → ℕ} (hb : ∀ i, i + 1 < n → b i < b (i + 1)) :
    ∀ i j, i ≤ j → j < n → b i + (j - i) ≤ b j := by
  intro i j hij
  induction j, hij using 𝓦 with
  | base => intro _; simp
  | succ j hij ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hb j hj
    omega

lemma width {t s : ℕ} {b : ℕ → ℕ} (hb : ∀ i, i + 1 < t → b i < b (i + 1)) (hs : s ≤ t) :
    ∑ i ∈ 𝒞 s, b i + s * (t - s) ≤ ∑ i ∈ 𝒩 (t - s) t, b i := by
  rw [𝓓, show t - (t - s) = s by omega]
  have h : ∑ i ∈ 𝒞 s, (b i + (t - s)) ≤ ∑ i ∈ 𝒞 s, b (t - s + i) := 𝒭 fun i hi => by
      have hi' := 𝒜.mp hi
      have := grow hb i (t - s + i) (by omega) (by omega)
      omega
  rw [𝒰, 𝒸, 𝒯, smul_eq_mul] at h
  exact h

lemma sep_step (pO qO mP MP mQ MQ lam : ℕ) (hP : mP + 2 * lam ≤ MP) (hQ : mQ + 2 * lam ≤ MQ)
    (hne : ∀ v w, mP + lam ≤ v → v + lam ≤ MP → mQ + lam ≤ w → w + lam ≤ MQ →
      pO + v ≠ qO + w)
    (hfail : qO + mQ + 2 * lam ≤ pO + MP) : qO + MQ < pO + mP + 2 * lam := by
  by_contra h
  by_cases hc : pO + mP ≤ qO + mQ
  · exact hne (qO + mQ + lam - pO) (mQ + lam) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  · exact hne (mP + lam) (pO + mP + lam - qO) (by omega) (by omega) (by omega) (by omega)
      (by omega)

lemma shift_sum {t u : ℕ} {α : ℕ → ℕ} (hmono : ∀ i, i < t → α u ≤ α (u + i))
    {I : Finset ℕ} (hI : I ⊆ range t) :
    ∑ x ∈ I.image (fun i => u + i), α x = ∑ i ∈ I, (α (u + i) - α u) + I.card * α u := by
  rw [𝓍 (fun x _ y _ h => by simpa using h)]
  have : ∑ i ∈ I, α (u + i) = ∑ i ∈ I, ((α (u + i) - α u) + α u) := 𝓑 rfl fun i hi => by
      have := hmono i (𝒜.mp (hI hi))
      omega
  rw [this, 𝒰, 𝒸, smul_eq_mul]

lemma alg1 (σ θ u1 q N a g R : ℕ) (hθ : θ ≤ 1) (hR : 2 * R + q = q * q)
    (h : σ * (σ + q + θ) + a + u1 * (2 * σ + q + θ + u1 + g) + q * (σ + θ + u1 + 1) + R <
      N + 2 * (2 * (g + 1) ^ 2))
    (hg : g = 0 ∨ 31 * g ≤ u1) :
    (2 * σ + q + θ + 2 * u1 + 2) * (2 * σ + q + θ + 2 * u1 + 2) +
        2 * (2 * σ + q + θ + 2 * u1 + 2) * q + 4 * a <
      4 * N + 17 + q * q + 2 * q + 4 * (2 * σ + q + θ + 2 * u1 + 1) := by
  have hl : 16 * (g + 1) ^ 2 ≤ 4 * (u1 * g) + 16 := by
    rcases hg with rfl | hg
    · simp
    · have h1 : 31 * (g * g) ≤ u1 * g := by nlinarith
      have h2 : g ≤ g * g := Nat.le_mul_self g
      nlinarith
  have hθ2 : θ * θ ≤ 1 := by
    have : θ = 0 ∨ θ = 1 := by omega
    rcases this with rfl | rfl <;> simp
  nlinarith

lemma alg0 (σ θ q N R : ℕ) (hθ : θ ≤ 1) (hR : 2 * R + q = q * q)
    (h : σ * (σ + q + θ) + q * (σ + θ) + R < N + 4) :
    (2 * σ + q + θ) * (2 * σ + q + θ) + 2 * (2 * σ + q + θ) * q < 4 * N + 17 + q * q + 2 * q := by
  have hθ2 : θ * θ ≤ 1 := by
    have : θ = 0 ∨ θ = 1 := by omega
    rcases this with rfl | rfl <;> simp
  nlinarith

lemma sum_id (q : ℕ) : 2 * ∑ l ∈ range q, (q - 1 - l) + q = q * q := by
  have h1 := 𝓲 (fun l => l) q
  have h2 := 𝕣 q
  rw [h1]
  rcases q with _ | q
  · simp
  · have : (q + 1) * (q + 1 - 1) = q * q + q := by simp; ring
    rw [this] at h2
    nlinarith

lemma claim (hFill : H2) {k q u g c N : ℕ} {α : ℕ → ℕ}
    (hα : ∀ i, i + 1 < k → α i < α (i + 1))
    (hN : c + q * α (k - 1) ≤ N) (hq : 1 ≤ q)
    (hadm : ∀ I J : Finset ℕ, I ⊆ range k → J ⊆ range k → 1 ≤ I.card →
      J.card = I.card + q → ∑ i ∈ I, α i ≠ ∑ i ∈ J, α i + c)
    (hg : α (k - 1 - u) = α u + (k - 2 * u - 1) + g) (hu : 100 * u ≤ k) (hgu : 32 * g ≤ u)
    (h4N : 4 * N ≤ k * (k + 3)) (hk : 2000 ≤ k) (hq4 : 4 * q ≤ k + 8) :
    ∀ i, i ≤ u →
      (((k - 2 * u - q) / 2) * α u + ∑ l ∈ range i, α (k - 1 - l)) +
          ∑ x ∈ 𝒩 (k - 2 * u - (k - 2 * u - q) / 2) (k - 2 * u), (α (u + x) - α u) <
        ((((k - 2 * u - q) / 2) + q) * α u + ∑ l ∈ range i, α l + c) +
          ∑ x ∈ range ((k - 2 * u - q) / 2 + q), (α (u + x) - α u) + 2 * (2 * (g + 1) ^ 2) := by
  have hgrow := grow hα
  set t := k - 2 * u with ht
  set σ := (t - q) / 2 with hσ
  have hmono : ∀ i, i < t → α u ≤ α (u + i) := fun i hi => by
    have := hgrow u (u + i) (by omega) (by omega)
    omega
  have hb' : ∀ i, i + 1 < t → α (u + i) - α u < α (u + (i + 1)) - α u := fun i hi => by
    have h1 := hmono i (by omega)
    have h2 := hα (u + i) (by omega)
    rw [show u + (i + 1) = u + i + 1 by ring]
    omega
  have hlast : α (u + (t - 1)) - α u = (α (u + 0) - α u) + (t - 1) + g := by
    rw [show u + (t - 1) = k - 1 - u by omega, hg]
    change α u + (t - 1) + g - α u = (α u - α u) + (t - 1) + g
    omega
  have h2σ : 2 * σ + q ≤ t := by omega
  have h2σ' : t ≤ 2 * σ + q + 1 := by omega
  have h25 : 9 * k ≤ 25 * σ := by omega
  have hg1 : 1000 * (g + 1) ≤ k := by omega
  have hkk : 2000 * k ≤ k * k := 𝒦 k hk
  have hσσ : 32 * (g + 1) ^ 2 + 4 * N ≤ 8 * (σ * σ) := by nlinarith
  have hgσ : 2 * (g + 1) ≤ σ := by omega
  have hlam : 4 * (g + 1) ^ 2 ≤ σ * σ := by nlinarith
  have hW1 : σ * σ ≤ σ * (t - σ) := 𝒥 σ (by omega)
  have hW2 : σ * σ ≤ (σ + q) * (t - (σ + q)) := 𝓂 (by omega) (by omega)
  have fP := hFill t σ g (fun i => α (u + i) - α u) hb' hlast (by omega) (by omega)
  have fQ := hFill t (σ + q) g (fun i => α (u + i) - α u) hb' hlast (by omega) (by omega)
  have wP := width (b := fun i => α (u + i) - α u) hb' (show σ ≤ t by omega)
  have wQ := width (b := fun i => α (u + i) - α u) hb' (show σ + q ≤ t by omega)
  have hMM : ∑ x ∈ 𝒩 (t - σ) t, (α (u + x) - α u) ≤
      ∑ x ∈ 𝒩 (t - (σ + q)) t, (α (u + x) - α u) := 𝔞 (fun x hx => by
      have := 𝒷.mp hx
      exact 𝒷.mpr ⟨by omega, this.2⟩)
  
  have hne : ∀ i, i ≤ u → ∀ v w,
      ∑ x ∈ range σ, (α (u + x) - α u) + 2 * (g + 1) ^ 2 ≤ v →
      v + 2 * (g + 1) ^ 2 ≤ ∑ x ∈ 𝒩 (t - σ) t, (α (u + x) - α u) →
      ∑ x ∈ range (σ + q), (α (u + x) - α u) + 2 * (g + 1) ^ 2 ≤ w →
      w + 2 * (g + 1) ^ 2 ≤ ∑ x ∈ 𝒩 (t - (σ + q)) t, (α (u + x) - α u) →
      (σ * α u + ∑ l ∈ range i, α (k - 1 - l)) + v ≠
        ((σ + q) * α u + ∑ l ∈ range i, α l + c) + w := by
    intro i hi v w hv1 hv2 hw1 hw2 heq
    obtain ⟨I, hI, hIc, hIs⟩ := fP v hv1 hv2
    obtain ⟨J, hJ, hJc, hJs⟩ := fQ w hw1 hw2
    have hinjT : ∀ x ∈ range i, ∀ y ∈ range i, k - 1 - x = k - 1 - y → x = y := by
      intro x hx y hy hxy
      have := 𝒜.mp hx
      have := 𝒜.mp hy
      omega
    have hdP : Disjoint (I.image (fun x => u + x)) ((range i).image (fun l => k - 1 - l)) := by
      refine 𝒱.mpr fun z hz hz2 => ?_
      obtain ⟨x, hx, rfl⟩ := 𝒝.mp hz
      obtain ⟨l, hl, hl2⟩ := 𝒝.mp hz2
      have := 𝒜.mp (hI hx)
      have := 𝒜.mp hl
      omega
    have hdQ : Disjoint (J.image (fun x => u + x)) (range i) := by
      refine 𝒱.mpr fun z hz hz2 => ?_
      obtain ⟨x, hx, rfl⟩ := 𝒝.mp hz
      have := 𝒜.mp hz2
      omega
    have hcI : (I.image (fun x => u + x)).card = σ := by
      rw [𝒶 _ (fun x y h => by simpa using h), hIc]
    have hcJ : (J.image (fun x => u + x)).card = σ + q := by
      rw [𝒶 _ (fun x y h => by simpa using h), hJc]
    have hsubP : I.image (fun x => u + x) ∪ (range i).image (fun l => k - 1 - l) ⊆ range k := by
      intro z hz
      rcases 𝒻.mp hz with hz | hz
      · obtain ⟨x, hx, rfl⟩ := 𝒝.mp hz
        have := 𝒜.mp (hI hx)
        exact 𝒜.mpr (by omega)
      · obtain ⟨l, hl, rfl⟩ := 𝒝.mp hz
        exact 𝒜.mpr (by omega)
    have hsubQ : J.image (fun x => u + x) ∪ range i ⊆ range k := by
      intro z hz
      rcases 𝒻.mp hz with hz | hz
      · obtain ⟨x, hx, rfl⟩ := 𝒝.mp hz
        have := 𝒜.mp (hJ hx)
        exact 𝒜.mpr (by omega)
      · have := 𝒜.mp hz
        exact 𝒜.mpr (by omega)
    have hcP : (I.image (fun x => u + x) ∪ (range i).image (fun l => k - 1 - l)).card = σ + i := by
      rw [𝒧 hdP, hcI, 𝒲 hinjT, 𝒯]
    have hcQ : (J.image (fun x => u + x) ∪ range i).card = σ + q + i := by
      rw [𝒧 hdQ, hcJ, 𝒯]
    have hsP : ∑ z ∈ I.image (fun x => u + x) ∪ (range i).image (fun l => k - 1 - l), α z =
        (v + σ * α u) + ∑ l ∈ range i, α (k - 1 - l) := by
      rw [𝓃 hdP, shift_sum hmono hI, hIs, hIc, 𝓍 hinjT]
    have hsQ : ∑ z ∈ J.image (fun x => u + x) ∪ range i, α z =
        (w + (σ + q) * α u) + ∑ l ∈ range i, α l := by
      rw [𝓃 hdQ, shift_sum hmono hJ, hJs, hJc]
    have := hadm _ _ hsubP hsubQ (by rw [hcP]; omega) (by rw [hcP, hcQ]; omega)
    rw [hsP, hsQ] at this
    omega
  intro i
  induction i with
  | zero =>
    intro _
    by_contra hcon
    have := sep_step _ _ _ _ _ _ (2 * (g + 1) ^ 2) (by omega) (by omega)
      (hne 0 (𝒼 _)) (by omega)
    have hmul : σ * α u ≤ (σ + q) * α u := 𝒦 _ (by omega)
    simp only [𝔹, 𝔅] at this hcon
    omega
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    by_contra hcon
    have := sep_step _ _ _ _ _ _ (2 * (g + 1) ^ 2) (by omega) (by omega)
      (hne (i + 1) hi) (by omega)
    rw [𝓠, 𝓠] at this
    have h1 := hgrow (k - 1 - i) (k - 1) (by omega) (by omega)
    have h2 : α (k - 1) ≤ N := by
      have : α (k - 1) ≤ q * α (k - 1) := 𝔍 _ (by omega)
      omega
    omega

lemma pipe (hFill : H2) {k q u g c N : ℕ} {α : ℕ → ℕ}
    (hα : ∀ i, i + 1 < k → α i < α (i + 1)) (hα0 : α 0 = 0)
    (hN : c + q * α (k - 1) ≤ N) (hq : 1 ≤ q)
    (hadm : ∀ I J : Finset ℕ, I ⊆ range k → J ⊆ range k → 1 ≤ I.card →
      J.card = I.card + q → ∑ i ∈ I, α i ≠ ∑ i ∈ J, α i + c)
    (hg : α (k - 1 - u) = α u + (k - 2 * u - 1) + g) (hu : 100 * u ≤ k) (hgu : 32 * g ≤ u)
    (h4N : 4 * N ≤ k * (k + 3)) (hk : 2000 ≤ k) :
    k * k + 2 * k * q + 4 * α (k - 1) < 4 * N + 17 + q * q + 2 * q + 4 * (k - 1) := by
  have hgrow := grow hα
  have hk1 : k - 1 ≤ α (k - 1) := by
    have := hgrow 0 (k - 1) (𝒼 _) (by omega)
    omega
  have hq4 : 4 * q ≤ k + 8 := by
    have h1 : q * (k - 1) ≤ N := (𝒥 q hk1).trans (by omega)
    by_contra hc
    have h2 : k + 9 ≤ 4 * q := by omega
    have h3 : (k + 9) * (k - 1) ≤ 4 * q * (k - 1) := 𝒦 _ h2
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [𝔗] at h1 h3
    nlinarith
  have hc := claim hFill hα hN hq hadm hg hu hgu h4N hk hq4 u le_rfl
  set t := k - 2 * u with ht
  set σ := (t - q) / 2 with hσ
  obtain ⟨θ, hθ, hθ1⟩ : ∃ θ, 2 * σ + q + θ = t ∧ θ ≤ 1 := ⟨t - q - 2 * σ, by omega, by omega⟩
  have hmono : ∀ i, i < t → α u ≤ α (u + i) := fun i hi => by
    have := hgrow u (u + i) (by omega) (by omega)
    omega
  have hb' : ∀ i, i + 1 < t → α (u + i) - α u < α (u + (i + 1)) - α u := fun i hi => by
    have h1 := hmono i (by omega)
    have h2 := hα (u + i) (by omega)
    rw [show u + (i + 1) = u + i + 1 by ring]
    omega
  have wP := width (b := fun i => α (u + i) - α u) hb' (show σ ≤ t by omega)
  rw [show t - σ = σ + q + θ by omega] at wP hc
  have hsplit := 𝓀 (fun x => α (u + x) - α u) σ q
  have hmid : ∑ x ∈ range q, (α (u + (σ + x)) - α u) + q * α u =
      ∑ x ∈ range q, α (u + (σ + x)) := by
    have : ∀ x ∈ range q, α (u + (σ + x)) = (α (u + (σ + x)) - α u) + α u := fun x hx => by
      have := hmono (σ + x) (by have := 𝒜.mp hx; omega)
      omega
    rw [𝓑 rfl this, 𝒰, 𝒸, 𝒯,
      smul_eq_mul]
  have hup : ∑ x ∈ range q, α (u + (σ + x)) + q * (σ + θ + u) + ∑ x ∈ range q, (q - 1 - x) ≤
      q * α (k - 1) := by
    have h : ∑ x ∈ range q, (α (u + (σ + x)) + (σ + θ + u) + (q - 1 - x)) ≤
        ∑ _x ∈ range q, α (k - 1) := 𝒭 fun x hx => by
        have hx' := 𝒜.mp hx
        have := hgrow (u + (σ + x)) (k - 1) (by omega) (by omega)
        omega
    rw [𝒰, 𝒰, 𝒸, 𝒸, 𝒯, smul_eq_mul, smul_eq_mul] at h
    exact h
  have hR := sum_id q
  have hexp : (σ + q) * α u = σ * α u + q * α u := by ring
  rcases 𝔖 u with hu0 | hupos
  · 
    have hg0 : g = 0 := by omega
    subst hu0
    subst hg0
    simp only [𝔹, 𝔅] at hc
    have hkt : k = 2 * σ + q + θ := by omega
    have hlast : α (k - 1) = k - 1 := by
      have := hg
      simp only [𝕓, hα0] at this
      omega
    have hI : σ * (σ + q + θ) + q * (σ + θ) + ∑ x ∈ range q, (q - 1 - x) < N + 4 := by
      have e1 : q * (σ + θ + 0) = q * (σ + θ) := by simp
      rw [e1] at hup
      simp only [𝕒] at hc hsplit wP hmid hup
      omega
    have := alg0 σ θ q N _ hθ1 hR hI
    rw [hlast, hkt]
    omega
  · obtain ⟨u1, rfl⟩ : ∃ u1, u = u1 + 1 := ⟨u - 1, by omega⟩
    have hkt : k = 2 * σ + q + θ + 2 * u1 + 2 := by omega
    have hout : ∑ l ∈ range (u1 + 1), α l + α (k - 1) + u1 * (2 * σ + q + θ + u1 + g) ≤
        ∑ l ∈ range (u1 + 1), α (k - 1 - l) := by
      rw [𝔇 (fun l => α (k - 1 - l)), 𝔇 (fun l => α l)]
      have hrefl := 𝓲 (fun l => α (k - (u1 + 1) + l)) u1
      have hcongr : ∑ j ∈ range u1, α (k - (u1 + 1) + (u1 - 1 - j)) =
          ∑ j ∈ range u1, α (k - 1 - (j + 1)) := 𝓑 rfl fun j hj => by
          have := 𝒜.mp hj
          rw [show k - (u1 + 1) + (u1 - 1 - j) = k - 1 - (j + 1) by omega]
      have hterm : ∑ l ∈ range u1, (α (l + 1) + (2 * σ + q + θ + u1 + g)) ≤
          ∑ l ∈ range u1, α (k - (u1 + 1) + l) := 𝒭 fun l hl => by
          have hl' := 𝒜.mp hl
          have h1 := hgrow (l + 1) (u1 + 1) (by omega) (by omega)
          have h2 := hgrow (k - 1 - (u1 + 1)) (k - (u1 + 1) + l) (by omega) (by omega)
          omega
      rw [𝒰, 𝒸, 𝒯, smul_eq_mul] at hterm
      simp only [𝕓] at hrefl hcongr ⊢
      rw [hα0]
      omega
    have hI : σ * (σ + q + θ) + α (k - 1) + u1 * (2 * σ + q + θ + u1 + g) +
        q * (σ + θ + u1 + 1) + ∑ x ∈ range q, (q - 1 - x) < N + 2 * (2 * (g + 1) ^ 2) := by
      have e1 : q * (σ + θ + (u1 + 1)) = q * (σ + θ + u1 + 1) := by ring
      rw [e1] at hup
      omega
    have := alg1 σ θ u1 q N (α (k - 1)) g _ hθ1 hR hI (by omega)
    rw [hkt]
    have e2 : 2 * σ + q + θ + 2 * u1 + 2 - 1 = 2 * σ + q + θ + 2 * u1 + 1 := by omega
    rw [e2]
    rw [hkt] at this
    exact this

lemma setup {A : Finset ℕ} {N q u r : ℕ}
    (hA : (A : Set ℕ) ⊆ Set.Icc 1 N) (hadm : Erdos875.IsAdmissible (A : Set ℕ)) (hq : 1 ≤ q)
    (hmod : ∀ a ∈ A, ∀ b ∈ A, a % q = b % q) (hu : 100 * u ≤ A.card) (hk : 2000 ≤ A.card)
    {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hxc : (A.filter (· < x)).card = u)
    (hyc : (A.filter (y < ·)).card = u) (hxy : y ≤ x + q * (A.card - 2 * u - 1 + r)) :
    ∃ (α : ℕ → ℕ) (c g : ℕ), (∀ i, i + 1 < A.card → α i < α (i + 1)) ∧ α 0 = 0 ∧
      c + q * α (A.card - 1) ≤ N ∧ g ≤ r ∧
      α (A.card - 1 - u) = α u + (A.card - 2 * u - 1) + g ∧
      (∀ i, i < A.card → c + q * α i ∈ A) ∧ (∀ z ∈ A, ∃ i, i < A.card ∧ z = c + q * α i) ∧
      (∀ I J : Finset ℕ, I ⊆ 𝒞 A.card → J ⊆ 𝒞 A.card → 1 ≤ I.card →
        J.card = I.card + q → ∑ i ∈ I, α i ≠ ∑ i ∈ J, α i + c) := by
  have hpos : 0 < A.card := by omega
  obtain ⟨a, hadef⟩ : ∃ a : ℕ → ℕ, ∀ i (h : i < A.card), a i = A.orderEmbOfFin rfl ⟨i, h⟩ :=
    ⟨fun i => if h : i < A.card then (A.orderEmbOfFin rfl ⟨i, h⟩ : ℕ) else 0,
      fun i h => by simp [h]⟩
  have ha : ∀ i, i + 1 < A.card → a i < a (i + 1) := by
    intro i hi
    rw [hadef i (by omega), hadef (i + 1) hi]
    exact (A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (𝔝 i))
  have hagrow := grow ha
  have hmono : ∀ i j, i < j → j < A.card → a i < a j := by
    intro i j hij hj
    have := hagrow i j hij.le hj
    omega
  have hlt : ∀ i j, i < A.card → j < A.card → (a i < a j ↔ i < j) := by
    intro i j hi hj
    constructor
    · intro h
      by_contra hc
      rcases 𝔌 j i with h1 | h1
      · have := hmono j i h1 hi; omega
      · have : i = j := by omega
        subst this; omega
    · intro h; exact hmono i j h hj
  have hinj : ∀ i ∈ 𝒞 A.card, ∀ j ∈ 𝒞 A.card, a i = a j → i = j := by
    intro i hi j hj hij
    have hi' := 𝒜.mp hi
    have hj' := 𝒜.mp hj
    rcases 𝔄 i j with h | h | h
    · have := hmono i j h hj'; omega
    · exact h
    · have := hmono j i h hi'; omega
  have hmemA : ∀ i, i < A.card → a i ∈ A := by
    intro i hi
    rw [hadef i hi]
    exact 𝔁 A rfl ⟨i, hi⟩
  have hsurj : ∀ z ∈ A, ∃ i, i < A.card ∧ a i = z := by
    intro z hz
    have hr : z ∈ 𝕆 (A.orderEmbOfFin rfl) := by
      rw [𝓽]
      exact hz
    obtain ⟨⟨i, hi⟩, rfl⟩ := hr
    exact ⟨i, hi, hadef i hi⟩
  have hdiv : ∀ i, i < A.card → a i = a 0 + q * ((a i - a 0) / q) := by
    intro i hi
    have h0 : a 0 ≤ a i := by
      have := hagrow 0 i (𝒼 _) hi
      omega
    have hm := 𝓨 (hmod (a i) (hmemA i hi) (a 0) (hmemA 0 hpos))
    rw [𝓳 (𝓫 hm)]
    omega
  have hαstrict : ∀ i, i + 1 < A.card → (a i - a 0) / q < (a (i + 1) - a 0) / q := by
    intro i hi
    have h1 := hdiv i (by omega)
    have h2 := hdiv (i + 1) hi
    have h3 := ha i hi
    by_contra hc
    have := 𝒥 q (𝕇 hc)
    omega
  have hgrowα := grow hαstrict
  
  obtain ⟨i0, hi0, rfl⟩ := hsurj x hx
  obtain ⟨j0, hj0, rfl⟩ := hsurj y hy
  have hfx : A.filter (· < a i0) = (𝒞 i0).image a := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz1, hz2⟩ := 𝒡.mp hz
      obtain ⟨i, hi, rfl⟩ := hsurj z hz1
      exact 𝒝.mpr ⟨i, 𝒜.mpr ((hlt i i0 hi hi0).mp hz2), rfl⟩
    · intro hz
      obtain ⟨i, hi, rfl⟩ := 𝒝.mp hz
      have hi' := 𝒜.mp hi
      exact 𝒡.mpr ⟨hmemA i (by omega), hmono i i0 hi' hi0⟩
  have hfy : A.filter (a j0 < ·) = (𝒩 (j0 + 1) A.card).image a := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz1, hz2⟩ := 𝒡.mp hz
      obtain ⟨i, hi, rfl⟩ := hsurj z hz1
      exact 𝒝.mpr ⟨i, 𝒷.mpr ⟨(hlt j0 i hj0 hi).mp hz2, hi⟩, rfl⟩
    · intro hz
      obtain ⟨i, hi, rfl⟩ := 𝒝.mp hz
      have hi' := 𝒷.mp hi
      exact 𝒡.mpr ⟨hmemA i hi'.2, hmono j0 i (by omega) hi'.2⟩
  have hi0u : i0 = u := by
    rw [hfx, 𝒲 (fun i hi j hj hij =>
      hinj i (𝒜.mpr (by have := 𝒜.mp hi; omega)) j
        (𝒜.mpr (by have := 𝒜.mp hj; omega)) hij), 𝒯] at hxc
    exact hxc
  have hj0u : j0 = A.card - 1 - u := by
    rw [hfy, 𝒲 (fun i hi j hj hij =>
      hinj i (𝒜.mpr (𝒷.mp hi).2) j
        (𝒜.mpr (𝒷.mp hj).2) hij), 𝓪] at hyc
    omega
  subst hi0u
  have hdx := hdiv i0 hi0
  have hdy := hdiv j0 hj0
  have hgr : (a i0 - a 0) / q + (j0 - i0) ≤ (a j0 - a 0) / q := hgrowα i0 j0 (by omega) hj0
  have hle : (a j0 - a 0) / q ≤ (a i0 - a 0) / q + (A.card - 2 * i0 - 1 + r) := by
    by_contra hc
    have h1 := 𝒥 q (Nat.succ_le_of_lt (Nat.lt_of_not_le hc))
    rw [𝔬, 𝓯] at h1
    rw [hdx, hdy, 𝓯] at hxy
    rw [← hdx, ← hdy] at hxy
    have h2 := hdiv i0 hi0
    have h3 := hdiv j0 hj0
    nlinarith
  refine ⟨fun i => (a i - a 0) / q, a 0,
    (a j0 - a 0) / q - (a i0 - a 0) / q - (A.card - 2 * i0 - 1), hαstrict, by simp, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · have h1 := hdiv (A.card - 1) (by omega)
    have h2 := (hA (hmemA (A.card - 1) (by omega))).2
    change a 0 + q * ((a (A.card - 1) - a 0) / q) ≤ N
    omega
  · omega
  · change (a (A.card - 1 - i0) - a 0) / q = (a i0 - a 0) / q + (A.card - 2 * i0 - 1) +
      ((a j0 - a 0) / q - (a i0 - a 0) / q - (A.card - 2 * i0 - 1))
    rw [← hj0u]
    omega
  · intro i hi
    change a 0 + q * ((a i - a 0) / q) ∈ A
    rw [← hdiv i hi]
    exact hmemA i hi
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := hsurj z hz
    exact ⟨i, hi, hdiv i hi⟩
  · intro I J hI hJ hI1 hJc heq
    have hsum : ∀ K : Finset ℕ, K ⊆ 𝒞 A.card →
        ∑ z ∈ K.image a, z = K.card * a 0 + q * ∑ i ∈ K, (a i - a 0) / q := by
      intro K hK
      rw [𝓍 (fun i hi j hj hij => hinj i (hK hi) j (hK hj) hij), 𝓬,
        ← smul_eq_mul, ← 𝒸, ← 𝒰]
      exact 𝓑 rfl fun i hi => hdiv i (𝒜.mp (hK hi))
    have hcard : ∀ K : Finset ℕ, K ⊆ 𝒞 A.card → (K.image a).card = K.card :=
      fun K hK => 𝒲 (fun i hi j hj hij => hinj i (hK hi) j (hK hj) hij)
    have hsub : ∀ K : Finset ℕ, K ⊆ 𝒞 A.card → ((K.image a : Finset ℕ) : Set ℕ) ⊆ A := by
      intro K hK z hz
      obtain ⟨i, hi, rfl⟩ := 𝒝.mp (𝒾.mp hz)
      exact 𝒾.mpr (hmemA i (𝒜.mp (hK hi)))
    have hdisj := hadm (show I.card ∈ Set.Ici 1 from hI1) (show J.card ∈ Set.Ici 1 by
      rw [hJc]; exact Nat.le_add_right_of_le hI1) (by omega)
    refine 𝓋.mp hdisj ⟨I.image a, hsub I hI, hcard I hI, rfl⟩
      ⟨J.image a, hsub J hJ, hcard J hJ, ?_⟩
    rw [hsum I hI, hsum J hJ, hJc]
    simp only at heq
    rw [heq]
    ring

lemma grow2 {n : ℕ} {b : ℕ → ℕ} (hb : ∀ i, i + 1 < n → b i + 2 ≤ b (i + 1)) :
    ∀ i j, i ≤ j → j < n → b i + 2 * (j - i) ≤ b j := by
  intro i j hij
  induction j, hij using 𝓦 with
  | base => intro _; simp
  | succ j hij ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hb j hj
    omega

theorem main : H1 → H2 → OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1.H1 := by
  intro hDense hFill
  obtain ⟨N₀, hN₀⟩ := hDense
  refine ⟨max N₀ (10 ^ 7), fun N hN A hA hadm h4N _ d hd => ?_⟩
  have hN1 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 10 ^ 7 ≤ N := le_trans (le_max_right _ _) hN
  have hk : 2000 ≤ A.card := by
    by_contra hc
    have h1 : A.card * (A.card + 3) ≤ 1999 * (1999 + 3) := 𝓂 (by omega) (by omega)
    omega
  by_contra hcon
  push Not at hcon
  obtain ⟨q, u, r, hq, hu, hru, hmod, x, hx, y, hy, hxc, hyc, hxy⟩ := hN₀ N hN1 A hA hadm h4N
  obtain ⟨α, c, g, hα, hα0, hNc, hgr, hg, hmem, hsurj, hadmI⟩ :=
    setup hA hadm hq hmod hu hk hx hy hxc hyc hxy
  have hp := pipe hFill hα hα0 hNc hq hadmI hg hu (by omega) h4N hk
  have hgrow := grow hα
  have hk1 : A.card - 1 ≤ α (A.card - 1) := by
    have := hgrow 0 (A.card - 1) (𝒼 _) (by omega)
    omega
  rcases 𝔌 q 2 with hq2 | hq2
  · 
    have hq1 : q = 1 := by omega
    subst hq1
    have hstep : ∀ i, i + 1 < A.card → α i + 2 ≤ α (i + 1) := by
      intro i hi
      have h1 := hα i hi
      have h2 := hcon (c + 1 * α i) (hmem i (by omega)) (c + 1 * α (i + 1)) (hmem (i + 1) hi)
      have h3 := 𝓨 h2.symm
      have h4 := 𝔔 (by omega) (𝓫 h3)
      omega
    have := grow2 hstep u (A.card - 1 - u) (by omega) (by omega)
    omega
  · have hq4 : 4 * q ≤ A.card + 8 := by
      have h1 : q * (A.card - 1) ≤ N := (𝒥 q hk1).trans (by omega)
      by_contra hc
      have h2 : A.card + 9 ≤ 4 * q := by omega
      have h3 : (A.card + 9) * (A.card - 1) ≤ 4 * q * (A.card - 1) := 𝒦 _ h2
      obtain ⟨m, hm⟩ : ∃ m, A.card = m + 1 := ⟨A.card - 1, by omega⟩
      rw [hm] at h1 h3 h4N
      simp only [𝔗] at h1 h3
      nlinarith
    have hexp : A.card * (A.card + 3) = A.card * A.card + 3 * A.card := by ring
    have h5 : 2 * A.card ≤ A.card * q := 𝒥 _ hq2 |>.trans_eq' (by ring)
    nlinarith

end OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1
end

section
namespace OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, (A : Set ℕ) ⊆ Set.Icc 1 N →
    Erdos875.IsAdmissible (A : Set ℕ) → 4 * N ≤ A.card * (A.card + 3) →
    ∃ q : ℕ, 1 ≤ q ∧ ∃ B : Finset ℕ, B ⊆ A ∧ 10 ^ 6 * (A.card - B.card) ≤ A.card ∧
      (∀ a ∈ B, ∀ b ∈ B, a % q = b % q) ∧
      ∀ κ : ℕ, 1 ≤ κ → κ + q ≤ B.card → ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ B → T₂ ⊆ B →
        T₁.card = κ → T₂.card = κ + q → ∑ x ∈ T₁, x < ∑ x ∈ T₂, x

def H2 : Prop :=
  ∀ (B : Finset ℕ) (r : ℕ), r ≤ B.card →
    r * (B.card - r) + 1 ≤ ((B.powersetCard r).image (fun T => ∑ x ∈ T, x)).card

lemma enum (S : Finset ℕ) :
    ∃ e : ℕ → ℕ, (∀ i, i + 1 < S.card → e i < e (i + 1)) ∧ (∀ i, i < S.card → e i ∈ S) ∧
      (∀ z ∈ S, ∃ i, i < S.card ∧ e i = z) ∧
      (∀ i j, i < S.card → j < S.card → (e i < e j ↔ i < j)) ∧
      (∀ i, i < S.card → (S.filter (· < e i)).card = i) ∧
      (∀ i, i < S.card → (S.filter (e i < ·)).card = S.card - 1 - i) := by
  obtain ⟨a, hadef⟩ : ∃ a : ℕ → ℕ, ∀ i (h : i < S.card), a i = S.orderEmbOfFin rfl ⟨i, h⟩ :=
    ⟨fun i => if h : i < S.card then (S.orderEmbOfFin rfl ⟨i, h⟩ : ℕ) else 0,
      fun i h => by simp [h]⟩
  have hlt : ∀ i j, i < S.card → j < S.card → (a i < a j ↔ i < j) := by
    intro i j hi hj
    rw [hadef i hi, hadef j hj]
    exact (S.orderEmbOfFin rfl).lt_iff_lt
  have hinj : ∀ i, i < S.card → ∀ j, j < S.card → a i = a j → i = j := by
    intro i hi j hj hij
    rcases 𝔄 i j with h | h | h
    · have := (hlt i j hi hj).mpr h; omega
    · exact h
    · have := (hlt j i hj hi).mpr h; omega
  have hmem : ∀ i, i < S.card → a i ∈ S := by
    intro i hi
    rw [hadef i hi]
    exact 𝔁 S rfl ⟨i, hi⟩
  have hsurj : ∀ z ∈ S, ∃ i, i < S.card ∧ a i = z := by
    intro z hz
    have hr : z ∈ 𝕆 (S.orderEmbOfFin rfl) := by
      rw [𝓽]
      exact hz
    obtain ⟨⟨i, hi⟩, rfl⟩ := hr
    exact ⟨i, hi, hadef i hi⟩
  refine ⟨a, fun i hi => (hlt i (i + 1) (by omega) hi).mpr (𝔝 i), hmem, hsurj,
    hlt, ?_, ?_⟩
  · intro i0 hi0
    have hfx : S.filter (· < a i0) = (𝒞 i0).image a := by
      ext z
      constructor
      · intro hz
        obtain ⟨hz1, hz2⟩ := 𝒡.mp hz
        obtain ⟨i, hi, rfl⟩ := hsurj z hz1
        exact 𝒝.mpr ⟨i, 𝒜.mpr ((hlt i i0 hi hi0).mp hz2), rfl⟩
      · intro hz
        obtain ⟨i, hi, rfl⟩ := 𝒝.mp hz
        have hi' := 𝒜.mp hi
        exact 𝒡.mpr ⟨hmem i (by omega), (hlt i i0 (by omega) hi0).mpr hi'⟩
    rw [hfx, 𝒲 (fun i hi j hj hij =>
      hinj i (by have := 𝒜.mp hi; omega) j
        (by have := 𝒜.mp hj; omega) hij), 𝒯]
  · intro j0 hj0
    have hfy : S.filter (a j0 < ·) = (𝒩 (j0 + 1) S.card).image a := by
      ext z
      constructor
      · intro hz
        obtain ⟨hz1, hz2⟩ := 𝒡.mp hz
        obtain ⟨i, hi, rfl⟩ := hsurj z hz1
        exact 𝒝.mpr ⟨i, 𝒷.mpr ⟨(hlt j0 i hj0 hi).mp hz2, hi⟩, rfl⟩
      · intro hz
        obtain ⟨i, hi, rfl⟩ := 𝒝.mp hz
        have hi' := 𝒷.mp hi
        exact 𝒡.mpr ⟨hmem i hi'.2, (hlt j0 i hj0 hi'.2).mpr (by omega)⟩
    rw [hfy, 𝒲 (fun i hi j hj hij =>
      hinj i (𝒷.mp hi).2 j (𝒷.mp hj).2 hij), 𝓪]
    omega

lemma sum_mod {q β : ℕ} {T : Finset ℕ} (h : ∀ x ∈ T, x % q = β % q) :
    (∑ x ∈ T, x) % q = (T.card * β) % q := by
  rw [𝕤, 𝓑 rfl h, 𝒸, smul_eq_mul, ← 𝕈, 𝕙]
  rw [𝕈]

lemma sumq (m : ℕ) : ∀ t, t ≤ m →
    6 * ∑ s ∈ range t, (s + 1) * (m - (s + 1)) + t * (t + 1) * (2 * t + 1) =
      3 * m * (t * (t + 1)) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have := ih (by omega)
    rw [𝓠]
    obtain ⟨d, rfl⟩ : ∃ d, m = t + 1 + d := ⟨m - (t + 1), by omega⟩
    rw [show t + 1 + d - (t + 1) = d by omega]
    nlinarith

lemma class_count (hH2 : H2) {A B : Finset ℕ} {N q a b0 : ℕ}
    (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N)
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (hBA : B ⊆ A) (hmod : ∀ x ∈ B, x % q = b0 % q) (ha : a ∈ A) (hab : a % q ≠ b0 % q) :
    2 * ∑ s ∈ range B.card, ((s + 1) * (B.card - (s + 1)) + 1) ≤ (B.card + 1) * N := by
  have haB : a ∉ B := fun h => hab (hmod a h)
  have no_eq : ∀ T T' : Finset ℕ, T ⊆ B → T' ⊆ B → 1 ≤ T.card → 1 ≤ T'.card →
      T.card ≠ T'.card → ∑ x ∈ T, x ≠ ∑ x ∈ T', x :=
    fun T T' hT hT' h1 h2 h3 => hadm T T' (hT.trans hBA) (hT'.trans hBA) h1 h2 h3
  have no_eq_a : ∀ T T' : Finset ℕ, T ⊆ B → T' ⊆ B → 1 ≤ T.card →
      ∑ x ∈ T, x ≠ ∑ x ∈ T', x + a := by
    intro T T' hT hT' h1 heq
    have haT' : a ∉ T' := fun h => haB (hT' h)
    by_cases hc : T.card = T'.card + 1
    · have e1 := sum_mod (T := T) (fun x hx => hmod x (hT hx))
      have e2 := sum_mod (T := T') (fun x hx => hmod x (hT' hx))
      have e3 : (T'.card * b0 + b0) % q = (T'.card * b0 + a) % q := by
        have : (∑ x ∈ T', x + a) % q = (T'.card * b0 + a) % q := Nat.ModEq.add_right a e2
        rw [← this, ← heq, e1, hc]
        ring_nf
      have e4 : b0 % q = a % q := Nat.ModEq.add_left_cancel' (T'.card * b0) e3
      exact hab e4.symm
    · refine hadm T (insert a T') (hT.trans hBA) ?_ h1 ?_ ?_ ?_
      · intro z hz
        rcases 𝒺.mp hz with rfl | hz
        · exact ha
        · exact hBA (hT' hz)
      · rw [𝒪 haT']; omega
      · rw [𝒪 haT']; exact hc
      · rw [𝓚 haT', heq, 𝕖]
  have hmemS : ∀ (s x : ℕ), x ∈ (B.powersetCard (s + 1)).image (fun T => ∑ x ∈ T, x) →
      ∃ T : Finset ℕ, T ⊆ B ∧ T.card = s + 1 ∧ ∑ z ∈ T, z = x := by
    intro s x hx
    obtain ⟨T, hT, rfl⟩ := 𝒝.mp hx
    obtain ⟨h1, h2⟩ := 𝒨.mp hT
    exact ⟨T, h1, h2, rfl⟩
  have hinja : 𝓱 (fun x : ℕ => x + a) := fun x y h => by
    simp only at h; omega
  have hdin : ∀ s, Disjoint ((B.powersetCard (s + 1)).image (fun T => ∑ x ∈ T, x))
      (((B.powersetCard (s + 1)).image (fun T => ∑ x ∈ T, x)).image (fun x => x + a)) := by
    intro s
    refine 𝒱.mpr fun x hx hx2 => ?_
    obtain ⟨T, hT1, hT2, rfl⟩ := hmemS s x hx
    obtain ⟨y, hy, hy2⟩ := 𝒝.mp hx2
    obtain ⟨T', hT'1, hT'2, rfl⟩ := hmemS s y hy
    exact no_eq_a T T' hT1 hT'1 (by omega) hy2.symm
  have hVcard : ∀ s, s < B.card → 2 * ((s + 1) * (B.card - (s + 1)) + 1) ≤
      ((B.powersetCard (s + 1)).image (fun T => ∑ x ∈ T, x) ∪
        ((B.powersetCard (s + 1)).image (fun T => ∑ x ∈ T, x)).image (fun x => x + a)).card := by
    intro s hs
    rw [𝒧 (hdin s), 𝒶 _ hinja]
    have := hH2 B (s + 1) (by omega)
    omega
  have hVsub : ∀ s ∈ range B.card,
      (B.powersetCard (s + 1)).image (fun T => ∑ x ∈ T, x) ∪
        ((B.powersetCard (s + 1)).image (fun T => ∑ x ∈ T, x)).image (fun x => x + a) ⊆
      𝓅 1 ((B.card + 1) * N) := by
    intro s hs x hx
    have hs' := 𝒜.mp hs
    have hbound : ∀ T : Finset ℕ, T ⊆ B → T.card = s + 1 →
        1 ≤ ∑ z ∈ T, z ∧ ∑ z ∈ T, z ≤ B.card * N := by
      intro T hT hc
      obtain ⟨z0, hz0⟩ := 𝒽.mp (show 0 < T.card by omega)
      refine ⟨(hA z0 (hBA (hT hz0))).1.trans
        (𝓒 (f := fun z => z) (fun _ _ => 𝒼 _) hz0), ?_⟩
      calc ∑ z ∈ T, z ≤ ∑ _z ∈ T, N := 𝒭 fun z hz => (hA z (hBA (hT hz))).2
        _ = T.card * N := by simp
        _ ≤ B.card * N := 𝒦 N (by omega)
    rcases 𝒻.mp hx with hx | hx
    · obtain ⟨T, hT1, hT2, rfl⟩ := hmemS s x hx
      have := hbound T hT1 hT2
      exact 𝓄.mpr ⟨this.1, by nlinarith [this.2]⟩
    · obtain ⟨y, hy, rfl⟩ := 𝒝.mp hx
      obtain ⟨T, hT1, hT2, rfl⟩ := hmemS s y hy
      have := hbound T hT1 hT2
      have haN := (hA a ha).2
      exact 𝓄.mpr ⟨by omega, by nlinarith [this.2]⟩
  have hdisj : (range B.card : Set ℕ).PairwiseDisjoint (fun s =>
      (B.powersetCard (s + 1)).image (fun T => ∑ x ∈ T, x) ∪
        ((B.powersetCard (s + 1)).image (fun T => ∑ x ∈ T, x)).image (fun x => x + a)) := by
    intro s _ s' _ hss
    refine 𝒱.mpr fun x hx hx2 => ?_
    rcases 𝒻.mp hx with hx | hx <;> rcases 𝒻.mp hx2 with hx2 | hx2
    · obtain ⟨T, hT1, hT2, rfl⟩ := hmemS s x hx
      obtain ⟨T', hT'1, hT'2, hT'3⟩ := hmemS s' _ hx2
      exact no_eq T' T hT'1 hT1 (by omega) (by omega) (by omega) hT'3
    · obtain ⟨T, hT1, hT2, rfl⟩ := hmemS s x hx
      obtain ⟨y, hy, hy2⟩ := 𝒝.mp hx2
      obtain ⟨T', hT'1, hT'2, rfl⟩ := hmemS s' y hy
      exact no_eq_a T T' hT1 hT'1 (by omega) hy2.symm
    · obtain ⟨y, hy, rfl⟩ := 𝒝.mp hx
      obtain ⟨T, hT1, hT2, rfl⟩ := hmemS s y hy
      obtain ⟨T', hT'1, hT'2, hT'3⟩ := hmemS s' _ hx2
      exact no_eq_a T' T hT'1 hT1 (by omega) hT'3
    · obtain ⟨y, hy, rfl⟩ := 𝒝.mp hx
      obtain ⟨T, hT1, hT2, rfl⟩ := hmemS s y hy
      obtain ⟨y', hy', hy2⟩ := 𝒝.mp hx2
      obtain ⟨T', hT'1, hT'2, rfl⟩ := hmemS s' y' hy'
      exact no_eq T' T hT'1 hT1 (by omega) (by omega) (by omega) (hinja hy2)
  have hbi := 𝒤 (𝓘.mpr hVsub)
  rw [𝓰 hdisj, 𝓶] at hbi
  calc 2 * ∑ s ∈ range B.card, ((s + 1) * (B.card - (s + 1)) + 1)
      = ∑ s ∈ range B.card, 2 * ((s + 1) * (B.card - (s + 1)) + 1) := by rw [𝓬]
    _ ≤ _ := 𝒭 fun s hs => hVcard s (𝒜.mp hs)
    _ ≤ (B.card + 1) * N := by omega

lemma growq {n q : ℕ} {b : ℕ → ℕ} (hb : ∀ i, i + 1 < n → b i + q ≤ b (i + 1)) :
    ∀ i j, i ≤ j → j < n → b i + q * (j - i) ≤ b j := by
  intro i j hij
  induction j, hij using 𝓦 with
  | base => intro _; simp
  | succ j hij ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hb j hj
    have h3 : j + 1 - i = (j - i) + 1 := by omega
    rw [h3, 𝓯, 𝔷]
    omega

lemma sum_id : type_of% @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.sum_id := @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.sum_id

lemma alg2 (τ' κ' q θ c N Wd R k : ℕ) (hθ : θ ≤ 1) (hR : 2 * R + q = q * q)
    (hk : k = 2 * (τ' + 1 + κ') + q + θ + c)
    (h1 : κ' * (κ' + q + θ) + (τ' + 1) * (Wd + τ') + q * (τ' + 1 + κ' + θ) + R < N)
    (h4N : 4 * N ≤ k * (k + 3)) :
    4 * ((τ' + 1) * (Wd - (2 * κ' + q + θ + 1))) ≤ 2 * (k * c) + 5 * k := by
  rcases 𝕕 Wd (2 * κ' + q + θ + 1) with h | h
  · rw [Nat.sub_eq_zero_of_le h]; simp
  · obtain ⟨E, rfl⟩ := 𝓧 h
    rw [𝔪]
    have hθ2 : θ * θ ≤ 1 := by
      have : θ = 0 ∨ θ = 1 := by omega
      rcases this with rfl | rfl <;> simp
    subst hk
    nlinarith [𝒼 (q * κ'), 𝒼 (q * τ'), 𝒼 (c * c), 𝒼 (c * κ'), 𝒼 (c * τ'), 𝒼 (c * q), 𝒼 (q * θ), 𝒼 (c * θ)]

lemma dense_of_ord (hH2 : H2) {A B : Finset ℕ} {N q : ℕ}
    (hA : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N)
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (h4N : 4 * N ≤ A.card * (A.card + 3)) (hk : 10 ^ 8 ≤ A.card) (hq : 1 ≤ q)
    (hBA : B ⊆ A) (hc : 10 ^ 6 * (A.card - B.card) ≤ A.card)
    (hmodB : ∀ a ∈ B, ∀ b ∈ B, a % q = b % q)
    (hord : ∀ κ : ℕ, 1 ≤ κ → κ + q ≤ B.card → ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ B → T₂ ⊆ B →
      T₁.card = κ → T₂.card = κ + q → ∑ x ∈ T₁, x < ∑ x ∈ T₂, x) :
    ∃ u r : ℕ, 100 * u ≤ A.card ∧ 32 * r ≤ u ∧ (∀ a ∈ A, ∀ b ∈ A, a % q = b % q) ∧
      ∃ x ∈ A, ∃ y ∈ A, (A.filter (· < x)).card = u ∧ (A.filter (y < ·)).card = u ∧
        y ≤ x + q * (A.card - 2 * u - 1 + r) := by
  have hmk : B.card ≤ A.card := 𝒤 hBA
  obtain ⟨b, hb1, hbmem, hbsurj, hblt, hbf1, hbf2⟩ := enum B
  obtain ⟨a, ha1, hamem, hasurj, halt, haf1, haf2⟩ := enum A
  set k := A.card with hkdef
  set m := B.card with hmdef
  obtain ⟨m1, hm1⟩ : ∃ m1, m = m1 + 1 := ⟨m - 1, by omega⟩
  have h99 : 99 * k ≤ 100 * m1 := by omega
  have hkk : 10 ^ 8 * k ≤ k * k := 𝒦 k hk
  have hmod0 : ∀ x ∈ B, x % q = b 0 % q := fun x hx => hmodB x hx (b 0) (hbmem 0 (by omega))
  
  have hall : ∀ x ∈ A, x % q = b 0 % q := by
    intro x hx
    by_contra hne
    have h1 := class_count hH2 hA hadm hBA hmod0 hx hne
    have h2 := sumq m m le_rfl
    rw [← hmdef] at h1
    rw [𝒰, 𝒸, 𝒯, smul_eq_mul] at h1
    rw [hm1] at h1 h2
    have h3 : (m1 + 2) * ((m1 + 1) * m1) ≤ (m1 + 2) * (3 * N) := by nlinarith
    have h4 := 𝔂 h3 (by omega)
    nlinarith
  
  have hbstep : ∀ i, i + 1 < m → b i + q ≤ b (i + 1) := by
    intro i hi
    have h1 := hb1 i hi
    have h2 := hmodB (b (i + 1)) (hbmem _ hi) (b i) (hbmem _ (by omega))
    have h3 := 𝓨 h2
    have h4 := 𝔔 (by omega) (𝓫 h3)
    omega
  have hgq := growq hbstep
  have hbN : ∀ i, i < m → b i ≤ N := fun i hi => (hA _ (hBA (hbmem i hi))).2
  have hq3 : 3 * q ≤ k := by
    have h1 := hgq 0 (m - 1) (𝒼 _) (by omega)
    have h2 := hbN (m - 1) (by omega)
    rw [show m - 1 - 0 = m1 by omega] at h1
    by_contra hcon
    have h3 : (k + 1) * m1 ≤ 3 * q * m1 := 𝒦 _ (by omega)
    nlinarith
  
  set c := k - m with hcdef
  obtain ⟨κ, θ, hκ, hθ⟩ : ∃ κ θ, 2 * κ + q + θ = m ∧ θ ≤ 1 :=
    ⟨(m - q) / 2, m - q - 2 * ((m - q) / 2), by omega, by omega⟩
  set r0 := Nat.sqrt (16 * k * (2 * c + 5)) with hr0
  have hr0a : 16 * k * (2 * c + 5) < (r0 + 1) * (r0 + 1) := Nat.lt_succ_sqrt _
  have hr0b : r0 * r0 ≤ 16 * k * (2 * c + 5) := Nat.sqrt_le _
  have hr0c : 150 * r0 ≤ k := by
    by_contra hcon
    have h1 : k + 1 ≤ 150 * r0 := by omega
    have h2 := 𝓂 h1 h1
    nlinarith
  obtain ⟨τ', hτ'⟩ : ∃ τ', τ' = 62 * c + 2 + r0 := ⟨_, rfl⟩
  have hτκ : τ' + 1 ≤ κ := by omega
  obtain ⟨κ', hκ'⟩ : ∃ κ', κ = τ' + 1 + κ' := ⟨κ - (τ' + 1), by omega⟩
  have hXτ : 16 * k * (2 * c + 5) < (τ' + 1) * (τ' + 1) :=
    lt_of_lt_of_le hr0a (𝓂 (by omega) (by omega))
  
  have hres : (b (m - (τ' + 1)) - b τ') % q = 0 := 𝓨 (hmodB _ (hbmem _ (by omega)) _ (hbmem _ (by omega)))
  have hXY := hgq τ' (m - (τ' + 1)) (by omega) (by omega)
  obtain ⟨Wd, hWd⟩ : ∃ Wd, b (m - (τ' + 1)) = b τ' + q * Wd :=
    ⟨(b (m - (τ' + 1)) - b τ') / q, by
      rw [𝓳 (𝓫 hres)]; omega⟩
  
  have hinjb : ∀ i, i < m → ∀ j, j < m → b i = b j → i = j := by
    intro i hi j hj hij
    rcases 𝔄 i j with h | h | h
    · have := (hblt i j hi hj).mpr h; omega
    · exact h
    · have := (hblt j i hj hi).mpr h; omega
  have himg : ∀ K : Finset ℕ, K ⊆ range m → (K.image b ⊆ B ∧ (K.image b).card = K.card ∧
      ∑ z ∈ K.image b, z = ∑ i ∈ K, b i) := by
    intro K hK
    have hinjK : ∀ i ∈ K, ∀ j ∈ K, b i = b j → i = j := fun i hi j hj hij =>
      hinjb i (𝒜.mp (hK hi)) j (𝒜.mp (hK hj)) hij
    refine ⟨?_, 𝒲 hinjK, 𝓍 hinjK⟩
    intro z hz
    obtain ⟨i, hi, rfl⟩ := 𝒝.mp hz
    exact hbmem i (𝒜.mp (hK hi))
  obtain ⟨hT1a, hT1b, hT1c⟩ := himg (𝒩 (m - κ) m) (fun i hi =>
    𝒜.mpr (𝒷.mp hi).2)
  obtain ⟨hT2a, hT2b, hT2c⟩ := himg (range (κ + q)) (fun i hi =>
    𝒜.mpr (by have := 𝒜.mp hi; omega))
  have hO := hord κ (by omega) (by omega) _ _ hT1a hT2a
    (by rw [hT1b, 𝓪]; omega) (by rw [hT2b, 𝒯])
  rw [hT1c, hT2c, 𝓓, show m - (m - κ) = κ by omega] at hO
  
  have e1 := 𝓀 (fun i => b (m - κ + i)) κ' (τ' + 1)
  rw [show κ' + (τ' + 1) = κ by omega] at e1
  have e2 := 𝓀 b κ q
  have e3 := 𝓀 b (τ' + 1) κ'
  rw [show τ' + 1 + κ' = κ by omega] at e3
  have t1 : ∑ i ∈ range (τ' + 1), (b i + (q * Wd + q * τ')) ≤
      ∑ i ∈ range (τ' + 1), b (m - κ + (κ' + i)) := 𝒭 fun i hi => by
      have hi' := 𝒜.mp hi
      have g1 := hgq i τ' (by omega) (by omega)
      have g2 := hgq (m - (τ' + 1)) (m - κ + (κ' + i)) (by omega) (by omega)
      rw [show m - κ + (κ' + i) - (m - (τ' + 1)) = i by omega] at g2
      have g3 : q * (τ' - i) + q * i = q * τ' := by rw [← 𝓯]; congr 1; omega
      omega
  have t2 : ∑ i ∈ range κ', (b (τ' + 1 + i) + q * (κ' + q + θ)) ≤
      ∑ i ∈ range κ', b (m - κ + i) := 𝒭 fun i hi => by
      have hi' := 𝒜.mp hi
      have g1 := hgq (τ' + 1 + i) (m - κ + i) (by omega) (by omega)
      rw [show m - κ + i - (τ' + 1 + i) = κ' + q + θ by omega] at g1
      exact g1
  have t3 : ∑ l ∈ range q, (b (κ + l) + q * ((τ' + 1 + κ' + θ) + (q - 1 - l))) ≤
      ∑ _l ∈ range q, N := 𝒭 fun l hl => by
      have hl' := 𝒜.mp hl
      have g1 := hgq (κ + l) (m - 1) (by omega) (by omega)
      rw [show m - 1 - (κ + l) = (τ' + 1 + κ' + θ) + (q - 1 - l) by omega] at g1
      have := hbN (m - 1) (by omega)
      omega
  rw [𝒰, 𝒸, 𝒯, smul_eq_mul] at t1 t2
  rw [𝒰, ← 𝓬, 𝒰, 𝒸, 𝒸, 𝒯, smul_eq_mul, smul_eq_mul] at t3
  have hR := sum_id q
  have hI : q * (κ' * (κ' + q + θ) + (τ' + 1) * (Wd + τ') + q * (τ' + 1 + κ' + θ) +
      ∑ l ∈ range q, (q - 1 - l)) < q * N := by
    have x1 : q * (κ' * (κ' + q + θ) + (τ' + 1) * (Wd + τ') + q * (τ' + 1 + κ' + θ) +
        ∑ l ∈ range q, (q - 1 - l)) =
        κ' * (q * (κ' + q + θ)) + (τ' + 1) * (q * Wd + q * τ') +
          q * (q * (τ' + 1 + κ' + θ) + ∑ l ∈ range q, (q - 1 - l)) := by ring
    rw [x1]
    omega
  have hI' := Nat.lt_of_mul_lt_mul_left hI
  have hkeq : k = 2 * (τ' + 1 + κ') + q + θ + c := by omega
  have hE := alg2 τ' κ' q θ c N Wd _ k hθ hR hkeq hI' h4N
  
  obtain ⟨E, hEdef⟩ : ∃ E, E = Wd - (2 * κ' + q + θ + 1) := ⟨_, rfl⟩
  rw [← hEdef] at hE
  have h64 : 64 * E < τ' + 1 := by
    by_contra hcon
    have h1 : (τ' + 1) * (τ' + 1) ≤ (τ' + 1) * (64 * E) := 𝒥 _ (by omega)
    have h2 : (τ' + 1) * (64 * E) = 16 * (4 * ((τ' + 1) * E)) := by ring
    have h3 : 16 * k * (2 * c + 5) = 16 * (2 * (k * c) + 5 * k) := by ring
    omega
  refine ⟨τ' + c, E + c, by omega, by omega, fun x hx y hy => by
    rw [hall x hx, hall y hy], a (τ' + c), hamem _ (by omega), a (k - 1 - (τ' + c)),
    hamem _ (by omega), haf1 _ (by omega), ?_, ?_⟩
  · rw [haf2 _ (by omega)]; omega
  · 
    have hsd : (A \ B).card = c := by
      have := 𝓐 hBA
      omega
    have hlow : b τ' ≤ a (τ' + c) := by
      by_contra hcon
      have hsub : insert (a (τ' + c)) (A.filter (· < a (τ' + c))) ⊆
          B.filter (· < b τ') ∪ (A \ B) := by
        intro z hz
        have hzA : z ∈ A ∧ z < b τ' := by
          rcases 𝒺.mp hz with rfl | hz
          · exact ⟨hamem _ (by omega), by omega⟩
          · have := 𝒡.mp hz
            exact ⟨this.1, by have := this.2; omega⟩
        by_cases hzB : z ∈ B
        · exact 𝓗 _ (𝒡.mpr ⟨hzB, hzA.2⟩)
        · exact 𝓛 _ (𝒬.mpr ⟨hzA.1, hzB⟩)
      have h1 := 𝒤 hsub
      have h2 := 𝓇 (B.filter (· < b τ')) (A \ B)
      rw [𝒪 (by simp), haf1 _ (by omega)] at h1
      rw [hbf1 _ (by omega), hsd] at h2
      omega
    have hhigh : a (k - 1 - (τ' + c)) ≤ b (m - (τ' + 1)) := by
      by_contra hcon
      have hsub : insert (a (k - 1 - (τ' + c))) (A.filter (a (k - 1 - (τ' + c)) < ·)) ⊆
          B.filter (b (m - (τ' + 1)) < ·) ∪ (A \ B) := by
        intro z hz
        have hzA : z ∈ A ∧ b (m - (τ' + 1)) < z := by
          rcases 𝒺.mp hz with rfl | hz
          · exact ⟨hamem _ (by omega), by omega⟩
          · have := 𝒡.mp hz
            exact ⟨this.1, by have := this.2; omega⟩
        by_cases hzB : z ∈ B
        · exact 𝓗 _ (𝒡.mpr ⟨hzB, hzA.2⟩)
        · exact 𝓛 _ (𝒬.mpr ⟨hzA.1, hzB⟩)
      have h1 := 𝒤 hsub
      have h2 := 𝓇 (B.filter (b (m - (τ' + 1)) < ·)) (A \ B)
      rw [𝒪 (by simp), haf2 _ (by omega)] at h1
      rw [hbf2 _ (by omega), hsd] at h2
      omega
    have hW : Wd ≤ k - 2 * (τ' + c) - 1 + (E + c) := by omega
    have := 𝒥 q hW
    omega

theorem main : H1 → H2 → OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.H1 := by
  intro hOrd hRS
  obtain ⟨N₀, hN₀⟩ := hOrd
  refine ⟨max N₀ (10 ^ 16), fun N hN A hA hadm h4N => ?_⟩
  have hN1 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 10 ^ 16 ≤ N := le_trans (le_max_right _ _) hN
  have hk : 10 ^ 8 ≤ A.card := by
    by_contra hc
    have h1 : A.card * (A.card + 3) ≤ (10 ^ 8 - 1) * (10 ^ 8 - 1 + 3) := 𝓂 (by omega) (by omega)
    norm_num at h1 hN2
    omega
  obtain ⟨q, hq, B, hBA, hc, hmodB, hord⟩ := hN₀ N hN1 A hA hadm h4N
  have hA' : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N := fun x hx => hA (𝒾.mpr hx)
  have hadmF : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x := by
    intro T₁ T₂ h1 h2 c1 c2 hne heq
    exact 𝓋.mp (hadm (show T₁.card ∈ Set.Ici 1 from c1)
      (show T₂.card ∈ Set.Ici 1 from c2) hne)
      ⟨T₁, 𝓁.mpr h1, rfl, rfl⟩ ⟨T₂, 𝓁.mpr h2, rfl, heq.symm⟩
  obtain ⟨u, r, hu, hr, hall, x, hx, y, hy, hxc, hyc, hxy⟩ :=
    dense_of_ord hRS hA' hadmF h4N hk hq hBA hc hmodB hord
  exact ⟨q, u, r, hq, hu, hr, hall, x, hx, y, hy, hxc, hyc, hxy⟩

end OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1
end

section
namespace OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ A : Finset ℕ, (A : Set ℕ) ⊆ Set.Icc 1 N →
    Erdos875.IsAdmissible (A : Set ℕ) → 4 * N ≤ A.card * (A.card + 3) →
    ∃ C : Finset ℕ, C ⊆ A ∧ ∃ x0 δ : ℕ, C.card = A.card / (4 * 10 ^ 6) ∧ 1 ≤ δ ∧
      ∀ j : ℕ, 10 ^ 8 * j < C.card ^ 2 →
        ∃ T : Finset ℕ, T ⊆ C ∧ T.card = 2 * (C.card / 10 ^ 6) ∧ ∑ x ∈ T, x = x0 + j * δ

def H2 : Prop :=
  ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N → ∀ A : Finset ℕ, (A : Set ℕ) ⊆ Set.Icc 1 N →
    Erdos875.IsAdmissible (A : Set ℕ) → 4 * N ≤ A.card * (A.card + 3) →
    ∃ s : ℕ, A.card ≤ 10 * s ∧ 4 * s ≤ 3 * A.card ∧
      ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card < 2 * N

lemma sum_mod : type_of% @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1.sum_mod := @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1.sum_mod

lemma sep {A C : Finset ℕ} {t x0 δ J : ℕ}
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (ht : 1 ≤ t)
    (habs : ∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T ⊆ A ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ)
    {X Y : Finset ℕ} (hX : X ⊆ A \ C) (hY : Y ⊆ A \ C) (hne : X.card ≠ Y.card)
    {i : ℕ} (hi : i < J) : ∑ x ∈ Y, x ≠ ∑ x ∈ X, x + i * δ := by
  intro heq
  obtain ⟨T, hTC, hTA, hTc, hTs⟩ := habs i hi
  obtain ⟨T', hT'C, hT'A, hT'c, hT's⟩ := habs 0 (by omega)
  have hd : ∀ {T Z : Finset ℕ}, T ⊆ C → Z ⊆ A \ C → Disjoint T Z := by
    intro T Z h1 h2
    exact 𝒱.mpr fun z hz hz2 => (𝒬.mp (h2 hz2)).2 (h1 hz)
  have hsubA : ∀ {Z : Finset ℕ}, Z ⊆ A \ C → Z ⊆ A := fun h z hz => (𝒬.mp (h hz)).1
  refine hadm (T ∪ X) (T' ∪ Y) (𝒿 hTA (hsubA hX))
    (𝒿 hT'A (hsubA hY)) ?_ ?_ ?_ ?_
  · rw [𝒧 (hd hTC hX)]; omega
  · rw [𝒧 (hd hT'C hY)]; omega
  · rw [𝒧 (hd hTC hX), 𝒧 (hd hT'C hY)]
    omega
  · rw [𝓃 (hd hTC hX), 𝓃 (hd hT'C hY), hTs, hT's, heq]
    ring

lemma ord_class {A C : Finset ℕ} {t x0 δ J : ℕ}
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (hpos : ∀ x ∈ A, 1 ≤ x) (ht : 1 ≤ t) (hδ : 1 ≤ δ)
    (habs : ∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T ⊆ A ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ)
    {B : Finset ℕ} (hB : B ⊆ A \ C) {c : ℕ} (hcl : ∀ y ∈ B, y % δ = c % δ)
    (hdiam : ∀ y ∈ B, ∀ y' ∈ B, y' ≤ y + J * δ)
    {κ x : ℕ} (hκ : 1 ≤ κ) (hx : 1 ≤ x) (hxc : δ ∣ x * c)
    {U V : Finset ℕ} (hU : U ⊆ B) (hV : V ⊆ B) (hUc : U.card = κ) (hVc : V.card = κ + x) :
    ∑ y ∈ U, y < ∑ y ∈ V, y := by
  have hBA : ∀ y ∈ B, 1 ≤ y := fun y hy => hpos y (𝒬.mp (hB hy)).1
  have hresV : (∑ y ∈ V, y) % δ = (κ * c) % δ := by
    rw [sum_mod (fun y hy => hcl y (hV hy)), hVc, Nat.add_mul, Nat.add_mod, 𝔮 hxc, Nat.add_zero, 𝕙]
  have key : ∀ n, ∀ W : Finset ℕ, W ⊆ B → W.card = κ → (U \ W).card = n →
      ∑ y ∈ W, y < ∑ y ∈ V, y → ∑ y ∈ U, y < ∑ y ∈ V, y := by
    intro n
    induction n with
    | zero =>
      intro W hW hWc hn hlt
      have hUW : U ⊆ W := 𝕭.mp (𝔱.mp hn)
      have : U = W := 𝓣 hUW (by omega)
      rw [this]; exact hlt
    | succ n ih =>
      intro W hW hWc hn hlt
      obtain ⟨b, hb⟩ := 𝒽.mp (show 0 < (U \ W).card by omega)
      obtain ⟨hbU, hbW⟩ := 𝒬.mp hb
      have hWU : (W \ U).card = (U \ W).card := by
        have h1 := 𝓵 W U
        have h2 := 𝓵 U W
        rw [𝕼] at h2
        omega
      obtain ⟨a, ha⟩ := 𝒽.mp (show 0 < (W \ U).card by omega)
      obtain ⟨haW, haU⟩ := 𝒬.mp ha
      have hbe : b ∉ W.erase a := fun h => hbW (𝒴 h)
      have hW'sub : insert b (W.erase a) ⊆ B := by
        intro z hz
        rcases 𝒺.mp hz with rfl | hz
        · exact hU hbU
        · exact hW (𝒴 hz)
      have hW'c : (insert b (W.erase a)).card = κ := by
        rw [𝒪 hbe, 𝒹 haW]; omega
      have hW's : ∑ y ∈ insert b (W.erase a), y + a = ∑ y ∈ W, y + b := by
        rw [𝓚 hbe]
        have := 𝓹 W (fun y => y) haW
        omega
      have hn' : (U \ insert b (W.erase a)).card = n := by
        have : U \ insert b (W.erase a) = (U \ W).erase b := by
          ext z
          simp only [𝒬, 𝒺, 𝓉, not_or, not_and]
          constructor
          · rintro ⟨h1, h2, h3⟩
            refine ⟨h2, h1, fun h4 => ?_⟩
            exact h3 (fun h5 => haU (h5 ▸ h1)) h4
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h2, h1, fun _ h5 => h3 h5⟩
        rw [this, 𝒹 hb]; omega
      by_cases hlt' : ∑ y ∈ insert b (W.erase a), y < ∑ y ∈ V, y
      · exact ih _ hW'sub hW'c hn' hlt'
      · exfalso
        have hba := hdiam a (hW haW) b (hU hbU)
        have hres : (∑ y ∈ insert b (W.erase a), y) % δ = (κ * c) % δ := by
          rw [sum_mod (fun y hy => hcl y (hW'sub hy)), hW'c]
        have hdvd : δ ∣ ∑ y ∈ insert b (W.erase a), y - ∑ y ∈ V, y :=
          (𝔕 (by omega)).mp (hresV.trans hres.symm)
        obtain ⟨i, hi⟩ := hdvd
        have hiJ : i < J := by
          by_contra hcon
          have := 𝒥 δ (𝕇 hcon)
          rw [𝓊 δ J] at this
          omega
        refine sep hadm ht habs (X := V) (Y := insert b (W.erase a)) (hV.trans hB)
          (hW'sub.trans hB) (by omega) hiJ ?_
        rw [𝓊 i δ, ← hi]; omega
  obtain ⟨W, hWV, hWc⟩ := 𝒳 (show κ ≤ V.card by omega)
  have hlt : ∑ y ∈ W, y < ∑ y ∈ V, y := by
    have h1 := 𝔘 (f := fun y => y) hWV
    obtain ⟨z, hz⟩ := 𝒽.mp (show 0 < (V \ W).card by
      have := 𝓐 hWV; omega)
    have h2 : 1 ≤ ∑ y ∈ V \ W, y :=
      (hBA z (hV (𝒬.mp hz).1)).trans
        (𝓒 (f := fun y => y) (fun _ _ => 𝒼 _) hz)
    omega
  exact key _ W (hWV.trans hV) hWc rfl hlt

lemma log_half {h δ : ℕ} (hh : 1 ≤ h) (h2 : 2 * h ≤ δ) : Nat.log 2 h + 1 ≤ Nat.log 2 δ := by
  rw [← Nat.log_mul_base (by norm_num) (by omega)]
  exact Nat.log_mono_right (by omega)

section L7

variable {A : Finset ℕ} {N s ρ η Jst nst Cmax tmax : ℕ}

lemma main_lemma
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (hAN : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N) (hρ : 1 ≤ ρ) (hNJ : N ≤ ρ * Jst) (hJ8 : 8 ≤ Jst)
    (hη1 : 1 ≤ η) (hη : 8 * (16 * ρ * ρ + 1) * η ≤ Jst)
    (hn1 : (N / η + 1) * (2 * ρ) * (4 * (2 * ρ) * ρ * (16 * ρ * ρ + 1)) + 2 * ρ ≤ nst)
    (hts : tmax + 2 * ρ ≤ s) (hsk : s + 4 * ρ + Cmax ≤ A.card)
    (hkn : 2 * ρ * nst + Cmax < A.card)
    
    (hFew : ∀ (C : Finset ℕ) (t x0 δ J : ℕ), C ⊆ A → 1 ≤ δ →
      (∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ) →
      N ≤ ρ * J → t + 1 ≤ s → s + 2 * ρ ≤ (A \ C).card →
      ((A \ C).image (· % δ)).card < 2 * ρ)
    (hSmall : ∀ (C : Finset ℕ) (t x0 δ J e₁ e₂ : ℕ), C ⊆ A → 1 ≤ δ →
      (∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ) →
      N ≤ ρ * J → t + 2 * ρ ≤ s → s + 4 * ρ ≤ (A \ C).card →
      e₁ ∈ A \ C → e₂ ∈ A \ C → e₁ % δ ≠ e₂ % δ →
      2 * ρ - 1 ≤ ((A \ C).filter (fun y => y % δ = e₁ % δ)).card →
      2 * ρ - 1 ≤ ((A \ C).filter (fun y => y % δ = e₂ % δ)).card →
      δ < 2 * ρ * Nat.gcd δ (max e₁ e₂ - min e₁ e₂))
    
    (hMerge : ∀ (C : Finset ℕ) (t x0 δ J : ℕ) (E₁ E₂ : Finset ℕ) (e₁ e₂ h o w : ℕ), 1 ≤ δ →
      (∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ) →
      E₁ ⊆ A \ C → E₂ ⊆ A \ C → (∀ y ∈ E₁, y % δ = e₁ % δ) → (∀ y ∈ E₂, y % δ = e₂ % δ) →
      e₁ % δ ≠ e₂ % δ → h = Nat.gcd δ (max e₁ e₂ - min e₁ e₂) → δ = o * h →
      E₁.card = o - 1 → E₂.card = o - 1 →
      (∀ y ∈ E₁ ∪ E₂, ∀ y' ∈ E₁ ∪ E₂, y' ≤ y + w) → (o - 1) * w ≤ (J - 1) * δ →
      ∃ x0' : ℕ, ∀ j, j < ((J - 1) * δ - (o - 1) * w) / h →
        ∃ T : Finset ℕ, T ⊆ C ∪ E₁ ∪ E₂ ∧ T.card = t + (o - 1) ∧ ∑ x ∈ T, x = x0' + j * h)
    (hMsize : ∀ (δ J h o w : ℕ), δ = o * h → 1 ≤ h → 4 * ((o - 1) * w) ≤ J * δ → 8 ≤ J →
      2 ≤ o → J ≤ ((J - 1) * δ - (o - 1) * w) / h)
    
    (hHeavy : ∀ (C : Finset ℕ) (t x0 δ J nc : ℕ), C ⊆ A → 1 ≤ t → 1 ≤ δ →
      (∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ) →
      N ≤ ρ * J → 8 * (16 * ρ * ρ + 1) * η ≤ J → ((A \ C).image (· % δ)).card ≤ nc →
      ∃ H : Finset ℕ, H ⊆ A \ C ∧ (∀ y ∈ H, ∀ y' ∈ H, 4 * y' ≤ 4 * y + J) ∧
        ((A \ C) \ H).card ≤ (N / η + 1) * nc * (δ * (16 * ρ * ρ + 1))) :
    ∀ δ : ℕ, ∀ (C : Finset ℕ) (t x0 J : ℕ), C ⊆ A → 1 ≤ t → 1 ≤ δ →
      (∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ) →
      Jst ≤ J → C.card + 2 * (2 * ρ) * Nat.log 2 δ ≤ Cmax → t + 2 * ρ * Nat.log 2 δ ≤ tmax →
      ∃ q : ℕ, 1 ≤ q ∧ ∃ B : Finset ℕ, B ⊆ A ∧
        (A \ B).card ≤ Cmax + 2 * ρ * nst +
          (N / η + 1) * (2 * ρ) * (4 * (2 * ρ) * ρ * (16 * ρ * ρ + 1)) ∧
        (∀ a ∈ B, ∀ b ∈ B, a % q = b % q) ∧
        ∀ κ : ℕ, 1 ≤ κ → ∀ U V : Finset ℕ, U ⊆ B → V ⊆ B → U.card = κ → V.card = κ + q →
          ∑ y ∈ U, y < ∑ y ∈ V, y := by
  intro δ
  induction δ using 𝓔 with
  | _ δ ih =>
    intro C t x0 J hC ht hδ habs hJ hCm htm
    have hNJ' : N ≤ ρ * J := hNJ.trans (𝒥 ρ hJ)
    have hηJ : 8 * (16 * ρ * ρ + 1) * η ≤ J := hη.trans hJ
    have hDcard : (A \ C).card + C.card = A.card := 𝓐 hC
    have habs' : ∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T ⊆ A ∧ T.card = t ∧
        ∑ x ∈ T, x = x0 + j * δ := fun j hj => by
      obtain ⟨T, h1, h2, h3⟩ := habs j hj
      exact ⟨T, h1, h1.trans hC, h2, h3⟩
    have hfew := hFew C t x0 δ J hC hδ habs hNJ' (by omega) (by omega)
    obtain ⟨H, hHD, hHdiam, hHc⟩ := hHeavy C t x0 δ J (2 * ρ) hC ht hδ habs hNJ' hηJ hfew.le
    
    have hK3 : δ ≤ 4 * (2 * ρ) * ρ → ((A \ C) \ H).card ≤
        (N / η + 1) * (2 * ρ) * (4 * (2 * ρ) * ρ * (16 * ρ * ρ + 1)) := fun hδΔ =>
      hHc.trans (𝒥 _ (𝒦 _ hδΔ))
    by_cases hcase : ∃ e₁ ∈ A \ C, ∃ e₂ ∈ A \ C, e₁ % δ ≠ e₂ % δ ∧
        nst ≤ ((A \ C).filter (fun y => y % δ = e₁ % δ)).card ∧
        nst ≤ ((A \ C).filter (fun y => y % δ = e₂ % δ)).card
    · 
      obtain ⟨e₁, he₁, e₂, he₂, hne, hb₁, hb₂⟩ := hcase
      obtain ⟨h, hh⟩ : ∃ h, h = Nat.gcd δ (max e₁ e₂ - min e₁ e₂) := ⟨_, rfl⟩
      have hhδ : h ∣ δ := hh ▸ Nat.gcd_dvd_left _ _
      have hh1 : 1 ≤ h := Nat.pos_of_dvd_of_pos hhδ hδ
      obtain ⟨o, ho⟩ : ∃ o, δ = o * h := by
        obtain ⟨o, ho⟩ := hhδ
        exact ⟨o, by rw [ho, 𝓊]⟩
      have hsm := hSmall C t x0 δ J e₁ e₂ hC hδ habs hNJ' (by omega) (by omega) he₁ he₂ hne
        (by omega) (by omega)
      rw [← hh] at hsm
      have hoK : o < 2 * ρ := by
        rw [ho] at hsm
        exact Nat.lt_of_mul_lt_mul_right hsm
      have ho2 : 2 ≤ o := by
        by_contra hcon
        have ho1 : o = 1 := by
          rcases 𝔌 o 1 with h0 | h0
          · have : o = 0 := by omega
            rw [this] at ho; omega
          · omega
        rw [ho1, 𝕘] at ho
        have hdvd : δ ∣ max e₁ e₂ - min e₁ e₂ := by
          rw [ho, hh]; exact 𝕃 _ _
        rcases 𝕕 e₁ e₂ with hle | hle
        · rw [max_eq_right hle, min_eq_left hle] at hdvd
          exact hne ((𝔕 hle).mpr hdvd)
        · rw [max_eq_left hle, min_eq_right hle] at hdvd
          exact hne ((𝔕 hle).mpr hdvd).symm
      
      have hsel : ∃ (E₁ E₂ : Finset ℕ) (w : ℕ), E₁ ⊆ A \ C ∧ E₂ ⊆ A \ C ∧
          (∀ y ∈ E₁, y % δ = e₁ % δ) ∧ (∀ y ∈ E₂, y % δ = e₂ % δ) ∧
          E₁.card = o - 1 ∧ E₂.card = o - 1 ∧
          (∀ y ∈ E₁ ∪ E₂, ∀ y' ∈ E₁ ∪ E₂, y' ≤ y + w) ∧ 4 * ((o - 1) * w) ≤ J * δ := by
        by_cases hbig : 4 * ((2 * ρ) * N) ≤ J * δ
        · obtain ⟨E₁, hE₁, hc₁⟩ := 𝒳
            (show o - 1 ≤ ((A \ C).filter (fun y => y % δ = e₁ % δ)).card by omega)
          obtain ⟨E₂, hE₂, hc₂⟩ := 𝒳
            (show o - 1 ≤ ((A \ C).filter (fun y => y % δ = e₂ % δ)).card by omega)
          refine ⟨E₁, E₂, N, fun y hy => (𝒡.mp (hE₁ hy)).1,
            fun y hy => (𝒡.mp (hE₂ hy)).1,
            fun y hy => (𝒡.mp (hE₁ hy)).2,
            fun y hy => (𝒡.mp (hE₂ hy)).2, hc₁, hc₂, ?_, ?_⟩
          · intro y _ y' hy'
            have hy'A : y' ∈ A := by
              rcases 𝒻.mp hy' with h' | h'
              · exact (𝒬.mp (𝒡.mp (hE₁ h')).1).1
              · exact (𝒬.mp (𝒡.mp (hE₂ h')).1).1
            have := (hAN y' hy'A).2
            omega
          · have : (o - 1) * N ≤ (2 * ρ) * N := 𝒦 N (by omega)
            omega
        · 
          have hδΔ : δ ≤ 4 * (2 * ρ) * ρ := by
            by_contra hcon
            have h1 : 4 * (2 * ρ) * ρ * J ≤ δ * J := 𝒦 J (by omega)
            have h2 : 4 * (2 * ρ) * N ≤ 4 * (2 * ρ) * (ρ * J) := 𝒥 _ hNJ'
            have h3 : 4 * (2 * ρ) * (ρ * J) = 4 * (2 * ρ) * ρ * J := by ring
            have h4 : δ * J = J * δ := 𝓊 _ _
            have h5 : 4 * ((2 * ρ) * N) = 4 * (2 * ρ) * N := by ring
            omega
          have hk3 := hK3 hδΔ
          have hcl : ∀ e : ℕ, nst ≤ ((A \ C).filter (fun y => y % δ = e % δ)).card →
              o - 1 ≤ (((A \ C).filter (fun y => y % δ = e % δ)) ∩ H).card := by
            intro e hbe
            have h1 := 𝓵 ((A \ C).filter (fun y => y % δ = e % δ)) H
            have h2 : (((A \ C).filter (fun y => y % δ = e % δ)) \ H).card ≤ ((A \ C) \ H).card := 𝒤 (𝔣 (𝓌 _ _) subset_rfl)
            omega
          obtain ⟨E₁, hE₁, hc₁⟩ := 𝒳 (hcl e₁ hb₁)
          obtain ⟨E₂, hE₂, hc₂⟩ := 𝒳 (hcl e₂ hb₂)
          have hEH : ∀ y ∈ E₁ ∪ E₂, y ∈ H := by
            intro y hy
            rcases 𝒻.mp hy with h' | h'
            · exact (𝓜.mp (hE₁ h')).2
            · exact (𝓜.mp (hE₂ h')).2
          refine ⟨E₁, E₂, J / 4,
            fun y hy => (𝒡.mp (𝓜.mp (hE₁ hy)).1).1,
            fun y hy => (𝒡.mp (𝓜.mp (hE₂ hy)).1).1,
            fun y hy => (𝒡.mp (𝓜.mp (hE₁ hy)).1).2,
            fun y hy => (𝒡.mp (𝓜.mp (hE₂ hy)).1).2, hc₁, hc₂, ?_, ?_⟩
          · intro y hy y' hy'
            have := hHdiam y (hEH y hy) y' (hEH y' hy')
            omega
          · have hoδ : o ≤ δ := by rw [ho]; exact 𝔊 o hh1
            have h1 : (o - 1) * (J / 4) ≤ δ * (J / 4) := 𝒦 _ (by omega)
            have h2 : 4 * (δ * (J / 4)) ≤ J * δ := by
              have e1 := 𝒥 δ (𝓿 J 4)
              have e2 : 4 * (δ * (J / 4)) = δ * (4 * (J / 4)) := by ring
              have e3 : δ * J = J * δ := 𝓊 _ _
              omega
            omega
      obtain ⟨E₁, E₂, w, hE₁, hE₂, hr₁, hr₂, hc₁, hc₂, hw, hw4⟩ := hsel
      have hJ1 : (o - 1) * w ≤ (J - 1) * δ := by
        have h1 : 8 * ((J - 1) * δ) ≥ 7 * (J * δ) := by
          obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
          simp only [𝔗]
          have e1 : 7 * δ ≤ J' * δ := 𝒦 δ (by omega)
          have e2 : (J' + 1) * δ = J' * δ + δ := by ring
          omega
        omega
      obtain ⟨x0', habsN⟩ := hMerge C t x0 δ J E₁ E₂ e₁ e₂ h o w hδ habs hE₁ hE₂ hr₁ hr₂ hne hh ho
        hc₁ hc₂ hw hJ1
      have hsize := hMsize δ J h o w ho hh1 hw4 (by omega) ho2
      have hsubA : ∀ {Z : Finset ℕ}, Z ⊆ A \ C → Z ⊆ A :=
        fun hZ z hz => (𝒬.mp (hZ hz)).1
      have hC' : C ∪ E₁ ∪ E₂ ⊆ A := 𝒿 (𝒿 hC (hsubA hE₁)) (hsubA hE₂)
      have hC'card : (C ∪ E₁ ∪ E₂).card ≤ C.card + 2 * (o - 1) := by
        have h1 := 𝓇 (C ∪ E₁) E₂
        have h2 := 𝓇 C E₁
        omega
      have h2h : 2 * h ≤ δ := by rw [ho]; exact 𝒦 h ho2
      have hlog := log_half hh1 h2h
      have hmul1 : 2 * (2 * ρ) * (Nat.log 2 h + 1) ≤ 2 * (2 * ρ) * Nat.log 2 δ := 𝒥 _ hlog
      have hmul2 : 2 * ρ * (Nat.log 2 h + 1) ≤ 2 * ρ * Nat.log 2 δ := 𝒥 _ hlog
      exact ih h (by omega) (C ∪ E₁ ∪ E₂) (t + (o - 1)) x0'
        (((J - 1) * δ - (o - 1) * w) / h) hC' (by omega) hh1 habsN (by omega)
        (by rw [𝓯] at hmul1; omega) (by rw [𝓯] at hmul2; omega)
    · 
      push Not at hcase
      have hex : ∃ e ∈ A \ C, nst ≤ ((A \ C).filter (fun y => y % δ = e % δ)).card := by
        by_contra hcon
        push Not at hcon
        have h1 := 𝔚 (f := fun y => y % δ) (A \ C) nst (by
          intro r hr
          obtain ⟨e, he, rfl⟩ := 𝒝.mp hr
          exact (hcon e he).le)
        have h2 : nst * ((A \ C).image (· % δ)).card ≤ nst * (2 * ρ) := 𝒥 _ hfew.le
        have h3 : nst * (2 * ρ) = 2 * ρ * nst := 𝓊 _ _
        omega
      obtain ⟨e, he, hbe⟩ := hex
      
      have hother : ((A \ C).filter (fun y => ¬ y % δ = e % δ)).card ≤ nst * (2 * ρ) := by
        have h1 := 𝔚 (f := fun y => y % δ)
          ((A \ C).filter (fun y => ¬ y % δ = e % δ)) nst (by
          intro r hr
          obtain ⟨e', he', rfl⟩ := 𝒝.mp hr
          obtain ⟨he'D, he'ne⟩ := 𝒡.mp he'
          by_contra hcon
          have hbig' : nst ≤ ((A \ C).filter (fun y => y % δ = e' % δ)).card := by
            refine le_trans (Nat.le_of_not_le hcon) (𝒤 ?_)
            intro y hy
            obtain ⟨hy1, hy2⟩ := 𝒡.mp hy
            exact 𝒡.mpr ⟨(𝒡.mp hy1).1, hy2⟩
          have := hcase e he e' he'D (fun h => he'ne h.symm) hbe
          omega)
        have h2 : (((A \ C).filter (fun y => ¬ y % δ = e % δ)).image (fun y => y % δ)).card ≤
            ((A \ C).image (· % δ)).card := 𝒤 (𝓖 (𝓌 _ _))
        have h3 : nst * (((A \ C).filter (fun y => ¬ y % δ = e % δ)).image
            (fun y => y % δ)).card ≤ nst * (2 * ρ) := 𝒥 _ (by omega)
        omega
      
      have hfin : ∃ B : Finset ℕ, B ⊆ (A \ C).filter (fun y => y % δ = e % δ) ∧
          (∀ y ∈ B, ∀ y' ∈ B, y' ≤ y + J * δ) ∧
          (((A \ C).filter (fun y => y % δ = e % δ)) \ B).card ≤
            (N / η + 1) * (2 * ρ) * (4 * (2 * ρ) * ρ * (16 * ρ * ρ + 1)) := by
        by_cases hbig : N ≤ J * δ
        · refine ⟨_, subset_rfl, ?_, by simp⟩
          intro y _ y' hy'
          have := (hAN y' (𝒬.mp (𝒡.mp hy').1).1).2
          omega
        · have hδΔ : δ ≤ 4 * (2 * ρ) * ρ := by
            by_contra hcon
            have h0 : ρ ≤ 4 * (2 * ρ) * ρ := 𝔍 ρ (by omega)
            have h1 : ρ * J ≤ δ * J := 𝒦 J (by omega)
            have h4 : δ * J = J * δ := 𝓊 _ _
            omega
          refine ⟨((A \ C).filter (fun y => y % δ = e % δ)) ∩ H, 𝕻, ?_, ?_⟩
          · intro y hy y' hy'
            have := hHdiam y (𝓜.mp hy).2 y' (𝓜.mp hy').2
            have h1 : J ≤ J * δ := 𝔊 J hδ
            omega
          · rw [𝕬]
            exact (𝒤 (𝔣 (𝓌 _ _)
              subset_rfl)).trans (hK3 hδΔ)
      obtain ⟨B, hB1, hBdiam, hBc⟩ := hfin
      have hBD : B ⊆ A \ C := hB1.trans (𝓌 _ _)
      refine ⟨δ, hδ, B, fun y hy => (𝒬.mp (hBD hy)).1, ?_, ?_, ?_⟩
      · have hsub : A \ B ⊆ C ∪ ((A \ C).filter (fun y => ¬ y % δ = e % δ)) ∪
            (((A \ C).filter (fun y => y % δ = e % δ)) \ B) := by
          intro y hy
          obtain ⟨hyA, hyB⟩ := 𝒬.mp hy
          by_cases hyC : y ∈ C
          · exact 𝓗 _ (𝓗 _ hyC)
          · by_cases hye : y % δ = e % δ
            · exact 𝓛 _ (𝒬.mpr
                ⟨𝒡.mpr ⟨𝒬.mpr ⟨hyA, hyC⟩, hye⟩, hyB⟩)
            · exact 𝓗 _ (𝓛 _
                (𝒡.mpr ⟨𝒬.mpr ⟨hyA, hyC⟩, hye⟩))
        have h1 := 𝒤 hsub
        have h2 := 𝓇 (C ∪ ((A \ C).filter (fun y => ¬ y % δ = e % δ)))
          (((A \ C).filter (fun y => y % δ = e % δ)) \ B)
        have h3 := 𝓇 C ((A \ C).filter (fun y => ¬ y % δ = e % δ))
        have h4 : nst * (2 * ρ) = 2 * ρ * nst := 𝓊 _ _
        omega
      · intro a ha b hb
        rw [(𝒡.mp (hB1 ha)).2, (𝒡.mp (hB1 hb)).2]
      · intro κ hκ U V hU hV hUc hVc
        exact ord_class hadm (fun x hx => (hAN x hx).1) ht hδ habs' hBD
          (fun y hy => (𝒡.mp (hB1 hy)).2) hBdiam hκ hδ (Dvd.intro _ rfl)
          hU hV hUc hVc

end L7

lemma sq_le_two_pow : ∀ m : ℕ, 4 ≤ m → m * m ≤ 2 ^ m := by
  intro m hm
  induction m, hm using 𝓦 with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    nlinarith

lemma log_small {Q k : ℕ} (hQ : Q * Q ≤ k) (hk : 16 ≤ k) : Q * Nat.log 2 k ≤ k := by
  have hm : Nat.log 2 k * Nat.log 2 k ≤ k := by
    rcases 𝔌 (Nat.log 2 k) 4 with h | h
    · have : Nat.log 2 k * Nat.log 2 k ≤ 3 * 3 := 𝓂 (by omega) (by omega)
      omega
    · exact (sq_le_two_pow _ h).trans (Nat.pow_log_le_self 2 (by omega))
  have h1 : (Q * Nat.log 2 k) * (Q * Nat.log 2 k) ≤ k * k := by
    calc (Q * Nat.log 2 k) * (Q * Nat.log 2 k)
        = (Q * Q) * (Nat.log 2 k * Nat.log 2 k) := by ring
      _ ≤ k * k := 𝓂 hQ hm
  exact Nat.mul_self_le_mul_self_iff.mp h1

namespace OMA.DF.Merge

lemma sum_mod (R : Finset ℕ) (δ e : ℕ) (h : ∀ y ∈ R, y % δ = e % δ) :
    (δ : ℤ) ∣ ((∑ y ∈ R, y : ℕ) : ℤ) - R.card * e := by
  have hrw : ((∑ y ∈ R, y : ℕ) : ℤ) - R.card * e = ∑ y ∈ R, ((y : ℤ) - e) := by
    rw [𝕢, 𝒸, nsmul_eq_mul]
    push_cast
    ring
  rw [hrw]
  refine 𝖄 fun y hy => ?_
  have h1 : (δ : ℤ) ∣ (e : ℤ) - y := (Nat.modEq_iff_dvd).mp (h y hy)
  exact (dvd_sub_comm).mp h1

lemma mix {E₁ E₂ : Finset ℕ} {δ e₁ e₂ n r : ℕ}
    (h₁ : ∀ y ∈ E₁, y % δ = e₁ % δ) (h₂ : ∀ y ∈ E₂, y % δ = e₂ % δ) (hne : e₁ % δ ≠ e₂ % δ)
    (hr : r ≤ n) (hc₁ : n - r ≤ E₁.card) (hc₂ : r ≤ E₂.card) :
    ∃ Z : Finset ℕ, Z ⊆ E₁ ∪ E₂ ∧ Z.card = n ∧
      (δ : ℤ) ∣ ((∑ y ∈ Z, y : ℕ) : ℤ) - (n * e₁ + r * ((e₂ : ℤ) - e₁)) := by
  obtain ⟨R₁, hR₁, hR₁c⟩ := 𝒳 hc₁
  obtain ⟨R₂, hR₂, hR₂c⟩ := 𝒳 hc₂
  have hdisj : Disjoint R₁ R₂ := by
    refine 𝒱.mpr fun y hy1 hy2 => hne ?_
    rw [← h₁ y (hR₁ hy1), ← h₂ y (hR₂ hy2)]
  refine ⟨R₁ ∪ R₂, 𝕠 hR₁ hR₂, ?_, ?_⟩
  · rw [𝒧 hdisj, hR₁c, hR₂c]
    omega
  · have d1 := sum_mod R₁ δ e₁ (fun y hy => h₁ y (hR₁ hy))
    have d2 := sum_mod R₂ δ e₂ (fun y hy => h₂ y (hR₂ hy))
    rw [hR₁c, 𝔭 hr] at d1
    rw [hR₂c] at d2
    have d3 := dvd_add d1 d2
    rw [𝓃 hdisj]
    have e : ((∑ y ∈ R₁, y + ∑ y ∈ R₂, y : ℕ) : ℤ) - (n * e₁ + r * ((e₂ : ℤ) - e₁)) =
        ((∑ y ∈ R₁, y : ℕ) : ℤ) - ((n : ℤ) - r) * e₁ + (((∑ y ∈ R₂, y : ℕ) : ℤ) - r * e₂) := by
      push_cast
      ring
    rw [e]
    exact d3

lemma natAbs_sub (e₁ e₂ : ℕ) : ((e₂ : ℤ) - e₁).natAbs = max e₁ e₂ - min e₁ e₂ := by
  rcases le_total e₁ e₂ with h | h
  · rw [max_eq_right h, min_eq_left h]
    omega
  · rw [max_eq_left h, min_eq_right h]
    omega

lemma bez {δ o h : ℕ} {g : ℤ} (ho : δ = o * h) (hh : h = Nat.gcd δ g.natAbs) (hδ : 1 ≤ δ)
    {m : ℤ} (hm : (h : ℤ) ∣ m) : ∃ r : ℕ, r < o ∧ (δ : ℤ) ∣ m - r * g := by
  have ho0 : 0 < o := by
    rcases 𝔖 o with h0 | h0
    · rw [h0, 𝕑] at ho
      omega
    · exact h0
  obtain ⟨m', rfl⟩ := hm
  have hgd : (h : ℤ) ∣ g := by
    rw [hh]
    exact 𝕌.mpr (𝕃 _ _)
  obtain ⟨g'', hg⟩ := hgd
  have hbez : (h : ℤ) = δ * 𝕝 δ g + g * 𝔉 δ g := by
    rw [← Int.gcd_eq_gcd_ab (δ : ℤ) g, hh]
    simp [Int.gcd]
  have hδ' : (δ : ℤ) = o * h := by exact_mod_cast ho
  have hoZ : (0 : ℤ) < o := by exact_mod_cast ho0
  have hq := 𝔳 (m' * 𝔉 δ g) (o                            : ℤ)
  have hr0 := 𝕍 (m' * 𝔉 δ g) (ne_of_gt hoZ)
  have hr1 := 𝕂 (m' * 𝔉 δ g) hoZ
  refine ⟨((m' * 𝔉 δ g) % (o : ℤ)).toNat, by omega,
    ⟨𝕝 δ g * m' + g'' * ((m' * 𝔉 δ g) / (o               : ℤ)), ?_⟩⟩
  rw [𝓥 hr0]
  linear_combination m' * hbez - g * hq + (o * ((m' * 𝔉 δ g) / (o : ℤ))) * hg -
    (g'' * ((m' * 𝔉 δ g) / (o : ℤ))) * hδ'

theorem merge {A C : Finset ℕ} {t x0 δ J : ℕ} (hδ : 1 ≤ δ)
    (habs : ∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ)
    {E₁ E₂ : Finset ℕ} (hE₁ : E₁ ⊆ A \ C) (hE₂ : E₂ ⊆ A \ C) {e₁ e₂ : ℕ}
    (h₁ : ∀ y ∈ E₁, y % δ = e₁ % δ) (h₂ : ∀ y ∈ E₂, y % δ = e₂ % δ) (hne : e₁ % δ ≠ e₂ % δ)
    {h o w : ℕ} (hh : h = Nat.gcd δ (max e₁ e₂ - min e₁ e₂)) (ho : δ = o * h)
    (hc₁ : E₁.card = o - 1) (hc₂ : E₂.card = o - 1)
    (hw : ∀ y ∈ E₁ ∪ E₂, ∀ y' ∈ E₁ ∪ E₂, y' ≤ y + w) (hJ : (o - 1) * w ≤ (J - 1) * δ) :
    ∃ x0' : ℕ, ∀ j, j < ((J - 1) * δ - (o - 1) * w) / h →
      ∃ T : Finset ℕ, T ⊆ C ∪ E₁ ∪ E₂ ∧ T.card = t + (o - 1) ∧ ∑ x ∈ T, x = x0' + j * h := by
  have hh' : h = Nat.gcd δ ((e₂ : ℤ) - e₁).natAbs := by rw [natAbs_sub]; exact hh
  have hh0 : 0 < h := by
    rw [hh]
    exact 𝔩 _ (by omega)
  obtain ⟨n, hn⟩ : ∃ n, o - 1 = n := ⟨_, rfl⟩
  rw [hn] at hc₁ hc₂ hJ ⊢
  obtain ⟨m, hm⟩ : ∃ m, ∀ y ∈ E₁ ∪ E₂, m ≤ y ∧ y ≤ m + w := by
    rcases (E₁ ∪ E₂).eq_empty_or_nonempty with he | hne'
    · exact ⟨0, by simp [he]⟩
    · exact ⟨(E₁ ∪ E₂).min' hne', fun y hy =>
        ⟨𝓆 _ _ hy, hw _ (𝓡 _ _) y hy⟩⟩
  have hwin : ∀ Z : Finset ℕ, Z ⊆ E₁ ∪ E₂ → Z.card = n →
      n * m ≤ ∑ y ∈ Z, y ∧ ∑ y ∈ Z, y ≤ n * m + n * w := by
    intro Z hZ hc
    constructor
    · have := 𝔧 Z (fun y => y) m (fun y hy => (hm y (hZ hy)).1)
      rw [hc, smul_eq_mul] at this
      exact this
    · have := 𝔀 Z (fun y => y) (m + w) (fun y hy => (hm y (hZ hy)).2)
      rw [hc, smul_eq_mul, 𝓯] at this
      exact this
  obtain ⟨lo, hlo⟩ : ∃ lo, x0 + n * m + n * w = lo := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℤ, ((x0 : ℤ) + n * e₁ - lo) % (h : ℤ) = ε := ⟨_, rfl⟩
  have hhZ : (0 : ℤ) < h := by exact_mod_cast hh0
  have hε0 : 0 ≤ ε := by rw [← hε]; exact 𝕍 _ (ne_of_gt hhZ)
  have hε1 : ε < h := by rw [← hε]; exact 𝕂 _ hhZ
  have hεdiv := 𝔳 ((x0                     : ℤ) + n * e₁ - lo) (h : ℤ)
  rw [hε] at hεdiv
  refine ⟨lo + ε.toNat, fun j hj => ?_⟩
  have hεn : ((ε.toNat : ℕ) : ℤ) = ε := 𝓥 hε0
  have hεlt : ε.toNat < h := by omega
  
  have hcls : (h : ℤ) ∣ ((lo + ε.toNat + j * h : ℕ) : ℤ) - ((x0 : ℤ) + n * e₁) :=
    ⟨(j : ℤ) - ((x0 : ℤ) + n * e₁ - lo) / (h : ℤ), by
      push_cast
      rw [hεn]
      linear_combination hεdiv⟩
  obtain ⟨r, hr, hrdvd⟩ := bez ho hh' hδ hcls
  obtain ⟨Z, hZ, hZc, hZdvd⟩ := mix (n := n) (r := r) h₁ h₂ hne (by omega) (by omega) (by omega)
  have hZw := hwin Z hZ hZc
  have hdvdZ : (δ : ℤ) ∣ ((lo + ε.toNat + j * h : ℕ) : ℤ) - ((x0 + ∑ y ∈ Z, y : ℕ) : ℤ) := by
    have := dvd_sub hrdvd hZdvd
    have e : ((lo + ε.toNat + j * h : ℕ) : ℤ) - ((x0 + ∑ y ∈ Z, y : ℕ) : ℤ) =
        ((lo + ε.toNat + j * h : ℕ) : ℤ) - ((x0 : ℤ) + n * e₁) - r * ((e₂ : ℤ) - e₁) -
          (((∑ y ∈ Z, y : ℕ) : ℤ) - (n * e₁ + r * ((e₂ : ℤ) - e₁))) := by
      push_cast
      ring
    rw [e]
    exact this
  have hlow : x0 + ∑ y ∈ Z, y ≤ lo + ε.toNat + j * h := by
    have := hZw.2
    have : 0 ≤ j * h := 𝒼 _
    omega
  have hJ' : ((J - 1) * δ - n * w) / h * h ≤ (J - 1) * δ - n * w := 𝔓 _ _
  have hjh : (j + 1) * h ≤ ((J - 1) * δ - n * w) / h * h := 𝒦 h hj
  rw [𝓾] at hjh
  have hup : lo + ε.toNat + j * h ≤ x0 + ∑ y ∈ Z, y + (J - 1) * δ := by
    have := hZw.1
    omega
  have hdvdN : δ ∣ lo + ε.toNat + j * h - (x0 + ∑ y ∈ Z, y) := by
    have := hdvdZ
    rw [← 𝔭 hlow] at this
    exact Int.natCast_dvd_natCast.mp this
  obtain ⟨i, hi⟩ := hdvdN
  have hJpos : 1 ≤ J := by
    by_contra hJ0
    have hJz : J - 1 = 0 := by omega
    rw [hJz, 𝕑, Nat.zero_sub, Nat.zero_div] at hj
    omega
  have hiJ : i < J := by
    have h1 : δ * i ≤ (J - 1) * δ := by omega
    rw [𝓊] at h1
    have := Nat.le_of_mul_le_mul_right h1 (by omega : 0 < δ)
    omega
  obtain ⟨T, hTC, hTc, hTs⟩ := habs i hiJ
  have hdisj : Disjoint T Z := by
    refine 𝒱.mpr fun y hyT hyZ => ?_
    have hyE : y ∈ A \ C := 𝒿 hE₁ hE₂ (hZ hyZ)
    exact (𝒬.mp hyE).2 (hTC hyT)
  refine ⟨T ∪ Z, ?_, ?_, ?_⟩
  · intro y hy
    rw [𝕡, 𝒻]
    rcases 𝒻.mp hy with hy' | hy'
    · exact Or.inl (hTC hy')
    · exact Or.inr (hZ hy')
  · rw [𝒧 hdisj, hTc, hZc]
  · rw [𝓃 hdisj, hTs]
    have : i * δ = δ * i := 𝓊 _ _
    omega

theorem merge_size {δ J h o w : ℕ} (hδ : 1 ≤ δ) (ho : δ = o * h)
    (hw : 4 * ((o - 1) * w) ≤ J * δ) (hJ : 8 ≤ J) (ho2 : 2 ≤ o) :
    J ≤ ((J - 1) * δ - (o - 1) * w) / h := by
  have hh0 : 0 < h := by
    rcases 𝔖 h with h0 | h0
    · rw [h0, 𝔋] at ho
      omega
    · exact h0
  rw [𝔲 hh0]
  obtain ⟨W, hW⟩ : ∃ W, (o - 1) * w = W := ⟨_, rfl⟩
  rw [hW] at hw ⊢
  have h1 : (J - 1) * δ + δ = J * δ := by
    have : J = (J - 1) + 1 := by omega
    conv_rhs => rw [this, 𝓾]
  have h2 : 2 * h ≤ δ := by
    rw [ho]
    exact 𝒦 h ho2
  have h3 : 8 * δ ≤ J * δ := 𝒦 δ hJ
  have h4 : J * (2 * h) ≤ J * δ := 𝒥 J h2
  have h5 : J * (2 * h) = 2 * (J * h) := by ring
  omega

end OMA.DF.Merge

namespace OMA.DF.Count

lemma sum_mod : type_of% @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1.OMA.DF.Merge.sum_mod := @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1.OMA.DF.Merge.sum_mod

lemma mix : type_of% @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1.OMA.DF.Merge.mix := @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1.OMA.DF.Merge.mix

lemma natAbs_sub : type_of% @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1.OMA.DF.Merge.natAbs_sub := @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1.OMA.DF.Merge.natAbs_sub

theorem count {A C : Finset ℕ} {t x0 δ J N s ρ z : ℕ} (hδ : 1 ≤ δ) (hC : C ⊆ A)
    (habs : ∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ)
    (hs : ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card < 2 * N) (hN : N ≤ ρ * J)
    (𝒵 : Finset (Finset ℕ)) (hZ : ∀ Z ∈ 𝒵, Z ⊆ A \ C ∧ Z.card = z)
    (hsep : ∀ Z ∈ 𝒵, ∀ Z' ∈ 𝒵, Z ≠ Z' → ∀ i, i < J → ∑ x ∈ Z, x ≠ ∑ x ∈ Z', x + i * δ)
    (htz : t + z ≤ s) (hpad : s - t - z + (𝒵.biUnion id).card ≤ (A \ C).card) :
    𝒵.card < 2 * ρ := by
  have hU : 𝒵.biUnion id ⊆ A \ C := 𝓘.mpr fun Z hZm => (hZ Z hZm).1
  obtain ⟨W, hW, hWc⟩ := 𝒳 (s := (A \ C) \ 𝒵.biUnion id)
    (n := s - t - z) (by rw [𝔟 hU]; omega)
  choose! Tf hTf using habs
  have hcard : 𝒵.card * J ≤ ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card := by
    have h := 𝓩 (s := 𝒵 ×ˢ 𝒞 J)
      (t := (A.powersetCard s).image (fun T => ∑ x ∈ T, x))
      (fun p : Finset ℕ × ℕ => x0 + p.2 * δ + ∑ x ∈ p.1, x + ∑ x ∈ W, x) (by
        intro p hp
        rw [𝒾, 𝓏, 𝒜] at hp
        obtain ⟨hT1, hT2, hT3⟩ := hTf p.2 hp.2
        obtain ⟨hZ1, hZ2⟩ := hZ p.1 hp.1
        have hd1 : Disjoint (Tf p.2) p.1 := by
          refine 𝒱.mpr fun y hyT hyZ => ?_
          exact (𝒬.mp (hZ1 hyZ)).2 (hT1 hyT)
        have hd2 : Disjoint (Tf p.2 ∪ p.1) W := by
          refine 𝒱.mpr fun y hy hyW => ?_
          have hyW' := 𝒬.mp (hW hyW)
          rcases 𝒻.mp hy with hy' | hy'
          · exact (𝒬.mp hyW'.1).2 (hT1 hy')
          · exact hyW'.2 (𝔴.mpr ⟨p.1, hp.1, hy'⟩)
        refine 𝒾.mpr (𝒝.mpr ⟨Tf p.2 ∪ p.1 ∪ W,
          𝒨.mpr ⟨?_, ?_⟩, ?_⟩)
        · refine 𝒿 (𝒿 (hT1.trans hC)
            (hZ1.trans 𝓺)) ?_
          exact (hW.trans 𝓺).trans 𝓺
        · rw [𝒧 hd2, 𝒧 hd1, hT2, hZ2,
            hWc]
          omega
        · rw [𝓃 hd2, 𝓃 hd1, hT3]) (by
        intro p hp p' hp' hpp
        rw [𝒾, 𝓏, 𝒜] at hp hp'
        dsimp only at hpp
        by_cases hZZ : p.1 = p'.1
        · refine Prod.ext hZZ ?_
          rw [hZZ] at hpp
          exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < δ) (by omega)
        · exfalso
          rcases le_total p.2 p'.2 with hle | hle
          · have h1 : p.2 * δ ≤ p'.2 * δ := 𝒦 δ hle
            refine hsep p.1 hp.1 p'.1 hp'.1 hZZ (p'.2 - p.2) (by omega) ?_
            rw [𝕗]
            omega
          · have h1 : p'.2 * δ ≤ p.2 * δ := 𝒦 δ hle
            refine hsep p'.1 hp'.1 p.1 hp.1 (Ne.symm hZZ) (p.2 - p'.2) (by omega) ?_
            rw [𝕗]
            omega)
    rw [𝔐, 𝒯] at h
    exact h
  by_contra hcon
  have h1 : 2 * ρ * J ≤ 𝒵.card * J := 𝒦 J (by omega)
  have h2 : 2 * N ≤ 2 * (ρ * J) := 𝒥 2 hN
  have h3 : 2 * ρ * J = 2 * (ρ * J) := 𝕏 _ _ _
  omega

theorem few_classes {A C : Finset ℕ} {t x0 δ J N s ρ : ℕ} (hC : C ⊆ A)
    (habs : ∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ)
    (hs : ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card < 2 * N) (hN : N ≤ ρ * J)
    (hδ : 1 ≤ δ) (ht1 : t + 1 ≤ s) (hbig : s + 2 * ρ ≤ (A \ C).card) :
    ((A \ C).image (· % δ)).card < 2 * ρ := by
  by_contra hcon
  obtain ⟨I, hI, hIc⟩ := 𝒳 (by omega :
    2 * ρ ≤ ((A \ C).image (· % δ)).card)
  have hrep : ∀ c ∈ I, ∃ a, a ∈ A \ C ∧ a % δ = c := by
    intro c hc
    obtain ⟨a, ha, hac⟩ := 𝒝.mp (hI hc)
    exact ⟨a, ha, hac⟩
  choose! a ha using hrep
  have hinj : 𝔑 (fun c => ({a c} : Finset ℕ)) (I : Set ℕ) := by
    intro c hc c' hc' hcc
    have h1 : a c = a c' := 𝕫.mp hcc
    rw [← (ha c hc).2, ← (ha c' hc').2, h1]
  have hcard : (I.image (fun c => ({a c} : Finset ℕ))).card = 2 * ρ := by
    rw [𝒲 hinj, hIc]
  have hunion : ((I.image (fun c => ({a c} : Finset ℕ))).biUnion id).card ≤ 2 * ρ := by
    refine 𝖋.trans ?_
    rw [← hcard]
    refine (𝔀 _ _ 1 ?_).trans (by simp)
    intro Z hZ
    obtain ⟨c, _, rfl⟩ := 𝒝.mp hZ
    simp
  have hlt := count (z := 1) hδ hC habs hs hN (I.image (fun c => ({a c} : Finset ℕ))) (by
      intro Z hZ
      obtain ⟨c, hc, rfl⟩ := 𝒝.mp hZ
      exact ⟨𝕪.mpr (ha c hc).1, 𝖆 _⟩) (by
      intro Z hZ Z' hZ' hne i _ heq
      obtain ⟨c, hc, rfl⟩ := 𝒝.mp hZ
      obtain ⟨c', hc', rfl⟩ := 𝒝.mp hZ'
      rw [𝓸, 𝓸] at heq
      apply hne
      have h1 : a c % δ = a c' % δ := by rw [heq, Nat.add_mul_mod_self_right]
      rw [(ha c hc).2, (ha c' hc').2] at h1
      rw [h1]) (by omega) (by omega)
  omega

lemma incong {δ K : ℕ} {g : ℤ} (hδ : 1 ≤ δ) (hK : K * Nat.gcd δ g.natAbs ≤ δ) {r r' : ℕ}
    (hr : r < K) (hr' : r' < K) (hd : (δ : ℤ) ∣ ((r : ℤ) - r') * g) : r = r' := by
  by_contra hne
  have h1 : δ ∣ ((r : ℤ) - r').natAbs * g.natAbs := by
    rw [← Int.natAbs_mul]
    exact 𝕌.mp hd
  have h2 : δ ∣ ((r : ℤ) - r').natAbs * δ := Dvd.intro_left _ rfl
  have h3 := Nat.dvd_gcd h1 h2
  rw [Nat.gcd_mul_left, Nat.gcd_comm] at h3
  have hd0 : 0 < ((r : ℤ) - r').natAbs := by omega
  have hdK : ((r : ℤ) - r').natAbs < K := by omega
  have hh0 : 0 < Nat.gcd δ g.natAbs := 𝔩 _ (by omega)
  have h4 := 𝔔 (𝔶 hd0 hh0) h3
  have h5 : ((r : ℤ) - r').natAbs * Nat.gcd δ g.natAbs < K * Nat.gcd δ g.natAbs := 𝔥 hdK hh0
  omega

theorem small_order {A C : Finset ℕ} {t x0 δ J N s ρ : ℕ} (hC : C ⊆ A)
    (habs : ∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ)
    (hs : ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card < 2 * N) (hN : N ≤ ρ * J)
    (hδ : 1 ≤ δ) (htK : t + 2 * ρ ≤ s) (hbig : s + 4 * ρ ≤ (A \ C).card)
    {e₁ e₂ : ℕ} (he₁ : e₁ ∈ A \ C) (he₂ : e₂ ∈ A \ C) (hne : e₁ % δ ≠ e₂ % δ)
    (hn₁ : 2 * ρ - 1 ≤ ((A \ C).filter (fun y => y % δ = e₁ % δ)).card)
    (hn₂ : 2 * ρ - 1 ≤ ((A \ C).filter (fun y => y % δ = e₂ % δ)).card) :
    δ < 2 * ρ * Nat.gcd δ (max e₁ e₂ - min e₁ e₂) := by
  have _h1 := he₁
  have _h2 := he₂
  by_contra hcon
  rw [← natAbs_sub] at hcon
  have hK : 2 * ρ * Nat.gcd δ ((e₂ : ℤ) - e₁).natAbs ≤ δ := by omega
  obtain ⟨F₁, hF₁, hF₁c⟩ := 𝒳 hn₁
  obtain ⟨F₂, hF₂, hF₂c⟩ := 𝒳 hn₂
  have hF₁A : F₁ ⊆ A \ C := hF₁.trans (𝓌 _ _)
  have hF₂A : F₂ ⊆ A \ C := hF₂.trans (𝓌 _ _)
  have hm₁ : ∀ y ∈ F₁, y % δ = e₁ % δ := fun y hy => (𝒡.mp (hF₁ hy)).2
  have hm₂ : ∀ y ∈ F₂, y % δ = e₂ % δ := fun y hy => (𝒡.mp (hF₂ hy)).2
  have key : ∀ r, r < 2 * ρ → ∃ Z : Finset ℕ, Z ⊆ F₁ ∪ F₂ ∧ Z.card = 2 * ρ - 1 ∧
      (δ : ℤ) ∣ ((∑ y ∈ Z, y : ℕ) : ℤ) -
        (((2 * ρ - 1 : ℕ) : ℤ) * e₁ + r * ((e₂ : ℤ) - e₁)) := by
    intro r hr
    exact mix (n := 2 * ρ - 1) (r := r) hm₁ hm₂ hne (by omega) (by omega) (by omega)
  choose! Zf hZf using key
  have hdiff : ∀ r, r < 2 * ρ → ∀ r', r' < 2 * ρ →
      (δ : ℤ) ∣ ((∑ y ∈ Zf r, y : ℕ) : ℤ) - ((∑ y ∈ Zf r', y : ℕ) : ℤ) → r = r' := by
    intro r hr r' hr' hd
    refine incong hδ hK hr hr' ?_
    have h3 := dvd_sub (dvd_sub hd (hZf r hr).2.2) (dvd_neg.mpr (hZf r' hr').2.2)
    have e : ((r : ℤ) - r') * ((e₂ : ℤ) - e₁) =
        ((∑ y ∈ Zf r, y : ℕ) : ℤ) - ((∑ y ∈ Zf r', y : ℕ) : ℤ) -
          (((∑ y ∈ Zf r, y : ℕ) : ℤ) -
            (((2 * ρ - 1 : ℕ) : ℤ) * e₁ + r * ((e₂ : ℤ) - e₁))) -
          -(((∑ y ∈ Zf r', y : ℕ) : ℤ) -
            (((2 * ρ - 1 : ℕ) : ℤ) * e₁ + r' * ((e₂ : ℤ) - e₁))) := by ring
    rw [e]
    exact h3
  have hinj : 𝔑 Zf ((𝒞 (2 * ρ) : Finset ℕ) : Set ℕ) := by
    intro r hr r' hr' hrr
    rw [𝒾, 𝒜] at hr hr'
    refine hdiff r hr r' hr' ?_
    rw [hrr, sub_self]
    exact dvd_zero _
  have hcard : ((𝒞 (2 * ρ)).image Zf).card = 2 * ρ := by
    rw [𝒲 hinj, 𝒯]
  have hunion : (((𝒞 (2 * ρ)).image Zf).biUnion id).card ≤ 2 * (2 * ρ - 1) := by
    have hsub : ((𝒞 (2 * ρ)).image Zf).biUnion id ⊆ F₁ ∪ F₂ := by
      refine 𝓘.mpr fun Z hZ => ?_
      obtain ⟨r, hr, rfl⟩ := 𝒝.mp hZ
      exact (hZf r (𝒜.mp hr)).1
    have := (𝒤 hsub).trans (𝓇 F₁ F₂)
    omega
  have hlt := count (z := 2 * ρ - 1) hδ hC habs hs hN ((𝒞 (2 * ρ)).image Zf) (by
      intro Z hZ
      obtain ⟨r, hr, rfl⟩ := 𝒝.mp hZ
      have h := hZf r (𝒜.mp hr)
      exact ⟨h.1.trans (𝒿 hF₁A hF₂A), h.2.1⟩) (by
      intro Z hZ Z' hZ' hneZ i _ heq
      obtain ⟨r, hr, rfl⟩ := 𝒝.mp hZ
      obtain ⟨r', hr', rfl⟩ := 𝒝.mp hZ'
      apply hneZ
      have hrr : r = r' := by
        refine hdiff r (𝒜.mp hr) r' (𝒜.mp hr') ⟨(i : ℤ), ?_⟩
        rw [heq]
        push_cast
        ring
      rw [hrr]) (by omega) (by omega)
  omega

end OMA.DF.Count

namespace OMA.DF.Heavy

lemma sum_mod : type_of% @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1.sum_mod := @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1.sum_mod

lemma sum_dvd {δ c : ℕ} {T : Finset ℕ} (h : ∀ x ∈ T, x % δ = c % δ) (hT : δ ∣ T.card) :
    δ ∣ ∑ x ∈ T, x := by
  apply 𝓫
  rw [sum_mod h]
  exact 𝔮 (Dvd.dvd.mul_right hT c)

lemma sum_ge {T : Finset ℕ} {p : ℕ} (h : ∀ x ∈ T, p ≤ x) : T.card * p ≤ ∑ x ∈ T, x := by
  have h1 := 𝔧 T (fun x => x) p h
  rw [smul_eq_mul] at h1
  exact h1

lemma sum_le {T : Finset ℕ} {q : ℕ} (h : ∀ x ∈ T, x ≤ q) : ∑ x ∈ T, x ≤ T.card * q := by
  have h1 := 𝔀 T (fun x => x) q h
  rw [smul_eq_mul] at h1
  exact h1

lemma sep {A C : Finset ℕ} {t x0 δ J : ℕ}
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (hC : C ⊆ A) (ht : 1 ≤ t)
    (habs : ∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ)
    {X Y : Finset ℕ} (hX : X ⊆ A \ C) (hY : Y ⊆ A \ C) (hne : X.card ≠ Y.card)
    {i : ℕ} (hi : i < J) : ∑ x ∈ Y, x ≠ ∑ x ∈ X, x + i * δ := by
  intro heq
  obtain ⟨T, hTC, hTc, hTs⟩ := habs i hi
  obtain ⟨T', hT'C, hT'c, hT's⟩ := habs 0 (by omega)
  have hd : ∀ {T Z : Finset ℕ}, T ⊆ C → Z ⊆ A \ C → Disjoint T Z := by
    intro T Z h1 h2
    exact 𝒱.mpr fun z hz hz2 => (𝒬.mp (h2 hz2)).2 (h1 hz)
  have hsubA : ∀ {Z : Finset ℕ}, Z ⊆ A \ C → Z ⊆ A := fun h z hz => (𝒬.mp (h hz)).1
  refine hadm (T ∪ X) (T' ∪ Y) (𝒿 (hTC.trans hC) (hsubA hX))
    (𝒿 (hT'C.trans hC) (hsubA hY)) ?_ ?_ ?_ ?_
  · rw [𝒧 (hd hTC hX)]; omega
  · rw [𝒧 (hd hT'C hY)]; omega
  · rw [𝒧 (hd hTC hX), 𝒧 (hd hT'C hY)]
    omega
  · rw [𝓃 (hd hTC hX), 𝓃 (hd hT'C hY), hTs, hT's, heq]
    ring

lemma sep_mult {A C : Finset ℕ} {t x0 δ J : ℕ}
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (hC : C ⊆ A) (ht : 1 ≤ t)
    (habs : ∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ)
    {X Y : Finset ℕ} (hX : X ⊆ A \ C) (hY : Y ⊆ A \ C) (hne : X.card ≠ Y.card)
    (hdX : δ ∣ ∑ x ∈ X, x) (hdY : δ ∣ ∑ x ∈ Y, x) :
    ∑ x ∈ X, x + J * δ ≤ ∑ x ∈ Y, x ∨ ∑ x ∈ Y, x + J * δ ≤ ∑ x ∈ X, x := by
  obtain ⟨u, hu⟩ := hdX
  obtain ⟨v, hv⟩ := hdY
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  obtain ⟨hc1, hc2⟩ := hcon
  rw [hu, hv] at hc1 hc2
  rcases le_total u v with h | h
  · obtain ⟨w, hw⟩ := 𝓧 h
    have hi : w < J := by
      by_contra hge
      rw [not_lt] at hge
      have h1 := 𝒥 δ hge
      rw [hw] at hc1
      nlinarith
    refine sep hadm hC ht habs hX hY hne hi ?_
    rw [hu, hv, hw]
    ring
  · obtain ⟨w, hw⟩ := 𝓧 h
    have hi : w < J := by
      by_contra hge
      rw [not_lt] at hge
      have h1 := 𝒥 δ hge
      rw [hw] at hc2
      nlinarith
    refine sep hadm hC ht habs hY hX (Ne.symm hne) hi ?_
    rw [hu, hv, hw]
    ring

lemma dirichlet (p₁ p₂ M : ℕ) (hp : 0 < p₁) (hM : 0 < M) :
    ∃ a b : ℤ, 1 ≤ b ∧ b ≤ M ∧ ((M : ℤ) + 1) * |b * p₂ - a * p₁| ≤ p₁ := by
  obtain ⟨j, k, hk0, hkM, hle⟩ := 𝖎 ((p₂ : ℝ) / p₁) hM
  refine ⟨j, k, by omega, hkM, ?_⟩
  have hp' : (0 : ℝ) < p₁ := by exact_mod_cast hp
  have hM' : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have e : (k : ℝ) * p₂ - j * p₁ = (k * ((p₂ : ℝ) / p₁) - j) * p₁ := by
    field_simp
  have h1 : ((M : ℝ) + 1) * |(k : ℝ) * p₂ - j * p₁| ≤ p₁ := by
    rw [e, abs_mul, abs_of_pos hp']
    have h2 : |(k : ℝ) * ((p₂ : ℝ) / p₁) - j| * p₁ ≤ 1 / ((M : ℝ) + 1) * p₁ :=
      mul_le_mul_of_nonneg_right hle (le_of_lt hp')
    have h3 : ((M : ℝ) + 1) * (|(k : ℝ) * ((p₂ : ℝ) / p₁) - j| * p₁) ≤
        ((M : ℝ) + 1) * (1 / ((M : ℝ) + 1) * p₁) :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt hM')
    have h4 : ((M : ℝ) + 1) * (1 / ((M : ℝ) + 1) * p₁) = p₁ := by
      field_simp
    linarith
  exact_mod_cast h1

theorem localize {A C : Finset ℕ} {t x0 δ J N ρ η : ℕ}
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card → T₁.card ≠ T₂.card →
      ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (hC : C ⊆ A) (hAN : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N) (ht : 1 ≤ t) (hδ : 1 ≤ δ)
    (habs : ∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ)
    (hρ : 1 ≤ ρ) (hN : N ≤ ρ * J) (hη : 8 * (16 * ρ * ρ + 1) * η ≤ J)
    {F₁ F₂ : Finset ℕ} (hF₁ : F₁ ⊆ A \ C) (hF₂ : F₂ ⊆ A \ C) {c₁ c₂ : ℕ}
    (h₁ : ∀ y ∈ F₁, y % δ = c₁ % δ) (h₂ : ∀ y ∈ F₂, y % δ = c₂ % δ)
    (hd₁ : ∀ y ∈ F₁, ∀ y' ∈ F₁, y' ≤ y + η) (hd₂ : ∀ y ∈ F₂, ∀ y' ∈ F₂, y' ≤ y + η)
    (hn₁ : δ * (16 * ρ * ρ + 1) ≤ F₁.card) (hn₂ : δ * (16 * ρ * ρ + 1) ≤ F₂.card) :
    ∀ y₁ ∈ F₁, ∀ y₂ ∈ F₂, 8 * y₂ ≤ 8 * y₁ + J + 8 * η := by
  intro y₁ hy₁ y₂ hy₂
  classical
  obtain ⟨Am, hAm⟩ : ∃ Am, Am = 16 * ρ * ρ + 1 := ⟨_, rfl⟩
  rw [← hAm] at hη hn₁ hn₂
  have hAm17 : 17 ≤ Am := by
    rw [hAm]
    nlinarith [𝓂 hρ hρ]
  have hne₁ : F₁.Nonempty := ⟨y₁, hy₁⟩
  have hne₂ : F₂.Nonempty := ⟨y₂, hy₂⟩
  obtain ⟨p₁, hp₁e⟩ : ∃ p, p = F₁.min' hne₁ := ⟨_, rfl⟩
  obtain ⟨p₂, hp₂e⟩ : ∃ p, p = F₂.min' hne₂ := ⟨_, rfl⟩
  have hp₁F : p₁ ∈ F₁ := by rw [hp₁e]; exact 𝓡 _ _
  have hp₂F : p₂ ∈ F₂ := by rw [hp₂e]; exact 𝓡 _ _
  have hp₁min : ∀ y ∈ F₁, p₁ ≤ y := by
    intro y hy
    have h := 𝓆 F₁ y hy
    rw [← hp₁e] at h
    exact h
  have hp₂min : ∀ y ∈ F₂, p₂ ≤ y := by
    intro y hy
    have h := 𝓆 F₂ y hy
    rw [← hp₂e] at h
    exact h
  have hy1 := hp₁min y₁ hy₁
  have hy2 := hd₂ p₂ hp₂F y₂ hy₂
  by_cases hle : p₂ ≤ p₁
  · omega
  rw [not_le] at hle
  suffices hs : 8 * p₂ ≤ 8 * p₁ + J by omega
  by_contra hfar
  rw [not_le] at hfar
  have hp₁pos := (hAN p₁ (𝒬.1 (hF₁ hp₁F)).1).1
  have hp₁N := (hAN p₁ (𝒬.1 (hF₁ hp₁F)).1).2
  have hp₂N := (hAN p₂ (𝒬.1 (hF₂ hp₂F)).1).2
  have hJ1 : 1 ≤ J := by
    by_contra h0
    have hJ0 : J = 0 := by omega
    rw [hJ0, 𝔋] at hN
    omega
  have hη17 : 8 * 17 * η ≤ J :=
    le_trans (𝒦 η (𝒥 8 hAm17)) hη
  have hAmη : 8 * (Am * η) ≤ J := by
    rw [← 𝕏]
    exact hη
  have hδAm : δ ≤ δ * Am := 𝔊 δ (by omega)
  
  have hF1 : J ≤ p₁ + η := by
    obtain ⟨Y, hYF, hYc⟩ := 𝒳 (le_trans hδAm hn₁)
    have hdY : δ ∣ ∑ x ∈ Y, x :=
      sum_dvd (fun x hx => h₁ x (hYF hx)) (by rw [hYc])
    have hsep := sep_mult hadm hC ht habs (X := ∅) (Y := Y) (𝔰 _)
      (hYF.trans hF₁) (by rw [𝔺, hYc]; omega)
      (by rw [𝔅]; exact dvd_zero _) hdY
    have hub : ∑ x ∈ Y, x ≤ Y.card * (p₁ + η) :=
      sum_le (fun x hx => hd₁ p₁ hp₁F x (hYF hx))
    rw [hYc] at hub
    rw [𝔅] at hsep
    have hJδ : 1 * 1 ≤ J * δ := 𝓂 hJ1 hδ
    rcases hsep with h | h
    · have h3 : δ * J ≤ δ * (p₁ + η) := by
        rw [𝓊 δ J]
        linarith only [h, hub]
      exact 𝔂 h3 (by omega)
    · exfalso
      have h5 : J * δ ≤ 0 := le_trans (𝕉 _ _) h
      omega
  
  obtain ⟨a, b, hb1, hbM, hD⟩ := dirichlet p₁ p₂ (8 * ρ) hp₁pos (by omega)
  obtain ⟨D, hDe⟩ : ∃ D : ℤ, D = b * p₂ - a * p₁ := ⟨_, rfl⟩
  rw [← hDe] at hD
  push_cast at hD hbM
  have habsD := abs_nonneg D
  have hDle := le_abs_self D
  have hDneg := neg_abs_le D
  have zρ : (1 : ℤ) ≤ ρ := by exact_mod_cast hρ
  have zp₁ : (1 : ℤ) ≤ p₁ := by exact_mod_cast hp₁pos
  have zle : (p₁ : ℤ) < p₂ := by exact_mod_cast hle
  have zp₁N : (p₁ : ℤ) ≤ N := by exact_mod_cast hp₁N
  have zp₂N : (p₂ : ℤ) ≤ N := by exact_mod_cast hp₂N
  have zN : (N : ℤ) ≤ ρ * J := by exact_mod_cast hN
  have zF1 : (J : ℤ) ≤ p₁ + η := by exact_mod_cast hF1
  have zη : 8 * 17 * (η : ℤ) ≤ J := by exact_mod_cast hη17
  have zAmη : 8 * ((Am : ℤ) * η) ≤ J := by exact_mod_cast hAmη
  have zfar : 8 * (p₁ : ℤ) + J < 8 * p₂ := by exact_mod_cast hfar
  have zAm : (Am : ℤ) = 16 * ρ * ρ + 1 := by exact_mod_cast hAm
  have zJ : (1 : ℤ) ≤ J := by exact_mod_cast hJ1
  have zη0 : (0 : ℤ) ≤ η := by positivity
  have zδ : (0 : ℤ) < δ := by exact_mod_cast hδ
  have hρD : (0 : ℤ) ≤ ρ * |D| := mul_nonneg (by linarith only [zρ]) habsD
  have hF3 : 8 * |D| ≤ J := by
    have h1 : (ρ : ℤ) * (8 * |D|) ≤ ρ * J := by linarith only [hD, zp₁N, zN, habsD, hρD]
    exact le_of_mul_le_mul_left h1 (by linarith only [zρ])
  have hF4 : b ≤ a := by
    by_contra hlt
    rw [not_le] at hlt
    have ha1 : a ≤ b - 1 := by omega
    have hp0 : (0 : ℤ) ≤ p₁ := by linarith only [zp₁]
    have hb0 : (0 : ℤ) ≤ b := by linarith only [hb1]
    have hp12 : (p₁ : ℤ) ≤ p₂ := le_of_lt zle
    have h1 : a * (p₁ : ℤ) ≤ (b - 1) * p₁ := mul_le_mul_of_nonneg_right ha1 hp0
    have h2 : b * (p₁ : ℤ) ≤ b * p₂ := mul_le_mul_of_nonneg_left hp12 hb0
    have h3 : (p₁ : ℤ) ≤ D := by rw [hDe]; linarith only [h1, h2]
    have h3' : (p₁ : ℤ) ≤ |D| := le_trans h3 hDle
    have hρ0 : (0 : ℤ) ≤ ρ := by linarith only [zρ]
    have h4 : (ρ : ℤ) * p₁ ≤ ρ * |D| := mul_le_mul_of_nonneg_left h3' hρ0
    have h5 : (1 : ℤ) * 1 ≤ ρ * p₁ := mul_le_mul zρ zp₁ (by norm_num) hρ0
    linarith only [hD, h4, h5, h3', habsD]
  have hF5 : a ≤ Am := by
    have h1 : b * (p₂ : ℤ) ≤ (8 * ρ) * N := mul_le_mul hbM zp₂N (by positivity) (by positivity)
    have h2 : (ρ : ℤ) * N ≤ ρ * (ρ * J) := mul_le_mul_of_nonneg_left zN (by positivity)
    have h3 : (J : ℤ) ≤ 2 * p₁ := by linarith only [zF1, zη, zη0]
    have h4 : (ρ : ℤ) * ρ * J ≤ ρ * ρ * (2 * p₁) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : |D| ≤ p₁ := by linarith only [hD, hρD, habsD]
    have h6 : a * (p₁ : ℤ) ≤ Am * p₁ := by
      rw [zAm]
      have h7 : a * (p₁ : ℤ) = b * p₂ - D := by rw [hDe]; ring
      linarith only [h7, hDneg, h1, h2, h4, h5]
    exact le_of_mul_le_mul_right h6 (by linarith only [zp₁])
  by_cases hab : a = b
  · 
    have h1 : D = b * ((p₂ : ℤ) - p₁) := by rw [hDe, hab]; ring
    have h2 : (p₂ : ℤ) - p₁ ≤ D := by
      rw [h1]
      have h3 : 1 * ((p₂ : ℤ) - p₁) ≤ b * ((p₂ : ℤ) - p₁) :=
        mul_le_mul_of_nonneg_right hb1 (by linarith only [zle])
      linarith only [h3]
    linarith only [h2, hDle, hF3, zfar]
  · 
    have hlt : b < a := lt_of_le_of_ne hF4 (Ne.symm hab)
    obtain ⟨a', ha'⟩ : ∃ a' : ℕ, (a' : ℤ) = a := ⟨a.toNat, 𝓥 (by linarith only [hb1, hF4])⟩
    obtain ⟨b', hb'⟩ : ∃ b' : ℕ, (b' : ℤ) = b := ⟨b.toNat, 𝓥 (by linarith only [hb1])⟩
    have ha'Am : a' ≤ Am := by
      have h : (a' : ℤ) ≤ Am := by rw [ha']; exact hF5
      exact_mod_cast h
    have hb'Am : b' ≤ Am := by
      have h : (b' : ℤ) ≤ Am := by rw [hb']; linarith only [hlt, hF5]
      exact_mod_cast h
    obtain ⟨X, hXF, hXc⟩ := 𝒳 (le_trans (𝒥 δ ha'Am) hn₁)
    obtain ⟨Y, hYF, hYc⟩ := 𝒳 (le_trans (𝒥 δ hb'Am) hn₂)
    have hdX : δ ∣ ∑ x ∈ X, x :=
      sum_dvd (fun x hx => h₁ x (hXF hx)) (by rw [hXc]; exact Dvd.intro _ rfl)
    have hdY : δ ∣ ∑ x ∈ Y, x :=
      sum_dvd (fun x hx => h₂ x (hYF hx)) (by rw [hYc]; exact Dvd.intro _ rfl)
    have hne : X.card ≠ Y.card := by
      rw [hXc, hYc]
      intro h
      have h1 := 𝔃 (by omega : 0 < δ) h
      apply hab
      rw [← ha', ← hb', h1]
    have hbη : b * (η : ℤ) ≤ Am * η := mul_le_mul_of_nonneg_right (by linarith only [hlt, hF5]) zη0
    have haη : a * (η : ℤ) ≤ Am * η := mul_le_mul_of_nonneg_right hF5 zη0
    rcases sep_mult hadm hC ht habs (hXF.trans hF₁) (hYF.trans hF₂) hne hdX hdY with h | h
    · have hlb : X.card * p₁ ≤ ∑ x ∈ X, x := sum_ge (fun x hx => hp₁min x (hXF hx))
      have hub : ∑ x ∈ Y, x ≤ Y.card * (p₂ + η) :=
        sum_le (fun x hx => hd₂ p₂ hp₂F x (hYF hx))
      rw [hXc] at hlb
      rw [hYc] at hub
      have hnat : δ * a' * p₁ + J * δ ≤ δ * b' * (p₂ + η) := by linarith only [h, hlb, hub]
      have hz : (δ : ℤ) * a * p₁ + J * δ ≤ δ * b * (p₂ + η) := by
        rw [← ha', ← hb']
        exact_mod_cast hnat
      have hz2 : (δ : ℤ) * J ≤ δ * (D + b * η) := by
        rw [hDe]
        linarith only [hz]
      have hz3 : (J : ℤ) ≤ D + b * η := le_of_mul_le_mul_left hz2 zδ
      linarith only [hz3, hbη, zAmη, hF3, hDle, zJ]
    · have hlb : Y.card * p₂ ≤ ∑ x ∈ Y, x := sum_ge (fun x hx => hp₂min x (hYF hx))
      have hub : ∑ x ∈ X, x ≤ X.card * (p₁ + η) :=
        sum_le (fun x hx => hd₁ p₁ hp₁F x (hXF hx))
      rw [hYc] at hlb
      rw [hXc] at hub
      have hnat : δ * b' * p₂ + J * δ ≤ δ * a' * (p₁ + η) := by linarith only [h, hlb, hub]
      have hz : (δ : ℤ) * b * p₂ + J * δ ≤ δ * a * (p₁ + η) := by
        rw [← ha', ← hb']
        exact_mod_cast hnat
      have hz2 : (δ : ℤ) * J ≤ δ * (-D + a * η) := by
        rw [hDe]
        linarith only [hz]
      have hz3 : (J : ℤ) ≤ -D + a * η := le_of_mul_le_mul_left hz2 zδ
      linarith only [hz3, haη, zAmη, hF3, hDneg, zJ]

theorem heavy {A C : Finset ℕ} {t x0 δ J N ρ η nc : ℕ}
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card → T₁.card ≠ T₂.card →
      ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (hC : C ⊆ A) (hAN : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N) (ht : 1 ≤ t) (hδ : 1 ≤ δ)
    (habs : ∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C ∧ T.card = t ∧ ∑ x ∈ T, x = x0 + j * δ)
    (hρ : 1 ≤ ρ) (hN : N ≤ ρ * J) (hη1 : 1 ≤ η) (hη : 8 * (16 * ρ * ρ + 1) * η ≤ J)
    (hnc : ((A \ C).image (· % δ)).card ≤ nc) :
    ∃ H : Finset ℕ, H ⊆ A \ C ∧ (∀ y ∈ H, ∀ y' ∈ H, 4 * y' ≤ 4 * y + J) ∧
      ((A \ C) \ H).card ≤ (N / η + 1) * nc * (δ * (16 * ρ * ρ + 1)) := by
  classical
  obtain ⟨fib, hfib⟩ : ∃ fib : ℕ → Finset ℕ, ∀ y, fib y =
      (A \ C).filter (fun y' => y' / η = y / η ∧ y' % δ = y % δ) := ⟨_, fun _ => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H =
      (A \ C).filter (fun y => δ * (16 * ρ * ρ + 1) ≤ (fib y).card) := ⟨_, rfl⟩
  have hfibsub : ∀ y, fib y ⊆ A \ C := by
    intro y
    rw [hfib]
    exact 𝓌 _ _
  have hfibcl : ∀ y, ∀ z ∈ fib y, z % δ = y % δ := by
    intro y z hz
    rw [hfib] at hz
    exact (𝒡.1 hz).2.2
  have hfibself : ∀ y ∈ A \ C, y ∈ fib y := by
    intro y hy
    rw [hfib]
    exact 𝒡.2 ⟨hy, rfl, rfl⟩
  have hfibdiam : ∀ y, ∀ z ∈ fib y, ∀ z' ∈ fib y, z' ≤ z + η := by
    intro y z hz z' hz'
    rw [hfib] at hz hz'
    have h1 := (𝒡.1 hz).2.1
    have h2 := (𝒡.1 hz').2.1
    have e1 := 𝔢 z η
    have e2 := 𝔢 z' η
    rw [h1] at e1
    rw [h2] at e2
    have hm := 𝕛 z' (show 0 < η by omega)
    have hz0 := 𝒼 (z % η)
    linarith only [e1, e2, hm, hz0]
  refine ⟨H, by rw [hH]; exact 𝓌 _ _, ?_, ?_⟩
  · intro y hy y' hy'
    rw [hH] at hy hy'
    obtain ⟨hyD, hyc⟩ := 𝒡.1 hy
    obtain ⟨hy'D, hy'c⟩ := 𝒡.1 hy'
    have hloc := localize hadm hC hAN ht hδ habs hρ hN hη (hfibsub y) (hfibsub y')
      (hfibcl y) (hfibcl y') (hfibdiam y) (hfibdiam y') hyc hy'c
      y (hfibself y hyD) y' (hfibself y' hy'D)
    have h8 : 8 * 1 * η ≤ 8 * (16 * ρ * ρ + 1) * η := 𝒦 η (𝒥 8 (𝕉 1 _))
    omega
  · obtain ⟨g, hg⟩ : ∃ g : ℕ × ℕ → Finset ℕ, ∀ p, g p =
        ((A \ C) \ H).filter (fun y => y / η = p.1 ∧ y % δ = p.2) := ⟨_, fun _ => rfl⟩
    have hsub : (A \ C) \ H ⊆
        (𝒞 (N / η + 1) ×ˢ (A \ C).image (· % δ)).biUnion g := by
      intro y hy
      have hyD := (𝒬.1 hy).1
      have hyN := (hAN y (𝒬.1 hyD).1).2
      refine 𝔴.2 ⟨(y / η, y % δ), 𝓏.2
        ⟨𝒜.2 (Nat.lt_succ_of_le (𝔸 hyN)), 𝓴 _ hyD⟩, ?_⟩
      rw [hg]
      exact 𝒡.2 ⟨hy, rfl, rfl⟩
    have hgcard : ∀ p ∈ 𝒞 (N / η + 1) ×ˢ (A \ C).image (· % δ),
        (g p).card ≤ δ * (16 * ρ * ρ + 1) := by
      intro p _
      by_cases hemp : g p = ∅
      · rw [hemp, 𝔺]
        exact 𝒼 _
      · obtain ⟨y, hy⟩ := 𝕷.2 hemp
        rw [hg] at hy
        obtain ⟨hyDH, hy1, hy2⟩ := 𝒡.1 hy
        obtain ⟨hyD, hyH⟩ := 𝒬.1 hyDH
        have hlt : (fib y).card < δ * (16 * ρ * ρ + 1) := by
          by_contra h
          apply hyH
          rw [hH]
          exact 𝒡.2 ⟨hyD, not_lt.1 h⟩
        have hgsub : g p ⊆ fib y := by
          intro z hz
          rw [hg] at hz
          obtain ⟨hzDH, hz1, hz2⟩ := 𝒡.1 hz
          rw [hfib]
          exact 𝒡.2 ⟨(𝒬.1 hzDH).1, by rw [hz1, hy1],
            by rw [hz2, hy2]⟩
        exact le_trans (𝒤 hgsub) (le_of_lt hlt)
    have h1 := 𝒤 hsub
    have h2 := 𝖊 _ g _ hgcard
    have h3 : (𝒞 (N / η + 1) ×ˢ (A \ C).image (· % δ)).card ≤ (N / η + 1) * nc := by
      rw [𝔐, 𝒯]
      exact 𝒥 _ hnc
    exact le_trans h1 (le_trans h2 (𝒦 _ h3))

end OMA.DF.Heavy

set_option maxRecDepth 8000 in
 
lemma ord_final {A : Finset ℕ} {N : ℕ}
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (hAN : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N) (h4N : 4 * N ≤ A.card * (A.card + 3))
    (hk : 10 ^ 210 ≤ A.card)
    {C₀ : Finset ℕ} {x0 δ₀ : ℕ} (hC₀ : C₀ ⊆ A) (hC₀c : C₀.card = A.card / (4 * 10 ^ 6))
    (hδ₀ : 1 ≤ δ₀)
    (habs₀ : ∀ j : ℕ, 10 ^ 8 * j < C₀.card ^ 2 →
      ∃ T : Finset ℕ, T ⊆ C₀ ∧ T.card = 2 * (C₀.card / 10 ^ 6) ∧ ∑ x ∈ T, x = x0 + j * δ₀)
    {s : ℕ} (hs1 : A.card ≤ 10 * s) (hs2 : 4 * s ≤ 3 * A.card)
    (hs : ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card < 2 * N) :
    ∃ q : ℕ, 1 ≤ q ∧ ∃ B : Finset ℕ, B ⊆ A ∧ 10 ^ 6 * (A.card - B.card) ≤ A.card ∧
      (∀ a ∈ B, ∀ b ∈ B, a % q = b % q) ∧
      ∀ κ : ℕ, 1 ≤ κ → κ + q ≤ B.card → ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ B → T₂ ⊆ B →
        T₁.card = κ → T₂.card = κ + q → ∑ x ∈ T₁, x < ∑ x ∈ T₂, x := by
  obtain ⟨L, hL⟩ : ∃ L, L = C₀.card := ⟨_, rfl⟩
  rw [← hL] at hC₀c habs₀
  have hL1 : 4 * 10 ^ 6 * L ≤ A.card := by rw [hC₀c]; exact 𝓿 _ _
  have hL2 : A.card < 4 * 10 ^ 6 * (L + 1) := by
    rw [hC₀c]; exact 𝔒 _ (by norm_num)
  have hL3 : 10 ^ 203 ≤ L := by omega
  obtain ⟨J, hJdef⟩ : ∃ J, J = L ^ 2 / 10 ^ 8 := ⟨_, rfl⟩
  have hLL : 10 ^ 203 * 10 ^ 203 ≤ L * L := 𝓂 hL3 hL3
  have hsqL : L ^ 2 = L * L := sq L
  have hJ1 : 10 ^ 8 * J ≤ L * L := by rw [hJdef, hsqL]; exact 𝓿 _ _
  have hJ2 : L * L < 10 ^ 8 * (J + 1) := by
    rw [hJdef, hsqL]; exact 𝔒 _ (by norm_num)
  have hJbig : 10 ^ 397 ≤ J := by omega
  have habs : ∀ j, j < J → ∃ T : Finset ℕ, T ⊆ C₀ ∧ T.card = 2 * (L / 10 ^ 6) ∧
      ∑ x ∈ T, x = x0 + j * δ₀ := fun j hj => habs₀ j (by rw [hsqL]; omega)
  have hk5 : A.card ≤ 4010000 * L := by omega
  have hk6 : A.card + 3 ≤ 4020000 * L := by omega
  have hmul : A.card * (A.card + 3) ≤ (4010000 * L) * (4020000 * L) := 𝓂 hk5 hk6
  have hmul2 : (4010000 * L) * (4020000 * L) = 16120200000000 * (L * L) := by ring
  have hNJ : N ≤ 10 ^ 21 * J := by omega
  obtain ⟨η, hηdef⟩ : ∃ η, η = J / (8 * (16 * 10 ^ 21 * 10 ^ 21 + 1)) := ⟨_, rfl⟩
  have hη : 8 * (16 * 10 ^ 21 * 10 ^ 21 + 1) * η ≤ J := by rw [hηdef]; exact 𝓿 _ _
  have hη2 : J < 8 * (16 * 10 ^ 21 * 10 ^ 21 + 1) * (η + 1) := by
    rw [hηdef]; exact 𝔒 _ (by norm_num)
  have hη1 : 1 ≤ η := by omega
  have hX : N / η ≤ 16 * 10 ^ 21 * (16 * 10 ^ 21 * 10 ^ 21 + 1) := by
    apply Nat.div_le_of_le_mul
    omega
  have hK3 : (N / η + 1) * (2 * 10 ^ 21) *
      (4 * (2 * 10 ^ 21) * 10 ^ 21 * (16 * 10 ^ 21 * 10 ^ 21 + 1)) + 2 * 10 ^ 21 ≤ 10 ^ 175 := by
    have h1 : (N / η + 1) * (2 * 10 ^ 21) *
        (4 * (2 * 10 ^ 21) * 10 ^ 21 * (16 * 10 ^ 21 * 10 ^ 21 + 1)) ≤
        (16 * 10 ^ 21 * (16 * 10 ^ 21 * 10 ^ 21 + 1) + 1) * (2 * 10 ^ 21) *
        (4 * (2 * 10 ^ 21) * 10 ^ 21 * (16 * 10 ^ 21 * 10 ^ 21 + 1)) := 𝒦 _ (𝒦 _ (by omega))
    have h2 : (16 * 10 ^ 21 * (16 * 10 ^ 21 * 10 ^ 21 + 1) + 1) * (2 * 10 ^ 21) *
        (4 * (2 * 10 ^ 21) * 10 ^ 21 * (16 * 10 ^ 21 * 10 ^ 21 + 1)) + 2 * 10 ^ 21 ≤ 10 ^ 175 := by
      norm_num
    exact le_trans (𝓢 h1 _) h2
  have hlog := log_small (Q := 10 ^ 40) (k := A.card)
    (le_trans (by norm_num) hk) (le_trans (by norm_num) hk)
  
  have hlogδ : Nat.log 2 δ₀ < 3 * (Nat.log 2 A.card + 1) := by
    obtain ⟨T, hTC, hTc, hTs⟩ := habs (J - 1) (by omega)
    have h1 : ∑ x ∈ T, x ≤ T.card * N := by
      calc ∑ x ∈ T, x ≤ ∑ _x ∈ T, N := 𝒭 fun x hx => (hAN x (hC₀ (hTC hx))).2
        _ = T.card * N := by simp
    have h2 : δ₀ ≤ (J - 1) * δ₀ := 𝔍 _ (by omega)
    have h3 : T.card ≤ A.card := 𝒤 (hTC.trans hC₀)
    have h4 : N ≤ A.card * A.card := by
      have : A.card * (A.card + 3) ≤ A.card * (4 * A.card) := 𝒥 _ (by omega)
      have e : A.card * (4 * A.card) = 4 * (A.card * A.card) := by ring
      omega
    have h5 : δ₀ ≤ A.card ^ 3 := by
      calc δ₀ ≤ ∑ x ∈ T, x := by omega
        _ ≤ T.card * N := h1
        _ ≤ A.card * (A.card * A.card) := 𝓂 h3 h4
        _ = A.card ^ 3 := by ring
    obtain ⟨m, hm⟩ : ∃ m, m = Nat.log 2 A.card + 1 := ⟨_, rfl⟩
    have e1 : A.card < 2 ^ m := by rw [hm]; exact Nat.lt_pow_succ_log_self (by norm_num) _
    have e2 : A.card ^ 3 < (2 ^ m) ^ 3 := Nat.pow_lt_pow_left e1 (by norm_num)
    have e3 : (2 ^ m) ^ 3 = 2 ^ (3 * m) := by rw [← pow_mul, 𝓊]
    rw [e3] at e2
    rw [← hm]
    exact Nat.log_lt_of_lt_pow (Nat.ne_of_gt hδ₀) (lt_of_le_of_lt h5 e2)
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = Nat.log 2 A.card + 1 := ⟨_, rfl⟩
  rw [← hlam] at hlogδ
  have hnum : (2 : ℕ) * 10 ^ 21 * 10 ^ 175 = 2 * 10 ^ 196 := by norm_num
  obtain ⟨q, hq, B, hBA, hBc, hBcl, hBord⟩ := main_lemma (A := A) (N := N) (s := s)
    (ρ := 10 ^ 21) (η := η) (Jst := J) (nst := 10 ^ 175)
    (Cmax := L + 12 * 10 ^ 21 * lam) (tmax := 2 * (L / 10 ^ 6) + 6 * 10 ^ 21 * lam)
    hadm hAN (by norm_num) hNJ (by omega) hη1 hη hK3 (by omega) (by omega) (by omega)
    (fun C t x0 δ J hC hδ habs hN ht1 hbig =>
      OMA.DF.Count.few_classes hC habs hs hN hδ ht1 hbig)
    (fun C t x0 δ J e₁ e₂ hC hδ habs hN htK hbig he₁ he₂ hne hn₁ hn₂ =>
      OMA.DF.Count.small_order hC habs hs hN hδ htK hbig he₁ he₂ hne hn₁ hn₂)
    (fun C t x0 δ J E₁ E₂ e₁ e₂ h o w hδ habs hE₁ hE₂ h₁ h₂ hne hh ho hc₁ hc₂ hw hJ =>
      OMA.DF.Merge.merge hδ habs hE₁ hE₂ h₁ h₂ hne hh ho hc₁ hc₂ hw hJ)
    (fun δ J h o w ho hh1 hw hJ ho2 =>
      OMA.DF.Merge.merge_size (by rw [ho]; exact 𝔶 (by omega) hh1) ho hw hJ ho2)
    (fun C t x0 δ J nc hC ht hδ habs hN hη' hnc =>
      OMA.DF.Heavy.heavy hadm hC hAN ht hδ habs (by norm_num) hN hη1 hη' hnc)
    δ₀ C₀ (2 * (L / 10 ^ 6)) x0 J hC₀ (by omega) hδ₀ habs le_rfl (by omega) (by omega)
  refine ⟨q, hq, B, hBA, ?_, hBcl, fun κ hκ _ T₁ T₂ h1 h2 c1 c2 => hBord κ hκ T₁ T₂ h1 h2 c1 c2⟩
  have hcard := 𝓐 hBA
  omega

theorem main : H1 → H2 → OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1.H1 := by
  intro hAbs hSS
  obtain ⟨N₁, hN₁⟩ := hAbs
  obtain ⟨N₂, hN₂⟩ := hSS
  refine ⟨max (max N₁ N₂) (10 ^ 210 * 10 ^ 210), fun N hN A hA hadm h4N => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : 10 ^ 210 * 10 ^ 210 ≤ N := le_trans (le_max_right _ _) hN
  have hk : 10 ^ 210 ≤ A.card := by
    have hQ : 4 ≤ 10 ^ 210 := by norm_num
    generalize (10 : ℕ) ^ 210 = Q at hN3 hQ ⊢
    by_contra hc
    have h1 : A.card * (A.card + 3) ≤ Q * (2 * Q) := 𝓂 (by omega) (by omega)
    have h2 : Q * (2 * Q) = 2 * (Q * Q) := by ring
    have h3 : 1 ≤ Q * Q := 𝔶 (by omega) (by omega)
    omega
  have hA' : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N := fun x hx => hA (𝒾.mpr hx)
  have hadmF : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x := by
    intro T₁ T₂ h1 h2 c1 c2 hne heq
    exact 𝓋.mp (hadm (show T₁.card ∈ Set.Ici 1 from c1)
      (show T₂.card ∈ Set.Ici 1 from c2) hne)
      ⟨T₁, 𝓁.mpr h1, rfl, rfl⟩ ⟨T₂, 𝓁.mpr h2, rfl, heq.symm⟩
  obtain ⟨C, hC, x0, δ, hCc, hδ, habs⟩ := hN₁ N hN1 A hA hadm h4N
  obtain ⟨s, hs1, hs2, hs⟩ := hN₂ N hN2 A hA hadm h4N
  exact ord_final hadmF hA' h4N hk hC hCc hδ habs hs1 hs2 hs

end OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1
end

section
namespace CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1
section
namespace OMA.DF.Prop2

open Finset

lemma packing {A : Finset ℕ} {N : ℕ} (hsub : (A : Set ℕ) ⊆ Set.Icc 1 N)
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (I : Finset ℕ) (t : ℕ) (hI : ∀ s ∈ I, 1 ≤ s ∧ s ≤ t) :
    ∑ s ∈ I, ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 s A))).card ≤ t * N := by
  have hS_sub : ∀ r ∈ I, (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 r A)) ⊆ 𝓅 1 (t * N) := by
    intro r hr s hs
    have hr' := hI r hr
    obtain ⟨T, hT, rfl⟩ := 𝒝.mp hs
    rw [𝒨] at hT
    have hTne : T.Nonempty := 𝒽.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := hTne
    have h1 : 1 ≤ ∑ x ∈ T, x := by
      have hx1 : 1 ≤ x₀ := (hsub (𝒾.mpr (hT.1 hx₀))).1
      exact le_trans hx1 (𝓒 (f := fun x => x) (fun _ _ => 𝒼 _) hx₀)
    have h2 : ∑ x ∈ T, x ≤ t * N := calc
      ∑ x ∈ T, x ≤ ∑ _x ∈ T, N := 𝒭 fun x hx => (hsub (𝒾.mpr (hT.1 hx))).2
      _ = T.card * N := by simp
      _ = r * N := by rw [hT.2]
      _ ≤ t * N := 𝒦 N hr'.2
    exact 𝓄.mpr ⟨h1, h2⟩
  have hdisj : (I : Set ℕ).PairwiseDisjoint (fun r => (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 r A))) := by
    intro r hr s hs hrs
    have hr' := hI r hr
    have hs' := hI s hs
    refine 𝒱.mpr fun x hxr hxs => ?_
    obtain ⟨T₁, hT₁, rfl⟩ := 𝒝.mp hxr
    obtain ⟨T₂, hT₂, hsum⟩ := 𝒝.mp hxs
    rw [𝒨] at hT₁ hT₂
    exact hadm T₁ T₂ hT₁.1 hT₂.1 (by omega) (by omega) (by rw [hT₁.2, hT₂.2]; exact hrs)
      hsum.symm
  rw [← 𝓰 hdisj]
  calc (I.biUnion (fun r => (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 r A)))).card
    _ ≤ (𝓅 1 (t * N)).card := 𝒤 (𝓘.mpr hS_sub)
    _ = t * N := by simp

lemma sum_range_quad (K : ℤ) (t : ℕ) :
    6 * ∑ s ∈ 𝒞 (t + 1), ((s : ℤ) * (K - s)) =
      3 * K * t * (t + 1) - t * (t + 1) * (2 * t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [𝓠, mul_add, ih]
    push_cast
    ring

lemma sum_Ico_quad (q : ℕ) (hq : 1 ≤ q) :
    6 * ∑ s ∈ 𝒩 (2 * q + 2) (15 * q + 1), ((s : ℤ) * (20 * (q : ℤ) - s)) =
      6526 * (q : ℤ) ^ 3 - 99 * (q : ℤ) ^ 2 - 109 * q + 6 := by
  rw [𝕧 _ (by omega : 2 * q + 2 ≤ 15 * q + 1), mul_sub,
    sum_range_quad, sum_range_quad]
  push_cast
  ring

theorem prop1_explicit {N : ℕ} (hN : 10 ^ 8 ≤ N) {A : Finset ℕ}
    (hsub : (A : Set ℕ) ⊆ Set.Icc 1 N)
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (hcard : 9604 * N ≤ 2500 * A.card ^ 2) :
    ∃ s : ℕ, A.card ≤ 10 * s ∧ 4 * s ≤ 3 * A.card ∧
      100 * ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card < 144 * (s * (A.card - s)) := by
  by_contra hcon
  have hall : ∀ s : ℕ, A.card ≤ 10 * s → 4 * s ≤ 3 * A.card →
      144 * (s * (A.card - s)) ≤ 100 * ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 s A))).card := by
    intro s h1 h2
    by_contra h3
    exact hcon ⟨s, h1, h2, not_le.mp h3⟩
  obtain ⟨k, hk⟩ : ∃ k, A.card = k := ⟨_, rfl⟩
  rw [hk] at hall hcard
  obtain ⟨q, hq⟩ : ∃ q, k / 20 = q := ⟨_, rfl⟩
  have hk1 : 20 * q ≤ k := by omega
  have hk2 : k ≤ 20 * q + 19 := by omega
  have hklarge : 14020 ≤ k := by
    by_contra hlt
    have hlt' : k ≤ 14019 := by omega
    have : k ^ 2 ≤ 14019 ^ 2 := 𝔾 hlt' 2
    omega
  have hq700 : 700 ≤ q := by omega
  have hpack := packing hsub hadm (𝒩 (2 * q + 2) (15 * q + 1)) (15 * q) (by
    intro s hs
    rw [𝒷] at hs
    omega)
  have hterm : ∀ s ∈ 𝒩 (2 * q + 2) (15 * q + 1),
      144 * (s * (20 * q - s)) ≤ 100 * ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 s A))).card := by
    intro s hs
    rw [𝒷] at hs
    refine le_trans ?_ (hall s (by omega) (by omega))
    exact 𝒥 144 (𝒥 s (by omega))
  have hsum : 144 * ∑ s ∈ 𝒩 (2 * q + 2) (15 * q + 1), (s * (20 * q - s)) ≤
      100 * (15 * q * N) := by
    calc 144 * ∑ s ∈ 𝒩 (2 * q + 2) (15 * q + 1), (s * (20 * q - s))
        = ∑ s ∈ 𝒩 (2 * q + 2) (15 * q + 1), 144 * (s * (20 * q - s)) := 𝓬 _ _ _
      _ ≤ ∑ s ∈ 𝒩 (2 * q + 2) (15 * q + 1), 100 * ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 s A))).card := 𝒭 hterm
      _ = 100 * ∑ s ∈ 𝒩 (2 * q + 2) (15 * q + 1), ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 s A))).card :=
          (𝓬 _ _ _).symm
      _ ≤ 100 * (15 * q * N) := 𝒥 100 hpack
  have hcast : ((∑ s ∈ 𝒩 (2 * q + 2) (15 * q + 1), (s * (20 * q - s)) : ℕ) : ℤ) =
      ∑ s ∈ 𝒩 (2 * q + 2) (15 * q + 1), ((s : ℤ) * (20 * (q : ℤ) - s)) := by
    rw [Nat.cast_sum]
    refine 𝓑 rfl fun s hs => ?_
    rw [𝒷] at hs
    rw [Nat.cast_mul, 𝔭 (by omega)]
    push_cast
    ring
  have hquad := sum_Ico_quad q (by omega)
  have hsumZ : (144 : ℤ) * ∑ s ∈ 𝒩 (2 * q + 2) (15 * q + 1),
      ((s : ℤ) * (20 * (q : ℤ) - s)) ≤ 100 * (15 * q * N) := by
    rw [← hcast]
    exact_mod_cast hsum
  have hcardZ : (9604 : ℤ) * N ≤ 2500 * (k : ℤ) ^ 2 := by exact_mod_cast hcard
  have hk2Z : (k : ℤ) ≤ 20 * q + 19 := by exact_mod_cast hk2
  have hqZ : (700 : ℤ) ≤ q := by exact_mod_cast hq700
  have hNZ : (0 : ℤ) ≤ N := 𝕁 N
  have hkZ : (0 : ℤ) ≤ k := 𝕁 k
  have h1 : (144 : ℤ) * (6526 * (q : ℤ) ^ 3 - 99 * (q : ℤ) ^ 2 - 109 * q + 6) ≤
      9000 * q * N := by
    rw [← hquad]
    linarith
  have hksq : (k : ℤ) ^ 2 ≤ (20 * (q : ℤ) + 19) ^ 2 := by nlinarith
  have h2 : (9604 : ℤ) * (9000 * q * N) ≤ 9000 * q * (2500 * (20 * (q : ℤ) + 19) ^ 2) := by
    have hq0 : (0 : ℤ) ≤ 9000 * q := by linarith
    have : (9604 : ℤ) * N ≤ 2500 * (20 * (q : ℤ) + 19) ^ 2 := by linarith
    nlinarith
  have h3 : (9604 : ℤ) * (144 * (6526 * (q : ℤ) ^ 3 - 99 * (q : ℤ) ^ 2 - 109 * q + 6)) ≤
      9000 * q * (2500 * (20 * (q : ℤ) + 19) ^ 2) := by linarith
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := by positivity
  have hq3 : 700 * (q : ℤ) ^ 2 ≤ (q : ℤ) ^ 3 := by nlinarith
  nlinarith

lemma sums_mono {C C' : Finset ℕ} (h : C ⊆ C') (s : ℕ) : (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 s C)) ⊆ (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 s C')) := 𝓖 (𝕱 h)

lemma exists_enum (A : Finset ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ A = (𝒞 A.card).image f := by
  induction A using 𝔆 with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert a A hmax ih =>
    obtain ⟨f, hf, hA⟩ := ih
    have ha : a ∉ A := fun h => (hmax a h).false
    have hfA : ∀ i, i < A.card → f i < a := by
      intro i hi
      apply hmax
      rw [hA]
      exact 𝓴 f (𝒜.mpr hi)
    refine ⟨fun i => if i < A.card then f i else a + (i - A.card), ?_, ?_⟩
    · intro i j hij
      dsimp only
      split_ifs with h1 h2 h2
      · exact hf hij
      · have := hfA i h1
        omega
      · omega
      · omega
    · rw [𝒪 ha, 𝕯, 𝕾]
      have e1 : (if A.card < A.card then f A.card else a + (A.card - A.card)) = a := by simp
      have e2 : (𝒞 A.card).image
          (fun i => if i < A.card then f i else a + (i - A.card)) =
          (𝒞 A.card).image f := by
        refine 𝕿 fun i hi => ?_
        have hi' : i < A.card := 𝒜.mp hi
        simp [hi']
      rw [e1, e2, ← hA]

lemma bottom_le {f : ℕ → ℕ} (hf : Monotone f) : ∀ (s : ℕ) (U : Finset ℕ) (i : ℕ),
    U.card = s → (∀ u ∈ U, i ≤ u) → ∑ j ∈ 𝒞 s, f (i + j) ≤ ∑ u ∈ U, f u := by
  intro s
  induction s with
  | zero => intro U i _ _; simp
  | succ s ih =>
    intro U i hU hlow
    have hne : U.Nonempty := 𝒽.mp (by omega)
    have hmem := 𝓈 U hne
    have hsub : U ⊆ 𝓅 i (U.max' hne) := fun u hu =>
      𝓄.mpr ⟨hlow u hu, 𝓭 U u hu⟩
    have hc := 𝒤 hsub
    rw [𝓶, hU] at hc
    have h1 : f (i + s) ≤ f (U.max' hne) := hf (by omega)
    have h2 := ih (U.erase (U.max' hne)) i (by rw [𝒹 hmem, hU]; rfl)
      (fun u hu => hlow u (𝒴 hu))
    rw [𝓠, ← 𝓮 U f hmem]
    omega

lemma top_ge {f : ℕ → ℕ} (hf : Monotone f) : ∀ (s : ℕ) (U : Finset ℕ) (e : ℕ),
    U.card = s → (∀ u ∈ U, u < e) → ∑ u ∈ U, f u ≤ ∑ j ∈ 𝒞 s, f (e - s + j) := by
  intro s
  induction s with
  | zero => intro U e hU _; simp [𝔱.mp hU]
  | succ s ih =>
    intro U e hU hup
    have hne : U.Nonempty := 𝒽.mp (by omega)
    have hmem := 𝓡 U hne
    have hsub : U ⊆ 𝒩 (U.min' hne) e := fun u hu =>
      𝒷.mpr ⟨𝓆 U u hu, hup u hu⟩
    have hc := 𝒤 hsub
    rw [𝓪, hU] at hc
    have h1 : f (U.min' hne) ≤ f (e - (s + 1) + 0) := hf (by omega)
    have h2 := ih (U.erase (U.min' hne)) e (by rw [𝒹 hmem, hU]; rfl)
      (fun u hu => hup u (𝒴 hu))
    have h3 : ∑ j ∈ 𝒞 s, f (e - (s + 1) + (j + 1)) =
        ∑ j ∈ 𝒞 s, f (e - s + j) := 𝓑 rfl fun j _ => by
        have : e - (s + 1) + (j + 1) = e - s + j := by omega
        rw [this]
    rw [𝔇, h3, ← 𝓮 U f hmem]
    omega

lemma sums_blk_bounds {f : ℕ → ℕ} (hf : StrictMono f) {i m s x : ℕ}
    (hx : x ∈ (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 s ((𝒢 f (𝒩 i (i + m))))))) :
    ∑ j ∈ 𝒞 s, f (i + j) ≤ x ∧ x ≤ ∑ j ∈ 𝒞 s, f (i + m - s + j) := by
  obtain ⟨T, hT, rfl⟩ := 𝒝.mp hx
  rw [𝒨] at hT
  obtain ⟨U, hU, rfl⟩ := 𝕩.mp hT.1
  have hcard : U.card = s := by
    rw [← hT.2, 𝒶 U hf.injective]
  rw [𝓍 (fun _ _ _ _ h => hf.injective h)]
  exact ⟨bottom_le hf.monotone s U i hcard (fun u hu => (𝒷.mp (hU hu)).1),
    top_ge hf.monotone s U (i + m) hcard (fun u hu => (𝒷.mp (hU hu)).2)⟩

lemma shift_le {f : ℕ → ℕ} (hf : Monotone f) {a b : ℕ} (h : a ≤ b) (s : ℕ) :
    ∑ j ∈ 𝒞 s, f (a + j) ≤ ∑ j ∈ 𝒞 s, f (b + j) := 𝒭 fun j _ => hf (by omega)

lemma shift_lt {f : ℕ → ℕ} (hf : StrictMono f) {a b : ℕ} (h : a < b) {s : ℕ} (hs : 0 < s) :
    ∑ j ∈ 𝒞 s, f (a + j) < ∑ j ∈ 𝒞 s, f (b + j) := 𝕥 (𝔤.mpr (by omega))
    fun j _ => hf (by omega)

lemma compl_card (C : Finset ℕ) (s t : ℕ) (h : C.card = s + t) :
    ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 t C))).card ≤ ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 s C))).card := by
  have hsub : (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 t C)) ⊆ ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 s C))).image (fun x => (∑ c ∈ C, c) - x) := by
    intro y hy
    obtain ⟨T, hT, rfl⟩ := 𝒝.mp hy
    rw [𝒨] at hT
    refine 𝒝.mpr ⟨∑ x ∈ C \ T, x, 𝒝.mpr ⟨C \ T, ?_, rfl⟩, ?_⟩
    · rw [𝒨]
      refine ⟨𝓺, ?_⟩
      rw [𝔟 hT.1, h, hT.2]
      omega
    · have := 𝔘 (f := fun x => x) hT.1
      omega
  exact (𝒤 hsub).trans 𝓙

lemma exists_small (n : ℕ) (g : ℕ → ℕ) (X : ℕ) (hn : 0 < n)
    (h : ∑ l ∈ 𝒞 n, g l ≤ X) : ∃ l, l < n ∧ n * g l ≤ X := by
  obtain ⟨l, hl, hmin⟩ := 𝔨 (𝒞 n) g
    (𝔤.mpr (by omega))
  refine ⟨l, 𝒜.mp hl, le_trans ?_ h⟩
  calc n * g l = ∑ _l' ∈ 𝒞 n, g l := by simp
    _ ≤ ∑ l' ∈ 𝒞 n, g l' := 𝒭 hmin

lemma almost_disjoint_count {f : ℕ → ℕ} (hf : StrictMono f) (s n k : ℕ)
    (hk : 4 * n + s ≤ k) :
    ∑ l ∈ 𝒞 n, ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 s ((𝒢 f (𝒩 (4 * l) ((4 * l) + (s + 4)))))))).card ≤
      ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 s ((𝒢 f (𝒩 0 (0 + k))))))).card + n := by
  set D : ℕ → Finset ℕ := fun l => ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 s ((𝒢 f (𝒩 (4 * l) ((4 * l) + (s + 4)))))))).erase
    (∑ j ∈ 𝒞 s, f (4 * l + (s + 4) - s + j)) with hD
  have key : ∀ l l', l < l' → Disjoint (D l) (D l') := by
    intro l l' hll
    refine 𝒱.mpr fun x hx hx' => ?_
    rw [hD] at hx hx'
    dsimp only at hx hx'
    have h1 := (sums_blk_bounds hf (𝒴 hx)).2
    have h1' := 𝕸 hx
    have h2 := (sums_blk_bounds hf (𝒴 hx')).1
    have h3 := shift_le hf.monotone (by omega : 4 * l + (s + 4) - s ≤ 4 * l') s
    omega
  have hdisj : ((𝒞 n : Finset ℕ) : Set ℕ).PairwiseDisjoint D := by
    intro l _ l' _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key l l' h
    · exact (key l' l h).symm
  have hsub : (𝒞 n).biUnion D ⊆ (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 s ((𝒢 f (𝒩 0 (0 + k)))))) := by
    refine 𝓘.mpr fun l hl => ?_
    have hl' := 𝒜.mp hl
    refine (𝓻 _ _).trans (sums_mono ?_ s)
    refine 𝓖 (𝓷 (𝒼 _) (by omega))
  have hcard := 𝒤 hsub
  rw [𝓰 hdisj] at hcard
  calc ∑ l ∈ 𝒞 n, ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 s ((𝒢 f (𝒩 (4 * l) ((4 * l) + (s + 4)))))))).card
      ≤ ∑ l ∈ 𝒞 n, ((D l).card + 1) := 𝒭 fun l _ => by
          have := 𝕰 (s := (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 s ((𝒢 f (𝒩 (4 * l) ((4 * l) + (s + 4))))))))
            (a := ∑ j ∈ 𝒞 s, f (4 * l + (s + 4) - s + j))
          rw [hD]
          dsimp only
          omega
    _ = ∑ l ∈ 𝒞 n, (D l).card + n := by
        rw [𝒰]
        simp
    _ ≤ ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 s ((𝒢 f (𝒩 0 (0 + k))))))).card + n := 𝓢 hcard n

lemma disjoint_count {f : ℕ → ℕ} (hf : StrictMono f) (i L M : ℕ) (hL : 4 ≤ L) :
    ∑ m ∈ 𝒞 M, ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 4 ((𝒢 f (𝒩 (i + m * L) ((i + m * L) + L))))))).card ≤
      ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 4 ((𝒢 f (𝒩 i (i + (M * L)))))))).card := by
  have key : ∀ m m', m < m' → Disjoint ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 4 ((𝒢 f (𝒩 (i + m * L) ((i + m * L) + L)))))))
      ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 4 ((𝒢 f (𝒩 (i + m' * L) ((i + m' * L) + L))))))) := by
    intro m m' hmm
    refine 𝒱.mpr fun x hx hx' => ?_
    have h1 := (sums_blk_bounds hf hx).2
    have h2 := (sums_blk_bounds hf hx').1
    have h4 : (m + 1) * L ≤ m' * L := 𝒦 L hmm
    rw [𝓾] at h4
    have h3 := shift_lt hf (by omega : i + m * L + L - 4 < i + m' * L) (by omega : 0 < 4)
    omega
  have hdisj : ((𝒞 M : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun m => (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 4 ((𝒢 f (𝒩 (i + m * L) ((i + m * L) + L))))))) := by
    intro m _ m' _ hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key m m' h
    · exact (key m' m h).symm
  have hsub : (𝒞 M).biUnion (fun m => (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 4 ((𝒢 f (𝒩 (i + m * L) ((i + m * L) + L))))))) ⊆
      (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 4 ((𝒢 f (𝒩 i (i + (M * L))))))) := by
    refine 𝓘.mpr fun m hm => ?_
    have hm' := 𝒜.mp hm
    have h4 : (m + 1) * L ≤ M * L := 𝒦 L hm'
    rw [𝓾] at h4
    refine sums_mono ?_ 4
    exact 𝓖 (𝓷 (by omega) (by omega))
  have hcard := 𝒤 hsub
  rw [𝓰 hdisj] at hcard
  exact hcard

theorem prop2_core (A : Finset ℕ) (s L : ℕ) (hk : 8000 ≤ A.card) (h1 : A.card ≤ 10 * s)
    (h2 : 4 * s ≤ 3 * A.card)
    (h3 : 100 * ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card <
      144 * (s * (A.card - s)))
    (hL1 : 1 ≤ L) (hL : 2000 * L ≤ A.card) :
    ∃ B : Finset ℕ, B ⊆ A ∧ B.card = L ∧
      10 * ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card < 58 * L := by
  by_cases hL4 : L < 4
  · obtain ⟨B, hB, hBc⟩ := 𝒳 (by omega : L ≤ A.card)
    refine ⟨B, hB, hBc, ?_⟩
    have : B.powersetCard 4 = ∅ := 𝕲.mpr (by omega)
    rw [this]
    simp
    omega
  obtain ⟨f, hf, hA⟩ := exists_enum A
  obtain ⟨k, hkdef⟩ : ∃ k, A.card = k := ⟨_, rfl⟩
  rw [hkdef] at hk h1 h2 h3 hL hA
  have hA' : A = (𝒢 f (𝒩 0 (0 + k))) := by
    rw [hA, 𝕮]
    rw [𝕒]
  obtain ⟨n, hn⟩ : ∃ n, (k - s) / 4 = n := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, (s + 4) / L = M := ⟨_, rfl⟩
  have hn1 : 4 * n ≤ k - s := by omega
  have hn2 : k - s ≤ 4 * n + 3 := by omega
  have hn3 : 499 ≤ n := by omega
  have hML : M * L ≤ s + 4 := by
    rw [← hM]
    exact 𝔓 _ _
  have hML2 : s + 4 < M * L + L := by
    rw [← hM]
    have := 𝔢 (s + 4) L
    have hmod := 𝕛 (s + 4) (by omega : 0 < L)
    have e : (s + 4) / L * L = L * ((s + 4) / L) := 𝓊 _ _
    omega
  have hM1 : 0 < M := by
    rw [← hM]
    exact 𝕚 (by omega) (by omega)
  
  have hcount := almost_disjoint_count hf s n k (by omega)
  have hcompl : ∑ l ∈ 𝒞 n, ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 4 ((𝒢 f (𝒩 (4 * l) ((4 * l) + (s + 4)))))))).card ≤
      ∑ l ∈ 𝒞 n, ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 s ((𝒢 f (𝒩 (4 * l) ((4 * l) + (s + 4)))))))).card := by
    refine 𝒭 fun l _ => compl_card _ s 4 ?_
    rw [𝒶 _ hf.injective, 𝓪]
    omega
  obtain ⟨l, hl, hlc⟩ := exists_small n _ _ (by omega) (hcompl.trans hcount)
  
  have hcount2 := disjoint_count hf (4 * l) L M (by omega)
  have hsub2 : (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 4 ((𝒢 f (𝒩 (4 * l) ((4 * l) + (M * L))))))) ⊆ (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 4 ((𝒢 f (𝒩 (4 * l) ((4 * l) + (s + 4))))))) :=
    sums_mono (𝓖 (𝓷 (le_refl _) (by omega))) 4
  obtain ⟨m, hm, hmc⟩ := exists_small M _ _ hM1
    (hcount2.trans (𝒤 hsub2))
  have h4 : (m + 1) * L ≤ M * L := 𝒦 L hm
  rw [𝓾] at h4
  refine ⟨(𝒢 f (𝒩 (4 * l + m * L) ((4 * l + m * L) + L))), ?_, ?_, ?_⟩
  · rw [hA']
    exact 𝓖 (𝓷 (𝒼 _) (by omega))
  · rw [𝒶 _ hf.injective, 𝓪]
    omega
  · rw [← hA'] at hlc
    obtain ⟨X, hX⟩ : ∃ X, ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 s A))).card = X := ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c, ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 4 ((𝒢 f (𝒩 (4 * l) ((4 * l) + (s + 4)))))))).card = c := ⟨_, rfl⟩
    obtain ⟨c', hc'⟩ : ∃ c', ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 4 ((𝒢 f (𝒩 (4 * l + m * L) ((4 * l + m * L) + L))))))).card = c' := ⟨_, rfl⟩
    change 100 * ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 s A))).card < _ at h3
    rw [hX] at h3 hlc
    rw [hc] at hlc hmc
    rw [hc'] at hmc ⊢
    by_contra hcon
    have hcon' : 58 * L ≤ 10 * c' := by omega
    have ha : M * (58 * L) ≤ M * (10 * c') := 𝒥 M hcon'
    have hb : 58 * (M * L) ≤ 10 * c := by nlinarith
    have hb2 : 5771 * s + 29000 ≤ 1000 * c := by omega
    have hsD : s * (k - s) ≤ s * (4 * n + 3) := 𝒥 s hn2
    have hd : n * (5771 * s + 29000) ≤ n * (1000 * c) := 𝒥 n hb2
    have he : 499 * s ≤ n * s := 𝒦 s hn3
    nlinarith

theorem prop2_explicit {N : ℕ} (hN : 10 ^ 8 ≤ N) {A : Finset ℕ}
    (hsub : (A : Set ℕ) ⊆ Set.Icc 1 N)
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (hcard : 9604 * N ≤ 2500 * A.card ^ 2) {L : ℕ} (hL1 : 1 ≤ L) (hL : 2000 * L ≤ A.card) :
    ∃ B : Finset ℕ, B ⊆ A ∧ B.card = L ∧
      10 * ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card < 58 * L := by
  obtain ⟨s, h1, h2, h3⟩ := prop1_explicit hN hsub hadm hcard
  have hk : 8000 ≤ A.card := by
    by_contra hlt
    have hlt' : A.card ≤ 7999 := by omega
    have : A.card ^ 2 ≤ 7999 ^ 2 := 𝔾 hlt' 2
    omega
  exact prop2_core A s L hk h1 h2 h3 hL1 hL

theorem prop2 : ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N → ∀ A : Finset ℕ, (A : Set ℕ) ⊆ Set.Icc 1 N →
    (∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card → T₁.card ≠ T₂.card →
      ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x) →
    9604 * N ≤ 2500 * A.card ^ 2 →
    ∀ L : ℕ, 1 ≤ L → 2000 * L ≤ A.card →
      ∃ B : Finset ℕ, B ⊆ A ∧ B.card = L ∧
        10 * ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card < 58 * L :=
  ⟨10 ^ 8, fun _ hN _ hsub hadm hcard _ hL1 hL => prop2_explicit hN hsub hadm hcard hL1 hL⟩

end OMA.DF.Prop2

namespace OMA.Freiman3k4

open Finset
open scoped Pointwise

lemma pigeon (B : Finset ℤ) (lo hi : ℤ) (hle : lo ≤ hi) (hB : ∀ x ∈ B, lo ≤ x ∧ x ≤ hi)
    (hcard : hi - lo + 1 < 2 * (B.card : ℤ)) : lo + hi ∈ B + B := by
  classical
  have h1 : B ⊆ Icc lo hi := fun x hx => mem_Icc.2 (hB x hx)
  have h2 : B.image (fun x => lo + hi - x) ⊆ Icc lo hi := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    have := hB x hx
    exact mem_Icc.2 ⟨by omega, by omega⟩
  have h3 : (B.image (fun x => lo + hi - x)).card = B.card :=
    card_image_of_injective _ (fun x y h => by
      have h' : lo + hi - x = lo + hi - y := h
      omega)
  have h4 : (Icc lo hi).card < B.card + (B.image (fun x => lo + hi - x)).card := by
    have hI := 𝔙 lo hi
    omega
  obtain ⟨z, hz⟩ := inter_nonempty_of_card_lt_card_add_card h1 h2 h4
  obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
  obtain ⟨x, hx, hxz⟩ := mem_image.1 hz2
  exact mem_add.2 ⟨z, hz1, x, hx, by omega⟩

lemma count_succ (A : Finset ℤ) (u s : ℤ) (hs : s ∈ A) (hus : u < s)
    (hgap : ∀ t ∈ A, t ≤ u ∨ s ≤ t) :
    (A.filter (fun a => a ≤ s)).card = (A.filter (fun a => a ≤ u)).card + 1 := by
  have h : A.filter (fun a => a ≤ s) = insert s (A.filter (fun a => a ≤ u)) := by
    ext t
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases hgap t h1 with h | h
      · exact Or.inr ⟨h1, h⟩
      · exact Or.inl (le_antisymm h2 h)
    · rintro (h | ⟨h1, h2⟩)
      · rw [h]; exact ⟨hs, le_rfl⟩
      · exact ⟨h1, by omega⟩
  rw [h, card_insert_of_notMem]
  simp only [mem_filter, not_and, not_le]
  intro _
  exact hus

lemma count_pred (A : Finset ℤ) (u s : ℤ) (hu : u ∈ A) (hus : u < s)
    (hgap : ∀ t ∈ A, t ≤ u ∨ s ≤ t) :
    (A.filter (fun a => u ≤ a)).card = (A.filter (fun a => s ≤ a)).card + 1 := by
  have h : A.filter (fun a => u ≤ a) = insert u (A.filter (fun a => s ≤ a)) := by
    ext t
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases hgap t h1 with h | h
      · exact Or.inl (le_antisymm h h2)
      · exact Or.inr ⟨h1, h⟩
    · rintro (h | ⟨h1, h2⟩)
      · rw [h]; exact ⟨hu, le_rfl⟩
      · exact ⟨h1, by omega⟩
  rw [h, card_insert_of_notMem]
  simp only [mem_filter, not_and, not_le]
  intro _
  exact hus

lemma count_ge (A : Finset ℤ) (x : ℤ) (hx : x ∈ A) :
    (A.filter (fun a => a ≤ x)).card + (A.filter (fun a => x ≤ a)).card = A.card + 1 := by
  have h1 : A.filter (fun a => x ≤ a) = insert x (A.filter (fun a => ¬ a ≤ x)) := by
    ext t
    simp only [mem_filter, mem_insert, not_le]
    constructor
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h2 with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨h1, h⟩
    · rintro (h | ⟨h1, h2⟩)
      · rw [h]; exact ⟨hx, le_rfl⟩
      · exact ⟨h1, le_of_lt h2⟩
  have h2 : x ∉ A.filter (fun a => ¬ a ≤ x) := by simp
  rw [h1, card_insert_of_notMem h2]
  have h3 := card_filter_add_card_filter_not (s := A) (fun a => a ≤ x)
  omega

lemma descent (A : Finset ℤ) (x x' v : ℤ) (hx : x ∈ A) (hx' : x' ∈ A)
    (h1 : v < x - 2 * ((A.filter (fun a => a ≤ x)).card : ℤ))
    (h2 : x' - 2 * ((A.filter (fun a => a ≤ x')).card : ℤ) ≤ v) (hlt : x < x') :
    ∃ u ∈ A, u + 1 ∈ A ∧ x ≤ u ∧ u + 1 ≤ x' ∧
      u - 2 * ((A.filter (fun a => a ≤ u)).card : ℤ) = v + 1 ∧
      (u + 1) - 2 * ((A.filter (fun a => a ≤ u + 1)).card : ℤ) = v := by
  classical
  have hxP : x ∈ A.filter
      (fun t => t ≤ x' ∧ v < t - 2 * ((A.filter (fun a => a ≤ t)).card : ℤ)) :=
    mem_filter.2 ⟨hx, le_of_lt hlt, h1⟩
  have hPne : (A.filter
      (fun t => t ≤ x' ∧ v < t - 2 * ((A.filter (fun a => a ≤ t)).card : ℤ))).Nonempty :=
    ⟨x, hxP⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (A.filter
      (fun t => t ≤ x' ∧ v < t - 2 * ((A.filter (fun a => a ≤ t)).card : ℤ))).max' hPne :=
    ⟨_, rfl⟩
  have huP := max'_mem _ hPne
  rw [← hu] at huP
  obtain ⟨huA, hux', huv⟩ := mem_filter.1 huP
  have hxu : x ≤ u := by rw [hu]; exact le_max' _ _ hxP
  have hune : u ≠ x' := by
    intro e
    rw [e] at huv
    omega
  have hult : u < x' := lt_of_le_of_ne hux' hune
  have hQne : (A.filter (fun t => u < t)).Nonempty := ⟨x', mem_filter.2 ⟨hx', hult⟩⟩
  obtain ⟨s, hs⟩ : ∃ s, s = (A.filter (fun t => u < t)).min' hQne := ⟨_, rfl⟩
  have hsQ := min'_mem _ hQne
  rw [← hs] at hsQ
  obtain ⟨hsA, hus⟩ := mem_filter.1 hsQ
  have hsx' : s ≤ x' := by rw [hs]; exact min'_le _ _ (mem_filter.2 ⟨hx', hult⟩)
  have hgap : ∀ t ∈ A, t ≤ u ∨ s ≤ t := by
    intro t ht
    by_cases h : t ≤ u
    · exact Or.inl h
    · right
      rw [hs]
      exact min'_le _ _ (mem_filter.2 ⟨ht, not_le.1 h⟩)
  have hcs := count_succ A u s hsA hus hgap
  have hsnot : ¬ (v < s - 2 * ((A.filter (fun a => a ≤ s)).card : ℤ)) := by
    intro h
    have : s ≤ u := by
      rw [hu]
      exact le_max' _ _ (mem_filter.2 ⟨hsA, hsx', h⟩)
    omega
  have hs1 : s = u + 1 := by omega
  rw [hs1] at hsA hcs hsnot hsx'
  exact ⟨u, huA, hsA, hxu, hsx', by omega, by omega⟩

lemma easy_bound (A : Finset ℤ) (a0 M : ℤ) (ha0 : a0 ∈ A) (hM : M ∈ A)
    (hmin : ∀ x ∈ A, a0 ≤ x) (hmax : ∀ x ∈ A, x ≤ M)
    (hw : M - a0 + 3 ≤ 2 * (A.card : ℤ)) :
    M - a0 + (A.card : ℤ) ≤ ((A + A).card : ℤ) := by
  classical
  have key : ∀ t, a0 ≤ t → t ≤ M → t ∉ A → a0 + t ∈ A + A ∨ t + M ∈ A + A := by
    intro t h1 h2 ht
    by_contra hcon
    push Not at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    have e1 : 2 * ((A.filter (fun a => a ≤ t)).card : ℤ) ≤ t - a0 + 1 := by
      by_contra hlt
      rw [not_le] at hlt
      have := pigeon (A.filter (fun a => a ≤ t)) a0 t h1
        (fun x hx => ⟨hmin x (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩) hlt
      exact hc1 (add_subset_add (filter_subset _ _) (filter_subset _ _) this)
    have e2 : 2 * ((A.filter (fun a => ¬ a ≤ t)).card : ℤ) ≤ M - t + 1 := by
      by_contra hlt
      rw [not_le] at hlt
      have := pigeon (A.filter (fun a => ¬ a ≤ t)) t M h2
        (fun x hx => ⟨by have := (mem_filter.1 hx).2; omega, hmax x (mem_filter.1 hx).1⟩) hlt
      exact hc2 (add_subset_add (filter_subset _ _) (filter_subset _ _) this)
    have e3 := card_filter_add_card_filter_not (s := A) (fun a => a ≤ t)
    omega
  obtain ⟨f, hf⟩ : ∃ f : ℤ → ℤ, ∀ t, f t = if a0 + t ∈ A + A then a0 + t else t + M :=
    ⟨_, fun _ => rfl⟩
  have h00 : a0 + a0 ∈ A + A := add_mem_add ha0 ha0
  have hfmem : ∀ t ∈ Icc a0 M, f t ∈ A + A := by
    intro t ht
    obtain ⟨h1, h2⟩ := mem_Icc.1 ht
    by_cases h : a0 + t ∈ A + A
    · rw [hf, if_pos h]; exact h
    · rw [hf, if_neg h]
      by_cases hA : t ∈ A
      · exact absurd (add_mem_add ha0 hA) h
      · rcases key t h1 h2 hA with h' | h'
        · exact absurd h' h
        · exact h'
  have hfinj : 𝔑 f (Icc a0 M : Finset ℤ) := by
    intro t ht t' ht' hEq
    have ht1 := mem_Icc.1 (mem_coe.1 ht)
    have ht1' := mem_Icc.1 (mem_coe.1 ht')
    by_cases h : a0 + t ∈ A + A <;> by_cases h' : a0 + t' ∈ A + A
    · rw [hf, hf, if_pos h, if_pos h'] at hEq; omega
    · rw [hf, hf, if_pos h, if_neg h'] at hEq
      have : t' ≠ a0 := fun e => h' (e ▸ h00)
      omega
    · rw [hf, hf, if_neg h, if_pos h'] at hEq
      have : t ≠ a0 := fun e => h (e ▸ h00)
      omega
    · rw [hf, hf, if_neg h, if_neg h'] at hEq; omega
  have hdisj : Disjoint ((Icc a0 M).image f) ((A.erase a0).image (fun x => x + M)) := by
    rw [disjoint_left]
    intro z hz1 hz2
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hz1
    obtain ⟨x, hx, hxe⟩ := mem_image.1 hz2
    have ht1 := mem_Icc.1 ht
    have hxA := (mem_erase.1 hx).2
    have hxne := (mem_erase.1 hx).1
    have := hmin x hxA
    by_cases h : a0 + t ∈ A + A
    · rw [hf, if_pos h] at hxe; omega
    · rw [hf, if_neg h] at hxe
      have hxt : t = x := by omega
      exact h (hxt ▸ add_mem_add ha0 hxA)
  have hsub : (Icc a0 M).image f ∪ (A.erase a0).image (fun x => x + M) ⊆ A + A := by
    apply union_subset
    · intro z hz
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hz
      exact hfmem t ht
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact add_mem_add (mem_erase.1 hx).2 hM
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injOn hfinj,
    card_image_of_injective _ (add_left_injective M), card_erase_of_mem ha0, 𝔙] at hc
  have hle : a0 ≤ M := hmin M hM
  have hpos : 1 ≤ A.card := card_pos.2 ⟨a0, ha0⟩
  omega

lemma dense_low (L : Finset ℤ) (a0 : ℤ) (hmin : ∀ x ∈ L, a0 ≤ x)
    (hd : ∀ x ∈ L, x ≠ a0 → x - a0 + 3 ≤ 2 * ((L.filter (fun a => a ≤ x)).card : ℤ))
    (r : ℤ) (hr0 : 0 ≤ r) (hr : r + 2 ≤ 2 * (L.card : ℤ)) : 2 * a0 + r ∈ L + L := by
  classical
  have hB : ∀ x ∈ L.filter (fun a => a ≤ a0 + r), a0 ≤ x ∧ x ≤ a0 + r :=
    fun x hx => ⟨hmin x (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩
  have hcard : (a0 + r) - a0 + 1 < 2 * ((L.filter (fun a => a ≤ a0 + r)).card : ℤ) := by
    by_cases hall : ∀ x ∈ L, x ≤ a0 + r
    · have h : L.filter (fun a => a ≤ a0 + r) = L := filter_true_of_mem hall
      rw [h]; omega
    · push Not at hall
      obtain ⟨x0, hx0, hx0r⟩ := hall
      have hQne : (L.filter (fun t => a0 + r < t)).Nonempty :=
        ⟨x0, mem_filter.2 ⟨hx0, hx0r⟩⟩
      obtain ⟨s, hs⟩ : ∃ s, s = (L.filter (fun t => a0 + r < t)).min' hQne := ⟨_, rfl⟩
      have hsQ := min'_mem _ hQne
      rw [← hs] at hsQ
      obtain ⟨hsL, hsr⟩ := mem_filter.1 hsQ
      have hgap : ∀ t ∈ L, t ≤ a0 + r ∨ s ≤ t := by
        intro t ht
        by_cases h : t ≤ a0 + r
        · exact Or.inl h
        · right
          rw [hs]
          exact min'_le _ _ (mem_filter.2 ⟨ht, not_le.1 h⟩)
      have hcs := count_succ L (a0 + r) s hsL hsr hgap
      have := hd s hsL (by omega)
      omega
  have h := pigeon _ a0 (a0 + r) (by omega) hB hcard
  have h2 : a0 + (a0 + r) = 2 * a0 + r := by ring
  rw [h2] at h
  exact add_subset_add (filter_subset _ _) (filter_subset _ _) h

lemma dense_high (U : Finset ℤ) (M : ℤ) (hmax : ∀ x ∈ U, x ≤ M)
    (hd : ∀ x ∈ U, x ≠ M → M - x + 3 ≤ 2 * ((U.filter (fun a => x ≤ a)).card : ℤ))
    (r : ℤ) (hr0 : 0 ≤ r) (hr : r + 2 ≤ 2 * (U.card : ℤ)) : 2 * M - r ∈ U + U := by
  classical
  have hB : ∀ x ∈ U.filter (fun a => M - r ≤ a), M - r ≤ x ∧ x ≤ M :=
    fun x hx => ⟨(mem_filter.1 hx).2, hmax x (mem_filter.1 hx).1⟩
  have hcard : M - (M - r) + 1 < 2 * ((U.filter (fun a => M - r ≤ a)).card : ℤ) := by
    by_cases hall : ∀ x ∈ U, M - r ≤ x
    · have h : U.filter (fun a => M - r ≤ a) = U := filter_true_of_mem hall
      rw [h]; omega
    · push Not at hall
      obtain ⟨x0, hx0, hx0r⟩ := hall
      have hQne : (U.filter (fun t => t < M - r)).Nonempty :=
        ⟨x0, mem_filter.2 ⟨hx0, hx0r⟩⟩
      obtain ⟨s, hs⟩ : ∃ s, s = (U.filter (fun t => t < M - r)).max' hQne := ⟨_, rfl⟩
      have hsQ := max'_mem _ hQne
      rw [← hs] at hsQ
      obtain ⟨hsU, hsr⟩ := mem_filter.1 hsQ
      have hgap : ∀ t ∈ U, t ≤ s ∨ M - r ≤ t := by
        intro t ht
        by_cases h : M - r ≤ t
        · exact Or.inr h
        · left
          have hle := le_max' (U.filter (fun t => t < M - r)) t
            (mem_filter.2 ⟨ht, not_le.1 h⟩)
          rw [← hs] at hle
          exact hle
      have hcs := count_pred U s (M - r) hsU hsr hgap
      have hsM : s ≠ M := by omega
      have := hd s hsU hsM
      omega
  have h := pigeon _ (M - r) M (by omega) hB hcard
  have h2 : M - r + M = 2 * M - r := by ring
  rw [h2] at h
  exact add_subset_add (filter_subset _ _) (filter_subset _ _) h

lemma jump (A : Finset ℤ) (a0 M s : ℤ) (ha0 : a0 ∈ A) (hM : M ∈ A)
    (hmin : ∀ x ∈ A, a0 ≤ x) (hmax : ∀ x ∈ A, x ≤ M) (hs1 : a0 ≤ s) (hs2 : s < M)
    (hw : 2 * (A.card : ℤ) ≤ M - a0 + 3)
    (hlow : ∀ x ∈ A, a0 < x → x ≤ s →
      x + 3 ≤ a0 + 2 * ((A.filter (fun a => a ≤ x)).card : ℤ))
    (hhigh : ∀ x ∈ A, s < x → x < M →
      M + 2 * ((A.filter (fun a => a ≤ x)).card : ℤ) + 1 ≤ x + 2 * (A.card : ℤ)) :
    3 * A.card ≤ (A + A).card + 3 := by
  classical
  obtain ⟨L, hL⟩ : ∃ L, L = A.filter (fun a => a ≤ s) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = A.filter (fun a => ¬ a ≤ s) := ⟨_, rfl⟩
  have hLU : L.card + U.card = A.card := by
    rw [hL, hU]; exact card_filter_add_card_filter_not _
  have ha0L : a0 ∈ L := by rw [hL]; exact mem_filter.2 ⟨ha0, hs1⟩
  have hMU : M ∈ U := by rw [hU]; exact mem_filter.2 ⟨hM, not_le.2 hs2⟩
  have hLA : L ⊆ A := by rw [hL]; exact filter_subset _ _
  have hUA : U ⊆ A := by rw [hU]; exact filter_subset _ _
  have hLs : ∀ x ∈ L, x ≤ s := fun x hx => by rw [hL] at hx; exact (mem_filter.1 hx).2
  have hUs : ∀ x ∈ U, s < x := fun x hx => by rw [hU] at hx; exact not_le.1 (mem_filter.1 hx).2
  have hl1 : 1 ≤ L.card := card_pos.2 ⟨a0, ha0L⟩
  have hu1 : 1 ≤ U.card := card_pos.2 ⟨M, hMU⟩
  have hcL : ∀ x ∈ L, L.filter (fun a => a ≤ x) = A.filter (fun a => a ≤ x) := by
    intro x hx
    have hxs := hLs x hx
    rw [hL]
    ext t
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
  have hcU : ∀ x ∈ U, U.filter (fun a => x ≤ a) = A.filter (fun a => x ≤ a) := by
    intro x hx
    have hxs := hUs x hx
    rw [hU]
    ext t
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by omega⟩, h3⟩
  have hLsmall : ∀ x ∈ L, x + 2 * (U.card : ℤ) < M + 2 := by
    intro x hx
    have hxA := hLA hx
    have hxs := hLs x hx
    rcases eq_or_lt_of_le (hmin x hxA) with h | h
    · omega
    · have h1 := hlow x hxA h hxs
      have h2 : (A.filter (fun a => a ≤ x)).card ≤ L.card := by
        rw [← hcL x hx]; exact card_le_card (filter_subset _ _)
      omega
  have hUbig : ∀ y ∈ U, a0 + 2 * (L.card : ℤ) < y + 2 := by
    intro y hy
    have hyA := hUA hy
    have hys := hUs y hy
    rcases eq_or_lt_of_le (hmax y hyA) with h | h
    · omega
    · have h1 := hhigh y hyA hys h
      have h2 : (A.filter (fun a => y ≤ a)).card ≤ U.card := by
        rw [← hcU y hy]; exact card_le_card (filter_subset _ _)
      have h3 := count_ge A y hyA
      omega
  have hdL : ∀ r : ℤ, 0 ≤ r → r + 2 ≤ 2 * (L.card : ℤ) → 2 * a0 + r ∈ L + L := by
    intro r hr0 hr
    refine dense_low L a0 (fun x hx => hmin x (hLA hx)) ?_ r hr0 hr
    intro x hx hne
    rw [hcL x hx]
    have hxA := hLA hx
    have := hlow x hxA (lt_of_le_of_ne (hmin x hxA) (Ne.symm hne)) (hLs x hx)
    omega
  have hdU : ∀ r : ℤ, 0 ≤ r → r + 2 ≤ 2 * (U.card : ℤ) → 2 * M - r ∈ U + U := by
    intro r hr0 hr
    refine dense_high U M (fun x hx => hmax x (hUA hx)) ?_ r hr0 hr
    intro x hx hne
    rw [hcU x hx]
    have hxA := hUA hx
    have := hhigh x hxA (hUs x hx) (lt_of_le_of_ne (hmax x hxA) hne)
    have h3 := count_ge A x hxA
    omega
  have hLLA : L + L ⊆ A + A := add_subset_add hLA hLA
  have hUUA : U + U ⊆ A + A := add_subset_add hUA hUA
  have hLUA : L + U ⊆ A + A := add_subset_add hLA hUA
  have hI1 : Icc (2 * a0) (2 * a0 + 2 * (L.card : ℤ) - 2) ⊆ A + A := by
    intro z hz
    obtain ⟨h1, h2⟩ := mem_Icc.1 hz
    have h := hdL (z - 2 * a0) (by omega) (by omega)
    have e : 2 * a0 + (z - 2 * a0) = z := by ring
    rw [e] at h
    exact hLLA h
  have hI3 : Icc (2 * M - 2 * (U.card : ℤ) + 2) (2 * M) ⊆ A + A := by
    intro z hz
    obtain ⟨h1, h2⟩ := mem_Icc.1 hz
    have h := hdU (2 * M - z) (by omega) (by omega)
    have e : 2 * M - (2 * M - z) = z := by ring
    rw [e] at h
    exact hUUA h
  have hmid : ∀ z ∈ L + U,
      2 * a0 + 2 * (L.card : ℤ) - 2 < z ∧ z < 2 * M - 2 * (U.card : ℤ) + 2 := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
    have h1 := hLsmall x hx
    have h2 := hUbig y hy
    have h3 := hmin x (hLA hx)
    have h4 := hmax y (hUA hy)
    constructor <;> omega
  have hd12 : Disjoint (Icc (2 * a0) (2 * a0 + 2 * (L.card : ℤ) - 2)) (L + U) := by
    rw [disjoint_left]
    intro z hz1 hz2
    have h1 := (mem_Icc.1 hz1).2
    have h2 := (hmid z hz2).1
    omega
  have hd3 : Disjoint (Icc (2 * a0) (2 * a0 + 2 * (L.card : ℤ) - 2) ∪ (L + U))
      (Icc (2 * M - 2 * (U.card : ℤ) + 2) (2 * M)) := by
    rw [disjoint_left]
    intro z hz1 hz2
    have h3 := (mem_Icc.1 hz2).1
    rcases mem_union.1 hz1 with h | h
    · have h1 := (mem_Icc.1 h).2
      have h2 := hmin M hM
      omega
    · have h2 := (hmid z h).2
      omega
  have hsub : Icc (2 * a0) (2 * a0 + 2 * (L.card : ℤ) - 2) ∪ (L + U) ∪
      Icc (2 * M - 2 * (U.card : ℤ) + 2) (2 * M) ⊆ A + A :=
    union_subset (union_subset hI1 hLUA) hI3
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hd3, card_union_of_disjoint hd12, 𝔙, 𝔙] at hc
  have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd (s := L) (t := U)
    ⟨a0, ha0L⟩ ⟨M, hMU⟩
  omega

lemma overlap_fwd (A : Finset ℤ) (y q : ℤ) (hyq : y < q)
    (hgap : ∀ a ∈ A, a ≤ 2 * y - q ∨ a = y ∨ q ≤ a) :
    ((A.filter (fun a => a ≤ q) + A.filter (fun a => a ≤ q)) ∩
      (A.filter (fun a => y ≤ a) + A.filter (fun a => y ≤ a))).card ≤ 3 := by
  have hsub : ((A.filter (fun a => a ≤ q) + A.filter (fun a => a ≤ q)) ∩
      (A.filter (fun a => y ≤ a) + A.filter (fun a => y ≤ a))) ⊆
      ({2 * y, y + q, 2 * q} : Finset ℤ) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
    obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 hz1
    obtain ⟨c, hc, d, hd, hcd⟩ := mem_add.1 hz2
    obtain ⟨haA, haq⟩ := mem_filter.1 ha
    obtain ⟨hbA, hbq⟩ := mem_filter.1 hb
    obtain ⟨hcA, hcy⟩ := mem_filter.1 hc
    obtain ⟨hdA, hdy⟩ := mem_filter.1 hd
    simp only [mem_insert, mem_singleton]
    rcases hgap a haA with h1 | h1 | h1 <;> rcases hgap b hbA with h2 | h2 | h2 <;> omega
  exact (card_le_card hsub).trans card_le_three

lemma overlap_bwd (A : Finset ℤ) (p y : ℤ) (hpy : p < y)
    (hgap : ∀ a ∈ A, a ≤ p ∨ a = y ∨ 2 * y - p ≤ a) :
    ((A.filter (fun a => a ≤ y) + A.filter (fun a => a ≤ y)) ∩
      (A.filter (fun a => p ≤ a) + A.filter (fun a => p ≤ a))).card ≤ 3 := by
  have hsub : ((A.filter (fun a => a ≤ y) + A.filter (fun a => a ≤ y)) ∩
      (A.filter (fun a => p ≤ a) + A.filter (fun a => p ≤ a))) ⊆
      ({2 * p, p + y, 2 * y} : Finset ℤ) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
    obtain ⟨a, ha, b, hb, hab⟩ := mem_add.1 hz1
    obtain ⟨c, hc, d, hd, hcd⟩ := mem_add.1 hz2
    obtain ⟨haA, haq⟩ := mem_filter.1 ha
    obtain ⟨hbA, hbq⟩ := mem_filter.1 hb
    obtain ⟨hcA, hcy⟩ := mem_filter.1 hc
    obtain ⟨hdA, hdy⟩ := mem_filter.1 hd
    simp only [mem_insert, mem_singleton]
    rcases hgap c hcA with h1 | h1 | h1 <;> rcases hgap d hdA with h2 | h2 | h2 <;> omega
  exact (card_le_card hsub).trans card_le_three

lemma split_finish (A L U : Finset ℤ)
    (IH : ∀ X : Finset ℤ, X.card < A.card →
      (∀ d : ℤ, (∀ x ∈ X, ∀ y ∈ X, d ∣ x - y) → IsUnit d) →
      (∃ x ∈ X, ∃ y ∈ X, 2 * (X.card : ℤ) ≤ y - x + 3) → 3 * X.card ≤ (X + X).card + 3)
    (hL : L ⊆ A) (hU : U ⊆ A) (hcard : L.card + U.card = A.card + 2)
    (hLlt : L.card < A.card) (hUlt : U.card < A.card)
    (hGL : ∀ d : ℤ, (∀ x ∈ L, ∀ y ∈ L, d ∣ x - y) → IsUnit d)
    (hGU : ∀ d : ℤ, (∀ x ∈ U, ∀ y ∈ U, d ∣ x - y) → IsUnit d)
    (hTL : ∃ x ∈ L, ∃ y ∈ L, 2 * (L.card : ℤ) ≤ y - x + 3)
    (hTU : ∃ x ∈ U, ∃ y ∈ U, 2 * (U.card : ℤ) ≤ y - x + 3)
    (hov : ((L + L) ∩ (U + U)).card ≤ 3) : 3 * A.card ≤ (A + A).card + 3 := by
  have h1 := IH L hLlt hGL hTL
  have h2 := IH U hUlt hGU hTU
  have h3 := card_union_add_card_inter (L + L) (U + U)
  have h4 : ((L + L) ∪ (U + U)).card ≤ (A + A).card :=
    card_le_card (union_subset (add_subset_add hL hL) (add_subset_add hU hU))
  omega

lemma split_fwd (A : Finset ℤ)
    (IH : ∀ X : Finset ℤ, X.card < A.card →
      (∀ d : ℤ, (∀ x ∈ X, ∀ y ∈ X, d ∣ x - y) → IsUnit d) →
      (∃ x ∈ X, ∃ y ∈ X, 2 * (X.card : ℤ) ≤ y - x + 3) → 3 * X.card ≤ (X + X).card + 3)
    (a0 M y q : ℤ) (ha0 : a0 ∈ A) (hM : M ∈ A)
    (hy : y ∈ A) (hq : q ∈ A) (hyq : y < q)
    (hgap : ∀ a ∈ A, a ≤ 2 * y - q ∨ a = y ∨ q ≤ a) (hy0 : a0 < y) (hqM : q < M)
    (hGL : ∀ d : ℤ, (∀ x ∈ A.filter (fun a => a ≤ q), ∀ z ∈ A.filter (fun a => a ≤ q),
      d ∣ x - z) → IsUnit d)
    (hGU : ∀ d : ℤ, (∀ x ∈ A.filter (fun a => y ≤ a), ∀ z ∈ A.filter (fun a => y ≤ a),
      d ∣ x - z) → IsUnit d)
    (hq3 : a0 + 2 * ((A.filter (fun a => a ≤ q)).card : ℤ) ≤ q + 3)
    (hy3 : y + 2 * (A.card : ℤ) ≤ M + 2 * ((A.filter (fun a => a ≤ y)).card : ℤ) + 1) :
    3 * A.card ≤ (A + A).card + 3 := by
  have hcs := count_succ A y q hq hyq (fun t ht => by
    rcases hgap t ht with h | h | h <;> omega)
  have hcg := count_ge A y hy
  refine split_finish A (A.filter (fun a => a ≤ q)) (A.filter (fun a => y ≤ a)) IH
    (filter_subset _ _) (filter_subset _ _) (by omega) ?_ ?_ hGL hGU ?_ ?_
    (overlap_fwd A y q hyq hgap)
  · exact card_lt_card (filter_ssubset.2 ⟨M, hM, not_le.2 hqM⟩)
  · exact card_lt_card (filter_ssubset.2 ⟨a0, ha0, not_le.2 hy0⟩)
  · exact ⟨a0, mem_filter.2 ⟨ha0, by omega⟩, q, mem_filter.2 ⟨hq, le_rfl⟩, by omega⟩
  · exact ⟨y, mem_filter.2 ⟨hy, le_rfl⟩, M, mem_filter.2 ⟨hM, by omega⟩, by omega⟩

lemma split_bwd (A : Finset ℤ)
    (IH : ∀ X : Finset ℤ, X.card < A.card →
      (∀ d : ℤ, (∀ x ∈ X, ∀ y ∈ X, d ∣ x - y) → IsUnit d) →
      (∃ x ∈ X, ∃ y ∈ X, 2 * (X.card : ℤ) ≤ y - x + 3) → 3 * X.card ≤ (X + X).card + 3)
    (a0 M p y : ℤ) (ha0 : a0 ∈ A) (hM : M ∈ A)
    (hp : p ∈ A) (hy : y ∈ A) (hpy : p < y)
    (hgap : ∀ a ∈ A, a ≤ p ∨ a = y ∨ 2 * y - p ≤ a) (hp0 : a0 < p) (hyM : y < M)
    (hGL : ∀ d : ℤ, (∀ x ∈ A.filter (fun a => a ≤ y), ∀ z ∈ A.filter (fun a => a ≤ y),
      d ∣ x - z) → IsUnit d)
    (hGU : ∀ d : ℤ, (∀ x ∈ A.filter (fun a => p ≤ a), ∀ z ∈ A.filter (fun a => p ≤ a),
      d ∣ x - z) → IsUnit d)
    (hy3 : a0 + 2 * ((A.filter (fun a => a ≤ y)).card : ℤ) ≤ y + 3)
    (hp3 : p + 2 * (A.card : ℤ) ≤ M + 2 * ((A.filter (fun a => a ≤ p)).card : ℤ) + 1) :
    3 * A.card ≤ (A + A).card + 3 := by
  have hcs := count_succ A p y hy hpy (fun t ht => by
    rcases hgap t ht with h | h | h <;> omega)
  have hcg := count_ge A p hp
  refine split_finish A (A.filter (fun a => a ≤ y)) (A.filter (fun a => p ≤ a)) IH
    (filter_subset _ _) (filter_subset _ _) (by omega) ?_ ?_ hGL hGU ?_ ?_
    (overlap_bwd A p y hpy hgap)
  · exact card_lt_card (filter_ssubset.2 ⟨M, hM, not_le.2 hyM⟩)
  · exact card_lt_card (filter_ssubset.2 ⟨a0, ha0, not_le.2 hp0⟩)
  · exact ⟨a0, mem_filter.2 ⟨ha0, by omega⟩, y, mem_filter.2 ⟨hy, le_rfl⟩, by omega⟩
  · exact ⟨p, mem_filter.2 ⟨hp, le_rfl⟩, M, mem_filter.2 ⟨hM, by omega⟩, by omega⟩

lemma gen_of_adjacent (X : Finset ℤ) (u : ℤ) (hu : u ∈ X) (hu1 : u + 1 ∈ X) :
    ∀ d : ℤ, (∀ x ∈ X, ∀ y ∈ X, d ∣ x - y) → IsUnit d := by
  intro d hd
  have h := hd (u + 1) hu1 u hu
  have e : u + 1 - u = 1 := by ring
  rw [e] at h
  exact isUnit_of_dvd_one h

lemma remove_max (A : Finset ℤ)
    (IH : ∀ X : Finset ℤ, X.card < A.card →
      (∀ d : ℤ, (∀ x ∈ X, ∀ y ∈ X, d ∣ x - y) → IsUnit d) →
      (∃ x ∈ X, ∃ y ∈ X, 2 * (X.card : ℤ) ≤ y - x + 3) → 3 * X.card ≤ (X + X).card + 3)
    (hgen : ∀ d : ℤ, (∀ x ∈ A, ∀ y ∈ A, d ∣ x - y) → IsUnit d)
    (M M' : ℤ) (hM : M ∈ A) (hM' : M' ∈ A) (hM'lt : M' < M)
    (hmax' : ∀ x ∈ A, x ≠ M → x ≤ M') (hk : 3 ≤ A.card)
    (hyp : ¬ (∀ d : ℤ, (∀ x ∈ A.erase M, ∀ y ∈ A.erase M, d ∣ x - y) → IsUnit d) ∨
      ((∃ x ∈ A.erase M, ∃ y ∈ A.erase M, 2 * ((A.erase M).card : ℤ) ≤ y - x + 3) ∧
        (M' + 2 ≤ M ∨ M - 2 ∉ A))) :
    3 * A.card ≤ (A + A).card + 3 := by
  classical
  have hBA : A.erase M ⊆ A := erase_subset _ _
  have hBc : (A.erase M).card + 1 = A.card := card_erase_add_one hM
  have hM'B : M' ∈ A.erase M := mem_erase.2 ⟨ne_of_lt hM'lt, hM'⟩
  have hBle : ∀ x ∈ A.erase M, x ≤ M' :=
    fun x hx => hmax' x (mem_erase.1 hx).2 (mem_erase.1 hx).1
  by_cases hG : ∀ d : ℤ, (∀ x ∈ A.erase M, ∀ y ∈ A.erase M, d ∣ x - y) → IsUnit d
  · rcases hyp with h | ⟨hT, hD⟩
    · exact absurd hG h
    have hIH := IH (A.erase M) (by omega) hG hT
    have hthird : ∃ p ∈ A.erase M, p < M' ∧ M + p ∉ A.erase M + A.erase M := by
      by_cases hDD : M' + 2 ≤ M
      · have hne : ((A.erase M).filter (fun b => ¬ (M - M') ∣ M - b)).Nonempty := by
          by_contra hemp
          rw [not_nonempty_iff_eq_empty] at hemp
          have hall : ∀ b ∈ A.erase M, (M - M') ∣ M - b := by
            intro b hb
            by_contra hn
            have hmem : b ∈ (A.erase M).filter (fun b => ¬ (M - M') ∣ M - b) :=
              mem_filter.2 ⟨hb, hn⟩
            rw [hemp] at hmem
            exact absurd hmem (notMem_empty _)
          have hallA : ∀ b ∈ A, (M - M') ∣ M - b := by
            intro b hb
            by_cases hbM : b = M
            · rw [hbM, sub_self]; exact dvd_zero _
            · exact hall b (mem_erase.2 ⟨hbM, hb⟩)
          have hu := hgen (M - M') (fun x hx y hy => by
            have h1 := hallA x hx
            have h2 := hallA y hy
            have e : x - y = (M - y) - (M - x) := by ring
            rw [e]
            exact dvd_sub h2 h1)
          rcases Int.isUnit_iff.1 hu with h | h <;> omega
        obtain ⟨p, hp⟩ : ∃ p, p =
            ((A.erase M).filter (fun b => ¬ (M - M') ∣ M - b)).max' hne := ⟨_, rfl⟩
        have hpF := max'_mem _ hne
        rw [← hp] at hpF
        obtain ⟨hpB, hpnd⟩ := mem_filter.1 hpF
        have hbig : ∀ u ∈ A.erase M, p < u → (M - M') ∣ M - u := by
          intro u hu hpu
          by_contra hn
          have hle := le_max' ((A.erase M).filter (fun b => ¬ (M - M') ∣ M - b)) u
            (mem_filter.2 ⟨hu, hn⟩)
          rw [← hp] at hle
          omega
        have hpM' : p ≠ M' := by
          intro e
          rw [e] at hpnd
          exact hpnd (dvd_refl _)
        refine ⟨p, hpB, lt_of_le_of_ne (hBle p hpB) hpM', ?_⟩
        intro hmem
        obtain ⟨u, hu, v, hv, huv⟩ := mem_add.1 hmem
        have h1 := hBle u hu
        have h2 := hBle v hv
        have hdu := hbig u hu (by omega)
        have hdv := hbig v hv (by omega)
        apply hpnd
        have e : M - p = (M - u) + (M - v) := by omega
        rw [e]
        exact dvd_add hdu hdv
      · have hD2 : M - 2 ∉ A := hD.resolve_left hDD
        have hne : ((A.erase M).erase M').Nonempty := by
          rw [← card_pos, card_erase_of_mem hM'B]
          omega
        obtain ⟨p, hp⟩ : ∃ p, p = ((A.erase M).erase M').max' hne := ⟨_, rfl⟩
        have hpF := max'_mem _ hne
        rw [← hp] at hpF
        have hpB := (mem_erase.1 hpF).2
        have hpne := (mem_erase.1 hpF).1
        have hbig : ∀ u ∈ A.erase M, p < u → u = M' := by
          intro u hu hpu
          by_contra hn
          have hle := le_max' ((A.erase M).erase M') u (mem_erase.2 ⟨hn, hu⟩)
          rw [← hp] at hle
          omega
        refine ⟨p, hpB, lt_of_le_of_ne (hBle p hpB) hpne, ?_⟩
        intro hmem
        obtain ⟨u, hu, v, hv, huv⟩ := mem_add.1 hmem
        have h1 := hBle u hu
        have h2 := hBle v hv
        have hdu := hbig u hu (by omega)
        have hdv := hbig v hv (by omega)
        apply hD2
        have e : M - 2 = p := by omega
        rw [e]
        exact hBA hpB
    obtain ⟨p, hpB, hpM', hpnot⟩ := hthird
    have hsub : insert (M + M) (insert (M + M') (insert (M + p) (A.erase M + A.erase M))) ⊆
        A + A := by
      intro z hz
      rcases mem_insert.1 hz with h | hz
      · rw [h]; exact add_mem_add hM hM
      rcases mem_insert.1 hz with h | hz
      · rw [h]; exact add_mem_add hM hM'
      rcases mem_insert.1 hz with h | hz
      · rw [h]; exact add_mem_add hM (hBA hpB)
      · exact add_subset_add hBA hBA hz
    have hBBle : ∀ z ∈ A.erase M + A.erase M, z ≤ M' + M' := by
      intro z hz
      obtain ⟨u, hu, v, hv, huv⟩ := mem_add.1 hz
      have h1 := hBle u hu
      have h2 := hBle v hv
      omega
    have hn1 : M + M' ∉ insert (M + p) (A.erase M + A.erase M) := by
      intro h
      rcases mem_insert.1 h with h | h
      · omega
      · have h1 := hBBle _ h
        omega
    have hn2 : M + M ∉ insert (M + M') (insert (M + p) (A.erase M + A.erase M)) := by
      intro h
      rcases mem_insert.1 h with h | h
      · omega
      rcases mem_insert.1 h with h | h
      · omega
      · have h1 := hBBle _ h
        omega
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hn2, card_insert_of_notMem hn1, card_insert_of_notMem hpnot] at hc
    omega
  · push Not at hG
    obtain ⟨d, hd, hdu⟩ := hG
    have hdisj : Disjoint (A.erase M + A.erase M) ((A.erase M).image (fun b => M + b)) := by
      rw [disjoint_left]
      intro z hz1 hz2
      obtain ⟨u, hu, v, hv, huv⟩ := mem_add.1 hz1
      obtain ⟨b, hb, hbz⟩ := mem_image.1 hz2
      apply hdu
      have hMd : ∀ b' ∈ A.erase M, d ∣ M - b' := by
        intro b' hb'
        have e : M - b' = (u - b') + (v - b) := by omega
        rw [e]
        exact dvd_add (hd u hu b' hb') (hd v hv b hb)
      apply hgen
      intro x hx y hy
      by_cases hxM : x = M <;> by_cases hyM : y = M
      · rw [hxM, hyM, sub_self]; exact dvd_zero _
      · rw [hxM]; exact hMd y (mem_erase.2 ⟨hyM, hy⟩)
      · rw [hyM]
        have h1 := hMd x (mem_erase.2 ⟨hxM, hx⟩)
        have e : x - M = -(M - x) := by ring
        rw [e]
        exact (dvd_neg).2 h1
      · exact hd x (mem_erase.2 ⟨hxM, hx⟩) y (mem_erase.2 ⟨hyM, hy⟩)
    have hsub : insert (M + M)
        ((A.erase M + A.erase M) ∪ (A.erase M).image (fun b => M + b)) ⊆ A + A := by
      intro z hz
      rcases mem_insert.1 hz with h | hz
      · rw [h]; exact add_mem_add hM hM
      rcases mem_union.1 hz with hz | hz
      · exact add_subset_add hBA hBA hz
      · obtain ⟨b, hb, hbz⟩ := mem_image.1 hz
        rw [← hbz]
        exact add_mem_add hM (hBA hb)
    have hn : M + M ∉ (A.erase M + A.erase M) ∪ (A.erase M).image (fun b => M + b) := by
      intro h
      rcases mem_union.1 h with h | h
      · obtain ⟨u, hu, v, hv, huv⟩ := mem_add.1 h
        have h1 := hBle u hu
        have h2 := hBle v hv
        omega
      · obtain ⟨b, hb, hbz⟩ := mem_image.1 h
        have h1 := hBle b hb
        omega
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hn, card_union_of_disjoint hdisj,
      card_image_of_injective _ (add_right_injective M)] at hc
    have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd (s := A.erase M)
      (t := A.erase M) ⟨M', hM'B⟩ ⟨M', hM'B⟩
    omega

lemma neg_sumset_card (A : Finset ℤ) :
    (A.image (fun x => -x) + A.image (fun x => -x)).card = (A + A).card := by
  have h : A.image (fun x => -x) + A.image (fun x => -x) = (A + A).image (fun x => -x) := by
    ext z
    simp only [mem_add, mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨-x, ⟨x, hx, rfl⟩, -y, ⟨y, hy, rfl⟩, by ring⟩
  rw [h, card_image_of_injective _ neg_injective]

lemma gen_neg (B : Finset ℤ)
    (h : ∀ d : ℤ, (∀ x ∈ B, ∀ y ∈ B, d ∣ x - y) → IsUnit d) :
    ∀ d : ℤ, (∀ x ∈ B.image (fun x => -x), ∀ y ∈ B.image (fun x => -x), d ∣ x - y) →
      IsUnit d := by
  intro d hd
  apply h d
  intro x hx y hy
  have h1 := hd (-x) (mem_image_of_mem _ hx) (-y) (mem_image_of_mem _ hy)
  have e : x - y = -(-x - -y) := by ring
  rw [e]
  exact (dvd_neg).2 h1

lemma gen_of_neg (B : Finset ℤ)
    (h : ∀ d : ℤ, (∀ x ∈ B.image (fun x => -x), ∀ y ∈ B.image (fun x => -x), d ∣ x - y) →
      IsUnit d) :
    ∀ d : ℤ, (∀ x ∈ B, ∀ y ∈ B, d ∣ x - y) → IsUnit d := by
  intro d hd
  apply h d
  intro x hx y hy
  obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
  obtain ⟨y', hy', rfl⟩ := mem_image.1 hy
  have h1 := hd x' hx' y' hy'
  have e : -x' - -y' = -(x' - y') := by ring
  rw [e]
  exact (dvd_neg).2 h1

lemma remove_min (A : Finset ℤ)
    (IH : ∀ X : Finset ℤ, X.card < A.card →
      (∀ d : ℤ, (∀ x ∈ X, ∀ y ∈ X, d ∣ x - y) → IsUnit d) →
      (∃ x ∈ X, ∃ y ∈ X, 2 * (X.card : ℤ) ≤ y - x + 3) → 3 * X.card ≤ (X + X).card + 3)
    (hgen : ∀ d : ℤ, (∀ x ∈ A, ∀ y ∈ A, d ∣ x - y) → IsUnit d)
    (a0 a1 : ℤ) (ha0 : a0 ∈ A) (ha1 : a1 ∈ A) (ha1lt : a0 < a1)
    (hmin' : ∀ x ∈ A, x ≠ a0 → a1 ≤ x) (hk : 3 ≤ A.card)
    (hyp : ¬ (∀ d : ℤ, (∀ x ∈ A.erase a0, ∀ y ∈ A.erase a0, d ∣ x - y) → IsUnit d) ∨
      ((∃ x ∈ A.erase a0, ∃ y ∈ A.erase a0, 2 * ((A.erase a0).card : ℤ) ≤ y - x + 3) ∧
        (a0 + 2 ≤ a1 ∨ a0 + 2 ∉ A))) :
    3 * A.card ≤ (A + A).card + 3 := by
  classical
  have hcard : (A.image (fun x => -x)).card = A.card :=
    card_image_of_injective _ neg_injective
  have hE : (A.image (fun x => -x)).erase (-a0) = (A.erase a0).image (fun x => -x) := by
    ext z
    simp only [mem_erase, mem_image]
    constructor
    · rintro ⟨h1, x, hx, rfl⟩
      exact ⟨x, ⟨fun e => h1 (by rw [e]), hx⟩, rfl⟩
    · rintro ⟨x, ⟨h1, hx⟩, rfl⟩
      exact ⟨fun e => h1 (neg_injective e), x, hx, rfl⟩
  have hEc : ((A.erase a0).image (fun x => -x)).card = (A.erase a0).card :=
    card_image_of_injective _ neg_injective
  have key := remove_max (A.image (fun x => -x))
    (fun X hX => IH X (by omega)) (gen_neg A hgen) (-a0) (-a1)
    (mem_image_of_mem _ ha0) (mem_image_of_mem _ ha1) (by omega)
    (by
      intro x hx hne
      obtain ⟨x', hx', rfl⟩ := mem_image.1 hx
      have h1 := hmin' x' hx' (fun e => hne (by rw [e]))
      omega)
    (by omega)
    (by
      rw [hE, hEc]
      rcases hyp with h | ⟨⟨x, hx, y, hy, hxy⟩, hD⟩
      · left
        intro hG
        exact h (gen_of_neg _ hG)
      · right
        refine ⟨⟨-y, mem_image_of_mem _ hy, -x, mem_image_of_mem _ hx, by omega⟩, ?_⟩
        rcases hD with h | h
        · left; omega
        · right
          intro hmem
          obtain ⟨x', hx', hx'e⟩ := mem_image.1 hmem
          have e : x' = a0 + 2 := by omega
          rw [e] at hx'
          exact h hx')
  rw [neg_sumset_card, hcard] at key
  exact key

theorem core : ∀ n : ℕ, ∀ A : Finset ℤ, A.card = n →
    (∀ d : ℤ, (∀ x ∈ A, ∀ y ∈ A, d ∣ x - y) → IsUnit d) →
    (∃ x ∈ A, ∃ y ∈ A, 2 * (A.card : ℤ) ≤ y - x + 3) →
    3 * A.card ≤ (A + A).card + 3 := by
  intro n
  induction n using 𝓔 with
  | _ n ih =>
  intro A hn hgen hthr
  classical
  have IH : ∀ X : Finset ℤ, X.card < A.card →
      (∀ d : ℤ, (∀ x ∈ X, ∀ y ∈ X, d ∣ x - y) → IsUnit d) →
      (∃ x ∈ X, ∃ y ∈ X, 2 * (X.card : ℤ) ≤ y - x + 3) → 3 * X.card ≤ (X + X).card + 3 := by
    intro X hX
    exact ih X.card (by omega) X rfl
  have hk2 : 2 ≤ A.card := by
    by_contra hlt
    have h1 : A.card ≤ 1 := by omega
    have h0 := hgen 0 (fun x hx y hy => by
      rw [card_le_one.1 h1 x hx y hy, sub_self])
    exact not_isUnit_zero h0
  have hne : A.Nonempty := card_pos.1 (by omega)
  by_cases hk3 : A.card < 3
  · have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd (s := A) (t := A) hne hne
    omega
  have hk : 3 ≤ A.card := by omega
  obtain ⟨a0, ha0e⟩ : ∃ a0, a0 = A.min' hne := ⟨_, rfl⟩
  obtain ⟨M, hMe⟩ : ∃ M, M = A.max' hne := ⟨_, rfl⟩
  have ha0 : a0 ∈ A := by rw [ha0e]; exact min'_mem _ _
  have hM : M ∈ A := by rw [hMe]; exact max'_mem _ _
  have hmin : ∀ x ∈ A, a0 ≤ x := by
    intro x hx
    have h := min'_le A x hx
    rw [← ha0e] at h
    exact h
  have hmax : ∀ x ∈ A, x ≤ M := by
    intro x hx
    have h := le_max' A x hx
    rw [← hMe] at h
    exact h
  have hw : 2 * (A.card : ℤ) ≤ M - a0 + 3 := by
    obtain ⟨x, hx, y, hy, h⟩ := hthr
    have h1 := hmin x hx
    have h2 := hmax y hy
    omega
  have ha0M : a0 < M := by omega
  have hBne : (A.erase M).Nonempty := by
    rw [← card_pos, card_erase_of_mem hM]; omega
  obtain ⟨M', hM'e⟩ : ∃ M', M' = (A.erase M).max' hBne := ⟨_, rfl⟩
  have hM'B : M' ∈ A.erase M := by rw [hM'e]; exact max'_mem _ _
  have hM'A := (mem_erase.1 hM'B).2
  have hM'lt : M' < M := lt_of_le_of_ne (hmax M' hM'A) (mem_erase.1 hM'B).1
  have hmax' : ∀ x ∈ A, x ≠ M → x ≤ M' := by
    intro x hx hne'
    have h := le_max' (A.erase M) x (mem_erase.2 ⟨hne', hx⟩)
    rw [← hM'e] at h
    exact h
  have hB'ne : (A.erase a0).Nonempty := by
    rw [← card_pos, card_erase_of_mem ha0]; omega
  obtain ⟨a1, ha1e⟩ : ∃ a1, a1 = (A.erase a0).min' hB'ne := ⟨_, rfl⟩
  have ha1B : a1 ∈ A.erase a0 := by rw [ha1e]; exact min'_mem _ _
  have ha1A := (mem_erase.1 ha1B).2
  have ha1lt : a0 < a1 := lt_of_le_of_ne (hmin a1 ha1A) (Ne.symm (mem_erase.1 ha1B).1)
  have hmin' : ∀ x ∈ A, x ≠ a0 → a1 ≤ x := by
    intro x hx hne'
    have h := min'_le (A.erase a0) x (mem_erase.2 ⟨hne', hx⟩)
    rw [← ha1e] at h
    exact h
  by_cases hC1 : ¬ (∀ d : ℤ, (∀ x ∈ A.erase M, ∀ y ∈ A.erase M, d ∣ x - y) → IsUnit d) ∨
      ((∃ x ∈ A.erase M, ∃ y ∈ A.erase M, 2 * ((A.erase M).card : ℤ) ≤ y - x + 3) ∧
        (M' + 2 ≤ M ∨ M - 2 ∉ A))
  · exact remove_max A IH hgen M M' hM hM'A hM'lt hmax' hk hC1
  by_cases hC1' : ¬ (∀ d : ℤ, (∀ x ∈ A.erase a0, ∀ y ∈ A.erase a0, d ∣ x - y) → IsUnit d) ∨
      ((∃ x ∈ A.erase a0, ∃ y ∈ A.erase a0, 2 * ((A.erase a0).card : ℤ) ≤ y - x + 3) ∧
        (a0 + 2 ≤ a1 ∨ a0 + 2 ∉ A))
  · exact remove_min A IH hgen a0 a1 ha0 ha1A ha1lt hmin' hk hC1'
  rw [not_or, not_not] at hC1 hC1'
  obtain ⟨hGB, hTB⟩ := hC1
  obtain ⟨hGB', hTB'⟩ := hC1'
  have hcM : (A.filter (fun a => a ≤ M)).card = A.card := by
    rw [filter_true_of_mem hmax]
  have hca0 : (A.filter (fun a => a ≤ a0)).card = 1 := by
    have h : A.filter (fun a => a ≤ a0) = {a0} := by
      ext t
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        exact le_antisymm h2 (hmin t h1)
      · intro h
        rw [h]
        exact ⟨ha0, le_rfl⟩
    rw [h, card_singleton]
  have hcM' := count_succ A M' M hM hM'lt (fun t ht => by
    by_cases h : t = M
    · exact Or.inr (le_of_eq h.symm)
    · exact Or.inl (hmax' t ht h))
  have hca1 := count_succ A a0 a1 ha1A ha1lt (fun t ht => by
    by_cases h : t = a0
    · exact Or.inl (le_of_eq h)
    · exact Or.inr (hmin' t ht h))
  by_cases hC3 : ∃ x ∈ A, x + 1 ∈ A ∧ a0 < x ∧ x + 1 < M ∧
      x + 2 * (A.card : ℤ) ≤ M + 2 * ((A.filter (fun a => a ≤ x)).card : ℤ) + 1 ∧ a0 + 2 * ((A.filter (fun a => a ≤ (x + 1))).card : ℤ) ≤ x + 1 + 3
  · obtain ⟨x, hx, hx1, hxa, hxM, h1, h2⟩ := hC3
    exact split_fwd A IH a0 M x (x + 1) ha0 hM hx hx1 (by omega) (fun a _ => by omega)
      hxa hxM
      (gen_of_adjacent _ x (mem_filter.2 ⟨hx, by omega⟩) (mem_filter.2 ⟨hx1, le_rfl⟩))
      (gen_of_adjacent _ x (mem_filter.2 ⟨hx, le_rfl⟩) (mem_filter.2 ⟨hx1, by omega⟩))
      h2 h1
  have noC3 : ∀ x ∈ A, x + 1 ∈ A → a0 < x → x + 1 < M →
      x + 2 * (A.card : ℤ) ≤ M + 2 * ((A.filter (fun a => a ≤ x)).card : ℤ) + 1 → a0 + 2 * ((A.filter (fun a => a ≤ (x + 1))).card : ℤ) ≤ x + 1 + 3 → False :=
    fun x hx hx1 h1 h2 h3 h4 => hC3 ⟨x, hx, hx1, h1, h2, h3, h4⟩
  by_cases hmid : ∃ y ∈ A, a0 < y ∧ y < M ∧ a0 + 2 * ((A.filter (fun a => a ≤ y)).card : ℤ) < y + 3 ∧
      y + 2 * (A.card : ℤ) < M + 2 * ((A.filter (fun a => a ≤ y)).card : ℤ) + 1
  · obtain ⟨y, hy, hya, hyM, hy1, hy2⟩ := hmid
    have hTop : M - 1 ∈ A := by
      by_contra hno
      have hnT : ¬ (∃ x ∈ A.erase M, ∃ y ∈ A.erase M,
          2 * ((A.erase M).card : ℤ) ≤ y - x + 3) := by
        intro hT
        apply hTB
        refine ⟨hT, ?_⟩
        by_contra hcon
        rw [not_or, not_not, not_le] at hcon
        have e : M' = M - 1 := by omega
        rw [e] at hM'A
        exact hno hM'A
      have hlow : M' - 2 * ((A.filter (fun a => a ≤ M')).card : ℤ) ≤ a0 - 3 := by
        by_contra hgt
        apply hnT
        exact ⟨a0, mem_erase.2 ⟨ne_of_lt ha0M, ha0⟩, M', hM'B, by
          rw [card_erase_of_mem hM]; omega⟩
      have hyM' : y < M' := by
        rcases eq_or_lt_of_le (hmax' y hy (ne_of_lt hyM)) with e | e
        · rw [e] at hy1; omega
        · exact e
      obtain ⟨u, hu, hu1, hyu, hu1M', e1, e2⟩ :=
        descent A y M' (a0 - 3) hy hM'A (by omega) hlow hyM'
      exact noC3 u hu hu1 (by omega) (by omega) (by omega) (by omega)
    have hBot : a0 + 1 ∈ A := by
      by_contra hno
      have hnT : ¬ (∃ x ∈ A.erase a0, ∃ y ∈ A.erase a0,
          2 * ((A.erase a0).card : ℤ) ≤ y - x + 3) := by
        intro hT
        apply hTB'
        refine ⟨hT, ?_⟩
        by_contra hcon
        rw [not_or, not_not, not_le] at hcon
        have e : a1 = a0 + 1 := by omega
        rw [e] at ha1A
        exact hno ha1A
      have hhigh : M - 2 * (A.card : ℤ) + 1 < a1 - 2 * ((A.filter (fun a => a ≤ a1)).card : ℤ) := by
        by_contra hle
        apply hnT
        exact ⟨a1, ha1B, M, mem_erase.2 ⟨ne_of_gt ha0M, hM⟩, by
          rw [card_erase_of_mem ha0]; omega⟩
      have ha1y : a1 < y := by
        rcases eq_or_lt_of_le (hmin' y hy (ne_of_gt hya)) with e | e
        · rw [← e] at hy2; omega
        · exact e
      obtain ⟨u, hu, hu1, ha1u, hu1y, e1, e2⟩ :=
        descent A a1 y (M - 2 * (A.card : ℤ)) ha1A hy (by omega) (by omega) ha1y
      exact noC3 u hu hu1 (by omega) (by omega) (by omega) (by omega)
    have hcM1 := count_succ A (M - 1) M hM (by omega) (fun t ht => by
      have h := hmax t ht
      omega)
    have hyM1 : y < M - 1 := by
      rcases eq_or_lt_of_le (show y ≤ M - 1 by omega) with e | e
      · rw [e] at hy2; omega
      · exact e
    have hca01 := count_succ A a0 (a0 + 1) hBot (by omega) (fun t ht => by
      have h := hmin t ht
      omega)
    have hya1 : a0 + 1 < y := by
      rcases eq_or_lt_of_le (show a0 + 1 ≤ y by omega) with e | e
      · rw [← e] at hy1; omega
      · exact e
    have hPne : (A.filter (fun t => t < y)).Nonempty := ⟨a0, mem_filter.2 ⟨ha0, hya⟩⟩
    have hQne : (A.filter (fun t => y < t)).Nonempty := ⟨M, mem_filter.2 ⟨hM, hyM⟩⟩
    obtain ⟨p, hp⟩ : ∃ p, p = (A.filter (fun t => t < y)).max' hPne := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = (A.filter (fun t => y < t)).min' hQne := ⟨_, rfl⟩
    have hpF := max'_mem _ hPne
    rw [← hp] at hpF
    have hqF := min'_mem _ hQne
    rw [← hq] at hqF
    obtain ⟨hpA, hpy⟩ := mem_filter.1 hpF
    obtain ⟨hqA, hyq⟩ := mem_filter.1 hqF
    have hpmax : ∀ t ∈ A, t < y → t ≤ p := by
      intro t ht h
      have hle := le_max' (A.filter (fun t => t < y)) t (mem_filter.2 ⟨ht, h⟩)
      rw [← hp] at hle
      exact hle
    have hqmin : ∀ t ∈ A, y < t → q ≤ t := by
      intro t ht h
      have hle := min'_le (A.filter (fun t => y < t)) t (mem_filter.2 ⟨ht, h⟩)
      rw [← hq] at hle
      exact hle
    have hp1 : a0 + 1 ≤ p := hpmax _ hBot hya1
    have hq1 : q ≤ M - 1 := hqmin _ hTop hyM1
    have hcyp := count_succ A p y hy hpy (fun t ht => by
      by_cases h : t < y
      · exact Or.inl (hpmax t ht h)
      · exact Or.inr (not_lt.1 h))
    have hcqy := count_succ A y q hqA hyq (fun t ht => by
      by_cases h : y < t
      · exact Or.inr (hqmin t ht h)
      · exact Or.inl (not_lt.1 h))
    by_cases hdir : q - y ≤ y - p
    · refine split_fwd A IH a0 M y q ha0 hM hy hqA hyq ?_ hya (by omega) ?_ ?_
        (by omega) (by omega)
      · intro a ha
        rcases lt_trichotomy a y with h | h | h
        · left
          have h1 := hpmax a ha h
          omega
        · right; left; exact h
        · right; right; exact hqmin a ha h
      · exact gen_of_adjacent _ a0 (mem_filter.2 ⟨ha0, by omega⟩)
          (mem_filter.2 ⟨hBot, by omega⟩)
      · exact gen_of_adjacent _ (M - 1) (mem_filter.2 ⟨hTop, by omega⟩)
          (mem_filter.2 ⟨by rw [sub_add_cancel]; exact hM, by omega⟩)
    · refine split_bwd A IH a0 M p y ha0 hM hpA hy hpy ?_ (by omega) hyM ?_ ?_
        (by omega) (by omega)
      · intro a ha
        rcases lt_trichotomy a y with h | h | h
        · left; exact hpmax a ha h
        · right; left; exact h
        · right; right
          have h1 := hqmin a ha h
          omega
      · exact gen_of_adjacent _ a0 (mem_filter.2 ⟨ha0, by omega⟩)
          (mem_filter.2 ⟨hBot, by omega⟩)
      · exact gen_of_adjacent _ (M - 1) (mem_filter.2 ⟨hTop, by omega⟩)
          (mem_filter.2 ⟨by rw [sub_add_cancel]; exact hM, by omega⟩)
  have hnomid : ∀ y ∈ A, a0 < y → y < M →
      y + 3 ≤ a0 + 2 * ((A.filter (fun a => a ≤ y)).card : ℤ) ∨ M + 2 * ((A.filter (fun a => a ≤ y)).card : ℤ) + 1 ≤ y + 2 * (A.card : ℤ) := by
    intro y hy h1 h2
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    exact hmid ⟨y, hy, h1, h2, hcon.1, hcon.2⟩
  have hSne : (A.filter (fun x => x = a0 ∨ (x < M ∧ x + 3 ≤ a0 + 2 * ((A.filter (fun a => a ≤ x)).card : ℤ)))).Nonempty :=
    ⟨a0, mem_filter.2 ⟨ha0, Or.inl rfl⟩⟩
  obtain ⟨s, hs⟩ : ∃ s, s =
      (A.filter (fun x => x = a0 ∨ (x < M ∧ x + 3 ≤ a0 + 2 * ((A.filter (fun a => a ≤ x)).card : ℤ)))).max' hSne := ⟨_, rfl⟩
  have hsF := max'_mem _ hSne
  rw [← hs] at hsF
  obtain ⟨hsA, hsP⟩ := mem_filter.1 hsF
  have hsmax : ∀ t ∈ A, t < M → t + 3 ≤ a0 + 2 * ((A.filter (fun a => a ≤ t)).card : ℤ) → t ≤ s := by
    intro t ht h1 h2
    have hle := le_max' (A.filter (fun x => x = a0 ∨ (x < M ∧ x + 3 ≤ a0 + 2 * ((A.filter (fun a => a ≤ x)).card : ℤ)))) t
      (mem_filter.2 ⟨ht, Or.inr ⟨h1, h2⟩⟩)
    rw [← hs] at hle
    exact hle
  have hs1 : a0 ≤ s := hmin s hsA
  have hs2 : s < M := by
    rcases hsP with h | h
    · omega
    · exact h.1
  refine jump A a0 M s ha0 hM hmin hmax hs1 hs2 hw ?_ ?_
  · intro x hx hxa hxs
    by_contra hnl
    have hslow : s + 3 ≤ a0 + 2 * ((A.filter (fun a => a ≤ s)).card : ℤ) := by
      rcases hsP with h | h
      · omega
      · exact h.2
    have hxs' : x < s := by
      rcases eq_or_lt_of_le hxs with e | e
      · exfalso
        rw [← e] at hslow
        exact hnl hslow
      · exact e
    have hxhigh := (hnomid x hx hxa (by omega)).resolve_left hnl
    obtain ⟨u, hu, hu1, hxu, hu1s, e1, e2⟩ :=
      descent A x s (a0 - 3) hx hsA (by omega) (by omega) hxs'
    exact noC3 u hu hu1 (by omega) (by omega) (by omega) (by omega)
  · intro x hx hsx hxM
    rcases hnomid x hx (by omega) hxM with h | h
    · have h1 := hsmax x hx hxM h
      omega
    · exact h

theorem freiman_3k4_int_min (S : Finset ℤ) (b : ℕ) (hb : b + 3 ≤ S.card)
    (h : (S + S).card ≤ 2 * S.card - 1 + b) (a : ℤ) (ha : a ∈ S) (hmin : ∀ x ∈ S, a ≤ x) :
    ∃ d : ℤ, 1 ≤ d ∧ ∀ x ∈ S, ∃ j : ℕ, j < S.card + b ∧ x = a + j * d := by
  classical
  obtain ⟨g, hg⟩ : ∃ g, g = S.gcd (fun x => x - a) := ⟨_, rfl⟩
  have hgdvd : ∀ x ∈ S, g ∣ x - a := by
    intro x hx
    rw [hg]
    exact 𝖁 hx
  have hg0 : g ≠ 0 := by
    intro h0
    rw [hg, 𝖀] at h0
    have hc : S.card ≤ 1 := card_le_one.2 (fun x hx y hy => by
      have h1 : x - a = 0 := h0 x hx
      have h2 : y - a = 0 := h0 y hy
      omega)
    omega
  obtain ⟨e, he⟩ : ∃ e, e = |g| := ⟨_, rfl⟩
  have he1 : 1 ≤ e := by rw [he]; exact Int.one_le_abs hg0
  have he0 : e ≠ 0 := by omega
  have hedvd : ∀ x ∈ S, e ∣ x - a := by
    intro x hx
    rw [he]
    exact (abs_dvd g _).2 (hgdvd x hx)
  have hrep : ∀ x ∈ S, e * ((x - a) / e) = x - a :=
    fun x hx => Int.mul_ediv_cancel' (hedvd x hx)
  obtain ⟨T, hT⟩ : ∃ T, T = S.image (fun x => (x - a) / e) := ⟨_, rfl⟩
  have hmemT : ∀ x ∈ S, (x - a) / e ∈ T := by
    intro x hx
    rw [hT]
    exact mem_image_of_mem _ hx
  have hTcard : T.card = S.card := by
    rw [hT]
    apply card_image_of_injOn
    intro x hx y hy hxy
    have hxy' : (x - a) / e = (y - a) / e := hxy
    have h1 := hrep x hx
    have h2 := hrep y hy
    rw [hxy'] at h1
    linarith
  have hsum : (S + S).card = (T + T).card := by
    have hST : S + S = (T + T).image (fun t => 2 * a + e * t) := by
      ext z
      constructor
      · intro hz
        obtain ⟨x, hx, y, hy, hxy⟩ := mem_add.1 hz
        refine mem_image.2 ⟨(x - a) / e + (y - a) / e,
          add_mem_add (hmemT x hx) (hmemT y hy), ?_⟩
        have h1 := hrep x hx
        have h2 := hrep y hy
        rw [← hxy, mul_add, h1, h2]
        ring
      · intro hz
        obtain ⟨t, ht, htz⟩ := mem_image.1 hz
        obtain ⟨t1, ht1, t2, ht2, ht12⟩ := mem_add.1 ht
        rw [hT] at ht1 ht2
        obtain ⟨x, hx, hxt⟩ := mem_image.1 ht1
        obtain ⟨y, hy, hyt⟩ := mem_image.1 ht2
        have h1 := hrep x hx
        have h2 := hrep y hy
        have e2 : z = x + y := by
          rw [← htz, ← ht12, ← hxt, ← hyt, mul_add, h1, h2]
          ring
        rw [e2]
        exact add_mem_add hx hy
    rw [hST]
    apply card_image_of_injective
    intro t1 t2 h12
    have h3 : e * t1 = e * t2 := by
      have h4 : 2 * a + e * t1 = 2 * a + e * t2 := h12
      linarith
    exact mul_left_cancel₀ he0 h3
  have h0T : (0 : ℤ) ∈ T := by
    have h1 := hmemT a ha
    rw [sub_self, Int.zero_ediv] at h1
    exact h1
  have hTnonneg : ∀ t ∈ T, 0 ≤ t := by
    intro t ht
    rw [hT] at ht
    obtain ⟨x, hx, hxt⟩ := mem_image.1 ht
    rw [← hxt]
    have h1 := hmin x hx
    exact Int.ediv_nonneg (by omega) (by omega)
  have hGenT : ∀ d : ℤ, (∀ x ∈ T, ∀ y ∈ T, d ∣ x - y) → IsUnit d := by
    intro d hd
    have h1 : e * d ∣ g := by
      rw [hg]
      apply 𝖅
      intro x hx
      have h2 := hd _ (hmemT x hx) 0 h0T
      rw [sub_zero] at h2
      have h3 := mul_dvd_mul_left e h2
      rw [hrep x hx] at h3
      exact h3
    have h2 : e * d ∣ e * 1 := by
      rw [mul_one, he]
      exact (dvd_abs _ _).2 (by rw [← he]; exact h1)
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left he0).1 h2)
  have hTne : T.Nonempty := ⟨0, h0T⟩
  obtain ⟨m, hm⟩ : ∃ m, m = T.max' hTne := ⟨_, rfl⟩
  have hmT : m ∈ T := by rw [hm]; exact max'_mem _ _
  have hTle : ∀ t ∈ T, t ≤ m := by
    intro t ht
    have hle := le_max' T t ht
    rw [← hm] at hle
    exact hle
  by_cases hbig : 2 * (T.card : ℤ) ≤ m - 0 + 3
  · have hcore := core T.card T rfl hGenT ⟨0, h0T, m, hmT, hbig⟩
    omega
  · have hE := easy_bound T 0 m h0T hmT hTnonneg hTle (by omega)
    refine ⟨e, he1, fun x hx => ⟨((x - a) / e).toNat, ?_, ?_⟩⟩
    · have h1 := hTle _ (hmemT x hx)
      have h2 := hTnonneg _ (hmemT x hx)
      omega
    · have h2 := hTnonneg _ (hmemT x hx)
      have h1 := hrep x hx
      rw [𝓥 h2, mul_comm, h1]
      ring

theorem freiman_3k4 (S : Finset ℕ) (b : ℕ) (hb : b + 3 ≤ S.card)
    (h : (S + S).card ≤ 2 * S.card - 1 + b) :
    ∃ a d : ℕ, 1 ≤ d ∧ ∀ x ∈ S, ∃ j : ℕ, j < S.card + b ∧ x = a + j * d := by
  classical
  have hne : S.Nonempty := card_pos.1 (by omega)
  obtain ⟨T, hT⟩ : ∃ T : Finset ℤ, T = S.image (fun n : ℕ => (n : ℤ)) := ⟨_, rfl⟩
  have hcard : T.card = S.card := by
    rw [hT]
    exact card_image_of_injective _ 𝕀
  have hsum : (T + T).card = (S + S).card := by
    have hTT : T + T = (S + S).image (fun n : ℕ => (n : ℤ)) := by
      rw [hT]
      ext z
      simp only [mem_add, mem_image]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by push_cast; ring⟩
      · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
        exact ⟨x, ⟨x, hx, rfl⟩, y, ⟨y, hy, rfl⟩, by push_cast; ring⟩
    rw [hTT]
    exact card_image_of_injective _ 𝕀
  have ha : ((S.min' hne : ℕ) : ℤ) ∈ T := by
    rw [hT]
    exact mem_image_of_mem _ (min'_mem _ _)
  have hmin : ∀ x ∈ T, ((S.min' hne : ℕ) : ℤ) ≤ x := by
    intro x hx
    rw [hT] at hx
    obtain ⟨n, hn, hnx⟩ := mem_image.1 hx
    rw [← hnx]
    exact_mod_cast min'_le _ _ hn
  obtain ⟨d, hd1, hd⟩ := freiman_3k4_int_min T b (by omega) (by omega) _ ha hmin
  refine ⟨S.min' hne, d.toNat, by omega, fun x hx => ?_⟩
  obtain ⟨j, hj, hxj⟩ := hd (x : ℤ) (by rw [hT]; exact mem_image_of_mem _ hx)
  refine ⟨j, by omega, ?_⟩
  have hdn : ((d.toNat : ℕ) : ℤ) = d := 𝓥 (by omega)
  have hcast : ((x : ℕ) : ℤ) = ((S.min' hne + j * d.toNat : ℕ) : ℤ) := by
    push_cast
    rw [hdn]
    exact hxj
  exact_mod_cast hcast

end OMA.Freiman3k4

namespace OMA.DF.Prop4

open Finset
open scoped Pointwise

theorem card_sumset_le_gen {α : Type*} [AddCancelCommMonoid α] [DecidableEq α] (B : Finset α) :
    ((B ×ˢ B).image (fun p => p.1 + p.2)).card ≤
      3 * B.card + ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card := by
  classical
  by_cases h2 : ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂
  · obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := h2
    set B' := (B.erase b₁).erase b₂ with hB'
    set P := (B'.powersetCard 2).image (fun T => ∑ x ∈ T, x) with hP
    have hsub : (B ×ˢ B).image (fun p => p.1 + p.2) ⊆
        (B.image (fun x => b₁ + x) ∪ B.image (fun x => b₂ + x)) ∪ B.image (fun x => x + x) ∪ P := by
      intro z hz
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := 𝒝.mp hz
      rw [𝓏] at hxy
      obtain ⟨hx, hy⟩ := hxy
      simp only [𝒻, 𝒝]
      by_cases hx1 : x = b₁
      · exact Or.inl (Or.inl (Or.inl ⟨y, hy, by rw [hx1]⟩))
      by_cases hx2 : x = b₂
      · exact Or.inl (Or.inl (Or.inr ⟨y, hy, by rw [hx2]⟩))
      by_cases hy1 : y = b₁
      · exact Or.inl (Or.inl (Or.inl ⟨x, hx, by rw [hy1, add_comm]⟩))
      by_cases hy2 : y = b₂
      · exact Or.inl (Or.inl (Or.inr ⟨x, hx, by rw [hy2, add_comm]⟩))
      by_cases hxy : x = y
      · exact Or.inl (Or.inr ⟨x, hx, by rw [hxy]⟩)
      · refine Or.inr (𝒝.mpr ⟨{x, y}, ?_, 𝔜 hxy⟩)
        rw [𝒨]
        refine ⟨?_, 𝔿 hxy⟩
        intro w hw
        rw [𝒺, 𝔎] at hw
        rw [hB', 𝓉, 𝓉]
        rcases hw with rfl | rfl
        · exact ⟨hx2, hx1, hx⟩
        · exact ⟨hy2, hy1, hy⟩
    have hP4 : P.card ≤ ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card := by
      have hinj : 𝓱 (fun z : α => b₁ + b₂ + z) := fun u v h => add_left_cancel h
      rw [← 𝒶 P hinj]
      apply 𝒤
      intro z hz
      obtain ⟨w, hw, rfl⟩ := 𝒝.mp hz
      obtain ⟨T, hT, rfl⟩ := 𝒝.mp hw
      rw [𝒨] at hT
      have hT1 : b₁ ∉ T := fun h => by
        have := hT.1 h
        rw [hB', 𝓉, 𝓉] at this
        exact this.2.1 rfl
      have hT2 : b₂ ∉ T := fun h => by
        have := hT.1 h
        rw [hB', 𝓉] at this
        exact this.1 rfl
      have hT2' : b₂ ∉ insert b₁ T := by
        rw [𝒺]
        rintro (h | h)
        · exact hne h.symm
        · exact hT2 h
      refine 𝒝.mpr ⟨insert b₂ (insert b₁ T), ?_, ?_⟩
      · rw [𝒨]
        refine ⟨?_, ?_⟩
        · intro w hw
          rw [𝒺, 𝒺] at hw
          rcases hw with rfl | rfl | hw
          · exact hb₂
          · exact hb₁
          · have := hT.1 hw
            rw [hB', 𝓉, 𝓉] at this
            exact this.2.2
        · rw [𝒪 hT2', 𝒪 hT1, hT.2]
      · rw [𝓚 hT2', 𝓚 hT1]
        simp only [add_assoc, add_left_comm b₂ b₁]
    calc ((B ×ˢ B).image (fun p => p.1 + p.2)).card
        ≤ ((B.image (fun x => b₁ + x) ∪ B.image (fun x => b₂ + x)) ∪
            B.image (fun x => x + x) ∪ P).card := 𝒤 hsub
      _ ≤ ((B.image (fun x => b₁ + x) ∪ B.image (fun x => b₂ + x)) ∪
            B.image (fun x => x + x)).card + P.card := 𝓇 _ _
      _ ≤ (B.image (fun x => b₁ + x) ∪ B.image (fun x => b₂ + x)).card +
            (B.image (fun x => x + x)).card + P.card := 𝓢 (𝓇 _ _) _
      _ ≤ (B.image (fun x => b₁ + x)).card + (B.image (fun x => b₂ + x)).card +
            (B.image (fun x => x + x)).card + P.card := 𝓢 (𝓢 (𝓇 _ _) _) _
      _ ≤ B.card + B.card + B.card + P.card := 𝓢 (𝕎 (𝕎 𝓙
            𝓙) 𝓙) _
      _ ≤ 3 * B.card + ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card := by omega
  · have hall : ∀ x ∈ B, ∀ y ∈ B, x = y := by
      intro x hx y hy
      by_contra hxy
      exact h2 ⟨x, hx, y, hy, hxy⟩
    have hsub : (B ×ˢ B).image (fun p => p.1 + p.2) ⊆ B.image (fun x => x + x) := by
      intro z hz
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := 𝒝.mp hz
      rw [𝓏] at hxy
      exact 𝒝.mpr ⟨x, hxy.1, by rw [hall x hxy.1 y hxy.2]⟩
    calc ((B ×ˢ B).image (fun p => p.1 + p.2)).card
        ≤ (B.image (fun x => x + x)).card := 𝒤 hsub
      _ ≤ B.card := 𝓙
      _ ≤ 3 * B.card + ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card := by omega

open scoped Pointwise in
 
theorem card_add_self_le_gen {α : Type*} [AddCancelCommMonoid α] [DecidableEq α] (B : Finset α) :
    (B + B).card ≤ 3 * B.card + ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card := by
  have h : B + B = (B ×ˢ B).image (fun p => p.1 + p.2) := by
    ext z
    simp only [𝕄, 𝒝, 𝓏, Prod.exists]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨x, y, ⟨hx, hy⟩, rfl⟩
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      exact ⟨x, hx, y, hy, rfl⟩
  rw [h]
  exact card_sumset_le_gen B

lemma exists_pair_sum {I : Finset ℕ} {l z : ℕ} (hI : ∀ i ∈ I, i < l) (hz1 : l ≤ z + 1)
    (hz2 : z + 2 ≤ 2 * I.card) : ∃ i ∈ I, ∃ i' ∈ I, i + i' = z := by
  by_contra hcon
  have hinj : 𝔑 (fun i => z - i) (I : Set ℕ) := by
    intro x hx y hy hxy
    have h1 := hI x hx
    have h2 := hI y hy
    dsimp only at hxy
    omega
  have hdisj : Disjoint I (I.image (fun i => z - i)) := by
    refine 𝒱.mpr fun i hi hi2 => ?_
    obtain ⟨i', hi', rfl⟩ := 𝒝.mp hi2
    have h2 := hI i' hi'
    exact hcon ⟨z - i', hi, i', hi', by omega⟩
  have hsub : I ∪ I.image (fun i => z - i) ⊆ 𝒞 (z + 1) := by
    intro x hx
    rw [𝒜]
    rcases 𝒻.mp hx with h | h
    · have := hI x h
      omega
    · obtain ⟨i', _, rfl⟩ := 𝒝.mp h
      omega
  have hcard := 𝒤 hsub
  rw [𝒧 hdisj, 𝒲 hinj, 𝒯] at hcard
  omega

section progression

variable {α : Type*} [AddCommMonoid α] [DecidableEq α]

lemma two_mem {S : Finset α} {a d : α} {l : ℕ}
    (hS : ∀ x ∈ S, ∃ i : ℕ, i < l ∧ x = a + i • d) {z : ℕ} (hz1 : l ≤ z + 1)
    (hz2 : z + 2 ≤ 2 * S.card) : 2 • a + z • d ∈ S + S := by
  classical
  set I := (𝒞 l).filter (fun i => a + i • d ∈ S) with hIdef
  have hcard : S.card ≤ I.card := by
    have hsub : S ⊆ I.image (fun i => a + i • d) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := hS x hx
      exact 𝒝.mpr ⟨i, 𝒡.mpr ⟨𝒜.mpr hi, hx⟩, rfl⟩
    exact (𝒤 hsub).trans 𝓙
  have hI : ∀ i ∈ I, i < l := fun i hi => 𝒜.mp (𝒡.mp hi).1
  obtain ⟨i, hi, i', hi', hsum⟩ := exists_pair_sum hI hz1 (by omega)
  have h1 : a + i • d ∈ S := (𝒡.mp hi).2
  have h2 : a + i' • d ∈ S := (𝒡.mp hi').2
  have h3 : 2 • a + z • d = (a + i • d) + (a + i' • d) := by
    rw [← hsum, add_nsmul, two_nsmul]
    abel
  rw [h3]
  exact 𝓼 h1 h2

lemma even_mem {S : Finset α} {a d : α} {l : ℕ}
    (hS : ∀ x ∈ S, ∃ i : ℕ, i < l ∧ x = a + i • d) (hl1 : 1 ≤ l) (hl : l + 1 ≤ 2 * S.card)
    (m : ℕ) : ∀ j : ℕ, j ≤ m * (2 * S.card - 1 - l) →
      (2 * m) • a + (m * (l - 1) + j) • d ∈ (2 * m) • S := by
  induction m with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp
  | succ m ih =>
    intro j hj
    have hsplit : ∃ j1 j2 : ℕ, j = j1 + j2 ∧ j1 ≤ m * (2 * S.card - 1 - l) ∧
        j2 ≤ 2 * S.card - 1 - l := by
      rw [𝓾] at hj
      by_cases hc : j ≤ m * (2 * S.card - 1 - l)
      · exact ⟨j, 0, by omega, hc, 𝒼 _⟩
      · exact ⟨m * (2 * S.card - 1 - l), j - m * (2 * S.card - 1 - l), by omega, le_refl _,
          by omega⟩
    obtain ⟨j1, j2, rfl, hj1, hj2⟩ := hsplit
    have h1 := ih j1 hj1
    have h2 : 2 • a + (l - 1 + j2) • d ∈ S + S := two_mem hS (by omega) (by omega)
    have e1 : (2 * (m + 1)) • S = (2 * m) • S + (S + S) := by
      rw [𝔬, add_nsmul, two_nsmul]
    have e2 : (2 * (m + 1)) • a + ((m + 1) * (l - 1) + (j1 + j2)) • d =
        ((2 * m) • a + (m * (l - 1) + j1) • d) + (2 • a + (l - 1 + j2) • d) := by
      have e3 : (m + 1) * (l - 1) + (j1 + j2) = (m * (l - 1) + j1) + (l - 1 + j2) := by ring
      rw [e3, 𝔬, add_nsmul, add_nsmul]
      abel
    rw [e1, e2]
    exact 𝓼 h1 h2

lemma nsmul_nonempty {S : Finset α} (hne : S.Nonempty) (h : ℕ) : (h • S).Nonempty := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [succ_nsmul]
    exact ih.add hne

theorem exists_progression {S : Finset α} {a d : α} {l : ℕ} (hne : S.Nonempty)
    (hS : ∀ x ∈ S, ∃ i : ℕ, i < l ∧ x = a + i • d) (h : ℕ) :
    ∃ x₀ : α, ∀ j : ℕ, j ≤ (h / 2) * (2 * S.card - 1 - l) → x₀ + j • d ∈ h • S := by
  by_cases hl : l + 1 ≤ 2 * S.card
  · have hl1 : 1 ≤ l := by
      obtain ⟨x, hx⟩ := hne
      obtain ⟨i, hi, _⟩ := hS x hx
      omega
    rcases Nat.even_or_odd' h with ⟨m, rfl | rfl⟩
    · refine ⟨(2 * m) • a + (m * (l - 1)) • d, fun j hj => ?_⟩
      have hm : 2 * m / 2 = m := by omega
      rw [hm] at hj
      have := even_mem hS hl1 hl m j hj
      rw [add_nsmul, ← add_assoc] at this
      exact this
    · obtain ⟨s, hs⟩ := hne
      refine ⟨((2 * m) • a + (m * (l - 1)) • d) + s, fun j hj => ?_⟩
      have hm : (2 * m + 1) / 2 = m := by omega
      rw [hm] at hj
      have h1 := even_mem hS hl1 hl m j hj
      have e : ((2 * m) • a + (m * (l - 1)) • d) + s + j • d =
          ((2 * m) • a + (m * (l - 1) + j) • d) + s := by
        rw [add_nsmul]
        abel
      rw [e, succ_nsmul]
      exact 𝓼 h1 hs
  · obtain ⟨x, hx⟩ := nsmul_nonempty hne h
    refine ⟨x, fun j hj => ?_⟩
    have h0 : 2 * S.card - 1 - l = 0 := by omega
    rw [h0, 𝔋] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    simpa using hx

end progression

lemma exists_enum : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1.OMA.DF.Prop2.exists_enum := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1.OMA.DF.Prop2.exists_enum

lemma pair_eq {T T' : Finset ℕ} (hT : T.card = 2) (hT' : T'.card = 2)
    (hs : ∑ y ∈ T, y = ∑ y ∈ T', y) {a : ℕ} (ha : a ∈ T) (ha' : a ∈ T') : T = T' := by
  obtain ⟨b, hb⟩ := 𝔵.mp
    (by rw [𝒹 ha, hT] : (T.erase a).card = 1)
  obtain ⟨b', hb'⟩ := 𝔵.mp
    (by rw [𝒹 ha', hT'] : (T'.erase a).card = 1)
  have h1 : a + ∑ y ∈ T.erase a, y = ∑ y ∈ T, y := 𝓮 T (fun y => y) ha
  have h2 : a + ∑ y ∈ T'.erase a, y = ∑ y ∈ T', y := 𝓮 T' (fun y => y) ha'
  rw [hb, 𝓸] at h1
  rw [hb', 𝓸] at h2
  have hbb : b = b' := by omega
  rw [← 𝔯 ha, ← 𝔯 ha', hb, hb', hbb]

lemma greedy (B G : Finset ℕ) (x : ℕ) (h : G.card < ((𝒣 (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = x) (𝒠 2 B))).card) :
    ∃ T : Finset ℕ, T ⊆ B ∧ T.card = 2 ∧ ∑ y ∈ T, y = x ∧ Disjoint T G := by
  by_contra hcon
  have hall : ∀ T ∈ (𝒣 (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = x) (𝒠 2 B)), ∃ a, a ∈ T ∧ a ∈ G := by
    intro T hT
    rw [𝒡, 𝒨] at hT
    by_contra hno
    exact hcon ⟨T, hT.1.1, hT.1.2, hT.2, 𝒱.mpr fun a ha hG => hno ⟨a, ha, hG⟩⟩
  choose! g hg using hall
  have hle : ((𝒣 (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = x) (𝒠 2 B))).card ≤ G.card := by
    refine 𝓩 g (fun T hT => (hg T hT).2) ?_
    intro T hT T' hT' hgg
    have hT1 := hT
    have hT1' := hT'
    rw [𝒾, 𝒡, 𝒨] at hT1 hT1'
    refine pair_eq hT1.1.2 hT1'.1.2 (by rw [hT1.2, hT1'.2]) (hg T hT).1 ?_
    rw [hgg]
    exact (hg T' hT').1
  omega

lemma hfold_distinct (B : Finset ℕ) (v : ℕ) : ∀ h : ℕ, 2 * h ≤ v + 2 →
    ∀ x ∈ h • (𝒣 (fun xx : ℕ => v < (𝒣 (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (𝒠 2 B)).card) (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 2 B))), ∃ T : Finset ℕ, T ⊆ B ∧ T.card = 2 * h ∧ ∑ y ∈ T, y = x := by
  intro h
  induction h with
  | zero =>
    intro _ x hx
    rw [zero_nsmul, 𝕹] at hx
    exact ⟨∅, 𝔰 _, by simp, by simp [hx]⟩
  | succ h ih =>
    intro hh x hx
    rw [succ_nsmul, 𝕄] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨T, hTB, hTc, rfl⟩ := ih (by omega) y hy
    have hz2 := (𝒡.mp hz).2
    obtain ⟨T2, h2B, h2c, rfl, hdis⟩ := greedy B T z (by omega)
    refine ⟨T ∪ T2, 𝒿 hTB h2B, ?_, ?_⟩
    · rw [𝒧 hdis.symm, hTc, h2c]
      omega
    · rw [𝓃 hdis.symm]

lemma sumset_le (B : Finset ℕ) (v : ℕ) (hv : 2 ≤ v) :
    ((𝒣 (fun xx : ℕ => v < (𝒣 (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (𝒠 2 B)).card) (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 2 B))) + (𝒣 (fun xx : ℕ => v < (𝒣 (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (𝒠 2 B)).card) (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 2 B)))).card ≤ ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 4 B))).card := by
  refine 𝒤 fun x hx => ?_
  rw [← two_nsmul] at hx
  obtain ⟨T, hTB, hTc, hTs⟩ := hfold_distinct B v 2 (by omega) x hx
  exact 𝒝.mpr ⟨T, 𝒨.mpr ⟨hTB, hTc⟩, hTs⟩

lemma pairs_sub (B : Finset ℕ) : (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 2 B)) ⊆ B + B := by
  intro x hx
  obtain ⟨T, hT, rfl⟩ := 𝒝.mp hx
  rw [𝒨] at hT
  obtain ⟨p, q, hpq, rfl⟩ := 𝖈.mp hT.2
  rw [𝔜 hpq]
  exact 𝓼 (hT.1 (𝔈 _ _))
    (hT.1 (𝔦 (𝕺 _)))

lemma wall_card (L u : ℕ) : (L - u) * u ≤ ((𝒣 (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞 L ×ˢ 𝒞 L))).card := by
  have h := 𝓩 (s := 𝒞 (L - u) ×ˢ 𝒞 u)
    (t := (𝒣 (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞 L ×ˢ 𝒞 L))) (fun q : ℕ × ℕ => (q.1, q.1 + 1 + q.2)) (by
      intro q hq
      rw [𝒾, 𝓏, 𝒜, 𝒜] at hq
      rw [𝒾, 𝒡, 𝓏, 𝒜, 𝒜]
      dsimp only
      omega) (by
      intro q hq q' hq' hqq
      rw [Prod.mk.injEq] at hqq
      exact Prod.ext hqq.1 (by omega))
  rw [𝔐, 𝒯, 𝒯] at h
  exact h

lemma nest {f : ℕ → ℕ} (hf : StrictMono f) {q q' : ℕ × ℕ}
    (h : f q.1 + f q.2 = f q'.1 + f q'.2) (hlt : q.1 < q'.1) : q'.2 < q.2 := by
  have := hf hlt
  exact hf.lt_iff_lt.mp (by omega)

lemma nest0 {f : ℕ → ℕ} (hf : StrictMono f) {q q' : ℕ × ℕ}
    (h : f q.1 + f q.2 = f q'.1 + f q'.2) (heq : q.1 = q'.1) : q = q' := by
  refine Prod.ext heq (hf.injective ?_)
  rw [heq] at h
  omega

lemma fib_card {f : ℕ → ℕ} (hf : StrictMono f) (L u x : ℕ) :
    2 * ((𝒣 (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒣 (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞 L ×ˢ 𝒞 L)))).card ≤ u + 1 := by
  rcases ((𝒣 (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒣 (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞 L ×ˢ 𝒞 L)))).eq_empty_or_nonempty with he | hne
  · rw [he]
    simp
  have hmem : ∀ q ∈ (𝒣 (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒣 (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞 L ×ˢ 𝒞 L))), q.1 < q.2 ∧ q.2 ≤ q.1 + u ∧ f q.1 + f q.2 = x := by
    intro q hq
    have h1 := 𝒡.mp hq
    have h2 := (𝒡.mp h1.1).2
    exact ⟨h2.1, h2.2, h1.2⟩
  have hsum : ∀ q ∈ (𝒣 (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒣 (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞 L ×ˢ 𝒞 L))), ∀ q' ∈ (𝒣 (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒣 (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞 L ×ˢ 𝒞 L))),
      f q.1 + f q.2 = f q'.1 + f q'.2 := by
    intro q hq q' hq'
    rw [(hmem q hq).2.2, (hmem q' hq').2.2]
  obtain ⟨p0, hp0, hmin⟩ := 𝔨 ((𝒣 (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒣 (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞 L ×ˢ 𝒞 L)))) (fun q => q.1) hne
  have hbd : ∀ q ∈ (𝒣 (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒣 (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞 L ×ˢ 𝒞 L))), p0.1 ≤ q.1 ∧ q.2 ≤ p0.2 := by
    intro q hq
    refine ⟨hmin q hq, ?_⟩
    rcases eq_or_lt_of_le (hmin q hq) with h | h
    · rw [nest0 hf (hsum p0 hp0 q hq) h]
    · exact (nest hf (hsum p0 hp0 q hq) h).le
  have hinj1 : 𝔑 (fun q : ℕ × ℕ => q.1) (((𝒣 (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒣 (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞 L ×ˢ 𝒞 L))) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro q hq q' hq' h
    exact nest0 hf (hsum q hq q' hq') h
  have hinj2 : 𝔑 (fun q : ℕ × ℕ => q.2) (((𝒣 (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒣 (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞 L ×ˢ 𝒞 L))) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro q hq q' hq' h
    dsimp only at h
    rcases lt_trichotomy q.1 q'.1 with h1 | h1 | h1
    · have := nest hf (hsum q hq q' hq') h1
      omega
    · exact nest0 hf (hsum q hq q' hq') h1
    · have := nest hf (hsum q' hq' q hq) h1
      omega
  have hdisj : Disjoint (((𝒣 (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒣 (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞 L ×ˢ 𝒞 L)))).image (fun q : ℕ × ℕ => q.1))
      (((𝒣 (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒣 (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞 L ×ˢ 𝒞 L)))).image (fun q : ℕ × ℕ => q.2)) := by
    refine 𝒱.mpr fun i hi hi' => ?_
    obtain ⟨q, hq, rfl⟩ := 𝒝.mp hi
    obtain ⟨q', hq', hqq⟩ := 𝒝.mp hi'
    have h1 := (hmem q hq).1
    have h2 := (hmem q' hq').1
    have := nest hf (hsum q' hq' q hq) (by omega)
    omega
  have hsub : ((𝒣 (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒣 (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞 L ×ˢ 𝒞 L)))).image (fun q : ℕ × ℕ => q.1) ∪
      ((𝒣 (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒣 (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞 L ×ˢ 𝒞 L)))).image (fun q : ℕ × ℕ => q.2) ⊆ 𝓅 p0.1 (p0.1 + u) := by
    intro i hi
    rw [𝓄]
    have h0 := hmem p0 hp0
    rcases 𝒻.mp hi with h | h
    · obtain ⟨q, hq, rfl⟩ := 𝒝.mp h
      have h1 := hbd q hq
      have h2 := hmem q hq
      omega
    · obtain ⟨q, hq, rfl⟩ := 𝒝.mp h
      have h1 := hbd q hq
      have h2 := hmem q hq
      omega
  have hcard := 𝒤 hsub
  rw [𝒧 hdisj, 𝒲 hinj1, 𝒲 hinj2, 𝓶] at hcard
  omega

lemma pair_mem {f : ℕ → ℕ} (hf : StrictMono f) {L u : ℕ} {q : ℕ × ℕ} (hq : q ∈ (𝒣 (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞 L ×ˢ 𝒞 L))) :
    ({f q.1, f q.2} : Finset ℕ) ∈ 𝒠 2 ((𝒞 L).image f) ∧
      ∑ y ∈ ({f q.1, f q.2} : Finset ℕ), y = f q.1 + f q.2 := by
  have h1 := 𝒡.mp hq
  have h2 := 𝓏.mp h1.1
  have hne : f q.1 ≠ f q.2 := hf.injective.ne (by omega)
  refine ⟨𝒨.mpr ⟨?_, 𝔿 hne⟩, 𝔜 hne⟩
  intro y hy
  rw [𝒺, 𝔎] at hy
  rcases hy with rfl | rfl
  · exact 𝓴 f h2.1
  · exact 𝓴 f h2.2

lemma fib_le_reps {f : ℕ → ℕ} (hf : StrictMono f) (L u x : ℕ) :
    ((𝒣 (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒣 (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞 L ×ˢ 𝒞 L)))).card ≤ ((𝒣 (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = x) (𝒠 2 ((𝒞 L).image f)))).card := by
  refine 𝓩 (fun q : ℕ × ℕ => ({f q.1, f q.2} : Finset ℕ)) ?_ ?_
  · intro q hq
    have h1 := 𝒡.mp hq
    have h2 := pair_mem hf h1.1
    exact 𝒾.mpr (𝒡.mpr ⟨h2.1, by rw [h2.2]; exact h1.2⟩)
  · intro q hq q' hq' hqq
    have h1 := 𝒡.mp hq
    have h1' := 𝒡.mp hq'
    have h2 := (𝒡.mp h1.1).2
    have h2' := (𝒡.mp h1'.1).2
    have hsum : f q.1 + f q.2 = f q'.1 + f q'.2 := by rw [h1.2, h1'.2]
    have hin : f q.1 ∈ ({f q'.1, f q'.2} : Finset ℕ) := by
      have hqq' : ({f q.1, f q.2} : Finset ℕ) = {f q'.1, f q'.2} := hqq
      rw [← hqq']
      exact 𝔈 _ _
    rw [𝒺, 𝔎] at hin
    rcases hin with h | h
    · exact nest0 hf hsum (hf.injective h)
    · have h3 : q.1 = q'.2 := hf.injective h
      have := nest hf hsum.symm (by omega : q'.1 < q.1)
      omega

lemma count {f : ℕ → ℕ} (hf : StrictMono f) (L u v : ℕ) :
    2 * ((L - u) * u) ≤ ((𝒣 (fun xx : ℕ => v < (𝒣 (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (𝒠 2 ((𝒞 L).image f))).card) (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 2 ((𝒞 L).image f))))).card * (u + 1) +
      2 * v * ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 2 ((𝒞 L).image f)))).card := by
  have hW := wall_card L u
  have hfw : ((𝒣 (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞 L ×ˢ 𝒞 L))).card = ∑ x ∈ (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 2 ((𝒞 L).image f))), ((𝒣 (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒣 (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞 L ×ˢ 𝒞 L)))).card := 𝖉 (f := fun q : ℕ × ℕ => f q.1 + f q.2) (by
      intro q hq
      have h2 := pair_mem hf (𝒾.mp hq)
      exact 𝒾.mpr (𝒝.mpr ⟨_, h2.1, h2.2⟩))
  have hterm : ∀ x ∈ (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 2 ((𝒞 L).image f))), 2 * ((𝒣 (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒣 (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞 L ×ˢ 𝒞 L)))).card ≤
      (if v < ((𝒣 (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = x) (𝒠 2 ((𝒞 L).image f)))).card then u + 1 else 0) + 2 * v := by
    intro x _
    split_ifs with hc
    · have := fib_card hf L u x
      omega
    · have := fib_le_reps hf L u x
      omega
  have hsumite : ∑ x ∈ (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 2 ((𝒞 L).image f))),
      (if v < ((𝒣 (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = x) (𝒠 2 ((𝒞 L).image f)))).card then u + 1 else 0) =
      ((𝒣 (fun xx : ℕ => v < (𝒣 (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (𝒠 2 ((𝒞 L).image f))).card) (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 2 ((𝒞 L).image f))))).card * (u + 1) := by
    rw [← 𝕦, 𝒸, smul_eq_mul]
  calc 2 * ((L - u) * u) ≤ 2 * ((𝒣 (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞 L ×ˢ 𝒞 L))).card := 𝒥 2 hW
    _ = ∑ x ∈ (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 2 ((𝒞 L).image f))), 2 * ((𝒣 (fun p : ℕ × ℕ => f p.1 + f p.2 = x) (𝒣 (fun p : ℕ × ℕ => p.1 < p.2 ∧ p.2 ≤ p.1 + u) (𝒞 L ×ˢ 𝒞 L)))).card := by
        rw [hfw, 𝓬]
    _ ≤ ∑ x ∈ (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 2 ((𝒞 L).image f))),
          ((if v < ((𝒣 (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = x) (𝒠 2 ((𝒞 L).image f)))).card then u + 1 else 0) + 2 * v) := 𝒭 hterm
    _ = ((𝒣 (fun xx : ℕ => v < (𝒣 (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (𝒠 2 ((𝒞 L).image f))).card) (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 2 ((𝒞 L).image f))))).card * (u + 1) +
          2 * v * ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 2 ((𝒞 L).image f)))).card := by
        rw [𝒰, hsumite, 𝒸, smul_eq_mul]
        ring

lemma arith1 {L u w n X : ℕ} (hL : 10000000 ≤ L) (hu : L / 1000 = u) (hw : L / 1000000 = w)
    (hX : 10 * X ≤ 88 * L) (hc : 2 * ((L - u) * u) ≤ n * (u + 1) + 2 * (2 * w) * X) :
    196 * L ≤ 100 * n := by
  by_contra hcon
  have hn : 100 * n ≤ 196 * L := by omega
  have hu1 : 1000 * u ≤ L := by omega
  have hu2 : L ≤ 1000 * u + 999 := by omega
  have hw1 : 1000000 * w ≤ L := by omega
  have hu3 : 10000 ≤ u := by omega
  have s1 : w * (10 * X) ≤ w * (88 * L) := 𝒥 w hX
  have s2 : 1000000 * w * L ≤ L * L := 𝒦 L hw1
  have s3 : L * L ≤ L * (1000 * u + 999) := 𝒥 L hu2
  have s4 : 999 * L * u ≤ 1000 * (L - u) * u := 𝒦 u (by omega)
  have s5 : 100 * n * (u + 1) ≤ 196 * L * (u + 1) := 𝒦 _ hn
  have s6 : 10000 * L ≤ u * L := 𝒦 L hu3
  nlinarith

lemma arith3 {L w m j : ℕ} (hL : 10000000 ≤ L) (hw : L / 1000000 = w)
    (hm : 8 * L ≤ 100 * m + 200) (hj : 100000000 * j < L * L) : j ≤ (w / 2) * m := by
  obtain ⟨c, hc⟩ : ∃ c, w / 2 = c := ⟨_, rfl⟩
  rw [hc]
  have hc1 : L ≤ 2000000 * c + 1999999 := by omega
  have hc2 : 2000000 * c ≤ L := by omega
  have t1 : c * (8 * L) ≤ c * (100 * m + 200) := 𝒥 c hm
  have t2 : L * (8 * L) ≤ (2000000 * c + 1999999) * (8 * L) := 𝒦 _ hc1
  have t4 : 10000000 * L ≤ L * L := 𝒦 L hL
  have : L * L ≤ 100000000 * (c * m) := by nlinarith
  omega

theorem prop4_explicit
    (hF : ∀ (S : Finset ℕ) (b : ℕ), b + 3 ≤ S.card → (S + S).card ≤ 2 * S.card - 1 + b →
      ∃ a d : ℕ, 1 ≤ d ∧ ∀ x ∈ S, ∃ j : ℕ, j < S.card + b ∧ x = a + j * d)
    (B : Finset ℕ) (hL : 10 ^ 7 ≤ B.card)
    (h4 : 10 * ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card ≤ 58 * B.card) :
    ∃ x0 d : ℕ, 1 ≤ d ∧ ∀ j : ℕ, 10 ^ 8 * j < B.card ^ 2 →
      ∃ T : Finset ℕ, T ⊆ B ∧ T.card = 2 * (B.card / 10 ^ 6) ∧ ∑ x ∈ T, x = x0 + j * d := by
  obtain ⟨f, hf, hB⟩ := exists_enum B
  have h33 := card_add_self_le_gen B
  obtain ⟨L, hLdef⟩ : ∃ L, B.card = L := ⟨_, rfl⟩
  rw [hLdef] at hL h4 hB h33 ⊢
  have e6 : (10 : ℕ) ^ 6 = 1000000 := by norm_num
  have e7 : (10 : ℕ) ^ 7 = 10000000 := by norm_num
  have e8 : (10 : ℕ) ^ 8 = 100000000 := by norm_num
  rw [e7] at hL
  rw [e6, e8]
  obtain ⟨u, hu⟩ : ∃ u, L / 1000 = u := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, L / 1000000 = w := ⟨_, rfl⟩
  have hcount := count hf L u (2 * w)
  rw [← hB] at hcount
  have hQ := 𝒤 (pairs_sub B)
  have hD := sumset_le B (2 * w) (by omega)
  obtain ⟨F, hFdef⟩ : ∃ F, ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 4 B))).card = F := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X, ((𝒢 (fun T => ∑ x ∈ T, x) (𝒠 2 B))).card = X := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, ((𝒣 (fun xx : ℕ => (2 * w) < (𝒣 (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (𝒠 2 B)).card) (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 2 B)))).card = n := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D, ((𝒣 (fun xx : ℕ => (2 * w) < (𝒣 (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (𝒠 2 B)).card) (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 2 B))) + (𝒣 (fun xx : ℕ => (2 * w) < (𝒣 (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (𝒠 2 B)).card) (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 2 B)))).card = D := ⟨_, rfl⟩
  rw [hFdef] at h4 h33 hD
  rw [hXdef] at hQ hcount
  rw [hn] at hcount
  rw [hDdef] at hD
  have hn196 : 196 * L ≤ 100 * n := arith1 hL hu hw (by omega) hcount
  obtain ⟨b, hb⟩ : ∃ b, D + 1 - 2 * n = b := ⟨_, rfl⟩
  obtain ⟨a, d, hd, hAP⟩ := hF ((𝒣 (fun xx : ℕ => (2 * w) < (𝒣 (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (𝒠 2 B)).card) (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 2 B)))) b (by rw [hn]; omega) (by rw [hDdef, hn]; omega)
  have hne : ((𝒣 (fun xx : ℕ => (2 * w) < (𝒣 (fun Tt : Finset ℕ => ∑ yy ∈ Tt, yy = xx) (𝒠 2 B)).card) (𝒢 (fun T => ∑ x ∈ T, x) (𝒠 2 B)))).Nonempty := 𝒽.mp (by omega)
  obtain ⟨x₀, hx₀⟩ := exists_progression (a := a) (d := d) (l := n + b) hne (fun x hx => by
    obtain ⟨j, hj, rfl⟩ := hAP x hx
    rw [hn] at hj
    exact ⟨j, hj, by rw [smul_eq_mul]⟩) w
  rw [hn] at hx₀
  refine ⟨x₀, d, hd, fun j hj => ?_⟩
  rw [pow_two] at hj
  have hjle : j ≤ (w / 2) * (2 * n - 1 - (n + b)) := arith3 hL hw (by omega) hj
  have hmem := hx₀ j hjle
  rw [smul_eq_mul] at hmem
  rw [hw]
  exact hfold_distinct B (2 * w) w (by omega) _ hmem

theorem prop4
    (hF : ∀ (S : Finset ℕ) (b : ℕ), b + 3 ≤ S.card → (S + S).card ≤ 2 * S.card - 1 + b →
      ∃ a d : ℕ, 1 ≤ d ∧ ∀ x ∈ S, ∃ j : ℕ, j < S.card + b ∧ x = a + j * d) :
    ∃ L₀ : ℕ, ∀ B : Finset ℕ, L₀ ≤ B.card →
      10 * ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card ≤ 58 * B.card →
      ∃ x0 d : ℕ, 1 ≤ d ∧ ∀ j : ℕ, 10 ^ 8 * j < B.card ^ 2 →
        ∃ T : Finset ℕ, T ⊆ B ∧ T.card = 2 * (B.card / 10 ^ 6) ∧ ∑ x ∈ T, x = x0 + j * d :=
  ⟨10 ^ 7, fun B hL h4 => prop4_explicit hF B hL h4⟩

theorem prop4_unconditional :
    ∃ L₀ : ℕ, ∀ B : Finset ℕ, L₀ ≤ B.card →
      10 * ((B.powersetCard 4).image (fun T => ∑ x ∈ T, x)).card ≤ 58 * B.card →
      ∃ x0 d : ℕ, 1 ≤ d ∧ ∀ j : ℕ, 10 ^ 8 * j < B.card ^ 2 →
        ∃ T : Finset ℕ, T ⊆ B ∧ T.card = 2 * (B.card / 10 ^ 6) ∧ ∑ x ∈ T, x = x0 + j * d :=
  prop4 OMA.Freiman3k4.freiman_3k4

end OMA.DF.Prop4

namespace OMA.P_Erdos875_DF_AbsorberInput

theorem absorber_input : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ A : Finset ℕ, (A : Set ℕ) ⊆ Set.Icc 1 N →
    Erdos875.IsAdmissible (A : Set ℕ) → 4 * N ≤ A.card * (A.card + 3) →
    ∃ C : Finset ℕ, C ⊆ A ∧ ∃ x0 δ : ℕ, C.card = A.card / (4 * 10 ^ 6) ∧ 1 ≤ δ ∧
      ∀ j : ℕ, 10 ^ 8 * j < C.card ^ 2 →
        ∃ T : Finset ℕ, T ⊆ C ∧ T.card = 2 * (C.card / 10 ^ 6) ∧ ∑ x ∈ T, x = x0 + j * δ := by
  obtain ⟨N₂, hN₂⟩ := OMA.DF.Prop2.prop2
  obtain ⟨L₀, hL₀⟩ := OMA.DF.Prop4.prop4_unconditional
  refine ⟨max N₂ ((4 * 10 ^ 6 * (L₀ + 1) + 100) ^ 2), fun N hN A hA hadm h4N => ?_⟩
  have hN1 : N₂ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : (4 * 10 ^ 6 * (L₀ + 1) + 100) ^ 2 ≤ N := le_trans (le_max_right _ _) hN
  have hk : 4 * 10 ^ 6 * (L₀ + 1) + 100 ≤ A.card := by
    by_contra hc
    have h0 : A.card + 3 ≤ 4 * (4 * 10 ^ 6 * (L₀ + 1) + 100) := by omega
    have h1 : A.card * (A.card + 3) ≤
        (4 * 10 ^ 6 * (L₀ + 1) + 100) * (4 * (4 * 10 ^ 6 * (L₀ + 1) + 100)) := 𝓂 (by omega) h0
    have h2 : (4 * 10 ^ 6 * (L₀ + 1) + 100) * (4 * (4 * 10 ^ 6 * (L₀ + 1) + 100)) =
        4 * (4 * 10 ^ 6 * (L₀ + 1) + 100) ^ 2 := by ring
    have h3 : A.card * (A.card + 3) < (4 * 10 ^ 6 * (L₀ + 1) + 100) * (A.card + 3) := 𝔥 (by omega) (by omega)
    have h4 : (4 * 10 ^ 6 * (L₀ + 1) + 100) * (A.card + 3) ≤
        (4 * 10 ^ 6 * (L₀ + 1) + 100) * (4 * (4 * 10 ^ 6 * (L₀ + 1) + 100)) := 𝒥 _ h0
    omega
  have hadmF : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x := by
    intro T₁ T₂ h1 h2 c1 c2 hne heq
    exact 𝓋.mp (hadm (show T₁.card ∈ Set.Ici 1 from c1)
      (show T₂.card ∈ Set.Ici 1 from c2) hne)
      ⟨T₁, 𝓁.mpr h1, rfl, rfl⟩ ⟨T₂, 𝓁.mpr h2, rfl, heq.symm⟩
  have hkk : 100 * A.card ≤ A.card * A.card := 𝒦 _ (by omega)
  have hexp : A.card * (A.card + 3) = A.card * A.card + 3 * A.card := by ring
  have hsq : A.card ^ 2 = A.card * A.card := sq _
  have hL : L₀ + 1 ≤ A.card / (4 * 10 ^ 6) := by
    rw [𝔲 (by norm_num)]; omega
  have hL2 : 2000 * (A.card / (4 * 10 ^ 6)) ≤ A.card := by
    have := 𝔓 A.card (4 * 10 ^ 6)
    omega
  obtain ⟨B, hBA, hBc, hB4⟩ := hN₂ N hN1 A hA hadmF (by rw [hsq]; omega)
    (A.card / (4 * 10 ^ 6)) (by omega) hL2
  obtain ⟨x0, d, hd, hP⟩ := hL₀ B (by omega) (by rw [hBc]; omega)
  exact ⟨B, hBA, x0, d, hBc, hd, hP⟩

end OMA.P_Erdos875_DF_AbsorberInput

theorem _root_.OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1 : OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.P_Erdos875_DF_AbsorberInput.absorber_input
end
end CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1
end

section
namespace CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H2
section
namespace OMA.DF.Prop1

open Finset

lemma packing : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1.OMA.DF.Prop2.packing := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1.OMA.DF.Prop2.packing

lemma sum_range_quad : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1.OMA.DF.Prop2.sum_range_quad := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1.OMA.DF.Prop2.sum_range_quad

lemma sum_Ico_quad : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1.OMA.DF.Prop2.sum_Ico_quad := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1.OMA.DF.Prop2.sum_Ico_quad

theorem prop1_explicit : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1.OMA.DF.Prop2.prop1_explicit := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1.OMA.DF.Prop2.prop1_explicit

theorem prop1 : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ A : Finset ℕ, (A : Set ℕ) ⊆ Set.Icc 1 N →
    (∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card → T₁.card ≠ T₂.card →
      ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x) →
    9604 * N ≤ 2500 * A.card ^ 2 →
    ∃ s : ℕ, A.card ≤ 10 * s ∧ 4 * s ≤ 3 * A.card ∧
      100 * ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card < 144 * (s * (A.card - s)) :=
  ⟨10 ^ 8, fun _ hN _ hsub hadm hcard => prop1_explicit hN hsub hadm hcard⟩

end OMA.DF.Prop1

namespace OMA.P_Erdos875_DF_SmallSumset

theorem small_sumset : ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N → ∀ A : Finset ℕ, (A : Set ℕ) ⊆ Set.Icc 1 N →
    Erdos875.IsAdmissible (A : Set ℕ) → 4 * N ≤ A.card * (A.card + 3) →
    ∃ s : ℕ, A.card ≤ 10 * s ∧ 4 * s ≤ 3 * A.card ∧
      ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card < 2 * N := by
  obtain ⟨N₁, hN₁⟩ := OMA.DF.Prop1.prop1
  refine ⟨max N₁ (10 ^ 6), fun N hN A hA hadm h4N => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 10 ^ 6 ≤ N := le_trans (le_max_right _ _) hN
  have hk : 100 ≤ A.card := by
    by_contra hc
    have h1 : A.card * (A.card + 3) ≤ 99 * (99 + 3) := 𝓂 (by omega) (by omega)
    omega
  have hadmF : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x := by
    intro T₁ T₂ h1 h2 c1 c2 hne heq
    exact 𝓋.mp (hadm (show T₁.card ∈ Set.Ici 1 from c1)
      (show T₂.card ∈ Set.Ici 1 from c2) hne)
      ⟨T₁, 𝓁.mpr h1, rfl, rfl⟩ ⟨T₂, 𝓁.mpr h2, rfl, heq.symm⟩
  have hkk : 100 * A.card ≤ A.card * A.card := 𝒦 _ hk
  have hexp : A.card * (A.card + 3) = A.card * A.card + 3 * A.card := by ring
  have hsq : A.card ^ 2 = A.card * A.card := sq _
  obtain ⟨s, hs1, hs2, hs3⟩ := hN₁ N hN1 A hA hadmF (by rw [hsq]; omega)
  have hstr := OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1.straus_bound hA hadm
  refine ⟨s, hs1, hs2, ?_⟩
  have hsk : 4 * (s * (A.card - s)) ≤ A.card * A.card := by
    obtain ⟨d, hd⟩ : ∃ d, A.card = s + d := ⟨A.card - s, by omega⟩
    rw [hd, 𝔪]
    nlinarith [sq_nonneg ((s : ℤ) - d)]
  omega

end OMA.P_Erdos875_DF_SmallSumset

theorem _root_.OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H2 : OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.P_Erdos875_DF_SmallSumset.small_sumset
end
end CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H2
end

section
theorem OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1 : OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1.H1 :=
  OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1.main OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H1 OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1_R1_H2
end

section
namespace CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H2
section
theorem OMA.e875_sums (B : Finset ℕ) : ∀ r : ℕ, r ≤ B.card →
    r * (B.card - r) + 1 ≤ ((B.powersetCard r).image (fun T => ∑ x ∈ T, x)).card := by
  classical
  induction B using 𝔆 with
  | empty =>
    intro r hr
    have : r = 0 := by simpa using hr
    subst this
    simp
  | insert M s hM ih =>
    intro r hr
    have hMs : M ∉ s := fun h => lt_irrefl _ (hM M h)
    rw [𝒪 hMs] at hr ⊢
    by_cases hrs : r ≤ s.card
    · obtain ⟨d, hd⟩ := 𝓧 hrs
      have ih' := ih r hrs
      obtain ⟨T', hT', hmax⟩ := 𝖃 (s.powersetCard r)
        (fun T => ∑ x ∈ T, x) (𝓎.mpr hrs)
      rw [𝒨] at hT'
      have hle : ∀ t ∈ T', t ≤ ∑ x ∈ T', x := fun t ht => 𝓒 (f := fun x => x) (fun _ _ => 𝒼 _) ht
      have hJ : (T'.image (fun t => (∑ x ∈ T', x) - t + M)).card = r := by
        rw [𝒲, hT'.2]
        intro a ha b hb hab
        have h1 := hle a ha
        have h2 := hle b hb
        have hab' : (∑ x ∈ T', x) - a + M = (∑ x ∈ T', x) - b + M := hab
        omega
      have hdisj : Disjoint ((s.powersetCard r).image (fun T => ∑ x ∈ T, x))
          (T'.image (fun t => (∑ x ∈ T', x) - t + M)) := by
        rw [𝒱]
        intro v hv hv'
        obtain ⟨T, hT, rfl⟩ := 𝒝.mp hv
        obtain ⟨t, ht, he⟩ := 𝒝.mp hv'
        have h1 : ∑ x ∈ T, x ≤ ∑ x ∈ T', x := hmax T hT
        have h2 := hle t ht
        have h3 := hM t (hT'.1 ht)
        have he' : (∑ x ∈ T', x) - t + M = ∑ x ∈ T, x := he
        omega
      have hsub : ((s.powersetCard r).image (fun T => ∑ x ∈ T, x)) ∪
          (T'.image (fun t => (∑ x ∈ T', x) - t + M)) ⊆
          ((insert M s).powersetCard r).image (fun T => ∑ x ∈ T, x) := by
        intro v hv
        rcases 𝒻.mp hv with hv | hv
        · obtain ⟨T, hT, rfl⟩ := 𝒝.mp hv
          rw [𝒨] at hT
          exact 𝒝.mpr ⟨T, 𝒨.mpr
            ⟨hT.1.trans (𝔫 _ _), hT.2⟩, rfl⟩
        · obtain ⟨t, ht, rfl⟩ := 𝒝.mp hv
          have hMe : M ∉ T'.erase t := fun h => hMs (hT'.1 (𝒴 h))
          refine 𝒝.mpr ⟨insert M (T'.erase t), 𝒨.mpr ⟨?_, ?_⟩, ?_⟩
          · exact 𝕽 _ ((𝓻 _ _).trans hT'.1)
          · rw [𝒪 hMe, 𝒹 ht, hT'.2]
            have : 0 < T'.card := 𝒽.mpr ⟨t, ht⟩
            omega
          · show ∑ x ∈ insert M (T'.erase t), x = (∑ x ∈ T', x) - t + M
            rw [𝓚 hMe]
            have h5 : ∑ x ∈ T'.erase t, x + t = ∑ x ∈ T', x := 𝓹 T' (fun x => x) ht
            omega
      have hc := 𝒤 hsub
      rw [𝒧 hdisj, hJ] at hc
      have e1 : s.card + 1 - r = d + 1 := by omega
      have e2 : s.card - r = d := by omega
      rw [e1]
      rw [e2] at ih'
      have : r * (d + 1) = r * d + r := by ring
      omega
    · have hr' : r = s.card + 1 := by omega
      have hne : ((insert M s).powersetCard r).Nonempty :=
        𝓎.mpr (by rw [𝒪 hMs]; omega)
      have := 𝒽.mpr (hne.image (fun T => ∑ x ∈ T, x))
      rw [hr'] at this ⊢
      simp only [𝕔, 𝔋]
      omega

theorem _root_.OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H2 : OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1.H2 := by
  intro B r hr
  exact OMA.e875_sums B r hr
end
end CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H2
end

section
theorem OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1 : OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.H1 :=
  OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1.main OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H1 OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1_R1_H2
end

section
namespace CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2
section
namespace OMA.P_Erdos875_DF_Fill

open Finset

def sw (I : Finset ℕ) (x y : ℕ) : Finset ℕ := insert y (I.erase x)

def dset (n : ℕ) (I : Finset ℕ) : Finset ℕ := I.filter (fun i => i + 1 < n ∧ i + 1 ∉ I)

lemma sw_sub {n : ℕ} {I : Finset ℕ} {x y : ℕ} (hI : I ⊆ range n) (hy : y < n) :
    sw I x y ⊆ range n := by
  intro z hz
  rcases 𝒺.mp hz with rfl | hz
  · exact 𝒜.mpr hy
  · exact hI (𝒴 hz)

lemma sw_card {I : Finset ℕ} {x y : ℕ} (hx : x ∈ I) (hy : y ∉ I) :
    (sw I x y).card = I.card := by
  have h1 : y ∉ I.erase x := fun h => hy (𝒴 h)
  have h2 : 0 < I.card := 𝒽.mpr ⟨x, hx⟩
  rw [sw, 𝒪 h1, 𝒹 hx]
  omega

lemma sw_sum {I : Finset ℕ} {x y : ℕ} (hx : x ∈ I) (hy : y ∉ I) (f : ℕ → ℕ) :
    ∑ i ∈ sw I x y, f i + f x = ∑ i ∈ I, f i + f y := by
  have h1 : y ∉ I.erase x := fun h => hy (𝒴 h)
  rw [sw, 𝓚 h1]
  have := 𝓹 I f hx
  omega

lemma mem_sw {I : Finset ℕ} {x y z : ℕ} : z ∈ sw I x y ↔ z = y ∨ (z ≠ x ∧ z ∈ I) := by
  simp [sw, 𝒺, 𝓉]

lemma mem_dset {n : ℕ} {I : Finset ℕ} {i : ℕ} :
    i ∈ dset n I ↔ i ∈ I ∧ i + 1 < n ∧ i + 1 ∉ I := by
  simp [dset]

lemma b_grow {n : ℕ} {b : ℕ → ℕ} (hb : ∀ i, i + 1 < n → b i < b (i + 1)) :
    ∀ i j, i ≤ j → j < n → b i + (j - i) ≤ b j := by
  intro i j hij
  induction j, hij using 𝓦 with
  | base => intro _; simp
  | succ j hij ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hb j hj
    omega

lemma gap_tele {n : ℕ} {b : ℕ → ℕ} (hb : ∀ i, i + 1 < n → b i < b (i + 1)) :
    ∀ N, N < n → ∑ i ∈ range N, (b (i + 1) - b i - 1) + b 0 + N = b N := by
  intro N
  induction N with
  | zero => intro _; simp
  | succ N ih =>
    intro hN
    have h1 := ih (by omega)
    have h2 := hb N hN
    rw [𝓠]
    omega

lemma cnt_succ {S : Finset ℕ} {x y : ℕ} (hy : y ∈ S) (hxy : x < y) :
    (S.filter (· ≤ x)).card + 1 ≤ (S.filter (· ≤ y)).card := by
  have hn : y ∉ S.filter (· ≤ x) := by
    intro h
    have := (𝒡.mp h).2
    omega
  rw [← 𝒪 hn]
  apply 𝒤
  intro z hz
  rcases 𝒺.mp hz with rfl | hz
  · exact 𝒡.mpr ⟨hy, le_refl _⟩
  · have h := 𝒡.mp hz
    exact 𝒡.mpr ⟨h.1, by have := h.2; omega⟩

lemma cnt_succ' {S : Finset ℕ} {x y : ℕ} (hy : y ∈ S) (hxy : x < y) :
    (S.filter (y < ·)).card + 1 ≤ (S.filter (x < ·)).card := by
  have hn : y ∉ S.filter (y < ·) := by
    intro h
    have := (𝒡.mp h).2
    omega
  rw [← 𝒪 hn]
  apply 𝒤
  intro z hz
  rcases 𝒺.mp hz with rfl | hz
  · exact 𝒡.mpr ⟨hy, hxy⟩
  · have h := 𝒡.mp hz
    exact 𝒡.mpr ⟨h.1, by have := h.2; omega⟩

lemma cnt_fill {S : Finset ℕ} {x y : ℕ} (hxy : x ≤ y) (h : ∀ v, x < v → v ≤ y → v ∈ S) :
    (S.filter (· ≤ x)).card + y ≤ (S.filter (· ≤ y)).card + x := by
  have hd : Disjoint (S.filter (· ≤ x)) (𝕐 x y) := by
    refine 𝒱.mpr fun z hz hz2 => ?_
    have h1 := (𝒡.mp hz).2
    have h2 := (𝕅.mp hz2).1
    omega
  have hsub : S.filter (· ≤ x) ∪ 𝕐 x y ⊆ S.filter (· ≤ y) := by
    intro z hz
    rcases 𝒻.mp hz with hz | hz
    · have h1 := 𝒡.mp hz
      exact 𝒡.mpr ⟨h1.1, by have := h1.2; omega⟩
    · have h1 := 𝕅.mp hz
      exact 𝒡.mpr ⟨h z h1.1 h1.2, h1.2⟩
  have hc := 𝒤 hsub
  rw [𝒧 hd, Nat.card_Ioc] at hc
  omega

lemma exists_down {k : ℕ} {I : Finset ℕ} (hk : I.card = k) (hne : I ≠ range k) :
    ∃ i, i ∉ I ∧ i + 1 ∈ I := by
  by_contra hcon
  push Not at hcon
  have h1 : ∃ j, j < k ∧ j ∉ I := by
    by_contra h
    push Not at h
    have hsub : range k ⊆ I := fun j hj => h j (𝒜.mp hj)
    exact hne (𝓣 hsub (by simp [hk])).symm
  obtain ⟨j, hjk, hj⟩ := h1
  have h2 : ∀ x, j ≤ x → x ∉ I := by
    intro x hx
    induction x, hx using 𝓦 with
    | base => exact hj
    | succ x _ ih => exact hcon x ih
  have hsub : I ⊆ range j := by
    intro x hx
    by_contra h
    exact h2 x (by simpa using h) hx
  have := 𝒤 hsub
  simp at this
  omega

lemma exists_up {n k : ℕ} {I : Finset ℕ} (hI : I ⊆ range n) (hk : I.card = k) (hkn : k ≤ n)
    (hne : I ≠ 𝒩 (n - k) n) : ∃ p, p ∈ dset n I := by
  by_contra hcon
  push Not at hcon
  have hup : ∀ p, p ∈ I → p + 1 < n → p + 1 ∈ I := by
    intro p hp hp1
    by_contra h
    exact hcon p (mem_dset.mpr ⟨hp, hp1, h⟩)
  have h1 : ∃ j, n - k ≤ j ∧ j < n ∧ j ∉ I := by
    by_contra h
    push Not at h
    have hsub : 𝒩 (n - k) n ⊆ I := fun j hj => by
      have := 𝒷.mp hj
      exact h j this.1 this.2
    exact hne (𝓣 hsub (by simp [hk]; omega)).symm
  obtain ⟨j, hj1, hj2, hj⟩ := h1
  have h2 : ∀ d x, x + d = j → x ∉ I := by
    intro d
    induction d with
    | zero => intro x hx; simpa [← hx] using hj
    | succ d ih =>
      intro x hx hxI
      exact ih (x + 1) (by omega) (hup x hxI (by omega))
  have hsub : I ⊆ 𝒩 (j + 1) n := by
    intro x hx
    have hxn := 𝒜.mp (hI hx)
    refine 𝒷.mpr ⟨?_, hxn⟩
    by_contra h
    exact h2 (j - x) x (by omega) hx
  have := 𝒤 hsub
  simp at this
  omega

lemma down_chain {n k : ℕ} {b : ℕ → ℕ} {S : Finset ℕ} (hb : ∀ i, i + 1 < n → b i < b (i + 1))
    (hS : ∀ I : Finset ℕ, I ⊆ range n → I.card = k → ∑ i ∈ I, b i ∈ S) :
    ∀ m, ∀ I : Finset ℕ, I ⊆ range n → I.card = k → ∑ i ∈ I, i = m →
      (∑ i ∈ range k, b i ≤ ∑ i ∈ I, b i) ∧
      m + 1 ≤ (S.filter (· ≤ ∑ i ∈ I, b i)).card + ∑ i ∈ range k, i := by
  intro m
  induction m using 𝓔 with
  | _ m ih =>
    intro I hI hk hm
    by_cases hbot : I = range k
    · subst hbot
      refine ⟨le_refl _, ?_⟩
      have hmem : ∑ i ∈ range k, b i ∈ S.filter (· ≤ ∑ i ∈ range k, b i) :=
        𝒡.mpr ⟨hS _ hI hk, le_refl _⟩
      have := 𝒽.mpr ⟨_, hmem⟩
      omega
    · obtain ⟨i, hi, hi1⟩ := exists_down hk hbot
      have hi1n : i + 1 < n := 𝒜.mp (hI hi1)
      have hsub := sw_sub (x := i + 1) hI (show i < n by omega)
      have hcard := (sw_card hi1 hi).trans hk
      have hsum := sw_sum hi1 hi b
      have hsumi := sw_sum hi1 hi (fun j => j)
      have hbi := hb i hi1n
      obtain ⟨h1, h2⟩ := ih (m - 1) (by omega) (sw I (i + 1) i) hsub hcard (by omega)
      have hc := cnt_succ (S := S) (x := ∑ j ∈ sw I (i + 1) i, b j) (y := ∑ j ∈ I, b j)
        (hS I hI hk) (by omega)
      refine ⟨by omega, by omega⟩

lemma up_chain {n k : ℕ} {b : ℕ → ℕ} {S : Finset ℕ} (hb : ∀ i, i + 1 < n → b i < b (i + 1))
    (hkn : k ≤ n)
    (hS : ∀ I : Finset ℕ, I ⊆ range n → I.card = k → ∑ i ∈ I, b i ∈ S) :
    ∀ m, ∀ I : Finset ℕ, I ⊆ range n → I.card = k → n * k - ∑ i ∈ I, i = m →
      (∑ i ∈ I, b i ≤ ∑ i ∈ 𝒩 (n - k) n, b i) ∧
      ∑ i ∈ 𝒩 (n - k) n, i ≤ (S.filter (∑ i ∈ I, b i < ·)).card + ∑ i ∈ I, i := by
  intro m
  induction m using 𝓔 with
  | _ m ih =>
    intro I hI hk hm
    by_cases htop : I = 𝒩 (n - k) n
    · subst htop
      exact ⟨le_refl _, by omega⟩
    · obtain ⟨p, hp⟩ := exists_up hI hk hkn htop
      obtain ⟨hpI, hp1, hp1I⟩ := mem_dset.mp hp
      have hsub := sw_sub (x := p) hI hp1
      have hcard := (sw_card hpI hp1I).trans hk
      have hsum := sw_sum hpI hp1I b
      have hsumi := sw_sum hpI hp1I (fun j => j)
      have hbi := hb p hp1
      have hbound : ∑ i ∈ sw I p (p + 1), i ≤ n * k := by
        calc ∑ i ∈ sw I p (p + 1), i ≤ ∑ _i ∈ sw I p (p + 1), n := 𝒭 fun i hi => (𝒜.mp (hsub hi)).le
          _ = k * n := by simp [hcard]
          _ = n * k := 𝓊 _ _
      obtain ⟨h1, h2⟩ := ih (n * k - ∑ i ∈ sw I p (p + 1), i) (by omega) (sw I p (p + 1))
        hsub hcard rfl
      have hc := cnt_succ' (S := S) (x := ∑ j ∈ I, b j) (y := ∑ j ∈ sw I p (p + 1), b j)
        (hS _ hsub hcard) (by omega)
      refine ⟨by omega, by omega⟩

lemma shift_mem {n k : ℕ} {b : ℕ → ℕ} {S : Finset ℕ}
    (hS : ∀ I : Finset ℕ, I ⊆ range n → I.card = k → ∑ i ∈ I, b i ∈ S)
    {I A : Finset ℕ} (hI : I ⊆ range n) (hk : I.card = k) (hA : A ⊆ I)
    (h : ∀ x ∈ A, x + 1 < n ∧ x + 1 ∉ I ∧ b (x + 1) = b x + 1) :
    ∑ i ∈ I, b i + A.card ∈ S := by
  have hinj : 𝓱 (fun x : ℕ => x + 1) := fun x y hxy => by
    simp only at hxy; omega
  have hd : Disjoint (I \ A) (A.image (fun x => x + 1)) := by
    refine 𝒱.mpr fun z hz hz2 => ?_
    obtain ⟨x, hx, rfl⟩ := 𝒝.mp hz2
    exact (h x hx).2.1 (𝒬.mp hz).1
  have hsub : (I \ A) ∪ A.image (fun x => x + 1) ⊆ range n := by
    intro z hz
    rcases 𝒻.mp hz with hz | hz
    · exact hI (𝒬.mp hz).1
    · obtain ⟨x, hx, rfl⟩ := 𝒝.mp hz
      exact 𝒜.mpr (h x hx).1
  have hcard : ((I \ A) ∪ A.image (fun x => x + 1)).card = k := by
    rw [𝒧 hd, 𝒶 _ hinj, 𝓐 hA, hk]
  have hmem := hS _ hsub hcard
  have hsum : ∑ i ∈ (I \ A) ∪ A.image (fun x => x + 1), b i = ∑ i ∈ I, b i + A.card := by
    rw [𝓃 hd, 𝓍 (fun x _ y _ hxy => hinj hxy)]
    have h1 : ∑ x ∈ A, b (x + 1) = ∑ x ∈ A, b x + A.card := by
      rw [𝓑 rfl (fun x hx => (h x hx).2.2), 𝒰]
      simp
    have h2 := 𝔘 (f := b) hA
    omega
  rw [← hsum]
  exact hmem

lemma fill {n k g : ℕ} {b : ℕ → ℕ} {S : Finset ℕ} (hb : ∀ i, i + 1 < n → b i < b (i + 1))
    (hn : 1 ≤ n) (hg : b (n - 1) = b 0 + (n - 1) + g)
    (hS : ∀ I : Finset ℕ, I ⊆ range n → I.card = k → ∑ i ∈ I, b i ∈ S)
    {I : Finset ℕ} (hI : I ⊆ range n) (hk : I.card = k) (hD : g + 1 ≤ (dset n I).card)
    {p : ℕ} (hp : p ∈ dset n I) :
    ∀ v, ∑ i ∈ I, b i < v → v ≤ ∑ i ∈ sw I p (p + 1), b i → v ∈ S := by
  obtain ⟨hpI, hp1, hp1I⟩ := mem_dset.mp hp
  have hsum := sw_sum hpI hp1I b
  have hbp := hb p hp1
  set D := dset n I with hDdef
  have hDsub : D ⊆ range (n - 1) := by
    intro i hi
    have := (mem_dset.mp hi).2.1
    exact 𝒜.mpr (by omega)
  have htot : ∑ i ∈ D, (b (i + 1) - b i - 1) ≤ g := by
    have h1 := 𝔞 (f := fun i => b (i + 1) - b i - 1) hDsub
    have h2 := gap_tele hb (n - 1) (by omega)
    omega
  have hsplit := 𝓹 D (fun i => b (i + 1) - b i - 1) hp
  have hcf := 𝔏 (s := D.erase p)
    (fun i => b (i + 1) = b i + 1)
  have hce : (D.erase p).card = D.card - 1 := 𝒹 hp
  have hbad : ((D.erase p).filter (fun i => ¬ b (i + 1) = b i + 1)).card ≤
      ∑ i ∈ D.erase p, (b (i + 1) - b i - 1) := by
    rw [𝖇]
    apply 𝒭
    intro i hi
    have hiD := 𝒴 hi
    have := hb i (mem_dset.mp hiD).2.1
    split_ifs with hif <;> omega
  have hU : ∀ x ∈ (D.erase p).filter (fun i => b (i + 1) = b i + 1),
      x + 1 < n ∧ x + 1 ∉ I ∧ b (x + 1) = b x + 1 := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := 𝒡.mp hx
    have hxD := mem_dset.mp (𝒴 hx1)
    exact ⟨hxD.2.1, hxD.2.2, hx2⟩
  have hUI : (D.erase p).filter (fun i => b (i + 1) = b i + 1) ⊆ I := by
    intro x hx
    exact (mem_dset.mp (𝒴 (𝒡.mp hx).1)).1
  have hUcard : b (p + 1) - b p - 1 ≤
      ((D.erase p).filter (fun i => b (i + 1) = b i + 1)).card := by omega
  intro v hv1 hv2
  by_cases hlast : v = ∑ i ∈ sw I p (p + 1), b i
  · rw [hlast]
    exact hS _ (sw_sub hI hp1) ((sw_card hpI hp1I).trans hk)
  · have hj : v - ∑ i ∈ I, b i ≤
        ((D.erase p).filter (fun i => b (i + 1) = b i + 1)).card := by omega
    obtain ⟨A, hA⟩ := 𝓎.mpr hj
    obtain ⟨hA1, hA2⟩ := 𝒨.mp hA
    have := shift_mem hS hI hk (hA1.trans hUI) (fun x hx => hU x (hA1 hx))
    rw [hA2] at this
    have hv : ∑ i ∈ I, b i + (v - ∑ i ∈ I, b i) = v := by omega
    rwa [hv] at this

lemma good_move {n R : ℕ} {I : Finset ℕ} (hR : R ≤ (dset n I).card) (hR1 : 1 ≤ R) :
    (∃ p ∈ dset n I, R ≤ (dset n (sw I p (p + 1))).card) ∨
    ((dset n I).card = R ∧ ∀ p ∈ dset n I, (∀ q, q + 1 = p → q ∉ I) ∧ (p + 2 < n → p + 2 ∈ I)) := by
  have hbase : ∀ p ∈ dset n I, (dset n I).erase p ⊆ dset n (sw I p (p + 1)) := by
    intro p _ i hi
    obtain ⟨hne, hiD⟩ := 𝓉.mp hi
    obtain ⟨h1, h2, h3⟩ := mem_dset.mp hiD
    refine mem_dset.mpr ⟨mem_sw.mpr (Or.inr ⟨hne, h1⟩), h2, ?_⟩
    intro h
    rcases mem_sw.mp h with h | h
    · omega
    · exact h3 h.2
  by_cases hgt : R < (dset n I).card
  · left
    obtain ⟨p, hp⟩ := 𝒽.mp (show 0 < (dset n I).card by omega)
    refine ⟨p, hp, ?_⟩
    have h1 := 𝒤 (hbase p hp)
    rw [𝒹 hp] at h1
    omega
  · have heq : (dset n I).card = R := by omega
    by_cases hex : ∃ p ∈ dset n I, (∃ q, q + 1 = p ∧ q ∈ I) ∨ (p + 2 < n ∧ p + 2 ∉ I)
    · left
      obtain ⟨p, hp, hcase⟩ := hex
      obtain ⟨hpI, hp1, hp1I⟩ := mem_dset.mp hp
      refine ⟨p, hp, ?_⟩
      have key : ∃ x, x ∉ (dset n I).erase p ∧ x ∈ dset n (sw I p (p + 1)) := by
        rcases hcase with ⟨q, hq, hqI⟩ | ⟨h1, h2⟩
        · refine ⟨q, ?_, ?_⟩
          · intro h
            have := (mem_dset.mp (𝒴 h)).2.2
            rw [hq] at this
            exact this hpI
          · refine mem_dset.mpr ⟨mem_sw.mpr (Or.inr ⟨by omega, hqI⟩), by omega, ?_⟩
            intro h
            rcases mem_sw.mp h with h | h
            · omega
            · exact h.1 hq
        · refine ⟨p + 1, ?_, ?_⟩
          · intro h
            exact hp1I (mem_dset.mp (𝒴 h)).1
          · refine mem_dset.mpr ⟨mem_sw.mpr (Or.inl rfl), h1, ?_⟩
            intro h
            rcases mem_sw.mp h with h | h
            · omega
            · exact h2 h.2
      obtain ⟨x, hx1, hx2⟩ := key
      have hsub : insert x ((dset n I).erase p) ⊆ dset n (sw I p (p + 1)) := by
        intro z hz
        rcases 𝒺.mp hz with rfl | hz
        · exact hx2
        · exact hbase p hp hz
      have h1 := 𝒤 hsub
      rw [𝒪 hx1, 𝒹 hp] at h1
      omega
    · right
      refine ⟨heq, fun p hp => ⟨fun q hq hqI => hex ⟨p, hp, Or.inl ⟨q, hq, hqI⟩⟩, fun h1 => ?_⟩⟩
      by_contra h2
      exact hex ⟨p, hp, Or.inr ⟨h1, h2⟩⟩

lemma terminal_form {n k R : ℕ} {I : Finset ℕ} (hI : I ⊆ range n) (hk : I.card = k)
    (hR1 : 1 ≤ R) (hc : (dset n I).card = R)
    (hst : ∀ p ∈ dset n I, (∀ q, q + 1 = p → q ∉ I) ∧ (p + 2 < n → p + 2 ∈ I)) :
    ∃ d, d + 2 + (k - R) = n ∧ R ≤ k ∧
      I = (range R).image (fun i => d - 2 * i) ∪ 𝒩 (d + 2) n := by
  have hne : (dset n I).Nonempty := 𝒽.mp (by omega)
  obtain ⟨hdI, hd1, hd1I⟩ := mem_dset.mp (𝓈 _ hne)
  have hmax : ∀ x ∈ dset n I, x ≤ (dset n I).max' hne := fun x hx => 𝓭 _ x hx
  have hdD : (dset n I).max' hne ∈ dset n I := 𝓈 _ hne
  generalize (dset n I).max' hne = d at hdI hd1 hd1I hmax hdD
  
  have h1 : ∀ x, d + 2 ≤ x → x < n → x ∈ I := by
    intro x hx
    induction x, hx using 𝓦 with
    | base => intro h; exact (hst d hdD).2 h
    | succ x hx ih =>
      intro hxn
      by_contra hcon
      have := hmax x (mem_dset.mpr ⟨ih (by omega), hxn, hcon⟩)
      omega
  
  have h2 : ∀ x ∈ I, x ∉ dset n I → d + 2 ≤ x := by
    intro x hxI hxD
    by_contra hcon
    have hxd : x < d := by
      rcases 𝔌 x d with h | h
      · exact h
      · exfalso
        have : x = d ∨ x = d + 1 := by omega
        rcases this with rfl | rfl
        · exact hxD hdD
        · exact hd1I hxI
    have hcl : ∀ t, x + t ≤ d → x + t ∈ I ∧ x + t ∉ dset n I := by
      intro t
      induction t with
      | zero => intro _; exact ⟨hxI, hxD⟩
      | succ t ih =>
        intro ht
        obtain ⟨ha, hb'⟩ := ih (by omega)
        have hin : x + t + 1 ∈ I := by
          by_contra hno
          exact hb' (mem_dset.mpr ⟨ha, by omega, hno⟩)
        refine ⟨hin, fun hD' => ?_⟩
        exact (hst _ hD').1 (x + t) rfl ha
    have := (hcl (d - x) (by omega)).2
    rw [show x + (d - x) = d by omega] at this
    exact this hdD
  
  have h3 : ∀ j, ∀ p ∈ dset n I, p + 2 * j ≤ d → p + 2 * j ∈ dset n I := by
    intro j
    induction j with
    | zero => intro p hp _; simpa using hp
    | succ j ih =>
      intro p hp hle
      have hq := ih p hp (by omega)
      obtain ⟨hq1, hq2, hq3⟩ := mem_dset.mp hq
      have hne1 : p + 2 * j + 1 ≠ d := fun h => hq3 (h ▸ hdI)
      have hin : p + 2 * j + 2 ∈ I := (hst _ hq).2 (by omega)
      have : p + 2 * (j + 1) = p + 2 * j + 2 := by ring
      rw [this]
      by_contra hno
      have := h2 _ hin hno
      omega
  
  have h4 : ∀ p ∈ dset n I, ∃ j, j < R ∧ p + 2 * j = d := by
    intro p hp
    have hpd := hmax p hp
    have hq := h3 ((d - p) / 2) p hp (by omega)
    have heq : p + 2 * ((d - p) / 2) = d := by
      by_contra hne'
      have h5 : p + 2 * ((d - p) / 2) + 1 = d := by omega
      have := (mem_dset.mp hq).2.2
      rw [h5] at this
      exact this hdI
    refine ⟨(d - p) / 2, ?_, heq⟩
    have hinj : 𝓱 (fun i : ℕ => p + 2 * i) := fun x y hxy => by
      simp only at hxy; omega
    have hsub : (range ((d - p) / 2 + 1)).image (fun i => p + 2 * i) ⊆ dset n I := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := 𝒝.mp hz
      have := 𝒜.mp hi
      exact h3 i p hp (by omega)
    have := 𝒤 hsub
    rw [𝒶 _ hinj, 𝒯, hc] at this
    omega
  have hDeq : dset n I = (range R).image (fun i => d - 2 * i) := by
    apply 𝓣
    · intro p hp
      obtain ⟨j, hj, hpj⟩ := h4 p hp
      exact 𝒝.mpr ⟨j, 𝒜.mpr hj, by omega⟩
    · rw [hc]
      exact 𝓙.trans (by simp)
  have hIeq : I = dset n I ∪ 𝒩 (d + 2) n := by
    ext x
    constructor
    · intro hx
      by_cases hxD : x ∈ dset n I
      · exact 𝓗 _ hxD
      · exact 𝓛 _
          (𝒷.mpr ⟨h2 x hx hxD, 𝒜.mp (hI hx)⟩)
    · intro hx
      rcases 𝒻.mp hx with hx | hx
      · exact (mem_dset.mp hx).1
      · have := 𝒷.mp hx
        exact h1 x this.1 this.2
  have hdisj : Disjoint (dset n I) (𝒩 (d + 2) n) := by
    refine 𝒱.mpr fun x hx hx2 => ?_
    have := hmax x hx
    have := (𝒷.mp hx2).1
    omega
  have hcard : k = R + (n - (d + 2)) := by
    have := congrArg 𝖌 hIeq
    rw [𝒧 hdisj, hc, hk, 𝓪] at this
    exact this
  refine ⟨d, by omega, by omega, ?_⟩
  rw [← hDeq]
  exact hIeq

abbrev qset (n k g : ℕ) : Finset ℕ :=
  (range (g + 1)).image (fun i => (n + g - 1 - k) - 2 * i) ∪ 𝒩 (n + g + 1 - k) n

lemma phaseB {n k g : ℕ} {b : ℕ → ℕ} {S : Finset ℕ} (hb : ∀ i, i + 1 < n → b i < b (i + 1))
    (hn : 1 ≤ n) (hkn : k + 1 ≤ n) (hg : b (n - 1) = b 0 + (n - 1) + g)
    (hS : ∀ I : Finset ℕ, I ⊆ range n → I.card = k → ∑ i ∈ I, b i ∈ S) :
    ∀ m, ∀ I : Finset ℕ, I ⊆ range n → I.card = k → g + 1 ≤ (dset n I).card →
      n * k - ∑ i ∈ I, i = m →
      (S.filter (· ≤ ∑ i ∈ I, b i)).card + ∑ i ∈ qset n k g, b i ≤
        (S.filter (· ≤ ∑ i ∈ qset n k g, b i)).card + ∑ i ∈ I, b i := by
  intro m
  induction m using 𝓔 with
  | _ m ih =>
    intro I hI hk hD hm
    rcases good_move hD (by omega) with ⟨p, hp, hp2⟩ | ⟨hc, hst⟩
    · obtain ⟨hpI, hp1, hp1I⟩ := mem_dset.mp hp
      have hsub := sw_sub (x := p) hI hp1
      have hcard := (sw_card hpI hp1I).trans hk
      have hsum := sw_sum hpI hp1I b
      have hsumi := sw_sum hpI hp1I (fun j => j)
      have hbi := hb p hp1
      have hbound : ∑ i ∈ sw I p (p + 1), i ≤ n * k := by
        calc ∑ i ∈ sw I p (p + 1), i ≤ ∑ _i ∈ sw I p (p + 1), n := 𝒭 fun i hi => (𝒜.mp (hsub hi)).le
          _ = k * n := by simp [hcard]
          _ = n * k := 𝓊 _ _
      have h1 := ih (n * k - ∑ i ∈ sw I p (p + 1), i) (by omega) (sw I p (p + 1))
        hsub hcard hp2 rfl
      have h2 := cnt_fill (S := S) (x := ∑ i ∈ I, b i) (y := ∑ i ∈ sw I p (p + 1), b i)
        (by omega) (fill hb hn hg hS hI hk hD hp)
      omega
    · obtain ⟨d, hd1, hd2, hd3⟩ := terminal_form hI hk (by omega) hc hst
      have hd : d = n + g - 1 - k := by omega
      have hd' : d + 2 = n + g + 1 - k := by omega
      have : I = qset n k g := by
        rw [hd3, qset, hd', hd]
      rw [this]

abbrev pset (k g : ℕ) : Finset ℕ :=
  range (k - g) ∪ (range g).image (fun u => k - g + 1 + 2 * u)

lemma pset_disj (k g : ℕ) :
    Disjoint (range (k - g)) ((range g).image (fun u => k - g + 1 + 2 * u)) := by
  refine 𝒱.mpr fun x hx hx2 => ?_
  obtain ⟨u, _, rfl⟩ := 𝒝.mp hx2
  have := 𝒜.mp hx
  omega

lemma pset_inj (k g : ℕ) : 𝓱 (fun u : ℕ => k - g + 1 + 2 * u) := fun x y hxy => by
  simp only at hxy; omega

lemma pset_sum (k g : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ pset k g, f i = ∑ i ∈ range (k - g), f i + ∑ u ∈ range g, f (k - g + 1 + 2 * u) := by
  rw [pset, 𝓃 (pset_disj k g), 𝓍 (fun x _ y _ hxy => pset_inj k g hxy)]

lemma pset_sub {n k g : ℕ} (h1 : g + 1 ≤ k) (h2 : k + g + 1 ≤ n) : pset k g ⊆ range n := by
  intro x hx
  rcases 𝒻.mp hx with hx | hx
  · have := 𝒜.mp hx
    exact 𝒜.mpr (by omega)
  · obtain ⟨u, hu, rfl⟩ := 𝒝.mp hx
    have := 𝒜.mp hu
    exact 𝒜.mpr (by omega)

lemma pset_card {k g : ℕ} (h1 : g + 1 ≤ k) : (pset k g).card = k := by
  rw [pset, 𝒧 (pset_disj k g), 𝒶 _ (pset_inj k g), 𝒯, 𝒯]
  omega

lemma pset_dset {n k g : ℕ} (h1 : g + 1 ≤ k) (h2 : k + g + 1 ≤ n) :
    g + 1 ≤ (dset n (pset k g)).card := by
  have hnot : ∀ x, x ∈ pset k g → x < k - g ∨ ∃ u, u < g ∧ x = k - g + 1 + 2 * u := by
    intro x hx
    rcases 𝒻.mp hx with hx | hx
    · exact Or.inl (𝒜.mp hx)
    · obtain ⟨u, hu, rfl⟩ := 𝒝.mp hx
      exact Or.inr ⟨u, 𝒜.mp hu, rfl⟩
  have hsub : insert (k - g - 1) ((range g).image (fun u => k - g + 1 + 2 * u)) ⊆
      dset n (pset k g) := by
    intro x hx
    rcases 𝒺.mp hx with rfl | hx
    · refine mem_dset.mpr ⟨𝓗 _ (𝒜.mpr (by omega)),
        by omega, fun h => ?_⟩
      rcases hnot _ h with h | ⟨u, _, h⟩ <;> omega
    · obtain ⟨u, hu, rfl⟩ := 𝒝.mp hx
      have hu' := 𝒜.mp hu
      refine mem_dset.mpr ⟨𝓛 _ (𝒝.mpr ⟨u, hu, rfl⟩),
        by omega, fun h => ?_⟩
      rcases hnot _ h with h | ⟨u', _, h⟩ <;> omega
  have hni : k - g - 1 ∉ (range g).image (fun u => k - g + 1 + 2 * u) := by
    intro h
    obtain ⟨u, _, hu⟩ := 𝒝.mp h
    omega
  have := 𝒤 hsub
  rw [𝒪 hni, 𝒶 _ (pset_inj k g), 𝒯] at this
  exact this

lemma qset_disj (n k g : ℕ) (_h1 : g + 1 ≤ k) (h2 : k + g + 1 ≤ n) :
    Disjoint ((range (g + 1)).image (fun i => (n + g - 1 - k) - 2 * i))
      (𝒩 (n + g + 1 - k) n) := by
  refine 𝒱.mpr fun x hx hx2 => ?_
  obtain ⟨u, _, rfl⟩ := 𝒝.mp hx
  have := (𝒷.mp hx2).1
  omega

lemma qset_inj (n k g : ℕ) (h2 : k + g + 1 ≤ n) :
    ∀ x ∈ range (g + 1), ∀ y ∈ range (g + 1),
      (n + g - 1 - k) - 2 * x = (n + g - 1 - k) - 2 * y → x = y := by
  intro x hx y hy hxy
  have := 𝒜.mp hx
  have := 𝒜.mp hy
  omega

lemma qset_sum (n k g : ℕ) (h1 : g + 1 ≤ k) (h2 : k + g + 1 ≤ n) (f : ℕ → ℕ) :
    ∑ i ∈ qset n k g, f i = ∑ i ∈ range (g + 1), f ((n + g - 1 - k) - 2 * i) +
      ∑ i ∈ 𝒩 (n + g + 1 - k) n, f i := by
  rw [qset, 𝓃 (qset_disj n k g h1 h2), 𝓍 (qset_inj n k g h2)]

lemma qset_sub {n k g : ℕ} (h1 : g + 1 ≤ k) (h2 : k + g + 1 ≤ n) : qset n k g ⊆ range n := by
  intro x hx
  rcases 𝒻.mp hx with hx | hx
  · obtain ⟨u, _, rfl⟩ := 𝒝.mp hx
    exact 𝒜.mpr (by omega)
  · exact 𝒜.mpr (𝒷.mp hx).2

lemma qset_card {n k g : ℕ} (h1 : g + 1 ≤ k) (h2 : k + g + 1 ≤ n) : (qset n k g).card = k := by
  rw [qset, 𝒧 (qset_disj n k g h1 h2), 𝒲 (fun x hx y hy hxy => qset_inj n k g h2 x hx y hy hxy), 𝒯, 𝓪]
  omega

lemma phaseB' {n k g : ℕ} {b : ℕ → ℕ} {S : Finset ℕ} (hb : ∀ i, i + 1 < n → b i < b (i + 1))
    (hn : 1 ≤ n) (hg : b (n - 1) = b 0 + (n - 1) + g)
    (hS : ∀ I : Finset ℕ, I ⊆ range n → I.card = k → ∑ i ∈ I, b i ∈ S) :
    ∀ m, ∀ I : Finset ℕ, I ⊆ range n → I.card = k → g + 1 ≤ (dset n I).card →
      n * k - ∑ i ∈ I, i = m →
      ∀ v, ∑ i ∈ I, b i ≤ v → v ≤ ∑ i ∈ qset n k g, b i → v ∈ S := by
  intro m
  induction m using 𝓔 with
  | _ m ih =>
    intro I hI hk hD hm v hv1 hv2
    rcases good_move hD (by omega) with ⟨p, hp, hp2⟩ | ⟨hc, hst⟩
    · obtain ⟨hpI, hp1, hp1I⟩ := mem_dset.mp hp
      have hsub := sw_sub (x := p) hI hp1
      have hcard := (sw_card hpI hp1I).trans hk
      have hsumi := sw_sum hpI hp1I (fun j => j)
      have hbound : ∑ i ∈ sw I p (p + 1), i ≤ n * k := by
        calc ∑ i ∈ sw I p (p + 1), i ≤ ∑ _i ∈ sw I p (p + 1), n := 𝒭 fun i hi => (𝒜.mp (hsub hi)).le
          _ = k * n := by simp [hcard]
          _ = n * k := 𝓊 _ _
      by_cases hle : v ≤ ∑ i ∈ sw I p (p + 1), b i
      · by_cases heq : v = ∑ i ∈ I, b i
        · rw [heq]; exact hS I hI hk
        · exact fill hb hn hg hS hI hk hD hp v (by omega) hle
      · exact ih (n * k - ∑ i ∈ sw I p (p + 1), i) (by omega) (sw I p (p + 1))
          hsub hcard hp2 rfl v (by omega) hv2
    · obtain ⟨d, hd1, hd2, hd3⟩ := terminal_form hI hk (by omega) hc hst
      have hd : d = n + g - 1 - k := by omega
      have hd' : d + 2 = n + g + 1 - k := by omega
      have hIq : I = qset n k g := by
        rw [hd3, qset, hd', hd]
      rw [hIq] at hv1
      have : v = ∑ i ∈ qset n k g, b i := by omega
      rw [this, ← hIq]
      exact hS I hI hk

theorem fill_main (n s g : ℕ) (b : ℕ → ℕ) (hb : ∀ i, i + 1 < n → b i < b (i + 1))
    (hg : b (n - 1) = b 0 + (n - 1) + g) (h1 : g + 1 ≤ s) (h2 : s + g + 1 ≤ n) (v : ℕ)
    (hv1 : ∑ i ∈ 𝒞 s, b i + 2 * (g + 1) ^ 2 ≤ v)
    (hv2 : v + 2 * (g + 1) ^ 2 ≤ ∑ i ∈ 𝒩 (n - s) n, b i) :
    ∃ I : Finset ℕ, I ⊆ 𝒞 n ∧ I.card = s ∧ ∑ i ∈ I, b i = v := by
  have hgrow := b_grow hb
  have hdiff : ∀ i j, i ≤ j → j < n → b j ≤ b i + (j - i) + g := by
    intro i j hij hj
    have e1 := hgrow 0 i (𝒼 _) (by omega)
    have e2 := hgrow j (n - 1) (by omega) (by omega)
    omega
  have hS : ∀ I : Finset ℕ, I ⊆ range n → I.card = s →
      ∑ i ∈ I, b i ∈ ((range n).powersetCard s).image (fun I => ∑ i ∈ I, b i) :=
    fun I hI hc => 𝒝.mpr ⟨I, 𝒨.mpr ⟨hI, hc⟩, rfl⟩
  
  have hP : ∑ i ∈ pset s g, b i ≤ ∑ i ∈ range s, b i + 2 * (g + 1) ^ 2 := by
    rw [pset_sum]
    have e1 := 𝓀 b (s - g) g
    rw [show s - g + g = s by omega] at e1
    have e2 : ∑ u ∈ range g, b (s - g + 1 + 2 * u) ≤ ∑ u ∈ range g, (b (s - g + u) + 2 * g) := 𝒭 fun u hu => by
        have hu' := 𝒜.mp hu
        have := hdiff (s - g + u) (s - g + 1 + 2 * u) (by omega) (by omega)
        omega
    rw [𝒰, 𝒸, 𝒯, smul_eq_mul] at e2
    have e3 : g * (2 * g) ≤ 2 * (g + 1) ^ 2 := by nlinarith
    omega
  
  have hQ : ∑ i ∈ 𝒩 (n - s) n, b i ≤ ∑ i ∈ qset n s g, b i + 2 * (g + 1) ^ 2 := by
    rw [qset_sum n s g h1 h2]
    have e1 := 𝔡 b (show n - s ≤ n + g + 1 - s by omega)
      (show n + g + 1 - s ≤ n by omega)
    have e2 := 𝓓 b (n - s) (n + g + 1 - s)
    rw [show n + g + 1 - s - (n - s) = g + 1 by omega] at e2
    have e3 := 𝓲 (fun j => b (n - s + j)) (g + 1)
    have e4 : ∑ j ∈ range (g + 1), b (n - s + (g + 1 - 1 - j)) ≤
        ∑ i ∈ range (g + 1), (b ((n + g - 1 - s) - 2 * i) + 2 * (g + 1)) := 𝒭 fun j hj => by
        have hj' := 𝒜.mp hj
        have := hdiff ((n + g - 1 - s) - 2 * j) (n - s + (g + 1 - 1 - j)) (by omega) (by omega)
        omega
    rw [𝒰, 𝒸, 𝒯, smul_eq_mul] at e4
    have e5 : (g + 1) * (2 * (g + 1)) = 2 * (g + 1) ^ 2 := by ring
    omega
  have hmem := phaseB' hb (by omega) hg hS _ (pset s g) (pset_sub h1 h2) (pset_card h1)
    (pset_dset h1 h2) rfl v (by omega) (by omega)
  obtain ⟨I, hI, hIs⟩ := 𝒝.mp hmem
  obtain ⟨hI1, hI2⟩ := 𝒨.mp hI
  exact ⟨I, hI1, hI2, hIs⟩

end OMA.P_Erdos875_DF_Fill

theorem _root_.OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2 : OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.H2 :=
  fun n s g b hb hg h1 h2 v hv1 hv2 =>
    OMA.P_Erdos875_DF_Fill.fill_main n s g b hb hg h1 h2 v hv1 hv2
end
end CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2
end

section
theorem OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1 : OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1.H1 :=
  OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.main OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1 OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2
end

section
namespace OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H2_R1

open Finset

def H1 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, (A : Set ℕ) ⊆ Set.Icc 1 N →
    Erdos875.IsAdmissible (A : Set ℕ) → 4 * N ≤ A.card * (A.card + 3) →
    ∃ q u r : ℕ, 1 ≤ q ∧ 100 * u ≤ A.card ∧ 32 * r ≤ u ∧
      (∀ a ∈ A, ∀ b ∈ A, a % q = b % q) ∧
      ∃ x ∈ A, ∃ y ∈ A, (A.filter (· < x)).card = u ∧ (A.filter (y < ·)).card = u ∧
        y ≤ x + q * (A.card - 2 * u - 1 + r)

def H2 : Prop :=
  ∀ (n s g : ℕ) (b : ℕ → ℕ), (∀ i, i + 1 < n → b i < b (i + 1)) →
    b (n - 1) = b 0 + (n - 1) + g → g + 1 ≤ s → s + g + 1 ≤ n →
    ∀ v : ℕ, ∑ i ∈ 𝒞 s, b i + 2 * (g + 1) ^ 2 ≤ v →
      v + 2 * (g + 1) ^ 2 ≤ ∑ i ∈ 𝒩 (n - s) n, b i →
      ∃ I : Finset ℕ, I ⊆ 𝒞 n ∧ I.card = s ∧ ∑ i ∈ I, b i = v

lemma grow : type_of% @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.grow := @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.grow

lemma width : type_of% @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.width := @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.width

lemma sep_step : type_of% @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.sep_step := @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.sep_step

lemma shift_sum : type_of% @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.shift_sum := @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.shift_sum

lemma alg1 : type_of% @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.alg1 := @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.alg1

lemma alg0 : type_of% @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.alg0 := @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.alg0

lemma sum_id : type_of% @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.sum_id := @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.sum_id

lemma claim : type_of% @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.claim := @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.claim

lemma pipe : type_of% @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.pipe := @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.pipe

lemma setup : type_of% @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.setup := @_root_.OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1.setup

theorem main : H1 → H2 → OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1.H2 := by
  intro hDense hFill
  obtain ⟨N₀, hN₀⟩ := hDense
  refine ⟨max N₀ (10 ^ 7), fun N hN A hA hadm h100 _ hprim => ?_⟩
  have hN1 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 10 ^ 7 ≤ N := le_trans (le_max_right _ _) hN
  have hk : 2000 ≤ A.card := by
    by_contra hc
    have h1 : A.card * (25 * A.card + 51) ≤ 1999 * (25 * 1999 + 51) := 𝓂 (by omega) (by omega)
    omega
  have hexp : A.card * (25 * A.card + 51) = 25 * (A.card * A.card) + 51 * A.card := by ring
  have h4N : 4 * N ≤ A.card * (A.card + 3) := by
    have : A.card * (A.card + 3) = A.card * A.card + 3 * A.card := by ring
    omega
  obtain ⟨q, u, r, hq, hu, hru, hmod, x, hx, y, hy, hxc, hyc, hxy⟩ := hN₀ N hN1 A hA hadm h4N
  have hq1 : q = 1 := by
    by_contra hne
    obtain ⟨a, ha, b, hb, hab⟩ := hprim q (by omega)
    exact hab (hmod a ha b hb)
  subst hq1
  obtain ⟨α, c, g, hα, hα0, hNc, hgr, hg, hmem, hsurj, hadmI⟩ :=
    setup hA hadm hq hmod hu hk hx hy hxc hyc hxy
  have hp := pipe hFill hα hα0 hNc hq hadmI hg hu (by omega) h4N hk
  have hgrow := grow hα
  intro a ha b hb
  obtain ⟨i, hi, rfl⟩ := hsurj a ha
  obtain ⟨j, hj, rfl⟩ := hsurj b hb
  have h1 := hgrow j (A.card - 1) (by omega) (by omega)
  simp only [𝕘, 𝔷] at hp ⊢
  omega

end OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H2_R1
end

section
theorem OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H2 : OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1.H2 :=
  OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H2_R1.main OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H1 OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2
end

section
namespace CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H3
section
namespace OMA.P_Erdos875_DF_R1_H3

open Finset

def sw (I : Finset ℕ) (x y : ℕ) : Finset ℕ := insert y (I.erase x)

def dset (n : ℕ) (I : Finset ℕ) : Finset ℕ := I.filter (fun i => i + 1 < n ∧ i + 1 ∉ I)

lemma sw_sub : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.sw_sub := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.sw_sub

lemma sw_card : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.sw_card := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.sw_card

lemma sw_sum : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.sw_sum := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.sw_sum

lemma mem_sw : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.mem_sw := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.mem_sw

lemma mem_dset : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.mem_dset := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.mem_dset

lemma b_grow : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.b_grow := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.b_grow

lemma gap_tele : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.gap_tele := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.gap_tele

lemma cnt_succ : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.cnt_succ := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.cnt_succ

lemma cnt_succ' : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.cnt_succ' := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.cnt_succ'

lemma cnt_fill : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.cnt_fill := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.cnt_fill

lemma exists_down : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.exists_down := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.exists_down

lemma exists_up : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.exists_up := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.exists_up

lemma down_chain : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.down_chain := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.down_chain

lemma up_chain : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.up_chain := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.up_chain

lemma shift_mem : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.shift_mem := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.shift_mem

lemma fill : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.fill := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.fill

lemma good_move : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.good_move := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.good_move

lemma terminal_form : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.terminal_form := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.terminal_form

abbrev qset (n k g : ℕ) : Finset ℕ :=
  (range (g + 1)).image (fun i => (n + g - 1 - k) - 2 * i) ∪ 𝒩 (n + g + 1 - k) n

lemma phaseB : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.phaseB := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.phaseB

abbrev pset (k g : ℕ) : Finset ℕ :=
  range (k - g) ∪ (range g).image (fun u => k - g + 1 + 2 * u)

lemma pset_disj : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.pset_disj := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.pset_disj

lemma pset_inj : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.pset_inj := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.pset_inj

lemma pset_sum : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.pset_sum := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.pset_sum

lemma pset_sub : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.pset_sub := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.pset_sub

lemma pset_card : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.pset_card := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.pset_card

lemma pset_dset : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.pset_dset := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.pset_dset

lemma qset_disj : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.qset_disj := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.qset_disj

lemma qset_inj : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.qset_inj := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.qset_inj

lemma qset_sum : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.qset_sum := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.qset_sum

lemma qset_sub : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.qset_sub := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.qset_sub

lemma qset_card : type_of% @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.qset_card := @_root_.CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1_R1_H2.OMA.P_Erdos875_DF_Fill.qset_card

lemma rot (F G : ℕ → ℕ) (N h X Y : ℕ) (hh : h ≤ N)
    (h1 : ∀ j, j < h → F j ≤ G (N - h + j))
    (h2 : ∀ j, j < N - h → F (h + j) + Y ≤ G j + X) :
    ∑ j ∈ range N, F j + (N - h) * Y ≤ ∑ j ∈ range N, G j + (N - h) * X := by
  have e1 := 𝓀 F h (N - h)
  rw [show h + (N - h) = N by omega] at e1
  have e2 := 𝓀 G (N - h) h
  rw [show N - h + h = N by omega] at e2
  have a1 : ∑ j ∈ range h, F j ≤ ∑ j ∈ range h, G (N - h + j) := 𝒭 fun j hj => h1 j (𝒜.mp hj)
  have a2 : ∑ j ∈ range (N - h), (F (h + j) + Y) ≤ ∑ j ∈ range (N - h), (G j + X) := 𝒭 fun j hj => h2 j (𝒜.mp hj)
  rw [𝒰, 𝒰, 𝒸, 𝒸, 𝒯, smul_eq_mul, smul_eq_mul] at a2
  omega

lemma mid (F G : ℕ → ℕ) (g c X Y : ℕ)
    (h0 : ∀ i, i < g + c + g → F i ≤ G i)
    (hm : ∀ j, j < c → F (g + j) + X ≤ G (g + j) + Y) :
    ∑ i ∈ range (g + c + g), F i + c * X ≤ ∑ i ∈ range (g + c + g), G i + c * Y := by
  rw [𝓀 F (g + c) g, 𝓀 G (g + c) g, 𝓀 F g c, 𝓀 G g c]
  have a1 : ∑ j ∈ range g, F j ≤ ∑ j ∈ range g, G j := 𝒭 fun j hj => h0 j (by have := 𝒜.mp hj; omega)
  have a3 : ∑ j ∈ range g, F (g + c + j) ≤ ∑ j ∈ range g, G (g + c + j) := 𝒭 fun j hj => h0 _ (by have := 𝒜.mp hj; omega)
  have a2 : ∑ j ∈ range c, (F (g + j) + X) ≤ ∑ j ∈ range c, (G (g + j) + Y) := 𝒭 fun j hj => hm j (𝒜.mp hj)
  rw [𝒰, 𝒰, 𝒸, 𝒸, 𝒯, smul_eq_mul, smul_eq_mul] at a2
  omega

lemma final_ineq (a : ℕ → ℕ) (n k g : ℕ) (ha : ∀ i j, i ≤ j → j < n → a i ≤ a j)
    (hn : 20 ≤ n) (hk : k = n / 2) (h10 : 10 * g ≤ n) :
    2 * ∑ u ∈ range g, a (k - g + 1 + 2 * u) + 2 * ∑ j ∈ range (g + 1), a (n - k + j) +
        ∑ i ∈ range k, a i ≤
      2 * ∑ u ∈ range g, a (k - g + u) + 2 * ∑ j ∈ range (g + 1), a (n - k - g - 1 + 2 * j) +
        ∑ i ∈ range k, a (n - k + i) := by
  have hlohi : a (n - k - g - 1) ≤ a (n - k + g) := ha _ _ (by omega) (by omega)
  have rA := rot (fun u => a (k - g + 1 + 2 * u)) (fun u => a (k - g + u)) g (g / 2)
    (a (n - k + g)) (a (n - k - g - 1)) (by omega)
    (fun j hj => ha _ _ (by omega) (by omega))
    (fun j hj => by
      have e1 := ha (k - g + 1 + 2 * (g / 2 + j)) (n - k + g) (by omega) (by omega)
      have e2 := ha (n - k - g - 1) (k - g + j) (by omega) (by omega)
      change a (k - g + 1 + 2 * (g / 2 + j)) + a (n - k - g - 1) ≤ a (k - g + j) + a (n - k + g)
      omega)
  have rC := rot (fun j => a (n - k + j)) (fun j => a (n - k - g - 1 + 2 * j)) (g + 1)
    ((g + 1) / 2) (a (n - k + g)) (a (n - k - g - 1)) (by omega)
    (fun j hj => ha _ _ (by omega) (by omega))
    (fun j hj => by
      have e1 := ha (n - k + ((g + 1) / 2 + j)) (n - k + g) (by omega) (by omega)
      have e2 := ha (n - k - g - 1) (n - k - g - 1 + 2 * j) (by omega) (by omega)
      change a (n - k + ((g + 1) / 2 + j)) + a (n - k - g - 1) ≤
        a (n - k - g - 1 + 2 * j) + a (n - k + g)
      omega)
  have rE := mid (fun i => a i) (fun i => a (n - k + i)) g (k - 2 * g)
    (a (n - k + g)) (a (n - k - g - 1))
    (fun i hi => ha _ _ (by omega) (by omega))
    (fun j hj => by
      have e1 := ha (g + j) (n - k - g - 1) (by omega) (by omega)
      have e2 := ha (n - k + g) (n - k + (g + j)) (by omega) (by omega)
      change a (g + j) + a (n - k + g) ≤ a (n - k + (g + j)) + a (n - k - g - 1)
      omega)
  rw [show g + (k - 2 * g) + g = k by omega] at rE
  obtain ⟨d, hd⟩ := 𝓧 hlohi
  rw [hd] at rA rC rE
  have hc : 2 * ((g - g / 2) + (g + 1 - (g + 1) / 2)) ≤ k - 2 * g := by omega
  have hc2 := 𝒦 d hc
  nlinarith [rA, rC, rE, hc2]

theorem core {n k g : ℕ} {b : ℕ → ℕ} {S : Finset ℕ} (hn : 20 ≤ n) (hk : k = n / 2)
    (hb : ∀ i, i + 1 < n → b i < b (i + 1)) (hg : b (n - 1) = b 0 + (n - 1) + g)
    (h10 : 10 * g ≤ n)
    (hS : ∀ I : Finset ℕ, I ⊆ range n → I.card = k → ∑ i ∈ I, b i ∈ S) :
    2 * ((∑ i ∈ 𝒩 (n - k) n, b i - ∑ i ∈ range k, b i + 1) - S.card) ≤
      (∑ i ∈ 𝒩 (n - k) n, b i - ∑ i ∈ range k, b i) - k * (n - k) + g := by
  have h1 : g + 1 ≤ k := by omega
  have h2 : k + g + 1 ≤ n := by omega
  have hbi : ∀ i, i < n → i ≤ b i := fun i hi => by
    have := b_grow hb 0 i (𝒼 _) hi
    omega
  have ha : ∀ i j, i ≤ j → j < n → b i - i ≤ b j - j := fun i j hij hj => by
    have := b_grow hb i j hij hj
    have := hbi i (by omega)
    omega
  have hsplit : ∀ I : Finset ℕ, I ⊆ range n →
      ∑ i ∈ I, b i = ∑ i ∈ I, (b i - i) + ∑ i ∈ I, i := by
    intro I hI
    rw [← 𝒰]
    refine 𝓑 rfl fun i hi => ?_
    have := hbi i (𝒜.mp (hI hi))
    omega
  have hPsub : pset k g ⊆ range n := pset_sub h1 h2
  have hPcard := pset_card h1
  have hQsub : qset n k g ⊆ range n := qset_sub h1 h2
  have hQcard : (qset n k g).card = k := qset_card h1 h2
  have hA := (down_chain hb hS _ (pset k g) hPsub hPcard rfl).2
  have hB := phaseB hb (by omega) (by omega) hg hS _ (pset k g) hPsub hPcard
    (pset_dset h1 h2) rfl
  have hC := (up_chain hb (by omega) hS _ (qset n k g) hQsub hQcard rfl).2
  have hSc : (S.filter (· ≤ ∑ i ∈ qset n k g, b i)).card +
      (S.filter (∑ i ∈ qset n k g, b i < ·)).card = S.card := by
    have := 𝔏 (s := S) (fun x => x ≤ ∑ i ∈ qset n k g, b i)
    have he : S.filter (fun x => ¬ x ≤ ∑ i ∈ qset n k g, b i) =
        S.filter (∑ i ∈ qset n k g, b i < ·) := 𝖂 fun x _ => not_le
    rw [he] at this
    exact this
  
  have sP := hsplit _ hPsub
  have sQ := hsplit _ hQsub
  have sbot := hsplit (range k) (fun x hx => 𝒜.mpr
    (by have := 𝒜.mp hx; omega))
  have stop := hsplit (𝒩 (n - k) n) (fun x hx => 𝒜.mpr
    (𝒷.mp hx).2)
  have itop : ∑ i ∈ 𝒩 (n - k) n, i = ∑ i ∈ range k, i + k * (n - k) := by
    rw [𝓓, show n - (n - k) = k by omega, 𝒰, 𝒸, 𝒯, smul_eq_mul]
    omega
  
  have aP := pset_sum k g (fun i => b i - i)
  have abot := 𝓀 (fun i => b i - i) (k - g) g
  rw [show k - g + g = k by omega] at abot
  have aQ := qset_sum n k g h1 h2 (fun i => b i - i)
  have hrefl := 𝓲 (fun j => b (n - k - g - 1 + 2 * j) - (n - k - g - 1 + 2 * j))
    (g + 1)
  have hrefl2 : ∑ j ∈ range (g + 1),
      (b (n - k - g - 1 + 2 * (g + 1 - 1 - j)) - (n - k - g - 1 + 2 * (g + 1 - 1 - j))) =
      ∑ i ∈ range (g + 1), (b ((n + g - 1 - k) - 2 * i) - ((n + g - 1 - k) - 2 * i)) := by
    refine 𝓑 rfl fun j hj => ?_
    have := 𝒜.mp hj
    rw [show n - k - g - 1 + 2 * (g + 1 - 1 - j) = (n + g - 1 - k) - 2 * j by omega]
  have atop1 := 𝔡 (fun i => b i - i)
    (show n - k ≤ n + g + 1 - k by omega) (show n + g + 1 - k ≤ n by omega)
  have atop2 := 𝓓 (fun i => b i - i) (n - k) (n + g + 1 - k)
  rw [show n + g + 1 - k - (n - k) = g + 1 by omega] at atop2
  have atop3 := 𝓓 (fun i => b i - i) (n - k) n
  rw [show n - (n - k) = k by omega] at atop3
  have hfin := final_ineq (fun i => b i - i) n k g ha hn hk h10
  simp only at aP abot aQ hrefl atop1 atop2 atop3 hfin
  have eQ : ∑ i ∈ qset n k g, (b i - i) =
      ∑ j ∈ range (g + 1), (b (n - k - g - 1 + 2 * j) - (n - k - g - 1 + 2 * j)) +
        ∑ i ∈ 𝒩 (n + g + 1 - k) n, (b i - i) := by
    rw [aQ, ← hrefl2, hrefl]
  have etop : ∑ i ∈ 𝒩 (n - k) n, (b i - i) =
      ∑ j ∈ range (g + 1), (b (n - k + j) - (n - k + j)) +
        ∑ i ∈ 𝒩 (n + g + 1 - k) n, (b i - i) := by
    rw [← atop1, atop2]
  have key : ∑ i ∈ 𝒩 (n - k) n, (b i - i) + 2 * ∑ i ∈ pset k g, (b i - i) ≤
      2 * ∑ i ∈ qset n k g, (b i - i) + ∑ i ∈ range k, (b i - i) := by
    have e3 := etop
    rw [atop3] at e3
    rw [eQ, aP, abot, etop]
    omega
  have e1 : ∑ i ∈ pset k g, i + 1 + ∑ i ∈ qset n k g, b i + ∑ i ∈ 𝒩 (n - k) n, i ≤
      S.card + ∑ i ∈ pset k g, b i + ∑ i ∈ range k, i + ∑ i ∈ qset n k g, i := by
    rw [← hSc]
    change (S.filter (· ≤ ∑ i ∈ pset k g, b i)).card + (∑ i ∈ qset n k g, b i) ≤
      (S.filter (· ≤ ∑ i ∈ qset n k g, b i)).card + (∑ i ∈ pset k g, b i) at hB
    omega
  have hSpos : 1 ≤ S.card := 𝒽.mpr ⟨_, hS _ hPsub hPcard⟩
  clear hA hB hC hSc aP abot aQ hrefl hrefl2 atop1 atop2 atop3 hfin eQ etop
  generalize ∑ i ∈ pset k g, i = iP at *
  generalize ∑ i ∈ qset n k g, i = iQ at *
  generalize ∑ i ∈ range k, i = ibot at *
  generalize ∑ i ∈ 𝒩 (n - k) n, i = itp at *
  generalize ∑ i ∈ pset k g, b i = sP' at *
  generalize ∑ i ∈ qset n k g, b i = sQ' at *
  generalize ∑ i ∈ range k, b i = sbot' at *
  generalize ∑ i ∈ 𝒩 (n - k) n, b i = stop' at *
  generalize ∑ i ∈ pset k g, (b i - i) = aP' at *
  generalize ∑ i ∈ qset n k g, (b i - i) = aQ' at *
  generalize ∑ i ∈ range k, (b i - i) = abot' at *
  generalize ∑ i ∈ 𝒩 (n - k) n, (b i - i) = atop' at *
  generalize k * (n - k) = K at *
  omega

end OMA.P_Erdos875_DF_R1_H3

theorem _root_.OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H3 : OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1.H3 := by
  intro B hB h20 L M hLM hL hM h10
  have hpos : 0 < B.card := by omega
  
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ → ℕ, ∀ i (h : i < B.card), b i = B.orderEmbOfFin rfl ⟨i, h⟩ :=
    ⟨fun i => if h : i < B.card then (B.orderEmbOfFin rfl ⟨i, h⟩ : ℕ) else 0,
      fun i h => by simp [h]⟩
  have hb : ∀ i, i + 1 < B.card → b i < b (i + 1) := by
    intro i hi
    rw [hbdef i (by omega), hbdef (i + 1) hi]
    exact (B.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (𝔝 i))
  have hmono : ∀ i j, i < j → j < B.card → b i < b j := by
    intro i j hij hj
    have := OMA.P_Erdos875_DF_R1_H3.b_grow hb i j hij.le hj
    omega
  have hinj : ∀ x ∈ 𝒞 B.card, ∀ y ∈ 𝒞 B.card, b x = b y → x = y := by
    intro x hx y hy hxy
    have hx' := 𝒜.mp hx
    have hy' := 𝒜.mp hy
    rcases 𝔄 x y with h | h | h
    · have := hmono x y h hy'; omega
    · exact h
    · have := hmono y x h hx'; omega
  have hmemB : ∀ i, i < B.card → b i ∈ B := by
    intro i hi
    rw [hbdef i hi]
    exact 𝔁 B rfl ⟨i, hi⟩
  have hsurj : ∀ x ∈ B, ∃ i, i < B.card ∧ b i = x := by
    intro x hx
    have hr : x ∈ 𝕆 (B.orderEmbOfFin rfl) := by
      rw [𝓽]
      exact hx
    obtain ⟨⟨i, hi⟩, rfl⟩ := hr
    exact ⟨i, hi, hbdef i hi⟩
  have hb0 : b 0 = B.min' hB := by
    rw [hbdef 0 hpos]
    exact 𝕳 rfl hpos
  have hbn : b (B.card - 1) = B.max' hB := by
    rw [hbdef (B.card - 1) (by omega)]
    exact 𝕴 rfl hpos
  
  have hS : ∀ I : Finset ℕ, I ⊆ 𝒞 B.card → I.card = B.card / 2 →
      ∑ i ∈ I, b i ∈ (B.powersetCard (B.card / 2)).image (fun T => ∑ x ∈ T, x) := by
    intro I hI hk
    have hinjI : ∀ x ∈ I, ∀ y ∈ I, b x = b y → x = y :=
      fun x hx y hy hxy => hinj x (hI hx) y (hI hy) hxy
    refine 𝒝.mpr ⟨I.image b, 𝒨.mpr ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := 𝒝.mp hx
      exact hmemB i (𝒜.mp (hI hi))
    · rw [𝒲 (fun x hx y hy hxy => hinjI x hx y hy hxy), hk]
    · exact 𝓍 hinjI
  have hT : ∀ T ∈ B.powersetCard (B.card / 2), ∃ I : Finset ℕ, I ⊆ 𝒞 B.card ∧
      I.card = B.card / 2 ∧ ∑ i ∈ I, b i = ∑ x ∈ T, x := by
    intro T hT
    obtain ⟨hTB, hTc⟩ := 𝒨.mp hT
    have hI : (𝒞 B.card).filter (fun i => b i ∈ T) ⊆ 𝒞 B.card := 𝓌 _ _
    have hinjI : ∀ x ∈ (𝒞 B.card).filter (fun i => b i ∈ T),
        ∀ y ∈ (𝒞 B.card).filter (fun i => b i ∈ T), b x = b y → x = y :=
      fun x hx y hy hxy => hinj x (hI hx) y (hI hy) hxy
    have himg : ((𝒞 B.card).filter (fun i => b i ∈ T)).image b = T := by
      ext x
      constructor
      · intro hx
        obtain ⟨i, hi, rfl⟩ := 𝒝.mp hx
        exact (𝒡.mp hi).2
      · intro hx
        obtain ⟨i, hi, rfl⟩ := hsurj x (hTB hx)
        exact 𝒝.mpr ⟨i, 𝒡.mpr ⟨𝒜.mpr hi, hx⟩, rfl⟩
    refine ⟨_, hI, ?_, ?_⟩
    · have hc := 𝒲 (s := (𝒞 B.card).filter (fun i => b i ∈ T))
        (f := b) (fun x hx y hy hxy => hinjI x hx y hy hxy)
      rw [himg] at hc
      omega
    · have hs := 𝓍 (f := fun x : ℕ => x) hinjI
      rw [himg] at hs
      exact hs.symm
  have hkn : B.card / 2 ≤ B.card := 𝕊 _ _
  
  have hLeq : L = ∑ i ∈ 𝒞 (B.card / 2), b i := by
    apply le_antisymm
    · have hsub : 𝒞 (B.card / 2) ⊆ 𝒞 B.card := fun x hx =>
        𝒜.mpr (by have := 𝒜.mp hx; omega)
      obtain ⟨T, hT1, hT2⟩ := 𝒝.mp (hS _ hsub (𝒯 _))
      rw [← hT2]
      exact (hLM T hT1).1
    · obtain ⟨T, hT1, hT2⟩ := hL
      obtain ⟨I, hI1, hI2, hI3⟩ := hT T hT1
      rw [← hT2, ← hI3]
      exact (OMA.P_Erdos875_DF_R1_H3.down_chain hb hS _ I hI1 hI2 rfl).1
  have hMeq : M = ∑ i ∈ 𝒩 (B.card - B.card / 2) B.card, b i := by
    apply le_antisymm
    · obtain ⟨T, hT1, hT2⟩ := hM
      obtain ⟨I, hI1, hI2, hI3⟩ := hT T hT1
      rw [← hT2, ← hI3]
      exact (OMA.P_Erdos875_DF_R1_H3.up_chain hb hkn hS _ I hI1 hI2 rfl).1
    · have hsub : 𝒩 (B.card - B.card / 2) B.card ⊆ 𝒞 B.card := fun x hx =>
        𝒜.mpr (𝒷.mp hx).2
      have hc : (𝒩 (B.card - B.card / 2) B.card).card = B.card / 2 := by
        rw [𝓪]; omega
      obtain ⟨T, hT1, hT2⟩ := 𝒝.mp (hS _ hsub hc)
      rw [← hT2]
      exact (hLM T hT1).2
  have hgrow := OMA.P_Erdos875_DF_R1_H3.b_grow hb 0 (B.card - 1) (𝒼 _) (by omega)
  have hcore := OMA.P_Erdos875_DF_R1_H3.core (n := B.card) (k := B.card / 2)
    (g := b (B.card - 1) - b 0 - (B.card - 1)) (b := b) h20 rfl hb (by omega)
    (by rw [hb0, hbn]; exact h10) hS
  rw [hLeq, hMeq, ← hb0, ← hbn]
  exact hcore
end
end CatalogProof_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H3
end

theorem OMA.solution : type_of% @Erdos875.erdos_875.variants.deshouillers_freiman :=
  OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1.main OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H1 OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H2 OMA.closed_R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H3