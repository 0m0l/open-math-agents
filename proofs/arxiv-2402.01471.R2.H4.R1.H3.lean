import OMAReductions.R_arxiv_2402_01471_R2_H4_R1
import Mathlib
open Bool renaming and_eq_true → 𝓐,and_self → 𝔣
open Finset renaming mem_image → 𝒜,range → 𝒡,mem_range → 𝒢,mem_of_mem_erase → 𝒣,mem_erase → 𝒤,ne_of_mem_erase → 𝒦,mem_insert → 𝒧,card_union_of_disjoint → 𝒪,mem_singleton → 𝒬,card_image_of_injective → 𝒭,card_insert_of_notMem → 𝒯,Ico → 𝒰,mem_union → 𝒱,mem_filter → 𝒲,mem_Ico → 𝒴,disjoint_left → 𝒵,gcd_dvd → 𝒷,card_erase_of_mem → 𝒸,mem_sdiff → 𝒹,card_range → 𝒼,card_le_card → 𝒽,mem_union_right → 𝓁,card_image_of_injOn → 𝓇,mem_insert_of_mem → 𝓊,mem_product → 𝓋,image_image → 𝓌,dvd_gcd_iff → 𝓍,mem_union_left → 𝓏,Icc → 𝓑,card_pair → 𝓔,card_singleton → 𝓘,mem_Icc → 𝓛,notMem_erase → 𝓜,insert_erase → 𝓠,image_id' → 𝓣,eq_of_subset_of_card_le → 𝓥,card_pos → 𝓧,union_subset → 𝓳,image_insert → 𝓴,min'_mem → 𝓺,max'_mem → 𝓻,min'_le → 𝓾,le_max' → 𝓿,union_sdiff_self_eq_union → 𝔊,union_eq_left → 𝔋,union_assoc → 𝔌,subset_union_right → 𝔍,subset_union_left → 𝔎,subset_insert → 𝔏,mem_insert_self → 𝔐,image_union → 𝔑,image_congr → 𝔒,disjoint_union_left → 𝔓,disjoint_singleton_right → 𝔔,card_le_card_of_injOn → 𝔕
open Function renaming comp_def → 𝓡,Injective → 𝔉
open List renaming forall_mem_cons → 𝒝,range → 𝒞,zipWith → 𝒠,not_mem_nil → 𝒨,mem_cons → 𝒩,mem_map → 𝒳,mem_flatMap → 𝒶,all_eq_true → 𝒻,mem_filter → 𝒾,map → 𝒿,mem_append_left → 𝓀,mem_toFinset → 𝓄,mem_range → 𝓅,mem_cons_of_mem → 𝓈,mem_eraseDups → 𝓒,getElem!_cons_zero → 𝓖,getElem!_cons_succ → 𝓗,mem_range' → 𝓙,mem_append → 𝓚,tail_range → 𝓫,toFinset_card_of_nodup → 𝓬,map_tail → 𝓭,mem_append_right → 𝓲,getElem_of_mem → 𝓷,pairwise_cons → 𝓸,card_toFinset → 𝓹,any_eq_true → 𝓽,range' → 𝔖,pairwise_singleton → 𝔗,mem_reverse → 𝔘,mem_of_mem_tail → 𝔙,mem_iff_getElem → 𝔚,map_congr_left → 𝔛,length_map → 𝔜,length_cons → 𝔝,isChain_iff_pairwise → 𝔞,drop_eq_getElem_cons → 𝔟,contains_iff → 𝔡
open List.range renaming loop → 𝒺
open Nat renaming mod_eq_of_lt → 𝒥,add_mod → 𝓂,sub_sub_self → 𝓃,eq_one_of_dvd_one → 𝓆,mod_self → 𝓉,zero_add → 𝓎,eq_of_mul_eq_mul_right → 𝓓,mod_eq_sub_mod → 𝓢,zero_mod → 𝓦,le_induction → 𝓨,dvd_sub → 𝓩,dvd_gcd → 𝓪,strong_induction_on → 𝓮,sub_self → 𝓯,mul_zero → 𝓰,le_of_lt → 𝓱,mul_mod → 𝓵,dvd_add → 𝓶,add_sub_of_le → 𝓼,dvd_antisymm → 𝔀,fib_add_two → 𝔁,ne_of_lt → 𝔂,card_Icc → 𝔃,add_zero → 𝔄,add_comm → 𝔅,add_mul → 𝔈


/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-!
# Reduction arxiv-2402.01471.R2.H4.R1.H3.R1

Credit: @gityosnax

Step H3 of arxiv-2402.01471.R2.H4.R1: the case `l ≥ 2k - 2`, `a_{k-2} ≥ 2k - 4` of the Freiman-Lev conjecture for
`k = 12, 13`, given the bounds of the other three regimes and this case for `8 ≤ k ≤ 11`. Proved here: the residual
analysis of a least counterexample (peeling, reflection, generation from both ends, the seed and endpoint
conditions), which leaves a set described by its increasing enumeration `a` and that of its reflection. The two
steps are the finite reconstruction certificates for that residual class:

* H1: `k = 12`, at least 29 restricted sums;
* H2: `k = 13`, at least 32 restricted sums.

Written proof: Lemmas 18-27 and Proposition 28 of the accompanying notes.
-/

namespace OMA.R_arxiv_2402_01471_R2_H4_R1_H3_R1

/-- The residual class at `k = 12`: an increasing `a` with `a 0 = 0` and diameter at least 22, generated from both
ends, with the seed and endpoint conditions in both orientations, has at least 29 restricted sums. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ), 2*12-2 ≤ a (12-1) →
  (∀ (b : ℕ → ℕ), (b = a ∨ b = (fun i => a (12-1)-a (12-1-i))) →
    b 0=0 ∧ (∀ i j, i<j → j<12 → b i<b j) ∧
    (∀ s, 3 ≤ s → s<12 → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ b s=b p+b q) ∧
    Nat.gcd (b 1) (b 2)=1 ∧ b 3=b 1+b 2 ∧
    (b 4=2*b 1+b 2 ∨ b 4=b 1+2*b 2) ∧
    (b 4=b 1+2*b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → b (12-1)-b 2 ≤ 2*12-10) ∧
    (b 4=2*b 1+b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → (b 1 ≠ 1 ∨ b 2 ≠ 3) →
      (b 1=2 ∧ b 2=3 ∧ b 5=8 ∧ b 6=9) ∨
      b (12-1)-b 2 ≤ 2*12-10 ∨ b (12-1)-b 1-b 2 ≤ 2*12-12) ∧
    b (12-1) ≤ 233 ∧
    ((b 1,b 2) ≠ (1,2) → (b 1,b 2) ≠ (1,3) → (b 1,b 2) ≠ (2,3) → b (12-1) ≤ 60)) →
  3*12-7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset ((𝒡 12).image a)).card

/-- The residual class at `k = 13`: an increasing `a` with `a 0 = 0` and diameter at least 24, generated from both
ends, with the seed and endpoint conditions in both orientations, has at least 32 restricted sums. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ), 2*13-2 ≤ a (13-1) →
  (∀ (b : ℕ → ℕ), (b = a ∨ b = (fun i => a (13-1)-a (13-1-i))) →
    b 0=0 ∧ (∀ i j, i<j → j<13 → b i<b j) ∧
    (∀ s, 3 ≤ s → s<13 → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ b s=b p+b q) ∧
    Nat.gcd (b 1) (b 2)=1 ∧ b 3=b 1+b 2 ∧
    (b 4=2*b 1+b 2 ∨ b 4=b 1+2*b 2) ∧
    (b 4=b 1+2*b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → b (13-1)-b 2 ≤ 2*13-10) ∧
    (b 4=2*b 1+b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → (b 1 ≠ 1 ∨ b 2 ≠ 3) →
      (b 1=2 ∧ b 2=3 ∧ b 5=8 ∧ b 6=9) ∨
      b (13-1)-b 2 ≤ 2*13-10 ∨ b (13-1)-b 1-b 2 ≤ 2*13-12) ∧
    b (13-1) ≤ 377 ∧
    ((b 1,b 2) ≠ (1,2) → (b 1,b 2) ≠ (1,3) → (b 1,b 2) ≠ (2,3) → b (13-1) ≤ 70)) →
  3*13-7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset ((𝒡 13).image a)).card

/-! ## The residual analysis and the bridges -/

namespace AssemblyPart

namespace H4Basic

open OMA.S_arxiv_2402_01471
open OMA.R_arxiv_2402_01471_R2

private lemma mem_restricted {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = s := by
  simp only [restrictedSumset, 𝒜, 𝒲,
    Prod.exists]
  aesop

private lemma mem_restricted_lt {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a < b ∧ a + b = s := by
  rw [mem_restricted]
  constructor
  · rintro ⟨a, ha, b, hb, hn, he⟩
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨a, ha, b, hb, h, he⟩
    · exact ⟨b, hb, a, ha, h, by omega⟩
  · rintro ⟨a, ha, b, hb, hn, he⟩
    exact ⟨a, ha, b, hb, hn.ne, he⟩

private lemma restricted_mono {A B : Finset ℕ} (h : A ⊆ B) :
    restrictedSumset A ⊆ restrictedSumset B := by
  intro s hs
  obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hs
  exact add_mem_restrictedSumset (h ha) (h hb) hn

-- Increasing-pair list implementation, with duplicate sums removed by toFinset.
private lemma restricted_translate (A : Finset ℕ) (t : ℕ) :
    restrictedSumset (A.image (fun a => t + a)) =
      (restrictedSumset A).image (fun s => 2 * t + s) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a, ha, b, hb, hn, he⟩ := mem_restricted.mp hs
    obtain ⟨x, hx, rfl⟩ := 𝒜.mp ha
    obtain ⟨y, hy, rfl⟩ := 𝒜.mp hb
    exact 𝒜.mpr
      ⟨x + y, add_mem_restrictedSumset hx hy (by omega), by omega⟩
  · intro hs
    obtain ⟨v, hv, rfl⟩ := 𝒜.mp hs
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hv
    exact mem_restricted.mpr ⟨t + a, 𝒜.mpr ⟨a, ha, rfl⟩,
      t + b, 𝒜.mpr ⟨b, hb, rfl⟩, by omega, by omega⟩

private lemma translate_card (A : Finset ℕ) (t : ℕ) :
    (restrictedSumset (A.image (fun a => t + a))).card = (restrictedSumset A).card := by
  rw [restricted_translate, 𝒭 _ (add_right_injective _)]

private lemma normalize_inverse (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (A.image (fun a => a - t)).image (fun a => t + a) = A := by
  ext a
  simp only [𝒜]
  constructor
  · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩
    simpa [𝓼 (ht c hc)] using hc
  · intro ha
    exact ⟨a - t, ⟨a, ha, rfl⟩, by have := ht a ha; omega⟩

private lemma normalize_card (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (A.image (fun a => a - t)).card = A.card := by
  apply 𝓇
  intro a ha b hb he
  dsimp at he
  have := ht a ha
  have := ht b hb
  omega

private lemma normalize_sum_card (A : Finset ℕ) (t : ℕ) (ht : ∀ a ∈ A, t ≤ a) :
    (restrictedSumset (A.image (fun a => a - t))).card = (restrictedSumset A).card := by
  have h := translate_card (A.image (fun a => a - t)) t
  rw [normalize_inverse A t ht] at h
  exact h.symm

private lemma reflect_card (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (A.image (fun a => l - a)).card = A.card := by
  apply 𝓇
  intro a ha b hb he
  dsimp at he
  have := hA a ha
  have := hA b hb
  omega

private lemma restricted_reflect (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    restrictedSumset (A.image (fun a => l - a)) =
      (restrictedSumset A).image (fun s => 2 * l - s) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a, ha, b, hb, hn, he⟩ := mem_restricted.mp hs
    obtain ⟨x, hx, rfl⟩ := 𝒜.mp ha
    obtain ⟨y, hy, rfl⟩ := 𝒜.mp hb
    have hxL := hA x hx
    have hyL := hA y hy
    exact 𝒜.mpr ⟨x+y, add_mem_restrictedSumset hx hy (by omega), by omega⟩
  · intro hs
    obtain ⟨v, hv, rfl⟩ := 𝒜.mp hs
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hv
    have haL := hA a ha
    have hbL := hA b hb
    exact mem_restricted.mpr ⟨l-a, 𝒜.mpr ⟨a,ha,rfl⟩,
      l-b, 𝒜.mpr ⟨b,hb,rfl⟩, by omega, by omega⟩

private lemma reflect_sum_card (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    (restrictedSumset (A.image (fun a => l - a))).card = (restrictedSumset A).card := by
  rw [restricted_reflect A l hA]
  apply reflect_card
  intro s hs
  obtain ⟨a,ha,b,hb,_,rfl⟩ := mem_restricted.mp hs
  have := hA a ha
  have := hA b hb
  omega

private lemma reflect_gcd (A : Finset ℕ) (l : ℕ) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hA : ∀ a ∈ A, a ≤ l) :
    (A.image (fun a => l-a)).gcd id = A.gcd id := by
  apply 𝔀
  · apply 𝓍.mpr
    intro a ha
    have hlR : l ∈ A.image (fun a => l-a) := 𝒜.mpr ⟨0,h0,by omega⟩
    have haR : l-a ∈ A.image (fun a => l-a) := 𝒜.mpr ⟨a,ha,rfl⟩
    have hdl := 𝒷 hlR (f := id)
    have hda := 𝒷 haR (f := id)
    have hh := 𝓩 hdl hda
    simpa only [id_eq, 𝓃 (hA a ha)] using hh
  · apply 𝓍.mpr
    intro a ha
    obtain ⟨b,hb,rfl⟩ := 𝒜.mp ha
    exact 𝓩 (𝒷 hl (f := id)) (𝒷 hb (f := id))

-- Lemma 2.
private lemma restricted_insert (A : Finset ℕ) (t : ℕ) (ht : t ∉ A) :
    restrictedSumset (insert t A) = restrictedSumset A ∪ A.image (fun a => t+a) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a,ha,b,hb,hn,rfl⟩ := mem_restricted.mp hs
    rcases 𝒧.mp ha with hat | haA
    · subst a
      have hbA := (𝒧.mp hb).resolve_left hn.symm
      exact 𝓁 _ (𝒜.mpr ⟨b,hbA,rfl⟩)
    · rcases 𝒧.mp hb with hbt | hbA
      · subst b
        exact 𝓁 _ (𝒜.mpr ⟨a,haA,by omega⟩)
      · exact 𝓏 _ (add_mem_restrictedSumset haA hbA hn)
  · intro hs
    rcases 𝒱.mp hs with hs | hs
    · exact restricted_mono (𝔏 _ _) hs
    · obtain ⟨a,ha,rfl⟩ := 𝒜.mp hs
      exact add_mem_restrictedSumset (𝔐 _ _) (𝓊 ha)
        (fun he => ht (he ▸ ha))

private lemma endpoint_union (A : Finset ℕ) (t : ℕ) (ht : t ∈ A) :
    restrictedSumset A = restrictedSumset (A.erase t) ∪
      ((A.erase t).image (fun a => t+a) \ restrictedSumset (A.erase t)) := by
  have he := restricted_insert (A.erase t) t (𝓜 _ _)
  rw [𝓠 ht] at he
  rw [he]
  exact 𝔊.symm

private lemma endpoint_count (A : Finset ℕ) (t : ℕ) (ht : t ∈ A) :
    (restrictedSumset A).card = (restrictedSumset (A.erase t)).card +
      ((A.erase t).image (fun a => t+a) \ restrictedSumset (A.erase t)).card := by
  rw [endpoint_union A t ht, 𝒪]
  exact 𝒵.mpr (fun s hs ht => (𝒹.mp ht).2 hs)

private lemma left_count (A : Finset ℕ) (h0 : 0 ∈ A) :
    (restrictedSumset A).card = (restrictedSumset (A.erase 0)).card +
      (A.erase 0 \ restrictedSumset (A.erase 0)).card := by
  simpa only [𝓎, 𝓣] using endpoint_count A 0 h0

private lemma normalized_left_count (A : Finset ℕ) (x : ℕ) (h0 : 0 ∈ A)
    (hx : ∀ a ∈ A.erase 0, x ≤ a) :
    (restrictedSumset A).card =
      (restrictedSumset ((A.erase 0).image (fun a => a-x))).card +
      (A.erase 0 \ restrictedSumset (A.erase 0)).card := by
  rw [normalize_sum_card _ _ hx]
  exact left_count A h0

private lemma pair_lower (P : Finset ℕ) (x y : ℕ) (hmin : ∀ a ∈ P, x ≤ a)
    (hnext : ∀ a ∈ P, a ≠ x → y ≤ a) {s : ℕ} (hs : s ∈ restrictedSumset P) :
    x+y ≤ s := by
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_restricted_lt.mp hs
  have hxa := hmin a ha
  have hxb := hmin b hb
  have hyb := hnext b hb (by omega)
  omega

private lemma two_left_exposed (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hx0 : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    ({x,y} : Finset ℕ) ⊆ A.erase 0 \ restrictedSumset (A.erase 0) := by
  intro s hs
  simp only [𝒧, 𝒬] at hs
  rcases hs with hs | hs <;> subst s
  · refine 𝒹.mpr ⟨𝒤.mpr ⟨by omega,hx⟩, ?_⟩
    intro hh
    have := pair_lower _ x y hmin hnext hh
    omega
  · refine 𝒹.mpr ⟨𝒤.mpr ⟨by omega,hy⟩, ?_⟩
    intro hh
    have := pair_lower _ x y hmin hnext hh
    omega

private lemma left_exposure_ge_two (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hx0 : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    2 ≤ (A.erase 0 \ restrictedSumset (A.erase 0)).card := by
  have hh := 𝒽 (two_left_exposed A x y hx hy hx0 hxy hmin hnext)
  simpa [𝓔 hxy.ne] using hh

private lemma left_generated_iff (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hx0 : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    (A.erase 0 \ restrictedSumset (A.erase 0)).card = 2 ↔
      ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0) := by
  have hsub := two_left_exposed A x y hx hy hx0 hxy hmin hnext
  have hp : ({x,y} : Finset ℕ).card = 2 := 𝓔 hxy.ne
  constructor
  · intro hc a ha ha0 hax hay
    have he : ({x,y} : Finset ℕ) = A.erase 0 \ restrictedSumset (A.erase 0) := 𝓥 hsub (by omega)
    by_contra hh
    have hm : a ∈ ({x,y} : Finset ℕ) := he ▸ 𝒹.mpr
      ⟨𝒤.mpr ⟨ha0,ha⟩,hh⟩
    simp only [𝒧, 𝒬] at hm
    tauto
  · intro hg
    have hrev : A.erase 0 \ restrictedSumset (A.erase 0) ⊆ ({x,y} : Finset ℕ) := by
      intro a ha
      obtain ⟨haP,hn⟩ := 𝒹.mp ha
      by_cases hax : a = x
      · simp [hax]
      by_cases hay : a = y
      · simp [hay]
      exact False.elim (hn (hg a (𝒣 haP)
        (𝒦 haP) hax hay))
    rw [Finset.Subset.antisymm hrev hsub, hp]

private lemma reflect_erase (A : Finset ℕ) (l t : ℕ) (hA : ∀ a ∈ A, a ≤ l) (ht : t ≤ l) :
    (A.image (fun a => l-a)).erase (l-t) = (A.erase t).image (fun a => l-a) := by
  ext s
  simp only [𝒤, 𝒜]
  constructor
  · rintro ⟨hne,a,ha,rfl⟩
    exact ⟨a,⟨by intro hh; subst a; exact hne rfl,ha⟩,rfl⟩
  · rintro ⟨a,⟨hne,ha⟩,rfl⟩
    refine ⟨?_,a,ha,rfl⟩
    have := hA a ha
    omega

private lemma reflection_exposure (A : Finset ℕ) (l : ℕ) (hl : l ∈ A)
    (hA : ∀ a ∈ A, a ≤ l) :
    ((A.image (fun a => l-a)).erase 0 \
      restrictedSumset ((A.image (fun a => l-a)).erase 0)).card =
      ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card := by
  have h0R : 0 ∈ A.image (fun a => l-a) := 𝒜.mpr ⟨l,hl,by omega⟩
  have hc := left_count _ h0R
  have hd := endpoint_count A l hl
  have he := reflect_erase A l l hA (by omega)
  simp only [𝓯] at he
  have hcs : (restrictedSumset ((A.image (fun a => l-a)).erase 0)).card =
      (restrictedSumset (A.erase l)).card := by
    rw [he, reflect_sum_card (A.erase l) l (fun a ha => hA a (𝒣 ha))]
  rw [hcs, reflect_sum_card A l hA] at hc
  omega

private lemma left_gcd_bound (A : Finset ℕ) (x : ℕ) (hk : 3 ≤ A.card) (h0 : 0 ∈ A)
    (_hx : x ∈ A.erase 0) (hmin : ∀ a ∈ A.erase 0, x ≤ a) (hg : A.gcd id = 1)
    (hd : 1 < ((A.erase 0).image (fun a => a-x)).gcd id) :
    3*A.card-6 ≤ (restrictedSumset A).card := by
  let P := A.erase 0
  let d := (P.image (fun a => a-x)).gcd id
  have hdx (a : ℕ) (ha : a ∈ P) : d ∣ a-x := 𝒷 (𝒜.mpr ⟨a,ha,rfl⟩) (f := id)
  have hnd : ¬ d ∣ x := by
    intro h
    have hh : d ∣ A.gcd id := 𝓍.mpr (by
      intro a ha
      by_cases ha0 : a = 0
      · simp [ha0]
      · have haP : a ∈ P := 𝒤.mpr ⟨ha0,ha⟩
        have hh := 𝓶 h (hdx a haP)
        have hm := hmin a haP
        simpa only [id_eq, 𝓼 hm] using hh)
    rw [hg] at hh
    have := 𝓆 hh
    change 1 < d at hd
    omega
  have hmod (a : ℕ) (ha : a ∈ P) : a % d = x % d := by
    have he : a = x+(a-x) := by have := hmin a ha; omega
    conv_lhs => rw [he, 𝓂, Nat.mod_eq_zero_of_dvd (hdx a ha)]
    simp
  have hdis : Disjoint (restrictedSumset P) P := by
    apply 𝒵.mpr
    intro s hs hp
    obtain ⟨a,ha,b,hb,_,he⟩ := mem_restricted.mp hs
    have hh : (x+x) % d = x % d := by
      calc
        (x+x)%d = (a+b)%d := by rw [𝓂 x x d, 𝓂 a b d, hmod a ha, hmod b hb]
        _ = x%d := by rw [he]; exact hmod s hp
    have hzero : x % d = 0 := by
      have hxlt : x % d < d := Nat.mod_lt x (by change 1 < d at hd; omega)
      rw [𝓂] at hh
      by_cases hr : d ≤ x%d+x%d
      · rw [𝓢 hr, 𝒥 (by omega)] at hh
        omega
      · rw [𝒥 (by omega)] at hh
        omega
    exact hnd (Nat.dvd_of_mod_eq_zero hzero)
  have hc : P.card = A.card-1 := 𝒸 h0
  have hu : restrictedSumset A = restrictedSumset P ∪ P := by
    have he := restricted_insert P 0 (𝓜 _ _)
    rw [𝓠 h0] at he
    simpa only [𝓎, 𝓣] using he
  have hb := two_mul_card_sub_three_le P (by omega)
  rw [hu, 𝒪 hdis]
  omega

private lemma right_gcd_bound (A : Finset ℕ) (l : ℕ) (hk : 3 ≤ A.card) (hl : l ∈ A)
    (hg : A.gcd id = 1) (hd : 1 < (A.erase l).gcd id) :
    3*A.card-6 ≤ (restrictedSumset A).card := by
  let Q := A.erase l
  let d := Q.gcd id
  have hnd : ¬ d ∣ l := by
    intro h
    have hh : d ∣ A.gcd id := 𝓍.mpr (by
      intro a ha
      by_cases he : a = l
      · simpa [he] using h
      · exact 𝒷 (𝒤.mpr ⟨he,ha⟩) (f := id))
    rw [hg] at hh
    have := 𝓆 hh
    change 1 < d at hd
    omega
  have hdis : Disjoint (restrictedSumset Q) (Q.image (fun a => l+a)) := by
    apply 𝒵.mpr
    intro s hs ht
    obtain ⟨a,ha,b,hb,_,he⟩ := mem_restricted.mp hs
    obtain ⟨c,hc,hce⟩ := 𝒜.mp ht
    have haD : d ∣ a := 𝒷 ha (f := id)
    have hbD : d ∣ b := 𝒷 hb (f := id)
    have hcD : d ∣ c := 𝒷 hc (f := id)
    have hsD : d ∣ l+c := by rw [hce, ← he]; exact 𝓶 haD hbD
    exact hnd (by simpa using 𝓩 hsD hcD)
  have hc : Q.card = A.card-1 := 𝒸 hl
  have hu := restricted_insert Q l (𝓜 _ _)
  rw [𝓠 hl] at hu
  have hb := two_mul_card_sub_three_le Q (by omega)
  rw [hu, 𝒪 hdis, 𝒭 _ (add_right_injective l)]
  omega

-- Lemma 4. The permitted regime dependency is explicit.
private lemma reflection_h3 (hH3 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card)) (A : Finset ℕ) (l x : ℕ)
    (hk : 8 ≤ A.card) (h0 : 0 ∈ A) (hl : l ∈ A)
    (hA : ∀ a ∈ A, a ≤ l) (hg : A.gcd id = 1) (hlarge : 2*A.card ≤ l+2)
    (hmin : ∀ a ∈ A, a ≠ 0 → x ≤ a) (hsmall : l-x+5 ≤ 2*A.card) :
    3*A.card-7 ≤ (restrictedSumset A).card := by
  have hc := reflect_card A l hA
  have h0R : 0 ∈ A.image (fun a => l-a) := 𝒜.mpr ⟨l,hl,by omega⟩
  have hlR : l ∈ A.image (fun a => l-a) := 𝒜.mpr ⟨0,h0,by omega⟩
  have hgR : (A.image (fun a => l-a)).gcd id = 1 := by rw [reflect_gcd A l h0 hl hA,hg]
  have hh := hH3 (A.image (fun a => l-a)) l (by omega) h0R hlR
    (by intro a ha; obtain ⟨b,hb,rfl⟩ := 𝒜.mp ha; omega) hgR (by omega)
    (by
      intro a ha hne
      obtain ⟨b,hb,rfl⟩ := 𝒜.mp ha
      have hb0 : b ≠ 0 := by intro he; subst b; simp at hne
      have := hmin b hb hb0
      omega)
  rw [reflect_sum_card A l hA,hc] at hh
  exact hh

-- Lemma 6. Positivity makes every generating pair strictly earlier.
private lemma generated_pair_earlier (A : Finset ℕ) {s : ℕ}
    (hs : s ∈ restrictedSumset (A.erase 0)) :
    ∃ a ∈ A, ∃ b ∈ A, 0 < a ∧ a < b ∧ b < s ∧ a+b=s := by
  obtain ⟨a,ha,b,hb,hab,he⟩ := mem_restricted_lt.mp hs
  have ha0 := 𝒦 ha
  exact ⟨a,𝒣 ha,b,𝒣 hb,by omega,hab,by omega,he⟩

private lemma generated_coefficients (A : Finset ℕ) (x y : ℕ)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0)) :
    ∀ a ∈ A, ∃ u v : ℕ, a=u*x+v*y := by
  intro a
  induction a using 𝓮 with
  | h a ih =>
    intro ha
    by_cases h0 : a=0
    · exact ⟨0,0,by omega⟩
    by_cases hx : a=x
    · exact ⟨1,0,by omega⟩
    by_cases hy : a=y
    · exact ⟨0,1,by omega⟩
    obtain ⟨b,hb,c,hc,hb0,hbc,hca,he⟩ := generated_pair_earlier A (hgen a ha h0 hx hy)
    obtain ⟨u,v,huv⟩ := ih b (by omega) hb
    obtain ⟨w,z,hwz⟩ := ih c hca hc
    exact ⟨u+w,v+z,by rw [← he,huv,hwz]; ring⟩

private lemma generated_prefix (A : Finset ℕ) (x y t : ℕ)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0)) :
    ∀ a ∈ A.filter (fun a => a ≤ t), a ≠ 0 → a ≠ x → a ≠ y →
      a ∈ restrictedSumset ((A.filter (fun a => a ≤ t)).erase 0) := by
  intro a ha ha0 hax hay
  obtain ⟨haA,hat⟩ := 𝒲.mp ha
  obtain ⟨b,hb,c,hc,hb0,hbc,hca,he⟩ := generated_pair_earlier A (hgen a haA ha0 hax hay)
  exact mem_restricted.mpr ⟨b,𝒤.mpr ⟨by omega,𝒲.mpr ⟨hb,by omega⟩⟩,
    c,𝒤.mpr ⟨by omega,𝒲.mpr ⟨hc,by omega⟩⟩,by omega,he⟩

private lemma generated_gcd (A : Finset ℕ) (x y : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0)) :
    A.gcd id = Nat.gcd x y := by
  apply 𝔀
  · exact 𝓪 (𝒷 hx (f := id)) (𝒷 hy (f := id))
  · apply 𝓍.mpr
    intro a ha
    obtain ⟨u,v,he⟩ := generated_coefficients A x y hgen a ha
    change Nat.gcd x y ∣ a
    rw [he]
    exact 𝓶 (dvd_mul_of_dvd_right (Nat.gcd_dvd_left x y) u)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right x y) v)

private lemma generated_prefix_gcd (A : Finset ℕ) (x y t : ℕ) (hx : x ∈ A) (hy : y ∈ A)
    (hxt : x ≤ t) (hyt : y ≤ t)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0)) :
    (A.filter (fun a => a ≤ t)).gcd id = A.gcd id := by
  rw [generated_gcd A x y hx hy hgen]
  exact generated_gcd _ x y (𝒲.mpr ⟨hx,hxt⟩)
    (𝒲.mpr ⟨hy,hyt⟩) (generated_prefix A x y t hgen)

private lemma generated_deletion_gcd (A : Finset ℕ) (x y : ℕ) (hx : 0 < x) (hxy : x < y)
    (hy : y ∈ A) (hthird : x+y ∈ A) (hseed : Nat.gcd x y = 1) :
    ((A.erase 0).image (fun a => a-x)).gcd id = 1 := by
  apply 𝓆
  let d := ((A.erase 0).image (fun a => a-x)).gcd id
  have hdy : d ∣ y := by
    have hm : x+y-x ∈ (A.erase 0).image (fun a => a-x) :=
      𝒜.mpr ⟨x+y,𝒤.mpr ⟨by omega,hthird⟩,rfl⟩
    simpa using (𝒷 hm (f := id))
  have hdiff : d ∣ y-x := 𝒷
    (𝒜.mpr ⟨y,𝒤.mpr ⟨by omega,hy⟩,rfl⟩) (f := id)
  have hdx : d ∣ x := by
    have hh := 𝓩 hdy hdiff
    simpa [𝓃 (𝓱 hxy)] using hh
  have hh := 𝓪 hdx hdy
  rwa [hseed] at hh

private lemma normalized_reflected_gcd (T : Finset ℕ) (t l : ℕ) (ht : t ∈ T) (hl : l ∈ T)
    (hb : ∀ a ∈ T, t ≤ a ∧ a ≤ l) :
    (T.image (fun a => a-t)).gcd id = (T.image (fun a => l-a)).gcd id := by
  have htl := (hb t ht).2
  have h0 : 0 ∈ T.image (fun a => a-t) := 𝒜.mpr ⟨t,ht,by omega⟩
  have hL : l-t ∈ T.image (fun a => a-t) := 𝒜.mpr ⟨l,hl,rfl⟩
  have hbound : ∀ a ∈ T.image (fun a => a-t), a ≤ l-t := by
    intro a ha
    obtain ⟨b,hbT,rfl⟩ := 𝒜.mp ha
    have := hb b hbT
    omega
  have he : (T.image (fun a => a-t)).image (fun a => l-t-a) = T.image (fun a => l-a) := by
    rw [𝓌]
    apply 𝔒
    intro a ha
    dsimp
    have := hb a ha
    omega
  have hh := reflect_gcd _ (l-t) h0 hL hbound
  rw [he] at hh
  exact hh.symm

private lemma generated_suffix_gcd (A : Finset ℕ) (l t x y : ℕ)
    (h0 : 0 ∈ A) (hl : l ∈ A) (ht : t ∈ A) (hb : ∀ a ∈ A, a ≤ l)
    (hg : A.gcd id = 1)
    (hx : x ∈ A.image (fun a => l-a)) (hy : y ∈ A.image (fun a => l-a))
    (hxt : x ≤ l-t) (hyt : y ≤ l-t)
    (hgen : ∀ a ∈ A.image (fun a => l-a), a ≠ 0 → a ≠ x → a ≠ y →
      a ∈ restrictedSumset ((A.image (fun a => l-a)).erase 0)) :
    ((A.filter (fun a => t ≤ a)).image (fun a => a-t)).gcd id = 1 := by
  have htl := hb t ht
  rw [normalized_reflected_gcd _ t l (𝒲.mpr ⟨ht,by omega⟩)
    (𝒲.mpr ⟨hl,htl⟩) (by
      intro a ha
      obtain ⟨ha,hlo⟩ := 𝒲.mp ha
      exact ⟨hlo,hb a ha⟩)]
  have he : (A.filter (fun a => t ≤ a)).image (fun a => l-a) =
      (A.image (fun a => l-a)).filter (fun a => a ≤ l-t) := by
    ext a
    simp only [𝒜, 𝒲]
    constructor
    · rintro ⟨b,⟨hbA,hbt⟩,rfl⟩
      exact ⟨⟨b,hbA,rfl⟩,by omega⟩
    · rintro ⟨⟨b,hbA,rfl⟩,hbt⟩
      have := hb b hbA
      exact ⟨b,⟨hbA,by omega⟩,rfl⟩
  rw [he, generated_prefix_gcd _ x y (l-t) hx hy hxt hyt hgen,
    reflect_gcd A l h0 hl hb, hg]

-- Lemma 5.
private lemma mixed_sum_card (X Y : Finset ℕ) (hX : X.Nonempty) (hY : Y.Nonempty) :
    X.card+Y.card-1 ≤ ((X.product Y).image (fun p => p.1+p.2)).card := by
  let u := X.max' hX
  let v := Y.min' hY
  have hu : u ∈ X := 𝓻 _ hX
  have hv : v ∈ Y := 𝓺 _ hY
  have hdis : Disjoint (X.image (fun a => a+v)) ((Y.erase v).image (fun b => u+b)) := by
    apply 𝒵.mpr
    intro s hs ht
    obtain ⟨a,ha,rfl⟩ := 𝒜.mp hs
    obtain ⟨b,hb,he⟩ := 𝒜.mp ht
    have hau := 𝓿 _ a ha
    have hvb := 𝓾 _ b (𝒣 hb)
    have hbn := 𝒦 hb
    dsimp [u,v] at he ⊢
    omega
  have hsub : X.image (fun a => a+v) ∪ (Y.erase v).image (fun b => u+b) ⊆
      (X.product Y).image (fun p => p.1+p.2) := by
    intro s hs
    rcases 𝒱.mp hs with hs | hs
    · obtain ⟨a,ha,rfl⟩ := 𝒜.mp hs
      exact 𝒜.mpr ⟨(a,v),𝓋.mpr ⟨ha,hv⟩,rfl⟩
    · obtain ⟨b,hb,rfl⟩ := 𝒜.mp hs
      exact 𝒜.mpr ⟨(u,b),𝓋.mpr ⟨hu,𝒣 hb⟩,rfl⟩
  have hh := 𝒽 hsub
  rw [𝒪 hdis, 𝒭 _ (add_left_injective v), 𝒭 _ (add_right_injective u), 𝒸 hv] at hh
  have := 𝓧.mpr hY
  omega

private lemma separated_groups (X Y : Finset ℕ) (u v l : ℕ)
    (hX : 2 ≤ X.card) (hY : 2 ≤ Y.card)
    (hbX : ∀ a ∈ X, a ≤ u) (hbY : ∀ b ∈ Y, v ≤ b ∧ b ≤ l)
    (hgap : 2*u < v) (hgap' : u+l < 2*v) :
    3*(X ∪ Y).card-7 ≤ (restrictedSumset (X ∪ Y)).card := by
  let M := (X.product Y).image (fun p => p.1+p.2)
  have hXY : Disjoint X Y := by
    apply 𝒵.mpr
    intro a ha hb
    have := hbX a ha
    have := hbY a hb
    omega
  have hM (s : ℕ) (hs : s ∈ M) : v ≤ s ∧ s ≤ u+l := by
    obtain ⟨⟨a,b⟩,hab,he⟩ := 𝒜.mp hs
    obtain ⟨ha,hb⟩ := 𝓋.mp hab
    have := hbX a ha
    have := hbY b hb
    dsimp at he
    omega
  have hRX (s : ℕ) (hs : s ∈ restrictedSumset X) : s ≤ 2*u := by
    obtain ⟨a,ha,b,hb,_,rfl⟩ := mem_restricted.mp hs
    have := hbX a ha
    have := hbX b hb
    omega
  have hRY (s : ℕ) (hs : s ∈ restrictedSumset Y) : 2*v ≤ s := by
    obtain ⟨a,ha,b,hb,_,rfl⟩ := mem_restricted.mp hs
    have := hbY a ha
    have := hbY b hb
    omega
  have hd1 : Disjoint (restrictedSumset X) M := by
    apply 𝒵.mpr
    intro s hs ht
    have := hRX s hs
    have := hM s ht
    omega
  have hd2 : Disjoint (restrictedSumset X ∪ M) (restrictedSumset Y) := by
    apply 𝒵.mpr
    intro s hs ht
    have := hRY s ht
    rcases 𝒱.mp hs with hs | hs
    · have := hRX s hs; omega
    · have := hM s hs; omega
  have hsub : (restrictedSumset X ∪ M) ∪ restrictedSumset Y ⊆ restrictedSumset (X ∪ Y) := by
    apply 𝓳
    · apply 𝓳 (restricted_mono 𝔎)
      intro s hs
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := 𝒜.mp hs
      obtain ⟨ha,hb⟩ := 𝓋.mp hab
      exact add_mem_restrictedSumset (𝓏 _ ha) (𝓁 _ hb)
        (fun he => 𝒵.mp hXY ha (he ▸ hb))
    · exact restricted_mono 𝔍
  have hc := 𝒽 hsub
  rw [𝒪 hd2,𝒪 hd1] at hc
  have hm := mixed_sum_card X Y (𝓧.mp (by omega)) (𝓧.mp (by omega))
  have hx := two_mul_card_sub_three_le X hX
  have hy := two_mul_card_sub_three_le Y hY
  rw [𝒪 hXY]
  change X.card+Y.card-1 ≤ M.card at hm
  omega

-- Reflection of an arbitrary deficient large-diameter input; cardinality minimality is unchanged.
private lemma sorted_image_card (a : ℕ → ℕ) (k : ℕ) (S : Finset ℕ)
    (ha : ∀ i j, i < j → j < k → a i < a j) (hS : ∀ i ∈ S, i < k) :
    (S.image a).card=S.card := by
  apply 𝓇
  intro i hi j hj he
  rcases lt_trichotomy i j with hh | hh | hh
  · have := ha i j hh (hS j hj); omega
  · exact hh
  · have := ha j i hh (hS i hi); omega

private lemma sorted_reflection (a : ℕ → ℕ) (k l : ℕ) :
    ((𝒡 k).image a).image (fun x => l-x) =
      (𝒡 k).image (fun i => l-a (k-1-i)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨b,hb,rfl⟩ := 𝒜.mp hx
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp hb
    have hi := 𝒢.mp hi
    refine 𝒜.mpr ⟨k-1-i,𝒢.mpr (by omega),?_⟩
    have he : k-1-(k-1-i)=i := by omega
    rw [he]
  · intro hx
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp hx
    have hi := 𝒢.mp hi
    exact 𝒜.mpr ⟨a (k-1-i),𝒜.mpr
      ⟨k-1-i,𝒢.mpr (by omega),rfl⟩,rfl⟩

private lemma sorted_reflection_strict (a : ℕ → ℕ) (k l : ℕ)
    (ha : ∀ i j, i < j → j < k → a i < a j) (hb : ∀ i, i < k → a i ≤ l) :
    ∀ i j, i < j → j < k → l-a (k-1-i) < l-a (k-1-j) := by
  intro i j hij hj
  have hh := ha (k-1-j) (k-1-i) (by omega) (by omega)
  have hh' := hb (k-1-i) (by omega)
  omega

private lemma pair_upper (Q : Finset ℕ) (u v : ℕ) (hmax : ∀ a ∈ Q, a ≤ v)
    (hnext : ∀ a ∈ Q, a ≠ v → a ≤ u) {s : ℕ} (hs : s ∈ restrictedSumset Q) : s ≤ u+v := by
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_restricted_lt.mp hs
  have hbv := hmax b hb
  have hau := hnext a ha (by omega)
  omega

private lemma two_right_exposed (A : Finset ℕ) (l u v : ℕ)
    (hu : u ∈ A.erase l) (hv : v ∈ A.erase l) (huv : u < v) (hvl : v < l)
    (hmax : ∀ a ∈ A.erase l, a ≤ v)
    (hnext : ∀ a ∈ A.erase l, a ≠ v → a ≤ u) :
    ({l+u,l+v} : Finset ℕ) ⊆
      (A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l) := by
  intro s hs
  simp only [𝒧,𝒬] at hs
  rcases hs with hs | hs <;> subst s
  · refine 𝒹.mpr ⟨𝒜.mpr ⟨u,hu,rfl⟩,?_⟩
    intro hh
    have := pair_upper _ u v hmax hnext hh
    omega
  · refine 𝒹.mpr ⟨𝒜.mpr ⟨v,hv,rfl⟩,?_⟩
    intro hh
    have := pair_upper _ u v hmax hnext hh
    omega

private lemma right_exposure_ge_two (A : Finset ℕ) (l u v : ℕ)
    (hu : u ∈ A.erase l) (hv : v ∈ A.erase l) (huv : u < v) (hvl : v < l)
    (hmax : ∀ a ∈ A.erase l, a ≤ v)
    (hnext : ∀ a ∈ A.erase l, a ≠ v → a ≤ u) :
    2 ≤ ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card := by
  have hh := 𝒽 (two_right_exposed A l u v hu hv huv hvl hmax hnext)
  have he : ({l+u,l+v} : Finset ℕ).card=2 := 𝓔 (by omega)
  omega

private lemma second_deletion_identity (A : Finset ℕ) (x y : ℕ) (hxy : x ≤ y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a) :
    (((A.erase 0).image (fun a => a-x)).erase 0).image (fun b => b-(y-x)) =
      ((A.erase 0).erase x).image (fun a => a-y) := by
  ext s
  constructor
  · intro hs
    obtain ⟨b,hb,rfl⟩ := 𝒜.mp hs
    have hb0 := 𝒦 hb
    obtain ⟨a,ha,he⟩ := 𝒜.mp (𝒣 hb)
    have hax := hmin a ha
    have han : a ≠ x := by omega
    have hay := hnext a ha han
    exact 𝒜.mpr ⟨a,𝒤.mpr ⟨han,ha⟩,by omega⟩
  · intro hs
    obtain ⟨a,ha,rfl⟩ := 𝒜.mp hs
    have han := 𝒦 ha
    have haP := 𝒣 ha
    have hax := hmin a haP
    have hay := hnext a haP han
    exact 𝒜.mpr ⟨a-x,𝒤.mpr
      ⟨by omega,𝒜.mpr ⟨a,haP,rfl⟩⟩,by omega⟩

private lemma suffix_gcd_of_right_exposure (A : Finset ℕ) (l t x y : ℕ)
    (h0 : 0 ∈ A) (hl : l ∈ A) (ht : t ∈ A) (hb : ∀ a ∈ A, a ≤ l) (hg : A.gcd id=1)
    (hx : x ∈ A.image (fun a => l-a)) (hy : y ∈ A.image (fun a => l-a))
    (hx0 : 0 < x) (hxy : x < y) (hyt : y ≤ l-t)
    (hmin : ∀ a ∈ (A.image (fun a => l-a)).erase 0, x ≤ a)
    (hnext : ∀ a ∈ (A.image (fun a => l-a)).erase 0, a ≠ x → y ≤ a)
    (he : ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card=2) :
    ((A.filter (fun a => t ≤ a)).image (fun a => a-t)).gcd id=1 := by
  have hleft : ((A.image (fun a => l-a)).erase 0 \
      restrictedSumset ((A.image (fun a => l-a)).erase 0)).card=2 := by
    rw [reflection_exposure A l hl hb,he]
  have hgen := (left_generated_iff (A.image (fun a => l-a)) x y hx hy hx0 hxy hmin hnext).mp hleft
  exact generated_suffix_gcd A l t x y h0 hl ht hb hg hx hy (by omega) hyt hgen

end H4Basic
namespace H4Families

open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2 H4Basic

private lemma progression_injective (x y : ℕ) (hy : 0 < y) :
    𝔉 (fun i : ℕ => x+i*y) := by
  intro i j he
  dsimp at he
  exact 𝓓 hy (by omega)

private lemma progression_residue (x y i : ℕ) : (x+i*y)%y=x%y := by
  simp [𝓂]

private lemma distinct_index_sum (m t : ℕ) (ht : 1 ≤ t) (htm : t+1 ≤ 2*m) :
    ∃ i ≤ m, ∃ j ≤ m, i ≠ j ∧ i+j=t := by
  by_cases h : t ≤ m
  · exact ⟨0,by omega,t,h,by omega,by omega⟩
  · exact ⟨t-m,by omega,m,by omega,by omega,by omega⟩

private lemma restricted_progression (m x y : ℕ) (hy : 0 < y) :
    restrictedSumset ((𝒡 (m+1)).image (fun i => x+i*y)) =
      (𝓑 1 (2*m-1)).image (fun t => 2*x+t*y) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a,ha,b,hb,hn,he⟩ := mem_restricted.mp hs
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp ha
    obtain ⟨j,hj,rfl⟩ := 𝒜.mp hb
    have hi := 𝒢.mp hi
    have hj := 𝒢.mp hj
    have hij : i ≠ j := fun hh => hn (congrArg (fun t => x+t*y) hh)
    exact 𝒜.mpr ⟨i+j,𝓛.mpr (by omega),by nlinarith [he]⟩
  · intro hs
    obtain ⟨t,ht,rfl⟩ := 𝒜.mp hs
    obtain ⟨ht1,htm⟩ := 𝓛.mp ht
    obtain ⟨i,hi,j,hj,hij,he⟩ := distinct_index_sum m t ht1 (by omega)
    exact mem_restricted.mpr
      ⟨x+i*y,𝒜.mpr ⟨i,𝒢.mpr (by omega),rfl⟩,
       x+j*y,𝒜.mpr ⟨j,𝒢.mpr (by omega),rfl⟩,
       fun hh => hij (progression_injective x y hy hh),by nlinarith [he]⟩

private lemma progression_step_union (m x y : ℕ) :
    (𝒡 (m+1)).image (fun i => x+i*y) ∪
      ((𝒡 (m+1)).image (fun i => x+i*y)).image (fun a => y+a) =
      (𝒡 (m+2)).image (fun i => x+i*y) := by
  ext s
  constructor
  · intro hs
    rcases 𝒱.mp hs with hs | hs
    · obtain ⟨i,hi,rfl⟩ := 𝒜.mp hs
      exact 𝒜.mpr ⟨i,𝒢.mpr (by have := 𝒢.mp hi; omega),rfl⟩
    · obtain ⟨a,ha,rfl⟩ := 𝒜.mp hs
      obtain ⟨i,hi,rfl⟩ := 𝒜.mp ha
      exact 𝒜.mpr ⟨i+1,𝒢.mpr (by have := 𝒢.mp hi; omega),by ring⟩
  · intro hs
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp hs
    have hi := 𝒢.mp hi
    by_cases h : i ≤ m
    · exact 𝓏 _ (𝒜.mpr ⟨i,𝒢.mpr (by omega),rfl⟩)
    · have he : i=m+1 := by omega
      apply 𝓁
      refine 𝒜.mpr ⟨x+m*y,𝒜.mpr ⟨m,𝒢.mpr (by omega),rfl⟩,?_⟩
      rw [he]
      ring

private lemma restricted_two_insert (P : Finset ℕ) (x y : ℕ)
    (hx : x ∉ P) (hy : y ∉ P) (hxy : x ≠ y) :
    restrictedSumset (insert x (insert y P)) =
      (restrictedSumset P ∪ P.image (fun a => x+a)) ∪
      (P.image (fun a => y+a) ∪ {x+y}) := by
  rw [restricted_insert _ x (by simp [hx,hxy]),restricted_insert _ y hy,𝓴]
  ext s
  simp only [𝒱,𝒧,𝒬]
  tauto

-- Lemma 7, parameterized by the last progression index m=k-3.
private lemma family_one (m x y : ℕ) (hm : 2 ≤ m) (hx : 0 < x) (hxy : x < y) :
    (insert 0 (insert y ((𝒡 (m+1)).image (fun i => x+i*y)))).card=m+3 ∧
    (restrictedSumset (insert 0 (insert y
      ((𝒡 (m+1)).image (fun i => x+i*y))))).card=3*m+2 := by
  let P := (𝒡 (m+1)).image (fun i => x+i*y)
  let T := (𝒡 (m+2)).image (fun i => x+i*y)
  let U := (𝓑 1 (2*m-1)).image (fun i => 2*x+i*y)
  have hy : 0 < y := by omega
  have h0P : 0 ∉ P := by
    intro hh
    obtain ⟨i,hi,he⟩ := 𝒜.mp hh
    omega
  have hyP : y ∉ P := by
    intro hh
    obtain ⟨i,hi,he⟩ := 𝒜.mp hh
    have he' := congrArg (fun a => a%y) he
    rw [progression_residue, 𝓉, 𝒥 hxy] at he'
    omega
  have hPcard : P.card=m+1 := by
    rw [𝒭 _ (progression_injective x y hy),𝒼]
  constructor
  · rw [𝒯 (by simp only [𝒧,not_or]; exact ⟨by omega,h0P⟩),𝒯 hyP,hPcard]
  · have hset : restrictedSumset (insert 0 (insert y P)) = (T ∪ U) ∪ {y} := by
      rw [restricted_two_insert P 0 y h0P hyP (by omega), restricted_progression m x y hy]
      have he := progression_step_union m x y
      change P ∪ P.image (fun a => y+a) = T at he
      simp only [𝓎,𝓣]
      rw [← he]
      ext s
      simp only [𝒱,𝒬]
      tauto
    have hdTU : Disjoint T U := by
      apply 𝒵.mpr
      intro s hs ht
      obtain ⟨i,hi,rfl⟩ := 𝒜.mp hs
      obtain ⟨j,hj,he⟩ := 𝒜.mp ht
      have he' := congrArg (fun a => a%y) he
      rw [progression_residue,progression_residue] at he'
      have hxmod := 𝒥 hxy
      rw [hxmod] at he'
      by_cases hh : 2*x < y
      · rw [𝒥 hh] at he'; omega
      · have hle : y ≤ 2*x := by omega
        rw [𝓢 hle,𝒥 (by omega)] at he'
        omega
    have hyT : y ∉ T := by
      intro hh
      obtain ⟨i,hi,he⟩ := 𝒜.mp hh
      have he' := congrArg (fun a => a%y) he
      rw [progression_residue,𝓉,𝒥 hxy] at he'
      omega
    have hyU : y ∉ U := by
      intro hh
      obtain ⟨i,hi,he⟩ := 𝒜.mp hh
      have hi := (𝓛.mp hi).1
      nlinarith
    have hd : Disjoint (T ∪ U) {y} := by
      simp only [𝔔,𝒱]
      tauto
    change (restrictedSumset (insert 0 (insert y P))).card=3*m+2
    rw [hset,𝒪 hd,𝒪 hdTU]
    have hT : T.card=m+2 := by
      rw [𝒭 _ (progression_injective x y hy),𝒼]
    have hU : U.card=2*m-1 := by
      rw [𝒭 _ (progression_injective (2*x) y hy),𝔃]
      omega
    rw [hT,hU,𝓘]
    omega

private lemma double_residue_ne (x y : ℕ) (hx : 0 < x) (hxy : x < y) : (2*x)%y ≠ x := by
  intro he
  by_cases hh : 2*x < y
  · rw [𝒥 hh] at he
    omega
  · rw [𝓢 (by omega : y ≤ 2*x),𝒥 (by omega)] at he
    omega

private lemma residue_representation (a x y : ℕ) (he : a%y=x) : a=x+(a/y)*y := by
  have hh := Nat.mod_add_div a y
  rw [he] at hh
  nlinarith

private lemma regular_predecessor (A : Finset ℕ) (x y i : ℕ) (hx : 0 < x) (hxy : x < y)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0))
    (hregular : ∀ a ∈ A, a ≠ 0 → a ≠ y → a%y=x)
    (hi : x+(i+1)*y ∈ A) : x+i*y ∈ A := by
  have hy : 0 < y := by omega
  have hiy : x+(i+1)*y ≠ y := by nlinarith
  obtain ⟨a,ha,b,hb,ha0,hab,hbt,he⟩ := generated_pair_earlier A
    (hgen _ hi (by nlinarith) (by nlinarith) hiy)
  by_cases hay : a=y
  · have hb' : b=x+i*y := by nlinarith [he]
    exact hb' ▸ hb
  by_cases hby : b=y
  · have ha' : a=x+i*y := by nlinarith [he]
    exact ha' ▸ ha
  have ham := hregular a ha (by omega) hay
  have hbm := hregular b hb (by omega) hby
  have hh := congrArg (fun a => a%y) he
  rw [𝓂 a b y,ham,hbm,progression_residue,𝒥 hxy] at hh
  have hdouble : (2*x)%y=x := by
    have he : 2*x=x+x := by omega
    rwa [he]
  exact False.elim (double_residue_ne x y hx hxy hdouble)

private lemma regular_family (A : Finset ℕ) (x y : ℕ) (hx : 0 < x) (hxy : x < y)
    (h0 : 0 ∈ A) (hyA : y ∈ A) (hfourth : x+2*y ∈ A)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0))
    (hregular : ∀ a ∈ A, a ≠ 0 → a ≠ y → a%y=x) :
    ∃ m, 2 ≤ m ∧ A=insert 0 (insert y ((𝒡 (m+1)).image (fun i => x+i*y))) := by
  have hne : A.Nonempty := ⟨0,h0⟩
  let l := A.max' hne
  have hl : l ∈ A := 𝓻 _ hne
  have hbound : ∀ a ∈ A, a ≤ l := fun a ha => 𝓿 _ a ha
  have hlarge := hbound (x+2*y) hfourth
  have hlreg := hregular l hl (by omega) (by omega)
  let m := l/y
  have hlrep : l=x+m*y := residue_representation l x y hlreg
  have hm : 2 ≤ m := by nlinarith
  have hdown : ∀ j, j ≤ m → x+(m-j)*y ∈ A := by
    intro j
    induction j with
    | zero => intro _; simpa using (hlrep ▸ hl)
    | succ j ih =>
      intro hj
      have hh := ih (by omega)
      have he : m-j=(m-(j+1))+1 := by omega
      rw [he] at hh
      exact regular_predecessor A x y (m-(j+1)) hx hxy hgen hregular hh
  refine ⟨m,hm,?_⟩
  ext a
  constructor
  · intro ha
    by_cases ha0 : a=0
    · exact 𝒧.mpr (Or.inl ha0)
    by_cases hay : a=y
    · exact 𝓊 (𝒧.mpr (Or.inl hay))
    have har := residue_representation a x y (hregular a ha ha0 hay)
    have hal := hbound a ha
    have hi : a/y ≤ m := by nlinarith
    exact 𝓊 (𝓊
      (𝒜.mpr ⟨a/y,𝒢.mpr (by omega),har.symm⟩))
  · intro ha
    rcases 𝒧.mp ha with ha0 | ha
    · simpa [ha0] using h0
    rcases 𝒧.mp ha with hay | ha
    · simpa [hay] using hyA
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp ha
    have hi := 𝒢.mp hi
    have hh := hdown (m-i) (by omega)
    simpa only [𝓃 (by omega : i ≤ m)] using hh

private lemma coprime_not_double (x y : ℕ) (hcop : Nat.gcd x y=1) (hne : x ≠ 1 ∨ y ≠ 2) : y ≠ 2*x := by
  intro he
  have hd : x ∣ Nat.gcd x y := 𝓪 dvd_rfl (by rw [he]; exact dvd_mul_left x 2)
  rw [hcop] at hd
  have hx : x=1 := 𝓆 hd
  rcases hne with h | h <;> omega

-- Lemma 8, stated through the first five values of the normalized set.
private lemma four_exposed_or_family (A : Finset ℕ) (x y : ℕ) (hx : 0 < x) (hxy : x < y)
    (h0 : 0 ∈ A) (hxA : x ∈ A) (hyA : y ∈ A)
    (hthird : x+y ∈ A) (hfourth : x+2*y ∈ A)
    (hprefix : ∀ a ∈ A, a < x+2*y → a=0 ∨ a=x ∨ a=y ∨ a=x+y)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0))
    (hg : A.gcd id=1) (hne : x ≠ 1 ∨ y ≠ 2) :
    (∃ m, 2 ≤ m ∧ A=insert 0 (insert y ((𝒡 (m+1)).image (fun i => x+i*y)))) ∨
    4 ≤ (((A.erase 0).image (fun a => a-x)).erase 0 \
      restrictedSumset (((A.erase 0).image (fun a => a-x)).erase 0)).card := by
  have hy : 0 < y := by omega
  have hcop : Nat.gcd x y=1 := by rw [← generated_gcd A x y hxA hyA hgen,hg]
  have hnd := coprime_not_double x y hcop hne
  by_cases hregular : ∀ a ∈ A, a ≠ 0 → a ≠ y → a%y=x
  · exact Or.inl (regular_family A x y hx hxy h0 hyA hfourth hgen hregular)
  right
  push Not at hregular
  obtain ⟨w,hw,hw0,hwy,hwm⟩ := hregular
  let D := A.filter (fun a => a ≠ 0 ∧ a ≠ y ∧ a%y ≠ x)
  have hD : D.Nonempty := ⟨w,𝒲.mpr ⟨hw,hw0,hwy,hwm⟩⟩
  let z := D.min' hD
  have hzD : z ∈ D := 𝓺 _ hD
  obtain ⟨hzA,hz0,hzy,hzm⟩ := 𝒲.mp hzD
  have hzx : z ≠ x := by intro he; exact hzm (by rw [he,𝒥 hxy])
  have hreg (a : ℕ) (ha : a ∈ A) (haz : a < z) (ha0 : a ≠ 0) (hay : a ≠ y) : a%y=x := by
    by_contra hh
    have hd : a ∈ D := 𝒲.mpr ⟨ha,ha0,hay,hh⟩
    have hh := 𝓾 _ a hd
    change z ≤ a at hh
    omega
  have hzbig : x+2*y < z := by
    by_contra hn
    have hzle : z ≤ x+2*y := by omega
    by_cases he : z=x+2*y
    · exact hzm (by rw [he,progression_residue,𝒥 hxy])
    · rcases hprefix z hzA (by omega) with hh | hh | hh | hh
      · exact hz0 hh
      · exact hzx hh
      · exact hzy hh
      · exact hzm (by rw [hh]; simpa using (progression_residue x y 1).trans (𝒥 hxy))
  obtain ⟨a,ha,b,hb,ha0,hab,hbz,he⟩ := generated_pair_earlier A (hgen z hzA hz0 hzx hzy)
  have hay : a ≠ y := by
    intro hh
    have hby : b ≠ y := by omega
    have hbm := hreg b hb hbz (by omega) hby
    have hzm' : z%y=x := by rw [← he,hh,𝓂,𝓉,hbm]; simp [𝒥 hxy]
    exact hzm hzm'
  have hby : b ≠ y := by
    intro hh
    have ham := hreg a ha (by omega) (by omega) (by omega)
    have hzm' : z%y=x := by rw [← he,hh,𝓂,𝓉,ham]; simp [𝒥 hxy]
    exact hzm hzm'
  have har := residue_representation a x y (hreg a ha (by omega) (by omega) hay)
  have hbr := residue_representation b x y (hreg b hb hbz (by omega) hby)
  have hzrep : z-x=x+(a/y+b/y)*y := by
    have hh : z=2*x+(a/y+b/y)*y := by nlinarith [he]
    omega
  let B := (A.erase 0).image (fun a => a-x)
  have hminA (c : ℕ) (hc : c ∈ A) (hc0 : c ≠ 0) : x ≤ c := by
    by_cases ht : c < x+2*y
    · rcases hprefix c hc ht with hh | hh | hh | hh <;> omega
    · omega
  have hBmem (c : ℕ) (hc : c ∈ A) (hc0 : c ≠ 0) : c-x ∈ B :=
    𝒜.mpr ⟨c,𝒤.mpr ⟨hc0,hc⟩,rfl⟩
  have hpB : y-x ∈ B := hBmem y hyA (by omega)
  have hqB : y ∈ B := by simpa using hBmem (x+y) hthird (by omega)
  have hrB : 2*y ∈ B := by simpa using hBmem (x+2*y) hfourth (by omega)
  have hsB : z-x ∈ B := hBmem z hzA hz0
  have hBsmall (c : ℕ) (hc : c ∈ B.erase 0) (hct : c < 2*y) : c=y-x ∨ c=y := by
    have hc0 := 𝒦 hc
    obtain ⟨d,hd,he⟩ := 𝒜.mp (𝒣 hc)
    have hdA := 𝒣 hd
    have hdx := hminA d hdA (𝒦 hd)
    have hdt : d < x+2*y := by omega
    rcases hprefix d hdA hdt with hh | hh | hh | hh <;> omega
  have hBmin (c : ℕ) (hc : c ∈ B.erase 0) : y-x ≤ c := by
    by_cases hh : c < 2*y
    · rcases hBsmall c hc hh with hh | hh <;> omega
    · omega
  have hBnext (c : ℕ) (hc : c ∈ B.erase 0) (hne : c ≠ y-x) : y ≤ c := by
    by_cases hh : c < 2*y
    · rcases hBsmall c hc hh with hh | hh <;> omega
    · omega
  have hpq := two_left_exposed B (y-x) y hpB hqB (by omega) (by omega) hBmin hBnext
  have hr : 2*y ∉ restrictedSumset (B.erase 0) := by
    intro hh
    obtain ⟨c,hc,d,hd,hc0,hcd,hdt,he⟩ := generated_pair_earlier B hh
    have hcP : c ∈ B.erase 0 := 𝒤.mpr ⟨by omega,hc⟩
    have hdP : d ∈ B.erase 0 := 𝒤.mpr ⟨by omega,hd⟩
    have hc' := hBsmall c hcP (by omega)
    have hd' := hBsmall d hdP hdt
    rcases hc' with hh | hh <;> rcases hd' with hh' | hh' <;> omega
  have hres (c : ℕ) (hc : c ∈ B.erase 0) (hcz : c < z-x) : c=y-x ∨ c%y=0 := by
    have hc0 := 𝒦 hc
    obtain ⟨d,hd,he⟩ := 𝒜.mp (𝒣 hc)
    have hdA := 𝒣 hd
    have hdx := hminA d hdA (𝒦 hd)
    by_cases hdy : d=y
    · left; omega
    right
    have hdreg := hreg d hdA (by omega) (𝒦 hd) hdy
    have hdrep := residue_representation d x y hdreg
    have hcE : c=(d/y)*y := by omega
    rw [hcE,𝓵,𝓉]
    simp
  have hs : z-x ∉ restrictedSumset (B.erase 0) := by
    intro hh
    obtain ⟨c,hc,d,hd,hc0,hcd,hdt,he⟩ := generated_pair_earlier B hh
    have hc' := hres c (𝒤.mpr ⟨by omega,hc⟩) (by omega)
    have hd' := hres d (𝒤.mpr ⟨by omega,hd⟩) hdt
    have hzmod : (z-x)%y=x := by rw [hzrep,progression_residue,𝒥 hxy]
    have hm := congrArg (fun a => a%y) he
    rw [𝓂,hzmod] at hm
    rcases hc' with hc' | hc' <;> rcases hd' with hd' | hd'
    · omega
    · rw [hc',hd',𝒥 (by omega : y-x < y)] at hm
      simp only [𝔄,𝒥 (by omega : y-x < y)] at hm
      exact hnd (by omega)
    · rw [hc',hd',𝒥 (by omega : y-x < y)] at hm
      simp only [𝓎,𝒥 (by omega : y-x < y)] at hm
      exact hnd (by omega)
    · rw [hc',hd'] at hm
      simp at hm
      omega
  have hsub : ({y-x,y,2*y,z-x} : Finset ℕ) ⊆ B.erase 0 \ restrictedSumset (B.erase 0) := by
    intro s hs'
    simp only [𝒧,𝒬] at hs'
    rcases hs' with hs' | hs' | hs' | hs' <;> subst s
    · exact hpq (by simp)
    · exact hpq (by simp)
    · exact 𝒹.mpr ⟨𝒤.mpr ⟨by omega,hrB⟩,hr⟩
    · exact 𝒹.mpr ⟨𝒤.mpr ⟨by omega,hsB⟩,hs⟩
  have hfour : ({y-x,y,2*y,z-x} : Finset ℕ).card=4 := by
    rw [𝒯 (by simp only [𝒧,𝒬]; omega), 𝒯 (by simp only [𝒧,𝒬]; omega), 𝒯 (by simp only [𝒬]; omega),𝓘]
  have hh := 𝒽 hsub
  change 4 ≤ (B.erase 0 \ restrictedSumset (B.erase 0)).card
  omega

private lemma four_insert_sumset (P : Finset ℕ) (a b c d : ℕ)
    (ha : a ∉ P) (hb : b ∉ P) (hc : c ∉ P) (hd : d ∉ P)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    restrictedSumset (insert a (insert b (insert c (insert d P)))) =
      restrictedSumset P ∪
      (P.image (fun z => a+z) ∪ P.image (fun z => b+z) ∪
        P.image (fun z => c+z) ∪ P.image (fun z => d+z)) ∪
      {a+b,a+c,a+d,b+c,b+d,c+d} := by
  rw [restricted_insert _ a (by simp [ha,hab,hac,had]),
    restricted_insert _ b (by simp [hb,hbc,hbd]),
    restricted_insert _ c (by simp [hc,hcd]),restricted_insert _ d hd]
  simp only [𝓴]
  ext s
  simp only [𝒱,𝒧,𝒬]
  tauto

private lemma progression_cross_two (m t d : ℕ) :
    ((𝒡 (m+1)).image (fun i => i*d)).image (fun a => t+a) ∪
      ((𝒡 (m+1)).image (fun i => i*d)).image (fun a => t+d+a) =
      (𝒡 (m+2)).image (fun i => t+i*d) := by
  have he := progression_step_union m t d
  simpa only [𝓌,𝓡,Nat.add_assoc,Nat.add_left_comm,𝔅] using he

private lemma residue_image_disjoint (S T : Finset ℕ) (x y d : ℕ) (hne : x%d ≠ y%d) :
    Disjoint (S.image (fun i => x+i*d)) (T.image (fun i => y+i*d)) := by
  apply 𝒵.mpr
  intro s hs ht
  obtain ⟨i,hi,rfl⟩ := 𝒜.mp hs
  obtain ⟨j,hj,he⟩ := 𝒜.mp ht
  have hh := congrArg (fun a => a%d) he
  rw [progression_residue,progression_residue] at hh
  exact hne hh.symm

-- Lemma 9. The displayed four exceptional elements are inserted into the progression.
private lemma family_two_sumset (m x y : ℕ) (hm : 3 ≤ m) (hx : 0 < x) (hxy : x < y) :
    restrictedSumset (insert x (insert (x+(x+y)) (insert y (insert (y+(x+y))
      ((𝒡 (m+1)).image (fun i => i*(x+y))))))) =
      ((𝓑 1 (2*m-1)).image (fun i => i*(x+y)) ∪
       (𝒡 (m+2)).image (fun i => x+i*(x+y)) ∪
       (𝒡 (m+2)).image (fun i => y+i*(x+y))) ∪
       {2*x+(x+y),2*y+(x+y)} := by
  let d := x+y
  let P := (𝒡 (m+1)).image (fun i => i*d)
  let T := (𝓑 1 (2*m-1)).image (fun i => i*d)
  let X := (𝒡 (m+2)).image (fun i => x+i*d)
  let Y := (𝒡 (m+2)).image (fun i => y+i*d)
  have hd : 0 < d := by dsimp [d]; omega
  have hxd : x < d := by dsimp [d]; omega
  have hyd : y < d := by dsimp [d]; omega
  have hnot (t : ℕ) (ht : 0 < t%d) : t ∉ P := by
    intro hh
    obtain ⟨i,hi,he⟩ := 𝒜.mp hh
    have hh := congrArg (fun a => a%d) he
    simp only [𝓵,𝓉,𝓰,𝓦] at hh
    omega
  have hxP : x ∉ P := hnot x (by rwa [𝒥 hxd])
  have hyP : y ∉ P := hnot y (by rw [𝒥 hyd]; omega)
  have hxdP : x+d ∉ P := hnot (x+d) (by simpa [𝓂,𝒥 hxd] using hx)
  have hydP : y+d ∉ P := hnot (y+d) (by simp [𝒥 hyd]; omega)
  have hR : restrictedSumset P=T := by
    simpa only [𝓎,𝓰] using restricted_progression m 0 d hd
  have hX := progression_cross_two m x d
  have hY := progression_cross_two m y d
  change P.image (fun a => x+a) ∪ P.image (fun a => x+d+a)=X at hX
  change P.image (fun a => y+a) ∪ P.image (fun a => y+d+a)=Y at hY
  have hsing (i : ℕ) (hi : 1 ≤ i) (hi3 : i ≤ 3) : i*d ∈ T :=
    𝒜.mpr ⟨i,𝓛.mpr (by omega),rfl⟩
  have hdT : d ∈ T := by simpa using hsing 1 (by omega) (by omega)
  have h2dT : 2*d ∈ T := hsing 2 (by omega) (by omega)
  have h3dT : 3*d ∈ T := hsing 3 (by omega) (by omega)
  change restrictedSumset (insert x (insert (x+d) (insert y (insert (y+d) P)))) =
    (T ∪ X ∪ Y) ∪ {2*x+d,2*y+d}
  rw [four_insert_sumset P x (x+d) y (y+d) hxP hxdP hyP hydP
    (by omega) (by omega) (by dsimp [d]; omega) (by dsimp [d]; omega) (by omega) (by omega),hR]
  have hgroup : P.image (fun z => x+z) ∪ P.image (fun z => x+d+z) ∪
      P.image (fun z => y+z) ∪ P.image (fun z => y+d+z) = X ∪ Y := by
    rw [← hX,← hY]
    exact 𝔌 _ _ _
  rw [hgroup]
  have h1 : x+(x+d)=2*x+d := by omega
  have h2 : x+y=d := rfl
  have h3 : x+(y+d)=2*d := by dsimp [d]; omega
  have h4 : x+d+y=2*d := by dsimp [d]; omega
  have h5 : x+d+(y+d)=3*d := by dsimp [d]; omega
  have h6 : y+(y+d)=2*y+d := by omega
  rw [h1,h2,h3,h4,h5,h6]
  ext s
  simp only [𝒱,𝒧,𝒬]
  constructor
  · intro hh
    rcases hh with hh | hh
    · tauto
    · rcases hh with hh | hh | hh | hh | hh | hh
      · tauto
      · subst s; tauto
      · subst s; tauto
      · subst s; tauto
      · subst s; tauto
      · tauto
  · tauto

private lemma family_two (m x y : ℕ) (hm : 3 ≤ m) (hx : 0 < x) (hxy : x < y) :
    (insert x (insert (x+(x+y)) (insert y (insert (y+(x+y))
      ((𝒡 (m+1)).image (fun i => i*(x+y))))))).card=m+5 ∧
    (restrictedSumset (insert x (insert (x+(x+y)) (insert y (insert (y+(x+y))
      ((𝒡 (m+1)).image (fun i => i*(x+y)))))))).card =
      if y=2*x then 4*m+3 else 4*m+5 := by
  let d := x+y
  let P := (𝒡 (m+1)).image (fun i => i*d)
  let T := (𝓑 1 (2*m-1)).image (fun i => i*d)
  let X := (𝒡 (m+2)).image (fun i => x+i*d)
  let Y := (𝒡 (m+2)).image (fun i => y+i*d)
  have hd : 0 < d := by dsimp [d]; omega
  have hxd : x < d := by dsimp [d]; omega
  have hyd : y < d := by dsimp [d]; omega
  have hnot (t : ℕ) (ht : 0 < t%d) : t ∉ P := by
    intro hh
    obtain ⟨i,hi,he⟩ := 𝒜.mp hh
    have hh := congrArg (fun a => a%d) he
    simp only [𝓵,𝓉,𝓰,𝓦] at hh
    omega
  have hxP : x ∉ P := hnot x (by rwa [𝒥 hxd])
  have hyP : y ∉ P := hnot y (by rw [𝒥 hyd]; omega)
  have hxdP : x+d ∉ P := hnot (x+d) (by simpa [𝓂,𝒥 hxd] using hx)
  have hydP : y+d ∉ P := hnot (y+d) (by simp [𝒥 hyd]; omega)
  have hPc : P.card=m+1 := by
    rw [𝒭 _ (fun a b he => 𝓓 hd he),𝒼]
  constructor
  · change (insert x (insert (x+d) (insert y (insert (y+d) P)))).card=m+5
    rw [𝒯 (by simp only [𝒧,not_or]; exact ⟨by omega,by omega,by dsimp [d]; omega,hxP⟩), 𝒯 (by simp only [𝒧,not_or]; exact ⟨by dsimp [d]; omega,by omega,hxdP⟩), 𝒯 (by simp only [𝒧,not_or]; exact ⟨by omega,hyP⟩), 𝒯 hydP,hPc]
  · rw [family_two_sumset m x y hm hx hxy]
    change ((T ∪ X ∪ Y) ∪ {2*x+d,2*y+d}).card = _
    have hTX : Disjoint T X := by
      simpa only [𝓎] using residue_image_disjoint (𝓑 1 (2*m-1))
        (𝒡 (m+2)) 0 x d (by rw [𝓦,𝒥 hxd]; omega)
    have hTY : Disjoint T Y := by
      simpa only [𝓎] using residue_image_disjoint (𝓑 1 (2*m-1))
        (𝒡 (m+2)) 0 y d (by rw [𝓦,𝒥 hyd]; omega)
    have hXY : Disjoint X Y := residue_image_disjoint _ _ x y d
      (by rw [𝒥 hxd,𝒥 hyd]; omega)
    have hTc : T.card=2*m-1 := by
      rw [𝒭 _ (fun a b he => 𝓓 hd he),𝔃]
      omega
    have hXc : X.card=m+2 := by
      rw [𝒭 _ (progression_injective x d hd),𝒼]
    have hYc : Y.card=m+2 := by
      rw [𝒭 _ (progression_injective y d hd),𝒼]
    have hbase : (T ∪ X ∪ Y).card=4*m+3 := by
      rw [𝒪 (𝔓.mpr ⟨hTY,hXY⟩), 𝒪 hTX,hTc,hXc,hYc]
      omega
    by_cases he : y=2*x
    · rw [if_pos he]
      have hU : ({2*x+d,2*y+d} : Finset ℕ) ⊆ T ∪ X ∪ Y := by
        intro s hs
        simp only [𝒧,𝒬] at hs
        rcases hs with hs | hs <;> subst s
        · apply 𝓁
          exact 𝒜.mpr ⟨1,𝒢.mpr (by omega),by omega⟩
        · apply 𝓏
          apply 𝓁
          exact 𝒜.mpr ⟨2,𝒢.mpr (by omega),by dsimp [d]; omega⟩
      rw [𝔋.mpr hU,hbase]
    · rw [if_neg he]
      have hmodT (s : ℕ) (hs : s ∈ T) : s%d=0 := by
        obtain ⟨i,hi,rfl⟩ := 𝒜.mp hs
        simp
      have hmodX (s : ℕ) (hs : s ∈ X) : s%d=x := by
        obtain ⟨i,hi,rfl⟩ := 𝒜.mp hs
        rw [progression_residue,𝒥 hxd]
      have hmodY (s : ℕ) (hs : s ∈ Y) : s%d=y := by
        obtain ⟨i,hi,rfl⟩ := 𝒜.mp hs
        rw [progression_residue,𝒥 hyd]
      have hmod1 : (2*x+d)%d=2*x := by
        rw [𝓂,𝓉,𝔄,Nat.mod_mod,𝒥 (by dsimp [d]; omega)]
      have hmod2 : (2*y+d)%d=y-x := by
        have hh : 2*y+d=(y-x)+2*d := by dsimp [d]; omega
        rw [hh,progression_residue,𝒥 (by dsimp [d]; omega)]
      have hdis : Disjoint (T ∪ X ∪ Y) ({2*x+d,2*y+d} : Finset ℕ) := by
        apply 𝒵.mpr
        intro s hs ht
        simp only [𝒧,𝒬] at ht
        rcases ht with ht | ht <;> subst s
        · rcases 𝒱.mp hs with hs | hs
          · rcases 𝒱.mp hs with hs | hs
            · have := hmodT _ hs; omega
            · have := hmodX _ hs; omega
          · have := hmodY _ hs; omega
        · rcases 𝒱.mp hs with hs | hs
          · rcases 𝒱.mp hs with hs | hs
            · have := hmodT _ hs; omega
            · have := hmodX _ hs; omega
          · have := hmodY _ hs; omega
      rw [𝒪 hdis,hbase,𝓔 (by omega)]

end H4Families
namespace H4Induction

open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2 H4Basic

-- Lemma 10. No statement at cardinality seven is assumed or obtained.
private lemma usable_induction (k : ℕ) (hH1 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card)) (hH2 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card)) (hH3 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card))
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (X : Finset ℕ) (d : ℕ) (hn : 8 ≤ X.card) (hnk : X.card < k)
    (h0 : 0 ∈ X) (hd : d ∈ X) (hb : ∀ a ∈ X, a ≤ d)
    (hg : X.gcd id=1) (hdiam : 2*X.card ≤ d+5) :
    3*X.card-7 ≤ (restrictedSumset X).card := by
  by_cases hsmall : d+5 ≤ 2*X.card
  · have hh := hH1 X d (by omega) (by omega) h0 hd hb hg hsmall
    omega
  by_cases hboundary : d+3 ≤ 2*X.card
  · exact hH2 X d (by omega) h0 hd hb hg (by omega) hboundary
  by_cases hsecond : ∃ a ∈ X, a ≠ d ∧ 2*X.card ≤ a+4
  · exact SmallerH4 X.card hn hnk X d rfl h0 hd hb hg (by omega) hsecond
  · apply hH3 X d (by omega) h0 hd hb hg (by omega)
    intro a ha hne
    have hh : ¬ 2*X.card ≤ a+4 := fun hh => hsecond ⟨a,ha,hne,hh⟩
    omega

private lemma gcd_pos_of_pos_mem (A : Finset ℕ) (a : ℕ) (ha : a ∈ A) (hp : 0 < a) :
    0 < A.gcd id := by
  have hh := 𝒷 ha (f := id)
  by_contra hn
  have hz : A.gcd id=0 := by omega
  rw [hz] at hh
  have he : a=0 := by simpa using hh
  omega

-- Lemma 11, with the first positive and penultimate elements identified by bounds.
private lemma peeling (k : ℕ) (hH1 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card)) (hH2 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card)) (hH3 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card))
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l x q : ℕ) (hk : 9 ≤ k) (hc : A.card=k)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ a ∈ A, a ≤ l)
    (hg : A.gcd id=1) (hlarge : 2*k ≤ l+2)
    (hx : x ∈ A.erase 0) (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hq : q ∈ A.erase l) (hqmax : ∀ a ∈ A.erase l, a ≤ q) (hsecond : 2*k ≤ q+4)
    (hbranch : l-x+5 ≤ 2*k ∨
      1 < ((A.erase 0).image (fun a => a-x)).gcd id ∨
      1 < (A.erase l).gcd id ∨
      3 ≤ (A.erase 0 \ restrictedSumset (A.erase 0)).card ∨
      3 ≤ ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card) :
    3*k-7 ≤ (restrictedSumset A).card := by
  by_cases hs : l-x+5 ≤ 2*k
  · have hh := reflection_h3 hH3 A l x (by omega) h0 hl hb hg (by omega)
      (fun a ha hn => hmin a (𝒤.mpr ⟨hn,ha⟩)) (by omega)
    omega
  by_cases hBg : 1 < ((A.erase 0).image (fun a => a-x)).gcd id
  · have hh := left_gcd_bound A x (by omega) h0 hx hmin hg hBg
    omega
  by_cases hQg : 1 < (A.erase l).gcd id
  · have hh := right_gcd_bound A l (by omega) hl hg hQg
    omega
  let B := (A.erase 0).image (fun a => a-x)
  have hBc : B.card=k-1 := by rw [normalize_card _ _ hmin,𝒸 h0,hc]
  have hB0 : 0 ∈ B := 𝒜.mpr ⟨x,hx,by omega⟩
  have hBl : l-x ∈ B := 𝒜.mpr ⟨l,𝒤.mpr ⟨by omega,hl⟩,rfl⟩
  have hBb : ∀ a ∈ B, a ≤ l-x := by
    intro a ha
    obtain ⟨b,hbP,rfl⟩ := 𝒜.mp ha
    have := hb b (𝒣 hbP)
    omega
  have hBpos := gcd_pos_of_pos_mem B (l-x) hBl (by omega)
  have hBg1 : B.gcd id=1 := by change ¬ 1 < B.gcd id at hBg; omega
  have hQc : (A.erase l).card=k-1 := by rw [𝒸 hl,hc]
  have hQ0 : 0 ∈ A.erase l := 𝒤.mpr ⟨by omega,h0⟩
  have hQpos := gcd_pos_of_pos_mem (A.erase l) q hq (by omega)
  have hQg1 : (A.erase l).gcd id=1 := by omega
  rcases hbranch with hh | hh | hh | hleft | hright
  · exact False.elim (hs hh)
  · exact False.elim (hBg hh)
  · exact False.elim (hQg hh)
  · have hh := usable_induction k hH1 hH2 hH3 SmallerH4 B (l-x)
      (by omega) (by omega) hB0 hBl hBb hBg1 (by omega)
    have he := normalized_left_count A x h0 hmin
    change (restrictedSumset A).card = (restrictedSumset B).card + _ at he
    omega
  · have hh := usable_induction k hH1 hH2 hH3 SmallerH4 (A.erase l) q
      (by omega) (by omega) hQ0 hq hqmax hQg1 (by omega)
    have he := endpoint_count A l hl
    omega

-- Lemma 12, the gcd branch as a reusable two-deletion count.
private lemma second_deletion_gcd (A B : Finset ℕ) (x k : ℕ)
    (hk : 6 ≤ k) (hc : A.card=k) (hBc : B.card=k-1)
    (h0 : 0 ∈ B) (hx : x ∈ B.erase 0) (hmin : ∀ a ∈ B.erase 0, x ≤ a)
    (hg : B.gcd id=1) (hd : 1 < ((B.erase 0).image (fun a => a-x)).gcd id)
    (hcount : (restrictedSumset A).card=(restrictedSumset B).card+2) :
    3*k-7 ≤ (restrictedSumset A).card := by
  have hh := left_gcd_bound B x (by omega) h0 hx hmin hg hd
  omega

-- Lemma 12, the diameter branch after the four exposed sums are supplied.
private lemma four_new_sums (k : ℕ) (hH1 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card)) (hH2 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card)) (hH3 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card))
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A C : Finset ℕ) (d : ℕ) (hk : 10 ≤ k) (hc : C.card=k-2)
    (h0 : 0 ∈ C) (hd : d ∈ C) (hb : ∀ a ∈ C, a ≤ d) (hg : C.gcd id=1)
    (hdiam : 2*k ≤ d+9) (hnew : (restrictedSumset C).card+6 ≤ (restrictedSumset A).card) :
    3*k-7 ≤ (restrictedSumset A).card := by
  have hh := usable_induction k hH1 hH2 hH3 SmallerH4 C d
    (by omega) (by omega) h0 hd hb hg (by omega)
  omega

-- Lemma 12, gcd branch with only the weaker k ≥ 6 size condition.
private lemma second_gcd_peeling (A : Finset ℕ) (x y k : ℕ) (hk : 6 ≤ k) (hc : A.card=k)
    (h0 : 0 ∈ A) (hxA : x ∈ A) (hyA : y ∈ A) (hthird : x+y ∈ A)
    (hx : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a) (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a)
    (hgen : ∀ a ∈ A, a ≠ 0 → a ≠ x → a ≠ y → a ∈ restrictedSumset (A.erase 0))
    (hg : A.gcd id=1) (he : (A.erase 0 \ restrictedSumset (A.erase 0)).card=2)
    (hCg : 1 < (((A.erase 0).erase x).image (fun a => a-y)).gcd id) :
    3*k-7 ≤ (restrictedSumset A).card := by
  let B := (A.erase 0).image (fun a => a-x)
  have hxP : x ∈ A.erase 0 := 𝒤.mpr ⟨by omega,hxA⟩
  have hBc : B.card=k-1 := by rw [normalize_card _ _ hmin,𝒸 h0,hc]
  have hB0 : 0 ∈ B := 𝒜.mpr ⟨x,hxP,by omega⟩
  have hBy : y-x ∈ B.erase 0 := 𝒤.mpr
    ⟨by omega,𝒜.mpr ⟨y,𝒤.mpr ⟨by omega,hyA⟩,rfl⟩⟩
  have hBmin : ∀ a ∈ B.erase 0, y-x ≤ a := by
    intro a ha
    have ha0 := 𝒦 ha
    obtain ⟨b,hb,he⟩ := 𝒜.mp (𝒣 ha)
    have hbx := hmin b hb
    have hbn : b ≠ x := by omega
    have hby := hnext b hb hbn
    omega
  have hBg : B.gcd id=1 := generated_deletion_gcd A x y hx hxy hyA hthird
    (by rw [← generated_gcd A x y hxA hyA hgen,hg])
  have hidentity := second_deletion_identity A x y (by omega) hmin hnext
  have hBd : 1 < ((B.erase 0).image (fun a => a-(y-x))).gcd id := by
    change 1 < ((((A.erase 0).image (fun a => a-x)).erase 0).image (fun a => a-(y-x))).gcd id
    rw [hidentity]
    exact hCg
  have hcount : (restrictedSumset A).card=(restrictedSumset B).card+2 := by
    rw [normalized_left_count A x h0 hmin,he]
  exact second_deletion_gcd A B (y-x) k hk hc hBc hB0 hBy hBmin hBg hBd hcount

-- Lemma 12 in full, with C displayed inline and the exceptional family handled exactly.
private lemma four_new_branch (k : ℕ) (hH1 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card)) (hH2 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card)) (hH3 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card))
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l x y : ℕ) (hk : 10 ≤ k) (hc : A.card=k)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ a ∈ A, a ≤ l)
    (hx : 0 < x) (hxy : x < y) (hxA : x ∈ A) (hyA : y ∈ A)
    (hthird : x+y ∈ A) (hfourth : x+2*y ∈ A)
    (hprefix : ∀ a ∈ A, a < x+2*y → a=0 ∨ a=x ∨ a=y ∨ a=x+y)
    (hg : A.gcd id=1) (he : (A.erase 0 \ restrictedSumset (A.erase 0)).card=2)
    (hne : x ≠ 1 ∨ y ≠ 2)
    (hbranch : 1 < (((A.erase 0).erase x).image (fun a => a-y)).gcd id ∨ 2*k ≤ l-y+9) :
    3*k-7 ≤ (restrictedSumset A).card := by
  have hmin : ∀ a ∈ A.erase 0, x ≤ a := by
    intro a ha
    have ha0 := 𝒦 ha
    by_cases ht : a < x+2*y
    · rcases hprefix a (𝒣 ha) ht with hh | hh | hh | hh <;> omega
    · omega
  have hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a := by
    intro a ha han
    have ha0 := 𝒦 ha
    by_cases ht : a < x+2*y
    · rcases hprefix a (𝒣 ha) ht with hh | hh | hh | hh <;> omega
    · omega
  have hgen := (left_generated_iff A x y hxA hyA hx hxy hmin hnext).mp he
  rcases hbranch with hgC | hdiam
  · exact second_gcd_peeling A x y k (by omega) hc h0 hxA hyA hthird hx hxy hmin hnext hgen hg he hgC
  let B := (A.erase 0).image (fun a => a-x)
  let C := ((A.erase 0).erase x).image (fun a => a-y)
  by_cases hgC : 1 < C.gcd id
  · exact second_gcd_peeling A x y k (by omega) hc h0 hxA hyA hthird hx hxy hmin hnext hgen hg he hgC
  rcases H4Families.four_exposed_or_family A x y hx hxy h0 hxA hyA hthird hfourth hprefix hgen hg hne with hfamily | hnew
  · obtain ⟨m,hm,hA⟩ := hfamily
    have hh := H4Families.family_one m x y hm hx hxy
    rw [← hA] at hh
    omega
  have hxP : x ∈ A.erase 0 := 𝒤.mpr ⟨by omega,hxA⟩
  have hyP : y ∈ (A.erase 0).erase x := 𝒤.mpr
    ⟨by omega,𝒤.mpr ⟨by omega,hyA⟩⟩
  have hCmin : ∀ a ∈ (A.erase 0).erase x, y ≤ a :=
    fun a ha => hnext a (𝒣 ha) (𝒦 ha)
  have hCc : C.card=k-2 := by
    rw [normalize_card _ _ hCmin,𝒸 hxP,𝒸 h0,hc]
    omega
  have hlbig := hb (x+2*y) hfourth
  have hC0 : 0 ∈ C := 𝒜.mpr ⟨y,hyP,by omega⟩
  have hCL : l-y ∈ C := 𝒜.mpr
    ⟨l,𝒤.mpr ⟨by omega,𝒤.mpr ⟨by omega,hl⟩⟩,rfl⟩
  have hCb : ∀ a ∈ C, a ≤ l-y := by
    intro a ha
    obtain ⟨b,hbC,rfl⟩ := 𝒜.mp ha
    have hbA := 𝒣 (𝒣 hbC)
    have hh := hb b hbA
    omega
  have hCgpos := gcd_pos_of_pos_mem C (l-y) hCL (by omega)
  have hCg1 : C.gcd id=1 := by omega
  have hB0 : 0 ∈ B := 𝒜.mpr ⟨x,hxP,by omega⟩
  have hBmin : ∀ a ∈ B.erase 0, y-x ≤ a := by
    intro a ha
    have ha0 := 𝒦 ha
    obtain ⟨b,hbP,he⟩ := 𝒜.mp (𝒣 ha)
    have hbx := hmin b hbP
    have hbn : b ≠ x := by omega
    have hby := hnext b hbP hbn
    omega
  have hidentity := second_deletion_identity A x y (by omega) hmin hnext
  have hcountA := normalized_left_count A x h0 hmin
  rw [he] at hcountA
  have hcountB := normalized_left_count B (y-x) hB0 hBmin
  change (restrictedSumset B).card =
    (restrictedSumset ((((A.erase 0).image (fun a => a-x)).erase 0).image (fun a => a-(y-x)))).card + _ at hcountB
  rw [hidentity] at hcountB
  have htotal : (restrictedSumset C).card+6 ≤ (restrictedSumset A).card := by
    change (restrictedSumset A).card=(restrictedSumset B).card+2 at hcountA
    change (restrictedSumset B).card=(restrictedSumset C).card+_ at hcountB
    change 4 ≤ (B.erase 0 \ restrictedSumset (B.erase 0)).card at hnew
    omega
  exact four_new_sums k hH1 hH2 hH3 SmallerH4 A C (l-y) hk hCc hC0 hCL hCb hCg1 hdiam htotal

end H4Induction
namespace H4Overlap

open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2 H4Basic H4Induction

-- Lemma 26, with prefix and suffix cutoffs in value coordinates.
end H4Overlap
namespace H4Residual

open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2 H4Basic H4Induction

-- Lemma 23, exact loss for any deletion.
end H4Residual
namespace H4Residual
open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2 H4Basic H4Induction

private lemma counterexample_endpoints (k : ℕ) (hH1 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card)) (hH2 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card)) (hH3 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card))
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l x y u v : ℕ) (hk : 9 ≤ k) (hc : A.card=k)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ a ∈ A, a ≤ l)
    (hg : A.gcd id=1) (hdiam : 2*k ≤ l+2) (hsecond : 2*k ≤ v+4)
    (hxA : x ∈ A) (hyA : y ∈ A) (hx : 0 < x) (hxy : x < y)
    (hmin : ∀ a ∈ A.erase 0, x ≤ a)
    (hnext : ∀ a ∈ A.erase 0, a ≠ x → y ≤ a)
    (huA : u ∈ A.erase l) (hvA : v ∈ A.erase l) (huv : u < v) (hvl : v < l)
    (hmax : ∀ a ∈ A.erase l, a ≤ v)
    (hprev : ∀ a ∈ A.erase l, a ≠ v → a ≤ u)
    (hbad : (restrictedSumset A).card < 3*k-7) :
    2*k ≤ l-x+4 ∧
    ((A.erase 0).image (fun a => a-x)).gcd id=1 ∧
    (A.erase l).gcd id=1 ∧
    (A.erase 0 \ restrictedSumset (A.erase 0)).card=2 ∧
    ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card=2 := by
  have hxP : x ∈ A.erase 0 := 𝒤.mpr ⟨by omega,hxA⟩
  have hp := peeling k hH1 hH2 hH3 SmallerH4 A l x v hk hc h0 hl hb hg hdiam
    hxP hmin hvA hmax hsecond
  have hn : ¬ (l-x+5 ≤ 2*k ∨
      1 < ((A.erase 0).image (fun a => a-x)).gcd id ∨
      1 < (A.erase l).gcd id ∨
      3 ≤ (A.erase 0 \ restrictedSumset (A.erase 0)).card ∨
      3 ≤ ((A.erase l).image (fun a => l+a) \ restrictedSumset (A.erase l)).card) := by
    intro h
    have := hp h
    omega
  have hlower := left_exposure_ge_two A x y hxA hyA hx hxy hmin hnext
  have hupper := right_exposure_ge_two A l u v huA hvA huv hvl hmax hprev
  have hyl := hb y hyA
  have hBpos := gcd_pos_of_pos_mem ((A.erase 0).image (fun a => a-x)) (l-x)
    (𝒜.mpr ⟨l,𝒤.mpr ⟨by omega,hl⟩,rfl⟩) (by omega)
  have hQpos := gcd_pos_of_pos_mem (A.erase l) v hvA (by omega)
  omega

private lemma counterexample_fourth (k : ℕ) (hH1 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card)) (hH2 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card)) (hH3 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card))
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (A : Finset ℕ) (l x y : ℕ) (hk : 10 ≤ k) (hc : A.card=k)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ a ∈ A, a ≤ l)
    (hx : 0 < x) (hxy : x < y) (hxA : x ∈ A) (hyA : y ∈ A)
    (hthird : x+y ∈ A) (hfourth : x+2*y ∈ A)
    (hprefix : ∀ a ∈ A, a < x+2*y → a=0 ∨ a=x ∨ a=y ∨ a=x+y)
    (hg : A.gcd id=1) (he : (A.erase 0 \ restrictedSumset (A.erase 0)).card=2)
    (hne : x ≠ 1 ∨ y ≠ 2) (hbad : (restrictedSumset A).card < 3*k-7) :
    (((A.erase 0).erase x).image (fun a => a-y)).gcd id=1 ∧ l-y ≤ 2*k-10 := by
  have hn : ¬ (1 < (((A.erase 0).erase x).image (fun a => a-y)).gcd id ∨ 2*k ≤ l-y+9) := by
    intro h
    have hh := four_new_branch k hH1 hH2 hH3 SmallerH4 A l x y hk hc h0 hl hb hx hxy
      hxA hyA hthird hfourth hprefix hg he hne h
    omega
  have hpos := gcd_pos_of_pos_mem (((A.erase 0).erase x).image (fun a => a-y)) x
    (𝒜.mpr ⟨x+y,𝒤.mpr ⟨by omega,
      𝒤.mpr ⟨by omega,hthird⟩⟩,by omega⟩) hx
  omega

-- The numerical part of Lemma 27. The no-split condition is needed only at the first gap.
private lemma nonspecial_diameter (k l x y : ℕ) (hk : 12 ≤ k) (hx : 0 < x) (hxy : x < y)
    (hgap : y ≤ 2*x ∨ 2*y ≤ x+l)
    (hbranch : (x+2*y ≤ l ∧ l-y ≤ 2*k-10) ∨
      (2*x+y ≤ l ∧ (l-y ≤ 2*k-10 ∨ l-x-y ≤ 2*k-12))) :
    l ≤ 10*k-60 := by
  rcases hbranch with ⟨hf,ht⟩ | ⟨hf,ht | ht⟩ <;> omega

private lemma generated_fibonacci (a : ℕ → ℕ) (k : ℕ)
    (h1 : a 1 ≤ 2) (h2 : a 2 ≤ 3)
    (hgen : ∀ r, 3 ≤ r → r < k → a r ≤ a (r-1)+a (r-2)) :
    ∀ r, 1 ≤ r → r < k → a r ≤ Nat.fib (r+2) := by
  intro r
  induction r using 𝓮 with
  | h r ih =>
    intro hr hrk
    by_cases hr1 : r=1
    · subst r
      exact h1
    by_cases hr2 : r=2
    · subst r
      exact h2
    have hprev := ih (r-1) (by omega) (by omega) (by omega)
    have hprev2 := ih (r-2) (by omega) (by omega) (by omega)
    have hg := hgen r (by omega) hrk
    have he1 : r-1+2=r+1 := by omega
    have he2 : r-2+2=r := by omega
    rw [he1] at hprev
    rw [he2] at hprev2
    rw [𝔁]
    omega

private lemma linear_le_fibonacci (k : ℕ) (hk : 12 ≤ k) : 10*k-60 ≤ Nat.fib (k+1) := by
  induction k, hk using 𝓨 with
  | base => decide
  | succ k hk ih =>
    have hm := Nat.fib_mono hk
    have hsmall : 10 ≤ Nat.fib 12 := by decide
    change 10*(k+1)-60 ≤ Nat.fib (k+2)
    rw [𝔁]
    omega

private lemma c12_diameter (a : ℕ → ℕ) (k l : ℕ) (hk : 12 ≤ k) (hl : a (k-1)=l)
    (hgen : ∀ r, 3 ≤ r → r < k → a r ≤ a (r-1)+a (r-2))
    (hseed : (a 1 ≤ 2 ∧ a 2 ≤ 3) ∨ l ≤ 10*k-60) :
    l ≤ Nat.fib (k+1) := by
  rcases hseed with ⟨h1,h2⟩ | hsmall
  · have h := generated_fibonacci a k h1 h2 hgen (k-1) (by omega) (by omega)
    have he : k-1+2=k+1 := by omega
    simpa only [hl,he] using h
  · exact hsmall.trans (linear_le_fibonacci k hk)

end H4Residual
namespace H4Residual
open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2 H4Basic H4Induction

private lemma coprime_not_triple (x y : ℕ) (hcop : Nat.gcd x y=1)
    (hne : x ≠ 1 ∨ y ≠ 3) : y ≠ 3*x := by
  intro he
  have hd : x ∣ Nat.gcd x y := 𝓪 dvd_rfl (by rw [he]; exact dvd_mul_left x 3)
  rw [hcop] at hd
  have hx : x=1 := 𝓆 hd
  rcases hne with h | h <;> omega

private lemma coprime_three_two (x y : ℕ) (hx : 0 < x) (hxy : x < y)
    (hcop : Nat.gcd x y=1) (he : 3*x=2*y) : x=2 ∧ y=3 := by
  have hd : x ∣ 2*y := by rw [← he]; exact dvd_mul_left x 3
  have hd2 : x ∣ 2 := (show Nat.Coprime x y from hcop).dvd_of_dvd_mul_right hd
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd2
  omega

set_option maxHeartbeats 2000000 in
private lemma three_generation_first_seven (a : ℕ → ℕ) (k x y : ℕ) (hk : 7 ≤ k)
    (hx : 0 < x) (hxy : x < y) (hcop : Nat.gcd x y=1)
    (hne2 : x ≠ 1 ∨ y ≠ 2) (hne3 : x ≠ 1 ∨ y ≠ 3)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (h45 : a 4<a 5) (h56 : a 5<a 6)
    (hA : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s<k → ∃ p q, 1<p ∧ p<q ∧ q<s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s<k → ∃ p q, 2<p ∧ p<q ∧ q<s ∧ a s+y=a p+a q) :
    a 5=x+2*y ∧ (a 6=2*(x+y) ∨ (x=2 ∧ y=3 ∧ a 6=9)) := by
  have hn2 := H4Families.coprime_not_double x y hcop hne2
  have hn3 := coprime_not_triple x y hcop hne3
  have hb5 : a 5=2*y ∨ a 5=x+2*y ∨ a 5=2*(x+y) := by
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hB 5 (by omega) (by omega)
    have hpU : p ≤ 3 := by omega
    have hqL : 3 ≤ q := by omega
    interval_cases p <;> interval_cases q <;> simp only [h1,h2,h3,h4] at he <;> omega
  have ha5 : a 5=3*x+y ∨ a 5=x+2*y ∨ a 5=2*x+2*y ∨ a 5=3*x+2*y := by
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hA 5 (by omega) (by omega)
    clear hb5
    have hpU : p ≤ 3 := by omega
    have hqL : 2 ≤ q := by omega
    interval_cases p <;> interval_cases q <;> simp only [h1,h2,h3,h4] at he <;> omega
  have h5 : a 5=x+2*y ∨ a 5=2*(x+y) := by omega
  clear hb5 ha5
  have hc6 : a 6=3*x+y ∨ a 6=a 5+x ∨ a 6=a 5+2*x := by
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hC 6 (by omega) (by omega)
    clear h5
    have hpU : p ≤ 4 := by omega
    have hqL : 4 ≤ q := by omega
    interval_cases p <;> interval_cases q <;> simp only [h1,h2,h3,h4] at he <;> omega
  have hb6 : a 6=2*y ∨ a 6=x+2*y ∨ a 6=a 5+y-x ∨
      a 6=2*x+2*y ∨ a 6=a 5+y ∨ a 6=a 5+x+y := by
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hB 6 (by omega) (by omega)
    clear h5 hc6
    have hpU : p ≤ 4 := by omega
    have hqL : 3 ≤ q := by omega
    interval_cases p <;> interval_cases q <;> simp only [h1,h2,h3,h4] at he <;> omega
  have h5' : a 5=x+2*y := by omega
  refine ⟨h5',?_⟩
  by_cases h6 : a 6=2*(x+y)
  · exact Or.inl h6
  · have he : 3*x=2*y := by omega
    have hseed := coprime_three_two x y hx hxy hcop he
    exact Or.inr ⟨hseed.1,hseed.2,by omega⟩

end H4Residual
namespace H4Residual

private lemma coefficient_generation (C S : List (ℕ × ℕ)) (a : ℕ → ℕ)
    (x y n o z : ℕ)
    (hv : ∀ i, o < i → i < n → ∃ c ∈ C, a i=c.1*x+c.2*y)
    (hs : ∀ i j, i < j → j < n → a i < a j)
    (hz : ∃ p q, o < p ∧ p < q ∧ q < n ∧ z=a p+a q)
    (hc : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → (c.1+d.1,c.2+d.2) ∈ S) :
    z ∈ S.map (fun c => c.1*x+c.2*y) := by
  obtain ⟨p,q,hp,hpq,hq,he⟩ := hz
  obtain ⟨c,hcC,hep⟩ := hv p hp (by omega)
  obtain ⟨d,hdC,heq⟩ := hv q (by omega) hq
  have hcd : c ≠ d := by
    intro hh
    have hlt := hs p q hpq hq
    subst d
    omega
  refine 𝒳.mpr ⟨(c.1+d.1,c.2+d.2),hc c hcC d hdC hcd,?_⟩
  dsimp only
  rw [𝔈,𝔈]
  omega

set_option maxHeartbeats 2000000 in
private lemma regular_step_7 (a : ℕ → ℕ) (k x y : ℕ)
    (hx : 0  <  x) (hxy : x  <  y) (hn2 : y ≠ 2*x) (hn3 : y ≠ 3*x)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (h5 : a 5=x+2*y) (h6 : a 6=2*(x+y))
    (hstrict : ∀ i j, i < j → j < k → a i < a j)
    (hA : ∀ s, 3 ≤ s → s < k → ∃ p q, 0 < p ∧ p < q ∧ q < s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s < k → ∃ p q, 1 < p ∧ p < q ∧ q < s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s < k → ∃ p q, 2 < p ∧ p < q ∧ q < s ∧ a s+y=a p+a q)
    (h7k : 7 < k) : a 7=3*(x+y) := by
  have hlt := hstrict 6 7 (by omega) h7k
  rw [h6] at hlt
  have hsA : a 7=1*x+1*y ∨ a 7=1*x+2*y ∨ a 7=1*x+3*y ∨ a 7=2*x+1*y ∨ a 7=2*x+2*y ∨ a 7=2*x+3*y ∨ a 7=3*x+1*y ∨ a 7=3*x+2*y ∨ a 7=3*x+3*y ∨ a 7=3*x+4*y ∨ a 7=4*x+3*y := by
    have hv : ∀ i, 0 < i → i < 7 → ∃ c ∈ ([(1,0),(0,1),(1,1),(2,1),(1,2),(2,2)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(1,0),by decide,by dsimp only; clear * - h1; omega⟩
      · exact ⟨(0,1),by decide,by dsimp only; clear * - h2; omega⟩
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
    have hh := coefficient_generation [(1,0),(0,1),(1,1),(2,1),(1,2),(2,2)] [(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3),(3,4),(4,3)] a x y 7 0 (a 7) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hA 7 (by omega) h7k) (by decide +kernel)
    simpa only [𝒿,𝒩,𝒨,or_false,Prod.fst,Prod.snd] using hh
  have hsB : a 7+x=1*x+2*y ∨ a 7+x=1*x+3*y ∨ a 7+x=2*x+2*y ∨ a 7+x=2*x+3*y ∨ a 7+x=3*x+2*y ∨ a 7+x=3*x+3*y ∨ a 7+x=3*x+4*y ∨ a 7+x=4*x+3*y := by
    clear hsA
    have hv : ∀ i, 1 < i → i < 7 → ∃ c ∈ ([(0,1),(1,1),(2,1),(1,2),(2,2)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(0,1),by decide,by dsimp only; clear * - h2; omega⟩
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
    have hh := coefficient_generation [(0,1),(1,1),(2,1),(1,2),(2,2)] [(1,2),(1,3),(2,2),(2,3),(3,2),(3,3),(3,4),(4,3)] a x y 7 1 (a 7+x) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hB 7 (by omega) h7k) (by decide +kernel)
    simpa only [𝒿,𝒩,𝒨,or_false,Prod.fst,Prod.snd] using hh
  have hsC : a 7+y=2*x+3*y ∨ a 7+y=3*x+2*y ∨ a 7+y=3*x+3*y ∨ a 7+y=3*x+4*y ∨ a 7+y=4*x+3*y := by
    clear hsA hsB
    have hv : ∀ i, 2 < i → i < 7 → ∃ c ∈ ([(1,1),(2,1),(1,2),(2,2)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
    have hh := coefficient_generation [(1,1),(2,1),(1,2),(2,2)] [(2,3),(3,2),(3,3),(3,4),(4,3)] a x y 7 2 (a 7+y) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hC 7 (by omega) h7k) (by decide +kernel)
    simpa only [𝒿,𝒩,𝒨,or_false,Prod.fst,Prod.snd] using hh
  clear * - hx hxy hn2 hn3 hlt hsA hsB hsC
  rcases hsA with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · rcases hsC with hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn3
      linarith only [hh, hc]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · rcases hsC with hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · rcases hsB with hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn3
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · clear * - hh
    omega
  · rcases hsC with hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]


set_option maxHeartbeats 2000000 in
private lemma regular_step_8 (a : ℕ → ℕ) (k x y : ℕ)
    (hx : 0  <  x) (hxy : x  <  y) (hn2 : y ≠ 2*x) (hn3 : y ≠ 3*x)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (h5 : a 5=x+2*y) (h6 : a 6=2*(x+y))
    (e7 : a 7=3*(x+y))
    (hstrict : ∀ i j, i < j → j < k → a i < a j)
    (hA : ∀ s, 3 ≤ s → s < k → ∃ p q, 0 < p ∧ p < q ∧ q < s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s < k → ∃ p q, 1 < p ∧ p < q ∧ q < s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s < k → ∃ p q, 2 < p ∧ p < q ∧ q < s ∧ a s+y=a p+a q)
    (h8k : 8 < k) : a 8=4*(x+y) := by
  have hlt := hstrict 7 8 (by omega) h8k
  rw [e7] at hlt
  have hsA : a 8=1*x+1*y ∨ a 8=1*x+2*y ∨ a 8=1*x+3*y ∨ a 8=2*x+1*y ∨ a 8=2*x+2*y ∨ a 8=2*x+3*y ∨ a 8=3*x+1*y ∨ a 8=3*x+2*y ∨ a 8=3*x+3*y ∨ a 8=3*x+4*y ∨ a 8=4*x+3*y ∨ a 8=4*x+4*y ∨ a 8=4*x+5*y ∨ a 8=5*x+4*y ∨ a 8=5*x+5*y := by
    have hv : ∀ i, 0 < i → i < 8 → ∃ c ∈ ([(1,0),(0,1),(1,1),(2,1),(1,2),(2,2),(3,3)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(1,0),by decide,by dsimp only; clear * - h1; omega⟩
      · exact ⟨(0,1),by decide,by dsimp only; clear * - h2; omega⟩
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
    have hh := coefficient_generation [(1,0),(0,1),(1,1),(2,1),(1,2),(2,2),(3,3)] [(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5)] a x y 8 0 (a 8) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hA 8 (by omega) h8k) (by decide +kernel)
    simpa only [𝒿,𝒩,𝒨,or_false,Prod.fst,Prod.snd] using hh
  have hsB : a 8+x=1*x+2*y ∨ a 8+x=1*x+3*y ∨ a 8+x=2*x+2*y ∨ a 8+x=2*x+3*y ∨ a 8+x=3*x+2*y ∨ a 8+x=3*x+3*y ∨ a 8+x=3*x+4*y ∨ a 8+x=4*x+3*y ∨ a 8+x=4*x+4*y ∨ a 8+x=4*x+5*y ∨ a 8+x=5*x+4*y ∨ a 8+x=5*x+5*y := by
    clear hsA
    have hv : ∀ i, 1 < i → i < 8 → ∃ c ∈ ([(0,1),(1,1),(2,1),(1,2),(2,2),(3,3)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(0,1),by decide,by dsimp only; clear * - h2; omega⟩
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
    have hh := coefficient_generation [(0,1),(1,1),(2,1),(1,2),(2,2),(3,3)] [(1,2),(1,3),(2,2),(2,3),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5)] a x y 8 1 (a 8+x) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hB 8 (by omega) h8k) (by decide +kernel)
    simpa only [𝒿,𝒩,𝒨,or_false,Prod.fst,Prod.snd] using hh
  have hsC : a 8+y=2*x+3*y ∨ a 8+y=3*x+2*y ∨ a 8+y=3*x+3*y ∨ a 8+y=3*x+4*y ∨ a 8+y=4*x+3*y ∨ a 8+y=4*x+4*y ∨ a 8+y=4*x+5*y ∨ a 8+y=5*x+4*y ∨ a 8+y=5*x+5*y := by
    clear hsA hsB
    have hv : ∀ i, 2 < i → i < 8 → ∃ c ∈ ([(1,1),(2,1),(1,2),(2,2),(3,3)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
    have hh := coefficient_generation [(1,1),(2,1),(1,2),(2,2),(3,3)] [(2,3),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5)] a x y 8 2 (a 8+y) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hC 8 (by omega) h8k) (by decide +kernel)
    simpa only [𝒿,𝒩,𝒨,or_false,Prod.fst,Prod.snd] using hh
  clear * - hx hxy hn2 hn3 hlt hsA hsB hsC
  rcases hsA with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsB with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · clear * - hh
    omega
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsB with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]


set_option maxHeartbeats 2000000 in
private lemma regular_step_9 (a : ℕ → ℕ) (k x y : ℕ)
    (hx : 0  <  x) (hxy : x  <  y) (hn2 : y ≠ 2*x) (hn3 : y ≠ 3*x)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (h5 : a 5=x+2*y) (h6 : a 6=2*(x+y))
    (e7 : a 7=3*(x+y))
    (e8 : a 8=4*(x+y))
    (hstrict : ∀ i j, i < j → j < k → a i < a j)
    (hA : ∀ s, 3 ≤ s → s < k → ∃ p q, 0 < p ∧ p < q ∧ q < s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s < k → ∃ p q, 1 < p ∧ p < q ∧ q < s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s < k → ∃ p q, 2 < p ∧ p < q ∧ q < s ∧ a s+y=a p+a q)
    (h9k : 9 < k) : a 9=5*(x+y) := by
  have hlt := hstrict 8 9 (by omega) h9k
  rw [e8] at hlt
  have hsA : a 9=1*x+1*y ∨ a 9=1*x+2*y ∨ a 9=1*x+3*y ∨ a 9=2*x+1*y ∨ a 9=2*x+2*y ∨ a 9=2*x+3*y ∨ a 9=3*x+1*y ∨ a 9=3*x+2*y ∨ a 9=3*x+3*y ∨ a 9=3*x+4*y ∨ a 9=4*x+3*y ∨ a 9=4*x+4*y ∨ a 9=4*x+5*y ∨ a 9=5*x+4*y ∨ a 9=5*x+5*y ∨ a 9=5*x+6*y ∨ a 9=6*x+5*y ∨ a 9=6*x+6*y ∨ a 9=7*x+7*y := by
    have hv : ∀ i, 0 < i → i < 9 → ∃ c ∈ ([(1,0),(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(1,0),by decide,by dsimp only; clear * - h1; omega⟩
      · exact ⟨(0,1),by decide,by dsimp only; clear * - h2; omega⟩
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
      · exact ⟨(4,4),by decide,by dsimp only; clear * - e8; omega⟩
    have hh := coefficient_generation [(1,0),(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4)] [(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5),(5,6),(6,5),(6,6),(7,7)] a x y 9 0 (a 9) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hA 9 (by omega) h9k) (by decide +kernel)
    simpa only [𝒿,𝒩,𝒨,or_false,Prod.fst,Prod.snd] using hh
  have hsB : a 9+x=1*x+2*y ∨ a 9+x=1*x+3*y ∨ a 9+x=2*x+2*y ∨ a 9+x=2*x+3*y ∨ a 9+x=3*x+2*y ∨ a 9+x=3*x+3*y ∨ a 9+x=3*x+4*y ∨ a 9+x=4*x+3*y ∨ a 9+x=4*x+4*y ∨ a 9+x=4*x+5*y ∨ a 9+x=5*x+4*y ∨ a 9+x=5*x+5*y ∨ a 9+x=5*x+6*y ∨ a 9+x=6*x+5*y ∨ a 9+x=6*x+6*y ∨ a 9+x=7*x+7*y := by
    clear hsA
    have hv : ∀ i, 1 < i → i < 9 → ∃ c ∈ ([(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(0,1),by decide,by dsimp only; clear * - h2; omega⟩
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
      · exact ⟨(4,4),by decide,by dsimp only; clear * - e8; omega⟩
    have hh := coefficient_generation [(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4)] [(1,2),(1,3),(2,2),(2,3),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5),(5,6),(6,5),(6,6),(7,7)] a x y 9 1 (a 9+x) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hB 9 (by omega) h9k) (by decide +kernel)
    simpa only [𝒿,𝒩,𝒨,or_false,Prod.fst,Prod.snd] using hh
  have hsC : a 9+y=2*x+3*y ∨ a 9+y=3*x+2*y ∨ a 9+y=3*x+3*y ∨ a 9+y=3*x+4*y ∨ a 9+y=4*x+3*y ∨ a 9+y=4*x+4*y ∨ a 9+y=4*x+5*y ∨ a 9+y=5*x+4*y ∨ a 9+y=5*x+5*y ∨ a 9+y=5*x+6*y ∨ a 9+y=6*x+5*y ∨ a 9+y=6*x+6*y ∨ a 9+y=7*x+7*y := by
    clear hsA hsB
    have hv : ∀ i, 2 < i → i < 9 → ∃ c ∈ ([(1,1),(2,1),(1,2),(2,2),(3,3),(4,4)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
      · exact ⟨(4,4),by decide,by dsimp only; clear * - e8; omega⟩
    have hh := coefficient_generation [(1,1),(2,1),(1,2),(2,2),(3,3),(4,4)] [(2,3),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5),(5,6),(6,5),(6,6),(7,7)] a x y 9 2 (a 9+y) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hC 9 (by omega) h9k) (by decide +kernel)
    simpa only [𝒿,𝒩,𝒨,or_false,Prod.fst,Prod.snd] using hh
  clear * - hx hxy hn2 hn3 hlt hsA hsB hsC
  rcases hsA with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsB with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · clear * - hh
    omega
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsB with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]


set_option maxHeartbeats 2000000 in
private lemma regular_step_10 (a : ℕ → ℕ) (k x y : ℕ)
    (hx : 0  <  x) (hxy : x  <  y) (hn2 : y ≠ 2*x) (hn3 : y ≠ 3*x)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (h5 : a 5=x+2*y) (h6 : a 6=2*(x+y))
    (e7 : a 7=3*(x+y))
    (e8 : a 8=4*(x+y))
    (e9 : a 9=5*(x+y))
    (hstrict : ∀ i j, i < j → j < k → a i < a j)
    (hA : ∀ s, 3 ≤ s → s < k → ∃ p q, 0 < p ∧ p < q ∧ q < s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s < k → ∃ p q, 1 < p ∧ p < q ∧ q < s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s < k → ∃ p q, 2 < p ∧ p < q ∧ q < s ∧ a s+y=a p+a q)
    (h10k : 10 < k) : a 10=6*(x+y) := by
  have hlt := hstrict 9 10 (by omega) h10k
  rw [e9] at hlt
  have hsA : a 10=1*x+1*y ∨ a 10=1*x+2*y ∨ a 10=1*x+3*y ∨ a 10=2*x+1*y ∨ a 10=2*x+2*y ∨ a 10=2*x+3*y ∨ a 10=3*x+1*y ∨ a 10=3*x+2*y ∨ a 10=3*x+3*y ∨ a 10=3*x+4*y ∨ a 10=4*x+3*y ∨ a 10=4*x+4*y ∨ a 10=4*x+5*y ∨ a 10=5*x+4*y ∨ a 10=5*x+5*y ∨ a 10=5*x+6*y ∨ a 10=6*x+5*y ∨ a 10=6*x+6*y ∨ a 10=6*x+7*y ∨ a 10=7*x+6*y ∨ a 10=7*x+7*y ∨ a 10=8*x+8*y ∨ a 10=9*x+9*y := by
    have hv : ∀ i, 0 < i → i < 10 → ∃ c ∈ ([(1,0),(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(1,0),by decide,by dsimp only; clear * - h1; omega⟩
      · exact ⟨(0,1),by decide,by dsimp only; clear * - h2; omega⟩
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
      · exact ⟨(4,4),by decide,by dsimp only; clear * - e8; omega⟩
      · exact ⟨(5,5),by decide,by dsimp only; clear * - e9; omega⟩
    have hh := coefficient_generation [(1,0),(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5)] [(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5),(5,6),(6,5),(6,6),(6,7),(7,6),(7,7),(8,8),(9,9)] a x y 10 0 (a 10) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hA 10 (by omega) h10k) (by decide +kernel)
    simpa only [𝒿,𝒩,𝒨,or_false,Prod.fst,Prod.snd] using hh
  have hsB : a 10+x=1*x+2*y ∨ a 10+x=1*x+3*y ∨ a 10+x=2*x+2*y ∨ a 10+x=2*x+3*y ∨ a 10+x=3*x+2*y ∨ a 10+x=3*x+3*y ∨ a 10+x=3*x+4*y ∨ a 10+x=4*x+3*y ∨ a 10+x=4*x+4*y ∨ a 10+x=4*x+5*y ∨ a 10+x=5*x+4*y ∨ a 10+x=5*x+5*y ∨ a 10+x=5*x+6*y ∨ a 10+x=6*x+5*y ∨ a 10+x=6*x+6*y ∨ a 10+x=6*x+7*y ∨ a 10+x=7*x+6*y ∨ a 10+x=7*x+7*y ∨ a 10+x=8*x+8*y ∨ a 10+x=9*x+9*y := by
    clear hsA
    have hv : ∀ i, 1 < i → i < 10 → ∃ c ∈ ([(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(0,1),by decide,by dsimp only; clear * - h2; omega⟩
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
      · exact ⟨(4,4),by decide,by dsimp only; clear * - e8; omega⟩
      · exact ⟨(5,5),by decide,by dsimp only; clear * - e9; omega⟩
    have hh := coefficient_generation [(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5)] [(1,2),(1,3),(2,2),(2,3),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5),(5,6),(6,5),(6,6),(6,7),(7,6),(7,7),(8,8),(9,9)] a x y 10 1 (a 10+x) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hB 10 (by omega) h10k) (by decide +kernel)
    simpa only [𝒿,𝒩,𝒨,or_false,Prod.fst,Prod.snd] using hh
  have hsC : a 10+y=2*x+3*y ∨ a 10+y=3*x+2*y ∨ a 10+y=3*x+3*y ∨ a 10+y=3*x+4*y ∨ a 10+y=4*x+3*y ∨ a 10+y=4*x+4*y ∨ a 10+y=4*x+5*y ∨ a 10+y=5*x+4*y ∨ a 10+y=5*x+5*y ∨ a 10+y=5*x+6*y ∨ a 10+y=6*x+5*y ∨ a 10+y=6*x+6*y ∨ a 10+y=6*x+7*y ∨ a 10+y=7*x+6*y ∨ a 10+y=7*x+7*y ∨ a 10+y=8*x+8*y ∨ a 10+y=9*x+9*y := by
    clear hsA hsB
    have hv : ∀ i, 2 < i → i < 10 → ∃ c ∈ ([(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
      · exact ⟨(4,4),by decide,by dsimp only; clear * - e8; omega⟩
      · exact ⟨(5,5),by decide,by dsimp only; clear * - e9; omega⟩
    have hh := coefficient_generation [(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5)] [(2,3),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5),(5,6),(6,5),(6,6),(6,7),(7,6),(7,7),(8,8),(9,9)] a x y 10 2 (a 10+y) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hC 10 (by omega) h10k) (by decide +kernel)
    simpa only [𝒿,𝒩,𝒨,or_false,Prod.fst,Prod.snd] using hh
  clear * - hx hxy hn2 hn3 hlt hsA hsB hsC
  rcases hsA with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsB with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · clear * - hh
    omega
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsB with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]


set_option maxHeartbeats 2000000 in
private lemma regular_step_11 (a : ℕ → ℕ) (k x y : ℕ)
    (hx : 0  <  x) (hxy : x  <  y) (hn2 : y ≠ 2*x) (hn3 : y ≠ 3*x)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (h5 : a 5=x+2*y) (h6 : a 6=2*(x+y))
    (e7 : a 7=3*(x+y))
    (e8 : a 8=4*(x+y))
    (e9 : a 9=5*(x+y))
    (e10 : a 10=6*(x+y))
    (hstrict : ∀ i j, i < j → j < k → a i < a j)
    (hA : ∀ s, 3 ≤ s → s < k → ∃ p q, 0 < p ∧ p < q ∧ q < s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s < k → ∃ p q, 1 < p ∧ p < q ∧ q < s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s < k → ∃ p q, 2 < p ∧ p < q ∧ q < s ∧ a s+y=a p+a q)
    (h11k : 11 < k) : a 11=7*(x+y) := by
  have hlt := hstrict 10 11 (by omega) h11k
  rw [e10] at hlt
  have hsA : a 11=1*x+1*y ∨ a 11=1*x+2*y ∨ a 11=1*x+3*y ∨ a 11=2*x+1*y ∨ a 11=2*x+2*y ∨ a 11=2*x+3*y ∨ a 11=3*x+1*y ∨ a 11=3*x+2*y ∨ a 11=3*x+3*y ∨ a 11=3*x+4*y ∨ a 11=4*x+3*y ∨ a 11=4*x+4*y ∨ a 11=4*x+5*y ∨ a 11=5*x+4*y ∨ a 11=5*x+5*y ∨ a 11=5*x+6*y ∨ a 11=6*x+5*y ∨ a 11=6*x+6*y ∨ a 11=6*x+7*y ∨ a 11=7*x+6*y ∨ a 11=7*x+7*y ∨ a 11=7*x+8*y ∨ a 11=8*x+7*y ∨ a 11=8*x+8*y ∨ a 11=9*x+9*y ∨ a 11=10*x+10*y ∨ a 11=11*x+11*y := by
    have hv : ∀ i, 0 < i → i < 11 → ∃ c ∈ ([(1,0),(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5),(6,6)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(1,0),by decide,by dsimp only; clear * - h1; omega⟩
      · exact ⟨(0,1),by decide,by dsimp only; clear * - h2; omega⟩
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
      · exact ⟨(4,4),by decide,by dsimp only; clear * - e8; omega⟩
      · exact ⟨(5,5),by decide,by dsimp only; clear * - e9; omega⟩
      · exact ⟨(6,6),by decide,by dsimp only; clear * - e10; omega⟩
    have hh := coefficient_generation [(1,0),(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5),(6,6)] [(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5),(5,6),(6,5),(6,6),(6,7),(7,6),(7,7),(7,8),(8,7),(8,8),(9,9),(10,10),(11,11)] a x y 11 0 (a 11) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hA 11 (by omega) h11k) (by decide +kernel)
    simpa only [𝒿,𝒩,𝒨,or_false,Prod.fst,Prod.snd] using hh
  have hsB : a 11+x=1*x+2*y ∨ a 11+x=1*x+3*y ∨ a 11+x=2*x+2*y ∨ a 11+x=2*x+3*y ∨ a 11+x=3*x+2*y ∨ a 11+x=3*x+3*y ∨ a 11+x=3*x+4*y ∨ a 11+x=4*x+3*y ∨ a 11+x=4*x+4*y ∨ a 11+x=4*x+5*y ∨ a 11+x=5*x+4*y ∨ a 11+x=5*x+5*y ∨ a 11+x=5*x+6*y ∨ a 11+x=6*x+5*y ∨ a 11+x=6*x+6*y ∨ a 11+x=6*x+7*y ∨ a 11+x=7*x+6*y ∨ a 11+x=7*x+7*y ∨ a 11+x=7*x+8*y ∨ a 11+x=8*x+7*y ∨ a 11+x=8*x+8*y ∨ a 11+x=9*x+9*y ∨ a 11+x=10*x+10*y ∨ a 11+x=11*x+11*y := by
    clear hsA
    have hv : ∀ i, 1 < i → i < 11 → ∃ c ∈ ([(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5),(6,6)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(0,1),by decide,by dsimp only; clear * - h2; omega⟩
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
      · exact ⟨(4,4),by decide,by dsimp only; clear * - e8; omega⟩
      · exact ⟨(5,5),by decide,by dsimp only; clear * - e9; omega⟩
      · exact ⟨(6,6),by decide,by dsimp only; clear * - e10; omega⟩
    have hh := coefficient_generation [(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5),(6,6)] [(1,2),(1,3),(2,2),(2,3),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5),(5,6),(6,5),(6,6),(6,7),(7,6),(7,7),(7,8),(8,7),(8,8),(9,9),(10,10),(11,11)] a x y 11 1 (a 11+x) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hB 11 (by omega) h11k) (by decide +kernel)
    simpa only [𝒿,𝒩,𝒨,or_false,Prod.fst,Prod.snd] using hh
  have hsC : a 11+y=2*x+3*y ∨ a 11+y=3*x+2*y ∨ a 11+y=3*x+3*y ∨ a 11+y=3*x+4*y ∨ a 11+y=4*x+3*y ∨ a 11+y=4*x+4*y ∨ a 11+y=4*x+5*y ∨ a 11+y=5*x+4*y ∨ a 11+y=5*x+5*y ∨ a 11+y=5*x+6*y ∨ a 11+y=6*x+5*y ∨ a 11+y=6*x+6*y ∨ a 11+y=6*x+7*y ∨ a 11+y=7*x+6*y ∨ a 11+y=7*x+7*y ∨ a 11+y=7*x+8*y ∨ a 11+y=8*x+7*y ∨ a 11+y=8*x+8*y ∨ a 11+y=9*x+9*y ∨ a 11+y=10*x+10*y ∨ a 11+y=11*x+11*y := by
    clear hsA hsB
    have hv : ∀ i, 2 < i → i < 11 → ∃ c ∈ ([(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5),(6,6)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
      · exact ⟨(4,4),by decide,by dsimp only; clear * - e8; omega⟩
      · exact ⟨(5,5),by decide,by dsimp only; clear * - e9; omega⟩
      · exact ⟨(6,6),by decide,by dsimp only; clear * - e10; omega⟩
    have hh := coefficient_generation [(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5),(6,6)] [(2,3),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5),(5,6),(6,5),(6,6),(6,7),(7,6),(7,7),(7,8),(8,7),(8,8),(9,9),(10,10),(11,11)] a x y 11 2 (a 11+y) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hC 11 (by omega) h11k) (by decide +kernel)
    simpa only [𝒿,𝒩,𝒨,or_false,Prod.fst,Prod.snd] using hh
  clear * - hx hxy hn2 hn3 hlt hsA hsB hsC
  rcases hsA with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsB with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · clear * - hh
    omega
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsB with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]


set_option maxHeartbeats 2000000 in
private lemma regular_step_12 (a : ℕ → ℕ) (k x y : ℕ)
    (hx : 0  <  x) (hxy : x  <  y) (hn2 : y ≠ 2*x) (hn3 : y ≠ 3*x)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (h5 : a 5=x+2*y) (h6 : a 6=2*(x+y))
    (e7 : a 7=3*(x+y))
    (e8 : a 8=4*(x+y))
    (e9 : a 9=5*(x+y))
    (e10 : a 10=6*(x+y))
    (e11 : a 11=7*(x+y))
    (hstrict : ∀ i j, i < j → j < k → a i < a j)
    (hA : ∀ s, 3 ≤ s → s < k → ∃ p q, 0 < p ∧ p < q ∧ q < s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s < k → ∃ p q, 1 < p ∧ p < q ∧ q < s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s < k → ∃ p q, 2 < p ∧ p < q ∧ q < s ∧ a s+y=a p+a q)
    (h12k : 12 < k) : a 12=8*(x+y) := by
  have hlt := hstrict 11 12 (by omega) h12k
  rw [e11] at hlt
  have hsA : a 12=1*x+1*y ∨ a 12=1*x+2*y ∨ a 12=1*x+3*y ∨ a 12=2*x+1*y ∨ a 12=2*x+2*y ∨ a 12=2*x+3*y ∨ a 12=3*x+1*y ∨ a 12=3*x+2*y ∨ a 12=3*x+3*y ∨ a 12=3*x+4*y ∨ a 12=4*x+3*y ∨ a 12=4*x+4*y ∨ a 12=4*x+5*y ∨ a 12=5*x+4*y ∨ a 12=5*x+5*y ∨ a 12=5*x+6*y ∨ a 12=6*x+5*y ∨ a 12=6*x+6*y ∨ a 12=6*x+7*y ∨ a 12=7*x+6*y ∨ a 12=7*x+7*y ∨ a 12=7*x+8*y ∨ a 12=8*x+7*y ∨ a 12=8*x+8*y ∨ a 12=8*x+9*y ∨ a 12=9*x+8*y ∨ a 12=9*x+9*y ∨ a 12=10*x+10*y ∨ a 12=11*x+11*y ∨ a 12=12*x+12*y ∨ a 12=13*x+13*y := by
    have hv : ∀ i, 0 < i → i < 12 → ∃ c ∈ ([(1,0),(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(1,0),by decide,by dsimp only; clear * - h1; omega⟩
      · exact ⟨(0,1),by decide,by dsimp only; clear * - h2; omega⟩
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
      · exact ⟨(4,4),by decide,by dsimp only; clear * - e8; omega⟩
      · exact ⟨(5,5),by decide,by dsimp only; clear * - e9; omega⟩
      · exact ⟨(6,6),by decide,by dsimp only; clear * - e10; omega⟩
      · exact ⟨(7,7),by decide,by dsimp only; clear * - e11; omega⟩
    have hh := coefficient_generation [(1,0),(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7)] [(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5),(5,6),(6,5),(6,6),(6,7),(7,6),(7,7),(7,8),(8,7),(8,8),(8,9),(9,8),(9,9),(10,10),(11,11),(12,12),(13,13)] a x y 12 0 (a 12) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hA 12 (by omega) h12k) (by decide +kernel)
    simpa only [𝒿,𝒩,𝒨,or_false,Prod.fst,Prod.snd] using hh
  have hsB : a 12+x=1*x+2*y ∨ a 12+x=1*x+3*y ∨ a 12+x=2*x+2*y ∨ a 12+x=2*x+3*y ∨ a 12+x=3*x+2*y ∨ a 12+x=3*x+3*y ∨ a 12+x=3*x+4*y ∨ a 12+x=4*x+3*y ∨ a 12+x=4*x+4*y ∨ a 12+x=4*x+5*y ∨ a 12+x=5*x+4*y ∨ a 12+x=5*x+5*y ∨ a 12+x=5*x+6*y ∨ a 12+x=6*x+5*y ∨ a 12+x=6*x+6*y ∨ a 12+x=6*x+7*y ∨ a 12+x=7*x+6*y ∨ a 12+x=7*x+7*y ∨ a 12+x=7*x+8*y ∨ a 12+x=8*x+7*y ∨ a 12+x=8*x+8*y ∨ a 12+x=8*x+9*y ∨ a 12+x=9*x+8*y ∨ a 12+x=9*x+9*y ∨ a 12+x=10*x+10*y ∨ a 12+x=11*x+11*y ∨ a 12+x=12*x+12*y ∨ a 12+x=13*x+13*y := by
    clear hsA
    have hv : ∀ i, 1 < i → i < 12 → ∃ c ∈ ([(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(0,1),by decide,by dsimp only; clear * - h2; omega⟩
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
      · exact ⟨(4,4),by decide,by dsimp only; clear * - e8; omega⟩
      · exact ⟨(5,5),by decide,by dsimp only; clear * - e9; omega⟩
      · exact ⟨(6,6),by decide,by dsimp only; clear * - e10; omega⟩
      · exact ⟨(7,7),by decide,by dsimp only; clear * - e11; omega⟩
    have hh := coefficient_generation [(0,1),(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7)] [(1,2),(1,3),(2,2),(2,3),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5),(5,6),(6,5),(6,6),(6,7),(7,6),(7,7),(7,8),(8,7),(8,8),(8,9),(9,8),(9,9),(10,10),(11,11),(12,12),(13,13)] a x y 12 1 (a 12+x) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hB 12 (by omega) h12k) (by decide +kernel)
    simpa only [𝒿,𝒩,𝒨,or_false,Prod.fst,Prod.snd] using hh
  have hsC : a 12+y=2*x+3*y ∨ a 12+y=3*x+2*y ∨ a 12+y=3*x+3*y ∨ a 12+y=3*x+4*y ∨ a 12+y=4*x+3*y ∨ a 12+y=4*x+4*y ∨ a 12+y=4*x+5*y ∨ a 12+y=5*x+4*y ∨ a 12+y=5*x+5*y ∨ a 12+y=5*x+6*y ∨ a 12+y=6*x+5*y ∨ a 12+y=6*x+6*y ∨ a 12+y=6*x+7*y ∨ a 12+y=7*x+6*y ∨ a 12+y=7*x+7*y ∨ a 12+y=7*x+8*y ∨ a 12+y=8*x+7*y ∨ a 12+y=8*x+8*y ∨ a 12+y=8*x+9*y ∨ a 12+y=9*x+8*y ∨ a 12+y=9*x+9*y ∨ a 12+y=10*x+10*y ∨ a 12+y=11*x+11*y ∨ a 12+y=12*x+12*y ∨ a 12+y=13*x+13*y := by
    clear hsA hsB
    have hv : ∀ i, 2 < i → i < 12 → ∃ c ∈ ([(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7)] : List (ℕ × ℕ)), a i=c.1*x+c.2*y := by
      intro i hi hin
      interval_cases i
      · exact ⟨(1,1),by decide,by dsimp only; clear * - h3; omega⟩
      · exact ⟨(2,1),by decide,by dsimp only; clear * - h4; omega⟩
      · exact ⟨(1,2),by decide,by dsimp only; clear * - h5; omega⟩
      · exact ⟨(2,2),by decide,by dsimp only; clear * - h6; omega⟩
      · exact ⟨(3,3),by decide,by dsimp only; clear * - e7; omega⟩
      · exact ⟨(4,4),by decide,by dsimp only; clear * - e8; omega⟩
      · exact ⟨(5,5),by decide,by dsimp only; clear * - e9; omega⟩
      · exact ⟨(6,6),by decide,by dsimp only; clear * - e10; omega⟩
      · exact ⟨(7,7),by decide,by dsimp only; clear * - e11; omega⟩
    have hh := coefficient_generation [(1,1),(2,1),(1,2),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7)] [(2,3),(3,2),(3,3),(3,4),(4,3),(4,4),(4,5),(5,4),(5,5),(5,6),(6,5),(6,6),(6,7),(7,6),(7,7),(7,8),(8,7),(8,8),(8,9),(9,8),(9,9),(10,10),(11,11),(12,12),(13,13)] a x y 12 2 (a 12+y) hv
      (fun i j hij hj => hstrict i j hij (by omega)) (hC 12 (by omega) h12k) (by decide +kernel)
    simpa only [𝒿,𝒩,𝒨,or_false,Prod.fst,Prod.snd] using hh
  clear * - hx hxy hn2 hn3 hlt hsA hsB hsC
  rcases hsA with hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh | hh
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · exfalso
    linarith only [hx, hxy, hlt, hh]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsB with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · clear * - hh
    omega
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsB with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      apply hn2
      linarith only [hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
  · rcases hsC with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]
    · exfalso
      linarith only [hx, hxy, hlt, hh, hc]


private lemma regular_through_thirteen (a : ℕ → ℕ) (k x y : ℕ) (hk : k ≤ 13)
    (hx : 0  <  x) (hxy : x  <  y) (hn2 : y ≠ 2*x) (hn3 : y ≠ 3*x)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (h5 : a 5=x+2*y) (h6 : a 6=2*(x+y))
    (hstrict : ∀ i j, i < j → j < k → a i < a j)
    (hA : ∀ s, 3 ≤ s → s < k → ∃ p q, 0 < p ∧ p < q ∧ q < s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s < k → ∃ p q, 1 < p ∧ p < q ∧ q < s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s < k → ∃ p q, 2 < p ∧ p < q ∧ q < s ∧ a s+y=a p+a q) :
    ∀ i, 7 ≤ i → i < k → a i=(i-4)*(x+y) := by
  have h7 (h7k : 7 < k) : a 7=3*(x+y) :=
    regular_step_7 a k x y hx hxy hn2 hn3 h1 h2 h3 h4 h5 h6  hstrict hA hB hC h7k
  have h8 (h8k : 8 < k) : a 8=4*(x+y) :=
    regular_step_8 a k x y hx hxy hn2 hn3 h1 h2 h3 h4 h5 h6 (h7 (by omega)) hstrict hA hB hC h8k
  have h9 (h9k : 9 < k) : a 9=5*(x+y) :=
    regular_step_9 a k x y hx hxy hn2 hn3 h1 h2 h3 h4 h5 h6 (h7 (by omega)) (h8 (by omega)) hstrict hA hB hC h9k
  have h10 (h10k : 10 < k) : a 10=6*(x+y) :=
    regular_step_10 a k x y hx hxy hn2 hn3 h1 h2 h3 h4 h5 h6 (h7 (by omega)) (h8 (by omega)) (h9 (by omega)) hstrict hA hB hC h10k
  have h11 (h11k : 11 < k) : a 11=7*(x+y) :=
    regular_step_11 a k x y hx hxy hn2 hn3 h1 h2 h3 h4 h5 h6 (h7 (by omega)) (h8 (by omega)) (h9 (by omega)) (h10 (by omega)) hstrict hA hB hC h11k
  have h12 (h12k : 12 < k) : a 12=8*(x+y) :=
    regular_step_12 a k x y hx hxy hn2 hn3 h1 h2 h3 h4 h5 h6 (h7 (by omega)) (h8 (by omega)) (h9 (by omega)) (h10 (by omega)) (h11 (by omega)) hstrict hA hB hC h12k
  intro i hi hik
  have hiU : i ≤ 12 := by omega
  interval_cases i
  · exact h7 hik
  · exact h8 hik
  · exact h9 hik
  · exact h10 hik
  · exact h11 hik
  · exact h12 hik

end H4Residual
namespace H4Residual
open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2 H4Basic H4Induction

private lemma three_exposed (X : Finset ℕ) (t u v w : ℕ)
    (htu : t<u) (huv : u<v) (hvw : v<w)
    (hu : u ∈ X) (hv : v ∈ X) (hw : w ∈ X)
    (hmin : ∀ a ∈ X, u ≤ a)
    (hnext : ∀ a ∈ X, a ≠ u → v ≤ a)
    (hthird : ∀ a ∈ X, a ≠ u → a ≠ v → w ≤ a)
    (hne : t+w ≠ u+v) :
    ({t+u,t+v,t+w} : Finset ℕ) ⊆ X.image (fun a => t+a) \ restrictedSumset X := by
  have hnot (s : ℕ) (hs : s=t+u ∨ s=t+v ∨ s=t+w) : s ∉ restrictedSumset X := by
    intro hsum
    obtain ⟨a,ha,b,hb,hab,he⟩ := mem_restricted_lt.mp hsum
    have haU := hmin a ha
    have hbV := hnext b hb (by omega)
    by_cases hbEq : b=v
    · have haEq : a=u := by
        by_contra hn
        have := hnext a ha hn
        omega
      subst a
      subst b
      rcases hs with h | h | h <;> omega
    · have hbW := hthird b hb (by omega) hbEq
      rcases hs with h | h | h <;> omega
  intro s hs
  simp only [𝒧,𝒬] at hs
  refine 𝒹.mpr ⟨?_,hnot s hs⟩
  rcases hs with rfl | rfl | rfl
  · exact 𝒜.mpr ⟨u,hu,rfl⟩
  · exact 𝒜.mpr ⟨v,hv,rfl⟩
  · exact 𝒜.mpr ⟨w,hw,rfl⟩

private lemma three_exposed_generation (X : Finset ℕ) (t u v w : ℕ)
    (htu : t<u) (huv : u<v) (hvw : v<w)
    (hu : u ∈ X) (hv : v ∈ X) (hw : w ∈ X)
    (hmin : ∀ a ∈ X, u ≤ a)
    (hnext : ∀ a ∈ X, a ≠ u → v ≤ a)
    (hthird : ∀ a ∈ X, a ≠ u → a ≠ v → w ≤ a)
    (hne : t+w ≠ u+v)
    (hcard : (X.image (fun a => t+a) \ restrictedSumset X).card ≤ 3) :
    (X.image (fun a => t+a) \ restrictedSumset X).card=3 ∧
    ∀ s ∈ X, s ≠ u → s ≠ v → s ≠ w → t+s ∈ restrictedSumset X := by
  have hsub := three_exposed X t u v w htu huv hvw hu hv hw hmin hnext hthird hne
  have hthree : ({t+u,t+v,t+w} : Finset ℕ).card=3 := by
    rw [𝒯 (by simp only [𝒧,𝒬]; omega), 𝒯 (by simp only [𝒬]; omega),𝓘]
  have heq := 𝓥 hsub (by omega)
  refine ⟨by rw [← heq,hthree],?_⟩
  intro s hs hsu hsv hsw
  by_contra hn
  have hm : t+s ∈ X.image (fun a => t+a) \ restrictedSumset X :=
    𝒹.mpr ⟨𝒜.mpr ⟨s,hs,rfl⟩,hn⟩
  rw [← heq] at hm
  simp only [𝒧,𝒬] at hm
  omega

end H4Residual
namespace H4Residual
open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2 H4Basic H4Induction

private lemma indexed_le (a : ℕ → ℕ) (k : ℕ)
    (hs : ∀ i j, i<j → j<k → a i<a j) {i j : ℕ} (hi : i<k) (hj : j<k) :
    a i ≤ a j ↔ i ≤ j := by
  constructor
  · intro h
    by_contra hn
    have := hs j i (by omega) hi
    omega
  · intro h
    rcases lt_or_eq_of_le h with h | rfl
    · exact (hs i j h hj).le
    · exact le_rfl

private lemma indexed_tail (a : ℕ → ℕ) (k t : ℕ)
    (hs : ∀ i j, i<j → j<k → a i<a j) (ht : t<k) :
    ((𝒡 k).image a).filter (fun z => a t ≤ z) = (𝒰 t k).image a := by
  ext z
  simp only [𝒲,𝒜,𝒢,𝒴]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,hle⟩
    exact ⟨i,⟨(indexed_le a k hs ht hi).mp hle,hi⟩,rfl⟩
  · rintro ⟨i,⟨hti,hi⟩,rfl⟩
    exact ⟨⟨i,hi,rfl⟩,(indexed_le a k hs ht hi).mpr hti⟩

private lemma indexed_tail_card (a : ℕ → ℕ) (k t : ℕ)
    (hs : ∀ i j, i<j → j<k → a i<a j) :
    ((𝒰 t k).image a).card=k-t := by
  rw [𝓇, Nat.card_Ico]
  intro i hi j hj he
  have hi := 𝒴.mp hi
  have hj := 𝒴.mp hj
  have h1 := (indexed_le a k hs hi.2 hj.2).mp he.le
  have h2 := (indexed_le a k hs hj.2 hi.2).mp he.ge
  omega

private lemma indexed_tail_erase (a : ℕ → ℕ) (k t : ℕ)
    (hs : ∀ i j, i<j → j<k → a i<a j) (ht : t<k) :
    ((𝒰 t k).image a).erase (a t) = (𝒰 (t+1) k).image a := by
  ext z
  simp only [𝒤,𝒜,𝒴]
  constructor
  · rintro ⟨hn,⟨i,⟨hti,hi⟩,rfl⟩⟩
    have hne : i ≠ t := fun he => hn (congrArg a he)
    exact ⟨i,⟨by omega,hi⟩,rfl⟩
  · rintro ⟨i,⟨hti,hi⟩,rfl⟩
    exact ⟨(hs t i (by omega) hi).ne',⟨i,⟨by omega,hi⟩,rfl⟩⟩

private lemma indexed_tail_count (a : ℕ → ℕ) (k t : ℕ)
    (hs : ∀ i j, i<j → j<k → a i<a j) (ht : t<k) :
    (restrictedSumset ((𝒰 t k).image a)).card =
    (restrictedSumset ((𝒰 (t+1) k).image a)).card +
    (((𝒰 (t+1) k).image (fun i => a t+a i)) \
      restrictedSumset ((𝒰 (t+1) k).image a)).card := by
  have h := endpoint_count ((𝒰 t k).image a) (a t)
    (𝒜.mpr ⟨t,𝒴.mpr ⟨le_rfl,ht⟩,rfl⟩)
  rw [indexed_tail_erase a k t hs ht,𝓌] at h
  exact h

private lemma indexed_tail_bound (k : ℕ) (hH1 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card)) (hH2 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card)) (hH3 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card))
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (a : ℕ → ℕ) (t : ℕ) (ht : 1 ≤ t) (htk : t+8 ≤ k)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hg : (((𝒰 t k).image a).image (fun z => z-a t)).gcd id=1)
    (hd : 2*(k-t) ≤ a (k-1)-a t+5) :
    3*(k-t)-7 ≤ (restrictedSumset ((𝒰 t k).image a)).card := by
  let T := (𝒰 t k).image a
  let N := T.image (fun z => z-a t)
  have hmin : ∀ z ∈ T, a t ≤ z := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp hz
    have hi := 𝒴.mp hi
    exact (indexed_le a k hs (by omega) hi.2).mpr hi.1
  have hc : N.card=k-t := by rw [normalize_card T (a t) hmin]; exact indexed_tail_card a k t hs
  have h0 : 0 ∈ N := 𝒜.mpr
    ⟨a t,𝒜.mpr ⟨t,𝒴.mpr ⟨le_rfl,by omega⟩,rfl⟩,by omega⟩
  have hl : a (k-1)-a t ∈ N := 𝒜.mpr
    ⟨a (k-1),𝒜.mpr ⟨k-1,𝒴.mpr ⟨by omega,by omega⟩,rfl⟩,rfl⟩
  have hb : ∀ z ∈ N, z ≤ a (k-1)-a t := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := 𝒜.mp hz
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp hw
    have hi := 𝒴.mp hi
    have hh := (indexed_le a k hs hi.2 (by omega)).mpr (show i ≤ k-1 by omega)
    omega
  have hh := usable_induction k hH1 hH2 hH3 SmallerH4 N (a (k-1)-a t)
    (by omega) (by omega) h0 hl hb hg (by omega)
  rw [normalize_sum_card T (a t) hmin,hc] at hh
  exact hh

set_option maxHeartbeats 1000000 in
private lemma indexed_three_generation (a : ℕ → ℕ) (k t : ℕ) (htk : t+3<k)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hne : a t+a (t+3) ≠ a (t+1)+a (t+2))
    (he : (((𝒰 (t+1) k).image (fun i => a t+a i)) \
      restrictedSumset ((𝒰 (t+1) k).image a)).card ≤ 3) :
    (((𝒰 (t+1) k).image (fun i => a t+a i)) \
      restrictedSumset ((𝒰 (t+1) k).image a)).card=3 ∧
    ∀ s, t+4 ≤ s → s<k → ∃ p q, t<p ∧ p<q ∧ q<s ∧ a s+a t=a p+a q := by
  let X := (𝒰 (t+1) k).image a
  have hm (i : ℕ) (hi : t+1 ≤ i) (hik : i<k) : a i ∈ X :=
    𝒜.mpr ⟨i,𝒴.mpr ⟨hi,hik⟩,rfl⟩
  have hlower (r : ℕ) (hr : r<k) (hrX : ∀ i, t+1 ≤ i → i<k → r ≤ i) :
      ∀ z ∈ X, a r ≤ z := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp hz
    have hi := 𝒴.mp hi
    exact (indexed_le a k hs hr hi.2).mpr (hrX i hi.1 hi.2)
  have hmin := hlower (t+1) (by omega) (by omega)
  have hnext : ∀ z ∈ X, z ≠ a (t+1) → a (t+2) ≤ z := by
    intro z hz hn
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp hz
    have hi := 𝒴.mp hi
    have hni : i ≠ t+1 := fun hh => hn (congrArg a hh)
    exact (indexed_le a k hs (by omega) hi.2).mpr (by omega)
  have hthird : ∀ z ∈ X, z ≠ a (t+1) → z ≠ a (t+2) → a (t+3) ≤ z := by
    intro z hz hn1 hn2
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp hz
    have hi := 𝒴.mp hi
    have hni1 : i ≠ t+1 := fun hh => hn1 (congrArg a hh)
    have hni2 : i ≠ t+2 := fun hh => hn2 (congrArg a hh)
    exact (indexed_le a k hs htk hi.2).mpr (by omega)
  have he' : (X.image (fun z => a t+z) \ restrictedSumset X).card ≤ 3 := by
    simpa only [X,𝓌,𝓡] using he
  obtain ⟨hc,hg⟩ := three_exposed_generation X (a t) (a (t+1)) (a (t+2)) (a (t+3))
    (hs t (t+1) (by omega) (by omega)) (hs (t+1) (t+2) (by omega) (by omega))
    (hs (t+2) (t+3) (by omega) htk)
    (hm _ (by omega) (by omega)) (hm _ (by omega) (by omega)) (hm _ (by omega) htk)
    hmin hnext hthird hne he'
  refine ⟨by simpa only [X,𝓌,𝓡] using hc,?_⟩
  intro s hst hsk
  have hz := hg (a s) (hm s (by omega) hsk)
    (hs (t+1) s (by omega) hsk).ne' (hs (t+2) s (by omega) hsk).ne'
    (hs (t+3) s (by omega) hsk).ne'
  obtain ⟨u,hu,v,hv,huv,heq⟩ := mem_restricted_lt.mp hz
  obtain ⟨p,hp,rfl⟩ := 𝒜.mp hu
  obtain ⟨q,hq,rfl⟩ := 𝒜.mp hv
  have hp := 𝒴.mp hp
  have hq := 𝒴.mp hq
  have htp := hs t p (by omega) hp.2
  have hpq : p<q := by
    by_contra hn
    have := (indexed_le a k hs hq.2 hp.2).mpr (show q ≤ p by omega)
    omega
  have hqs : q<s := by
    by_contra hn
    have := (indexed_le a k hs hsk hq.2).mpr (show s ≤ q by omega)
    omega
  exact ⟨p,q,by omega,hpq,hqs,by omega⟩

end H4Residual
namespace H4Residual
open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2 H4Basic H4Induction

set_option maxHeartbeats 1000000 in
private lemma fifth_choices (a : ℕ → ℕ) (k x y : ℕ) (hk : 6 ≤ k)
    (hx : 0 < x) (hxy : x < y) (hn3 : y ≠ 3*x)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (h45 : a 4<a 5)
    (hA : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s<k → ∃ p q, 1<p ∧ p<q ∧ q<s ∧ a s+x=a p+a q) :
    a 5=x+2*y ∨ a 5=2*(x+y) := by
  have hb5 : a 5=2*y ∨ a 5=x+2*y ∨ a 5=2*(x+y) := by
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hB 5 (by omega) (by omega)
    have hpU : p ≤ 3 := by omega
    have hqL : 3 ≤ q := by omega
    interval_cases p <;> interval_cases q <;> simp only [h2,h3,h4] at he <;> omega
  have ha5 : a 5=3*x+y ∨ a 5=x+2*y ∨ a 5=2*x+2*y ∨ a 5=3*x+2*y := by
    clear hb5
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hA 5 (by omega) (by omega)
    have hpU : p ≤ 3 := by omega
    have hqL : 2 ≤ q := by omega
    interval_cases p <;> interval_cases q <;> simp only [h1,h2,h3,h4] at he <;> omega
  omega

private lemma three_generation_conditions (a : ℕ → ℕ) (k x y : ℕ) (hk : 8 ≤ k)
    (hx : 0 < x) (hxy : x < y) (hn2 : y ≠ 2*x) (hn3 : y ≠ 3*x)
    (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hA : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q)
    (hbad : (restrictedSumset ((𝒰 1 k).image a)).card+2 < 3*k-7)
    (hbound2 : 3*(k-2)-7 ≤ (restrictedSumset ((𝒰 2 k).image a)).card)
    (hbound3 : 3*(k-3)-7 ≤ (restrictedSumset ((𝒰 3 k).image a)).card) :
    (∀ s, 5 ≤ s → s<k → ∃ p q, 1<p ∧ p<q ∧ q<s ∧ a s+x=a p+a q) ∧
    (∀ s, 6 ≤ s → s<k → ∃ p q, 2<p ∧ p<q ∧ q<s ∧ a s+y=a p+a q) ∧
    (((𝒰 2 k).image (fun i => a 1+a i)) \
      restrictedSumset ((𝒰 2 k).image a)).card=3 ∧
    (((𝒰 3 k).image (fun i => a 2+a i)) \
      restrictedSumset ((𝒰 3 k).image a)).card=3 := by
  have hc1 := indexed_tail_count a k 1 hs (by omega)
  norm_num only at hc1
  have he1 : (((𝒰 2 k).image (fun i => a 1+a i)) \
      restrictedSumset ((𝒰 2 k).image a)).card ≤ 3 := by omega
  have hn1 : a 1+a 4 ≠ a 2+a 3 := by rw [h1,h2,h3,h4]; omega
  obtain ⟨hcB,hgB⟩ := indexed_three_generation a k 1 (by omega) hs hn1 he1
  have hgB' : ∀ s, 5 ≤ s → s<k → ∃ p q, 1<p ∧ p<q ∧ q<s ∧ a s+x=a p+a q := by
    simpa only [h1] using hgB
  have h5 := fifth_choices a k x y (by omega) hx hxy hn3 h1 h2 h3 h4
    (hs 4 5 (by omega) (by omega)) hA hgB'
  have hn2' : a 2+a 5 ≠ a 3+a 4 := by rw [h2,h3,h4]; omega
  norm_num only at hcB
  have hc2 := indexed_tail_count a k 2 hs (by omega)
  norm_num only at hc2
  have he2 : (((𝒰 3 k).image (fun i => a 2+a i)) \
      restrictedSumset ((𝒰 3 k).image a)).card ≤ 3 := by omega
  obtain ⟨hcC,hgC⟩ := indexed_three_generation a k 2 (by omega) hs hn2' he2
  refine ⟨hgB',?_,hcB,hcC⟩
  simpa only [h2] using hgC

private lemma regular_family_indexed (a : ℕ → ℕ) (k x y : ℕ) (hk : 8 ≤ k)
    (h0 : a 0=0) (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y)
    (h4 : a 4=2*x+y) (h5 : a 5=x+2*y) (h6 : a 6=2*(x+y))
    (hr : ∀ i, 7 ≤ i → i<k → a i=(i-4)*(x+y)) :
    (𝒡 k).image a =
      insert x (insert (x+(x+y)) (insert y (insert (y+(x+y))
        ((𝒡 (k-4)).image (fun i => i*(x+y)))))) := by
  ext z
  simp only [𝒜,𝒢,𝒧]
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases hi7 : i<7
    · interval_cases i
      · right; right; right; right; exact ⟨0,by omega,by simp [h0]⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl h2))
      · right; right; right; right; exact ⟨1,by omega,by simp [h3]⟩
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · right; right; right; right; exact ⟨2,by omega,h6.symm⟩
    · right; right; right; right
      exact ⟨i-4,by omega,(hr i (by omega) hi).symm⟩
  · intro hz
    rcases hz with h | h | h | h | ⟨i,hi,he⟩
    · exact ⟨1,by omega,by omega⟩
    · exact ⟨4,by omega,by omega⟩
    · exact ⟨2,by omega,by omega⟩
    · exact ⟨5,by omega,by omega⟩
    · by_cases hi3 : i<3
      · interval_cases i
        · exact ⟨0,by omega,by simpa [h0] using he⟩
        · exact ⟨3,by omega,by simpa [h3] using he⟩
        · exact ⟨6,by omega,h6.trans he⟩
      · refine ⟨i+4,by omega,?_⟩
        rw [hr (i+4) (by omega) (by omega)]
        simpa only [Nat.add_sub_cancel] using he

private lemma triple_exception_through_thirteen (a : ℕ → ℕ) (k x y : ℕ)
    (hk : 8 ≤ k) (hk13 : k ≤ 13) (hx : 0 < x) (hxy : x<y)
    (hcop : Nat.gcd x y=1) (hne2 : x ≠ 1 ∨ y ≠ 2) (hne3 : x ≠ 1 ∨ y ≠ 3)
    (h0 : a 0=0) (h1 : a 1=x) (h2 : a 2=y) (h3 : a 3=x+y) (h4 : a 4=2*x+y)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hA : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q)
    (hB : ∀ s, 5 ≤ s → s<k → ∃ p q, 1<p ∧ p<q ∧ q<s ∧ a s+x=a p+a q)
    (hC : ∀ s, 6 ≤ s → s<k → ∃ p q, 2<p ∧ p<q ∧ q<s ∧ a s+y=a p+a q)
    (hbad : (restrictedSumset ((𝒡 k).image a)).card < 3*k-7) :
    x=2 ∧ y=3 ∧ a 5=8 ∧ a 6=9 := by
  obtain ⟨h5,h6 | ⟨hx2,hy3,ha6⟩⟩ := three_generation_first_seven a k x y (by omega)
    hx hxy hcop hne2 hne3 h1 h2 h3 h4 (hs 4 5 (by omega) (by omega))
    (hs 5 6 (by omega) (by omega)) hA hB hC
  · have hn2 := H4Families.coprime_not_double x y hcop hne2
    have hn3 := coprime_not_triple x y hcop hne3
    have hr := regular_through_thirteen a k x y hk13 hx hxy hn2 hn3 h1 h2 h3 h4 h5 h6 hs hA hB hC
    have he := regular_family_indexed a k x y hk h0 h1 h2 h3 h4 h5 h6 hr
    have hh := (H4Families.family_two (k-5) x y (by omega) hx hxy).2
    have hei : k-5+1=k-4 := by omega
    rw [hei,← he,if_neg hn2] at hh
    omega
  · exact ⟨hx2,hy3,by omega,ha6⟩

end H4Residual
namespace H4Residual
open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2 H4Basic H4Induction

private lemma enumerate (A : Finset ℕ) (k l : ℕ) (hk : 0<k) (hc : A.card=k)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hb : ∀ z ∈ A, z ≤ l) :
    ∃ a : ℕ → ℕ, (∀ i j, i<j → j<k → a i<a j) ∧
      (𝒡 k).image a=A ∧ a 0=0 ∧ a (k-1)=l := by
  let e := A.orderEmbOfFin hc
  let a := fun i : ℕ => if h : i<k then e ⟨i,h⟩ else 0
  have hs : ∀ i j, i<j → j<k → a i<a j := by
    intro i j hij hj
    have hi : i<k := by omega
    dsimp only [a]
    rw [dif_pos hi,dif_pos hj]
    exact e.strictMono hij
  have he : (𝒡 k).image a=A := by
    ext z
    simp only [𝒜,𝒢]
    have hm : z ∈ A ↔ ∃ i : Fin k, e i=z := (Set.ext_iff.mp (A.range_orderEmbOfFin hc) z).symm
    constructor
    · rintro ⟨i,hi,rfl⟩
      apply hm.mpr
      exact ⟨⟨i,hi⟩,by dsimp [a]; rw [dif_pos hi]⟩
    · intro hz
      obtain ⟨i,hi⟩ := hm.mp hz
      exact ⟨i.val,i.isLt,by simpa [a,i.isLt] using hi⟩
  have hz : a 0=0 := by
    have hz := h0
    rw [← he] at hz
    obtain ⟨i,hi,hi0⟩ := 𝒜.mp hz
    have hi := 𝒢.mp hi
    have hh := (indexed_le a k hs hk hi).mpr (Nat.zero_le i)
    omega
  have ht : a (k-1)=l := by
    have hl' := hl
    rw [← he] at hl'
    obtain ⟨i,hi,hil⟩ := 𝒜.mp hl'
    have hi := 𝒢.mp hi
    have hle := (indexed_le a k hs hi (by omega)).mpr (show i ≤ k-1 by omega)
    have hmem : a (k-1) ∈ A := by rw [← he]; exact 𝒜.mpr ⟨k-1,by simp; omega,rfl⟩
    have htop := hb _ hmem
    omega
  exact ⟨a,hs,he,hz,ht⟩

private lemma indexed_generation (a : ℕ → ℕ) (k : ℕ) (hk : 3 ≤ k) (h0 : a 0=0)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (he : (((𝒡 k).image a).erase 0 \
      restrictedSumset (((𝒡 k).image a).erase 0)).card=2) :
    ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q := by
  let A := (𝒡 k).image a
  have hm (i : ℕ) (hi : i<k) : a i ∈ A := 𝒜.mpr ⟨i,𝒢.mpr hi,rfl⟩
  have hmin : ∀ z ∈ A.erase 0, a 1 ≤ z := by
    intro z hz
    have hn := 𝒦 hz
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp (𝒣 hz)
    have hi := 𝒢.mp hi
    have hni : i ≠ 0 := by intro h; rw [h,h0] at hn; exact hn rfl
    exact (indexed_le a k hs (by omega) hi).mpr (by omega)
  have hnext : ∀ z ∈ A.erase 0, z ≠ a 1 → a 2 ≤ z := by
    intro z hz hn1
    have hn := 𝒦 hz
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp (𝒣 hz)
    have hi := 𝒢.mp hi
    have hni : i ≠ 0 := by intro h; rw [h,h0] at hn; exact hn rfl
    have hni1 : i ≠ 1 := fun hh => hn1 (congrArg a hh)
    exact (indexed_le a k hs (by omega) hi).mpr (by omega)
  have hpos : 0<a 1 := by have := hs 0 1 (by omega) (by omega); omega
  have h12 := hs 1 2 (by omega) (by omega)
  have hg := (left_generated_iff A (a 1) (a 2) (hm 1 (by omega)) (hm 2 (by omega))
    hpos h12 hmin hnext).mp he
  intro s hsk hsk'
  have hs0 := hs 0 s (by omega) hsk'
  have hs1 := hs 1 s (by omega) hsk'
  have hs2 := hs 2 s (by omega) hsk'
  have hh := hg (a s) (hm s hsk') (by omega) (by omega) (by omega)
  obtain ⟨u,hu,v,hv,huv,heq⟩ := mem_restricted_lt.mp hh
  obtain ⟨p,hp,rfl⟩ := 𝒜.mp (𝒣 hu)
  obtain ⟨q,hq,rfl⟩ := 𝒜.mp (𝒣 hv)
  have hp := 𝒢.mp hp
  have hq := 𝒢.mp hq
  have hpn := 𝒦 hu
  have hp0 : 0<p := by
    by_contra hn
    have hpz : p=0 := by omega
    rw [hpz,h0] at hpn
    exact hpn rfl
  have hppos : 0<a p := by have := hs 0 p hp0 hp; omega
  have hpq : p<q := by
    by_contra hn
    have := (indexed_le a k hs hq hp).mpr (show q ≤ p by omega)
    omega
  have hqs : q<s := by
    by_contra hn
    have := (indexed_le a k hs hsk' hq).mpr (show s ≤ q by omega)
    omega
  exact ⟨p,q,hp0,hpq,hqs,heq.symm⟩

private lemma indexed_initial (a : ℕ → ℕ) (k : ℕ) (hk : 5 ≤ k)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hg : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q) :
    a 3=a 1+a 2 ∧ (a 4=2*a 1+a 2 ∨ a 4=a 1+2*a 2) := by
  have h3 : a 3=a 1+a 2 := by
    obtain ⟨p,q,hp,hpq,hq,he⟩ := hg 3 (by omega) (by omega)
    have hp1 : p=1 := by omega
    have hq2 : q=2 := by omega
    simpa only [hp1,hq2] using he
  refine ⟨h3,?_⟩
  obtain ⟨p,q,hp,hpq,hq,he⟩ := hg 4 (by omega) (by omega)
  have h34 := hs 3 4 (by omega) (by omega)
  have hpU : p ≤ 2 := by omega
  have hqL : 2 ≤ q := by omega
  interval_cases p <;> interval_cases q <;> omega

end H4Residual
namespace H4Residual
open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2 H4Basic H4Induction

private lemma indexed_tail_primitive (a : ℕ → ℕ) (k t : ℕ) (hk : 4 ≤ k) (ht : t+3 ≤ k)
    (hs : ∀ i j, i<j → j<k → a i<a j) (h0 : a 0=0)
    (hg : ((𝒡 k).image a).gcd id=1)
    (he : ((((𝒡 k).image a).erase (a (k-1))).image (fun z => a (k-1)+z) \
      restrictedSumset (((𝒡 k).image a).erase (a (k-1)))).card=2) :
    (((𝒰 t k).image a).image (fun z => z-a t)).gcd id=1 := by
  let A := (𝒡 k).image a
  let l := a (k-1)
  let x := l-a (k-2)
  let y := l-a (k-3)
  have hm (i : ℕ) (hi : i<k) : a i ∈ A := 𝒜.mpr ⟨i,𝒢.mpr hi,rfl⟩
  have hb : ∀ z ∈ A, z ≤ l := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp hz
    exact (indexed_le a k hs (𝒢.mp hi) (by omega)).mpr (by have := 𝒢.mp hi; omega)
  have hR (i : ℕ) (hi : i<k) : l-a i ∈ A.image (fun z => l-z) :=
    𝒜.mpr ⟨a i,hm i hi,rfl⟩
  have hx0 : 0<x := by have hh := hs (k-2) (k-1) (by omega) (by omega); dsimp [x,l]; omega
  have hxy : x<y := by
    have hh := hs (k-3) (k-2) (by omega) (by omega)
    have hb' := hb _ (hm (k-2) (by omega))
    dsimp [x,y]
    omega
  have hyt : y ≤ l-a t := by
    have hh := (indexed_le a k hs (by omega) (by omega)).mpr (show t ≤ k-3 by omega)
    dsimp [y]
    omega
  have hmin : ∀ z ∈ (A.image (fun z => l-z)).erase 0, x ≤ z := by
    intro z hz
    have hn := 𝒦 hz
    obtain ⟨w,hw,rfl⟩ := 𝒜.mp (𝒣 hz)
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp hw
    have hi := 𝒢.mp hi
    have hni : i ≠ k-1 := by intro hi; subst i; exact hn (𝓯 _)
    have hh := (indexed_le a k hs hi (by omega)).mpr (show i ≤ k-2 by omega)
    dsimp [x]
    omega
  have hnext : ∀ z ∈ (A.image (fun z => l-z)).erase 0, z ≠ x → y ≤ z := by
    intro z hz hn1
    have hn := 𝒦 hz
    obtain ⟨w,hw,rfl⟩ := 𝒜.mp (𝒣 hz)
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp hw
    have hi := 𝒢.mp hi
    have hni : i ≠ k-1 := by intro hi; subst i; exact hn (𝓯 _)
    have hni1 : i ≠ k-2 := by intro hi; subst i; exact hn1 rfl
    have hh := (indexed_le a k hs hi (by omega)).mpr (show i ≤ k-3 by omega)
    dsimp [y]
    omega
  have hh := suffix_gcd_of_right_exposure A l (a t) x y
    (h0 ▸ hm 0 (by omega)) (hm (k-1) (by omega)) (hm t (by omega)) hb hg
    (hR (k-2) (by omega)) (hR (k-3) (by omega)) hx0 hxy hyt hmin hnext he
  change ((((𝒡 k).image a).filter (fun z => a t ≤ z)).image (fun z => z-a t)).gcd id=1 at hh
  rwa [indexed_tail a k t hs (by omega)] at hh

private lemma indexed_counterexample_endpoints (k : ℕ) (hH1 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card)) (hH2 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card)) (hH3 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card))
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (a : ℕ → ℕ) (hk : 9 ≤ k) (h0 : a 0=0)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hg : ((𝒡 k).image a).gcd id=1)
    (hd : 2*k ≤ a (k-1)+2) (hsecond : 2*k ≤ a (k-2)+4)
    (hbad : (restrictedSumset ((𝒡 k).image a)).card < 3*k-7) :
    2*k ≤ a (k-1)-a 1+4 ∧
    (((𝒡 k).image a).erase 0 \ restrictedSumset (((𝒡 k).image a).erase 0)).card=2 ∧
    ((((𝒡 k).image a).erase (a (k-1))).image (fun z => a (k-1)+z) \
      restrictedSumset (((𝒡 k).image a).erase (a (k-1)))).card=2 := by
  let A := (𝒡 k).image a
  let l := a (k-1)
  have hm (i : ℕ) (hi : i<k) : a i ∈ A := 𝒜.mpr ⟨i,𝒢.mpr hi,rfl⟩
  have hc : A.card=k := by rw [sorted_image_card a k _ hs (by simp),𝒼]
  have hb : ∀ z ∈ A, z ≤ l := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp hz
    have hi := 𝒢.mp hi
    exact (indexed_le a k hs hi (by omega)).mpr (by omega)
  have hmin : ∀ z ∈ A.erase 0, a 1 ≤ z := by
    intro z hz
    have hn := 𝒦 hz
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp (𝒣 hz)
    have hi := 𝒢.mp hi
    have hni : i ≠ 0 := by intro h; rw [h,h0] at hn; exact hn rfl
    exact (indexed_le a k hs (by omega) hi).mpr (by omega)
  have hnext : ∀ z ∈ A.erase 0, z ≠ a 1 → a 2 ≤ z := by
    intro z hz hn1
    have hn := 𝒦 hz
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp (𝒣 hz)
    have hi := 𝒢.mp hi
    have hni : i ≠ 0 := by intro h; rw [h,h0] at hn; exact hn rfl
    have hni1 : i ≠ 1 := fun hh => hn1 (congrArg a hh)
    exact (indexed_le a k hs (by omega) hi).mpr (by omega)
  have hmax : ∀ z ∈ A.erase l, z ≤ a (k-2) := by
    intro z hz
    have hn := 𝒦 hz
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp (𝒣 hz)
    have hi := 𝒢.mp hi
    have hni : i ≠ k-1 := fun hh => hn (congrArg a hh)
    exact (indexed_le a k hs hi (by omega)).mpr (by omega)
  have hprev : ∀ z ∈ A.erase l, z ≠ a (k-2) → z ≤ a (k-3) := by
    intro z hz hn1
    have hn := 𝒦 hz
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp (𝒣 hz)
    have hi := 𝒢.mp hi
    have hni : i ≠ k-1 := fun hh => hn (congrArg a hh)
    have hni1 : i ≠ k-2 := fun hh => hn1 (congrArg a hh)
    exact (indexed_le a k hs hi (by omega)).mpr (by omega)
  have hx : 0<a 1 := by have := hs 0 1 (by omega) (by omega); omega
  have huv := hs (k-3) (k-2) (by omega) (by omega)
  have hvl := hs (k-2) (k-1) (by omega) (by omega)
  have hul := hs (k-3) (k-1) (by omega) (by omega)
  have hu : a (k-3) ∈ A.erase l := 𝒤.mpr ⟨hul.ne,hm (k-3) (by omega)⟩
  have hv : a (k-2) ∈ A.erase l := 𝒤.mpr ⟨hvl.ne,hm (k-2) (by omega)⟩
  obtain ⟨hr,_,_,heL,heR⟩ := counterexample_endpoints k hH1 hH2 hH3 SmallerH4 A l
    (a 1) (a 2) (a (k-3)) (a (k-2)) hk hc (h0 ▸ hm 0 (by omega)) (hm (k-1) (by omega))
    hb hg hd hsecond (hm 1 (by omega)) (hm 2 (by omega)) hx (hs 1 2 (by omega) (by omega))
    hmin hnext hu hv huv hvl hmax hprev hbad
  exact ⟨hr,heL,heR⟩

private lemma indexed_no_gap (a : ℕ → ℕ) (k : ℕ) (hk : 4 ≤ k)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hbad : (restrictedSumset ((𝒡 k).image a)).card < 3*k-7) :
    a 2 ≤ 2*a 1 ∨ 2*a 2 ≤ a 1+a (k-1) := by
  let X := (𝒡 2).image a
  let Y := (𝒰 2 k).image a
  have hX : X.card=2 := by rw [sorted_image_card a k _ hs (by intro i hi; have := 𝒢.mp hi; omega),𝒼]
  have hY : Y.card=k-2 := indexed_tail_card a k 2 hs
  have hu : X ∪ Y=(𝒡 k).image a := by
    rw [← 𝔑]
    congr 1
    ext i
    simp only [𝒱,𝒢,𝒴]
    omega
  have hXb : ∀ z ∈ X, z ≤ a 1 := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp hz
    have hi := 𝒢.mp hi
    exact (indexed_le a k hs (by omega) (by omega)).mpr (by omega)
  have hYb : ∀ z ∈ Y, a 2 ≤ z ∧ z ≤ a (k-1) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp hz
    have hi := 𝒴.mp hi
    exact ⟨(indexed_le a k hs (by omega) hi.2).mpr hi.1,
      (indexed_le a k hs hi.2 (by omega)).mpr (by omega)⟩
  by_contra hn
  push Not at hn
  have hh := separated_groups X Y (a 1) (a 2) (a (k-1)) (by omega) (by omega) hXb hYb (by omega) (by omega)
  rw [hu,sorted_image_card a k _ hs (by simp),𝒼] at hh
  omega

end H4Residual
namespace H4Residual
open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2 H4Basic H4Induction

private lemma indexed_generation_value (a : ℕ → ℕ) (k : ℕ) (hk : 3 ≤ k) (h0 : a 0=0)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hg : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q) :
    ∀ z ∈ (𝒡 k).image a, z ≠ 0 → z ≠ a 1 → z ≠ a 2 →
      z ∈ restrictedSumset (((𝒡 k).image a).erase 0) := by
  intro z hz hn0 hn1 hn2
  obtain ⟨i,hi,rfl⟩ := 𝒜.mp hz
  have hi := 𝒢.mp hi
  have hi0 : i ≠ 0 := by intro h; rw [h,h0] at hn0; exact hn0 rfl
  have hi1 : i ≠ 1 := fun h => hn1 (congrArg a h)
  have hi2 : i ≠ 2 := fun h => hn2 (congrArg a h)
  obtain ⟨p,q,hp,hpq,hq,he⟩ := hg i (by omega) hi
  have hm (j : ℕ) (hj : 0<j) (hjk : j<k) : a j ∈ ((𝒡 k).image a).erase 0 := by
    have hpos : 0<a j := by have := hs 0 j hj hjk; omega
    exact 𝒤.mpr ⟨by omega,𝒜.mpr ⟨j,𝒢.mpr hjk,rfl⟩⟩
  exact mem_restricted.mpr ⟨a p,hm p hp (by omega),a q,hm q (by omega) (by omega),
    (hs p q hpq (by omega)).ne,he.symm⟩

private lemma oriented_residual_through_thirteen (k : ℕ) (hH1 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card)) (hH2 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card)) (hH3 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card))
    (SmallerH4 : ∀ n, 8 ≤ n → n < k → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (a : ℕ → ℕ) (hk : 12 ≤ k) (hk13 : k ≤ 13) (h0 : a 0=0)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hg : ((𝒡 k).image a).gcd id=1)
    (hd : 2*k ≤ a (k-1)+2) (hsecond : 2*k ≤ a (k-2)+4)
    (hbad : (restrictedSumset ((𝒡 k).image a)).card < 3*k-7) :
    (∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q) ∧
    Nat.gcd (a 1) (a 2)=1 ∧ a 3=a 1+a 2 ∧
    (a 4=2*a 1+a 2 ∨ a 4=a 1+2*a 2) ∧
    (a 4=a 1+2*a 2 → (a 1 ≠ 1 ∨ a 2 ≠ 2) → a (k-1)-a 2 ≤ 2*k-10) ∧
    (a 4=2*a 1+a 2 → (a 1 ≠ 1 ∨ a 2 ≠ 2) → (a 1 ≠ 1 ∨ a 2 ≠ 3) →
      (a 1=2 ∧ a 2=3 ∧ a 5=8 ∧ a 6=9) ∨
      a (k-1)-a 2 ≤ 2*k-10 ∨ a (k-1)-a 1-a 2 ≤ 2*k-12) ∧
    (a 2 ≤ 2*a 1 ∨ 2*a 2 ≤ a 1+a (k-1)) := by
  let A := (𝒡 k).image a
  let l := a (k-1)
  have hm (i : ℕ) (hi : i<k) : a i ∈ A := 𝒜.mpr ⟨i,𝒢.mpr hi,rfl⟩
  have hc : A.card=k := by rw [sorted_image_card a k _ hs (by simp),𝒼]
  have hA0 : 0 ∈ A := h0 ▸ hm 0 (by omega)
  have hb : ∀ z ∈ A, z ≤ l := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp hz
    have hi := 𝒢.mp hi
    exact (indexed_le a k hs hi (by omega)).mpr (by omega)
  have hx : 0<a 1 := by have := hs 0 1 (by omega) (by omega); omega
  have hxy := hs 1 2 (by omega) (by omega)
  obtain ⟨_,heL,heR⟩ := indexed_counterexample_endpoints k hH1 hH2 hH3 SmallerH4 a
    (by omega) h0 hs hg hd hsecond hbad
  have hgen := indexed_generation a k (by omega) h0 hs heL
  have hgenV := indexed_generation_value a k (by omega) h0 hs hgen
  have hcop : Nat.gcd (a 1) (a 2)=1 := by
    rw [← generated_gcd A (a 1) (a 2) (hm 1 (by omega)) (hm 2 (by omega)) hgenV]
    exact hg
  obtain ⟨hthird,hfourth⟩ := indexed_initial a k (by omega) hs hgen
  refine ⟨hgen,hcop,hthird,hfourth,?_,?_,indexed_no_gap a k (by omega) hs hbad⟩
  · intro h4 hne
    have hprefix : ∀ z ∈ A, z<a 1+2*a 2 → z=0 ∨ z=a 1 ∨ z=a 2 ∨ z=a 1+a 2 := by
      intro z hz hz4
      obtain ⟨i,hi,rfl⟩ := 𝒜.mp hz
      have hi := 𝒢.mp hi
      have hi4 : i<4 := by
        by_contra hn
        have := (indexed_le a k hs (by omega) hi).mpr (show 4 ≤ i by omega)
        omega
      interval_cases i <;> omega
    exact (counterexample_fourth k hH1 hH2 hH3 SmallerH4 A l (a 1) (a 2) (by omega) hc
      hA0 (hm (k-1) (by omega)) hb hx hxy (hm 1 (by omega)) (hm 2 (by omega))
      (hthird ▸ hm 3 (by omega)) (h4 ▸ hm 4 (by omega)) hprefix hg heL hne hbad).2
  · intro h4 hne2 hne3
    by_cases hshort2 : a (k-1)-a 2 ≤ 2*k-10
    · exact Or.inr (Or.inl hshort2)
    by_cases hshort3 : a (k-1)-a 1-a 2 ≤ 2*k-12
    · exact Or.inr (Or.inr hshort3)
    have hbound2 := indexed_tail_bound k hH1 hH2 hH3 SmallerH4 a 2 (by omega) (by omega) hs
      (indexed_tail_primitive a k 2 (by omega) (by omega) hs h0 hg heR) (by omega)
    have hbound3 := indexed_tail_bound k hH1 hH2 hH3 SmallerH4 a 3 (by omega) (by omega) hs
      (indexed_tail_primitive a k 3 (by omega) (by omega) hs h0 hg heR) (by rw [hthird]; omega)
    have herase : A.erase 0=(𝒰 1 k).image a := by
      simpa only [Nat.Ico_zero_eq_range,h0] using indexed_tail_erase a k 0 hs (by omega)
    have hcount := left_count A hA0
    rw [heL,herase] at hcount
    have hbad1 : (restrictedSumset ((𝒰 1 k).image a)).card+2 < 3*k-7 := by
      have hh : (restrictedSumset A).card < 3*k-7 := hbad
      rwa [hcount] at hh
    have hn2 := H4Families.coprime_not_double (a 1) (a 2) hcop hne2
    have hn3 := coprime_not_triple (a 1) (a 2) hcop hne3
    obtain ⟨hB,hC,_,_⟩ := three_generation_conditions a k (a 1) (a 2) (by omega) hx hxy hn2 hn3
      rfl rfl hthird h4 hs hgen hbad1 hbound2 hbound3
    exact Or.inl (triple_exception_through_thirteen a k (a 1) (a 2) (by omega) hk13 hx hxy hcop hne2 hne3
      h0 rfl rfl hthird h4 hs hgen hB hC hbad)

end H4Residual
namespace H4Residual

private lemma indexed_fibonacci (a : ℕ → ℕ) (k : ℕ)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hg : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q) :
    ∀ r, 3 ≤ r → r<k → a r ≤ a (r-1)+a (r-2) := by
  intro r hr hrk
  obtain ⟨p,q,hp,hpq,hq,he⟩ := hg r hr hrk
  have hpB := (indexed_le a k hs (by omega) (by omega)).mpr (show p ≤ r-2 by omega)
  have hqB := (indexed_le a k hs (by omega) (by omega)).mpr (show q ≤ r-1 by omega)
  omega

private lemma oriented_diameter (a : ℕ → ℕ) (k : ℕ) (hk : 12 ≤ k) (h0 : a 0=0)
    (hs : ∀ i j, i<j → j<k → a i<a j)
    (hg : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q)
    (hfourth : a 4=2*a 1+a 2 ∨ a 4=a 1+2*a 2)
    (hshortA : a 4=a 1+2*a 2 → (a 1 ≠ 1 ∨ a 2 ≠ 2) → a (k-1)-a 2 ≤ 2*k-10)
    (hshortB : a 4=2*a 1+a 2 → (a 1 ≠ 1 ∨ a 2 ≠ 2) → (a 1 ≠ 1 ∨ a 2 ≠ 3) →
      (a 1=2 ∧ a 2=3 ∧ a 5=8 ∧ a 6=9) ∨
      a (k-1)-a 2 ≤ 2*k-10 ∨ a (k-1)-a 1-a 2 ≤ 2*k-12)
    (hgap : a 2 ≤ 2*a 1 ∨ 2*a 2 ≤ a 1+a (k-1)) :
    a (k-1) ≤ Nat.fib (k+1) ∧
    ((a 1,a 2) ≠ (1,2) → (a 1,a 2) ≠ (1,3) → (a 1,a 2) ≠ (2,3) →
      a (k-1) ≤ 10*k-60) := by
  have hx : 0<a 1 := by have := hs 0 1 (by omega) (by omega); omega
  have hxy := hs 1 2 (by omega) (by omega)
  have h4l := (indexed_le a k hs (by omega) (by omega)).mpr (show 4 ≤ k-1 by omega)
  have hnonspecial (hn12 : (a 1,a 2) ≠ (1,2)) (hn13 : (a 1,a 2) ≠ (1,3))
      (hn23 : (a 1,a 2) ≠ (2,3)) : a (k-1) ≤ 10*k-60 := by
    have hn12' : a 1 ≠ 1 ∨ a 2 ≠ 2 := by by_contra hn; push Not at hn; exact hn12 (Prod.ext hn.1 hn.2)
    have hn13' : a 1 ≠ 1 ∨ a 2 ≠ 3 := by by_contra hn; push Not at hn; exact hn13 (Prod.ext hn.1 hn.2)
    apply nonspecial_diameter k (a (k-1)) (a 1) (a 2) hk hx hxy hgap
    rcases hfourth with h4 | h4
    · right
      refine ⟨by omega,?_⟩
      rcases hshortB h4 hn12' hn13' with hh | hh
      · exact False.elim (hn23 (Prod.ext hh.1 hh.2.1))
      · exact hh
    · exact Or.inl ⟨by omega,hshortA h4 hn12'⟩
  refine ⟨?_,hnonspecial⟩
  apply c12_diameter a k (a (k-1)) hk rfl (indexed_fibonacci a k hs hg)
  by_cases hsmall : a 1 ≤ 2 ∧ a 2 ≤ 3
  · exact Or.inl hsmall
  · right
    apply hnonspecial <;> intro he <;> have hh := Prod.mk.inj he <;> omega

end H4Residual
namespace H4Residual
open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2 H4Basic H4Induction

end H4Residual
namespace H4Reconstruction12
open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2 H4Basic H4Residual
private lemma indexed_h4 (component :
∀ (a : ℕ → ℕ), 2*12-2 ≤ a (12-1) →
  (∀ (b : ℕ → ℕ), (b = a ∨ b = (fun i => a (12-1)-a (12-1-i))) →
    b 0=0 ∧ (∀ i j, i<j → j<12 → b i<b j) ∧
    (∀ s, 3 ≤ s → s<12 → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ b s=b p+b q) ∧
    Nat.gcd (b 1) (b 2)=1 ∧ b 3=b 1+b 2 ∧
    (b 4=2*b 1+b 2 ∨ b 4=b 1+2*b 2) ∧
    (b 4=b 1+2*b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → b (12-1)-b 2 ≤ 2*12-10) ∧
    (b 4=2*b 1+b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → (b 1 ≠ 1 ∨ b 2 ≠ 3) →
      (b 1=2 ∧ b 2=3 ∧ b 5=8 ∧ b 6=9) ∨
      b (12-1)-b 2 ≤ 2*12-10 ∨ b (12-1)-b 1-b 2 ≤ 2*12-12) ∧
    b (12-1) ≤ 233 ∧
    ((b 1,b 2) ≠ (1,2) → (b 1,b 2) ≠ (1,3) → (b 1,b 2) ≠ (2,3) → b (12-1) ≤ 60)) →
  3*12-7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset ((𝒡 12).image a)).card) (hH1 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card)) (hH2 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card)) (hH3 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card))
    (SmallerH4 : ∀ n, 8 ≤ n → n < 12 → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (a : ℕ → ℕ) (h0 : a 0=0)
    (hs : ∀ i j, i<j → j<12 → a i<a j)
    (hg : ((𝒡 12).image a).gcd id=1)
    (hd : 2*12 ≤ a (12-1)+2) (hsecond : 2*12 ≤ a (12-2)+4) :
    3*12-7 ≤ (restrictedSumset ((𝒡 12).image a)).card := by
  by_contra hn
  have hbad : (restrictedSumset ((𝒡 12).image a)).card < 3*12-7 := by omega
  have hb : ∀ i, i<12 → a i ≤ a (12-1) := by
    intro i hi
    exact (indexed_le a 12 hs hi (by omega)).mpr (by omega)
  obtain ⟨hgen,hcop,h3,h4,hshortA,hshortB,hgap⟩ :=
    oriented_residual_through_thirteen 12 hH1 hH2 hH3 SmallerH4 a
      (by omega) (by omega) h0 hs hg hd hsecond hbad
  obtain ⟨hdiam,hcap⟩ := oriented_diameter a 12 (by omega) h0 hs hgen h4 hshortA hshortB hgap
  have hdiam' : a (12-1) ≤ 233 := by simpa only [show Nat.fib (12+1)=233 from by decide] using hdiam
  let r := fun i : ℕ => a (12-1)-a (12-1-i)
  have hr0 : r 0=0 := by simp [r]
  have hrl : r (12-1)=a (12-1) := by simp [r,h0]
  have hrs : ∀ i j, i<j → j<12 → r i<r j := sorted_reflection_strict a 12 (a (12-1)) hs hb
  have hA0 : 0 ∈ (𝒡 12).image a := h0 ▸ 𝒜.mpr ⟨0,by simp,rfl⟩
  have hAl : a (12-1) ∈ (𝒡 12).image a := 𝒜.mpr ⟨12-1,by simp,rfl⟩
  have hAb : ∀ z ∈ (𝒡 12).image a, z ≤ a (12-1) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp hz
    exact hb i (𝒢.mp hi)
  have hrimage : (𝒡 12).image r = ((𝒡 12).image a).image (fun z => a (12-1)-z) :=
    (sorted_reflection a 12 (a (12-1))).symm
  have hrg : ((𝒡 12).image r).gcd id=1 := by
    rw [hrimage,reflect_gcd _ _ hA0 hAl hAb,hg]
  have hrSum : (restrictedSumset ((𝒡 12).image r)).card =
      (restrictedSumset ((𝒡 12).image a)).card := by
    rw [hrimage,reflect_sum_card _ _ hAb]
  have hrBad : (restrictedSumset ((𝒡 12).image r)).card < 3*12-7 := by omega
  have hrd : 2*12 ≤ r (12-1)+2 := by rw [hrl]; exact hd
  have hrsecond : 2*12 ≤ r (12-2)+4 := by
    have hh := (indexed_counterexample_endpoints 12 hH1 hH2 hH3 SmallerH4 a
      (by omega) h0 hs hg hd hsecond hbad).1
    exact hh
  obtain ⟨hrgen,hrcop,hr3,hr4,hrA,hrB,hrgap⟩ :=
    oriented_residual_through_thirteen 12 hH1 hH2 hH3 SmallerH4 r
      (by omega) (by omega) hr0 hrs hrg hrd hrsecond hrBad
  obtain ⟨hrdiam,hrcap⟩ := oriented_diameter r 12 (by omega) hr0 hrs hrgen hr4 hrA hrB hrgap
  have hrdiam' : r (12-1) ≤ 233 := by simpa only [show Nat.fib (12+1)=233 from by decide] using hrdiam
  have hh := component a (by omega) (by
    intro b hb
    rcases hb with rfl | rfl
    · exact ⟨h0,hs,hgen,hcop,h3,h4,hshortA,hshortB,hdiam',hcap⟩
    · exact ⟨hr0,hrs,hrgen,hrcop,hr3,hr4,hrA,hrB,hrdiam',hrcap⟩)
  omega

private lemma base12 (component :
∀ (a : ℕ → ℕ), 2*12-2 ≤ a (12-1) →
  (∀ (b : ℕ → ℕ), (b = a ∨ b = (fun i => a (12-1)-a (12-1-i))) →
    b 0=0 ∧ (∀ i j, i<j → j<12 → b i<b j) ∧
    (∀ s, 3 ≤ s → s<12 → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ b s=b p+b q) ∧
    Nat.gcd (b 1) (b 2)=1 ∧ b 3=b 1+b 2 ∧
    (b 4=2*b 1+b 2 ∨ b 4=b 1+2*b 2) ∧
    (b 4=b 1+2*b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → b (12-1)-b 2 ≤ 2*12-10) ∧
    (b 4=2*b 1+b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → (b 1 ≠ 1 ∨ b 2 ≠ 3) →
      (b 1=2 ∧ b 2=3 ∧ b 5=8 ∧ b 6=9) ∨
      b (12-1)-b 2 ≤ 2*12-10 ∨ b (12-1)-b 1-b 2 ≤ 2*12-12) ∧
    b (12-1) ≤ 233 ∧
    ((b 1,b 2) ≠ (1,2) → (b 1,b 2) ≠ (1,3) → (b 1,b 2) ≠ (2,3) → b (12-1) ≤ 60)) →
  3*12-7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset ((𝒡 12).image a)).card)
    (regimes : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card) ∧ (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card) ∧ (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card))
    (base : ∀ (A : Finset ℕ) (l : ℕ), 7<A.card → A.card ≤ 11 →
      0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id=1 →
      2*A.card ≤ l+2 → (∃ a ∈ A, a ≠ l ∧ 2*A.card ≤ a+4) →
      3*A.card-7 ≤ (restrictedSumset A).card) :
    ∀ (A : Finset ℕ) (l : ℕ), A.card=12 → 0 ∈ A → l ∈ A →
      (∀ a ∈ A, a ≤ l) → A.gcd id=1 → 2*A.card ≤ l+2 →
      (∃ a ∈ A, a ≠ l ∧ 2*A.card ≤ a+4) →
      3*A.card-7 ≤ (restrictedSumset A).card := by
  intro A l hc h0 hl hb hg hd hsecond
  obtain ⟨a,hs,hA,ha0,hal⟩ := enumerate A 12 l (by omega) hc h0 hl hb
  have smaller : ∀ n, 8 ≤ n → n<12 → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card := by
    intro n hn hnk X d hX hX0 hXd hXb hXg hXd' hXs
    have hh := base X d (by omega) (by omega) hX0 hXd hXb hXg (by omega)
      (by simpa only [hX] using hXs)
    simpa only [hX] using hh
  have hsec : 2*12 ≤ a (12-2)+4 := by
    obtain ⟨z,hz,hnz,hzbig⟩ := hsecond
    rw [← hA] at hz
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp hz
    have hi := 𝒢.mp hi
    have hni : i ≠ 12-1 := by intro he; rw [he,hal] at hnz; exact hnz rfl
    have hh := (indexed_le a 12 hs hi (by omega)).mpr (show i ≤ 12-2 by omega)
    omega
  have hh := indexed_h4 component regimes.1 regimes.2.1 regimes.2.2 smaller a ha0 hs
    (by rwa [hA]) (by omega) hsec
  simpa only [hA, hc] using hh
end H4Reconstruction12

namespace H4Reconstruction13
open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2 H4Basic H4Residual
private lemma indexed_h4 (component :
∀ (a : ℕ → ℕ), 2*13-2 ≤ a (13-1) →
  (∀ (b : ℕ → ℕ), (b = a ∨ b = (fun i => a (13-1)-a (13-1-i))) →
    b 0=0 ∧ (∀ i j, i<j → j<13 → b i<b j) ∧
    (∀ s, 3 ≤ s → s<13 → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ b s=b p+b q) ∧
    Nat.gcd (b 1) (b 2)=1 ∧ b 3=b 1+b 2 ∧
    (b 4=2*b 1+b 2 ∨ b 4=b 1+2*b 2) ∧
    (b 4=b 1+2*b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → b (13-1)-b 2 ≤ 2*13-10) ∧
    (b 4=2*b 1+b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → (b 1 ≠ 1 ∨ b 2 ≠ 3) →
      (b 1=2 ∧ b 2=3 ∧ b 5=8 ∧ b 6=9) ∨
      b (13-1)-b 2 ≤ 2*13-10 ∨ b (13-1)-b 1-b 2 ≤ 2*13-12) ∧
    b (13-1) ≤ 377 ∧
    ((b 1,b 2) ≠ (1,2) → (b 1,b 2) ≠ (1,3) → (b 1,b 2) ≠ (2,3) → b (13-1) ≤ 70)) →
  3*13-7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset ((𝒡 13).image a)).card) (hH1 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card)) (hH2 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card)) (hH3 : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card))
    (SmallerH4 : ∀ n, 8 ≤ n → n < 13 → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card)
    (a : ℕ → ℕ) (h0 : a 0=0)
    (hs : ∀ i j, i<j → j<13 → a i<a j)
    (hg : ((𝒡 13).image a).gcd id=1)
    (hd : 2*13 ≤ a (13-1)+2) (hsecond : 2*13 ≤ a (13-2)+4) :
    3*13-7 ≤ (restrictedSumset ((𝒡 13).image a)).card := by
  by_contra hn
  have hbad : (restrictedSumset ((𝒡 13).image a)).card < 3*13-7 := by omega
  have hb : ∀ i, i<13 → a i ≤ a (13-1) := by
    intro i hi
    exact (indexed_le a 13 hs hi (by omega)).mpr (by omega)
  obtain ⟨hgen,hcop,h3,h4,hshortA,hshortB,hgap⟩ :=
    oriented_residual_through_thirteen 13 hH1 hH2 hH3 SmallerH4 a
      (by omega) (by omega) h0 hs hg hd hsecond hbad
  obtain ⟨hdiam,hcap⟩ := oriented_diameter a 13 (by omega) h0 hs hgen h4 hshortA hshortB hgap
  have hdiam' : a (13-1) ≤ 377 := by simpa only [show Nat.fib (13+1)=377 from by decide] using hdiam
  let r := fun i : ℕ => a (13-1)-a (13-1-i)
  have hr0 : r 0=0 := by simp [r]
  have hrl : r (13-1)=a (13-1) := by simp [r,h0]
  have hrs : ∀ i j, i<j → j<13 → r i<r j := sorted_reflection_strict a 13 (a (13-1)) hs hb
  have hA0 : 0 ∈ (𝒡 13).image a := h0 ▸ 𝒜.mpr ⟨0,by simp,rfl⟩
  have hAl : a (13-1) ∈ (𝒡 13).image a := 𝒜.mpr ⟨13-1,by simp,rfl⟩
  have hAb : ∀ z ∈ (𝒡 13).image a, z ≤ a (13-1) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp hz
    exact hb i (𝒢.mp hi)
  have hrimage : (𝒡 13).image r = ((𝒡 13).image a).image (fun z => a (13-1)-z) :=
    (sorted_reflection a 13 (a (13-1))).symm
  have hrg : ((𝒡 13).image r).gcd id=1 := by
    rw [hrimage,reflect_gcd _ _ hA0 hAl hAb,hg]
  have hrSum : (restrictedSumset ((𝒡 13).image r)).card =
      (restrictedSumset ((𝒡 13).image a)).card := by
    rw [hrimage,reflect_sum_card _ _ hAb]
  have hrBad : (restrictedSumset ((𝒡 13).image r)).card < 3*13-7 := by omega
  have hrd : 2*13 ≤ r (13-1)+2 := by rw [hrl]; exact hd
  have hrsecond : 2*13 ≤ r (13-2)+4 := by
    have hh := (indexed_counterexample_endpoints 13 hH1 hH2 hH3 SmallerH4 a
      (by omega) h0 hs hg hd hsecond hbad).1
    exact hh
  obtain ⟨hrgen,hrcop,hr3,hr4,hrA,hrB,hrgap⟩ :=
    oriented_residual_through_thirteen 13 hH1 hH2 hH3 SmallerH4 r
      (by omega) (by omega) hr0 hrs hrg hrd hrsecond hrBad
  obtain ⟨hrdiam,hrcap⟩ := oriented_diameter r 13 (by omega) hr0 hrs hrgen hr4 hrA hrB hrgap
  have hrdiam' : r (13-1) ≤ 377 := by simpa only [show Nat.fib (13+1)=377 from by decide] using hrdiam
  have hh := component a (by omega) (by
    intro b hb
    rcases hb with rfl | rfl
    · exact ⟨h0,hs,hgen,hcop,h3,h4,hshortA,hshortB,hdiam',hcap⟩
    · exact ⟨hr0,hrs,hrgen,hrcop,hr3,hr4,hrA,hrB,hrdiam',hrcap⟩)
  omega

private lemma base13 (component :
∀ (a : ℕ → ℕ), 2*13-2 ≤ a (13-1) →
  (∀ (b : ℕ → ℕ), (b = a ∨ b = (fun i => a (13-1)-a (13-1-i))) →
    b 0=0 ∧ (∀ i j, i<j → j<13 → b i<b j) ∧
    (∀ s, 3 ≤ s → s<13 → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ b s=b p+b q) ∧
    Nat.gcd (b 1) (b 2)=1 ∧ b 3=b 1+b 2 ∧
    (b 4=2*b 1+b 2 ∨ b 4=b 1+2*b 2) ∧
    (b 4=b 1+2*b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → b (13-1)-b 2 ≤ 2*13-10) ∧
    (b 4=2*b 1+b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → (b 1 ≠ 1 ∨ b 2 ≠ 3) →
      (b 1=2 ∧ b 2=3 ∧ b 5=8 ∧ b 6=9) ∨
      b (13-1)-b 2 ≤ 2*13-10 ∨ b (13-1)-b 1-b 2 ≤ 2*13-12) ∧
    b (13-1) ≤ 377 ∧
    ((b 1,b 2) ≠ (1,2) → (b 1,b 2) ≠ (1,3) → (b 1,b 2) ≠ (2,3) → b (13-1) ≤ 70)) →
  3*13-7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset ((𝒡 13).image a)).card)
    (regimes : (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → l + 5 ≤ 2 * A.card →
      l + A.card - 2 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card) ∧ (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card) ∧ (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card))
    (base : ∀ (A : Finset ℕ) (l : ℕ), 7<A.card → A.card ≤ 12 →
      0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id=1 →
      2*A.card ≤ l+2 → (∃ a ∈ A, a ≠ l ∧ 2*A.card ≤ a+4) →
      3*A.card-7 ≤ (restrictedSumset A).card) :
    ∀ (A : Finset ℕ) (l : ℕ), A.card=13 → 0 ∈ A → l ∈ A →
      (∀ a ∈ A, a ≤ l) → A.gcd id=1 → 2*A.card ≤ l+2 →
      (∃ a ∈ A, a ≠ l ∧ 2*A.card ≤ a+4) →
      3*A.card-7 ≤ (restrictedSumset A).card := by
  intro A l hc h0 hl hb hg hd hsecond
  obtain ⟨a,hs,hA,ha0,hal⟩ := enumerate A 13 l (by omega) hc h0 hl hb
  have smaller : ∀ n, 8 ≤ n → n<13 → ∀ (X : Finset ℕ) (d : ℕ),
      X.card=n → 0 ∈ X → d ∈ X → (∀ a ∈ X, a ≤ d) → X.gcd id=1 →
      2*n ≤ d+2 → (∃ a ∈ X, a ≠ d ∧ 2*n ≤ a+4) →
      3*n-7 ≤ (restrictedSumset X).card := by
    intro n hn hnk X d hX hX0 hXd hXb hXg hXd' hXs
    have hh := base X d (by omega) (by omega) hX0 hXd hXb hXg (by omega)
      (by simpa only [hX] using hXs)
    simpa only [hX] using hh
  have hsec : 2*13 ≤ a (13-2)+4 := by
    obtain ⟨z,hz,hnz,hzbig⟩ := hsecond
    rw [← hA] at hz
    obtain ⟨i,hi,rfl⟩ := 𝒜.mp hz
    have hi := 𝒢.mp hi
    have hni : i ≠ 13-1 := by intro he; rw [he,hal] at hnz; exact hnz rfl
    have hh := (indexed_le a 13 hs hi (by omega)).mpr (show i ≤ 13-2 by omega)
    omega
  have hh := indexed_h4 component regimes.1 regimes.2.1 regimes.2.2 smaller a ha0 hs
    (by rwa [hA]) (by omega) hsec
  simpa only [hA, hc] using hh
end H4Reconstruction13

namespace H4Base1213
open OMA.S_arxiv_2402_01471 OMA.R_arxiv_2402_01471_R2

theorem proved_of (hC1 :
∀ (a : ℕ → ℕ), 2*12-2 ≤ a (12-1) →
  (∀ (b : ℕ → ℕ), (b = a ∨ b = (fun i => a (12-1)-a (12-1-i))) →
    b 0=0 ∧ (∀ i j, i<j → j<12 → b i<b j) ∧
    (∀ s, 3 ≤ s → s<12 → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ b s=b p+b q) ∧
    Nat.gcd (b 1) (b 2)=1 ∧ b 3=b 1+b 2 ∧
    (b 4=2*b 1+b 2 ∨ b 4=b 1+2*b 2) ∧
    (b 4=b 1+2*b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → b (12-1)-b 2 ≤ 2*12-10) ∧
    (b 4=2*b 1+b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → (b 1 ≠ 1 ∨ b 2 ≠ 3) →
      (b 1=2 ∧ b 2=3 ∧ b 5=8 ∧ b 6=9) ∨
      b (12-1)-b 2 ≤ 2*12-10 ∨ b (12-1)-b 1-b 2 ≤ 2*12-12) ∧
    b (12-1) ≤ 233 ∧
    ((b 1,b 2) ≠ (1,2) → (b 1,b 2) ≠ (1,3) → (b 1,b 2) ≠ (2,3) → b (12-1) ≤ 60)) →
  3*12-7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset ((𝒡 12).image a)).card) (hC2 :
∀ (a : ℕ → ℕ), 2*13-2 ≤ a (13-1) →
  (∀ (b : ℕ → ℕ), (b = a ∨ b = (fun i => a (13-1)-a (13-1-i))) →
    b 0=0 ∧ (∀ i j, i<j → j<13 → b i<b j) ∧
    (∀ s, 3 ≤ s → s<13 → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ b s=b p+b q) ∧
    Nat.gcd (b 1) (b 2)=1 ∧ b 3=b 1+b 2 ∧
    (b 4=2*b 1+b 2 ∨ b 4=b 1+2*b 2) ∧
    (b 4=b 1+2*b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → b (13-1)-b 2 ≤ 2*13-10) ∧
    (b 4=2*b 1+b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → (b 1 ≠ 1 ∨ b 2 ≠ 3) →
      (b 1=2 ∧ b 2=3 ∧ b 5=8 ∧ b 6=9) ∨
      b (13-1)-b 2 ≤ 2*13-10 ∨ b (13-1)-b 1-b 2 ≤ 2*13-12) ∧
    b (13-1) ≤ 377 ∧
    ((b 1,b 2) ≠ (1,2) → (b 1,b 2) ≠ (1,3) → (b 1,b 2) ≠ (2,3) → b (13-1) ≤ 70)) →
  3*13-7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset ((𝒡 13).image a)).card) :
((∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
        A.gcd id = 1 → l + 5 ≤ 2 * A.card → l + A.card - 2 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card) ∧
      (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
        2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card → 3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card) ∧
      (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id = 1 →
        2 * A.card ≤ l + 2 → (∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card) → 3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card)) →
    (∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ 11 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
        A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) →
        3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card) →
    (∀ (A : Finset ℕ) (l : ℕ), 12 ≤ A.card → A.card ≤ 13 → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
        A.gcd id = 1 → 2 * A.card ≤ l + 2 → (∃ a ∈ A, a ≠ l ∧ 2 * A.card ≤ a + 4) →
        3 * A.card - 7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset A).card) := by
  intro regimes base
  have b12 := H4Reconstruction12.base12 hC1 regimes base
  have through12 : ∀ (A : Finset ℕ) (l : ℕ), 7<A.card → A.card ≤ 12 →
      0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) → A.gcd id=1 →
      2*A.card ≤ l+2 → (∃ a ∈ A, a ≠ l ∧ 2*A.card ≤ a+4) →
      3*A.card-7 ≤ (restrictedSumset A).card := by
    intro A l hk hk12 h0 hl hb hg hd hsecond
    by_cases hk11 : A.card ≤ 11
    · exact base A l hk hk11 h0 hl hb hg hd hsecond
    · exact b12 A l (by omega) h0 hl hb hg hd hsecond
  have b13 := H4Reconstruction13.base13 hC2 regimes through12
  intro A l hlo hhi h0 hl hb hg hd hsecond
  by_cases hc : A.card=12
  · exact b12 A l hc h0 hl hb hg hd hsecond
  · exact b13 A l (by omega) h0 hl hb hg hd hsecond

end H4Base1213

end AssemblyPart

/-! ## Assembly -/

theorem main : H1 → H2 → OMA.R_arxiv_2402_01471_R2_H4_R1.H3 := by
  intro c1 c2
  exact AssemblyPart.H4Base1213.proved_of c1 c2

end OMA.R_arxiv_2402_01471_R2_H4_R1_H3_R1


namespace OMACombCase1


namespace C1

namespace H4ReconstructionCommon
open OMA.S_arxiv_2402_01471

private def unpackWitness (a : List ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n+1, c => if c = 0 then [] else
      (a[c % 16]!, a[c / 16 % 16]!) :: unpackWitness a n (c / 256)
private def sumWitnessValid (n : ℕ) (a : List ℕ) (w : List (ℕ × ℕ)) : Bool :=
  decide (n ≤ w.length) &&
    decide ((w.map (fun p => p.1+p.2)).IsChain (fun x y => x < y)) &&
    w.all (fun p => decide (p.1 < p.2) && a.contains p.1 && a.contains p.2)

private def sumWitnessValid_sound (n : ℕ) (a : List ℕ) (w : List (ℕ × ℕ))
    (hc : sumWitnessValid n a w = true) :
    n ≤ (a.flatMap (fun x => (a.filter (fun y => decide (x<y))).map
      (fun y => x+y))).dedup.length := by
  simp only [sumWitnessValid, 𝓐, decide_eq_true_eq] at hc
  obtain ⟨⟨hlen, hchain⟩, hmem⟩ := hc
  have hnodup : (w.map (fun p => p.1+p.2)).Nodup :=
    (𝔞.mp hchain).imp (fun h => 𝔂 h)
  have hcard : n ≤ (w.map (fun p => p.1+p.2)).toFinset.card := by
    rw [𝓬 hnodup, 𝔜]
    exact hlen
  rw [← 𝓹]
  apply hcard.trans (𝒽 ?_)
  intro z hz
  obtain ⟨p, hp, rfl⟩ := 𝒳.mp (𝓄.mp hz)
  have hh := 𝒻.mp hmem p hp
  simp only [𝓐, decide_eq_true_eq, 𝔡] at hh
  apply 𝓄.mpr
  apply 𝒶.mpr
  refine ⟨p.1, hh.1.2, 𝒳.mpr ⟨p.2, ?_, rfl⟩⟩
  exact 𝒾.mpr ⟨hh.2, by simpa using hh.1.1⟩

private def zip_witness (p : List (List ℕ × ℕ)) (w : List (List (ℕ × ℕ)))
    (hlen : p.length ≤ w.length) (q : List ℕ × ℕ) (hq : q ∈ p) :
    ∃ v, (q,v) ∈ p.zip w := by
  induction p generalizing w with
  | nil => simp at hq
  | cons a p ih =>
    cases w with
    | nil => simp at hlen
    | cons b w =>
      simp only [𝔝, Nat.add_le_add_iff_right] at hlen
      rcases 𝒩.mp hq with rfl | hq
      · exact ⟨b, by simp⟩
      · obtain ⟨v, hv⟩ := ih w hlen hq
        exact ⟨v, 𝓈 _ hv⟩

private def witnessRow (n i : ℕ) (p : List ℕ × ℕ) (table : List (List ℕ × ℕ))
    (w : List (List (ℕ × ℕ))) (gate : (List ℕ × ℕ) → Bool) : Bool :=
  (table.zip w).all (fun qw =>
    let q := qw.1
    let l := p.1[i]!+q.1[6]!
    if gate q && decide (2*n-2 ≤ l ∧ l ≤ p.2 ∧ l ≤ q.2)
    then sumWitnessValid (3*n-7) (p.1 ++ q.1.map (fun x => l-x)) qw.2
    else true)

private def witnessRow_sound (n i : ℕ) (p : List ℕ × ℕ) (table : List (List ℕ × ℕ))
    (w : List (List (ℕ × ℕ))) (gate : (List ℕ × ℕ) → Bool)
    (hlen : table.length ≤ w.length) (hc : witnessRow n i p table w gate = true)
    (q : List ℕ × ℕ) (hq : q ∈ table) (hg : gate q = true)
    (hl : 2*n-2 ≤ p.1[i]!+q.1[6]!)
    (hp : p.1[i]!+q.1[6]! ≤ p.2) (hqc : p.1[i]!+q.1[6]! ≤ q.2) :
    3*n-7 ≤ ((p.1 ++ q.1.map (fun x => p.1[i]!+q.1[6]!-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => p.1[i]!+q.1[6]!-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  obtain ⟨v, hv⟩ := zip_witness table w hlen q hq
  have hh := 𝒻.mp hc (q,v) hv
  dsimp only at hh
  have hvalid : sumWitnessValid (3*n-7) (p.1 ++ q.1.map (fun x => p.1[i]!+q.1[6]!-x)) v = true := by
    simpa only [hg, hl, hp, hqc, and_self, decide_true, 𝔣, ite_true] using hh
  exact sumWitnessValid_sound _ _ _ hvalid


private def list_sum_bound (p q : List ℕ) (l n : ℕ)
    (h : n ≤ ((p ++ q.map (fun x => l-x)).flatMap (fun x =>
      ((p ++ q.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length) :
    n ≤ (restrictedSumset (p.toFinset ∪ q.toFinset.image (fun x => l-x))).card := by
  rw [← 𝓹] at h
  apply h.trans (𝒽 ?_)
  intro z hz
  simp only [𝓄, 𝒶, 𝒳, 𝒾, decide_eq_true_eq] at hz
  obtain ⟨x,hx,y,⟨hy,hxy⟩,rfl⟩ := hz
  apply OMA.R_arxiv_2402_01471_R2.add_mem_restrictedSumset ?_ ?_ hxy.ne
  · simpa using hx
  · simpa using hy
end H4ReconstructionCommon

namespace H4ReconstructionCommon
open OMA.S_arxiv_2402_01471

private def seven_union (a : ℕ → ℕ) (k l : ℕ) (hk : 7 ≤ k) (hk14 : k ≤ 14)
    (hb : ∀ i, i<k → a i ≤ l) :
    (𝒡 k).image a =
      ((𝒞 7).map a).toFinset ∪
      (((𝒞 7).map (fun i => l-a (k-1-i))).toFinset.image (fun z => l-z)) := by
  ext z
  simp only [𝒜,𝒢,𝒱,𝓄, 𝒳,𝓅]
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases hi7 : i<7
    · exact Or.inl ⟨i,hi7,rfl⟩
    · have he : k-1-(k-1-i)=i := by omega
      right
      refine ⟨l-a i,⟨k-1-i,by omega,by rw [he]⟩,?_⟩
      exact 𝓃 (hb i hi)
  · rintro (⟨i,hi,rfl⟩ | ⟨w,⟨i,hi,rfl⟩,rfl⟩)
    · exact ⟨i,by omega,rfl⟩
    · refine ⟨k-1-i,by omega,?_⟩
      exact (𝓃 (hb (k-1-i) (by omega))).symm

private def index_spacing (a : ℕ → ℕ) (k : ℕ)
    (hs : ∀ i j, i<j → j<k → a i<a j) (i j : ℕ) (hij : i ≤ j) (hjk : j<k) :
    a i+(j-i) ≤ a j := by
  induction j, hij using 𝓨 with
  | base => simp
  | succ j hij ih =>
    have hprev := ih (by omega)
    have hh := hs j (j+1) (by omega) hjk
    omega

private def generation_prefix_mem (a : ℕ → ℕ) (k m : ℕ)
    (hs : ∀ i j, i<j → j<k → a i<a j) (hmk : m<k)
    (hg : ∃ p q, 0 < p ∧ p < q ∧ q < m ∧ a m=a p+a q) :
    a m ∈ (((𝒞 m).map a).tail.flatMap fun x =>
      (((𝒞 m).map a).tail.filter fun y => x<y).map fun y => x+y) := by
  obtain ⟨p,q,hp,hpq,hq,he⟩ := hg
  have hpM : a p ∈ ((𝒞 m).map a).tail := by
    simp only [← 𝓭,𝓫,𝒳,𝓙]
    exact ⟨p,⟨p-1,by omega,by omega⟩,rfl⟩
  have hqM : a q ∈ ((𝒞 m).map a).tail := by
    simp only [← 𝓭,𝓫,𝒳,𝓙]
    exact ⟨q,⟨q-1,by omega,by omega⟩,rfl⟩
  apply 𝒶.mpr
  refine ⟨a p,hpM,𝒳.mpr ⟨a q,?_,he.symm⟩⟩
  exact 𝒾.mpr ⟨hqM,by simpa using hs p q hpq (by omega)⟩

end H4ReconstructionCommon
namespace H4ReconstructionCommon

private def five_to_seven (a : ℕ → ℕ) (k b : ℕ) (hk : 7 ≤ k)
    (hs : ∀ i j, i<j → j<k → a i<a j) (hb : a (k-1) ≤ b)
    (hg : ∀ s, 3 ≤ s → s<k → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q) :
    let extend := fun r : List ℕ × ℕ =>
      ((((r.1.tail.flatMap fun x => (r.1.tail.filter fun y => x<y).map fun y => x+y).eraseDups).filter
        (fun z => r.1.getLast! < z ∧ z+(k-r.1.length-1) ≤ r.2)).map fun z => (r.1++[z],r.2))
    (((𝒞 7).map a),b) ∈ (extend (((𝒞 5).map a),b)).flatMap extend := by
  dsimp only
  have hfit5 := index_spacing a k hs 5 (k-1) (by omega) (by omega)
  have hfit6 := index_spacing a k hs 6 (k-1) (by omega) (by omega)
  apply 𝒶.mpr
  refine ⟨(((𝒞 6).map a),b),?_,?_⟩
  · apply 𝒳.mpr
    refine ⟨a 5,𝒾.mpr ⟨?_,?_⟩,rfl⟩
    · exact 𝓒.mpr (generation_prefix_mem a k 5 hs (by omega) (hg 5 (by omega) (by omega)))
    · change decide (a 4<a 5 ∧ a 5+(k-5-1) ≤ b)=true
      apply decide_eq_true
      exact ⟨hs 4 5 (by omega) (by omega),by omega⟩
  · apply 𝒳.mpr
    refine ⟨a 6,𝒾.mpr ⟨?_,?_⟩,rfl⟩
    · exact 𝓒.mpr (generation_prefix_mem a k 6 hs (by omega) (hg 6 (by omega) (by omega)))
    · change decide (a 5<a 6 ∧ a 6+(k-6-1) ≤ b)=true
      apply decide_eq_true
      exact ⟨hs 5 6 (by omega) (by omega),by omega⟩

end H4ReconstructionCommon

namespace H4Reconstruction12
open OMA.S_arxiv_2402_01471

private def z0 : ℕ := 49645493691621392
private def z1 : ℕ := 27408970531479568
private def z2 : ℕ := 31930369868603568
private def z3 : ℕ := 34751668972384898
private def z4 : ℕ := 34193142868964467
private def z5 : ℕ := 27109838944215056
private def z6 : ℕ := 41537975470829664
private def z7 : ℕ := 31930369852879280
private def z8 : ℕ := 14198476842770608
private def z9 : ℕ := 50212923868594738
private def z10 : ℕ := 18632604294062096
private def z11 : ℕ := 32231713651450450
private def z12 : ℕ := 18649092421853200
private def z13 : ℕ := 37564211093729648
private def z14 : ℕ := 22573253968011280
private def z15 : ℕ := 33343190265397906
private def z16 : ℕ := 41274233655022146
private def z17 : ℕ := 33060611466367890
private def z18 : ℕ := 42103133070004384
private def z19 : ℕ := 32212875352906646
private def z20 : ℕ := 27111002880352272
private def z21 : ℕ := 40972895483179105
private def z22 : ℕ := 41820554269860016
private def z23 : ℕ := 31666598915249573
private def z24 : ℕ := 33343263296680561
private def z25 : ℕ := 22590846154055696
private def z26 : ℕ := 27109834397589520
private def z27 : ℕ := 46324153897230512
private def z28 : ℕ := 31666598915249556
private def z29 : ℕ := 33343190550671985
private def z30 : ℕ := 22589742095802384
private def z31 : ℕ := 32796728674578560
private def z32 : ℕ := 41255396956987472
private def z33 : ℕ := 41820554555134112
private def z34 : ℕ := 31930370020316821
private def z35 : ℕ := 41538048500998320
private def z36 : ℕ := 41274092680163424
private def z37 : ℕ := 45758996584357968
private def z38 : ℕ := 31667586573902001
private def z39 : ℕ := 39255268599755394
private def z40 : ℕ := 45795090460987970
private def z41 : ℕ := 14198476842770609
private def z42 : ℕ := 41274239275389506
private def z43 : ℕ := 33060611466367650
private def z44 : ℕ := 14198476842832032
private def z45 : ℕ := 41538049051611714
private def z46 : ℕ := 18632811263070368
private def z47 : ℕ := 41556671480303776
private def z48 : ℕ := 40710108194300256
private def z49 : ℕ := 43518217471505812
private def z50 : ℕ := 37564211092615296
private def z51 : ℕ := 43518217471497380
private def z52 : ℕ := 42385785455158419
private def z53 : ℕ := 36198790055962004
private def z54 : ℕ := 50580160752271922
private def z55 : ℕ := 45795086148190770
private def z56 : ℕ := 43794190864585875
private def z57 : ℕ := 42121970041787282
private def z58 : ℕ := 32778032952611490
private def z59 : ℕ := 32495453866072731
private def z60 : ℕ := 32495526896238746
private def z61 : ℕ := 32778032952550067
private def z62 : ℕ := 50580156187816561
private def z63 : ℕ := 32495531478655906
private def z64 : ℕ := 36198790055957668
private def z65 : ℕ := 37281705323757936
private def z66 : ℕ := 33079307760010098
private def z67 : ℕ := 36716474980277142
private def z68 : ℕ := 28539350661874226
private def z69 : ℕ := 32495527468901042
private def z70 : ℕ := 14198549587726496
private def z71 : ℕ := 36752974447530562
private def z72 : ℕ := 22887714293555216
private def z73 : ℕ := 22887709746929680
private def z74 : ℕ := 31948992561586273
private def z75 : ℕ := 31948992562696352
private def z76 : ℕ := 32778032665100672
private def z77 : ℕ := 42385712172208785
private def z78 : ℕ := 43518217470382994
private def z79 : ℕ := 43794190577144465
private def z80 : ℕ := 43794190577144483
private def z81 : ℕ := 32495453866131610
private def z82 : ℕ := 32212875367979675
private def z83 : ℕ := 32232670587093146
private def z84 : ℕ := 45708564032012850
private def z85 : ℕ := 32796728959861394
private def z86 : ℕ := 41274233637192242
private def z87 : ℕ := 32796728959861411

private def witnessTable : List (List ℕ × ℕ) := [([0,1,2,3,4,5,6],233),([0,1,2,3,4,5,7],233),([0,1,2,3,4,5,8],233),([0,1,2,3,4,5,9],233),([0,1,2,3,4,6,7],233),([0,1,2,3,4,6,8],233),([0,1,2,3,4,6,9],233),([0,1,2,3,4,6,10],233),([0,1,2,3,4,7,8],233),([0,1,2,3,4,7,9],233),([0,1,2,3,4,7,10],233),([0,1,2,3,4,7,11],233),([0,1,2,3,5,6,7],233),([0,1,2,3,5,6,8],233),([0,1,2,3,5,6,9],233),([0,1,2,3,5,6,11],233),([0,1,2,3,5,7,8],233),([0,1,2,3,5,7,9],233),([0,1,2,3,5,7,10],233),([0,1,2,3,5,7,12],233),([0,1,2,3,5,8,9],233),([0,1,2,3,5,8,10],233),([0,1,2,3,5,8,11],233),([0,1,2,3,5,8,13],233),([0,1,3,4,5,6,7],233),([0,1,3,4,5,6,8],233),([0,1,3,4,5,6,9],233),([0,1,3,4,5,6,10],233),([0,1,3,4,5,6,11],233),([0,1,3,4,5,7,8],233),([0,1,3,4,5,7,9],233),([0,1,3,4,5,7,10],233),([0,1,3,4,5,7,11],233),([0,1,3,4,5,7,12],233),([0,1,3,4,5,8,9],233),([0,1,3,4,5,8,11],233),([0,1,3,4,5,8,12],233),([0,1,3,4,5,8,13],233),([0,1,3,4,5,9,10],233),([0,1,3,4,5,9,12],233),([0,1,3,4,5,9,13],233),([0,1,3,4,5,9,14],233),([0,1,8,9,10,11,12],22),([0,1,8,9,10,11,17],22),([0,1,9,10,11,12,13],23),([0,1,10,11,12,13,14],24),([0,1,11,12,13,14,15],25),([0,1,12,13,14,15,16],26),([0,1,13,14,15,16,17],27),([0,1,14,15,16,17,18],28),([0,1,15,16,17,18,19],29),([0,1,16,17,18,19,20],30),([0,1,17,18,19,20,21],31),([0,1,18,19,20,21,22],32),([0,1,19,20,21,22,23],33),([0,1,20,21,22,23,24],34),([0,1,21,22,23,24,25],35),([0,1,22,23,24,25,26],36),([0,1,23,24,25,26,27],37),([0,1,24,25,26,27,28],38),([0,1,25,26,27,28,29],39),([0,1,26,27,28,29,30],40),([0,1,27,28,29,30,31],41),([0,1,28,29,30,31,32],42),([0,1,29,30,31,32,33],43),([0,1,30,31,32,33,34],44),([0,1,31,32,33,34,35],45),([0,1,32,33,34,35,36],46),([0,1,33,34,35,36,37],47),([0,1,34,35,36,37,38],48),([0,1,35,36,37,38,39],49),([0,1,36,37,38,39,40],50),([0,1,37,38,39,40,41],51),([0,1,38,39,40,41,42],52),([0,1,39,40,41,42,43],53),([0,1,40,41,42,43,44],54),([0,1,41,42,43,44,45],55),([0,1,42,43,44,45,46],56),([0,1,43,44,45,46,47],57),([0,1,44,45,46,47,48],58),([0,1,45,46,47,48,49],59),([0,1,46,47,48,49,50],60),([0,1,47,48,49,50,51],60),([0,1,48,49,50,51,52],60),([0,1,49,50,51,52,53],60),([0,1,50,51,52,53,54],60),([0,1,51,52,53,54,55],60),([0,2,3,5,7,8,9],233),([0,2,9,11,13,15,17],23),([0,2,11,13,15,17,19],25),([0,2,13,15,17,19,21],27),([0,2,15,17,19,21,23],29),([0,2,17,19,21,23,25],31),([0,2,19,21,23,25,27],33),([0,2,21,23,25,27,29],35),([0,2,23,25,27,29,31],37),([0,2,25,27,29,31,33],39),([0,2,27,29,31,33,35],41),([0,2,29,31,33,35,37],43),([0,2,31,33,35,37,39],45),([0,2,33,35,37,39,41],47),([0,2,35,37,39,41,43],49),([0,2,37,39,41,43,45],51),([0,2,39,41,43,45,47],53),([0,2,41,43,45,47,49],55),([0,2,43,45,47,49,51],57),([0,2,45,47,49,51,53],59),([0,2,47,49,51,53,55],60),([0,3,7,10,13,16,17],22)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_0 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,5,6],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,5,6],233).1 ++ q.1.map (fun x => ([0,1,2,3,4,5,6],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[z0,z18,z19,z4,120],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,45776657791955042,36734136204038544,33343190265393520,123]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,4,5,6],233) witnessTable w (fun q => decide (([0,1,2,3,4,5,6],233).1[6]!-([0,1,2,3,4,5,6],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,4,5,6],233) witnessTable w
    (fun q => decide (([0,1,2,3,4,5,6],233).1[6]!-([0,1,2,3,4,5,6],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_1 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,5,7],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,5,7],233).1 ++ q.1.map (fun x => ([0,1,2,3,4,5,7],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z20,z21,31667586656932754,34751668972384881,122],[z20,z21,36451656238666642,33343190265393520,123],[z20,z21,36199868075905938,33060611465244801,118],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[z20,z21,z78,z76,117],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,4,5,7],233) witnessTable w (fun q => decide (([0,1,2,3,4,5,7],233).1[6]!-([0,1,2,3,4,5,7],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,4,5,7],233) witnessTable w
    (fun q => decide (([0,1,2,3,4,5,7],233).1[6]!-([0,1,2,3,4,5,7],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_2 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,5,8],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,5,8],233).1 ++ q.1.map (fun x => ([0,1,2,3,4,5,8],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,4,5,8],233) witnessTable w (fun q => decide (([0,1,2,3,4,5,8],233).1[6]!-([0,1,2,3,4,5,8],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,4,5,8],233) witnessTable w
    (fun q => decide (([0,1,2,3,4,5,8],233).1[6]!-([0,1,2,3,4,5,8],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_3 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,5,9],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,5,9],233).1 ++ q.1.map (fun x => ([0,1,2,3,4,5,9],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,4,5,9],233) witnessTable w (fun q => decide (([0,1,2,3,4,5,9],233).1[6]!-([0,1,2,3,4,5,9],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,4,5,9],233) witnessTable w
    (fun q => decide (([0,1,2,3,4,5,9],233).1[6]!-([0,1,2,3,4,5,9],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_4 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,6,7],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,6,7],233).1 ++ q.1.map (fun x => ([0,1,2,3,4,6,7],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[z5,z22,z23,z24,123],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,4,6,7],233) witnessTable w (fun q => decide (([0,1,2,3,4,6,7],233).1[6]!-([0,1,2,3,4,6,7],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,4,6,7],233) witnessTable w
    (fun q => decide (([0,1,2,3,4,6,7],233).1[6]!-([0,1,2,3,4,6,7],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_5 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,6,8],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,6,8],233).1 ++ q.1.map (fun x => ([0,1,2,3,4,6,8],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z72,z48,36451651926856337,33343190265393520,123],[z72,z48,36194366205956753,33060611465244801,118],[z72,z48,z79,z76,117],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[z72,z48,z79,z81,116],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,4,6,8],233) witnessTable w (fun q => decide (([0,1,2,3,4,6,8],233).1[6]!-([0,1,2,3,4,6,8],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,4,6,8],233) witnessTable w
    (fun q => decide (([0,1,2,3,4,6,8],233).1[6]!-([0,1,2,3,4,6,8],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_6 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,6,9],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,6,9],233).1 ++ q.1.map (fun x => ([0,1,2,3,4,6,9],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,4,6,9],233) witnessTable w (fun q => decide (([0,1,2,3,4,6,9],233).1[6]!-([0,1,2,3,4,6,9],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,4,6,9],233) witnessTable w
    (fun q => decide (([0,1,2,3,4,6,9],233).1[6]!-([0,1,2,3,4,6,9],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_7 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,6,10],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,6,10],233).1 ++ q.1.map (fun x => ([0,1,2,3,4,6,10],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,4,6,10],233) witnessTable w (fun q => decide (([0,1,2,3,4,6,10],233).1[6]!-([0,1,2,3,4,6,10],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,4,6,10],233) witnessTable w
    (fun q => decide (([0,1,2,3,4,6,10],233).1[6]!-([0,1,2,3,4,6,10],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_8 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,7,8],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,7,8],233).1 ++ q.1.map (fun x => ([0,1,2,3,4,7,8],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z25,z6,36199868077028756,33079307474727280,118],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[z25,z6,z49,z50,117],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,4,7,8],233) witnessTable w (fun q => decide (([0,1,2,3,4,7,8],233).1[6]!-([0,1,2,3,4,7,8],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,4,7,8],233) witnessTable w
    (fun q => decide (([0,1,2,3,4,7,8],233).1[6]!-([0,1,2,3,4,7,8],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_9 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,7,9],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,7,9],233).1 ++ q.1.map (fun x => ([0,1,2,3,4,7,9],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,4,7,9],233) witnessTable w (fun q => decide (([0,1,2,3,4,7,9],233).1[6]!-([0,1,2,3,4,7,9],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,4,7,9],233) witnessTable w
    (fun q => decide (([0,1,2,3,4,7,9],233).1[6]!-([0,1,2,3,4,7,9],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_10 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,7,10],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,7,10],233).1 ++ q.1.map (fun x => ([0,1,2,3,4,7,10],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,4,7,10],233) witnessTable w (fun q => decide (([0,1,2,3,4,7,10],233).1[6]!-([0,1,2,3,4,7,10],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,4,7,10],233) witnessTable w
    (fun q => decide (([0,1,2,3,4,7,10],233).1[6]!-([0,1,2,3,4,7,10],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_11 :
    let p : List ℕ × ℕ := ([0,1,2,3,4,7,11],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,4,7,11],233).1 ++ q.1.map (fun x => ([0,1,2,3,4,7,11],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,4,7,11],233) witnessTable w (fun q => decide (([0,1,2,3,4,7,11],233).1[6]!-([0,1,2,3,4,7,11],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,4,7,11],233) witnessTable w
    (fun q => decide (([0,1,2,3,4,7,11],233).1[6]!-([0,1,2,3,4,7,11],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_12 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,6,7],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,6,7],233).1 ++ q.1.map (fun x => ([0,1,2,3,5,6,7],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[z26,z27,z28,z29,123],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,5,6,7],233) witnessTable w (fun q => decide (([0,1,2,3,5,6,7],233).1[6]!-([0,1,2,3,5,6,7],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,5,6,7],233) witnessTable w
    (fun q => decide (([0,1,2,3,5,6,7],233).1[6]!-([0,1,2,3,5,6,7],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_13 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,6,8],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,6,8],233).1 ++ q.1.map (fun x => ([0,1,2,3,5,6,8],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z73,z48,36193262684574353,32797828186206337,117],[z73,z48,z77,37563107269181824,116],[z73,z48,z77,32495453866131611,133],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[z73,z48,z77,z82,115],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,5,6,8],233) witnessTable w (fun q => decide (([0,1,2,3,5,6,8],233).1[6]!-([0,1,2,3,5,6,8],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,5,6,8],233) witnessTable w
    (fun q => decide (([0,1,2,3,5,6,8],233).1[6]!-([0,1,2,3,5,6,8],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_14 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,6,9],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,6,9],233).1 ++ q.1.map (fun x => ([0,1,2,3,5,6,9],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,5,6,9],233) witnessTable w (fun q => decide (([0,1,2,3,5,6,9],233).1[6]!-([0,1,2,3,5,6,9],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,5,6,9],233) witnessTable w
    (fun q => decide (([0,1,2,3,5,6,9],233).1[6]!-([0,1,2,3,5,6,9],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_15 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,6,11],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,6,11],233).1 ++ q.1.map (fun x => ([0,1,2,3,5,6,11],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,5,6,11],233) witnessTable w (fun q => decide (([0,1,2,3,5,6,11],233).1[6]!-([0,1,2,3,5,6,11],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,5,6,11],233) witnessTable w
    (fun q => decide (([0,1,2,3,5,6,11],233).1[6]!-([0,1,2,3,5,6,11],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_16 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,7,8],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,7,8],233).1 ++ q.1.map (fun x => ([0,1,2,3,5,7,8],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z30,z6,36199868077020324,37564284123902320,117],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[z30,z6,z51,z31,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,5,7,8],233) witnessTable w (fun q => decide (([0,1,2,3,5,7,8],233).1[6]!-([0,1,2,3,5,7,8],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,5,7,8],233) witnessTable w
    (fun q => decide (([0,1,2,3,5,7,8],233).1[6]!-([0,1,2,3,5,7,8],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_17 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,7,9],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,7,9],233).1 ++ q.1.map (fun x => ([0,1,2,3,5,7,9],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,5,7,9],233) witnessTable w (fun q => decide (([0,1,2,3,5,7,9],233).1[6]!-([0,1,2,3,5,7,9],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,5,7,9],233) witnessTable w
    (fun q => decide (([0,1,2,3,5,7,9],233).1[6]!-([0,1,2,3,5,7,9],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_18 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,7,10],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,7,10],233).1 ++ q.1.map (fun x => ([0,1,2,3,5,7,10],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,5,7,10],233) witnessTable w (fun q => decide (([0,1,2,3,5,7,10],233).1[6]!-([0,1,2,3,5,7,10],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,5,7,10],233) witnessTable w
    (fun q => decide (([0,1,2,3,5,7,10],233).1[6]!-([0,1,2,3,5,7,10],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_19 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,7,12],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,7,12],233).1 ++ q.1.map (fun x => ([0,1,2,3,5,7,12],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,5,7,12],233) witnessTable w (fun q => decide (([0,1,2,3,5,7,12],233).1[6]!-([0,1,2,3,5,7,12],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,5,7,12],233) witnessTable w
    (fun q => decide (([0,1,2,3,5,7,12],233).1[6]!-([0,1,2,3,5,7,12],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_20 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,8,9],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,8,9],233).1 ++ q.1.map (fun x => ([0,1,2,3,5,8,9],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z12,z32,36193335967523987,37564284123902320,117],[z12,z32,z52,z31,133],[z12,z32,z52,37281632292470939,116],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[z12,z32,z52,z59,132],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,5,8,9],233) witnessTable w (fun q => decide (([0,1,2,3,5,8,9],233).1[6]!-([0,1,2,3,5,8,9],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,5,8,9],233) witnessTable w
    (fun q => decide (([0,1,2,3,5,8,9],233).1[6]!-([0,1,2,3,5,8,9],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_21 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,8,10],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,8,10],233).1 ++ q.1.map (fun x => ([0,1,2,3,5,8,10],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,5,8,10],233) witnessTable w (fun q => decide (([0,1,2,3,5,8,10],233).1[6]!-([0,1,2,3,5,8,10],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,5,8,10],233) witnessTable w
    (fun q => decide (([0,1,2,3,5,8,10],233).1[6]!-([0,1,2,3,5,8,10],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_22 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,8,11],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,8,11],233).1 ++ q.1.map (fun x => ([0,1,2,3,5,8,11],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,5,8,11],233) witnessTable w (fun q => decide (([0,1,2,3,5,8,11],233).1[6]!-([0,1,2,3,5,8,11],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,5,8,11],233) witnessTable w
    (fun q => decide (([0,1,2,3,5,8,11],233).1[6]!-([0,1,2,3,5,8,11],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_23 :
    let p : List ℕ × ℕ := ([0,1,2,3,5,8,13],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,2,3,5,8,13],233).1 ++ q.1.map (fun x => ([0,1,2,3,5,8,13],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z12,27691614060302672,31666560076656739,33079307760005745,166],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,2,3,5,8,13],233) witnessTable w (fun q => decide (([0,1,2,3,5,8,13],233).1[6]!-([0,1,2,3,5,8,13],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,2,3,5,8,13],233) witnessTable w
    (fun q => decide (([0,1,2,3,5,8,13],233).1[6]!-([0,1,2,3,5,8,13],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_24 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,6,7],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,6,7],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,6,7],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[z0,z33,z34,z3,122],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,6,7],233) witnessTable w (fun q => decide (([0,1,3,4,5,6,7],233).1[6]!-([0,1,3,4,5,6,7],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,6,7],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,6,7],233).1[6]!-([0,1,3,4,5,6,7],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_25 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,6,8],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,6,8],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,6,8],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z20,z21,36451651926856355,33060611466424688,118],[z20,z21,36194366205956771,32778032967151745,117],[z20,z21,z80,32495531191206272,116],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[z20,z21,z80,z83,115],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,6,8],233) witnessTable w (fun q => decide (([0,1,3,4,5,6,8],233).1[6]!-([0,1,3,4,5,6,8],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,6,8],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,6,8],233).1[6]!-([0,1,3,4,5,6,8],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_26 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,6,9],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,6,9],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,6,9],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,6,9],233) witnessTable w (fun q => decide (([0,1,3,4,5,6,9],233).1[6]!-([0,1,3,4,5,6,9],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,6,9],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,6,9],233).1[6]!-([0,1,3,4,5,6,9],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_27 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,6,10],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,6,10],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,6,10],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,6,10],233) witnessTable w (fun q => decide (([0,1,3,4,5,6,10],233).1[6]!-([0,1,3,4,5,6,10],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,6,10],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,6,10],233).1[6]!-([0,1,3,4,5,6,10],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_28 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,6,11],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,6,11],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,6,11],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,6,11],233) witnessTable w (fun q => decide (([0,1,3,4,5,6,11],233).1[6]!-([0,1,3,4,5,6,11],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,6,11],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,6,11],233).1[6]!-([0,1,3,4,5,6,11],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_29 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,7,8],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,7,8],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,7,8],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z5,z35,31666603126269332,33079307474731633,118],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[z5,z35,z53,z13,117],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,7,8],233) witnessTable w (fun q => decide (([0,1,3,4,5,7,8],233).1[6]!-([0,1,3,4,5,7,8],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,7,8],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,7,8],233).1[6]!-([0,1,3,4,5,7,8],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_30 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,7,9],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,7,9],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,7,9],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,7,9],233) witnessTable w (fun q => decide (([0,1,3,4,5,7,9],233).1[6]!-([0,1,3,4,5,7,9],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,7,9],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,7,9],233).1[6]!-([0,1,3,4,5,7,9],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_31 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,7,10],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,7,10],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,7,10],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,7,10],233) witnessTable w (fun q => decide (([0,1,3,4,5,7,10],233).1[6]!-([0,1,3,4,5,7,10],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,7,10],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,7,10],233).1[6]!-([0,1,3,4,5,7,10],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_32 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,7,11],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,7,11],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,7,11],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,7,11],233) witnessTable w (fun q => decide (([0,1,3,4,5,7,11],233).1[6]!-([0,1,3,4,5,7,11],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,7,11],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,7,11],233).1[6]!-([0,1,3,4,5,7,11],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_33 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,7,12],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,7,12],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,7,12],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,7,12],233) witnessTable w (fun q => decide (([0,1,3,4,5,7,12],233).1[6]!-([0,1,3,4,5,7,12],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,7,12],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,7,12],233).1[6]!-([0,1,3,4,5,7,12],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_34 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,8,9],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,8,9],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,8,9],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z14,z36,31666577610216595,33079307474731633,118],[z14,z36,36194366493398163,z13,117],[z14,z36,z56,32778032950374528,133],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[z14,z36,z56,z60,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,8,9],233) witnessTable w (fun q => decide (([0,1,3,4,5,8,9],233).1[6]!-([0,1,3,4,5,8,9],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,8,9],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,8,9],233).1[6]!-([0,1,3,4,5,8,9],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_35 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,8,11],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,8,11],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,8,11],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,8,11],233) witnessTable w (fun q => decide (([0,1,3,4,5,8,11],233).1[6]!-([0,1,3,4,5,8,11],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,8,11],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,8,11],233).1[6]!-([0,1,3,4,5,8,11],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_36 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,8,12],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,8,12],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,8,12],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,8,12],233) witnessTable w (fun q => decide (([0,1,3,4,5,8,12],233).1[6]!-([0,1,3,4,5,8,12],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,8,12],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,8,12],233).1[6]!-([0,1,3,4,5,8,12],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_37 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,8,13],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,8,13],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,8,13],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z14,49647766268498513,36716474979684512,42404270186984306,134],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,8,13],233) witnessTable w (fun q => decide (([0,1,3,4,5,8,13],233).1[6]!-([0,1,3,4,5,8,13],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,8,13],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,8,13],233).1[6]!-([0,1,3,4,5,8,13],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_38 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,9,10],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,9,10],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,9,10],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z10,z37,31666713973265298,33079307474731633,118],[z10,z37,36210995530863506,z13,117],[z10,z37,z57,32778032950374528,133],[z10,z37,z57,32495526896238742,116],[z10,z37,z57,32231571075406742,115],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[z10,z37,z57,z67,114],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,9,10],233) witnessTable w (fun q => decide (([0,1,3,4,5,9,10],233).1[6]!-([0,1,3,4,5,9,10],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,9,10],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,9,10],233).1[6]!-([0,1,3,4,5,9,10],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_39 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,9,12],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,9,12],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,9,12],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,9,12],233) witnessTable w (fun q => decide (([0,1,3,4,5,9,12],233).1[6]!-([0,1,3,4,5,9,12],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,9,12],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,9,12],233).1[6]!-([0,1,3,4,5,9,12],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_40 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,9,13],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,9,13],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,9,13],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z10,49647766268432720,36716474979684512,42350463105135474,134],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,9,13],233) witnessTable w (fun q => decide (([0,1,3,4,5,9,13],233).1[6]!-([0,1,3,4,5,9,13],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,9,13],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,9,13],233).1[6]!-([0,1,3,4,5,9,13],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_41 :
    let p : List ℕ × ℕ := ([0,1,3,4,5,9,14],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,3,4,5,9,14],233).1 ++ q.1.map (fun x => ([0,1,3,4,5,9,14],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z10,49646662243733840,36716474979623089,33079450047640434,166],[],[],[],[],[],[],[],[],[],[],[],[],[],[z10,49646662243733840,36716474979684512,46854062732505970,150],[],[],[],[z10,27691614060302672,z2,33079449225491074,166],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,3,4,5,9,14],233) witnessTable w (fun q => decide (([0,1,3,4,5,9,14],233).1[6]!-([0,1,3,4,5,9,14],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,3,4,5,9,14],233) witnessTable w
    (fun q => decide (([0,1,3,4,5,9,14],233).1[6]!-([0,1,3,4,5,9,14],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_42 :
    let p : List ℕ × ℕ := ([0,1,8,9,10,11,12],22)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,8,9,10,11,12],22).1 ++ q.1.map (fun x => ([0,1,8,9,10,11,12],22).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,8,9,10,11,12],22) witnessTable w (fun q => decide (([0,1,8,9,10,11,12],22).1[6]!-([0,1,8,9,10,11,12],22).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,8,9,10,11,12],22) witnessTable w
    (fun q => decide (([0,1,8,9,10,11,12],22).1[6]!-([0,1,8,9,10,11,12],22).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_43 :
    let p : List ℕ × ℕ := ([0,1,8,9,10,11,17],22)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,8,9,10,11,17],22).1 ++ q.1.map (fun x => ([0,1,8,9,10,11,17],22).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,8,9,10,11,17],22) witnessTable w (fun q => decide (([0,1,8,9,10,11,17],22).1[6]!-([0,1,8,9,10,11,17],22).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,8,9,10,11,17],22) witnessTable w
    (fun q => decide (([0,1,8,9,10,11,17],22).1[6]!-([0,1,8,9,10,11,17],22).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_44 :
    let p : List ℕ × ℕ := ([0,1,9,10,11,12,13],23)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,9,10,11,12,13],23).1 ++ q.1.map (fun x => ([0,1,9,10,11,12,13],23).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z2,36754004976493924,43518079492453234,139],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,9,10,11,12,13],23) witnessTable w (fun q => decide (([0,1,9,10,11,12,13],23).1[6]!-([0,1,9,10,11,12,13],23).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,9,10,11,12,13],23) witnessTable w
    (fun q => decide (([0,1,9,10,11,12,13],23).1[6]!-([0,1,9,10,11,12,13],23).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_45 :
    let p : List ℕ × ℕ := ([0,1,10,11,12,13,14],24)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,10,11,12,13,14],24).1 ++ q.1.map (fun x => ([0,1,10,11,12,13,14],24).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z7,41274239275524962,43758868227125890,139],[],[],[],[],[],[],[],[],[],[],[],[],[],[z1,z2,41538049051747170,43477393250415234,139],[],[],[],[z1,z2,41538049051812963,43758868227125890,154],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,41275265794597489,33343190265398146,123],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,10,11,12,13,14],24) witnessTable w (fun q => decide (([0,1,10,11,12,13,14],24).1[6]!-([0,1,10,11,12,13,14],24).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,10,11,12,13,14],24) witnessTable w
    (fun q => decide (([0,1,10,11,12,13,14],24).1[6]!-([0,1,10,11,12,13,14],24).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_46 :
    let p : List ℕ × ℕ := ([0,1,11,12,13,14,15],25)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,11,12,13,14,15],25).1 ++ q.1.map (fun x => ([0,1,11,12,13,14,15],25).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[z1,18702076470141104,41274233671869010,43758868227125890,139],[],[],[],[],[],[],[],[z1,z7,45796524980064834,z15,139],[],[],[],[z1,z7,45796524996911698,z15,155],[],[],[],[],[],[],[],[],[z1,z2,z16,33343190265397907,139],[],[],[],[],[z1,z2,41274233671869010,33343190265397907,154],[],[],[],[z1,z2,41274233688712034,33343190265397907,155],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,46059313879470705,33060611466429074,118],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,11,12,13,14,15],25) witnessTable w (fun q => decide (([0,1,11,12,13,14,15],25).1[6]!-([0,1,11,12,13,14,15],25).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,11,12,13,14,15],25) witnessTable w
    (fun q => decide (([0,1,11,12,13,14,15],25).1[6]!-([0,1,11,12,13,14,15],25).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_47 :
    let p : List ℕ × ℕ := ([0,1,12,13,14,15,16],26)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,12,13,14,15,16],26).1 ++ q.1.map (fun x => ([0,1,12,13,14,15,16],26).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,50580165065069122,z43,118],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z40,z17,118],[],[],[],[z1,z2,45795094772802130,z17,118],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,45796524962234993,32778032968274595,117],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,12,13,14,15,16],26) witnessTable w (fun q => decide (([0,1,12,13,14,15,16],26).1[6]!-([0,1,12,13,14,15,16],26).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,12,13,14,15,16],26) witnessTable w
    (fun q => decide (([0,1,12,13,14,15,16],26).1[6]!-([0,1,12,13,14,15,16],26).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_48 :
    let p : List ℕ × ℕ := ([0,1,13,14,15,16,17],27)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,13,14,15,16,17],27).1 ++ q.1.map (fun x => ([0,1,13,14,15,16,17],27).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,50214027693019714,z58,117],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,13,14,15,16,17],27) witnessTable w (fun q => decide (([0,1,13,14,15,16,17],27).1[6]!-([0,1,13,14,15,16,17],27).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,13,14,15,16,17],27) witnessTable w
    (fun q => decide (([0,1,13,14,15,16,17],27).1[6]!-([0,1,13,14,15,16,17],27).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_49 :
    let p : List ℕ × ℕ := ([0,1,14,15,16,17,18],28)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,14,15,16,17,18],28).1 ++ q.1.map (fun x => ([0,1,14,15,16,17,18],28).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,14,15,16,17,18],28) witnessTable w (fun q => decide (([0,1,14,15,16,17,18],28).1[6]!-([0,1,14,15,16,17,18],28).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,14,15,16,17,18],28) witnessTable w
    (fun q => decide (([0,1,14,15,16,17,18],28).1[6]!-([0,1,14,15,16,17,18],28).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_50 :
    let p : List ℕ × ℕ := ([0,1,15,16,17,18,19],29)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,15,16,17,18,19],29).1 ++ q.1.map (fun x => ([0,1,15,16,17,18,19],29).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,15,16,17,18,19],29) witnessTable w (fun q => decide (([0,1,15,16,17,18,19],29).1[6]!-([0,1,15,16,17,18,19],29).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,15,16,17,18,19],29) witnessTable w
    (fun q => decide (([0,1,15,16,17,18,19],29).1[6]!-([0,1,15,16,17,18,19],29).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_51 :
    let p : List ℕ × ℕ := ([0,1,16,17,18,19,20],30)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,16,17,18,19,20],30).1 ++ q.1.map (fun x => ([0,1,16,17,18,19,20],30).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,16,17,18,19,20],30) witnessTable w (fun q => decide (([0,1,16,17,18,19,20],30).1[6]!-([0,1,16,17,18,19,20],30).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,16,17,18,19,20],30) witnessTable w
    (fun q => decide (([0,1,16,17,18,19,20],30).1[6]!-([0,1,16,17,18,19,20],30).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_52 :
    let p : List ℕ × ℕ := ([0,1,17,18,19,20,21],31)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,17,18,19,20,21],31).1 ++ q.1.map (fun x => ([0,1,17,18,19,20,21],31).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,17,18,19,20,21],31) witnessTable w (fun q => decide (([0,1,17,18,19,20,21],31).1[6]!-([0,1,17,18,19,20,21],31).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,17,18,19,20,21],31) witnessTable w
    (fun q => decide (([0,1,17,18,19,20,21],31).1[6]!-([0,1,17,18,19,20,21],31).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_53 :
    let p : List ℕ × ℕ := ([0,1,18,19,20,21,22],32)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,18,19,20,21,22],32).1 ++ q.1.map (fun x => ([0,1,18,19,20,21,22],32).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,18,19,20,21,22],32) witnessTable w (fun q => decide (([0,1,18,19,20,21,22],32).1[6]!-([0,1,18,19,20,21,22],32).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,18,19,20,21,22],32) witnessTable w
    (fun q => decide (([0,1,18,19,20,21,22],32).1[6]!-([0,1,18,19,20,21,22],32).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_54 :
    let p : List ℕ × ℕ := ([0,1,19,20,21,22,23],33)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,19,20,21,22,23],33).1 ++ q.1.map (fun x => ([0,1,19,20,21,22,23],33).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,19,20,21,22,23],33) witnessTable w (fun q => decide (([0,1,19,20,21,22,23],33).1[6]!-([0,1,19,20,21,22,23],33).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,19,20,21,22,23],33) witnessTable w
    (fun q => decide (([0,1,19,20,21,22,23],33).1[6]!-([0,1,19,20,21,22,23],33).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_55 :
    let p : List ℕ × ℕ := ([0,1,20,21,22,23,24],34)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,20,21,22,23,24],34).1 ++ q.1.map (fun x => ([0,1,20,21,22,23,24],34).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,20,21,22,23,24],34) witnessTable w (fun q => decide (([0,1,20,21,22,23,24],34).1[6]!-([0,1,20,21,22,23,24],34).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,20,21,22,23,24],34) witnessTable w
    (fun q => decide (([0,1,20,21,22,23,24],34).1[6]!-([0,1,20,21,22,23,24],34).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_56 :
    let p : List ℕ × ℕ := ([0,1,21,22,23,24,25],35)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,21,22,23,24,25],35).1 ++ q.1.map (fun x => ([0,1,21,22,23,24,25],35).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,21,22,23,24,25],35) witnessTable w (fun q => decide (([0,1,21,22,23,24,25],35).1[6]!-([0,1,21,22,23,24,25],35).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,21,22,23,24,25],35) witnessTable w
    (fun q => decide (([0,1,21,22,23,24,25],35).1[6]!-([0,1,21,22,23,24,25],35).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_57 :
    let p : List ℕ × ℕ := ([0,1,22,23,24,25,26],36)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,22,23,24,25,26],36).1 ++ q.1.map (fun x => ([0,1,22,23,24,25,26],36).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,22,23,24,25,26],36) witnessTable w (fun q => decide (([0,1,22,23,24,25,26],36).1[6]!-([0,1,22,23,24,25,26],36).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,22,23,24,25,26],36) witnessTable w
    (fun q => decide (([0,1,22,23,24,25,26],36).1[6]!-([0,1,22,23,24,25,26],36).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_58 :
    let p : List ℕ × ℕ := ([0,1,23,24,25,26,27],37)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,23,24,25,26,27],37).1 ++ q.1.map (fun x => ([0,1,23,24,25,26,27],37).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,23,24,25,26,27],37) witnessTable w (fun q => decide (([0,1,23,24,25,26,27],37).1[6]!-([0,1,23,24,25,26,27],37).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,23,24,25,26,27],37) witnessTable w
    (fun q => decide (([0,1,23,24,25,26,27],37).1[6]!-([0,1,23,24,25,26,27],37).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_59 :
    let p : List ℕ × ℕ := ([0,1,24,25,26,27,28],38)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,24,25,26,27,28],38).1 ++ q.1.map (fun x => ([0,1,24,25,26,27,28],38).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,24,25,26,27,28],38) witnessTable w (fun q => decide (([0,1,24,25,26,27,28],38).1[6]!-([0,1,24,25,26,27,28],38).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,24,25,26,27,28],38) witnessTable w
    (fun q => decide (([0,1,24,25,26,27,28],38).1[6]!-([0,1,24,25,26,27,28],38).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_60 :
    let p : List ℕ × ℕ := ([0,1,25,26,27,28,29],39)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,25,26,27,28,29],39).1 ++ q.1.map (fun x => ([0,1,25,26,27,28,29],39).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,25,26,27,28,29],39) witnessTable w (fun q => decide (([0,1,25,26,27,28,29],39).1[6]!-([0,1,25,26,27,28,29],39).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,25,26,27,28,29],39) witnessTable w
    (fun q => decide (([0,1,25,26,27,28,29],39).1[6]!-([0,1,25,26,27,28,29],39).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_61 :
    let p : List ℕ × ℕ := ([0,1,26,27,28,29,30],40)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,26,27,28,29,30],40).1 ++ q.1.map (fun x => ([0,1,26,27,28,29,30],40).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,26,27,28,29,30],40) witnessTable w (fun q => decide (([0,1,26,27,28,29,30],40).1[6]!-([0,1,26,27,28,29,30],40).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,26,27,28,29,30],40) witnessTable w
    (fun q => decide (([0,1,26,27,28,29,30],40).1[6]!-([0,1,26,27,28,29,30],40).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_62 :
    let p : List ℕ × ℕ := ([0,1,27,28,29,30,31],41)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,27,28,29,30,31],41).1 ++ q.1.map (fun x => ([0,1,27,28,29,30,31],41).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,27,28,29,30,31],41) witnessTable w (fun q => decide (([0,1,27,28,29,30,31],41).1[6]!-([0,1,27,28,29,30,31],41).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,27,28,29,30,31],41) witnessTable w
    (fun q => decide (([0,1,27,28,29,30,31],41).1[6]!-([0,1,27,28,29,30,31],41).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_63 :
    let p : List ℕ × ℕ := ([0,1,28,29,30,31,32],42)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,28,29,30,31,32],42).1 ++ q.1.map (fun x => ([0,1,28,29,30,31,32],42).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,28,29,30,31,32],42) witnessTable w (fun q => decide (([0,1,28,29,30,31,32],42).1[6]!-([0,1,28,29,30,31,32],42).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,28,29,30,31,32],42) witnessTable w
    (fun q => decide (([0,1,28,29,30,31,32],42).1[6]!-([0,1,28,29,30,31,32],42).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_64 :
    let p : List ℕ × ℕ := ([0,1,29,30,31,32,33],43)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,29,30,31,32,33],43).1 ++ q.1.map (fun x => ([0,1,29,30,31,32,33],43).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,29,30,31,32,33],43) witnessTable w (fun q => decide (([0,1,29,30,31,32,33],43).1[6]!-([0,1,29,30,31,32,33],43).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,29,30,31,32,33],43) witnessTable w
    (fun q => decide (([0,1,29,30,31,32,33],43).1[6]!-([0,1,29,30,31,32,33],43).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_65 :
    let p : List ℕ × ℕ := ([0,1,30,31,32,33,34],44)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,30,31,32,33,34],44).1 ++ q.1.map (fun x => ([0,1,30,31,32,33,34],44).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,30,31,32,33,34],44) witnessTable w (fun q => decide (([0,1,30,31,32,33,34],44).1[6]!-([0,1,30,31,32,33,34],44).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,30,31,32,33,34],44) witnessTable w
    (fun q => decide (([0,1,30,31,32,33,34],44).1[6]!-([0,1,30,31,32,33,34],44).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_66 :
    let p : List ℕ × ℕ := ([0,1,31,32,33,34,35],45)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,31,32,33,34,35],45).1 ++ q.1.map (fun x => ([0,1,31,32,33,34,35],45).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,31,32,33,34,35],45) witnessTable w (fun q => decide (([0,1,31,32,33,34,35],45).1[6]!-([0,1,31,32,33,34,35],45).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,31,32,33,34,35],45) witnessTable w
    (fun q => decide (([0,1,31,32,33,34,35],45).1[6]!-([0,1,31,32,33,34,35],45).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_67 :
    let p : List ℕ × ℕ := ([0,1,32,33,34,35,36],46)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,32,33,34,35,36],46).1 ++ q.1.map (fun x => ([0,1,32,33,34,35,36],46).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,32,33,34,35,36],46) witnessTable w (fun q => decide (([0,1,32,33,34,35,36],46).1[6]!-([0,1,32,33,34,35,36],46).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,32,33,34,35,36],46) witnessTable w
    (fun q => decide (([0,1,32,33,34,35,36],46).1[6]!-([0,1,32,33,34,35,36],46).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_68 :
    let p : List ℕ × ℕ := ([0,1,33,34,35,36,37],47)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,33,34,35,36,37],47).1 ++ q.1.map (fun x => ([0,1,33,34,35,36,37],47).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,33,34,35,36,37],47) witnessTable w (fun q => decide (([0,1,33,34,35,36,37],47).1[6]!-([0,1,33,34,35,36,37],47).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,33,34,35,36,37],47) witnessTable w
    (fun q => decide (([0,1,33,34,35,36,37],47).1[6]!-([0,1,33,34,35,36,37],47).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_69 :
    let p : List ℕ × ℕ := ([0,1,34,35,36,37,38],48)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,34,35,36,37,38],48).1 ++ q.1.map (fun x => ([0,1,34,35,36,37,38],48).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,34,35,36,37,38],48) witnessTable w (fun q => decide (([0,1,34,35,36,37,38],48).1[6]!-([0,1,34,35,36,37,38],48).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,34,35,36,37,38],48) witnessTable w
    (fun q => decide (([0,1,34,35,36,37,38],48).1[6]!-([0,1,34,35,36,37,38],48).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_70 :
    let p : List ℕ × ℕ := ([0,1,35,36,37,38,39],49)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,35,36,37,38,39],49).1 ++ q.1.map (fun x => ([0,1,35,36,37,38,39],49).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,35,36,37,38,39],49) witnessTable w (fun q => decide (([0,1,35,36,37,38,39],49).1[6]!-([0,1,35,36,37,38,39],49).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,35,36,37,38,39],49) witnessTable w
    (fun q => decide (([0,1,35,36,37,38,39],49).1[6]!-([0,1,35,36,37,38,39],49).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_71 :
    let p : List ℕ × ℕ := ([0,1,36,37,38,39,40],50)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,36,37,38,39,40],50).1 ++ q.1.map (fun x => ([0,1,36,37,38,39,40],50).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,36,37,38,39,40],50) witnessTable w (fun q => decide (([0,1,36,37,38,39,40],50).1[6]!-([0,1,36,37,38,39,40],50).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,36,37,38,39,40],50) witnessTable w
    (fun q => decide (([0,1,36,37,38,39,40],50).1[6]!-([0,1,36,37,38,39,40],50).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_72 :
    let p : List ℕ × ℕ := ([0,1,37,38,39,40,41],51)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,37,38,39,40,41],51).1 ++ q.1.map (fun x => ([0,1,37,38,39,40,41],51).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,37,38,39,40,41],51) witnessTable w (fun q => decide (([0,1,37,38,39,40,41],51).1[6]!-([0,1,37,38,39,40,41],51).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,37,38,39,40,41],51) witnessTable w
    (fun q => decide (([0,1,37,38,39,40,41],51).1[6]!-([0,1,37,38,39,40,41],51).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_73 :
    let p : List ℕ × ℕ := ([0,1,38,39,40,41,42],52)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,38,39,40,41,42],52).1 ++ q.1.map (fun x => ([0,1,38,39,40,41,42],52).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,38,39,40,41,42],52) witnessTable w (fun q => decide (([0,1,38,39,40,41,42],52).1[6]!-([0,1,38,39,40,41,42],52).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,38,39,40,41,42],52) witnessTable w
    (fun q => decide (([0,1,38,39,40,41,42],52).1[6]!-([0,1,38,39,40,41,42],52).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_74 :
    let p : List ℕ × ℕ := ([0,1,39,40,41,42,43],53)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,39,40,41,42,43],53).1 ++ q.1.map (fun x => ([0,1,39,40,41,42,43],53).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,39,40,41,42,43],53) witnessTable w (fun q => decide (([0,1,39,40,41,42,43],53).1[6]!-([0,1,39,40,41,42,43],53).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,39,40,41,42,43],53) witnessTable w
    (fun q => decide (([0,1,39,40,41,42,43],53).1[6]!-([0,1,39,40,41,42,43],53).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_75 :
    let p : List ℕ × ℕ := ([0,1,40,41,42,43,44],54)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,40,41,42,43,44],54).1 ++ q.1.map (fun x => ([0,1,40,41,42,43,44],54).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,40,41,42,43,44],54) witnessTable w (fun q => decide (([0,1,40,41,42,43,44],54).1[6]!-([0,1,40,41,42,43,44],54).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,40,41,42,43,44],54) witnessTable w
    (fun q => decide (([0,1,40,41,42,43,44],54).1[6]!-([0,1,40,41,42,43,44],54).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_76 :
    let p : List ℕ × ℕ := ([0,1,41,42,43,44,45],55)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,41,42,43,44,45],55).1 ++ q.1.map (fun x => ([0,1,41,42,43,44,45],55).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,41,42,43,44,45],55) witnessTable w (fun q => decide (([0,1,41,42,43,44,45],55).1[6]!-([0,1,41,42,43,44,45],55).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,41,42,43,44,45],55) witnessTable w
    (fun q => decide (([0,1,41,42,43,44,45],55).1[6]!-([0,1,41,42,43,44,45],55).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_77 :
    let p : List ℕ × ℕ := ([0,1,42,43,44,45,46],56)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,42,43,44,45,46],56).1 ++ q.1.map (fun x => ([0,1,42,43,44,45,46],56).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,42,43,44,45,46],56) witnessTable w (fun q => decide (([0,1,42,43,44,45,46],56).1[6]!-([0,1,42,43,44,45,46],56).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,42,43,44,45,46],56) witnessTable w
    (fun q => decide (([0,1,42,43,44,45,46],56).1[6]!-([0,1,42,43,44,45,46],56).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_78 :
    let p : List ℕ × ℕ := ([0,1,43,44,45,46,47],57)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,43,44,45,46,47],57).1 ++ q.1.map (fun x => ([0,1,43,44,45,46,47],57).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,43,44,45,46,47],57) witnessTable w (fun q => decide (([0,1,43,44,45,46,47],57).1[6]!-([0,1,43,44,45,46,47],57).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,43,44,45,46,47],57) witnessTable w
    (fun q => decide (([0,1,43,44,45,46,47],57).1[6]!-([0,1,43,44,45,46,47],57).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_79 :
    let p : List ℕ × ℕ := ([0,1,44,45,46,47,48],58)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,44,45,46,47,48],58).1 ++ q.1.map (fun x => ([0,1,44,45,46,47,48],58).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,44,45,46,47,48],58) witnessTable w (fun q => decide (([0,1,44,45,46,47,48],58).1[6]!-([0,1,44,45,46,47,48],58).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,44,45,46,47,48],58) witnessTable w
    (fun q => decide (([0,1,44,45,46,47,48],58).1[6]!-([0,1,44,45,46,47,48],58).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_80 :
    let p : List ℕ × ℕ := ([0,1,45,46,47,48,49],59)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,45,46,47,48,49],59).1 ++ q.1.map (fun x => ([0,1,45,46,47,48,49],59).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,45,46,47,48,49],59) witnessTable w (fun q => decide (([0,1,45,46,47,48,49],59).1[6]!-([0,1,45,46,47,48,49],59).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,45,46,47,48,49],59) witnessTable w
    (fun q => decide (([0,1,45,46,47,48,49],59).1[6]!-([0,1,45,46,47,48,49],59).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_81 :
    let p : List ℕ × ℕ := ([0,1,46,47,48,49,50],60)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,46,47,48,49,50],60).1 ++ q.1.map (fun x => ([0,1,46,47,48,49,50],60).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,46,47,48,49,50],60) witnessTable w (fun q => decide (([0,1,46,47,48,49,50],60).1[6]!-([0,1,46,47,48,49,50],60).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,46,47,48,49,50],60) witnessTable w
    (fun q => decide (([0,1,46,47,48,49,50],60).1[6]!-([0,1,46,47,48,49,50],60).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_82 :
    let p : List ℕ × ℕ := ([0,1,47,48,49,50,51],60)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,47,48,49,50,51],60).1 ++ q.1.map (fun x => ([0,1,47,48,49,50,51],60).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[z1,z2,z68,z69,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,47,48,49,50,51],60) witnessTable w (fun q => decide (([0,1,47,48,49,50,51],60).1[6]!-([0,1,47,48,49,50,51],60).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,47,48,49,50,51],60) witnessTable w
    (fun q => decide (([0,1,47,48,49,50,51],60).1[6]!-([0,1,47,48,49,50,51],60).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_83 :
    let p : List ℕ × ℕ := ([0,1,48,49,50,51,52],60)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,48,49,50,51,52],60).1 ++ q.1.map (fun x => ([0,1,48,49,50,51,52],60).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[z1,z7,z9,z61,117],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[z1,z2,z9,z58,117],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z38,z62,z63,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,48,49,50,51,52],60) witnessTable w (fun q => decide (([0,1,48,49,50,51,52],60).1[6]!-([0,1,48,49,50,51,52],60).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,48,49,50,51,52],60) witnessTable w
    (fun q => decide (([0,1,48,49,50,51,52],60).1[6]!-([0,1,48,49,50,51,52],60).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_84 :
    let p : List ℕ × ℕ := ([0,1,49,50,51,52,53],60)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,49,50,51,52,53],60).1 ++ q.1.map (fun x => ([0,1,49,50,51,52,53],60).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[z1,z8,z40,z15,155],[],[],[],[z0,z41,z42,z3,138],[],[],[],[z1,z7,z54,z43,118],[],[],[],[],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[z1,z2,z55,z17,118],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,49,50,51,52,53],60) witnessTable w (fun q => decide (([0,1,49,50,51,52,53],60).1[6]!-([0,1,49,50,51,52,53],60).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,49,50,51,52,53],60) witnessTable w
    (fun q => decide (([0,1,49,50,51,52,53],60).1[6]!-([0,1,49,50,51,52,53],60).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_85 :
    let p : List ℕ × ℕ := ([0,1,50,51,52,53,54],60)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,50,51,52,53,54],60).1 ++ q.1.map (fun x => ([0,1,50,51,52,53,54],60).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[z1,z8,z16,z39,123],[],[],[],[],[],[],[],[z0,z41,z42,z3,138],[],[],[],[],[],[],[],[],[],[],[],[z0,z44,z45,z3,122],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,50,51,52,53,54],60) witnessTable w (fun q => decide (([0,1,50,51,52,53,54],60).1[6]!-([0,1,50,51,52,53,54],60).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,50,51,52,53,54],60) witnessTable w
    (fun q => decide (([0,1,50,51,52,53,54],60).1[6]!-([0,1,50,51,52,53,54],60).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_86 :
    let p : List ℕ × ℕ := ([0,1,51,52,53,54,55],60)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,1,51,52,53,54,55],60).1 ++ q.1.map (fun x => ([0,1,51,52,53,54,55],60).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,z46,z11,z4,120],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,1,51,52,53,54,55],60) witnessTable w (fun q => decide (([0,1,51,52,53,54,55],60).1[6]!-([0,1,51,52,53,54,55],60).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,1,51,52,53,54,55],60) witnessTable w
    (fun q => decide (([0,1,51,52,53,54,55],60).1[6]!-([0,1,51,52,53,54,55],60).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_87 :
    let p : List ℕ × ℕ := ([0,2,3,5,7,8,9],233)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,3,5,7,8,9],233).1 ++ q.1.map (fun x => ([0,2,3,5,7,8,9],233).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[z0,z47,31948992561910948,33343190550676338,123],[z0,z47,36433969580184740,33060684497646193,118],[z0,z47,31666603126264996,32796728959857025,117],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[z0,z47,z64,z65,116],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,3,5,7,8,9],233) witnessTable w (fun q => decide (([0,2,3,5,7,8,9],233).1[6]!-([0,2,3,5,7,8,9],233).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,3,5,7,8,9],233) witnessTable w
    (fun q => decide (([0,2,3,5,7,8,9],233).1[6]!-([0,2,3,5,7,8,9],233).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_88 :
    let p : List ℕ × ℕ := ([0,2,9,11,13,15,17],23)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,9,11,13,15,17],23).1 ++ q.1.map (fun x => ([0,2,9,11,13,15,17],23).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,27709348469837984,32514150161883826,34751742004786308,122],[],[],[],[z0,27709348469837984,32514150161883826,39255341632156804,123],[],[],[],[],[],[],[],[z0,z74,32231713646293602,37846862925165443,118],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,32231786396430946,37846862925165443,118],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,9,11,13,15,17],23) witnessTable w (fun q => decide (([0,2,9,11,13,15,17],23).1[6]!-([0,2,9,11,13,15,17],23).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,9,11,13,15,17],23) witnessTable w
    (fun q => decide (([0,2,9,11,13,15,17],23).1[6]!-([0,2,9,11,13,15,17],23).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_89 :
    let p : List ℕ × ℕ := ([0,2,11,13,15,17,19],25)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,11,13,15,17,19],25).1 ++ q.1.map (fun x => ([0,2,11,13,15,17,19],25).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,23205748842467488,36999127080546914,33361886560158835,123],[],[],[],[z0,23205748842467488,36999127080546914,33361886560158835,139],[],[],[],[],[],[],[],[z0,z74,36752973127377490,z66,134],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,36771597162537554,z66,134],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,11,13,15,17,19],25) witnessTable w (fun q => decide (([0,2,11,13,15,17,19],25).1[6]!-([0,2,11,13,15,17,19],25).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,11,13,15,17,19],25) witnessTable w
    (fun q => decide (([0,2,11,13,15,17,19],25).1[6]!-([0,2,11,13,15,17,19],25).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_90 :
    let p : List ℕ × ℕ := ([0,2,13,15,17,19,21],27)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,13,15,17,19,21],27).1 ++ q.1.map (fun x => ([0,2,13,15,17,19,21],27).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,18702149215096992,z11,37846862925165443,118],[],[],[],[z0,18702149215096992,z11,37846862925165443,118],[],[],[],[],[],[],[],[z0,z74,41273895678005826,37564284125016706,117],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,46041648678982210,37564284125016706,117],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,13,15,17,19,21],27) witnessTable w (fun q => decide (([0,2,13,15,17,19,21],27).1[6]!-([0,2,13,15,17,19,21],27).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,13,15,17,19,21],27) witnessTable w
    (fun q => decide (([0,2,13,15,17,19,21],27).1[6]!-([0,2,13,15,17,19,21],27).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_91 :
    let p : List ℕ × ℕ := ([0,2,15,17,19,21,23],29)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,15,17,19,21,23],29).1 ++ q.1.map (fun x => ([0,2,15,17,19,21,23],29).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,15,17,19,21,23],29) witnessTable w (fun q => decide (([0,2,15,17,19,21,23],29).1[6]!-([0,2,15,17,19,21,23],29).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,15,17,19,21,23],29) witnessTable w
    (fun q => decide (([0,2,15,17,19,21,23],29).1[6]!-([0,2,15,17,19,21,23],29).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_92 :
    let p : List ℕ × ℕ := ([0,2,17,19,21,23,25],31)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,17,19,21,23,25],31).1 ++ q.1.map (fun x => ([0,2,17,19,21,23,25],31).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,17,19,21,23,25],31) witnessTable w (fun q => decide (([0,2,17,19,21,23,25],31).1[6]!-([0,2,17,19,21,23,25],31).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,17,19,21,23,25],31) witnessTable w
    (fun q => decide (([0,2,17,19,21,23,25],31).1[6]!-([0,2,17,19,21,23,25],31).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_93 :
    let p : List ℕ × ℕ := ([0,2,19,21,23,25,27],33)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,19,21,23,25,27],33).1 ++ q.1.map (fun x => ([0,2,19,21,23,25,27],33).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,19,21,23,25,27],33) witnessTable w (fun q => decide (([0,2,19,21,23,25,27],33).1[6]!-([0,2,19,21,23,25,27],33).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,19,21,23,25,27],33) witnessTable w
    (fun q => decide (([0,2,19,21,23,25,27],33).1[6]!-([0,2,19,21,23,25,27],33).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_94 :
    let p : List ℕ × ℕ := ([0,2,21,23,25,27,29],35)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,21,23,25,27,29],35).1 ++ q.1.map (fun x => ([0,2,21,23,25,27,29],35).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,21,23,25,27,29],35) witnessTable w (fun q => decide (([0,2,21,23,25,27,29],35).1[6]!-([0,2,21,23,25,27,29],35).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,21,23,25,27,29],35) witnessTable w
    (fun q => decide (([0,2,21,23,25,27,29],35).1[6]!-([0,2,21,23,25,27,29],35).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_95 :
    let p : List ℕ × ℕ := ([0,2,23,25,27,29,31],37)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,23,25,27,29,31],37).1 ++ q.1.map (fun x => ([0,2,23,25,27,29,31],37).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,23,25,27,29,31],37) witnessTable w (fun q => decide (([0,2,23,25,27,29,31],37).1[6]!-([0,2,23,25,27,29,31],37).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,23,25,27,29,31],37) witnessTable w
    (fun q => decide (([0,2,23,25,27,29,31],37).1[6]!-([0,2,23,25,27,29,31],37).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_96 :
    let p : List ℕ × ℕ := ([0,2,25,27,29,31,33],39)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,25,27,29,31,33],39).1 ++ q.1.map (fun x => ([0,2,25,27,29,31,33],39).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,25,27,29,31,33],39) witnessTable w (fun q => decide (([0,2,25,27,29,31,33],39).1[6]!-([0,2,25,27,29,31,33],39).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,25,27,29,31,33],39) witnessTable w
    (fun q => decide (([0,2,25,27,29,31,33],39).1[6]!-([0,2,25,27,29,31,33],39).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_97 :
    let p : List ℕ × ℕ := ([0,2,27,29,31,33,35],41)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,27,29,31,33,35],41).1 ++ q.1.map (fun x => ([0,2,27,29,31,33,35],41).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,27,29,31,33,35],41) witnessTable w (fun q => decide (([0,2,27,29,31,33,35],41).1[6]!-([0,2,27,29,31,33,35],41).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,27,29,31,33,35],41) witnessTable w
    (fun q => decide (([0,2,27,29,31,33,35],41).1[6]!-([0,2,27,29,31,33,35],41).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_98 :
    let p : List ℕ × ℕ := ([0,2,29,31,33,35,37],43)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,29,31,33,35,37],43).1 ++ q.1.map (fun x => ([0,2,29,31,33,35,37],43).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,29,31,33,35,37],43) witnessTable w (fun q => decide (([0,2,29,31,33,35,37],43).1[6]!-([0,2,29,31,33,35,37],43).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,29,31,33,35,37],43) witnessTable w
    (fun q => decide (([0,2,29,31,33,35,37],43).1[6]!-([0,2,29,31,33,35,37],43).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_99 :
    let p : List ℕ × ℕ := ([0,2,31,33,35,37,39],45)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,31,33,35,37,39],45).1 ++ q.1.map (fun x => ([0,2,31,33,35,37,39],45).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,31,33,35,37,39],45) witnessTable w (fun q => decide (([0,2,31,33,35,37,39],45).1[6]!-([0,2,31,33,35,37,39],45).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,31,33,35,37,39],45) witnessTable w
    (fun q => decide (([0,2,31,33,35,37,39],45).1[6]!-([0,2,31,33,35,37,39],45).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_100 :
    let p : List ℕ × ℕ := ([0,2,33,35,37,39,41],47)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,33,35,37,39,41],47).1 ++ q.1.map (fun x => ([0,2,33,35,37,39,41],47).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,33,35,37,39,41],47) witnessTable w (fun q => decide (([0,2,33,35,37,39,41],47).1[6]!-([0,2,33,35,37,39,41],47).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,33,35,37,39,41],47) witnessTable w
    (fun q => decide (([0,2,33,35,37,39,41],47).1[6]!-([0,2,33,35,37,39,41],47).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_101 :
    let p : List ℕ × ℕ := ([0,2,35,37,39,41,43],49)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,35,37,39,41,43],49).1 ++ q.1.map (fun x => ([0,2,35,37,39,41,43],49).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,35,37,39,41,43],49) witnessTable w (fun q => decide (([0,2,35,37,39,41,43],49).1[6]!-([0,2,35,37,39,41,43],49).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,35,37,39,41,43],49) witnessTable w
    (fun q => decide (([0,2,35,37,39,41,43],49).1[6]!-([0,2,35,37,39,41,43],49).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_102 :
    let p : List ℕ × ℕ := ([0,2,37,39,41,43,45],51)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,37,39,41,43,45],51).1 ++ q.1.map (fun x => ([0,2,37,39,41,43,45],51).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,37,39,41,43,45],51) witnessTable w (fun q => decide (([0,2,37,39,41,43,45],51).1[6]!-([0,2,37,39,41,43,45],51).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,37,39,41,43,45],51) witnessTable w
    (fun q => decide (([0,2,37,39,41,43,45],51).1[6]!-([0,2,37,39,41,43,45],51).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_103 :
    let p : List ℕ × ℕ := ([0,2,39,41,43,45,47],53)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,39,41,43,45,47],53).1 ++ q.1.map (fun x => ([0,2,39,41,43,45,47],53).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,39,41,43,45,47],53) witnessTable w (fun q => decide (([0,2,39,41,43,45,47],53).1[6]!-([0,2,39,41,43,45,47],53).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,39,41,43,45,47],53) witnessTable w
    (fun q => decide (([0,2,39,41,43,45,47],53).1[6]!-([0,2,39,41,43,45,47],53).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_104 :
    let p : List ℕ × ℕ := ([0,2,41,43,45,47,49],55)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,41,43,45,47,49],55).1 ++ q.1.map (fun x => ([0,2,41,43,45,47,49],55).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,41,43,45,47,49],55) witnessTable w (fun q => decide (([0,2,41,43,45,47,49],55).1[6]!-([0,2,41,43,45,47,49],55).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,41,43,45,47,49],55) witnessTable w
    (fun q => decide (([0,2,41,43,45,47,49],55).1[6]!-([0,2,41,43,45,47,49],55).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_105 :
    let p : List ℕ × ℕ := ([0,2,43,45,47,49,51],57)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,43,45,47,49,51],57).1 ++ q.1.map (fun x => ([0,2,43,45,47,49,51],57).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,43,45,47,49,51],57) witnessTable w (fun q => decide (([0,2,43,45,47,49,51],57).1[6]!-([0,2,43,45,47,49,51],57).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,43,45,47,49,51],57) witnessTable w
    (fun q => decide (([0,2,43,45,47,49,51],57).1[6]!-([0,2,43,45,47,49,51],57).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_106 :
    let p : List ℕ × ℕ := ([0,2,45,47,49,51,53],59)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,45,47,49,51,53],59).1 ++ q.1.map (fun x => ([0,2,45,47,49,51,53],59).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[z0,z74,z84,z85,133],[],[],[],[],[],[],[],[],[],[],[],[z0,z75,z86,z87,133],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,45,47,49,51,53],59) witnessTable w (fun q => decide (([0,2,45,47,49,51,53],59).1[6]!-([0,2,45,47,49,51,53],59).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,45,47,49,51,53],59) witnessTable w
    (fun q => decide (([0,2,45,47,49,51,53],59).1[6]!-([0,2,45,47,49,51,53],59).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_107 :
    let p : List ℕ × ℕ := ([0,2,47,49,51,53,55],60)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,2,47,49,51,53,55],60).1 ++ q.1.map (fun x => ([0,2,47,49,51,53,55],60).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[],[z0,z70,z71,z66,134],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,2,47,49,51,53,55],60) witnessTable w (fun q => decide (([0,2,47,49,51,53,55],60).1[6]!-([0,2,47,49,51,53,55],60).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,2,47,49,51,53,55],60) witnessTable w
    (fun q => decide (([0,2,47,49,51,53,55],60).1[6]!-([0,2,47,49,51,53,55],60).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessRow_108 :
    let p : List ℕ × ℕ := ([0,3,7,10,13,16,17],22)
    ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]!+q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  let w : List (List (ℕ × ℕ)) := 𝒠 (fun q c => c.flatMap (H4ReconstructionCommon.unpackWitness (([0,3,7,10,13,16,17],22).1 ++ q.1.map (fun x => ([0,3,7,10,13,16,17],22).1[5]!+q.1[6]!-x)) 7)) witnessTable ([[z0,31949134026018976,32514291626316450,33343263850398868,123],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]] : List (List ℕ))
  have hc : H4ReconstructionCommon.witnessRow 12 5 ([0,3,7,10,13,16,17],22) witnessTable w (fun q => decide (([0,3,7,10,13,16,17],22).1[6]!-([0,3,7,10,13,16,17],22).1[5]! = q.1[6]!-q.1[5]!)) = true := by
    decide +kernel
  dsimp only
  intro q hq hg hl hp hqc
  exact H4ReconstructionCommon.witnessRow_sound 12 5 ([0,3,7,10,13,16,17],22) witnessTable w
    (fun q => decide (([0,3,7,10,13,16,17],22).1[6]!-([0,3,7,10,13,16,17],22).1[5]! = q.1[6]!-q.1[5]!)) (by decide) hc q hq (by simpa only [decide_eq_true_eq] using hg) hl hp hqc








set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessAll :
    ∀ p ∈ witnessTable, ∀ q ∈ witnessTable,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]! + q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ ((p.1 ++ q.1.map (fun x => l-x)).flatMap (fun x =>
      ((p.1 ++ q.1.map (fun x => l-x)).filter (fun y => decide (x<y))).map
        (fun y => x+y))).dedup.length := by
  exact (𝒝.mpr ⟨witnessRow_0, (𝒝.mpr ⟨witnessRow_1, (𝒝.mpr ⟨witnessRow_2, (𝒝.mpr ⟨witnessRow_3, (𝒝.mpr ⟨witnessRow_4, (𝒝.mpr ⟨witnessRow_5, (𝒝.mpr ⟨witnessRow_6, (𝒝.mpr ⟨witnessRow_7, (𝒝.mpr ⟨witnessRow_8, (𝒝.mpr ⟨witnessRow_9, (𝒝.mpr ⟨witnessRow_10, (𝒝.mpr ⟨witnessRow_11, (𝒝.mpr ⟨witnessRow_12, (𝒝.mpr ⟨witnessRow_13, (𝒝.mpr ⟨witnessRow_14, (𝒝.mpr ⟨witnessRow_15, (𝒝.mpr ⟨witnessRow_16, (𝒝.mpr ⟨witnessRow_17, (𝒝.mpr ⟨witnessRow_18, (𝒝.mpr ⟨witnessRow_19, (𝒝.mpr ⟨witnessRow_20, (𝒝.mpr ⟨witnessRow_21, (𝒝.mpr ⟨witnessRow_22, (𝒝.mpr ⟨witnessRow_23, (𝒝.mpr ⟨witnessRow_24, (𝒝.mpr ⟨witnessRow_25, (𝒝.mpr ⟨witnessRow_26, (𝒝.mpr ⟨witnessRow_27, (𝒝.mpr ⟨witnessRow_28, (𝒝.mpr ⟨witnessRow_29, (𝒝.mpr ⟨witnessRow_30, (𝒝.mpr ⟨witnessRow_31, (𝒝.mpr ⟨witnessRow_32, (𝒝.mpr ⟨witnessRow_33, (𝒝.mpr ⟨witnessRow_34, (𝒝.mpr ⟨witnessRow_35, (𝒝.mpr ⟨witnessRow_36, (𝒝.mpr ⟨witnessRow_37, (𝒝.mpr ⟨witnessRow_38, (𝒝.mpr ⟨witnessRow_39, (𝒝.mpr ⟨witnessRow_40, (𝒝.mpr ⟨witnessRow_41, (𝒝.mpr ⟨witnessRow_42, (𝒝.mpr ⟨witnessRow_43, (𝒝.mpr ⟨witnessRow_44, (𝒝.mpr ⟨witnessRow_45, (𝒝.mpr ⟨witnessRow_46, (𝒝.mpr ⟨witnessRow_47, (𝒝.mpr ⟨witnessRow_48, (𝒝.mpr ⟨witnessRow_49, (𝒝.mpr ⟨witnessRow_50, (𝒝.mpr ⟨witnessRow_51, (𝒝.mpr ⟨witnessRow_52, (𝒝.mpr ⟨witnessRow_53, (𝒝.mpr ⟨witnessRow_54, (𝒝.mpr ⟨witnessRow_55, (𝒝.mpr ⟨witnessRow_56, (𝒝.mpr ⟨witnessRow_57, (𝒝.mpr ⟨witnessRow_58, (𝒝.mpr ⟨witnessRow_59, (𝒝.mpr ⟨witnessRow_60, (𝒝.mpr ⟨witnessRow_61, (𝒝.mpr ⟨witnessRow_62, (𝒝.mpr ⟨witnessRow_63, (𝒝.mpr ⟨witnessRow_64, (𝒝.mpr ⟨witnessRow_65, (𝒝.mpr ⟨witnessRow_66, (𝒝.mpr ⟨witnessRow_67, (𝒝.mpr ⟨witnessRow_68, (𝒝.mpr ⟨witnessRow_69, (𝒝.mpr ⟨witnessRow_70, (𝒝.mpr ⟨witnessRow_71, (𝒝.mpr ⟨witnessRow_72, (𝒝.mpr ⟨witnessRow_73, (𝒝.mpr ⟨witnessRow_74, (𝒝.mpr ⟨witnessRow_75, (𝒝.mpr ⟨witnessRow_76, (𝒝.mpr ⟨witnessRow_77, (𝒝.mpr ⟨witnessRow_78, (𝒝.mpr ⟨witnessRow_79, (𝒝.mpr ⟨witnessRow_80, (𝒝.mpr ⟨witnessRow_81, (𝒝.mpr ⟨witnessRow_82, (𝒝.mpr ⟨witnessRow_83, (𝒝.mpr ⟨witnessRow_84, (𝒝.mpr ⟨witnessRow_85, (𝒝.mpr ⟨witnessRow_86, (𝒝.mpr ⟨witnessRow_87, (𝒝.mpr ⟨witnessRow_88, (𝒝.mpr ⟨witnessRow_89, (𝒝.mpr ⟨witnessRow_90, (𝒝.mpr ⟨witnessRow_91, (𝒝.mpr ⟨witnessRow_92, (𝒝.mpr ⟨witnessRow_93, (𝒝.mpr ⟨witnessRow_94, (𝒝.mpr ⟨witnessRow_95, (𝒝.mpr ⟨witnessRow_96, (𝒝.mpr ⟨witnessRow_97, (𝒝.mpr ⟨witnessRow_98, (𝒝.mpr ⟨witnessRow_99, (𝒝.mpr ⟨witnessRow_100, (𝒝.mpr ⟨witnessRow_101, (𝒝.mpr ⟨witnessRow_102, (𝒝.mpr ⟨witnessRow_103, (𝒝.mpr ⟨witnessRow_104, (𝒝.mpr ⟨witnessRow_105, (𝒝.mpr ⟨witnessRow_106, (𝒝.mpr ⟨witnessRow_107, (𝒝.mpr ⟨witnessRow_108, (by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)

private def capped_pairs :
  let P : List (List ℕ × ℕ) := [([0,1,2,3,4,5,6],233),([0,1,2,3,4,5,7],233),([0,1,2,3,4,5,8],233),([0,1,2,3,4,5,9],233),([0,1,2,3,4,6,7],233),([0,1,2,3,4,6,8],233),([0,1,2,3,4,6,9],233),([0,1,2,3,4,6,10],233),([0,1,2,3,4,7,8],233),([0,1,2,3,4,7,9],233),([0,1,2,3,4,7,10],233),([0,1,2,3,4,7,11],233),([0,1,2,3,5,6,7],233),([0,1,2,3,5,6,8],233),([0,1,2,3,5,6,9],233),([0,1,2,3,5,6,11],233),([0,1,2,3,5,7,8],233),([0,1,2,3,5,7,9],233),([0,1,2,3,5,7,10],233),([0,1,2,3,5,7,12],233),([0,1,2,3,5,8,9],233),([0,1,2,3,5,8,10],233),([0,1,2,3,5,8,11],233),([0,1,2,3,5,8,13],233),([0,1,3,4,5,6,7],233),([0,1,3,4,5,6,8],233),([0,1,3,4,5,6,9],233),([0,1,3,4,5,6,10],233),([0,1,3,4,5,6,11],233),([0,1,3,4,5,7,8],233),([0,1,3,4,5,7,9],233),([0,1,3,4,5,7,10],233),([0,1,3,4,5,7,11],233),([0,1,3,4,5,7,12],233),([0,1,3,4,5,8,9],233),([0,1,3,4,5,8,11],233),([0,1,3,4,5,8,12],233),([0,1,3,4,5,8,13],233),([0,1,3,4,5,9,10],233),([0,1,3,4,5,9,12],233),([0,1,3,4,5,9,13],233),([0,1,3,4,5,9,14],233),([0,1,8,9,10,11,12],22),([0,1,8,9,10,11,17],22),([0,1,9,10,11,12,13],23),([0,1,10,11,12,13,14],24),([0,1,11,12,13,14,15],25),([0,1,12,13,14,15,16],26),([0,1,13,14,15,16,17],27),([0,1,14,15,16,17,18],28),([0,1,15,16,17,18,19],29),([0,1,16,17,18,19,20],30),([0,1,17,18,19,20,21],31),([0,1,18,19,20,21,22],32),([0,1,19,20,21,22,23],33),([0,1,20,21,22,23,24],34),([0,1,21,22,23,24,25],35),([0,1,22,23,24,25,26],36),([0,1,23,24,25,26,27],37),([0,1,24,25,26,27,28],38),([0,1,25,26,27,28,29],39),([0,1,26,27,28,29,30],40),([0,1,27,28,29,30,31],41),([0,1,28,29,30,31,32],42),([0,1,29,30,31,32,33],43),([0,1,30,31,32,33,34],44),([0,1,31,32,33,34,35],45),([0,1,32,33,34,35,36],46),([0,1,33,34,35,36,37],47),([0,1,34,35,36,37,38],48),([0,1,35,36,37,38,39],49),([0,1,36,37,38,39,40],50),([0,1,37,38,39,40,41],51),([0,1,38,39,40,41,42],52),([0,1,39,40,41,42,43],53),([0,1,40,41,42,43,44],54),([0,1,41,42,43,44,45],55),([0,1,42,43,44,45,46],56),([0,1,43,44,45,46,47],57),([0,1,44,45,46,47,48],58),([0,1,45,46,47,48,49],59),([0,1,46,47,48,49,50],60),([0,1,47,48,49,50,51],60),([0,1,48,49,50,51,52],60),([0,1,49,50,51,52,53],60),([0,1,50,51,52,53,54],60),([0,1,51,52,53,54,55],60),([0,2,3,5,7,8,9],233),([0,2,9,11,13,15,17],23),([0,2,11,13,15,17,19],25),([0,2,13,15,17,19,21],27),([0,2,15,17,19,21,23],29),([0,2,17,19,21,23,25],31),([0,2,19,21,23,25,27],33),([0,2,21,23,25,27,29],35),([0,2,23,25,27,29,31],37),([0,2,25,27,29,31,33],39),([0,2,27,29,31,33,35],41),([0,2,29,31,33,35,37],43),([0,2,31,33,35,37,39],45),([0,2,33,35,37,39,41],47),([0,2,35,37,39,41,43],49),([0,2,37,39,41,43,45],51),([0,2,39,41,43,45,47],53),([0,2,41,43,45,47,49],55),([0,2,43,45,47,49,51],57),([0,2,45,47,49,51,53],59),([0,2,47,49,51,53,55],60),([0,3,7,10,13,16,17],22)]
  ∀ p ∈ P, ∀ q ∈ P,
    p.1[6]!-p.1[5]! = q.1[6]!-q.1[5]! →
    let l := p.1[5]! + q.1[6]!
    2*12-2 ≤ l → l ≤ p.2 → l ≤ q.2 →
    3*12-7 ≤ (restrictedSumset
      (p.1.toFinset ∪ q.1.toFinset.image (fun x => l-x))).card := by
  dsimp only
  intro p hp q hq hg hl hpc hqc
  apply H4ReconstructionCommon.list_sum_bound
  exact witnessAll p hp q hq hg hl hpc hqc
end H4Reconstruction12

namespace H4Reconstruction12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixExtend : (List ℕ × ℕ) → List (List ℕ × ℕ) :=
    fun r : List ℕ × ℕ =>
    ((((r.1.tail.flatMap fun x => (r.1.tail.filter fun y => x<y).map fun y => x+y).eraseDups).filter
      (fun z => r.1.getLast! < z ∧ z+(12-r.1.length-1) ≤ r.2)).map fun z => (r.1++[z],r.2))

private def prefixRoots (x y : ℕ) : List (List ℕ × ℕ) :=
    if 0<x ∧ x<y ∧ Nat.gcd x y=1 ∧ (x,y) ≠ (1,2) ∧ (x,y) ≠ (1,3) ∧ (x,y) ≠ (2,3) then
        ([([0,x,y,x+y,2*x+y],min 60 (max (y+2*12-10) (x+y+2*12-12))),
          ([0,x,y,x+y,x+2*y],min 60 (y+2*12-10))].filter
          fun r => 2*12-2 ≤ r.2 ∧ r.1.getLast!+(12-5) ≤ r.2)
      else []

private def prefixCheck (r : List ℕ × ℕ) : Bool :=
  (if r.1.length = 7 then [r] else (prefixExtend r).flatMap prefixExtend).all
    (fun p => witnessTable.any (fun q => decide (p.1=q.1 ∧ p.2 ≤ q.2)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixSpecial : ([([0,1,2,3,4],233),([0,1,2,3,5],233),([0,1,3,4,5],233),([0,2,3,5,7,8,9],233)] : List (List ℕ × ℕ)).all prefixCheck = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_0 : (𝒞 60).all (fun y => (prefixRoots 0 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_1 : (𝒞 60).all (fun y => (prefixRoots 1 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_2 : (𝒞 60).all (fun y => (prefixRoots 2 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_3 : (𝒞 60).all (fun y => (prefixRoots 3 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_4 : (𝒞 60).all (fun y => (prefixRoots 4 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_5 : (𝒞 60).all (fun y => (prefixRoots 5 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_6 : (𝒞 60).all (fun y => (prefixRoots 6 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_7 : (𝒞 60).all (fun y => (prefixRoots 7 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_8 : (𝒞 60).all (fun y => (prefixRoots 8 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_9 : (𝒞 60).all (fun y => (prefixRoots 9 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_10 : (𝒞 60).all (fun y => (prefixRoots 10 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_11 : (𝒞 60).all (fun y => (prefixRoots 11 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_12 : (𝒞 60).all (fun y => (prefixRoots 12 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_13 : (𝒞 60).all (fun y => (prefixRoots 13 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_14 : (𝒞 60).all (fun y => (prefixRoots 14 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_15 : (𝒞 60).all (fun y => (prefixRoots 15 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_16 : (𝒞 60).all (fun y => (prefixRoots 16 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_17 : (𝒞 60).all (fun y => (prefixRoots 17 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_18 : (𝒞 60).all (fun y => (prefixRoots 18 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_19 : (𝒞 60).all (fun y => (prefixRoots 19 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_20 : (𝒞 60).all (fun y => (prefixRoots 20 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_21 : (𝒞 60).all (fun y => (prefixRoots 21 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_22 : (𝒞 60).all (fun y => (prefixRoots 22 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_23 : (𝒞 60).all (fun y => (prefixRoots 23 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_24 : (𝒞 60).all (fun y => (prefixRoots 24 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_25 : (𝒞 60).all (fun y => (prefixRoots 25 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_26 : (𝒞 60).all (fun y => (prefixRoots 26 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_27 : (𝒞 60).all (fun y => (prefixRoots 27 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_28 : (𝒞 60).all (fun y => (prefixRoots 28 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_29 : (𝒞 60).all (fun y => (prefixRoots 29 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_30 : (𝒞 60).all (fun y => (prefixRoots 30 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_31 : (𝒞 60).all (fun y => (prefixRoots 31 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_32 : (𝒞 60).all (fun y => (prefixRoots 32 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_33 : (𝒞 60).all (fun y => (prefixRoots 33 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_34 : (𝒞 60).all (fun y => (prefixRoots 34 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_35 : (𝒞 60).all (fun y => (prefixRoots 35 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_36 : (𝒞 60).all (fun y => (prefixRoots 36 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_37 : (𝒞 60).all (fun y => (prefixRoots 37 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_38 : (𝒞 60).all (fun y => (prefixRoots 38 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_39 : (𝒞 60).all (fun y => (prefixRoots 39 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_40 : (𝒞 60).all (fun y => (prefixRoots 40 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_41 : (𝒞 60).all (fun y => (prefixRoots 41 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_42 : (𝒞 60).all (fun y => (prefixRoots 42 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_43 : (𝒞 60).all (fun y => (prefixRoots 43 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_44 : (𝒞 60).all (fun y => (prefixRoots 44 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_45 : (𝒞 60).all (fun y => (prefixRoots 45 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_46 : (𝒞 60).all (fun y => (prefixRoots 46 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_47 : (𝒞 60).all (fun y => (prefixRoots 47 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_48 : (𝒞 60).all (fun y => (prefixRoots 48 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_49 : (𝒞 60).all (fun y => (prefixRoots 49 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_50 : (𝒞 60).all (fun y => (prefixRoots 50 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_51 : (𝒞 60).all (fun y => (prefixRoots 51 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_52 : (𝒞 60).all (fun y => (prefixRoots 52 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_53 : (𝒞 60).all (fun y => (prefixRoots 53 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_54 : (𝒞 60).all (fun y => (prefixRoots 54 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_55 : (𝒞 60).all (fun y => (prefixRoots 55 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_56 : (𝒞 60).all (fun y => (prefixRoots 56 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_57 : (𝒞 60).all (fun y => (prefixRoots 57 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_58 : (𝒞 60).all (fun y => (prefixRoots 58 y).all prefixCheck) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefixRow_59 : (𝒞 60).all (fun y => (prefixRoots 59 y).all prefixCheck) = true := by
  decide +kernel

private def prefixRows (x : ℕ) (hx : x < 60) :
    (𝒞 60).all (fun y => (prefixRoots x y).all prefixCheck) = true := by
  interval_cases x
  · exact prefixRow_0
  · exact prefixRow_1
  · exact prefixRow_2
  · exact prefixRow_3
  · exact prefixRow_4
  · exact prefixRow_5
  · exact prefixRow_6
  · exact prefixRow_7
  · exact prefixRow_8
  · exact prefixRow_9
  · exact prefixRow_10
  · exact prefixRow_11
  · exact prefixRow_12
  · exact prefixRow_13
  · exact prefixRow_14
  · exact prefixRow_15
  · exact prefixRow_16
  · exact prefixRow_17
  · exact prefixRow_18
  · exact prefixRow_19
  · exact prefixRow_20
  · exact prefixRow_21
  · exact prefixRow_22
  · exact prefixRow_23
  · exact prefixRow_24
  · exact prefixRow_25
  · exact prefixRow_26
  · exact prefixRow_27
  · exact prefixRow_28
  · exact prefixRow_29
  · exact prefixRow_30
  · exact prefixRow_31
  · exact prefixRow_32
  · exact prefixRow_33
  · exact prefixRow_34
  · exact prefixRow_35
  · exact prefixRow_36
  · exact prefixRow_37
  · exact prefixRow_38
  · exact prefixRow_39
  · exact prefixRow_40
  · exact prefixRow_41
  · exact prefixRow_42
  · exact prefixRow_43
  · exact prefixRow_44
  · exact prefixRow_45
  · exact prefixRow_46
  · exact prefixRow_47
  · exact prefixRow_48
  · exact prefixRow_49
  · exact prefixRow_50
  · exact prefixRow_51
  · exact prefixRow_52
  · exact prefixRow_53
  · exact prefixRow_54
  · exact prefixRow_55
  · exact prefixRow_56
  · exact prefixRow_57
  · exact prefixRow_58
  · exact prefixRow_59

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def prefix_table :
  let P : List (List ℕ × ℕ) := [([0,1,2,3,4,5,6],233),
    ([0,1,2,3,4,5,7],233),
    ([0,1,2,3,4,5,8],233),
    ([0,1,2,3,4,5,9],233),
    ([0,1,2,3,4,6,7],233),
    ([0,1,2,3,4,6,8],233),
    ([0,1,2,3,4,6,9],233),
    ([0,1,2,3,4,6,10],233),
    ([0,1,2,3,4,7,8],233),
    ([0,1,2,3,4,7,9],233),
    ([0,1,2,3,4,7,10],233),
    ([0,1,2,3,4,7,11],233),
    ([0,1,2,3,5,6,7],233),
    ([0,1,2,3,5,6,8],233),
    ([0,1,2,3,5,6,9],233),
    ([0,1,2,3,5,6,11],233),
    ([0,1,2,3,5,7,8],233),
    ([0,1,2,3,5,7,9],233),
    ([0,1,2,3,5,7,10],233),
    ([0,1,2,3,5,7,12],233),
    ([0,1,2,3,5,8,9],233),
    ([0,1,2,3,5,8,10],233),
    ([0,1,2,3,5,8,11],233),
    ([0,1,2,3,5,8,13],233),
    ([0,1,3,4,5,6,7],233),
    ([0,1,3,4,5,6,8],233),
    ([0,1,3,4,5,6,9],233),
    ([0,1,3,4,5,6,10],233),
    ([0,1,3,4,5,6,11],233),
    ([0,1,3,4,5,7,8],233),
    ([0,1,3,4,5,7,9],233),
    ([0,1,3,4,5,7,10],233),
    ([0,1,3,4,5,7,11],233),
    ([0,1,3,4,5,7,12],233),
    ([0,1,3,4,5,8,9],233),
    ([0,1,3,4,5,8,11],233),
    ([0,1,3,4,5,8,12],233),
    ([0,1,3,4,5,8,13],233),
    ([0,1,3,4,5,9,10],233),
    ([0,1,3,4,5,9,12],233),
    ([0,1,3,4,5,9,13],233),
    ([0,1,3,4,5,9,14],233),
    ([0,1,8,9,10,11,12],22),
    ([0,1,8,9,10,11,17],22),
    ([0,1,9,10,11,12,13],23),
    ([0,1,10,11,12,13,14],24),
    ([0,1,11,12,13,14,15],25),
    ([0,1,12,13,14,15,16],26),
    ([0,1,13,14,15,16,17],27),
    ([0,1,14,15,16,17,18],28),
    ([0,1,15,16,17,18,19],29),
    ([0,1,16,17,18,19,20],30),
    ([0,1,17,18,19,20,21],31),
    ([0,1,18,19,20,21,22],32),
    ([0,1,19,20,21,22,23],33),
    ([0,1,20,21,22,23,24],34),
    ([0,1,21,22,23,24,25],35),
    ([0,1,22,23,24,25,26],36),
    ([0,1,23,24,25,26,27],37),
    ([0,1,24,25,26,27,28],38),
    ([0,1,25,26,27,28,29],39),
    ([0,1,26,27,28,29,30],40),
    ([0,1,27,28,29,30,31],41),
    ([0,1,28,29,30,31,32],42),
    ([0,1,29,30,31,32,33],43),
    ([0,1,30,31,32,33,34],44),
    ([0,1,31,32,33,34,35],45),
    ([0,1,32,33,34,35,36],46),
    ([0,1,33,34,35,36,37],47),
    ([0,1,34,35,36,37,38],48),
    ([0,1,35,36,37,38,39],49),
    ([0,1,36,37,38,39,40],50),
    ([0,1,37,38,39,40,41],51),
    ([0,1,38,39,40,41,42],52),
    ([0,1,39,40,41,42,43],53),
    ([0,1,40,41,42,43,44],54),
    ([0,1,41,42,43,44,45],55),
    ([0,1,42,43,44,45,46],56),
    ([0,1,43,44,45,46,47],57),
    ([0,1,44,45,46,47,48],58),
    ([0,1,45,46,47,48,49],59),
    ([0,1,46,47,48,49,50],60),
    ([0,1,47,48,49,50,51],60),
    ([0,1,48,49,50,51,52],60),
    ([0,1,49,50,51,52,53],60),
    ([0,1,50,51,52,53,54],60),
    ([0,1,51,52,53,54,55],60),
    ([0,2,3,5,7,8,9],233),
    ([0,2,9,11,13,15,17],23),
    ([0,2,11,13,15,17,19],25),
    ([0,2,13,15,17,19,21],27),
    ([0,2,15,17,19,21,23],29),
    ([0,2,17,19,21,23,25],31),
    ([0,2,19,21,23,25,27],33),
    ([0,2,21,23,25,27,29],35),
    ([0,2,23,25,27,29,31],37),
    ([0,2,25,27,29,31,33],39),
    ([0,2,27,29,31,33,35],41),
    ([0,2,29,31,33,35,37],43),
    ([0,2,31,33,35,37,39],45),
    ([0,2,33,35,37,39,41],47),
    ([0,2,35,37,39,41,43],49),
    ([0,2,37,39,41,43,45],51),
    ([0,2,39,41,43,45,47],53),
    ([0,2,41,43,45,47,49],55),
    ([0,2,43,45,47,49,51],57),
    ([0,2,45,47,49,51,53],59),
    ([0,2,47,49,51,53,55],60),
    ([0,3,7,10,13,16,17],22)]
  let extend := fun r : List ℕ × ℕ =>
    ((((r.1.tail.flatMap fun x => (r.1.tail.filter fun y => x<y).map fun y => x+y).eraseDups).filter
      (fun z => r.1.getLast! < z ∧ z+(12-r.1.length-1) ≤ r.2)).map fun z => (r.1++[z],r.2))
  let roots : List (List ℕ × ℕ) :=
    [([0,1,2,3,4],233),([0,1,2,3,5],233),([0,1,3,4,5],233),([0,2,3,5,7,8,9],233)] ++
    ((𝒞 60).flatMap fun x => (𝒞 60).flatMap fun y =>
      if 0<x ∧ x<y ∧ Nat.gcd x y=1 ∧ (x,y) ≠ (1,2) ∧ (x,y) ≠ (1,3) ∧ (x,y) ≠ (2,3) then
        ([([0,x,y,x+y,2*x+y],min 60 (max (y+2*12-10) (x+y+2*12-12))),
          ([0,x,y,x+y,x+2*y],min 60 (y+2*12-10))].filter
          fun r => 2*12-2 ≤ r.2 ∧ r.1.getLast!+(12-5) ≤ r.2)
      else [])
  ∀ r ∈ roots, ∀ p ∈ (if r.1.length=7 then [r] else (extend r).flatMap extend),
    ∃ q ∈ P, p.1=q.1 ∧ p.2 ≤ q.2 := by
  dsimp only
  intro r hr p hp
  have hgood : prefixCheck r = true := by
    rcases 𝓚.mp hr with hs | hg
    · exact 𝒻.mp prefixSpecial r hs
    · obtain ⟨x, hx, hr⟩ := 𝒶.mp hg
      obtain ⟨y, hy, hr⟩ := 𝒶.mp hr
      have hrow := prefixRows x (𝓅.mp hx)
      exact 𝒻.mp (𝒻.mp hrow y hy) r hr
  have hh := 𝒻.mp hgood p hp
  simpa only [𝓽, decide_eq_true_eq, witnessTable] using hh

end H4Reconstruction12

namespace H4Reconstruction12
open OMA.S_arxiv_2402_01471

end H4Reconstruction12

namespace H4Reconstruction12
open OMA.S_arxiv_2402_01471
private def indexed_bound :
  let P : List (List ℕ × ℕ) := [([0,1,2,3,4,5,6],233),
    ([0,1,2,3,4,5,7],233),
    ([0,1,2,3,4,5,8],233),
    ([0,1,2,3,4,5,9],233),
    ([0,1,2,3,4,6,7],233),
    ([0,1,2,3,4,6,8],233),
    ([0,1,2,3,4,6,9],233),
    ([0,1,2,3,4,6,10],233),
    ([0,1,2,3,4,7,8],233),
    ([0,1,2,3,4,7,9],233),
    ([0,1,2,3,4,7,10],233),
    ([0,1,2,3,4,7,11],233),
    ([0,1,2,3,5,6,7],233),
    ([0,1,2,3,5,6,8],233),
    ([0,1,2,3,5,6,9],233),
    ([0,1,2,3,5,6,11],233),
    ([0,1,2,3,5,7,8],233),
    ([0,1,2,3,5,7,9],233),
    ([0,1,2,3,5,7,10],233),
    ([0,1,2,3,5,7,12],233),
    ([0,1,2,3,5,8,9],233),
    ([0,1,2,3,5,8,10],233),
    ([0,1,2,3,5,8,11],233),
    ([0,1,2,3,5,8,13],233),
    ([0,1,3,4,5,6,7],233),
    ([0,1,3,4,5,6,8],233),
    ([0,1,3,4,5,6,9],233),
    ([0,1,3,4,5,6,10],233),
    ([0,1,3,4,5,6,11],233),
    ([0,1,3,4,5,7,8],233),
    ([0,1,3,4,5,7,9],233),
    ([0,1,3,4,5,7,10],233),
    ([0,1,3,4,5,7,11],233),
    ([0,1,3,4,5,7,12],233),
    ([0,1,3,4,5,8,9],233),
    ([0,1,3,4,5,8,11],233),
    ([0,1,3,4,5,8,12],233),
    ([0,1,3,4,5,8,13],233),
    ([0,1,3,4,5,9,10],233),
    ([0,1,3,4,5,9,12],233),
    ([0,1,3,4,5,9,13],233),
    ([0,1,3,4,5,9,14],233),
    ([0,1,8,9,10,11,12],22),
    ([0,1,8,9,10,11,17],22),
    ([0,1,9,10,11,12,13],23),
    ([0,1,10,11,12,13,14],24),
    ([0,1,11,12,13,14,15],25),
    ([0,1,12,13,14,15,16],26),
    ([0,1,13,14,15,16,17],27),
    ([0,1,14,15,16,17,18],28),
    ([0,1,15,16,17,18,19],29),
    ([0,1,16,17,18,19,20],30),
    ([0,1,17,18,19,20,21],31),
    ([0,1,18,19,20,21,22],32),
    ([0,1,19,20,21,22,23],33),
    ([0,1,20,21,22,23,24],34),
    ([0,1,21,22,23,24,25],35),
    ([0,1,22,23,24,25,26],36),
    ([0,1,23,24,25,26,27],37),
    ([0,1,24,25,26,27,28],38),
    ([0,1,25,26,27,28,29],39),
    ([0,1,26,27,28,29,30],40),
    ([0,1,27,28,29,30,31],41),
    ([0,1,28,29,30,31,32],42),
    ([0,1,29,30,31,32,33],43),
    ([0,1,30,31,32,33,34],44),
    ([0,1,31,32,33,34,35],45),
    ([0,1,32,33,34,35,36],46),
    ([0,1,33,34,35,36,37],47),
    ([0,1,34,35,36,37,38],48),
    ([0,1,35,36,37,38,39],49),
    ([0,1,36,37,38,39,40],50),
    ([0,1,37,38,39,40,41],51),
    ([0,1,38,39,40,41,42],52),
    ([0,1,39,40,41,42,43],53),
    ([0,1,40,41,42,43,44],54),
    ([0,1,41,42,43,44,45],55),
    ([0,1,42,43,44,45,46],56),
    ([0,1,43,44,45,46,47],57),
    ([0,1,44,45,46,47,48],58),
    ([0,1,45,46,47,48,49],59),
    ([0,1,46,47,48,49,50],60),
    ([0,1,47,48,49,50,51],60),
    ([0,1,48,49,50,51,52],60),
    ([0,1,49,50,51,52,53],60),
    ([0,1,50,51,52,53,54],60),
    ([0,1,51,52,53,54,55],60),
    ([0,2,3,5,7,8,9],233),
    ([0,2,9,11,13,15,17],23),
    ([0,2,11,13,15,17,19],25),
    ([0,2,13,15,17,19,21],27),
    ([0,2,15,17,19,21,23],29),
    ([0,2,17,19,21,23,25],31),
    ([0,2,19,21,23,25,27],33),
    ([0,2,21,23,25,27,29],35),
    ([0,2,23,25,27,29,31],37),
    ([0,2,25,27,29,31,33],39),
    ([0,2,27,29,31,33,35],41),
    ([0,2,29,31,33,35,37],43),
    ([0,2,31,33,35,37,39],45),
    ([0,2,33,35,37,39,41],47),
    ([0,2,35,37,39,41,43],49),
    ([0,2,37,39,41,43,45],51),
    ([0,2,39,41,43,45,47],53),
    ([0,2,41,43,45,47,49],55),
    ([0,2,43,45,47,49,51],57),
    ([0,2,45,47,49,51,53],59),
    ([0,2,47,49,51,53,55],60),
    ([0,3,7,10,13,16,17],22)]
  ∀ (a : ℕ → ℕ) (l : ℕ),
    (∀ i j, i<j → j<12 → a i<a j) →
    (∀ i, i<12 → a i ≤ l) → 2*12-2 ≤ l →
    (∃ b, (((𝒞 7).map a),b) ∈ P ∧ l ≤ b) →
    (∃ b, (((𝒞 7).map (fun i => l-a (12-1-i))),b) ∈ P ∧ l ≤ b) →
    3*12-7 ≤ (restrictedSumset ((𝒡 12).image a)).card := by
  dsimp only
  intro a l hs hb hd hp hq
  obtain ⟨bp,hp,hbp⟩ := hp
  obtain ⟨bq,hq,hbq⟩ := hq
  have h5 := hb 5 (by omega)
  have h6 := hb 6 (by omega)
  have h56 := hs 5 6 (by omega) (by omega)
  have hh := capped_pairs (((𝒞 7).map a),bp) hp
    (((𝒞 7).map (fun i => l-a (12-1-i))),bq) hq
  dsimp only [𝒞, 𝒺, 𝒿, 𝓖, 𝓗] at hh
  norm_num only [𝓗,𝓖] at hh
  have hh := hh (by omega)
  have he : a 5+(l-a 5)=l := by omega
  rw [he] at hh
  have h := hh hd hbp hbq
  have hu := H4ReconstructionCommon.seven_union a 12 l (by omega) (by omega) hb
  rw [hu]
  exact h
end H4Reconstruction12

namespace H4Reconstruction12
open H4ReconstructionCommon
private def prefix_of_residual (a : ℕ → ℕ)
    (h0 : a 0=0) (hs : ∀ i j, i<j → j<12 → a i<a j)
    (hgen : ∀ s, 3 ≤ s → s<12 → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ a s=a p+a q)
    (hcop : Nat.gcd (a 1) (a 2)=1) (h3 : a 3=a 1+a 2)
    (h4 : a 4=2*a 1+a 2 ∨ a 4=a 1+2*a 2)
    (hshortA : a 4=a 1+2*a 2 → (a 1 ≠ 1 ∨ a 2 ≠ 2) → a (12-1)-a 2 ≤ 2*12-10)
    (hshortB : a 4=2*a 1+a 2 → (a 1 ≠ 1 ∨ a 2 ≠ 2) → (a 1 ≠ 1 ∨ a 2 ≠ 3) →
      (a 1=2 ∧ a 2=3 ∧ a 5=8 ∧ a 6=9) ∨
      a (12-1)-a 2 ≤ 2*12-10 ∨ a (12-1)-a 1-a 2 ≤ 2*12-12)
    (hl : 2*12-2 ≤ a (12-1)) (hdiam : a (12-1) ≤ 233)
    (hnonspecial : (a 1,a 2) ≠ (1,2) → (a 1,a 2) ≠ (1,3) → (a 1,a 2) ≠ (2,3) →
      a (12-1) ≤ 60) :
    let P : List (List ℕ × ℕ) := [([0,1,2,3,4,5,6],233),
    ([0,1,2,3,4,5,7],233),
    ([0,1,2,3,4,5,8],233),
    ([0,1,2,3,4,5,9],233),
    ([0,1,2,3,4,6,7],233),
    ([0,1,2,3,4,6,8],233),
    ([0,1,2,3,4,6,9],233),
    ([0,1,2,3,4,6,10],233),
    ([0,1,2,3,4,7,8],233),
    ([0,1,2,3,4,7,9],233),
    ([0,1,2,3,4,7,10],233),
    ([0,1,2,3,4,7,11],233),
    ([0,1,2,3,5,6,7],233),
    ([0,1,2,3,5,6,8],233),
    ([0,1,2,3,5,6,9],233),
    ([0,1,2,3,5,6,11],233),
    ([0,1,2,3,5,7,8],233),
    ([0,1,2,3,5,7,9],233),
    ([0,1,2,3,5,7,10],233),
    ([0,1,2,3,5,7,12],233),
    ([0,1,2,3,5,8,9],233),
    ([0,1,2,3,5,8,10],233),
    ([0,1,2,3,5,8,11],233),
    ([0,1,2,3,5,8,13],233),
    ([0,1,3,4,5,6,7],233),
    ([0,1,3,4,5,6,8],233),
    ([0,1,3,4,5,6,9],233),
    ([0,1,3,4,5,6,10],233),
    ([0,1,3,4,5,6,11],233),
    ([0,1,3,4,5,7,8],233),
    ([0,1,3,4,5,7,9],233),
    ([0,1,3,4,5,7,10],233),
    ([0,1,3,4,5,7,11],233),
    ([0,1,3,4,5,7,12],233),
    ([0,1,3,4,5,8,9],233),
    ([0,1,3,4,5,8,11],233),
    ([0,1,3,4,5,8,12],233),
    ([0,1,3,4,5,8,13],233),
    ([0,1,3,4,5,9,10],233),
    ([0,1,3,4,5,9,12],233),
    ([0,1,3,4,5,9,13],233),
    ([0,1,3,4,5,9,14],233),
    ([0,1,8,9,10,11,12],22),
    ([0,1,8,9,10,11,17],22),
    ([0,1,9,10,11,12,13],23),
    ([0,1,10,11,12,13,14],24),
    ([0,1,11,12,13,14,15],25),
    ([0,1,12,13,14,15,16],26),
    ([0,1,13,14,15,16,17],27),
    ([0,1,14,15,16,17,18],28),
    ([0,1,15,16,17,18,19],29),
    ([0,1,16,17,18,19,20],30),
    ([0,1,17,18,19,20,21],31),
    ([0,1,18,19,20,21,22],32),
    ([0,1,19,20,21,22,23],33),
    ([0,1,20,21,22,23,24],34),
    ([0,1,21,22,23,24,25],35),
    ([0,1,22,23,24,25,26],36),
    ([0,1,23,24,25,26,27],37),
    ([0,1,24,25,26,27,28],38),
    ([0,1,25,26,27,28,29],39),
    ([0,1,26,27,28,29,30],40),
    ([0,1,27,28,29,30,31],41),
    ([0,1,28,29,30,31,32],42),
    ([0,1,29,30,31,32,33],43),
    ([0,1,30,31,32,33,34],44),
    ([0,1,31,32,33,34,35],45),
    ([0,1,32,33,34,35,36],46),
    ([0,1,33,34,35,36,37],47),
    ([0,1,34,35,36,37,38],48),
    ([0,1,35,36,37,38,39],49),
    ([0,1,36,37,38,39,40],50),
    ([0,1,37,38,39,40,41],51),
    ([0,1,38,39,40,41,42],52),
    ([0,1,39,40,41,42,43],53),
    ([0,1,40,41,42,43,44],54),
    ([0,1,41,42,43,44,45],55),
    ([0,1,42,43,44,45,46],56),
    ([0,1,43,44,45,46,47],57),
    ([0,1,44,45,46,47,48],58),
    ([0,1,45,46,47,48,49],59),
    ([0,1,46,47,48,49,50],60),
    ([0,1,47,48,49,50,51],60),
    ([0,1,48,49,50,51,52],60),
    ([0,1,49,50,51,52,53],60),
    ([0,1,50,51,52,53,54],60),
    ([0,1,51,52,53,54,55],60),
    ([0,2,3,5,7,8,9],233),
    ([0,2,9,11,13,15,17],23),
    ([0,2,11,13,15,17,19],25),
    ([0,2,13,15,17,19,21],27),
    ([0,2,15,17,19,21,23],29),
    ([0,2,17,19,21,23,25],31),
    ([0,2,19,21,23,25,27],33),
    ([0,2,21,23,25,27,29],35),
    ([0,2,23,25,27,29,31],37),
    ([0,2,25,27,29,31,33],39),
    ([0,2,27,29,31,33,35],41),
    ([0,2,29,31,33,35,37],43),
    ([0,2,31,33,35,37,39],45),
    ([0,2,33,35,37,39,41],47),
    ([0,2,35,37,39,41,43],49),
    ([0,2,37,39,41,43,45],51),
    ([0,2,39,41,43,45,47],53),
    ([0,2,41,43,45,47,49],55),
    ([0,2,43,45,47,49,51],57),
    ([0,2,45,47,49,51,53],59),
    ([0,2,47,49,51,53,55],60),
    ([0,3,7,10,13,16,17],22)]
    ∃ b, (((𝒞 7).map a),b) ∈ P ∧ a (12-1) ≤ b := by
  let P : List (List ℕ × ℕ) := [([0,1,2,3,4,5,6],233),
    ([0,1,2,3,4,5,7],233),
    ([0,1,2,3,4,5,8],233),
    ([0,1,2,3,4,5,9],233),
    ([0,1,2,3,4,6,7],233),
    ([0,1,2,3,4,6,8],233),
    ([0,1,2,3,4,6,9],233),
    ([0,1,2,3,4,6,10],233),
    ([0,1,2,3,4,7,8],233),
    ([0,1,2,3,4,7,9],233),
    ([0,1,2,3,4,7,10],233),
    ([0,1,2,3,4,7,11],233),
    ([0,1,2,3,5,6,7],233),
    ([0,1,2,3,5,6,8],233),
    ([0,1,2,3,5,6,9],233),
    ([0,1,2,3,5,6,11],233),
    ([0,1,2,3,5,7,8],233),
    ([0,1,2,3,5,7,9],233),
    ([0,1,2,3,5,7,10],233),
    ([0,1,2,3,5,7,12],233),
    ([0,1,2,3,5,8,9],233),
    ([0,1,2,3,5,8,10],233),
    ([0,1,2,3,5,8,11],233),
    ([0,1,2,3,5,8,13],233),
    ([0,1,3,4,5,6,7],233),
    ([0,1,3,4,5,6,8],233),
    ([0,1,3,4,5,6,9],233),
    ([0,1,3,4,5,6,10],233),
    ([0,1,3,4,5,6,11],233),
    ([0,1,3,4,5,7,8],233),
    ([0,1,3,4,5,7,9],233),
    ([0,1,3,4,5,7,10],233),
    ([0,1,3,4,5,7,11],233),
    ([0,1,3,4,5,7,12],233),
    ([0,1,3,4,5,8,9],233),
    ([0,1,3,4,5,8,11],233),
    ([0,1,3,4,5,8,12],233),
    ([0,1,3,4,5,8,13],233),
    ([0,1,3,4,5,9,10],233),
    ([0,1,3,4,5,9,12],233),
    ([0,1,3,4,5,9,13],233),
    ([0,1,3,4,5,9,14],233),
    ([0,1,8,9,10,11,12],22),
    ([0,1,8,9,10,11,17],22),
    ([0,1,9,10,11,12,13],23),
    ([0,1,10,11,12,13,14],24),
    ([0,1,11,12,13,14,15],25),
    ([0,1,12,13,14,15,16],26),
    ([0,1,13,14,15,16,17],27),
    ([0,1,14,15,16,17,18],28),
    ([0,1,15,16,17,18,19],29),
    ([0,1,16,17,18,19,20],30),
    ([0,1,17,18,19,20,21],31),
    ([0,1,18,19,20,21,22],32),
    ([0,1,19,20,21,22,23],33),
    ([0,1,20,21,22,23,24],34),
    ([0,1,21,22,23,24,25],35),
    ([0,1,22,23,24,25,26],36),
    ([0,1,23,24,25,26,27],37),
    ([0,1,24,25,26,27,28],38),
    ([0,1,25,26,27,28,29],39),
    ([0,1,26,27,28,29,30],40),
    ([0,1,27,28,29,30,31],41),
    ([0,1,28,29,30,31,32],42),
    ([0,1,29,30,31,32,33],43),
    ([0,1,30,31,32,33,34],44),
    ([0,1,31,32,33,34,35],45),
    ([0,1,32,33,34,35,36],46),
    ([0,1,33,34,35,36,37],47),
    ([0,1,34,35,36,37,38],48),
    ([0,1,35,36,37,38,39],49),
    ([0,1,36,37,38,39,40],50),
    ([0,1,37,38,39,40,41],51),
    ([0,1,38,39,40,41,42],52),
    ([0,1,39,40,41,42,43],53),
    ([0,1,40,41,42,43,44],54),
    ([0,1,41,42,43,44,45],55),
    ([0,1,42,43,44,45,46],56),
    ([0,1,43,44,45,46,47],57),
    ([0,1,44,45,46,47,48],58),
    ([0,1,45,46,47,48,49],59),
    ([0,1,46,47,48,49,50],60),
    ([0,1,47,48,49,50,51],60),
    ([0,1,48,49,50,51,52],60),
    ([0,1,49,50,51,52,53],60),
    ([0,1,50,51,52,53,54],60),
    ([0,1,51,52,53,54,55],60),
    ([0,2,3,5,7,8,9],233),
    ([0,2,9,11,13,15,17],23),
    ([0,2,11,13,15,17,19],25),
    ([0,2,13,15,17,19,21],27),
    ([0,2,15,17,19,21,23],29),
    ([0,2,17,19,21,23,25],31),
    ([0,2,19,21,23,25,27],33),
    ([0,2,21,23,25,27,29],35),
    ([0,2,23,25,27,29,31],37),
    ([0,2,25,27,29,31,33],39),
    ([0,2,27,29,31,33,35],41),
    ([0,2,29,31,33,35,37],43),
    ([0,2,31,33,35,37,39],45),
    ([0,2,33,35,37,39,41],47),
    ([0,2,35,37,39,41,43],49),
    ([0,2,37,39,41,43,45],51),
    ([0,2,39,41,43,45,47],53),
    ([0,2,41,43,45,47,49],55),
    ([0,2,43,45,47,49,51],57),
    ([0,2,45,47,49,51,53],59),
    ([0,2,47,49,51,53,55],60),
    ([0,3,7,10,13,16,17],22)]
  let extend := fun r : List ℕ × ℕ =>
    ((((r.1.tail.flatMap fun x => (r.1.tail.filter fun y => x<y).map fun y => x+y).eraseDups).filter
      (fun z => r.1.getLast! < z ∧ z+(12-r.1.length-1) ≤ r.2)).map fun z => (r.1++[z],r.2))
  let roots : List (List ℕ × ℕ) :=
    [([0,1,2,3,4],233),([0,1,2,3,5],233),([0,1,3,4,5],233),([0,2,3,5,7,8,9],233)] ++
    ((𝒞 60).flatMap fun x => (𝒞 60).flatMap fun y =>
      if 0<x ∧ x<y ∧ Nat.gcd x y=1 ∧ (x,y) ≠ (1,2) ∧ (x,y) ≠ (1,3) ∧ (x,y) ≠ (2,3) then
        ([([0,x,y,x+y,2*x+y],min 60 (max (y+2*12-10) (x+y+2*12-12))),
          ([0,x,y,x+y,x+2*y],min 60 (y+2*12-10))].filter
          fun r => 2*12-2 ≤ r.2 ∧ r.1.getLast!+(12-5) ≤ r.2)
      else [])

  change ∃ b, (((𝒞 7).map a),b) ∈ P ∧ a (12-1) ≤ b
  have cover : ∀ r ∈ roots, ∀ p ∈ (if r.1.length=7 then [r] else (extend r).flatMap extend),
      ∃ q ∈ P, p.1=q.1 ∧ p.2 ≤ q.2 := prefix_table
  have five (b : ℕ) (hr : (((𝒞 5).map a),b) ∈ roots) (hb : a (12-1) ≤ b) :
      ∃ c, (((𝒞 7).map a),c) ∈ P ∧ a (12-1) ≤ c := by
    have hext := five_to_seven a 12 b (by omega) hs hb hgen
    have hp : (((𝒞 7).map a),b) ∈
        (if (((𝒞 5).map a),b).1.length=7 then [(((𝒞 5).map a),b)]
          else (extend (((𝒞 5).map a),b)).flatMap extend) := by
      change (((𝒞 7).map a),b) ∈ (extend (((𝒞 5).map a),b)).flatMap extend
      exact hext
    obtain ⟨q,hq,he,hbq⟩ := cover _ hr _ hp
    refine ⟨q.2,?_,hb.trans hbq⟩
    have he' : (((𝒞 7).map a),q.2)=q := Prod.ext he rfl
    rwa [he']
  have hx : 0<a 1 := by have := hs 0 1 (by omega) (by omega); omega
  have hxy := hs 1 2 (by omega) (by omega)
  have hyL := hs 2 (12-1) (by omega) (by omega)
  have fit := index_spacing a 12 hs 4 (12-1) (by omega) (by omega)
  by_cases hn12 : (a 1,a 2)=(1,2)
  · have hseed := Prod.mk.inj hn12
    rcases h4 with h4 | h4
    · apply five 233 ?_ hdiam
      dsimp only [roots]
      apply 𝓀
      simp [𝒞,𝒺,h0,hseed.1,hseed.2,h3,h4]
    · apply five 233 ?_ hdiam
      dsimp only [roots]
      apply 𝓀
      simp [𝒞,𝒺,h0,hseed.1,hseed.2,h3,h4]
  by_cases hn13 : (a 1,a 2)=(1,3)
  · have hseed := Prod.mk.inj hn13
    have h4' : a 4=5 := by
      rcases h4 with h | h
      · omega
      · have hh := hshortA h (by omega)
        omega
    apply five 233 ?_ hdiam
    dsimp only [roots]
    apply 𝓀
    simp [𝒞,𝒺,h0,hseed.1,hseed.2,h3,h4']
  by_cases hn23 : (a 1,a 2)=(2,3)
  · have hseed := Prod.mk.inj hn23
    have h4' : a 4=7 := by
      rcases h4 with h | h
      · omega
      · have hh := hshortA h (by omega)
        omega
    have hh := hshortB (by omega) (by omega) (by omega)
    have h5 : a 5=8 := by omega
    have h6 : a 6=9 := by omega
    have he : ((𝒞 7).map a)=[0,2,3,5,7,8,9] := by
      simp [𝒞,𝒺,h0,hseed.1,hseed.2,h3,h4',h5,h6]
    have hr : ([0,2,3,5,7,8,9],233) ∈ roots := by
      dsimp only [roots]
      exact 𝓀 _ (by simp)
    have hp : ([0,2,3,5,7,8,9],233) ∈
        (if ([0,2,3,5,7,8,9],233).1.length=7 then [([0,2,3,5,7,8,9],233)]
          else (extend ([0,2,3,5,7,8,9],233)).flatMap extend) := by simp
    obtain ⟨q,hq,heq,hbq⟩ := cover _ hr _ hp
    refine ⟨q.2,?_,hdiam.trans hbq⟩
    have hpair : (((𝒞 7).map a),q.2)=q := Prod.ext (he.trans heq) rfl
    rwa [hpair]
  have hn12' : a 1 ≠ 1 ∨ a 2 ≠ 2 := by by_contra hn; push Not at hn; exact hn12 (Prod.ext hn.1 hn.2)
  have hn13' : a 1 ≠ 1 ∨ a 2 ≠ 3 := by by_contra hn; push Not at hn; exact hn13 (Prod.ext hn.1 hn.2)
  have hcap := hnonspecial hn12 hn13 hn23
  have generic (b z : ℕ) (hz : a 4=z) (hb : a (12-1) ≤ b)
      (hr : ([0,a 1,a 2,a 1+a 2,z],b) ∈
        [([0,a 1,a 2,a 1+a 2,2*a 1+a 2],min 60 (max (a 2+2*12-10) (a 1+a 2+2*12-12))),
         ([0,a 1,a 2,a 1+a 2,a 1+2*a 2],min 60 (a 2+2*12-10))]) :
      ∃ c, (((𝒞 7).map a),c) ∈ P ∧ a (12-1) ≤ c := by
    apply five b ?_ hb
    have he : ((𝒞 5).map a)=[0,a 1,a 2,a 1+a 2,z] := by
      simp [𝒞,𝒺,h0,h3,hz]
    rw [he]
    dsimp only [roots]
    apply 𝓲
    apply 𝒶.mpr
    refine ⟨a 1,𝓅.mpr (by omega),?_⟩
    apply 𝒶.mpr
    refine ⟨a 2,𝓅.mpr (by omega),?_⟩
    rw [if_pos ⟨hx,hxy,hcop,hn12,hn13,hn23⟩]
    apply 𝒾.mpr
    refine ⟨hr,?_⟩
    change decide (2*12-2 ≤ b ∧ z+(12-5) ≤ b)=true
    apply decide_eq_true
    constructor <;> omega
  rcases h4 with h4 | h4
  · have hh := hshortB h4 hn12' hn13'
    have hc : a (12-1)-a 2 ≤ 2*12-10 ∨ a (12-1)-a 1-a 2 ≤ 2*12-12 := by
      rcases hh with hh | hh
      · exact False.elim (hn23 (Prod.ext hh.1 hh.2.1))
      · exact hh
    apply generic (min 60 (max (a 2+2*12-10) (a 1+a 2+2*12-12))) (2*a 1+a 2) h4
    · omega
    · simp
  · have hh := hshortA h4 hn12'
    apply generic (min 60 (a 2+2*12-10)) (a 1+2*a 2) h4
    · omega
    · simp
end H4Reconstruction12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem proved :
∀ (a : ℕ → ℕ), 2*12-2 ≤ a (12-1) →
  (∀ (b : ℕ → ℕ), (b = a ∨ b = (fun i => a (12-1)-a (12-1-i))) →
    b 0=0 ∧ (∀ i j, i<j → j<12 → b i<b j) ∧
    (∀ s, 3 ≤ s → s<12 → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ b s=b p+b q) ∧
    Nat.gcd (b 1) (b 2)=1 ∧ b 3=b 1+b 2 ∧
    (b 4=2*b 1+b 2 ∨ b 4=b 1+2*b 2) ∧
    (b 4=b 1+2*b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → b (12-1)-b 2 ≤ 2*12-10) ∧
    (b 4=2*b 1+b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → (b 1 ≠ 1 ∨ b 2 ≠ 3) →
      (b 1=2 ∧ b 2=3 ∧ b 5=8 ∧ b 6=9) ∨
      b (12-1)-b 2 ≤ 2*12-10 ∨ b (12-1)-b 1-b 2 ≤ 2*12-12) ∧
    b (12-1) ≤ 233 ∧
    ((b 1,b 2) ≠ (1,2) → (b 1,b 2) ≠ (1,3) → (b 1,b 2) ≠ (2,3) → b (12-1) ≤ 60)) →
  3*12-7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset ((𝒡 12).image a)).card := by
  intro a hl hall
  let r := fun i : ℕ => a (12-1)-a (12-1-i)
  obtain ⟨h0,hs,hgen,hcop,h3,h4,hshortA,hshortB,hdiam,hcap⟩ := hall a (Or.inl rfl)
  obtain ⟨hr0,hrs,hrgen,hrcop,hr3,hr4,hrA,hrB,hrdiam,hrcap⟩ := hall r (Or.inr rfl)
  have hrl : r (12-1)=a (12-1) := by simp [r,h0]
  have hp := H4Reconstruction12.prefix_of_residual a h0 hs hgen hcop h3 h4 hshortA hshortB hl hdiam hcap
  have hq := H4Reconstruction12.prefix_of_residual r hr0 hrs hrgen hrcop hr3 hr4 hrA hrB (by omega) hrdiam hrcap
  rw [hrl] at hq
  have hb : ∀ i, i<12 → a i ≤ a (12-1) := by
    intro i hi
    by_cases he : i=12-1
    · rw [he]
    · exact 𝓱 (hs i (12-1) (by omega) (by omega))
  exact H4Reconstruction12.indexed_bound a (a (12-1)) hs hb hl hp hq

end C1

theorem arxiv_2402_01471_R2_H4_R1_H3_case1Proof : OMA.R_arxiv_2402_01471_R2_H4_R1_H3_R1.H1 := C1.proved

end OMACombCase1


namespace OMACombCase2


namespace C2
open OMA.S_arxiv_2402_01471

private def mergeUniq : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, _ => []
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | n + 1, x :: xs, y :: ys =>
    if x < y then x :: mergeUniq n xs (y :: ys)
    else if y < x then y :: mergeUniq n (x :: xs) ys
    else x :: mergeUniq n xs ys

private lemma mergeUniq_mem {z : ℕ} : ∀ {n : ℕ} {xs ys : List ℕ},
    z ∈ mergeUniq n xs ys → z ∈ xs ∨ z ∈ ys
  | 0, _, _, h => by simp [mergeUniq] at h
  | _ + 1, [], _, h => Or.inr h
  | _ + 1, _ :: _, [], h => Or.inl h
  | _ + 1, x :: xs, y :: ys, h => by
    unfold mergeUniq at h
    split_ifs at h
    · rcases 𝒩.mp h with rfl | h
      · exact Or.inl (by simp)
      · rcases mergeUniq_mem h with h | h
        · exact Or.inl (𝓈 _ h)
        · exact Or.inr h
    · rcases 𝒩.mp h with rfl | h
      · exact Or.inr (by simp)
      · rcases mergeUniq_mem h with h | h
        · exact Or.inl h
        · exact Or.inr (𝓈 _ h)
    · rcases 𝒩.mp h with rfl | h
      · exact Or.inl (by simp)
      · rcases mergeUniq_mem h with h | h
        · exact Or.inl (𝓈 _ h)
        · exact Or.inr (𝓈 _ h)

private def pairsOf : List ℕ → List ℕ
  | [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12] =>
    let l0 := [b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12].map (b0 + ·) ++
              [b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11].map (· + b12)
    let l1 := [b2,b3,b4,b5,b6,b7,b8,b9,b10,b11].map (b1 + ·)
    let l2 := [b2,b3,b4,b5,b6,b7,b8,b9,b10].map (· + b11)
    let l3 := [b3,b4,b5,b6,b7,b8,b9,b10].map (b2 + ·)
    let l4 := [b3,b4,b5,b6,b7,b8,b9].map (· + b10)
    mergeUniq 60 l0 (mergeUniq 40 (mergeUniq 25 l1 l2) (mergeUniq 20 l3 l4))
  | _ => []

private def isStrict : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: xs => decide (x < y) && isStrict (y :: xs)

private lemma isStrict_pairwise : ∀ {xs : List ℕ}, isStrict xs = true → xs.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => 𝔗 _ _
  | x :: y :: xs, h => by
    simp only [isStrict, 𝓐, decide_eq_true_eq] at h
    have hp := isStrict_pairwise h.2
    refine 𝓸.mpr ⟨fun z hz => ?_, hp⟩
    rcases 𝒩.mp hz with rfl | hz
    · exact h.1
    · exact h.1.trans ((𝓸.mp hp).1 z hz)

private lemma pairsOf_card (B : List ℕ) (S : Finset ℕ) (hB : ∀ x ∈ B, x ∈ S)
    (hBs : isStrict B = true) (hs : isStrict (pairsOf B) = true) :
    (pairsOf B).length ≤ (restrictedSumset S).card := by
  have hnodup : (pairsOf B).Nodup := (isStrict_pairwise hs).imp fun h => 𝔂 h
  rw [← 𝓬 hnodup]
  apply 𝒽
  intro z hz
  have hz' := 𝓄.mp hz
  unfold pairsOf at hz'
  split at hz'
  · rename_i b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12
    simp only [isStrict, 𝓐, decide_eq_true_eq] at hBs
    rcases hBs with ⟨h01,h12,h23,h34,h45,h56,h67,h78,h89,h9a,hab,hbc,-⟩
    have addS : ∀ x y, x ∈ S → y ∈ S → x ≠ y → x + y ∈ restrictedSumset S :=
      fun _ _ hx hy hne => OMA.R_arxiv_2402_01471_R2.add_mem_restrictedSumset hx hy hne
    rcases mergeUniq_mem hz' with h | h
    · rcases 𝓚.mp h with h | h
      · obtain ⟨y, hy, rfl⟩ := 𝒳.mp h
        simp only [𝒩, 𝒨, or_false] at hy
        rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact addS _ _ (hB _ (by simp)) (hB _ (by simp)) (by omega)
      · obtain ⟨y, hy, rfl⟩ := 𝒳.mp h
        simp only [𝒩, 𝒨, or_false] at hy
        rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact addS _ _ (hB _ (by simp)) (hB _ (by simp)) (by omega)
    · rcases mergeUniq_mem h with h | h <;> rcases mergeUniq_mem h with h | h
      · obtain ⟨y, hy, rfl⟩ := 𝒳.mp h
        simp only [𝒩, 𝒨, or_false] at hy
        rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact addS _ _ (hB _ (by simp)) (hB _ (by simp)) (by omega)
      · obtain ⟨y, hy, rfl⟩ := 𝒳.mp h
        simp only [𝒩, 𝒨, or_false] at hy
        rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact addS _ _ (hB _ (by simp)) (hB _ (by simp)) (by omega)
      · obtain ⟨y, hy, rfl⟩ := 𝒳.mp h
        simp only [𝒩, 𝒨, or_false] at hy
        rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact addS _ _ (hB _ (by simp)) (hB _ (by simp)) (by omega)
      · obtain ⟨y, hy, rfl⟩ := 𝒳.mp h
        simp only [𝒩, 𝒨, or_false] at hy
        rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          exact addS _ _ (hB _ (by simp)) (hB _ (by simp)) (by omega)
  · simp at hz'

private def extend (r : List ℕ × ℕ) : List (List ℕ × ℕ) :=
  ((((r.1.tail.flatMap fun x => (r.1.tail.filter fun y => x < y).map fun y => x + y).eraseDups).filter
    (fun z => r.1.getLast! < z ∧ z + (13 - r.1.length - 1) ≤ r.2)).map fun z => (r.1 ++ [z], r.2))

private def rootsOf (x : ℕ) : List (List ℕ × ℕ) :=
  (𝔖 (x + 1) (62 - x)).flatMap fun y =>
    if 0 < x ∧ Nat.gcd x y = 1 ∧ (x, y) ≠ (1, 2) ∧ (x, y) ≠ (1, 3) ∧ (x, y) ≠ (2, 3) then
      ([([0,x,y,x+y,2*x+y], min 70 (max (y + 16) (x + y + 14))),
        ([0,x,y,x+y,x+2*y], min 70 (y + 16))].filter
        fun r => 24 ≤ r.2 ∧ r.1.getLast! + 8 ≤ r.2)
    else []

private def roots : List (List ℕ × ℕ) :=
  [([0,1,2,3,4],377),([0,1,2,3,5],377),([0,1,3,4,5],377),([0,2,3,5,7,8,9],377)] ++
  ((𝒞 21).flatMap rootsOf)

private def P : List (List ℕ × ℕ) :=
  [([0,1,2,3,4,5,6],377),([0,1,2,3,4,5,7],377),([0,1,2,3,4,5,8],377),([0,1,2,3,4,5,9],377),([0,1,2,3,4,6,7],377),([0,1,2,3,4,6,8],377),([0,1,2,3,4,6,9],377),([0,1,2,3,4,6,10],377),([0,1,2,3,4,7,8],377),([0,1,2,3,4,7,9],377),([0,1,2,3,4,7,10],377),([0,1,2,3,4,7,11],377),([0,1,2,3,5,6,7],377),([0,1,2,3,5,6,8],377),([0,1,2,3,5,6,9],377),([0,1,2,3,5,6,11],377),([0,1,2,3,5,7,8],377),([0,1,2,3,5,7,9],377),([0,1,2,3,5,7,10],377),([0,1,2,3,5,7,12],377),([0,1,2,3,5,8,9],377),([0,1,2,3,5,8,10],377),([0,1,2,3,5,8,11],377),([0,1,2,3,5,8,13],377),([0,1,3,4,5,6,7],377),([0,1,3,4,5,6,8],377),([0,1,3,4,5,6,9],377),([0,1,3,4,5,6,10],377),([0,1,3,4,5,6,11],377),([0,1,3,4,5,7,8],377),([0,1,3,4,5,7,9],377),([0,1,3,4,5,7,10],377),([0,1,3,4,5,7,11],377),([0,1,3,4,5,7,12],377),([0,1,3,4,5,8,9],377),([0,1,3,4,5,8,11],377),([0,1,3,4,5,8,12],377),([0,1,3,4,5,8,13],377),([0,1,3,4,5,9,10],377),([0,1,3,4,5,9,12],377),([0,1,3,4,5,9,13],377),([0,1,3,4,5,9,14],377),([0,1,8,9,10,11,12],24),([0,1,8,9,10,11,17],24),([0,1,8,9,10,11,18],24),([0,1,8,9,10,17,18],24),([0,1,9,10,11,12,13],25),([0,1,9,10,11,12,19],25)]
  ++ (𝒞 51).map (fun k => ([0,1,k+10,k+11,k+12,k+13,k+14],min 70 (k+26)))
  ++ [([0,2,3,5,7,8,9],377)]
  ++ (𝒞 24).map (fun k => ([0,2,2*k+9,2*k+11,2*k+13,2*k+15,2*k+17],min 70 (2*k+25)))
  ++ [([0,3,7,10,13,16,17],24),([0,3,8,11,14,17,19],25),([0,4,7,11,15,18,19],25)]

private lemma P_len : P.length = 127 := by decide +kernel

private def prefixCheck (r : List ℕ × ℕ) : Bool :=
  (if r.1.length = 7 then [r] else (extend r).flatMap extend).all fun p =>
    P.any fun q => decide (p.1 = q.1 ∧ p.2 ≤ q.2)

private lemma prefix_special :
    ([([0,1,2,3,4],377),([0,1,2,3,5],377),([0,1,3,4,5],377),([0,2,3,5,7,8,9],377)] : List (List ℕ × ℕ)).all prefixCheck = true := by
  decide +kernel

private lemma prefix_gen : ∀ x : Fin 21, (rootsOf x.1).all prefixCheck = true := by
  intro x; fin_cases x <;> decide +kernel

private def checkRow (p : List ℕ × ℕ) (qs : List (List ℕ × ℕ)) : Bool :=
  qs.all fun q =>
    let l := p.1[6]! + q.1[6]!
    if decide (24 ≤ l ∧ l ≤ p.2 ∧ l ≤ q.2) then
      let B := p.1 ++ q.1.reverse.tail.map (l - ·)
      let s := pairsOf B
      isStrict B && decide (32 ≤ s.length) && isStrict s
    else true

private def checkAt (k : ℕ) : Bool :=
  match P.drop k with
  | [] => true
  | p :: ps => checkRow p (p :: ps)

private theorem ok0 : ∀ i : Fin 16, checkAt (8 * i.1 + 0) = true := by intro i; fin_cases i <;> decide +kernel
private theorem ok1 : ∀ i : Fin 16, checkAt (8 * i.1 + 1) = true := by intro i; fin_cases i <;> decide +kernel
private theorem ok2 : ∀ i : Fin 16, checkAt (8 * i.1 + 2) = true := by intro i; fin_cases i <;> decide +kernel
private theorem ok3 : ∀ i : Fin 16, checkAt (8 * i.1 + 3) = true := by intro i; fin_cases i <;> decide +kernel
private theorem ok4 : ∀ i : Fin 16, checkAt (8 * i.1 + 4) = true := by intro i; fin_cases i <;> decide +kernel
private theorem ok5 : ∀ i : Fin 16, checkAt (8 * i.1 + 5) = true := by intro i; fin_cases i <;> decide +kernel
private theorem ok6 : ∀ i : Fin 16, checkAt (8 * i.1 + 6) = true := by intro i; fin_cases i <;> decide +kernel
private theorem ok7 : ∀ i : Fin 16, checkAt (8 * i.1 + 7) = true := by intro i; fin_cases i <;> decide +kernel

private lemma checkAt_ok (k : ℕ) (hk : k < 127) : checkAt k = true := by
  have hq : k / 8 < 16 := by omega
  have hr : k % 8 < 8 := by omega
  have heq : 8 * (k / 8) + k % 8 = k := by omega
  rw [← heq]
  interval_cases r : k % 8
  · exact ok0 ⟨k / 8, hq⟩
  · exact ok1 ⟨k / 8, hq⟩
  · exact ok2 ⟨k / 8, hq⟩
  · exact ok3 ⟨k / 8, hq⟩
  · exact ok4 ⟨k / 8, hq⟩
  · exact ok5 ⟨k / 8, hq⟩
  · exact ok6 ⟨k / 8, hq⟩
  · exact ok7 ⟨k / 8, hq⟩

private lemma checkPair_sound (p q : List ℕ × ℕ) (hp : p ∈ P) (hq : q ∈ P) :
    let l := p.1[6]! + q.1[6]!
    24 ≤ l → l ≤ p.2 → l ≤ q.2 →
    (let B := p.1 ++ q.1.reverse.tail.map (l - ·)
     isStrict B = true ∧ 32 ≤ (pairsOf B).length ∧ isStrict (pairsOf B) = true) ∨
    (let B := q.1 ++ p.1.reverse.tail.map (l - ·)
     isStrict B = true ∧ 32 ≤ (pairsOf B).length ∧ isStrict (pairsOf B) = true) := by
  obtain ⟨i, hi, rfl⟩ := 𝓷 hp
  obtain ⟨j, hj, rfl⟩ := 𝓷 hq
  have step : ∀ (a b : ℕ) (ha : a < P.length) (hb : b < P.length), a ≤ b →
      let x := P[a]; let y := P[b]; let l := x.1[6]! + y.1[6]!
      24 ≤ l → l ≤ x.2 → l ≤ y.2 →
      let B := x.1 ++ y.1.reverse.tail.map (l - ·)
      isStrict B = true ∧ 32 ≤ (pairsOf B).length ∧ isStrict (pairsOf B) = true := by
    intro a b ha hb hab x y l hl hx hy
    have hck : checkAt a = true := checkAt_ok a (P_len ▸ ha)
    have hdrop : P.drop a = P[a] :: P.drop (a + 1) := 𝔟 ha
    have hmem : P[b] ∈ P.drop a := by
      rw [𝔚]
      refine ⟨b - a, by simp; omega, ?_⟩
      simp [show a + (b - a) = b by omega]
    rw [checkAt, hdrop] at hck
    rw [hdrop] at hmem
    have hr := 𝒻.mp hck P[b] hmem
    dsimp only at hr
    simpa only [x, y, l, hl, hx, hy, and_self, decide_true, ite_true, 𝓐,
      decide_eq_true_eq, and_assoc] using hr
  dsimp only
  intro hl hp2 hq2
  rcases Nat.le_total i j with hij | hji
  · exact Or.inl (step i j hi hj hij hl hp2 hq2)
  · refine Or.inr ?_
    have h := step j i hj hi hji
    dsimp only at h
    rw [𝔅] at h
    exact h hl hq2 hp2

private lemma seven_union (a : ℕ → ℕ) (l : ℕ) (hb : ∀ i < 13, a i ≤ l) :
    (𝒡 13).image a =
      ((𝒞 7).map a).toFinset ∪
      (((𝒞 7).map (fun i => l - a (12 - i))).toFinset.image (l - ·)) := by
  ext z
  simp only [𝒜, 𝒢, 𝒱, 𝓄, 𝒳, 𝓅]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hi7 : i < 7
    · exact Or.inl ⟨i, hi7, rfl⟩
    · exact Or.inr ⟨l - a i, ⟨12 - i, by omega, by rw [show 12 - (12 - i) = i by omega]⟩, 𝓃 (hb i hi)⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨w, ⟨i, hi, rfl⟩, rfl⟩)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨12 - i, by omega, (𝓃 (hb (12 - i) (by omega))).symm⟩

private lemma index_spacing (a : ℕ → ℕ) (hs : ∀ i j, i < j → j < 13 → a i < a j)
    (i j : ℕ) (hij : i ≤ j) (hj : j < 13) : a i + (j - i) ≤ a j := by
  induction j, hij using 𝓨 with
  | base => simp
  | succ j hij ih =>
    have := ih (by omega)
    have := hs j (j + 1) (by omega) hj
    omega

private lemma generation_prefix_mem (a : ℕ → ℕ) (m : ℕ)
    (hs : ∀ i j, i < j → j < 13 → a i < a j) (hm : m < 13)
    (hg : ∃ p q, 0 < p ∧ p < q ∧ q < m ∧ a m = a p + a q) :
    a m ∈ (((𝒞 m).map a).tail.flatMap fun x =>
      (((𝒞 m).map a).tail.filter fun y => x < y).map fun y => x + y) := by
  obtain ⟨p, q, hp, hpq, hq, he⟩ := hg
  have memTail : ∀ k, 0 < k → k < m → a k ∈ ((𝒞 m).map a).tail := fun k hk1 hk2 => by
    simp only [← 𝓭, 𝓫, 𝒳, 𝓙]
    exact ⟨k, ⟨k - 1, by omega, by omega⟩, rfl⟩
  exact 𝒶.mpr ⟨a p, memTail p hp (by omega),
    𝒳.mpr ⟨a q, 𝒾.mpr ⟨memTail q (by omega) hq,
      by simpa using hs p q hpq (by omega)⟩, he.symm⟩⟩

private lemma five_to_seven (a : ℕ → ℕ) (b : ℕ)
    (hs : ∀ i j, i < j → j < 13 → a i < a j) (hb : a 12 ≤ b)
    (hg : ∀ s, 3 ≤ s → s < 13 → ∃ p q, 0 < p ∧ p < q ∧ q < s ∧ a s = a p + a q) :
    ((𝒞 7).map a, b) ∈ (extend ((𝒞 5).map a, b)).flatMap extend := by
  have h5 := index_spacing a hs 5 12 (by omega) (by omega)
  have h6 := index_spacing a hs 6 12 (by omega) (by omega)
  refine 𝒶.mpr ⟨((𝒞 6).map a, b), ?_, ?_⟩
  · refine 𝒳.mpr ⟨a 5, 𝒾.mpr ⟨𝓒.mpr
      (generation_prefix_mem a 5 hs (by omega) (hg 5 (by omega) (by omega))), ?_⟩, rfl⟩
    change decide (a 4 < a 5 ∧ a 5 + (13 - 5 - 1) ≤ b) = true
    exact decide_eq_true ⟨hs 4 5 (by omega) (by omega), by omega⟩
  · refine 𝒳.mpr ⟨a 6, 𝒾.mpr ⟨𝓒.mpr
      (generation_prefix_mem a 6 hs (by omega) (hg 6 (by omega) (by omega))), ?_⟩, rfl⟩
    change decide (a 5 < a 6 ∧ a 6 + (13 - 6 - 1) ≤ b) = true
    exact decide_eq_true ⟨hs 5 6 (by omega) (by omega), by omega⟩

private lemma prefix_of_residual (a : ℕ → ℕ)
    (h0 : a 0 = 0) (hs : ∀ i j, i < j → j < 13 → a i < a j)
    (hgen : ∀ s, 3 ≤ s → s < 13 → ∃ p q, 0 < p ∧ p < q ∧ q < s ∧ a s = a p + a q)
    (hcop : Nat.gcd (a 1) (a 2) = 1) (h3 : a 3 = a 1 + a 2)
    (h4 : a 4 = 2 * a 1 + a 2 ∨ a 4 = a 1 + 2 * a 2)
    (hshortA : a 4 = a 1 + 2 * a 2 → (a 1 ≠ 1 ∨ a 2 ≠ 2) → a 12 - a 2 ≤ 16)
    (hshortB : a 4 = 2 * a 1 + a 2 → (a 1 ≠ 1 ∨ a 2 ≠ 2) → (a 1 ≠ 1 ∨ a 2 ≠ 3) →
      (a 1 = 2 ∧ a 2 = 3 ∧ a 5 = 8 ∧ a 6 = 9) ∨ a 12 - a 2 ≤ 16 ∨ a 12 - a 1 - a 2 ≤ 14)
    (hl : 24 ≤ a 12) (hdiam : a 12 ≤ 377)
    (hnonspecial : (a 1, a 2) ≠ (1, 2) → (a 1, a 2) ≠ (1, 3) → (a 1, a 2) ≠ (2, 3) → a 12 ≤ 70) :
    ∃ b, ((𝒞 7).map a, b) ∈ P ∧ a 12 ≤ b := by
  have cover : ∀ r ∈ roots, ∀ p ∈ (if r.1.length = 7 then [r] else (extend r).flatMap extend),
      ∃ q ∈ P, p.1 = q.1 ∧ p.2 ≤ q.2 := fun r hr p hp => by
    have hgood : prefixCheck r = true := by
      rcases 𝓚.mp hr with h | h
      · exact 𝒻.mp prefix_special r h
      · obtain ⟨x, hx, hrx⟩ := 𝒶.mp h
        exact 𝒻.mp (prefix_gen ⟨x, 𝓅.mp hx⟩) r hrx
    have h1 := 𝒻.mp hgood p hp
    simpa only [𝓽, decide_eq_true_eq] using h1
  have five (b : ℕ) (hr : ((𝒞 5).map a, b) ∈ roots) (hb : a 12 ≤ b) :
      ∃ c, ((𝒞 7).map a, c) ∈ P ∧ a 12 ≤ c := by
    obtain ⟨q, hq, he, hbq⟩ := cover _ hr _ (five_to_seven a b hs hb hgen)
    have he' : ((𝒞 7).map a, q.2) = q := Prod.ext he rfl
    exact ⟨q.2, he' ▸ hq, hb.trans hbq⟩
  have hx : 0 < a 1 := by have := hs 0 1 (by omega) (by omega); omega
  have hxy := hs 1 2 (by omega) (by omega)
  have fit := index_spacing a hs 4 12 (by omega) (by omega)
  by_cases hn12 : (a 1, a 2) = (1, 2)
  · have hseed := Prod.mk.inj hn12
    rcases h4 with h4 | h4 <;>
    · apply five 377 _ hdiam
      exact 𝓀 _ (by simp [𝒞, 𝒺, h0, hseed.1, hseed.2, h3, h4])
  by_cases hn13 : (a 1, a 2) = (1, 3)
  · have hseed := Prod.mk.inj hn13
    have h4' : a 4 = 5 := by
      rcases h4 with h | h
      · omega
      · have := hshortA h (by omega); omega
    apply five 377 _ hdiam
    exact 𝓀 _ (by simp [𝒞, 𝒺, h0, hseed.1, hseed.2, h3, h4'])
  by_cases hn23 : (a 1, a 2) = (2, 3)
  · have hseed := Prod.mk.inj hn23
    have h4' : a 4 = 7 := by
      rcases h4 with h | h
      · omega
      · have := hshortA h (by omega); omega
    have hh := hshortB (by omega) (by omega) (by omega)
    have h5 : a 5 = 8 := by omega
    have h6 : a 6 = 9 := by omega
    have he : (𝒞 7).map a = [0, 2, 3, 5, 7, 8, 9] := by
      simp [𝒞, 𝒺, h0, hseed.1, hseed.2, h3, h4', h5, h6]
    obtain ⟨q, hq, heq, hbq⟩ := cover ([0, 2, 3, 5, 7, 8, 9], 377)
      (𝓀 _ (by simp)) ([0, 2, 3, 5, 7, 8, 9], 377) (by simp)
    have he' : ((𝒞 7).map a, q.2) = q := Prod.ext (he.trans heq) rfl
    exact ⟨q.2, he' ▸ hq, hdiam.trans hbq⟩
  have hn12' : a 1 ≠ 1 ∨ a 2 ≠ 2 := by by_contra h; push Not at h; exact hn12 (Prod.ext h.1 h.2)
  have hn13' : a 1 ≠ 1 ∨ a 2 ≠ 3 := by by_contra h; push Not at h; exact hn13 (Prod.ext h.1 h.2)
  have hcap := hnonspecial hn12 hn13 hn23
  have generic (b z : ℕ) (hz : a 4 = z) (hb : a 12 ≤ b)
      (hr : ([0, a 1, a 2, a 1 + a 2, z], b) ∈
        [([0, a 1, a 2, a 1 + a 2, 2 * a 1 + a 2], min 70 (max (a 2 + 16) (a 1 + a 2 + 14))),
         ([0, a 1, a 2, a 1 + a 2, a 1 + 2 * a 2], min 70 (a 2 + 16))]) :
      ∃ c, ((𝒞 7).map a, c) ∈ P ∧ a 12 ≤ c := by
    apply five b _ hb
    rw [show (𝒞 5).map a = [0, a 1, a 2, a 1 + a 2, z] by simp [𝒞, 𝒺, h0, h3, hz]]
    refine 𝓲 _ (𝒶.mpr ⟨a 1, 𝓅.mpr (by omega),
      𝒶.mpr ⟨a 2, 𝓙.mpr ⟨a 2 - (a 1 + 1), by omega, by omega⟩, ?_⟩⟩)
    rw [if_pos ⟨hx, hcop, hn12, hn13, hn23⟩]
    refine 𝒾.mpr ⟨hr, ?_⟩
    change decide (24 ≤ b ∧ z + 8 ≤ b) = true
    exact decide_eq_true ⟨by omega, by omega⟩
  rcases h4 with h4 | h4
  · have hh := hshortB h4 hn12' hn13'
    have hc : a 12 - a 2 ≤ 16 ∨ a 12 - a 1 - a 2 ≤ 14 := by
      rcases hh with hh | hh
      · exact False.elim (hn23 (Prod.ext hh.1 hh.2.1))
      · exact hh
    exact generic (min 70 (max (a 2 + 16) (a 1 + a 2 + 14))) (2 * a 1 + a 2) h4 (by omega) (by simp)
  · have hh := hshortA h4 hn12'
    exact generic (min 70 (a 2 + 16)) (a 1 + 2 * a 2) h4 (by omega) (by simp)

private lemma card_restrictedSumset_image_sub_le (S : Finset ℕ) (l : ℕ) (hS : ∀ x ∈ S, x ≤ l) :
    (restrictedSumset (S.image (l - ·))).card ≤ (restrictedSumset S).card := by
  have hle : ∀ z ∈ restrictedSumset (S.image (l - ·)), 2 * l - z ∈ restrictedSumset S ∧ z ≤ 2 * l := by
    intro z hz
    simp only [restrictedSumset, 𝒜, 𝒲, 𝓋] at hz
    rcases hz with ⟨⟨x, y⟩, ⟨⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩, hne⟩, rfl⟩
    have hu' := hS u hu; have hv' := hS v hv
    refine ⟨?_, by omega⟩
    rw [show 2 * l - (l - u + (l - v)) = u + v by omega]
    exact OMA.R_arxiv_2402_01471_R2.add_mem_restrictedSumset hu hv (fun h => hne (by rw [h]))
  apply 𝔕 (2 * l - ·) (fun z hz => (hle z hz).1)
  intro x hx y hy hxy
  dsimp only at hxy
  have := (hle x hx).2; have := (hle y hy).2; omega

private lemma card_restrictedSumset_rev_le (a : ℕ → ℕ) (l : ℕ) (hb : ∀ i < 13, a i ≤ l) :
    (restrictedSumset ((𝒡 13).image (fun i => l - a (12 - i)))).card ≤
    (restrictedSumset ((𝒡 13).image a)).card := by
  have himg : (𝒡 13).image (fun i => l - a (12 - i)) =
      ((𝒡 13).image a).image (l - ·) := by
    ext z; simp only [𝒜, 𝒢]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨a (12 - i), ⟨12 - i, by omega, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨12 - i, by omega, by rw [show 12 - (12 - i) = i by omega]⟩
  rw [himg]
  exact card_restrictedSumset_image_sub_le _ l fun x hx => by
    rcases 𝒜.mp hx with ⟨i, hi, rfl⟩
    exact hb i (𝒢.mp hi)

theorem proved :
∀ (a : ℕ → ℕ), 2*13-2 ≤ a (13-1) →
  (∀ (b : ℕ → ℕ), (b = a ∨ b = (fun i => a (13-1)-a (13-1-i))) →
    b 0=0 ∧ (∀ i j, i<j → j<13 → b i<b j) ∧
    (∀ s, 3 ≤ s → s<13 → ∃ p q, 0<p ∧ p<q ∧ q<s ∧ b s=b p+b q) ∧
    Nat.gcd (b 1) (b 2)=1 ∧ b 3=b 1+b 2 ∧
    (b 4=2*b 1+b 2 ∨ b 4=b 1+2*b 2) ∧
    (b 4=b 1+2*b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → b (13-1)-b 2 ≤ 2*13-10) ∧
    (b 4=2*b 1+b 2 → (b 1 ≠ 1 ∨ b 2 ≠ 2) → (b 1 ≠ 1 ∨ b 2 ≠ 3) →
      (b 1=2 ∧ b 2=3 ∧ b 5=8 ∧ b 6=9) ∨
      b (13-1)-b 2 ≤ 2*13-10 ∨ b (13-1)-b 1-b 2 ≤ 2*13-12) ∧
    b (13-1) ≤ 377 ∧
    ((b 1,b 2) ≠ (1,2) → (b 1,b 2) ≠ (1,3) → (b 1,b 2) ≠ (2,3) → b (13-1) ≤ 70)) →
  3*13-7 ≤ (OMA.S_arxiv_2402_01471.restrictedSumset ((𝒡 13).image a)).card := by
  intro a hl hall
  change 24 ≤ a 12 at hl
  let l := a 12
  let r := fun i : ℕ => l - a (12 - i)
  obtain ⟨h0, hs, hgen, hcop, h3, h4, hshortA, hshortB, hdiam, hcap⟩ := hall a (Or.inl rfl)
  obtain ⟨hr0, hrs, hrgen, hrcop, hr3, hr4, hrA, hrB, hrdiam, hrcap⟩ := hall r (Or.inr rfl)
  have hrl : r 12 = l := by simp [r, h0]
  obtain ⟨bp, hp, hbp⟩ := prefix_of_residual a h0 hs hgen hcop h3 h4 hshortA hshortB hl hdiam hcap
  obtain ⟨bq, hq, hbq⟩ := prefix_of_residual r hr0 hrs hrgen hrcop hr3 hr4 hrA hrB (hrl.symm ▸ hl) hrdiam hrcap
  rw [hrl] at hbq
  have hb : ∀ i < 13, a i ≤ l := fun i hi => by
    by_cases he : i = 12
    · rw [he]
    · exact 𝓱 (hs i 12 (by omega) (by omega))
  have hrb : ∀ i < 13, r i ≤ l := fun i _ => Nat.sub_le _ _
  have hsum : ((𝒞 7).map a)[6]! + ((𝒞 7).map r)[6]! = l := by
    have := hb 6 (by omega)
    dsimp only [𝒞, 𝒺, 𝒿]
    norm_num only [𝓗, 𝓖]
    dsimp only [r]
    rw [show (12 : ℕ) - 6 = 6 from rfl]
    omega
  have hpair := checkPair_sound _ _ hp hq
  dsimp only at hpair
  rw [hsum] at hpair
  have hbound : ∀ (p q : List ℕ),
      let B := p ++ q.reverse.tail.map (l - ·)
      isStrict B = true ∧ 32 ≤ (pairsOf B).length ∧ isStrict (pairsOf B) = true →
      32 ≤ (restrictedSumset (p.toFinset ∪ q.toFinset.image (l - ·))).card := fun p q h =>
    h.2.1.trans (pairsOf_card _ _ (fun x hx => by
      simp only [𝓚, 𝒳, 𝒱, 𝓄, 𝒜] at hx ⊢
      rcases hx with hx | ⟨y, hy, rfl⟩
      · exact Or.inl hx
      · exact Or.inr ⟨y, 𝔘.mp (𝔙 hy), rfl⟩) h.1 h.2.2)
  rcases hpair hl hbp hbq with h1 | h2
  · rw [seven_union a l hb]; exact hbound _ _ h1
  · refine (hbound _ _ h2).trans ?_
    have hrr : (𝒞 7).map (fun i => l - r (12 - i)) = (𝒞 7).map a := 𝔛 fun i hi => by
        have hi' := 𝓅.mp hi
        dsimp only [r]; rw [show 12 - (12 - i) = i by omega]; exact 𝓃 (hb i (by omega))
    rw [← hrr, ← seven_union r l hrb]
    exact card_restrictedSumset_rev_le a l hb

end C2

theorem arxiv_2402_01471_R2_H4_R1_H3_case2Proof : OMA.R_arxiv_2402_01471_R2_H4_R1_H3_R1.H2 := C2.proved

end OMACombCase2


theorem OMA.solution : OMA.R_arxiv_2402_01471_R2_H4_R1.H3 :=
  OMA.R_arxiv_2402_01471_R2_H4_R1_H3_R1.main OMACombCase1.arxiv_2402_01471_R2_H4_R1_H3_case1Proof OMACombCase2.arxiv_2402_01471_R2_H4_R1_H3_case2Proof
