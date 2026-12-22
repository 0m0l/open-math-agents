import OMAStatements.S_arxiv_2206_04437
open Bool renaming false_eq_true → 𝓭
open Finset renaming mem_range → 𝒜,mem_biUnion → 𝒝,mem_image → 𝒞,range → 𝒠,mem_product → 𝒡,mem_filter → 𝒢,disjoint_left → 𝒣,mem_singleton → 𝒤,mem_union → 𝒥,sum_congr → 𝒩,mem_union_right → 𝒪,card_image_of_injective → 𝒭,mem_union_left → 𝒯,sum_const → 𝒱,card_insert_of_notMem → 𝒲,mem_insert → 𝒳,mem_sdiff → 𝒴,biUnion_biUnion → 𝒵,eq_empty_iff_forall_notMem → 𝒶,card_range → 𝒷,biUnion_congr → 𝒸,mem_image_of_mem → 𝒺,mem_singleton_self → 𝒻,mem_erase → 𝒼,mem_powerset → 𝒾,univ → 𝒿,mem_Ico → 𝓀,ext_iff → 𝓁,card_singleton → 𝓈,Icc → 𝓊,mem_coe → 𝓋,mem_Icc → 𝓌,card_filter_add_card_filter_not → 𝓍,card_univ → 𝓏,powersetCard → 𝓐,card_product → 𝓑,sum_filter_add_sum_filter_not → 𝓒,singleton_biUnion → 𝓓,union_biUnion → 𝓠,mem_univ → 𝓢,nonempty_iff_ne_empty → 𝓣,sum_biUnion → 𝓫,card_powersetCard → 𝓯,sum_image → 𝓱,mem_powersetCard → 𝓲,mem_insert_self → 𝓳,card_bij → 𝓵,sum_range_succ → 𝓶,filter_subset → 𝓷,sdiff_subset → 𝓹,notMem_empty → 𝓺,card_biUnion → 𝓻,card_union_of_disjoint → 𝓼,image_biUnion → 𝔄,biUnion_image → 𝔅,insert_erase → 𝔆,erase_subset → 𝔇,card_lt_card → 𝔈,coe_product → 𝔉,sum_insert → 𝔋,range_mono → 𝔌,sum_empty → 𝔍,sum_bij → 𝔐,Ico → 𝔓,union_sdiff_of_subset → 𝔘,sum_range_succ' → 𝔙,sum_range_one → 𝔚,sum_product' → 𝔛,sum_mul_sum → 𝔜,sum_le_sum_of_subset → 𝔝,subset_univ → 𝔞,ssubset_iff_of_subset → 𝔟,sdiff_ssubset → 𝔡,range_add_one → 𝔢,min'_mem → 𝔣,min'_le → 𝔤,mem_filterMap → 𝔥,image_image → 𝔦,image_id → 𝔧,filter_union → 𝔨,filter_true_of_mem → 𝔩,filter_subset_filter → 𝔪,filter_insert → 𝔫,filter_image → 𝔬,filter_eq_empty_iff → 𝔭,disjoint_filter_filter → 𝔮,coe_subset → 𝔯,card_powerset → 𝔰,card_pos → 𝔱,card_image_of_injOn → 𝔲,card_filter_le → 𝔳,card_eq_zero → 𝔴,card_empty → 𝔵,card → 𝔶,biUnion_empty → 𝔷
open Finset.Nat renaming sum_antidiagonal_eq_sum_range_succ → 𝓬
open Fintype renaming card_fin → 𝓎
open Function renaming onFun → 𝒦,Injective → 𝓨
open List renaming getElem?_eq_getElem → 𝓄,take_succ_cons → 𝓅,mem_toFinset → 𝓉,sum_cons → 𝓖,map_cons → 𝓗,mem_range → 𝓚,take_add_one → 𝓛,sum_append → 𝓦,map_append → 𝓧,getD_cons_zero → 𝓩,getD_cons_succ → 𝓪,getD_eq_getElem → 𝓸,take_zero → 𝓽,sum_nil → 𝔁,map_nil → 𝔂,count_append → 𝔎,take_length → 𝔏,range → 𝔖,toFinset_nil → 𝔸,take_append_drop → 𝔹,take_add → 𝔺,sum_singleton → 𝔾,range_zero → 𝔿,map_singleton → 𝕀,length_nil → 𝕁,length_cons → 𝕂
open Nat renaming sub_add_cancel → 𝒧,mul_div_right → 𝒬,add_sub_cancel' → 𝒰,mul_succ → 𝓂,mul_le_mul_right → 𝓃,find_min → 𝓆,add_sub_cancel → 𝓇,mul_le_mul_left → 𝓔,strong_induction_on → 𝓙,div_lt_iff_lt_mul → 𝓜,find_spec → 𝓡,find → 𝓥,eq_of_mul_eq_mul_right → 𝓮,dvd_add → 𝓰,div_add_mod' → 𝓴,mod_lt → 𝓾,le_of_dvd → 𝓿,mul_sub_left_distrib → 𝔀,le_mul_of_pos_right → 𝔃,dvd_sub_iff_left → 𝔊,succ_ne_zero → 𝔑,div_eq_of_lt → 𝔒,cast_mul → 𝔔,cast_add → 𝔕
open Option renaming toList_some → 𝓘
open Polynomial renaming X → 𝒨,smul_eq_C_mul → 𝒹,C → 𝒽


namespace OMA.S_arxiv_2206_04437

private def Tile2D.row {k : ℕ} : Tile2D k → ℕ
  | .horiz r _ => r
  | .vert r _ => r

private def Tile2D.col {k : ℕ} : Tile2D k → ℕ
  | .horiz _ c => c
  | .vert _ c => c

private def Tile2D.shiftCol {k : ℕ} (a : ℕ) : Tile2D k → Tile2D k
  | .horiz r c => .horiz r (c + a)
  | .vert r c => .vert r (c + a)

private def Tile2D.unshiftCol {k : ℕ} (a : ℕ) : Tile2D k → Tile2D k
  | .horiz r c => .horiz r (c - a)
  | .vert r c => .vert r (c - a)

end OMA.S_arxiv_2206_04437

namespace OMA.S_arxiv_2206_04437_Proof

open OMA.S_arxiv_2206_04437 PowerSeries
open scoped Classical

/-! ### Part 1: Generic Power Series Identities -/

private lemma one_sub_mul_eq_one_of_rec {R : Type*} [CommRing R] (A H : ℕ → R)
    (hA0 : A 0 = 0) (hH0 : H 0 = 1)
    (hrec : ∀ n, 1 ≤ n → H n = ∑ l ∈ 𝓊 1 n, A l * H (n - l)) :
    (1 - PowerSeries.mk A) * PowerSeries.mk H = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mul, PowerSeries.coeff_one]
  cases n with
  | zero =>
    rw [𝓬 (fun i j =>
      (PowerSeries.coeff i) (PowerSeries.mk A) * (PowerSeries.coeff j) (PowerSeries.mk H)) 0]
    simp [hA0, hH0]
  | succ m =>
    simp only [𝔑, ↓reduceIte]
    rw [𝓬 (fun i j =>
      (PowerSeries.coeff i) (PowerSeries.mk A) * (PowerSeries.coeff j) (PowerSeries.mk H)) (m + 1)]
    simp only [PowerSeries.coeff_mk]
    rw [𝔙, hA0, zero_mul, add_zero]
    have hsum : (∑ i ∈ 𝒠 (m + 1), A (i + 1) * H (m + 1 - (i + 1))) =
        ∑ l ∈ 𝓊 1 (m + 1), A l * H (m + 1 - l) := by
      refine 𝔐 (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [𝒜] at hi; exact 𝓌.mpr ⟨by omega, by omega⟩
      · intro a _ b _ hab; omega
      · intro l hl; rw [𝓌] at hl; exact ⟨l - 1, 𝒜.mpr (by omega), by omega⟩
      · intro i _; rfl
    rw [hsum, ← hrec (m + 1) (by omega), sub_self]

private lemma negBinom_pow_mul {R : Type*} [CommRing R] (k : ℕ) (hk : 1 ≤ k) (c : R) (d : ℕ) :
    (1 - (PowerSeries.C c) * (X : PowerSeries R) ^ k) ^ (d + 1) *
      PowerSeries.mk (fun n => if k ∣ n then ((n / k + d).choose d : R) * c ^ (n / k) else 0) = 1 := by
  have hstep : ∀ (f : ℕ → R) (n : ℕ),
      PowerSeries.coeff n ((1 - (PowerSeries.C c) * (X : PowerSeries R) ^ k) * PowerSeries.mk f) =
        f n - if k ≤ n then c * f (n - k) else 0 := by
    intro f n
    rw [sub_mul, one_mul, mul_assoc, map_sub, PowerSeries.coeff_mk,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp
  induction d with
  | zero =>
    rw [pow_one]
    ext n
    rw [hstep, PowerSeries.coeff_one]
    cases n with
    | zero =>
      simp [show ¬ (k ≤ 0) by omega]
    | succ m =>
      simp only [𝔑, ↓reduceIte, Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
      by_cases hdvd : k ∣ m + 1
      · have hle : k ≤ m + 1 := 𝓿 (by omega) hdvd
        have hdvd' : k ∣ m + 1 - k := (𝔊 hle (dvd_refl k)).mpr hdvd
        have hq : (m + 1) / k = (m + 1 - k) / k + 1 := by
          obtain ⟨q, hq⟩ := hdvd
          have hq1 : 1 ≤ q := by
            rcases q with _ | q
            · omega
            · omega
          have hsub : m + 1 - k = k * (q - 1) := by
            rw [hq, 𝔀, mul_one]
          rw [hsub, hq, 𝒬 _ (by omega), 𝒬 _ (by omega)]; omega
        rw [if_pos hdvd, if_pos hle, if_pos hdvd', hq, pow_succ']; ring
      · rw [if_neg hdvd]
        by_cases hle : k ≤ m + 1
        · have hdvd' : ¬ (k ∣ m + 1 - k) := fun h => hdvd (by
            have := 𝓰 h (dvd_refl k); rwa [𝒧 hle] at this)
          rw [if_pos hle, if_neg hdvd', mul_zero, sub_zero]
        · rw [if_neg hle, sub_zero]
  | succ d ih =>
    rw [pow_succ, mul_assoc]
    have hmul : (1 - (PowerSeries.C c) * (X : PowerSeries R) ^ k) *
        PowerSeries.mk (fun n => if k ∣ n then ((n / k + (d + 1)).choose (d + 1) : R) * c ^ (n / k) else 0) =
        PowerSeries.mk (fun n => if k ∣ n then ((n / k + d).choose d : R) * c ^ (n / k) else 0) := by
      ext n
      rw [hstep, PowerSeries.coeff_mk]
      by_cases hdvd : k ∣ n
      · rw [if_pos hdvd, if_pos hdvd]
        by_cases h0 : n = 0
        · subst h0; simp [show ¬ (k ≤ 0) by omega]
        · have hle : k ≤ n := 𝓿 (by omega) hdvd
          have hdvd' : k ∣ n - k := (𝔊 hle (dvd_refl k)).mpr hdvd
          obtain ⟨q, hq⟩ := hdvd
          obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by rintro rfl; simp at hq; omega)
          have hsub : n - k = k * r := by rw [hq, 𝓂, 𝓇]
          have hdiv1 : n / k = r + 1 := by rw [hq, 𝒬 _ (by omega)]
          have hdiv2 : (n - k) / k = r := by rw [hsub, 𝒬 _ (by omega)]
          rw [if_pos hle, if_pos hdvd', hdiv1, hdiv2]
          have hch : (r + 1 + (d + 1)).choose (d + 1) = (r + (d + 1)).choose d + (r + (d + 1)).choose (d + 1) := by
            rw [show r + 1 + (d + 1) = (r + (d + 1)) + 1 by omega, Nat.choose_succ_succ, add_comm]
          rw [hch, 𝔕, pow_succ']
          ring
      · rw [if_neg hdvd, if_neg hdvd]
        by_cases hle : k ≤ n
        · have hdvd' : ¬ (k ∣ n - k) := fun h => hdvd (by
            have := 𝓰 h (dvd_refl k); rwa [𝒧 hle] at this)
          rw [if_pos hle, if_neg hdvd', mul_zero, sub_zero]
        · rw [if_neg hle, sub_zero]
    rw [hmul, ih]

/-! ### Part 2: 2D Tilings, Faults, and Lemma 2.1 -/

private lemma mem_cells2D_iff {k : ℕ} {t : Tile2D k} {p : ℕ × ℕ} :
    p ∈ cells2D k t ↔
      match t with
      | .horiz r c => p.1 = r ∧ c ≤ p.2 ∧ p.2 < c + k
      | .vert r c => r ≤ p.1 ∧ p.1 < r + k ∧ p.2 = c := by
  cases t with
  | horiz r c =>
    simp only [cells2D, 𝒞, 𝒜]
    constructor
    · rintro ⟨d, hd, hp⟩; cases hp; exact ⟨rfl, by omega, by omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨p.2 - c, by omega, Prod.ext h1.symm (by omega)⟩
  | vert r c =>
    simp only [cells2D, 𝒞, 𝒜]
    constructor
    · rintro ⟨d, hd, hp⟩; cases hp; exact ⟨by omega, by omega, rfl⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨p.1 - r, by omega, Prod.ext (by omega) h3.symm⟩

private lemma anchor_mem_cells2D {k : ℕ} (hk : 1 ≤ k) (t : Tile2D k) :
    (t.row, t.col) ∈ cells2D k t := by
  cases t with
  | horiz r c => simp [Tile2D.row, Tile2D.col, mem_cells2D_iff]; omega
  | vert r c => simp [Tile2D.row, Tile2D.col, mem_cells2D_iff]; omega

private lemma cells2D_card {k : ℕ} (t : Tile2D k) : (cells2D k t).card = k := by
  cases t with
  | horiz r c =>
    rw [cells2D, 𝒭 _ (fun a b h => by injection h with _ h2; omega), 𝒷]
  | vert r c =>
    rw [cells2D, 𝒭 _ (fun a b h => by injection h with h1 _; omega), 𝒷]

private lemma mem_tilings2D_iff {k m n : ℕ} (hk : 1 ≤ k) {T : Finset (Tile2D k)} :
    T ∈ tilings2D k m n ↔ IsTiling2D k m n T := by
  unfold tilings2D
  rw [𝒢, 𝒾]
  refine ⟨And.right, fun hT => ⟨?_, hT⟩⟩
  intro t ht
  have hmem : (t.row, t.col) ∈ 𝒠 m ×ˢ 𝒠 n := by
    rw [← hT.2]
    exact 𝒝.mpr ⟨t, ht, anchor_mem_cells2D hk t⟩
  rw [𝒡, 𝒜, 𝒜] at hmem
  unfold candidateTiles2D
  cases t with
  | horiz r c =>
    exact 𝒯 _ (𝒞.mpr ⟨(r, c), 𝒡.mpr ⟨𝒜.mpr hmem.1, 𝒜.mpr hmem.2⟩, rfl⟩)
  | vert r c =>
    exact 𝒪 _ (𝒞.mpr ⟨(r, c), 𝒡.mpr ⟨𝒜.mpr hmem.1, 𝒜.mpr hmem.2⟩, rfl⟩)

private lemma tilings2D_zero (k m : ℕ) (hk : 1 ≤ k) : tilings2D k m 0 = {∅} := by
  ext T
  rw [mem_tilings2D_iff hk, 𝒤]
  constructor
  · intro hT
    by_contra hne
    obtain ⟨t, ht⟩ := 𝓣.mpr hne
    have hmem : (t.row, t.col) ∈ 𝒠 m ×ˢ 𝒠 0 := by
      rw [← hT.2]; exact 𝒝.mpr ⟨t, ht, anchor_mem_cells2D hk t⟩
    simp at hmem
  · rintro rfl; exact ⟨by simp, by simp⟩

private lemma h2D_zero (k m : ℕ) (hk : 1 ≤ k) : h2D k m 0 = 1 := by
  unfold h2D; rw [tilings2D_zero k m hk, 𝓈]

private lemma vertCount_le_area {k m n : ℕ} (hk : 1 ≤ k) {T : Finset (Tile2D k)} (hT : IsTiling2D k m n T) :
    (T.filter fun t => t.isVert).card ≤ m * n := by
  have hcard : T.card * k = m * n := by
    have h1 := congrArg 𝔶 hT.2
    rw [𝓻 hT.1, 𝒩 rfl (fun t _ => cells2D_card t), 𝒱, smul_eq_mul, 𝓑, 𝒷, 𝒷] at h1
    exact h1
  have hle1 : (T.filter fun t => t.isVert).card ≤ T.card := 𝔳 _ _
  have hle2 : T.card ≤ T.card * k := 𝔃 _ (by omega)
  omega

/-- No tile of `T` crosses the vertical line `x = a`. -/
private def NoStraddle (k : ℕ) (T : Finset (Tile2D k)) (a : ℕ) : Prop :=
  ∀ t ∈ T, (∀ p ∈ cells2D k t, p.2 < a) ∨ (∀ p ∈ cells2D k t, a ≤ p.2)

private lemma noStraddle_iff_horiz {k : ℕ} {T : Finset (Tile2D k)} {a : ℕ} :
    NoStraddle k T a ↔ ∀ r c, Tile2D.horiz r c ∈ T → c + k ≤ a ∨ a ≤ c := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · constructor
    · intro _ r c _; omega
    · intro _ t _; left; intro p hp; cases t <;> simp [cells2D] at hp
  constructor
  · intro h r c ht
    rcases h _ ht with hlt | hge
    · left
      have hmem : (r, c + (k - 1)) ∈ cells2D k (.horiz r c) := by
        rw [mem_cells2D_iff]; exact ⟨rfl, by omega, by omega⟩
      have := hlt _ hmem; omega
    · right
      have hmem : (r, c) ∈ cells2D k (.horiz r c) := by
        rw [mem_cells2D_iff]; exact ⟨rfl, le_rfl, by omega⟩
      exact hge _ hmem
  · intro h t ht
    cases t with
    | horiz r c =>
      rcases h r c ht with hle | hge
      · left; intro p hp; rw [mem_cells2D_iff] at hp; omega
      · right; intro p hp; rw [mem_cells2D_iff] at hp; omega
    | vert r c =>
      by_cases hlt : c < a
      · left; intro p hp; rw [mem_cells2D_iff] at hp; omega
      · right; intro p hp; rw [mem_cells2D_iff] at hp; omega

private noncomputable def faultFree2D (k m n : ℕ) : Finset (Finset (Tile2D k)) :=
  if n = 0 then ∅
  else (tilings2D k m n).filter fun T => ∀ a, 1 ≤ a → a < n → ¬ NoStraddle k T a

private noncomputable def a2D (k m n : ℕ) : ℕ :=
  (faultFree2D k m n).card

private noncomputable def a2D_vert (k m n r : ℕ) : ℕ :=
  ((faultFree2D k m n).filter fun T => (T.filter fun t => t.isVert).card = r).card

private lemma mem_faultFree2D_iff {k m n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {T : Finset (Tile2D k)} :
    T ∈ faultFree2D k m n ↔ IsTiling2D k m n T ∧ ∀ a, 1 ≤ a → a < n → ¬ NoStraddle k T a := by
  simp only [faultFree2D, if_neg (by omega : n ≠ 0), 𝒢, mem_tilings2D_iff hk]

private lemma shiftCol_inj {k : ℕ} (a : ℕ) : 𝓨 (Tile2D.shiftCol (k := k) a) := by
  intro t1 t2 h
  cases t1 <;> cases t2 <;> simp [Tile2D.shiftCol] at h
  · exact congrArg₂ Tile2D.horiz h.1 h.2
  · exact congrArg₂ Tile2D.vert h.1 h.2

private lemma cells2D_shiftCol {k : ℕ} (a : ℕ) (t : Tile2D k) :
    cells2D k (t.shiftCol a) = (cells2D k t).image (fun p => (p.1, p.2 + a)) := by
  ext ⟨r, c⟩
  cases t with
  | horiz r0 c0 =>
    simp only [mem_cells2D_iff, 𝒞, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h1, h2⟩; exact ⟨(r, c - a), ⟨rfl, by omega, by omega⟩, rfl, by omega⟩
    · rintro ⟨⟨r', c'⟩, ⟨rfl, h1, h2⟩, rfl, rfl⟩; exact ⟨rfl, by omega, by omega⟩
  | vert r0 c0 =>
    simp only [mem_cells2D_iff, 𝒞, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, rfl⟩; exact ⟨(r, c0), ⟨h1, h2, rfl⟩, rfl, rfl⟩
    · rintro ⟨⟨r', c'⟩, ⟨h1, h2, rfl⟩, rfl, rfl⟩; exact ⟨h1, h2, rfl⟩

private lemma cells2D_unshiftCol {k : ℕ} (a : ℕ) {t : Tile2D k} (hge : a ≤ t.col) :
    cells2D k (t.unshiftCol a) = (cells2D k t).image (fun p => (p.1, p.2 - a)) := by
  ext ⟨r, c⟩
  cases t with
  | horiz r0 c0 =>
    simp only [Tile2D.col] at hge
    simp only [Tile2D.unshiftCol, mem_cells2D_iff, 𝒞, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h1, h2⟩; exact ⟨(r, c + a), ⟨rfl, by omega, by omega⟩, rfl, by omega⟩
    · rintro ⟨⟨r', c'⟩, ⟨rfl, h1, h2⟩, rfl, rfl⟩; exact ⟨rfl, by omega, by omega⟩
  | vert r0 c0 =>
    simp only [Tile2D.col] at hge
    simp only [Tile2D.unshiftCol, mem_cells2D_iff, 𝒞, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, rfl⟩; exact ⟨(r, c0), ⟨h1, h2, rfl⟩, rfl, rfl⟩
    · rintro ⟨⟨r', c'⟩, ⟨h1, h2, rfl⟩, rfl, rfl⟩; exact ⟨h1, h2, rfl⟩

private lemma glue_tilings2D {k m a b : ℕ} (hk : 1 ≤ k) {T1 T2 : Finset (Tile2D k)}
    (h1 : IsTiling2D k m a T1) (h2 : IsTiling2D k m b T2) :
    let T := T1 ∪ T2.image (Tile2D.shiftCol a)
    IsTiling2D k m (a + b) T ∧
    NoStraddle k T a ∧
    (∀ x, 1 ≤ x → x < a → (NoStraddle k T x ↔ NoStraddle k T1 x)) ∧
    Disjoint T1 (T2.image (Tile2D.shiftCol a)) ∧
    (T.filter fun t => t.isVert).card =
      (T1.filter fun t => t.isVert).card + (T2.filter fun t => t.isVert).card := by
  dsimp only
  set T2' := T2.image (Tile2D.shiftCol a)
  have h1_lt : ∀ t ∈ T1, ∀ p ∈ cells2D k t, p.2 < a := by
    intro t ht p hp
    have : p ∈ 𝒠 m ×ˢ 𝒠 a := h1.2 ▸ 𝒝.mpr ⟨t, ht, hp⟩
    exact 𝒜.mp (𝒡.mp this).2
  have h2_ge : ∀ t ∈ T2', ∀ p ∈ cells2D k t, a ≤ p.2 := by
    intro t ht p hp
    obtain ⟨t0, ht0, rfl⟩ := 𝒞.mp ht
    rw [cells2D_shiftCol, 𝒞] at hp
    rcases hp with ⟨q, _, rfl⟩; dsimp only; omega
  have hdisj_tiles : Disjoint T1 T2' := by
    rw [𝒣]
    intro t ht1 ht2
    have hlt := h1_lt t ht1 _ (anchor_mem_cells2D hk t)
    have hge := h2_ge t ht2 _ (anchor_mem_cells2D hk t)
    omega
  have hdisj_cells : ((T1 ∪ T2' : Finset (Tile2D k)) : Set (Tile2D k)).PairwiseDisjoint (cells2D k) := by
    intro t1 ht1 t2 ht2 hne
    rw [𝓋, 𝒥] at ht1 ht2
    rcases ht1 with h1a | h2a <;> rcases ht2 with h1b | h2b
    · exact h1.1 h1a h1b hne
    · rw [𝒦, 𝒣]
      intro p hp1 hp2; have := h1_lt _ h1a p hp1; have := h2_ge _ h2b p hp2; omega
    · rw [𝒦, 𝒣]
      intro p hp1 hp2; have := h2_ge _ h2a p hp1; have := h1_lt _ h1b p hp2; omega
    · obtain ⟨u1, hu1, rfl⟩ := 𝒞.mp h2a
      obtain ⟨u2, hu2, rfl⟩ := 𝒞.mp h2b
      have hune : u1 ≠ u2 := fun h => hne (congrArg _ h)
      have hd := h2.1 hu1 hu2 hune
      rw [𝒦, cells2D_shiftCol, cells2D_shiftCol, 𝒣]
      intro p hp1 hp2
      obtain ⟨q1, hq1, rfl⟩ := 𝒞.mp hp1
      obtain ⟨q2, hq2, hqeq⟩ := 𝒞.mp hp2
      have : q1 = q2 := Prod.ext (congrArg Prod.fst hqeq).symm (by have := congrArg Prod.snd hqeq; dsimp only at this; omega)
      subst this
      exact 𝒣.mp hd hq1 hq2
  have hunion : (T1 ∪ T2').biUnion (cells2D k) = 𝒠 m ×ˢ 𝒠 (a + b) := by
    rw [𝓠, h1.2]
    have h2u : T2'.biUnion (cells2D k) = (𝒠 m ×ˢ 𝒠 b).image (fun p => (p.1, p.2 + a)) := by
      rw [← h2.2, 𝔅, 𝔄]
      exact 𝒸 rfl fun t _ => cells2D_shiftCol a t
    rw [h2u]
    ext ⟨r, c⟩
    simp only [𝒥, 𝒡, 𝒜, 𝒞, Prod.mk.injEq]
    constructor
    · rintro (⟨hrm, hca⟩ | ⟨⟨r', c'⟩, ⟨hr', hc'⟩, rfl, rfl⟩)
      · exact ⟨hrm, by omega⟩
      · exact ⟨hr', by omega⟩
    · rintro ⟨hrm, hcab⟩
      by_cases hca : c < a
      · exact Or.inl ⟨hrm, hca⟩
      · exact Or.inr ⟨(r, c - a), ⟨hrm, by omega⟩, rfl, by omega⟩
  have hnostr : NoStraddle k (T1 ∪ T2') a := by
    intro t ht
    rcases 𝒥.mp ht with ht1 | ht2
    · exact Or.inl (h1_lt t ht1)
    · exact Or.inr (h2_ge t ht2)
  have hnostr_lt : ∀ x, 1 ≤ x → x < a → (NoStraddle k (T1 ∪ T2') x ↔ NoStraddle k T1 x) := by
    intro x _ hxa
    constructor
    · intro h t ht; exact h t (𝒯 _ ht)
    · intro h t ht
      rcases 𝒥.mp ht with ht1 | ht2
      · exact h t ht1
      · exact Or.inr fun p hp => le_trans (le_of_lt hxa) (h2_ge t ht2 p hp)
  have hvert : ((T1 ∪ T2').filter fun t => t.isVert).card =
      (T1.filter fun t => t.isVert).card + (T2.filter fun t => t.isVert).card := by
    rw [𝔨, 𝓼
      (𝔮 hdisj_tiles)]
    congr 1
    rw [𝔬]
    rw [𝒭 _ (shiftCol_inj a)]
    congr 1; ext t; simp only [𝒢]; cases t <;> simp [Tile2D.shiftCol, Tile2D.isVert]
  exact ⟨⟨hdisj_cells, hunion⟩, hnostr, hnostr_lt, hdisj_tiles, hvert⟩

/-- Lemma 2.1 (fault-free decomposition, both unweighted and vertical-tile weighted). -/
private lemma lemma21_decomp {k m n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    h2D k m n = ∑ l ∈ 𝓊 1 n, a2D k m l * h2D k m (n - l) ∧
    (∑ r ∈ 𝒠 (m * n + 1), (b2D k m n r : ℚ) • (𝒨 : Polynomial ℚ) ^ r) =
      ∑ l ∈ 𝓊 1 n,
        (∑ r ∈ 𝒠 (m * l + 1), (a2D_vert k m l r : ℚ) • (𝒨 : Polynomial ℚ) ^ r) *
        (∑ r ∈ 𝒠 (m * (n - l) + 1), (b2D k m (n - l) r : ℚ) • (𝒨 : Polynomial ℚ) ^ r) := by
  -- Bijection `tilings2D k m n ≃ Σ l ∈ Icc 1 n, faultFree2D k m l × tilings2D k m (n - l)`
  -- preserving `vertCount`!
  -- First prove the bijection for each `l ∈ Icc 1 n` on the fiber `leastFault T = l`:
  let isLeastFault : Finset (Tile2D k) → ℕ → Prop := fun T l =>
    1 ≤ l ∧ l ≤ n ∧ NoStraddle k T l ∧ ∀ a, 1 ≤ a → a < l → ¬ NoStraddle k T a
  have hno_n : ∀ T ∈ tilings2D k m n, NoStraddle k T n := by
    intro T hT t ht
    rw [mem_tilings2D_iff hk] at hT
    left; intro p hp
    have : p ∈ 𝒠 m ×ˢ 𝒠 n := hT.2 ▸ 𝒝.mpr ⟨t, ht, hp⟩
    exact 𝒜.mp (𝒡.mp this).2
  have hex_least : ∀ T ∈ tilings2D k m n, ∃! l ∈ 𝓊 1 n, isLeastFault T l := by
    intro T hT
    have hex : ∃ l, 1 ≤ l ∧ l ≤ n ∧ NoStraddle k T l := ⟨n, hn, le_rfl, hno_n T hT⟩
    let l0 := 𝓥 hex
    have hl0 := 𝓡 hex
    refine ⟨l0, ⟨𝓌.mpr ⟨hl0.1, hl0.2.1⟩, hl0.1, hl0.2.1, hl0.2.2, fun a ha1 ha2 hna => 𝓆 hex ha2 ⟨ha1, by omega, hna⟩⟩, ?_⟩
    rintro l ⟨_, hl1, hl2, hln, hlmin⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact 𝓆 hex hlt ⟨hl1, hl2, hln⟩
    · exact hlmin l0 hl0.1 hgt hl0.2.2
  -- Prove for ANY weighting `w : Finset (Tile2D k) → R` that is multiplicative under `glue`:
  have hsum_gen : ∀ {R : Type} [CommSemiring R] (w : Finset (Tile2D k) → R),
      (∀ (a b : ℕ) (T1 T2 : Finset (Tile2D k)), IsTiling2D k m a T1 → IsTiling2D k m b T2 →
        w (T1 ∪ T2.image (Tile2D.shiftCol a)) = w T1 * w T2) →
      (∑ T ∈ tilings2D k m n, w T) =
        ∑ l ∈ 𝓊 1 n, (∑ T1 ∈ faultFree2D k m l, w T1) * (∑ T2 ∈ tilings2D k m (n - l), w T2) := by
    intro R _ w hw
    have hpart : (∑ T ∈ tilings2D k m n, w T) =
        ∑ l ∈ 𝓊 1 n, ∑ T ∈ (tilings2D k m n).filter (fun T => isLeastFault T l), w T := by
      rw [← 𝓫]
      · congr 1; ext T
        simp only [𝒝, 𝒢]
        constructor
        · intro hT; obtain ⟨l, ⟨hl, hlf⟩, _⟩ := hex_least T hT; exact ⟨l, hl, hT, hlf⟩
        · rintro ⟨_, _, hT, _⟩; exact hT
      · intro a ha b hb hab
        rw [𝒦, 𝒣]
        intro T h1 h2
        rw [𝒢] at h1 h2
        obtain ⟨_, _, huniq⟩ := hex_least T h1.1
        exact hab ((huniq a ⟨ha, h1.2⟩).trans (huniq b ⟨hb, h2.2⟩).symm)
    rw [hpart]
    refine 𝒩 rfl fun l hl => ?_
    rw [𝓌] at hl
    rw [𝔜, ← 𝔛]
    symm
    refine 𝔐 (fun p _ => p.1 ∪ p.2.image (Tile2D.shiftCol l)) ?_ ?_ ?_ ?_
    · rintro ⟨T1, T2⟩ hp
      simp only [𝒡, faultFree2D, if_neg (by omega : l ≠ 0), 𝒢,
          mem_tilings2D_iff hk] at hp
      have hgl := glue_tilings2D hk hp.1.1 hp.2
      dsimp only at hgl
      rw [show l + (n - l) = n by omega] at hgl
      refine 𝒢.mpr ⟨(mem_tilings2D_iff hk).mpr hgl.1, hl.1, hl.2, hgl.2.1, fun a ha1 ha2 => ?_⟩
      rw [hgl.2.2.1 a ha1 ha2]
      exact hp.1.2 a ha1 ha2
    · rintro ⟨T1, T2⟩ hp ⟨U1, U2⟩ hq heq
      simp only [𝒡, faultFree2D, if_neg (by omega : l ≠ 0), 𝒢,
          mem_tilings2D_iff hk] at hp hq
      have hT1_lt : ∀ t ∈ T1, t.col < l := fun t ht =>
        𝒜.mp (𝒡.mp (hp.1.1.2 ▸ 𝒝.mpr ⟨t, ht, anchor_mem_cells2D hk t⟩)).2
      have hU1_lt : ∀ t ∈ U1, t.col < l := fun t ht =>
        𝒜.mp (𝒡.mp (hq.1.1.2 ▸ 𝒝.mpr ⟨t, ht, anchor_mem_cells2D hk t⟩)).2
      have hsh_ge : ∀ t : Tile2D k, l ≤ (t.shiftCol l).col := fun t => by cases t <;> simp [Tile2D.shiftCol, Tile2D.col]
      have h1eq : T1 = U1 := by
        ext t
        have hmem := 𝓁.mp heq t
        simp only [𝒥, 𝒞] at hmem
        constructor
        · intro ht; rcases hmem.mp (Or.inl ht) with hu | ⟨u, _, rfl⟩
          · exact hu
          · have := hT1_lt _ ht; have := hsh_ge u; omega
        · intro hu; rcases hmem.mpr (Or.inl hu) with ht | ⟨u, _, rfl⟩
          · exact ht
          · have := hU1_lt _ hu; have := hsh_ge u; omega
      have h2eq : T2 = U2 := by
        ext t
        have hmem := 𝓁.mp heq (t.shiftCol l)
        simp only [𝒥, 𝒞] at hmem
        constructor
        · intro ht
          rcases hmem.mp (Or.inr ⟨t, ht, rfl⟩) with hu | ⟨u, hu, he⟩
          · have := hU1_lt _ hu; have := hsh_ge t; omega
          · exact (shiftCol_inj l he) ▸ hu
        · intro hu
          rcases hmem.mpr (Or.inr ⟨t, hu, rfl⟩) with ht | ⟨u, ht, he⟩
          · have := hT1_lt _ ht; have := hsh_ge t; omega
          · exact (shiftCol_inj l he) ▸ ht
      exact Prod.ext h1eq h2eq
    · intro T hT
      rw [𝒢, mem_tilings2D_iff hk] at hT
      obtain ⟨hTile, _, _, hNoStr, hMin⟩ := hT
      let T1 := T.filter fun t => t.col < l
      let T2' := T.filter fun t => l ≤ t.col
      let T2 := T2'.image (Tile2D.unshiftCol l)
      have hT1_lt : ∀ t ∈ T1, ∀ p ∈ cells2D k t, p.2 < l := by
        intro t ht p hp
        rw [𝒢] at ht
        rcases hNoStr t ht.1 with hlt | hge
        · exact hlt p hp
        · have := hge _ (anchor_mem_cells2D hk t); omega
      have hT2'_ge : ∀ t ∈ T2', ∀ p ∈ cells2D k t, l ≤ p.2 := by
        intro t ht p hp
        rw [𝒢] at ht
        rcases hNoStr t ht.1 with hlt | hge
        · have := hlt _ (anchor_mem_cells2D hk t); omega
        · exact hge p hp
      have hsh_un : ∀ t ∈ T2', (t.unshiftCol l).shiftCol l = t := by
        intro t ht; rw [𝒢] at ht
        cases t with
        | horiz r c => simp only [Tile2D.col] at ht; simp [Tile2D.unshiftCol, Tile2D.shiftCol, 𝒧 ht.2]
        | vert r c => simp only [Tile2D.col] at ht; simp [Tile2D.unshiftCol, Tile2D.shiftCol, 𝒧 ht.2]
      have hT_eq : T1 ∪ T2.image (Tile2D.shiftCol l) = T := by
        have hT2_back : T2.image (Tile2D.shiftCol l) = T2' := by
          ext t; simp only [T2, 𝒞]
          constructor
          · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rwa [hsh_un u hu]
          · intro ht; exact ⟨t.unshiftCol l, ⟨t, ht, rfl⟩, hsh_un t ht⟩
        rw [hT2_back]
        ext t; simp only [T1, T2', 𝒥, 𝒢]; constructor
        · rintro (h | h); exact h.1; exact h.1
        · intro ht; by_cases h : t.col < l; exact Or.inl ⟨ht, h⟩; exact Or.inr ⟨ht, by omega⟩
      have hTile1 : IsTiling2D k m l T1 := by
        refine ⟨hTile.1.subset (𝓷 _ _), ?_⟩
        ext p; simp only [𝒝, 𝒡, 𝒜]
        constructor
        · rintro ⟨t, ht, hp⟩
          have hpR : p ∈ 𝒠 m ×ˢ 𝒠 n := hTile.2 ▸ 𝒝.mpr ⟨t, (𝒢.mp ht).1, hp⟩
          exact ⟨𝒜.mp (𝒡.mp hpR).1, hT1_lt t ht p hp⟩
        · rintro ⟨hpm, hpl⟩
          have hpR : p ∈ T.biUnion (cells2D k) := hTile.2.symm ▸ 𝒡.mpr ⟨𝒜.mpr hpm, 𝒜.mpr (by omega)⟩
          obtain ⟨t, ht, hp⟩ := 𝒝.mp hpR
          have ht1 : t ∈ T1 := 𝒢.mpr ⟨ht, by
            by_contra hge; push Not at hge
            have := hT2'_ge t (𝒢.mpr ⟨ht, hge⟩) p hp; omega⟩
          exact ⟨t, ht1, hp⟩
      have hTile2 : IsTiling2D k m (n - l) T2 := by
        have hcells_un : ∀ t ∈ T2', cells2D k (t.unshiftCol l) = (cells2D k t).image (fun p => (p.1, p.2 - l)) :=
          fun t ht => cells2D_unshiftCol l (𝒢.mp ht).2
        refine ⟨?_, ?_⟩
        · intro u1 hu1 u2 hu2 hne
          obtain ⟨t1, ht1, rfl⟩ := 𝒞.mp hu1
          obtain ⟨t2, ht2, rfl⟩ := 𝒞.mp hu2
          have htne : t1 ≠ t2 := fun h => hne (congrArg _ h)
          have hd := hTile.1 (𝒢.mp ht1).1 (𝒢.mp ht2).1 htne
          rw [𝒦, hcells_un t1 ht1, hcells_un t2 ht2, 𝒣]
          intro p hp1 hp2
          obtain ⟨q1, hq1, rfl⟩ := 𝒞.mp hp1
          obtain ⟨q2, hq2, hqeq⟩ := 𝒞.mp hp2
          have hge1 := hT2'_ge t1 ht1 q1 hq1
          have hge2 := hT2'_ge t2 ht2 q2 hq2
          have : q1 = q2 := Prod.ext (congrArg Prod.fst hqeq).symm (by have := congrArg Prod.snd hqeq; dsimp only at this; omega)
          subst this
          exact 𝒣.mp hd hq1 hq2
        · ext ⟨r, c⟩
          simp only [𝒝, 𝒡, 𝒜]
          constructor
          · rintro ⟨u, hu, hp⟩
            obtain ⟨t, ht, rfl⟩ := 𝒞.mp hu
            rw [hcells_un t ht, 𝒞] at hp
            obtain ⟨q, hq, hqeq⟩ := hp
            have hqR : q ∈ 𝒠 m ×ˢ 𝒠 n := hTile.2 ▸ 𝒝.mpr ⟨t, (𝒢.mp ht).1, hq⟩
            rw [𝒡, 𝒜, 𝒜] at hqR
            have hge := hT2'_ge t ht q hq
            have hr' := congrArg Prod.fst hqeq
            have hc' := congrArg Prod.snd hqeq
            dsimp only at hr' hc'; omega
          · rintro ⟨hrm, hcnl⟩
            have hpR : (r, c + l) ∈ T.biUnion (cells2D k) :=
              hTile.2.symm ▸ 𝒡.mpr ⟨𝒜.mpr hrm, 𝒜.mpr (by omega)⟩
            obtain ⟨t, ht, hp⟩ := 𝒝.mp hpR
            have ht2 : t ∈ T2' := 𝒢.mpr ⟨ht, by
              by_contra hlt; push Not at hlt
              have := hT1_lt t (𝒢.mpr ⟨ht, hlt⟩) _ hp; dsimp only at this; omega⟩
            refine ⟨t.unshiftCol l, 𝒺 _ ht2, ?_⟩
            rw [hcells_un t ht2, 𝒞]
            exact ⟨(r, c + l), hp, Prod.ext rfl (𝓇 c l)⟩
      have hff1 : T1 ∈ faultFree2D k m l := by
        simp only [faultFree2D, if_neg (by omega : l ≠ 0), 𝒢, mem_tilings2D_iff hk]
        refine ⟨hTile1, fun a ha1 ha2 hna => hMin a ha1 ha2 ?_⟩
        have hgl := glue_tilings2D hk hTile1 hTile2
        dsimp only at hgl
        rw [hT_eq] at hgl
        exact (hgl.2.2.1 a ha1 ha2).mpr hna
      exact ⟨(T1, T2), 𝒡.mpr ⟨hff1, (mem_tilings2D_iff hk).mpr hTile2⟩, hT_eq⟩
    · rintro ⟨T1, T2⟩ hp
      simp only [𝒡, faultFree2D, if_neg (by omega : l ≠ 0), 𝒢,
          mem_tilings2D_iff hk] at hp
      exact (hw l (n - l) T1 T2 hp.1.1 hp.2).symm
  constructor
  · have h1 := hsum_gen (R := ℕ) (fun _ => 1) (fun _ _ _ _ _ _ => (mul_one 1).symm)
    simpa [h2D, a2D] using h1
  · let W : Finset (Tile2D k) → Polynomial ℚ := fun T => (𝒨 : Polynomial ℚ) ^ (T.filter fun t => t.isVert).card
    have hW_eq : ∀ (n' : ℕ), (∑ T ∈ tilings2D k m n', W T) =
        ∑ r ∈ 𝒠 (m * n' + 1), (b2D k m n' r : ℚ) • (𝒨 : Polynomial ℚ) ^ r := by
      intro n'
      have hpart : (∑ T ∈ tilings2D k m n', W T) =
          ∑ r ∈ 𝒠 (m * n' + 1), ∑ T ∈ (tilings2D k m n').filter (fun T => (T.filter fun t => t.isVert).card = r), W T := by
        rw [← 𝓫]
        · congr 1; ext T
          simp only [𝒝, 𝒢, 𝒜]
          constructor
          · intro hT
            have hle := vertCount_le_area hk ((mem_tilings2D_iff hk).mp hT)
            exact ⟨(T.filter fun t => t.isVert).card, by omega, hT, rfl⟩
          · rintro ⟨_, _, hT, _⟩; exact hT
        · intro a _ b _ hab; rw [𝒦, 𝒣]; intro T h1 h2; rw [𝒢] at h1 h2; exact hab (h1.2.symm.trans h2.2)
      rw [hpart]
      refine 𝒩 rfl fun r _ => ?_
      have hconst : ∀ T ∈ (tilings2D k m n').filter (fun T => (T.filter fun t => t.isVert).card = r),
          W T = (𝒨 : Polynomial ℚ) ^ r := fun T hT => by
        rw [𝒢] at hT; dsimp only [W]; rw [hT.2]
      rw [𝒩 rfl hconst, 𝒱, nsmul_eq_mul, 𝒹]
      rfl
    have hW_ff : ∀ (l : ℕ), 1 ≤ l → (∑ T ∈ faultFree2D k m l, W T) =
        ∑ r ∈ 𝒠 (m * l + 1), (a2D_vert k m l r : ℚ) • (𝒨 : Polynomial ℚ) ^ r := by
      intro l hl
      have hpart : (∑ T ∈ faultFree2D k m l, W T) =
          ∑ r ∈ 𝒠 (m * l + 1), ∑ T ∈ (faultFree2D k m l).filter (fun T => (T.filter fun t => t.isVert).card = r), W T := by
        rw [← 𝓫]
        · congr 1; ext T
          simp only [𝒝, 𝒢, 𝒜]
          constructor
          · intro hT
            have hT' : IsTiling2D k m l T := by
              simp only [faultFree2D, if_neg (by omega : l ≠ 0), 𝒢, mem_tilings2D_iff hk] at hT; exact hT.1
            have hle := vertCount_le_area hk hT'
            exact ⟨(T.filter fun t => t.isVert).card, by omega, hT, rfl⟩
          · rintro ⟨_, _, hT, _⟩; exact hT
        · intro a _ b _ hab; rw [𝒦, 𝒣]; intro T h1 h2; rw [𝒢] at h1 h2; exact hab (h1.2.symm.trans h2.2)
      rw [hpart]
      refine 𝒩 rfl fun r _ => ?_
      have hconst : ∀ T ∈ (faultFree2D k m l).filter (fun T => (T.filter fun t => t.isVert).card = r),
          W T = (𝒨 : Polynomial ℚ) ^ r := fun T hT => by
        rw [𝒢] at hT; dsimp only [W]; rw [hT.2]
      rw [𝒩 rfl hconst, 𝒱, nsmul_eq_mul, 𝒹]
      rfl
    rw [← hW_eq n]
    rw [hsum_gen W (fun a b T1 T2 h1 h2 => by
      have hgl := glue_tilings2D hk h1 h2; dsimp only at hgl
      dsimp only [W]; rw [hgl.2.2.2.2, pow_add])]
    refine 𝒩 rfl fun l hl => ?_
    rw [𝓌] at hl
    rw [hW_ff l hl.1, hW_eq (n - l)]

/-! ### Part 3: Proposition 2.2 (`m = k`) -/

private lemma prop22_a2D_eq_k (k n : ℕ) (hk : 2 ≤ k) :
    a2D k k n = if n = 1 ∨ n = k then 1 else 0 := by
  by_cases hn0 : n = 0
  · subst hn0; simp [a2D, faultFree2D, show ¬ (0 = k) by omega]
  have hn1 : 1 ≤ n := by omega
  -- Helper: unique vertical tiling of `k × 1`:
  have h1 : faultFree2D k k 1 = {{Tile2D.vert 0 0}} := by
    ext T
    rw [mem_faultFree2D_iff (by omega) le_rfl, 𝒤]
    constructor
    · rintro ⟨hT, _⟩
      have h00 : (0, 0) ∈ T.biUnion (cells2D k) := hT.2.symm ▸ 𝒡.mpr ⟨𝒜.mpr (by omega), 𝒜.mpr (by omega)⟩
      obtain ⟨t, ht, h0t⟩ := 𝒝.mp h00
      have hteq : t = Tile2D.vert 0 0 := by
        cases t with
        | horiz r c =>
          have hmem : (r, c + 1) ∈ 𝒠 k ×ˢ 𝒠 1 :=
            hT.2 ▸ 𝒝.mpr ⟨_, ht, by rw [mem_cells2D_iff]; exact ⟨rfl, by omega, by omega⟩⟩
          rw [𝒡, 𝒜, 𝒜] at hmem; omega
        | vert r c =>
          rw [mem_cells2D_iff] at h0t
          have hmem : (r + (k - 1), c) ∈ 𝒠 k ×ˢ 𝒠 1 :=
            hT.2 ▸ 𝒝.mpr ⟨_, ht, by rw [mem_cells2D_iff]; exact ⟨by omega, by omega, rfl⟩⟩
          rw [𝒡, 𝒜, 𝒜] at hmem
          have hr0 : r = 0 := by omega
          have hc0 : c = 0 := by omega
          subst hr0; subst hc0; rfl
      subst hteq
      ext u
      simp only [𝒤]
      constructor
      · intro hu
        by_contra hne
        have hd := hT.1 ht hu (Ne.symm hne)
        have hanch : (u.row, u.col) ∈ 𝒠 k ×ˢ 𝒠 1 :=
          hT.2 ▸ 𝒝.mpr ⟨u, hu, anchor_mem_cells2D (by omega) u⟩
        rw [𝒡, 𝒜, 𝒜] at hanch
        have hin0 : (u.row, u.col) ∈ cells2D k (.vert 0 0) := by
          rw [mem_cells2D_iff]; exact ⟨by omega, by omega, by omega⟩
        exact 𝒣.mp hd hin0 (anchor_mem_cells2D (by omega) u)
      · rintro rfl; exact ht
    · rintro rfl
      refine ⟨⟨by simp, ?_⟩, fun a ha1 ha2 => by omega⟩
      ext ⟨r, c⟩
      rw [𝓓, mem_cells2D_iff]
      simp only [𝒡, 𝒜]
      omega
  -- Helper: unique all-horizontal fault-free tiling of `k × k`:
  let Hall : Finset (Tile2D k) := (𝒠 k).image fun r => Tile2D.horiz r 0
  have hHall_tile : IsTiling2D k k k Hall := by
    refine ⟨?_, ?_⟩
    · intro t1 ht1 t2 ht2 hne
      obtain ⟨r1, _, rfl⟩ := 𝒞.mp ht1
      obtain ⟨r2, _, rfl⟩ := 𝒞.mp ht2
      have hrne : r1 ≠ r2 := fun h => hne (congrArg (fun r => Tile2D.horiz r 0) h)
      rw [𝒦, 𝒣]
      intro p hp1 hp2; rw [mem_cells2D_iff] at hp1 hp2; omega
    · ext ⟨r, c⟩
      simp only [Hall, 𝒝, 𝒞, 𝒜, mem_cells2D_iff, 𝒡]
      constructor
      · rintro ⟨_, ⟨r0, hr0, rfl⟩, rfl, _, hc⟩; exact ⟨hr0, by omega⟩
      · rintro ⟨hr, hc⟩; exact ⟨.horiz r 0, ⟨r, hr, rfl⟩, rfl, by omega, by omega⟩
  have hHall_ff : Hall ∈ faultFree2D k k k := by
    rw [mem_faultFree2D_iff (by omega) (by omega)]
    refine ⟨hHall_tile, fun a ha1 ha2 hns => ?_⟩
    have h0 : Tile2D.horiz 0 0 ∈ Hall := 𝒞.mpr ⟨0, 𝒜.mpr (by omega), rfl⟩
    have := noStraddle_iff_horiz.mp hns 0 0 h0
    omega
  -- For any `T ∈ faultFree2D k k n`, look at the tile covering `(0, 0)`:
  have hclass : ∀ T ∈ faultFree2D k k n, (n = 1 ∧ T = {Tile2D.vert 0 0}) ∨ (n = k ∧ T = Hall) := by
    intro T hT
    rw [mem_faultFree2D_iff (by omega) hn1] at hT
    obtain ⟨hTile, hff⟩ := hT
    have h00 : (0, 0) ∈ T.biUnion (cells2D k) :=
      hTile.2.symm ▸ 𝒡.mpr ⟨𝒜.mpr (by omega), 𝒜.mpr (by omega)⟩
    obtain ⟨t0, ht0, h0mem⟩ := 𝒝.mp h00
    cases t0 with
    | vert r c =>
      rw [mem_cells2D_iff] at h0mem
      have hr0 : r = 0 := by omega
      have hc0 : c = 0 := by omega
      subst hr0; subst hc0
      -- `vert 0 0` covers all of column 0, so no horizontal tile starts at col 0 -> `NoStraddle k T 1`!
      have hns1 : NoStraddle k T 1 := by
        rw [noStraddle_iff_horiz]
        intro r' c' ht'
        by_cases hc' : c' = 0
        · subst hc'
          have hne : (Tile2D.vert 0 0 : Tile2D k) ≠ Tile2D.horiz r' 0 := by intro h; cases h
          have hd := hTile.1 ht0 ht' hne
          have hr'lt : r' < k :=
            𝒜.mp (𝒡.mp (hTile.2 ▸ 𝒝.mpr ⟨_, ht', anchor_mem_cells2D (by omega) _⟩)).1
          exact absurd (show (r', 0) ∈ cells2D k (.horiz r' 0) by rw [mem_cells2D_iff]; exact ⟨rfl, le_rfl, by omega⟩)
            (𝒣.mp hd (show (r', 0) ∈ cells2D k (.vert 0 0) by rw [mem_cells2D_iff]; exact ⟨by omega, by omega, rfl⟩))
        · right; omega
      have hn_eq1 : n = 1 := by
        by_contra hne
        exact hff 1 le_rfl (by omega) hns1
      subst hn_eq1
      have hmem1 : T ∈ faultFree2D k k 1 := by
        rw [mem_faultFree2D_iff (by omega) le_rfl]
        exact ⟨hTile, hff⟩
      rw [h1, 𝒤] at hmem1
      exact Or.inl ⟨rfl, hmem1⟩
    | horiz r c =>
      rw [mem_cells2D_iff] at h0mem
      have hr0 : r = 0 := by omega
      have hc0 : c = 0 := by omega
      subst hr0; subst hc0
      -- No vertical tile can sit in column 0 (it would cover `(0, 0)`), so EVERY row `r' < k` has `horiz r' 0 ∈ T`!
      have hrow_horiz : ∀ r' < k, Tile2D.horiz r' 0 ∈ T := by
        intro r' hr'
        have hmem : (r', 0) ∈ T.biUnion (cells2D k) :=
          hTile.2.symm ▸ 𝒡.mpr ⟨𝒜.mpr hr', 𝒜.mpr (by omega)⟩
        obtain ⟨u, hu, hp⟩ := 𝒝.mp hmem
        cases u with
        | horiz r1 c1 =>
          rw [mem_cells2D_iff] at hp
          have hr1 : r1 = r' := hp.1.symm
          have hc1 : c1 = 0 := by omega
          subst r1; subst c1; exact hu
        | vert r1 c1 =>
          rw [mem_cells2D_iff] at hp
          have hc1 : c1 = 0 := hp.2.2.symm
          subst hc1
          have htop : (r1 + (k - 1), 0) ∈ 𝒠 k ×ˢ 𝒠 n :=
            hTile.2 ▸ 𝒝.mpr ⟨_, hu, by rw [mem_cells2D_iff]; exact ⟨by omega, by omega, rfl⟩⟩
          rw [𝒡, 𝒜] at htop
          have hr1 : r1 = 0 := by omega
          subst hr1
          have hne : (Tile2D.horiz 0 0 : Tile2D k) ≠ Tile2D.vert 0 0 := by intro h; cases h
          exact absurd (show (0, 0) ∈ cells2D k (.vert 0 0) by rw [mem_cells2D_iff]; exact ⟨by omega, by omega, rfl⟩)
            (𝒣.mp (hTile.1 ht0 hu hne) (show (0, 0) ∈ cells2D k (.horiz 0 0) by rw [mem_cells2D_iff]; exact ⟨rfl, le_rfl, by omega⟩))
      -- Therefore `k ≤ n`, and `Hall ⊆ T`, so `NoStraddle k T k`!
      have hk_le_n : k ≤ n := by
        have hmem : (0, k - 1) ∈ 𝒠 k ×ˢ 𝒠 n :=
          hTile.2 ▸ 𝒝.mpr ⟨_, ht0, by rw [mem_cells2D_iff]; exact ⟨rfl, by omega, by omega⟩⟩
        rw [𝒡, 𝒜, 𝒜] at hmem; omega
      have hns_k : NoStraddle k T k := by
        rw [noStraddle_iff_horiz]
        intro r' c' ht'
        by_cases hc0' : c' = 0
        · left; omega
        · by_cases hclt : c' < k
          · have hr'lt : r' < k :=
              𝒜.mp (𝒡.mp (hTile.2 ▸ 𝒝.mpr ⟨_, ht', anchor_mem_cells2D (by omega) _⟩)).1
            have h0in := hrow_horiz r' hr'lt
            have hne : (Tile2D.horiz r' 0 : Tile2D k) ≠ Tile2D.horiz r' c' := fun h => by injection h; omega
            have hd := hTile.1 h0in ht' hne
            exact False.elim (𝒣.mp hd
              (show (r', c') ∈ cells2D k (.horiz r' 0) by rw [mem_cells2D_iff]; exact ⟨rfl, by omega, by omega⟩)
              (show (r', c') ∈ cells2D k (.horiz r' c') by rw [mem_cells2D_iff]; exact ⟨rfl, le_rfl, by omega⟩))
          · right; omega
      have hn_eqk : n = k := by
        by_contra hne
        exact hff k (by omega) (by omega) hns_k
      subst n
      have hTeq : T = Hall := by
        ext u
        constructor
        · intro hu
          have hanch : (u.row, u.col) ∈ Hall.biUnion (cells2D k) := by
            rw [hHall_tile.2, ← hTile.2]; exact 𝒝.mpr ⟨u, hu, anchor_mem_cells2D (by omega) u⟩
          obtain ⟨v, hv, hp⟩ := 𝒝.mp hanch
          obtain ⟨r', hr', rfl⟩ := 𝒞.mp hv
          have hvT : Tile2D.horiz r' 0 ∈ T := hrow_horiz r' (𝒜.mp hr')
          by_contra hnot
          have hne : Tile2D.horiz r' 0 ≠ u := fun h => hnot (h ▸ hv)
          exact 𝒣.mp (hTile.1 hvT hu hne) hp (anchor_mem_cells2D (by omega) u)
        · intro hu
          obtain ⟨r', hr', rfl⟩ := 𝒞.mp hu
          exact hrow_horiz r' (𝒜.mp hr')
      exact Or.inr ⟨rfl, hTeq⟩
  split_ifs with hcase
  · rcases hcase with h1' | hk'
    · subst h1'; unfold a2D; rw [h1, 𝓈]
    · rw [hk']
      have hkset : faultFree2D k k k = {Hall} := by
        ext T; rw [𝒤]
        constructor
        · intro hT; rcases hclass T (hk' ▸ hT) with ⟨h1k, _⟩ | ⟨_, hEq⟩; omega; exact hEq
        · rintro rfl; exact hHall_ff
      unfold a2D; rw [hkset, 𝓈]
  · have hempty : faultFree2D k k n = ∅ := by
      rw [𝒶]
      intro T hT; rcases hclass T hT with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hcase (by tauto)
    unfold a2D; rw [hempty, 𝔵]

private lemma prop22_gf (k : ℕ) (hk : 2 ≤ k) :
    (1 - X - X ^ k : PowerSeries ℚ) * PowerSeries.mk (fun n => (h2D k k n : ℚ)) = 1 := by
  have hA : PowerSeries.mk (fun n => (a2D k k n : ℚ)) = (X + X ^ k : PowerSeries ℚ) := by
    ext n
    rw [PowerSeries.coeff_mk, prop22_a2D_eq_k k n hk, map_add, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    split_ifs <;> first | omega | norm_num
  have h1 := one_sub_mul_eq_one_of_rec (R := ℚ) (fun n => (a2D k k n : ℚ)) (fun n => (h2D k k n : ℚ))
    (by simp [prop22_a2D_eq_k k 0 hk, show ¬ (0 = k) by omega])
    (by simp [h2D_zero k k (by omega)])
    (fun n hn => by
      have := (lemma21_decomp (k := k) (m := k) (by omega) hn).1
      exact_mod_cast this)
  rw [hA] at h1
  convert h1 using 2
  ring

/-! ### Part 4: Key Structure Lemma 2.4 & Proposition 2.5 (`k < m < 2k`) -/

/-- Helper: if a horizontal row `r` has NO vertical tile in `[0, c)` (inside an `m × n` tiling),
    and no horizontal tile crosses `x = c`, then `k ∣ c` and row `r` in `[0, c)` is tiled by
    `horiz r (j * k)` for `j < c / k`. -/
private lemma row_all_horiz_prefix {k m n : ℕ} (hk : 2 ≤ k) {T : Finset (Tile2D k)}
    (hT : IsTiling2D k m n T) (r c : ℕ) (hr : r < m) (hc : c ≤ n)
    (hnov : ∀ r' c', Tile2D.vert r' c' ∈ T → r' ≤ r → r < r' + k → c ≤ c')
    (hnocross : ∀ c', Tile2D.horiz r c' ∈ T → c' < c → c' + k ≤ c) :
    k ∣ c ∧ ∀ j < c / k, Tile2D.horiz r (j * k) ∈ T := by
  induction c using 𝓙 with
  | h c ih =>
    by_cases hc0 : c = 0
    · subst hc0; exact ⟨dvd_zero k, fun j hj => by simp at hj⟩
    have h00 : (r, 0) ∈ T.biUnion (cells2D k) :=
      hT.2.symm ▸ 𝒡.mpr ⟨𝒜.mpr hr, 𝒜.mpr (by omega)⟩
    obtain ⟨t, ht, hpt⟩ := 𝒝.mp h00
    cases t with
    | vert r' c' =>
      rw [mem_cells2D_iff] at hpt
      have := hnov r' c' ht hpt.1 hpt.2.1; omega
    | horiz r' c' =>
      rw [mem_cells2D_iff] at hpt
      have hr' : r' = r := hpt.1.symm
      have hc' : c' = 0 := by omega
      subst r'; subst c'
      have hkc : k ≤ c := by have := hnocross 0 ht (by omega); omega
      -- Shift by `k` to apply IH to `c - k`: wait, simpler: induct from the RIGHT (at `c - 1`)!
      -- Actually prove directly on `(r, c - 1)` by descending induction:
      have hlast : (r, c - 1) ∈ T.biUnion (cells2D k) :=
        hT.2.symm ▸ 𝒡.mpr ⟨𝒜.mpr hr, 𝒜.mpr (by omega)⟩
      obtain ⟨u, hu, hpu⟩ := 𝒝.mp hlast
      cases u with
      | vert r' c' =>
        rw [mem_cells2D_iff] at hpu
        have := hnov r' c' hu hpu.1 hpu.2.1; omega
      | horiz r' c' =>
        rw [mem_cells2D_iff] at hpu
        have hr' : r' = r := hpu.1.symm
        subst r'
        have hle := hnocross c' hu (by omega)
        have hc'eq : c' = c - k := by omega
        subst c'
        have ⟨hdvd, hall⟩ := ih (c - k) (by omega) (by omega)
          (fun r1 c1 h1 h2 h3 => by
            have := hnov r1 c1 h1 h2 h3
            by_contra hlt; push Not at hlt
            have hmem : (r, c1) ∈ cells2D k (.horiz r (c - k)) := by
              rw [mem_cells2D_iff]; exact ⟨rfl, by omega, by omega⟩
            have hne : (Tile2D.vert r1 c1 : Tile2D k) ≠ Tile2D.horiz r (c - k) := by intro h; cases h
            exact 𝒣.mp (hT.1 h1 hu hne)
              (by rw [mem_cells2D_iff]; exact ⟨h2, h3, rfl⟩) hmem)
          (fun c1 h1 h1lt => by
            by_contra hgt; push Not at hgt
            have hne : (Tile2D.horiz r c1 : Tile2D k) ≠ Tile2D.horiz r (c - k) := fun h => by injection h; omega
            have hd := hT.1 h1 hu hne
            exact 𝒣.mp hd
              (show (r, c - k) ∈ cells2D k (.horiz r c1) by rw [mem_cells2D_iff]; exact ⟨rfl, by omega, by omega⟩)
              (show (r, c - k) ∈ cells2D k (.horiz r (c - k)) by rw [mem_cells2D_iff]; exact ⟨rfl, le_rfl, by omega⟩))
        refine ⟨?_, ?_⟩
        · have := 𝓰 hdvd (dvd_refl k); rwa [𝒧 (by omega)] at this
        · intro j hj
          obtain ⟨q, hq⟩ := hdvd
          have hc_eq : c = k * (q + 1) := by rw [mul_add, mul_one, ← hq]; omega
          have hdiv1 : c / k = q + 1 := by rw [hc_eq, 𝒬 _ (by omega)]
          have hdiv2 : (c - k) / k = q := by rw [hq, 𝒬 _ (by omega)]
          by_cases hjl : j < q
          · exact hall j (by omega)
          · have hjq : j = q := by omega
            subst j
            have : q * k = c - k := by rw [mul_comm, ← hq]
            rwa [this]

/-- Lemma 2.4 (`lem:main`): For `k < m < 2k` and `n > k`, every fault-free tiling of `m × n`
    has a unique vertical-tile row offset `r₀ ≤ m - k` such that all vertical tiles lie at row `r₀`
    (with `vert r₀ 0 ∈ T`), `k ∣ n`, and all `m - k` other rows are tiled solely by horizontal tiles. -/
private lemma lemma24_structure {k m n : ℕ} (hk : 2 ≤ k) (hkm : k < m) (hm2k : m < 2 * k)
    (hkn : k < n) {T : Finset (Tile2D k)} (hff : T ∈ faultFree2D k m n) :
    ∃ r0 ≤ m - k,
      Tile2D.vert r0 0 ∈ T ∧
      (∀ r c, Tile2D.vert r c ∈ T → r = r0) ∧
      k ∣ n ∧
      (∀ r < m, (r < r0 ∨ r0 + k ≤ r) → ∀ j < n / k, Tile2D.horiz r (j * k) ∈ T) := by
  rw [mem_faultFree2D_iff (by omega) (by omega)] at hff
  obtain ⟨hT, hnoF⟩ := hff
  -- Step 1: Column 0 must contain a vertical tile (else all `m` cells in col 0 are covered by `horiz r 0`,
  -- creating a fault at `x = k < n`!).
  have hex_v0 : ∃ r0, Tile2D.vert r0 0 ∈ T := by
    by_contra hnone
    push Not at hnone
    have hrow0 : ∀ r < m, Tile2D.horiz r 0 ∈ T := by
      intro r hr
      have hmem : (r, 0) ∈ T.biUnion (cells2D k) :=
        hT.2.symm ▸ 𝒡.mpr ⟨𝒜.mpr hr, 𝒜.mpr (by omega)⟩
      obtain ⟨t, ht, hpt⟩ := 𝒝.mp hmem
      cases t with
      | vert r' c' =>
        rw [mem_cells2D_iff] at hpt
        have hc' : c' = 0 := hpt.2.2.symm
        subst c'; exact absurd ht (hnone r')
      | horiz r' c' =>
        rw [mem_cells2D_iff] at hpt
        have hr' : r' = r := hpt.1.symm
        have hc' : c' = 0 := by omega
        subst r'; subst c'; exact ht
    have hns : NoStraddle k T k := by
      rw [noStraddle_iff_horiz]
      intro r' c' ht'
      by_cases hc0 : c' = 0
      · left; omega
      · by_cases hclt : c' < k
        · have hr'lt : r' < m :=
            𝒜.mp (𝒡.mp (hT.2 ▸ 𝒝.mpr ⟨_, ht', anchor_mem_cells2D (by omega) _⟩)).1
          have h0in := hrow0 r' hr'lt
          have hne : (Tile2D.horiz r' 0 : Tile2D k) ≠ Tile2D.horiz r' c' := fun h => by injection h; omega
          exact absurd (show (r', c') ∈ cells2D k (.horiz r' c') by rw [mem_cells2D_iff]; exact ⟨rfl, le_rfl, by omega⟩)
            (𝒣.mp (hT.1 h0in ht' hne) (show (r', c') ∈ cells2D k (.horiz r' 0) by rw [mem_cells2D_iff]; exact ⟨rfl, by omega, by omega⟩))
        · right; omega
    exact hnoF k (by omega) hkn hns
  obtain ⟨r0, hr0_mem⟩ := hex_v0
  have hr0_bnd : r0 ≤ m - k := by
    have htop : (r0 + (k - 1), 0) ∈ 𝒠 m ×ˢ 𝒠 n :=
      hT.2 ▸ 𝒝.mpr ⟨_, hr0_mem, by rw [mem_cells2D_iff]; exact ⟨by omega, by omega, rfl⟩⟩
    rw [𝒡, 𝒜] at htop; omega
  -- Step 2: Every vertical tile in `T` has row `r0`!
  have hall_v : ∀ r c, Tile2D.vert r c ∈ T → r = r0 := by
    by_contra hbad
    push Not at hbad
    -- Take the minimum column `c'` containing a vertical tile with `r' ≠ r0`:
    have hex_c : ∃ c', ∃ r', Tile2D.vert r' c' ∈ T ∧ r' ≠ r0 := by
      rcases hbad with ⟨r', c', h1, h2⟩; exact ⟨c', r', h1, h2⟩
    let c' := 𝓥 hex_c
    obtain ⟨r', hr'_mem, hr'_ne⟩ := 𝓡 hex_c
    have hc'_min : ∀ r1 c1, Tile2D.vert r1 c1 ∈ T → c1 < c' → r1 = r0 := by
      intro r1 c1 h1 hlt
      by_contra hne
      exact 𝓆 hex_c hlt ⟨r1, h1, hne⟩
    have hr'_bnd : r' ≤ m - k := by
      have htop : (r' + (k - 1), c') ∈ 𝒠 m ×ˢ 𝒠 n :=
        hT.2 ▸ 𝒝.mpr ⟨_, hr'_mem, by rw [mem_cells2D_iff]; exact ⟨by omega, by omega, rfl⟩⟩
      rw [𝒡, 𝒜] at htop; omega
    -- `c' > 0` because `m < 2 * k` prevents two disjoint vertical tiles in col 0!
    have hc'_pos : 0 < c' := by
      by_contra h0; push Not at h0
      have hc0 : c' = 0 := by omega
      have hr'_mem0 : Tile2D.vert r' 0 ∈ T := by rwa [← hc0]
      have hne : (Tile2D.vert r0 0 : Tile2D k) ≠ Tile2D.vert r' 0 := fun h => hr'_ne (by injection h with h1; exact h1.symm)
      have hd := hT.1 hr0_mem hr'_mem0 hne
      -- Since `r0 + k ≤ m < 2*k` and `r' + k ≤ m < 2*k`, `[r0, r0+k)` and `[r', r'+k)` overlap at `max r0 r'`!
      have hov : (max r0 r', 0) ∈ cells2D k (.vert r0 0) ∧ (max r0 r', 0) ∈ cells2D k (.vert r' 0) := by
        rw [mem_cells2D_iff, mem_cells2D_iff]; omega
      exact 𝒣.mp hd hov.1 hov.2
    -- There exists a row `s < m` covered by `vert r' c'` and OUTSIDE `[r0, r0 + k)`:
    have hex_s : ∃ s < m, (s < r0 ∨ r0 + k ≤ s) ∧ r' ≤ s ∧ s < r' + k := by
      by_cases hlt : r' < r0
      · exact ⟨r', by omega, Or.inl hlt, le_rfl, by omega⟩
      · exact ⟨r' + k - 1, by omega, Or.inr (by omega), by omega, by omega⟩
    obtain ⟨s, hsm, hsout, hsr1, hsr2⟩ := hex_s
    -- By `row_all_horiz_prefix` on row `s` up to `c'`, we get `k ∣ c'`!
    have hc'_le_n : c' ≤ n := by
      have hmem : (r', c') ∈ 𝒠 m ×ˢ 𝒠 n :=
        hT.2 ▸ 𝒝.mpr ⟨_, hr'_mem, anchor_mem_cells2D (by omega) _⟩
      rw [𝒡, 𝒜, 𝒜] at hmem; omega
    have hkdvd : k ∣ c' := by
      refine (row_all_horiz_prefix hk hT s c' hsm hc'_le_n ?_ ?_).1
      · intro r1 c1 h1 hr1a hr1b
        by_contra hlt; push Not at hlt
        have := hc'_min r1 c1 h1 hlt; subst this; omega
      · intro c1 h1 hc1lt
        by_contra hgt; push Not at hgt
        have hne : (Tile2D.horiz s c1 : Tile2D k) ≠ Tile2D.vert r' c' := by intro h; cases h
        exact 𝒣.mp (hT.1 h1 hr'_mem hne)
          (show (s, c') ∈ cells2D k (.horiz s c1) by rw [mem_cells2D_iff]; exact ⟨rfl, by omega, by omega⟩)
          (show (s, c') ∈ cells2D k (.vert r' c') by rw [mem_cells2D_iff]; exact ⟨hsr1, hsr2, rfl⟩)
    obtain ⟨ℓ, hℓeq⟩ := hkdvd
    have hℓ1 : 1 ≤ ℓ := by
      rcases ℓ with _ | ℓ
      · simp at hℓeq; omega
      · omega
    -- Every row `u < m` outside `[r0, r0 + k)` has NO vertical tile in `[0, k*ℓ)`!
    -- Even better: for EVERY `u` outside `[r0, r0 + k)` and `1 ≤ j ≤ ℓ`, NO horizontal tile in row `u` crosses `j * k`!
    have hout_row : ∀ u < m, (u < r0 ∨ r0 + k ≤ u) → ∀ c1, Tile2D.horiz u c1 ∈ T → c1 < c' → k ∣ c1 := by
      intro u hum huout c1 hc1 hc1lt
      refine (row_all_horiz_prefix hk hT u c1 hum (by omega) ?_ ?_).1
      · intro r1 c2 h1 hr1a hr1b
        by_contra hlt; push Not at hlt
        have := hc'_min r1 c2 h1 (by omega); subst this; omega
      · intro c2 h2 hc2lt
        by_contra hgt; push Not at hgt
        have hne : (Tile2D.horiz u c2 : Tile2D k) ≠ Tile2D.horiz u c1 := fun h => by injection h; omega
        exact 𝒣.mp (hT.1 h2 hc1 hne)
          (show (u, c1) ∈ cells2D k (.horiz u c2) by rw [mem_cells2D_iff]; exact ⟨rfl, by omega, by omega⟩)
          (show (u, c1) ∈ cells2D k (.horiz u c1) by rw [mem_cells2D_iff]; exact ⟨rfl, le_rfl, by omega⟩)
    -- Therefore, for any `1 ≤ j ≤ ℓ`, NO tile in `T` covering a row outside `[r0, r0 + k)` straddles `j * k`,
    -- and NO vertical tile exists at col `j * k - 1` (else it would be `vert r0 (j * k - 1)`, creating a fault at `j * k`!!):
    have hno_v_before : ∀ j, 1 ≤ j → j ≤ ℓ → Tile2D.vert r0 (j * k - 1) ∉ T := by
      intro j hj1 hjℓ hvmem
      have hjk_lt_n : j * k < n := by
        have hc'lt : c' < n := by
          have hmem : (r', c') ∈ 𝒠 m ×ˢ 𝒠 n :=
            hT.2 ▸ 𝒝.mpr ⟨_, hr'_mem, anchor_mem_cells2D (by omega) _⟩
          rw [𝒡, 𝒜, 𝒜] at hmem; omega
        have : j * k ≤ k * ℓ := by rw [mul_comm]; exact 𝓔 k hjℓ
        omega
      apply hnoF (j * k) (by nlinarith) hjk_lt_n
      rw [noStraddle_iff_horiz]
      intro u c1 hu
      by_cases hge : j * k ≤ c1
      · exact Or.inr hge
      · push Not at hge
        have hum : u < m :=
          𝒜.mp (𝒡.mp (hT.2 ▸ 𝒝.mpr ⟨_, hu, anchor_mem_cells2D (by omega) _⟩)).1
        by_cases huin : r0 ≤ u ∧ u < r0 + k
        · -- Cannot overlap `vert r0 (j * k - 1)`!
          by_contra hstr
          push Not at hstr
          have hne : (Tile2D.horiz u c1 : Tile2D k) ≠ Tile2D.vert r0 (j * k - 1) := by intro h; cases h
          exact 𝒣.mp (hT.1 hu hvmem hne)
            (show (u, j * k - 1) ∈ cells2D k (.horiz u c1) by rw [mem_cells2D_iff]; exact ⟨rfl, by omega, by omega⟩)
            (show (u, j * k - 1) ∈ cells2D k (.vert r0 (j * k - 1)) by rw [mem_cells2D_iff]; exact ⟨huin.1, huin.2, rfl⟩)
        · -- `u` is outside `[r0, r0 + k)`, so `k ∣ c1`!
          have hc1lt' : c1 < c' := by
            have : j * k ≤ k * ℓ := by rw [mul_comm]; exact 𝓔 k hjℓ
            omega
          obtain ⟨q, rfl⟩ := hout_row u hum (by omega) c1 hu hc1lt'
          left
          have hqj : q < j := by
            by_contra hqge; push Not at hqge
            have : j * k ≤ k * q := by rw [mul_comm]; exact 𝓔 k hqge
            omega
          have : k * q + k = (q + 1) * k := by ring
          rw [this]; exact 𝓃 k (by omega)
    -- Now pick a common row `b ∈ [r0, r0 + k) ∩ [r', r' + k)` (`b = max r0 r'`):
    let b := max r0 r'
    have hb_in0 : r0 ≤ b ∧ b < r0 + k := by dsimp only [b]; omega
    have hb_in' : r' ≤ b ∧ b < r' + k := by dsimp only [b]; omega
    -- Descending induction: for every `d ≤ ℓ`, `horiz b ((ℓ - d) * k)`... wait: prove for every `j ≤ ℓ`
    -- (by induction on `ℓ - j`) that no horizontal tile in row `b` crosses `j * k`, hence for `1 ≤ j ≤ ℓ`,
    -- `horiz b ((j - 1) * k) ∈ T`!
    have hdesc : ∀ t ≤ ℓ,
        ∀ c1, Tile2D.horiz b c1 ∈ T → c1 < (ℓ - t) * k → c1 + k ≤ (ℓ - t) * k := by
      intro t ht
      induction t with
      | zero =>
        intro c1 hc1 hlt
        simp only [Nat.sub_zero] at hlt ⊢
        by_contra hgt; push Not at hgt
        have hne : (Tile2D.horiz b c1 : Tile2D k) ≠ Tile2D.vert r' c' := by intro h; cases h
        have hce : ℓ * k = c' := by rw [hℓeq, mul_comm]
        exact 𝒣.mp (hT.1 hc1 hr'_mem hne)
          (show (b, c') ∈ cells2D k (.horiz b c1) by rw [mem_cells2D_iff]; exact ⟨rfl, by omega, by omega⟩)
          (show (b, c') ∈ cells2D k (.vert r' c') by rw [mem_cells2D_iff]; exact ⟨hb_in'.1, hb_in'.2, rfl⟩)
      | succ t ih =>
        -- First show `horiz b ((ℓ - t - 1) * k) ∈ T`!
        have hstep_pos : 1 ≤ ℓ - t := by omega
        have hmul_pos : 1 ≤ (ℓ - t) * k := by nlinarith
        have hcell : (b, (ℓ - t) * k - 1) ∈ T.biUnion (cells2D k) := by
          have hc'lt : c' ≤ n := hc'_le_n
          have hlt : (ℓ - t) * k - 1 < n := by
            have : (ℓ - t) * k ≤ k * ℓ := by rw [mul_comm]; exact 𝓔 k (by omega)
            omega
          exact hT.2.symm ▸ 𝒡.mpr ⟨𝒜.mpr (by omega), 𝒜.mpr hlt⟩
        obtain ⟨u, hu, hpu⟩ := 𝒝.mp hcell
        have hu_eq : u = Tile2D.horiz b ((ℓ - (t + 1)) * k) := by
          cases u with
          | vert r1 c1 =>
            rw [mem_cells2D_iff] at hpu
            have hc1_eq : c1 = (ℓ - t) * k - 1 := hpu.2.2.symm
            have hc1_lt : c1 < c' := by
              have : (ℓ - t) * k ≤ k * ℓ := by rw [mul_comm]; exact 𝓔 k (by omega)
              omega
            have hr1 : r1 = r0 := hc'_min r1 c1 hu hc1_lt
            subst r1; subst c1
            exact absurd hu (hno_v_before (ℓ - t) hstep_pos (by omega))
          | horiz r1 c1 =>
            rw [mem_cells2D_iff] at hpu
            have hr1 : r1 = b := hpu.1.symm
            subst r1
            have hle := ih (by omega) c1 hu (by omega)
            have h1 : (ℓ - (t + 1)) * k + k = (ℓ - t) * k := by
              rw [show ℓ - t = (ℓ - (t + 1)) + 1 by omega, Nat.add_mul, one_mul]
            have hc1_eq : c1 = (ℓ - (t + 1)) * k := by omega
            subst c1; rfl
        subst hu_eq
        intro c1 hc1 hlt
        by_contra hgt; push Not at hgt
        have hne : (Tile2D.horiz b c1 : Tile2D k) ≠ Tile2D.horiz b ((ℓ - (t + 1)) * k) := fun h => by injection h; omega
        exact 𝒣.mp (hT.1 hc1 hu hne)
          (show (b, (ℓ - (t + 1)) * k) ∈ cells2D k (.horiz b c1) by rw [mem_cells2D_iff]; exact ⟨rfl, by omega, by omega⟩)
          (show (b, (ℓ - (t + 1)) * k) ∈ cells2D k (.horiz b ((ℓ - (t + 1)) * k)) by rw [mem_cells2D_iff]; exact ⟨rfl, le_rfl, by omega⟩)
    -- At `t = ℓ - 1`, cell `(b, k - 1)` forces `horiz b 0 ∈ T`, clashing with `vert r0 0` at `(b, 0)`!
    have hcell0 : (b, k - 1) ∈ T.biUnion (cells2D k) :=
      hT.2.symm ▸ 𝒡.mpr ⟨𝒜.mpr (by omega), 𝒜.mpr (by omega)⟩
    obtain ⟨u, hu, hpu⟩ := 𝒝.mp hcell0
    cases u with
    | vert r1 c1 =>
      rw [mem_cells2D_iff] at hpu
      have hc1_eq : c1 = k - 1 := hpu.2.2.symm
      have hc1_lt : c1 < c' := by
        have : k ≤ k * ℓ := 𝔃 k (by omega)
        omega
      have hr1 : r1 = r0 := hc'_min r1 c1 hu hc1_lt
      subst r1; subst c1
      exact hno_v_before 1 le_rfl hℓ1 (by simpa using hu)
    | horiz r1 c1 =>
      rw [mem_cells2D_iff] at hpu
      have hr1 : r1 = b := hpu.1.symm
      subst r1
      have hle := hdesc (ℓ - 1) (by omega) c1 hu (by rw [show ℓ - (ℓ - 1) = 1 by omega, one_mul]; omega)
      rw [show ℓ - (ℓ - 1) = 1 by omega, one_mul] at hle
      have hc1_0 : c1 = 0 := by omega
      subst hc1_0
      have hne : (Tile2D.horiz b 0 : Tile2D k) ≠ Tile2D.vert r0 0 := by intro h; cases h
      exact 𝒣.mp (hT.1 hu hr0_mem hne)
        (show (b, 0) ∈ cells2D k (.horiz b 0) by rw [mem_cells2D_iff]; exact ⟨rfl, le_rfl, by omega⟩)
        (show (b, 0) ∈ cells2D k (.vert r0 0) by rw [mem_cells2D_iff]; exact ⟨hb_in0.1, hb_in0.2, rfl⟩)
  -- Step 3: Now EVERY outer row `r < m` with `r < r0 ∨ r0 + k ≤ r` has NO vertical tiles anywhere in `[0, n)`!
  have houter : ∀ r < m, (r < r0 ∨ r0 + k ≤ r) → k ∣ n ∧ ∀ j < n / k, Tile2D.horiz r (j * k) ∈ T := by
    intro r hr hout
    refine row_all_horiz_prefix hk hT r n hr le_rfl ?_ ?_
    · intro r1 c1 h1 hr1a hr1b
      have := hall_v r1 c1 h1; subst this; omega
    · intro c1 h1 _
      have hmem : (r, c1 + (k - 1)) ∈ 𝒠 m ×ˢ 𝒠 n :=
        hT.2 ▸ 𝒝.mpr ⟨_, h1, by rw [mem_cells2D_iff]; exact ⟨rfl, by omega, by omega⟩⟩
      rw [𝒡, 𝒜, 𝒜] at hmem; omega
  have hex_out : ∃ r < m, r < r0 ∨ r0 + k ≤ r := by
    by_cases hr00 : r0 = 0
    · exact ⟨k, hkm, Or.inr (by omega)⟩
    · exact ⟨0, by omega, Or.inl (by omega)⟩
  obtain ⟨r_out, hro1, hro2⟩ := hex_out
  exact ⟨r0, hr0_bnd, hr0_mem, hall_v, (houter r_out hro1 hro2).1, fun r hr ho => (houter r hr ho).2⟩

/-- Helper: build a fault-free `m × (k * ℓ)` tiling (`ℓ ≥ 2`) from `(r0, s)` where
    `r0 : Fin (m - k + 1)` and `s ⊆ Fin (k + ℓ - 3)` has `s.card = k - 2`. -/
private def slotIsVert (k ℓ : ℕ) (s : Finset (Fin (k + ℓ - 3))) (idx : ℕ) : Bool :=
  if idx = 0 then true
  else if h : idx - 1 < k + ℓ - 3 then decide (⟨idx - 1, h⟩ ∈ s)
  else true

private def slotCol (k ℓ : ℕ) (s : Finset (Fin (k + ℓ - 3))) (idx : ℕ) : ℕ :=
  ∑ i ∈ 𝒠 idx, if slotIsVert k ℓ s i then 1 else k

private def stripTilesOfSlots (k ℓ r0 : ℕ) (s : Finset (Fin (k + ℓ - 3))) : Finset (Tile2D k) :=
  (𝒠 (k + ℓ - 1)).biUnion fun idx =>
    let c := slotCol k ℓ s idx
    if slotIsVert k ℓ s idx then {Tile2D.vert r0 c}
    else (𝒠 k).image fun d => Tile2D.horiz (r0 + d) c

private def outerHorizTiles (k m ℓ r0 : ℕ) : Finset (Tile2D k) :=
  ((𝒠 m).filter fun r => r < r0 ∨ r0 + k ≤ r).biUnion fun r =>
    (𝒠 ℓ).image fun j => Tile2D.horiz r (j * k)

private def narrowFFOfData (k m ℓ : ℕ) (r0 : Fin (m - k + 1)) (s : Finset (Fin (k + ℓ - 3))) :
    Finset (Tile2D k) :=
  outerHorizTiles k m ℓ r0.val ∪ stripTilesOfSlots k ℓ r0.val s

/-- Every tiling of a `k × n` strip (at rows `[r0, r0 + k)`) uniquely decomposes into
    vertical tiles (`width 1`) and `k × k` horizontal blocks (`width k`)! -/
private lemma strip_decomp_exists {k n r0 : ℕ} (hk : 2 ≤ k) {S : Finset (Tile2D k)}
    (hdisj : (S : Set (Tile2D k)).PairwiseDisjoint (cells2D k))
    (hcov : S.biUnion (cells2D k) = (𝒠 k).image (· + r0) ×ˢ 𝒠 n) :
    ∃ L : List Bool,
      (L.map fun b => if b then 1 else k).sum = n ∧
      S = (𝔖 L.length).toFinset.biUnion fun idx =>
        let c := ((L.take idx).map fun b => if b then 1 else k).sum
        if L.getD idx false then {Tile2D.vert r0 c}
        else (𝒠 k).image fun d => Tile2D.horiz (r0 + d) c := by
  induction n using 𝓙 generalizing S with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨[], rfl, ?_⟩
      simp only [𝕁, 𝔿, 𝔸, 𝔷]
      ext t; simp only [𝓺, iff_false]
      intro ht
      have : (t.row, t.col) ∈ (𝒠 k).image (· + r0) ×ˢ 𝒠 0 :=
        hcov ▸ 𝒝.mpr ⟨t, ht, anchor_mem_cells2D (by omega) t⟩
      simp at this
    -- Look at cell `(r0, 0)`:
    have h00 : (r0, 0) ∈ S.biUnion (cells2D k) :=
      hcov.symm ▸ 𝒡.mpr ⟨𝒞.mpr ⟨0, 𝒜.mpr (by omega), by omega⟩, 𝒜.mpr (by omega)⟩
    obtain ⟨t0, ht0, hpt0⟩ := 𝒝.mp h00
    have hcell_bnd : ∀ t ∈ S, ∀ p ∈ cells2D k t, r0 ≤ p.1 ∧ p.1 < r0 + k ∧ p.2 < n := by
      intro t ht p hp
      have hm := hcov ▸ 𝒝.mpr ⟨t, ht, hp⟩
      rw [𝒡, 𝒞, 𝒜] at hm
      rcases hm.1 with ⟨d, hd, hdeq⟩; rw [𝒜] at hd; omega
    cases t0 with
    | vert r c =>
      rw [mem_cells2D_iff] at hpt0
      have hc0 : c = 0 := hpt0.2.2.symm
      subst c
      have hr_lo := (hcell_bnd _ ht0 (r, 0) (by rw [mem_cells2D_iff]; exact ⟨le_rfl, by omega, rfl⟩)).1
      have hr0_eq : r = r0 := by omega
      subst r
      -- Remove `vert r0 0` and unshift remaining tiles by 1:
      let S' := (S.erase (.vert r0 0)).image (Tile2D.unshiftCol 1)
      have hrem_ge : ∀ t ∈ S.erase (.vert r0 0), ∀ p ∈ cells2D k t, 1 ≤ p.2 := by
        intro t ht p hp
        rw [𝒼] at ht
        by_contra h0; push Not at h0
        have hp2 : p.2 = 0 := by omega
        have hb := hcell_bnd t ht.2 p hp
        have hd := hdisj ht0 ht.2 ht.1.symm
        exact 𝒣.mp hd (by rw [mem_cells2D_iff]; exact ⟨hb.1, hb.2.1, hp2⟩) hp
      have hsh_un : ∀ t ∈ S.erase (.vert r0 0), (t.unshiftCol 1).shiftCol 1 = t := by
        intro t ht
        have hge := hrem_ge t ht _ (anchor_mem_cells2D (by omega) t)
        cases t with
        | horiz r1 c1 => simp only [Tile2D.col] at hge; simp [Tile2D.unshiftCol, Tile2D.shiftCol, 𝒧 hge]
        | vert r1 c1 => simp only [Tile2D.col] at hge; simp [Tile2D.unshiftCol, Tile2D.shiftCol, 𝒧 hge]
      have hcells_un : ∀ t ∈ S.erase (.vert r0 0), cells2D k (t.unshiftCol 1) = (cells2D k t).image (fun p => (p.1, p.2 - 1)) :=
        fun t ht => cells2D_unshiftCol 1 (hrem_ge t ht _ (anchor_mem_cells2D (by omega) t))
      have hdisj' : (S' : Set (Tile2D k)).PairwiseDisjoint (cells2D k) := by
        intro u1 hu1 u2 hu2 hne
        obtain ⟨t1, ht1, rfl⟩ := 𝒞.mp hu1
        obtain ⟨t2, ht2, rfl⟩ := 𝒞.mp hu2
        have hd := hdisj (𝒼.mp ht1).2 (𝒼.mp ht2).2 (fun h => hne (congrArg _ h))
        rw [𝒦, hcells_un t1 ht1, hcells_un t2 ht2, 𝒣]
        intro p hp1 hp2
        obtain ⟨q1, hq1, rfl⟩ := 𝒞.mp hp1
        obtain ⟨q2, hq2, hqeq⟩ := 𝒞.mp hp2
        have h1 := hrem_ge t1 ht1 q1 hq1; have h2 := hrem_ge t2 ht2 q2 hq2
        have : q1 = q2 := Prod.ext (congrArg Prod.fst hqeq).symm (by have := congrArg Prod.snd hqeq; dsimp only at this; omega)
        subst this; exact 𝒣.mp hd hq1 hq2
      have hcov' : S'.biUnion (cells2D k) = (𝒠 k).image (· + r0) ×ˢ 𝒠 (n - 1) := by
        ext ⟨r1, c1⟩
        simp only [𝒝, 𝒡, 𝒞, 𝒜]
        constructor
        · rintro ⟨u, hu, hp⟩
          obtain ⟨t, ht, rfl⟩ := 𝒞.mp hu
          rw [hcells_un t ht, 𝒞] at hp
          obtain ⟨q, hq, hqeq⟩ := hp
          have hb := hcell_bnd t (𝒼.mp ht).2 q hq
          have hge := hrem_ge t ht q hq
          have hr' := congrArg Prod.fst hqeq; have hc' := congrArg Prod.snd hqeq
          dsimp only at hr' hc'
          exact ⟨⟨r1 - r0, by omega, by omega⟩, by omega⟩
        · rintro ⟨⟨d, hd, rfl⟩, hc1⟩
          have hpS : (d + r0, c1 + 1) ∈ S.biUnion (cells2D k) :=
            hcov.symm ▸ 𝒡.mpr ⟨𝒞.mpr ⟨d, 𝒜.mpr hd, rfl⟩, 𝒜.mpr (by omega)⟩
          obtain ⟨t, ht, hpt⟩ := 𝒝.mp hpS
          have htne : t ≠ Tile2D.vert r0 0 := by
            rintro rfl; rw [mem_cells2D_iff] at hpt; omega
          have hter : t ∈ S.erase (.vert r0 0) := 𝒼.mpr ⟨htne, ht⟩
          refine ⟨t.unshiftCol 1, 𝒺 _ hter, ?_⟩
          rw [hcells_un t hter, 𝒞]
          exact ⟨(d + r0, c1 + 1), hpt, Prod.ext rfl (𝓇 c1 1)⟩
      obtain ⟨L, hLsum, hSeq⟩ := ih (n - 1) (by omega) hdisj' hcov'
      refine ⟨true :: L, by simp [hLsum]; omega, ?_⟩
      ext t
      constructor
      · intro ht
        by_cases htv : t = Tile2D.vert r0 0
        · subst htv
          exact 𝒝.mpr ⟨0, by simp, by simp⟩
        · have hter : t ∈ S.erase (.vert r0 0) := 𝒼.mpr ⟨htv, ht⟩
          have hu : t.unshiftCol 1 ∈ S' := 𝒺 _ hter
          rw [hSeq, 𝒝] at hu
          obtain ⟨idx, hidx, htu⟩ := hu
          rw [𝓉, 𝓚] at hidx
          refine 𝒝.mpr ⟨idx + 1, by simp [hidx], ?_⟩
          have hsh := hsh_un t hter
          rw [← hsh]
          simp only [𝓪, 𝓅, 𝓗, 𝓖, ↓reduceIte]
          split_ifs at htu ⊢ with hb
          · rw [𝒤] at htu ⊢; rw [htu]; simp [Tile2D.shiftCol, add_comm]
          · rw [𝒞] at htu ⊢
            obtain ⟨d, hd, hdeq⟩ := htu
            exact ⟨d, hd, by rw [← hdeq]; simp [Tile2D.shiftCol, add_comm]⟩
      · intro ht
        obtain ⟨idx, hidx, hti⟩ := 𝒝.mp ht
        rw [𝓉, 𝓚] at hidx
        cases idx with
        | zero =>
          simp only [𝓽, 𝔂, 𝔁, 𝓩, ↓reduceIte, 𝒤] at hti
          subst hti; exact ht0
        | succ idx =>
          simp only [𝓪, 𝓅, 𝓗, 𝓖, ↓reduceIte] at hti
          have hmem' : t.unshiftCol 1 ∈ S' := by
            rw [hSeq]
            refine 𝒝.mpr ⟨idx, by simp [show idx < L.length by simpa using hidx], ?_⟩
            split_ifs at hti ⊢
            · rw [𝒤] at hti ⊢; rw [hti]; simp [Tile2D.unshiftCol]
            · rw [𝒞] at hti ⊢
              obtain ⟨d, hd, rfl⟩ := hti
              exact ⟨d, hd, by simp [Tile2D.unshiftCol]⟩
          obtain ⟨u, hu, heq⟩ := 𝒞.mp hmem'
          have hge1 : 1 ≤ t.col := by
            split_ifs at hti
            · rw [𝒤] at hti; rw [hti]; simp [Tile2D.col]
            · rw [𝒞] at hti; obtain ⟨d, _, rfl⟩ := hti; simp [Tile2D.col]
          have hteq : t = (t.unshiftCol 1).shiftCol 1 := by
            cases t with
            | horiz r1 c1 => simp only [Tile2D.col] at hge1; simp [Tile2D.unshiftCol, Tile2D.shiftCol, 𝒧 hge1]
            | vert r1 c1 => simp only [Tile2D.col] at hge1; simp [Tile2D.unshiftCol, Tile2D.shiftCol, 𝒧 hge1]
          rw [hteq, ← heq, hsh_un u hu]
          exact (𝒼.mp hu).2
    | horiz r c =>
      rw [mem_cells2D_iff] at hpt0
      have hr0_eq : r = r0 := hpt0.1.symm
      have hc0 : c = 0 := by omega
      subst r; subst c
      -- Every row `r0 + d` (`d < k`) must have `horiz (r0 + d) 0 ∈ S`!
      have hblock : ∀ d < k, Tile2D.horiz (r0 + d) 0 ∈ S := by
        intro d hd
        have hmem : (r0 + d, 0) ∈ S.biUnion (cells2D k) :=
          hcov.symm ▸ 𝒡.mpr ⟨𝒞.mpr ⟨d, 𝒜.mpr hd, by omega⟩, 𝒜.mpr (by omega)⟩
        obtain ⟨u, hu, hpu⟩ := 𝒝.mp hmem
        cases u with
        | horiz r1 c1 =>
          rw [mem_cells2D_iff] at hpu
          have hr1 : r1 = r0 + d := hpu.1.symm
          have hc1 : c1 = 0 := by omega
          subst r1; subst c1; exact hu
        | vert r1 c1 =>
          rw [mem_cells2D_iff] at hpu
          have hc1 : c1 = 0 := hpu.2.2.symm
          subst c1
          have hlo := (hcell_bnd _ hu (r1, 0) (by rw [mem_cells2D_iff]; exact ⟨le_rfl, by omega, rfl⟩)).1
          have hhi := (hcell_bnd _ hu (r1 + (k - 1), 0) (by rw [mem_cells2D_iff]; exact ⟨by omega, by omega, rfl⟩)).2.1
          have hr1 : r1 = r0 := by omega
          subst r1
          have hne : (Tile2D.horiz r0 0 : Tile2D k) ≠ Tile2D.vert r0 0 := by intro h; cases h
          exact absurd (show (r0, 0) ∈ cells2D k (.vert r0 0) by rw [mem_cells2D_iff]; exact ⟨le_rfl, by omega, rfl⟩)
            (𝒣.mp (hdisj ht0 hu hne) (show (r0, 0) ∈ cells2D k (.horiz r0 0) by rw [mem_cells2D_iff]; exact ⟨rfl, le_rfl, by omega⟩))
      have hkn : k ≤ n := by
        have := (hcell_bnd _ ht0 (r0, k - 1) (by rw [mem_cells2D_iff]; exact ⟨rfl, by omega, by omega⟩)).2.2
        omega
      let B : Finset (Tile2D k) := (𝒠 k).image fun d => Tile2D.horiz (r0 + d) 0
      have hBsub : B ⊆ S := by
        intro t ht; obtain ⟨d, hd, rfl⟩ := 𝒞.mp ht; exact hblock d (𝒜.mp hd)
      let S' := (S \ B).image (Tile2D.unshiftCol k)
      have hrem_ge : ∀ t ∈ S \ B, ∀ p ∈ cells2D k t, k ≤ p.2 := by
        intro t ht p hp
        rw [𝒴] at ht
        by_contra hlt; push Not at hlt
        have hb := hcell_bnd t ht.1 p hp
        let d := p.1 - r0
        have hdlt : d < k := by omega
        have hbmem : Tile2D.horiz (r0 + d) 0 ∈ B := 𝒞.mpr ⟨d, 𝒜.mpr hdlt, rfl⟩
        have hne : Tile2D.horiz (r0 + d) 0 ≠ t := fun h => ht.2 (h ▸ hbmem)
        exact 𝒣.mp (hdisj (hBsub hbmem) ht.1 hne)
          (by rw [mem_cells2D_iff]; exact ⟨by omega, by omega, by omega⟩) hp
      have hsh_un : ∀ t ∈ S \ B, (t.unshiftCol k).shiftCol k = t := by
        intro t ht
        have hge := hrem_ge t ht _ (anchor_mem_cells2D (by omega) t)
        cases t with
        | horiz r1 c1 => simp only [Tile2D.col] at hge; simp [Tile2D.unshiftCol, Tile2D.shiftCol, 𝒧 hge]
        | vert r1 c1 => simp only [Tile2D.col] at hge; simp [Tile2D.unshiftCol, Tile2D.shiftCol, 𝒧 hge]
      have hcells_un : ∀ t ∈ S \ B, cells2D k (t.unshiftCol k) = (cells2D k t).image (fun p => (p.1, p.2 - k)) :=
        fun t ht => cells2D_unshiftCol k (hrem_ge t ht _ (anchor_mem_cells2D (by omega) t))
      have hdisj' : (S' : Set (Tile2D k)).PairwiseDisjoint (cells2D k) := by
        intro u1 hu1 u2 hu2 hne
        obtain ⟨t1, ht1, rfl⟩ := 𝒞.mp hu1
        obtain ⟨t2, ht2, rfl⟩ := 𝒞.mp hu2
        have hd := hdisj (𝒴.mp ht1).1 (𝒴.mp ht2).1 (fun h => hne (congrArg _ h))
        rw [𝒦, hcells_un t1 ht1, hcells_un t2 ht2, 𝒣]
        intro p hp1 hp2
        obtain ⟨q1, hq1, rfl⟩ := 𝒞.mp hp1
        obtain ⟨q2, hq2, hqeq⟩ := 𝒞.mp hp2
        have h1 := hrem_ge t1 ht1 q1 hq1; have h2 := hrem_ge t2 ht2 q2 hq2
        have : q1 = q2 := Prod.ext (congrArg Prod.fst hqeq).symm (by have := congrArg Prod.snd hqeq; dsimp only at this; omega)
        subst this; exact 𝒣.mp hd hq1 hq2
      have hcov' : S'.biUnion (cells2D k) = (𝒠 k).image (· + r0) ×ˢ 𝒠 (n - k) := by
        ext ⟨r1, c1⟩
        simp only [𝒝, 𝒡, 𝒞, 𝒜]
        constructor
        · rintro ⟨u, hu, hp⟩
          obtain ⟨t, ht, rfl⟩ := 𝒞.mp hu
          rw [hcells_un t ht, 𝒞] at hp
          obtain ⟨q, hq, hqeq⟩ := hp
          have hb := hcell_bnd t (𝒴.mp ht).1 q hq
          have hge := hrem_ge t ht q hq
          have hr' := congrArg Prod.fst hqeq; have hc' := congrArg Prod.snd hqeq
          dsimp only at hr' hc'
          exact ⟨⟨r1 - r0, by omega, by omega⟩, by omega⟩
        · rintro ⟨⟨d, hd, rfl⟩, hc1⟩
          have hpS : (d + r0, c1 + k) ∈ S.biUnion (cells2D k) :=
            hcov.symm ▸ 𝒡.mpr ⟨𝒞.mpr ⟨d, 𝒜.mpr hd, rfl⟩, 𝒜.mpr (by omega)⟩
          obtain ⟨t, ht, hpt⟩ := 𝒝.mp hpS
          have htnB : t ∉ B := by
            intro htB; obtain ⟨d', _, rfl⟩ := 𝒞.mp htB
            rw [mem_cells2D_iff] at hpt; omega
          have hts : t ∈ S \ B := 𝒴.mpr ⟨ht, htnB⟩
          refine ⟨t.unshiftCol k, 𝒺 _ hts, ?_⟩
          rw [hcells_un t hts, 𝒞]
          exact ⟨(d + r0, c1 + k), hpt, Prod.ext rfl (𝓇 c1 k)⟩
      obtain ⟨L, hLsum, hSeq⟩ := ih (n - k) (by omega) hdisj' hcov'
      refine ⟨false :: L, by simp [hLsum]; omega, ?_⟩
      ext t
      constructor
      · intro ht
        by_cases htB : t ∈ B
        · obtain ⟨d, hd, rfl⟩ := 𝒞.mp htB
          exact 𝒝.mpr ⟨0, by simp, by
            simp only [𝓽, 𝔂, 𝔁, 𝓩, 𝓭, ↓reduceIte]
            exact 𝒞.mpr ⟨d, hd, rfl⟩⟩
        · have hts : t ∈ S \ B := 𝒴.mpr ⟨ht, htB⟩
          have hu : t.unshiftCol k ∈ S' := 𝒺 _ hts
          rw [hSeq, 𝒝] at hu
          obtain ⟨idx, hidx, htu⟩ := hu
          rw [𝓉, 𝓚] at hidx
          refine 𝒝.mpr ⟨idx + 1, by simp [hidx], ?_⟩
          rw [← hsh_un t hts]
          simp only [𝓪, 𝓅, 𝓗, 𝓖, 𝓭, ↓reduceIte]
          split_ifs at htu ⊢
          · rw [𝒤] at htu ⊢; rw [htu]; simp [Tile2D.shiftCol, add_comm]
          · rw [𝒞] at htu ⊢
            obtain ⟨d, hd, hdeq⟩ := htu
            exact ⟨d, hd, by rw [← hdeq]; simp [Tile2D.shiftCol, add_comm]⟩
      · intro ht
        obtain ⟨idx, hidx, hti⟩ := 𝒝.mp ht
        rw [𝓉, 𝓚] at hidx
        cases idx with
        | zero =>
          simp only [𝓽, 𝔂, 𝔁, 𝓩, 𝓭, ↓reduceIte, 𝒞] at hti
          obtain ⟨d, hd, rfl⟩ := hti
          exact hblock d (𝒜.mp hd)
        | succ idx =>
          simp only [𝓪, 𝓅, 𝓗, 𝓖, 𝓭, ↓reduceIte] at hti
          have hmem' : t.unshiftCol k ∈ S' := by
            rw [hSeq]
            refine 𝒝.mpr ⟨idx, by simp [show idx < L.length by simpa using hidx], ?_⟩
            split_ifs at hti ⊢
            · rw [𝒤] at hti ⊢; rw [hti]; simp [Tile2D.unshiftCol]
            · rw [𝒞] at hti ⊢
              obtain ⟨d, hd, rfl⟩ := hti
              exact ⟨d, hd, by simp [Tile2D.unshiftCol]⟩
          obtain ⟨u, hu, heq⟩ := 𝒞.mp hmem'
          have hgek : k ≤ t.col := by
            split_ifs at hti
            · rw [𝒤] at hti; rw [hti]; simp [Tile2D.col]
            · rw [𝒞] at hti; obtain ⟨d, _, rfl⟩ := hti; simp [Tile2D.col]
          have hteq : t = (t.unshiftCol k).shiftCol k := by
            cases t with
            | horiz r1 c1 => simp only [Tile2D.col] at hgek; simp [Tile2D.unshiftCol, Tile2D.shiftCol, 𝒧 hgek]
            | vert r1 c1 => simp only [Tile2D.col] at hgek; simp [Tile2D.unshiftCol, Tile2D.shiftCol, 𝒧 hgek]
          rw [hteq, ← heq, hsh_un u hu]
          exact (𝒴.mp hu).1

/-! ### Part 5: 3D Cuboids & 2D-with-Squares Reduction (Theorem 3.3) -/

/-- A 2D tile of size `1 × k`, `k × 1`, or `k × k`. -/
private inductive Tile2DSq (k : ℕ) where
  | horiz (row col : ℕ) : Tile2DSq k
  | vert (row col : ℕ) : Tile2DSq k
  | sq (row col : ℕ) : Tile2DSq k
  deriving DecidableEq

private def cells2DSq (k : ℕ) : Tile2DSq k → Finset (ℕ × ℕ)
  | .horiz r c => (𝒠 k).image fun d => (r, c + d)
  | .vert r c => (𝒠 k).image fun d => (r + d, c)
  | .sq r c => (𝒠 k ×ˢ 𝒠 k).image fun p => (r + p.1, c + p.2)

private lemma mem_cells2DSq_iff {k : ℕ} {t : Tile2DSq k} {p : ℕ × ℕ} :
    p ∈ cells2DSq k t ↔
      match t with
      | .horiz r c => p.1 = r ∧ c ≤ p.2 ∧ p.2 < c + k
      | .vert r c => r ≤ p.1 ∧ p.1 < r + k ∧ p.2 = c
      | .sq r c => r ≤ p.1 ∧ p.1 < r + k ∧ c ≤ p.2 ∧ p.2 < c + k := by
  cases t with
  | horiz r c =>
    simp only [cells2DSq, 𝒞, 𝒜]
    constructor
    · rintro ⟨d, hd, hp⟩; cases hp; exact ⟨rfl, by omega, by omega⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨p.2 - c, by omega, Prod.ext h1.symm (by omega)⟩
  | vert r c =>
    simp only [cells2DSq, 𝒞, 𝒜]
    constructor
    · rintro ⟨d, hd, hp⟩; cases hp; exact ⟨by omega, by omega, rfl⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨p.1 - r, by omega, Prod.ext (by omega) h3.symm⟩
  | sq r c =>
    simp only [cells2DSq, 𝒞, 𝒡, 𝒜]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, hp⟩; cases hp; exact ⟨by omega, by omega, by omega, by omega⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨(p.1 - r, p.2 - c), ⟨by omega, by omega⟩, Prod.ext (by omega) (by omega)⟩

private def IsTiling2DSq (k m n : ℕ) (T : Finset (Tile2DSq k)) : Prop :=
  (T : Set (Tile2DSq k)).PairwiseDisjoint (cells2DSq k) ∧
  T.biUnion (cells2DSq k) = 𝒠 m ×ˢ 𝒠 n

private def candidateTiles2DSq (k m n : ℕ) : Finset (Tile2DSq k) :=
  let box := 𝒠 m ×ˢ 𝒠 n
  (box.image fun p => Tile2DSq.horiz p.1 p.2) ∪
  (box.image fun p => Tile2DSq.vert p.1 p.2) ∪
  (box.image fun p => Tile2DSq.sq p.1 p.2)

private noncomputable def tilings2DSq (k m n : ℕ) : Finset (Finset (Tile2DSq k)) :=
  (candidateTiles2DSq k m n).powerset.filter (IsTiling2DSq k m n)

/-- For `m < 2 * k`, any subset `U ⊆ [0, m) × [0, n)` has at most ONE tiling by `k × k` squares! -/
private lemma unique_sq_tiling {k m n : ℕ} (hk : 2 ≤ k) (hm2k : m < 2 * k)
    (U : Finset (ℕ × ℕ)) (hU : U ⊆ 𝒠 m ×ˢ 𝒠 n)
    (A B : Finset (ℕ × ℕ))
    (hAd : (A : Set (ℕ × ℕ)).PairwiseDisjoint (fun q => cells2DSq k (.sq q.1 q.2)))
    (hBd : (B : Set (ℕ × ℕ)).PairwiseDisjoint (fun q => cells2DSq k (.sq q.1 q.2)))
    (hAc : A.biUnion (fun q => cells2DSq k (.sq q.1 q.2)) = U)
    (hBc : B.biUnion (fun q => cells2DSq k (.sq q.1 q.2)) = U) :
    A = B := by
  induction hcard : U.card using 𝓙 generalizing U A B with
  | h s ih =>
    by_cases hU0 : U = ∅
    · subst hU0
      have hAe : A = ∅ := by
        rw [𝒶]; intro q hq
        have : q ∈ (∅ : Finset (ℕ × ℕ)) := hAc ▸ 𝒝.mpr ⟨q, hq, by rw [mem_cells2DSq_iff]; omega⟩
        exact 𝓺 _ this
      have hBe : B = ∅ := by
        rw [𝒶]; intro q hq
        have : q ∈ (∅ : Finset (ℕ × ℕ)) := hBc ▸ 𝒝.mpr ⟨q, hq, by rw [mem_cells2DSq_iff]; omega⟩
        exact 𝓺 _ this
      exact hAe.trans hBe.symm
    have hUne : U.Nonempty := 𝓣.mpr hU0
    -- Take the minimum column `c0` occurring in `U`:
    let c0 := (U.image Prod.snd).min' (hUne.image Prod.snd)
    have hc0_mem : c0 ∈ U.image Prod.snd := 𝔣 _ _
    obtain ⟨p0, hp0U, hp0c⟩ := 𝒞.mp hc0_mem
    have hc0_le : ∀ p ∈ U, c0 ≤ p.2 := fun p hp => 𝔤 _ p.2 (𝒺 _ hp)
    -- `p0` is covered by some `qa ∈ A` and some `qb ∈ B`; both MUST have `qa.2 = c0` and `qb.2 = c0`!
    obtain ⟨qa, hqaA, hp0a⟩ := 𝒝.mp (hAc.symm ▸ hp0U)
    obtain ⟨qb, hqbB, hp0b⟩ := 𝒝.mp (hBc.symm ▸ hp0U)
    rw [mem_cells2DSq_iff] at hp0a hp0b
    have hqa_c : qa.2 = c0 := by
      have h1 := hc0_le qa (hAc ▸ 𝒝.mpr ⟨qa, hqaA, by rw [mem_cells2DSq_iff]; omega⟩)
      omega
    have hqb_c : qb.2 = c0 := by
      have h1 := hc0_le qb (hBc ▸ 𝒝.mpr ⟨qb, hqbB, by rw [mem_cells2DSq_iff]; omega⟩)
      omega
    -- Moreover, `qa` is the UNIQUE square of `A` covering any cell in column `c0`, because `m < 2 * k`!
    have hqa_uniq : ∀ q ∈ A, q.2 = c0 → q = qa := by
      intro q hq hqc
      by_contra hne
      have hd := hAd hq hqaA hne
      have hq_top : q.1 + (k - 1) < m := by
        have hmem : (q.1 + (k - 1), q.2) ∈ 𝒠 m ×ˢ 𝒠 n :=
          hU (hAc ▸ 𝒝.mpr ⟨q, hq, by rw [mem_cells2DSq_iff]; exact ⟨by omega, by omega, le_rfl, by omega⟩⟩)
        exact 𝒜.mp (𝒡.mp hmem).1
      have hqa_top : qa.1 + (k - 1) < m := by
        have hmem : (qa.1 + (k - 1), qa.2) ∈ 𝒠 m ×ˢ 𝒠 n :=
          hU (hAc ▸ 𝒝.mpr ⟨qa, hqaA, by rw [mem_cells2DSq_iff]; exact ⟨by omega, by omega, le_rfl, by omega⟩⟩)
        exact 𝒜.mp (𝒡.mp hmem).1
      exact 𝒣.mp hd
        (show (max q.1 qa.1, c0) ∈ cells2DSq k (.sq q.1 q.2) by rw [mem_cells2DSq_iff]; omega)
        (show (max q.1 qa.1, c0) ∈ cells2DSq k (.sq qa.1 qa.2) by rw [mem_cells2DSq_iff]; omega)
    have hqb_uniq : ∀ q ∈ B, q.2 = c0 → q = qb := by
      intro q hq hqc
      by_contra hne
      have hd := hBd hq hqbB hne
      have hq_top : q.1 + (k - 1) < m := by
        have hmem : (q.1 + (k - 1), q.2) ∈ 𝒠 m ×ˢ 𝒠 n :=
          hU (hBc ▸ 𝒝.mpr ⟨q, hq, by rw [mem_cells2DSq_iff]; exact ⟨by omega, by omega, le_rfl, by omega⟩⟩)
        exact 𝒜.mp (𝒡.mp hmem).1
      have hqb_top : qb.1 + (k - 1) < m := by
        have hmem : (qb.1 + (k - 1), qb.2) ∈ 𝒠 m ×ˢ 𝒠 n :=
          hU (hBc ▸ 𝒝.mpr ⟨qb, hqbB, by rw [mem_cells2DSq_iff]; exact ⟨by omega, by omega, le_rfl, by omega⟩⟩)
        exact 𝒜.mp (𝒡.mp hmem).1
      exact 𝒣.mp hd
        (show (max q.1 qb.1, c0) ∈ cells2DSq k (.sq q.1 q.2) by rw [mem_cells2DSq_iff]; omega)
        (show (max q.1 qb.1, c0) ∈ cells2DSq k (.sq qb.1 qb.2) by rw [mem_cells2DSq_iff]; omega)
    -- Hence `{r | (r, c0) ∈ U} = [qa.1, qa.1 + k) = [qb.1, qb.1 + k)`, so `qa = qb`!
    have hqab : qa = qb := by
      have hmin_a : ∀ r, (r, c0) ∈ U → qa.1 ≤ r := by
        intro r hr
        obtain ⟨q, hq, hpr⟩ := 𝒝.mp (hAc.symm ▸ hr)
        rw [mem_cells2DSq_iff] at hpr
        have hqc : q.2 = c0 := by
          have h1 := hc0_le q (hAc ▸ 𝒝.mpr ⟨q, hq, by rw [mem_cells2DSq_iff]; omega⟩); omega
        rw [hqa_uniq q hq hqc] at hpr; exact hpr.1
      have hmin_b : ∀ r, (r, c0) ∈ U → qb.1 ≤ r := by
        intro r hr
        obtain ⟨q, hq, hpr⟩ := 𝒝.mp (hBc.symm ▸ hr)
        rw [mem_cells2DSq_iff] at hpr
        have hqc : q.2 = c0 := by
          have h1 := hc0_le q (hBc ▸ 𝒝.mpr ⟨q, hq, by rw [mem_cells2DSq_iff]; omega⟩); omega
        rw [hqb_uniq q hq hqc] at hpr; exact hpr.1
      have h1 := hmin_a qb.1 (hBc ▸ 𝒝.mpr ⟨qb, hqbB, by rw [mem_cells2DSq_iff]; omega⟩)
      have h2 := hmin_b qa.1 (hAc ▸ 𝒝.mpr ⟨qa, hqaA, by rw [mem_cells2DSq_iff]; omega⟩)
      exact Prod.ext (le_antisymm h1 h2) (hqa_c.trans hqb_c.symm)
    subst hqab
    -- Peel off `qa` from `A` and `B` and apply IH to `U \ cells2DSq k (.sq qa.1 qa.2)`!
    let U' := U \ cells2DSq k (.sq qa.1 qa.2)
    have hAc' : (A.erase qa).biUnion (fun q => cells2DSq k (.sq q.1 q.2)) = U' := by
      ext p; simp only [U', 𝒴, 𝒝, 𝒼]
      constructor
      · rintro ⟨q, ⟨hne, hq⟩, hp⟩
        exact ⟨hAc ▸ 𝒝.mpr ⟨q, hq, hp⟩, fun hpa => 𝒣.mp (hAd hq hqaA hne) hp hpa⟩
      · rintro ⟨hpU, hnp⟩
        obtain ⟨q, hq, hp⟩ := 𝒝.mp (hAc.symm ▸ hpU)
        exact ⟨q, ⟨fun h => hnp (h ▸ hp), hq⟩, hp⟩
    have hBc' : (B.erase qa).biUnion (fun q => cells2DSq k (.sq q.1 q.2)) = U' := by
      ext p; simp only [U', 𝒴, 𝒝, 𝒼]
      constructor
      · rintro ⟨q, ⟨hne, hq⟩, hp⟩
        exact ⟨hBc ▸ 𝒝.mpr ⟨q, hq, hp⟩, fun hpa => 𝒣.mp (hBd hq hqbB hne) hp hpa⟩
      · rintro ⟨hpU, hnp⟩
        obtain ⟨q, hq, hp⟩ := 𝒝.mp (hBc.symm ▸ hpU)
        exact ⟨q, ⟨fun h => hnp (h ▸ hp), hq⟩, hp⟩
    have hU'card : U'.card < s := by
      rw [← hcard]
      exact 𝔈 (𝔡
        (fun p hp => hAc ▸ 𝒝.mpr ⟨qa, hqaA, hp⟩)
        ⟨qa, by rw [mem_cells2DSq_iff]; omega⟩)
    have her : A.erase qa = B.erase qa :=
      ih U'.card hU'card U' (𝓹.trans hU) (A.erase qa) (B.erase qa)
        (hAd.subset (𝔇 _ _)) (hBd.subset (𝔇 _ _)) hAc' hBc' rfl
    rw [← 𝔆 hqaA, ← 𝔆 hqbB, her]

private def liftTile3D (k : ℕ) : Tile2DSq k → Finset (Brick3D k)
  | .horiz r c => {.xz r c 0}
  | .vert r c => {.yz r c 0}
  | .sq r c => (𝒠 k).image fun z => .xy r c z

private lemma mem_cells_liftTile3D_iff (k : ℕ) (t : Tile2DSq k) (r c z : ℕ) :
    (r, c, z) ∈ (liftTile3D k t).biUnion (cells3D k) ↔ (r, c) ∈ cells2DSq k t ∧ z < k := by
  cases t with
  | horiz r0 c0 =>
    simp only [liftTile3D, 𝓓, cells3D, 𝒞, 𝒡, 𝒜, mem_cells2DSq_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl, rfl, rfl⟩; exact ⟨⟨rfl, by omega, by omega⟩, by omega⟩
    · rintro ⟨⟨rfl, hc1, hc2⟩, hz⟩; exact ⟨(c - c0, z), ⟨by omega, hz⟩, rfl, by omega, by omega⟩
  | vert r0 c0 =>
    simp only [liftTile3D, 𝓓, cells3D, 𝒞, 𝒡, 𝒜, mem_cells2DSq_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl, rfl, rfl⟩; exact ⟨⟨by omega, by omega, rfl⟩, by omega⟩
    · rintro ⟨⟨hr1, hr2, rfl⟩, hz⟩; exact ⟨(r - r0, z), ⟨by omega, hz⟩, by omega, rfl, by omega⟩
  | sq r0 c0 =>
    simp only [liftTile3D, 𝒝, 𝒞, 𝒜, mem_cells2DSq_iff]
    constructor
    · rintro ⟨_, ⟨z0, hz0, rfl⟩, h⟩
      simp only [cells3D, 𝒞, 𝒡, 𝒜, Prod.mk.injEq] at h
      rcases h with ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl, rfl, rfl⟩
      exact ⟨⟨by omega, by omega, by omega, by omega⟩, hz0⟩
    · rintro ⟨⟨hr1, hr2, hc1, hc2⟩, hz⟩
      refine ⟨.xy r0 c0 z, ⟨z, hz, rfl⟩, ?_⟩
      simp only [cells3D, 𝒞, 𝒡, 𝒜, Prod.mk.injEq]
      exact ⟨(r - r0, c - c0), ⟨by omega, by omega⟩, by omega, by omega, trivial⟩

private lemma h3D_lift_surj {k m n : ℕ} (hk : 2 ≤ k) (hm2k : m < 2 * k)
    {B : Finset (Brick3D k)} (hB : IsTiling3D k m n B) :
    ∃ T : Finset (Tile2DSq k), IsTiling2DSq k m n T ∧ T.biUnion (liftTile3D k) = B := by
  have hxz0 : ∀ r c z, Brick3D.xz r c z ∈ B → z = 0 := by
    intro r c z hb
    have htop : (r, c, z + (k - 1)) ∈ 𝒠 m ×ˢ (𝒠 n ×ˢ 𝒠 k) :=
      hB.2 ▸ 𝒝.mpr ⟨_, hb, 𝒞.mpr ⟨(0, k - 1),
        𝒡.mpr ⟨𝒜.mpr (by omega), 𝒜.mpr (by omega)⟩, by simp⟩⟩
    simp only [𝒡, 𝒜] at htop; omega
  have hyz0 : ∀ r c z, Brick3D.yz r c z ∈ B → z = 0 := by
    intro r c z hb
    have htop : (r, c, z + (k - 1)) ∈ 𝒠 m ×ˢ (𝒠 n ×ˢ 𝒠 k) :=
      hB.2 ▸ 𝒝.mpr ⟨_, hb, 𝒞.mpr ⟨(0, k - 1),
        𝒡.mpr ⟨𝒜.mpr (by omega), 𝒜.mpr (by omega)⟩, by simp⟩⟩
    simp only [𝒡, 𝒜] at htop; omega
  let proj : Brick3D k → Option (Tile2DSq k)
    | .xz r c 0 => some (.horiz r c)
    | .yz r c 0 => some (.vert r c)
    | .xy r c 0 => some (.sq r c)
    | _ => none
  have hproj_eq : ∀ b t, proj b = some t →
      b = match t with | .horiz r c => .xz r c 0 | .vert r c => .yz r c 0 | .sq r c => .xy r c 0 := by
    intro b t h
    cases b with
    | xz r c z => cases z with | zero => cases h; rfl | succ _ => cases h
    | yz r c z => cases z with | zero => cases h; rfl | succ _ => cases h
    | xy r c z => cases z with | zero => cases h; rfl | succ _ => cases h
  let T : Finset (Tile2DSq k) := B.filterMap proj (fun a b t ha hb => (hproj_eq a t ha).trans (hproj_eq b t hb).symm)
  have hmemT : ∀ t : Tile2DSq k, t ∈ T ↔
      match t with
      | .horiz r c => Brick3D.xz r c 0 ∈ B
      | .vert r c => Brick3D.yz r c 0 ∈ B
      | .sq r c => Brick3D.xy r c 0 ∈ B := by
    intro t
    simp only [T, 𝔥]
    constructor
    · rintro ⟨b, hb, h⟩; rw [hproj_eq b t h] at hb; cases t <;> exact hb
    · intro hb; cases t with
      | horiz r c => exact ⟨.xz r c 0, hb, rfl⟩
      | vert r c => exact ⟨.yz r c 0, hb, rfl⟩
      | sq r c => exact ⟨.xy r c 0, hb, rfl⟩
  have hslice : ∀ t : Tile2DSq k, ∀ p : ℕ × ℕ,
      p ∈ cells2DSq k t ↔ (p.1, p.2, 0) ∈ cells3D k (match t with | .horiz r c => .xz r c 0 | .vert r c => .yz r c 0 | .sq r c => .xy r c 0) := by
    intro t ⟨r, c⟩
    cases t with
    | horiz r0 c0 =>
      simp only [mem_cells2DSq_iff, cells3D, 𝒞, 𝒡, 𝒜, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, h1, h2⟩; exact ⟨(c - c0, 0), ⟨by omega, by omega⟩, rfl, by omega, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, _⟩, rfl, rfl, _⟩; exact ⟨rfl, by omega, by omega⟩
    | vert r0 c0 =>
      simp only [mem_cells2DSq_iff, cells3D, 𝒞, 𝒡, 𝒜, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, rfl⟩; exact ⟨(r - r0, 0), ⟨by omega, by omega⟩, by omega, rfl, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, _⟩, rfl, rfl, _⟩; exact ⟨by omega, by omega, rfl⟩
    | sq r0 c0 =>
      simp only [mem_cells2DSq_iff, cells3D, 𝒞, 𝒡, 𝒜, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩; exact ⟨(r - r0, c - c0), ⟨by omega, by omega⟩, by omega, by omega, trivial⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl, rfl, _⟩; exact ⟨by omega, by omega, by omega, by omega⟩
  have hT_tile : IsTiling2DSq k m n T := by
    refine ⟨?_, ?_⟩
    · intro t1 ht1 t2 ht2 hne
      rw [𝒦, 𝒣]
      intro p hp1 hp2
      rw [hslice] at hp1 hp2
      cases t1 <;> cases t2 <;>
      · have h1 := (hmemT _).mp ht1
        have h2 := (hmemT _).mp ht2
        exact 𝒣.mp (hB.1 h1 h2 (fun h => by cases h <;> exact hne rfl)) hp1 hp2
    · ext ⟨r, c⟩
      simp only [𝒝, 𝒡, 𝒜]
      constructor
      · rintro ⟨t, ht, hp⟩
        rw [hslice] at hp; dsimp only at hp
        cases t <;>
        · have hb := (hmemT _).mp ht
          have hmem : (r, c, 0) ∈ 𝒠 m ×ˢ (𝒠 n ×ˢ 𝒠 k) := hB.2 ▸ 𝒝.mpr ⟨_, hb, hp⟩
          simp only [𝒡, 𝒜] at hmem
          exact ⟨hmem.1, hmem.2.1⟩
      · rintro ⟨hr, hc⟩
        have hmem : (r, c, 0) ∈ B.biUnion (cells3D k) :=
          hB.2.symm ▸ 𝒡.mpr ⟨𝒜.mpr hr, 𝒡.mpr ⟨𝒜.mpr hc, 𝒜.mpr (show 0 < k by omega)⟩⟩
        obtain ⟨b, hb, hpb⟩ := 𝒝.mp hmem
        cases b with
        | xz r0 c0 z0 =>
          have hz := hxz0 r0 c0 z0 hb; subst hz
          exact ⟨.horiz r0 c0, (hmemT _).mpr hb, (hslice (.horiz r0 c0) (r, c)).mpr hpb⟩
        | yz r0 c0 z0 =>
          have hz := hyz0 r0 c0 z0 hb; subst hz
          exact ⟨.vert r0 c0, (hmemT _).mpr hb, (hslice (.vert r0 c0) (r, c)).mpr hpb⟩
        | xy r0 c0 z0 =>
          have hz : z0 = 0 := by simp only [cells3D, 𝒞] at hpb; rcases hpb with ⟨_, _, h⟩; exact congrArg (fun p => p.2.2) h
          subst hz
          exact ⟨.sq r0 c0, (hmemT _).mpr hb, (hslice (.sq r0 c0) (r, c)).mpr hpb⟩
  have hxy_eq : ∀ z < k, ∀ r c, Brick3D.xy r c z ∈ B ↔ Brick3D.xy r c 0 ∈ B := by
    intro z hz
    let A0 : Finset (ℕ × ℕ) := (𝒠 m ×ˢ 𝒠 n).filter fun q => Brick3D.xy q.1 q.2 0 ∈ B
    let Az : Finset (ℕ × ℕ) := (𝒠 m ×ˢ 𝒠 n).filter fun q => Brick3D.xy q.1 q.2 z ∈ B
    let V0 : Finset (ℕ × ℕ) :=
      (B.filter fun b => match b with | .xy _ _ _ => false | _ => true).biUnion fun b =>
        match b with
        | .xz r c _ => cells2DSq k (.horiz r c)
        | .yz r c _ => cells2DSq k (.vert r c)
        | .xy _ _ _ => ∅
    let U : Finset (ℕ × ℕ) := (𝒠 m ×ˢ 𝒠 n) \ V0
    have hcov_z : ∀ z' < k,
        let A' := (𝒠 m ×ˢ 𝒠 n).filter fun q => Brick3D.xy q.1 q.2 z' ∈ B
        (A' : Set (ℕ × ℕ)).PairwiseDisjoint (fun q => cells2DSq k (.sq q.1 q.2)) ∧
        A'.biUnion (fun q => cells2DSq k (.sq q.1 q.2)) = U := by
      intro z' hz' A'
      refine ⟨?_, ?_⟩
      · intro q1 hq1 q2 hq2 hne
        rw [𝓋, 𝒢] at hq1 hq2
        have hbne : (Brick3D.xy q1.1 q1.2 z' : Brick3D k) ≠ Brick3D.xy q2.1 q2.2 z' := fun h => by
          injection h with h1 h2 _; exact hne (Prod.ext h1 h2)
        have hd := hB.1 hq1.2 hq2.2 hbne
        rw [𝒦, 𝒣]
        intro p hp1 hp2
        rw [mem_cells2DSq_iff] at hp1 hp2
        have hm1 : (p.1, p.2, z') ∈ cells3D k (.xy q1.1 q1.2 z') :=
          𝒞.mpr ⟨(p.1 - q1.1, p.2 - q1.2), 𝒡.mpr ⟨𝒜.mpr (by omega), 𝒜.mpr (by omega)⟩, by simp [𝒰 hp1.1, 𝒰 hp1.2.2.1]⟩
        have hm2 : (p.1, p.2, z') ∈ cells3D k (.xy q2.1 q2.2 z') :=
          𝒞.mpr ⟨(p.1 - q2.1, p.2 - q2.2), 𝒡.mpr ⟨𝒜.mpr (by omega), 𝒜.mpr (by omega)⟩, by simp [𝒰 hp2.1, 𝒰 hp2.2.2.1]⟩
        exact 𝒣.mp hd hm1 hm2
      · ext ⟨r, c⟩
        simp only [U, 𝒴, 𝒝, A', 𝒢, 𝒡, 𝒜]
        constructor
        · rintro ⟨⟨r0, c0⟩, ⟨_, hxyB⟩, hp⟩
          rw [mem_cells2DSq_iff] at hp
          have h3m : (r, c, z') ∈ cells3D k (.xy r0 c0 z') :=
            𝒞.mpr ⟨(r - r0, c - c0), 𝒡.mpr ⟨𝒜.mpr (by omega), 𝒜.mpr (by omega)⟩, by simp [𝒰 hp.1, 𝒰 hp.2.2.1]⟩
          have hbox := hB.2 ▸ 𝒝.mpr ⟨_, hxyB, h3m⟩
          simp only [𝒡, 𝒜] at hbox
          refine ⟨⟨hbox.1, hbox.2.1⟩, fun hV => ?_⟩
          obtain ⟨b, hb, hpb⟩ := 𝒝.mp hV
          rw [𝒢] at hb
          cases b with
          | xy _ _ _ => simp at hb
          | xz r1 c1 z1 =>
            have hz1 := hxz0 r1 c1 z1 hb.1; subst hz1
            rw [mem_cells2DSq_iff] at hpb
            have h3b : (r, c, z') ∈ cells3D k (.xz r1 c1 0) :=
              𝒞.mpr ⟨(c - c1, z'), 𝒡.mpr ⟨𝒜.mpr (by omega), 𝒜.mpr hz'⟩, by simp [hpb.1.symm, 𝒰 hpb.2.1]⟩
            exact 𝒣.mp (hB.1 hxyB hb.1 (by intro h; cases h)) h3m h3b
          | yz r1 c1 z1 =>
            have hz1 := hyz0 r1 c1 z1 hb.1; subst hz1
            rw [mem_cells2DSq_iff] at hpb
            have h3b : (r, c, z') ∈ cells3D k (.yz r1 c1 0) :=
              𝒞.mpr ⟨(r - r1, z'), 𝒡.mpr ⟨𝒜.mpr (by omega), 𝒜.mpr hz'⟩, by simp [hpb.2.2.symm, 𝒰 hpb.1]⟩
            exact 𝒣.mp (hB.1 hxyB hb.1 (by intro h; cases h)) h3m h3b
        · rintro ⟨⟨hr, hc⟩, hnV⟩
          have hmem : (r, c, z') ∈ B.biUnion (cells3D k) :=
            hB.2.symm ▸ 𝒡.mpr ⟨𝒜.mpr hr, 𝒡.mpr ⟨𝒜.mpr hc, 𝒜.mpr hz'⟩⟩
          obtain ⟨b, hb, hpb⟩ := 𝒝.mp hmem
          cases b with
          | xz r1 c1 z1 =>
            exfalso; apply hnV
            refine 𝒝.mpr ⟨.xz r1 c1 z1, 𝒢.mpr ⟨hb, rfl⟩, ?_⟩
            simp only [cells3D, 𝒞, 𝒡, 𝒜, Prod.mk.injEq] at hpb
            rcases hpb with ⟨⟨a, b⟩, ⟨ha, _⟩, rfl, rfl, _⟩
            rw [mem_cells2DSq_iff]; exact ⟨rfl, by omega, by omega⟩
          | yz r1 c1 z1 =>
            exfalso; apply hnV
            refine 𝒝.mpr ⟨.yz r1 c1 z1, 𝒢.mpr ⟨hb, rfl⟩, ?_⟩
            simp only [cells3D, 𝒞, 𝒡, 𝒜, Prod.mk.injEq] at hpb
            rcases hpb with ⟨⟨a, b⟩, ⟨ha, _⟩, rfl, rfl, _⟩
            rw [mem_cells2DSq_iff]; exact ⟨by omega, by omega, rfl⟩
          | xy r0 c0 z0 =>
            simp only [cells3D, 𝒞, 𝒡, 𝒜, Prod.mk.injEq] at hpb
            rcases hpb with ⟨⟨a, b⟩, ⟨ha, hb'⟩, hr', hc', hz'eq⟩
            subst hz'eq
            have hanch : (r0, c0, z0) ∈ 𝒠 m ×ˢ (𝒠 n ×ˢ 𝒠 k) :=
              hB.2 ▸ 𝒝.mpr ⟨_, hb, 𝒞.mpr ⟨(0, 0), 𝒡.mpr ⟨𝒜.mpr (by omega), 𝒜.mpr (by omega)⟩, by simp⟩⟩
            simp only [𝒡, 𝒜] at hanch
            exact ⟨(r0, c0), ⟨⟨hanch.1, hanch.2.1⟩, hb⟩, by rw [mem_cells2DSq_iff]; omega⟩
    have hAeq : Az = A0 := unique_sq_tiling hk hm2k U 𝓹 Az A0
      (hcov_z z hz).1 (hcov_z 0 (by omega)).1 (hcov_z z hz).2 (hcov_z 0 (by omega)).2
    intro r c
    have hanch_b : ∀ z' < k, Brick3D.xy r c z' ∈ B → r < m ∧ c < n := fun z' _ hb => by
      have h0 : (r, c, z') ∈ 𝒠 m ×ˢ (𝒠 n ×ˢ 𝒠 k) :=
        hB.2 ▸ 𝒝.mpr ⟨_, hb, 𝒞.mpr ⟨(0, 0), 𝒡.mpr ⟨𝒜.mpr (by omega), 𝒜.mpr (by omega)⟩, by simp⟩⟩
      simp only [𝒡, 𝒜] at h0; exact ⟨h0.1, h0.2.1⟩
    constructor
    · intro hbz
      have hmn := hanch_b z hz hbz
      have hm : (r, c) ∈ Az := 𝒢.mpr ⟨𝒡.mpr ⟨𝒜.mpr hmn.1, 𝒜.mpr hmn.2⟩, hbz⟩
      rw [hAeq] at hm; exact (𝒢.mp hm).2
    · intro hb0
      have hmn := hanch_b 0 (by omega) hb0
      have hm : (r, c) ∈ A0 := 𝒢.mpr ⟨𝒡.mpr ⟨𝒜.mpr hmn.1, 𝒜.mpr hmn.2⟩, hb0⟩
      rw [← hAeq] at hm; exact (𝒢.mp hm).2
  refine ⟨T, hT_tile, ?_⟩
  ext b
  cases b with
  | xz r c z =>
    simp only [𝒝]
    constructor
    · rintro ⟨t, ht, hbt⟩; cases t <;> simp [liftTile3D] at hbt
      rcases hbt with ⟨rfl, rfl, rfl⟩; exact (hmemT _).mp ht
    · intro hb; have hz := hxz0 r c z hb; subst hz
      exact ⟨.horiz r c, (hmemT _).mpr hb, by simp [liftTile3D]⟩
  | yz r c z =>
    simp only [𝒝]
    constructor
    · rintro ⟨t, ht, hbt⟩; cases t <;> simp [liftTile3D] at hbt
      rcases hbt with ⟨rfl, rfl, rfl⟩; exact (hmemT _).mp ht
    · intro hb; have hz := hyz0 r c z hb; subst hz
      exact ⟨.vert r c, (hmemT _).mpr hb, by simp [liftTile3D]⟩
  | xy r c z =>
    simp only [𝒝]
    constructor
    · rintro ⟨t, ht, hbt⟩; cases t <;> simp [liftTile3D] at hbt
      rcases hbt with ⟨hz', hr', hc'⟩
      rw [← hr', ← hc']
      exact (hxy_eq z hz' _ _).mpr ((hmemT _).mp ht)
    · intro hb
      have hz : z < k := by
        have h0 : (r, c, z) ∈ 𝒠 m ×ˢ (𝒠 n ×ˢ 𝒠 k) :=
          hB.2 ▸ 𝒝.mpr ⟨_, hb, 𝒞.mpr ⟨(0, 0), 𝒡.mpr ⟨𝒜.mpr (by omega), 𝒜.mpr (by omega)⟩, by simp⟩⟩
        simp only [𝒡, 𝒜] at h0; exact h0.2.2
      exact ⟨.sq r c, (hmemT _).mpr ((hxy_eq z hz r c).mp hb), 𝒞.mpr ⟨z, 𝒜.mpr hz, rfl⟩⟩

private lemma h3D_eq_tilings2DSq (k m n : ℕ) (hk : 2 ≤ k) (hm2k : m < 2 * k) :
    h3D k m n = (tilings2DSq k m n).card := by
  unfold h3D
  have hmem3 : ∀ T, T ∈ tilings3D k m n ↔ IsTiling3D k m n T := by
    intro T; unfold tilings3D; rw [𝒢, 𝒾]
    refine ⟨And.right, fun hT => ⟨?_, hT⟩⟩
    intro b hb
    cases b with
    | xy r c z =>
      have h0 : (r, c, z) ∈ 𝒠 m ×ˢ (𝒠 n ×ˢ 𝒠 k) :=
        hT.2 ▸ 𝒝.mpr ⟨_, hb, 𝒞.mpr ⟨(0, 0), 𝒡.mpr ⟨𝒜.mpr (by omega), 𝒜.mpr (by omega)⟩, by simp⟩⟩
      exact 𝒯 _ (𝒯 _ (𝒞.mpr ⟨(r, c, z), h0, rfl⟩))
    | xz r c z =>
      have h0 : (r, c, z) ∈ 𝒠 m ×ˢ (𝒠 n ×ˢ 𝒠 k) :=
        hT.2 ▸ 𝒝.mpr ⟨_, hb, 𝒞.mpr ⟨(0, 0), 𝒡.mpr ⟨𝒜.mpr (by omega), 𝒜.mpr (by omega)⟩, by simp⟩⟩
      exact 𝒯 _ (𝒪 _ (𝒞.mpr ⟨(r, c, z), h0, rfl⟩))
    | yz r c z =>
      have h0 : (r, c, z) ∈ 𝒠 m ×ˢ (𝒠 n ×ˢ 𝒠 k) :=
        hT.2 ▸ 𝒝.mpr ⟨_, hb, 𝒞.mpr ⟨(0, 0), 𝒡.mpr ⟨𝒜.mpr (by omega), 𝒜.mpr (by omega)⟩, by simp⟩⟩
      exact 𝒪 _ (𝒞.mpr ⟨(r, c, z), h0, rfl⟩)
  have hmem2 : ∀ T, T ∈ tilings2DSq k m n ↔ IsTiling2DSq k m n T := by
    intro T; unfold tilings2DSq; rw [𝒢, 𝒾]
    refine ⟨And.right, fun hT => ⟨?_, hT⟩⟩
    intro t ht
    cases t with
    | horiz r c =>
      have h0 : (r, c) ∈ 𝒠 m ×ˢ 𝒠 n :=
        hT.2 ▸ 𝒝.mpr ⟨_, ht, by rw [mem_cells2DSq_iff]; exact ⟨rfl, le_rfl, by omega⟩⟩
      exact 𝒯 _ (𝒯 _ (𝒞.mpr ⟨(r, c), h0, rfl⟩))
    | vert r c =>
      have h0 : (r, c) ∈ 𝒠 m ×ˢ 𝒠 n :=
        hT.2 ▸ 𝒝.mpr ⟨_, ht, by rw [mem_cells2DSq_iff]; exact ⟨le_rfl, by omega, rfl⟩⟩
      exact 𝒯 _ (𝒪 _ (𝒞.mpr ⟨(r, c), h0, rfl⟩))
    | sq r c =>
      have h0 : (r, c) ∈ 𝒠 m ×ˢ 𝒠 n :=
        hT.2 ▸ 𝒝.mpr ⟨_, ht, by rw [mem_cells2DSq_iff]; omega⟩
      exact 𝒪 _ (𝒞.mpr ⟨(r, c), h0, rfl⟩)
  symm
  refine 𝓵 (fun T _ => T.biUnion (liftTile3D k)) ?_ ?_ ?_
  · intro T hT
    rw [hmem2] at hT; rw [hmem3]
    refine ⟨?_, ?_⟩
    · intro b1 hb1 b2 hb2 hne
      obtain ⟨t1, ht1, hb1'⟩ := 𝒝.mp hb1
      obtain ⟨t2, ht2, hb2'⟩ := 𝒝.mp hb2
      by_cases ht12 : t1 = t2
      · subst ht12
        cases t1 with
        | horiz r0 c0 => simp [liftTile3D] at hb1' hb2'; exact absurd (hb1'.trans hb2'.symm) hne
        | vert r0 c0 => simp [liftTile3D] at hb1' hb2'; exact absurd (hb1'.trans hb2'.symm) hne
        | sq r0 c0 =>
          obtain ⟨z1, _, rfl⟩ := 𝒞.mp hb1'
          obtain ⟨z2, _, rfl⟩ := 𝒞.mp hb2'
          have hzne : z1 ≠ z2 := fun h => hne (congrArg (Brick3D.xy r0 c0) h)
          rw [𝒦, 𝒣]; intro p hp1 hp2
          simp only [cells3D, 𝒞] at hp1 hp2
          rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, h2⟩
          injection h2 with _ h2'; injection h2' with _ h2''; exact hzne h2''.symm
      · have hd := hT.1 ht1 ht2 ht12
        rw [𝒦, 𝒣]
        intro ⟨r, c, z⟩ hp1 hp2
        have h1 : (r, c) ∈ cells2DSq k t1 :=
          ((mem_cells_liftTile3D_iff k t1 r c z).mp (𝒝.mpr ⟨b1, hb1', hp1⟩)).1
        have h2 : (r, c) ∈ cells2DSq k t2 :=
          ((mem_cells_liftTile3D_iff k t2 r c z).mp (𝒝.mpr ⟨b2, hb2', hp2⟩)).1
        exact 𝒣.mp hd h1 h2
    · rw [𝒵]
      ext ⟨r, c, z⟩
      rw [𝒝]; simp_rw [mem_cells_liftTile3D_iff]
      simp only [𝒡, 𝒜]
      constructor
      · rintro ⟨t, ht, hrc, hz⟩
        have hmn : (r, c) ∈ 𝒠 m ×ˢ 𝒠 n := hT.2 ▸ 𝒝.mpr ⟨t, ht, hrc⟩
        rw [𝒡, 𝒜, 𝒜] at hmn
        exact ⟨hmn.1, hmn.2, hz⟩
      · rintro ⟨hr, hc, hz⟩
        have hmem : (r, c) ∈ T.biUnion (cells2DSq k) :=
          hT.2.symm ▸ 𝒡.mpr ⟨𝒜.mpr hr, 𝒜.mpr hc⟩
        obtain ⟨t, ht, hrc⟩ := 𝒝.mp hmem
        exact ⟨t, ht, hrc, hz⟩
  · intro T1 _ T2 _ heq
    ext t
    cases t with
    | horiz r c =>
      have hm := 𝓁.mp heq (.xz r c 0)
      simp only [𝒝] at hm
      constructor
      · intro ht
        obtain ⟨u, hu, hbu⟩ := hm.mp ⟨.horiz r c, ht, by simp [liftTile3D]⟩
        cases u <;> simp [liftTile3D] at hbu; rcases hbu with ⟨rfl, rfl⟩; exact hu
      · intro ht
        obtain ⟨u, hu, hbu⟩ := hm.mpr ⟨.horiz r c, ht, by simp [liftTile3D]⟩
        cases u <;> simp [liftTile3D] at hbu; rcases hbu with ⟨rfl, rfl⟩; exact hu
    | vert r c =>
      have hm := 𝓁.mp heq (.yz r c 0)
      simp only [𝒝] at hm
      constructor
      · intro ht
        obtain ⟨u, hu, hbu⟩ := hm.mp ⟨.vert r c, ht, by simp [liftTile3D]⟩
        cases u <;> simp [liftTile3D] at hbu; rcases hbu with ⟨rfl, rfl⟩; exact hu
      · intro ht
        obtain ⟨u, hu, hbu⟩ := hm.mpr ⟨.vert r c, ht, by simp [liftTile3D]⟩
        cases u <;> simp [liftTile3D] at hbu; rcases hbu with ⟨rfl, rfl⟩; exact hu
    | sq r c =>
      have hm := 𝓁.mp heq (.xy r c 0)
      simp only [𝒝] at hm
      constructor
      · intro ht
        obtain ⟨u, hu, hbu⟩ := hm.mp ⟨.sq r c, ht, 𝒞.mpr ⟨0, 𝒜.mpr (by omega), rfl⟩⟩
        cases u <;> simp [liftTile3D] at hbu; rcases hbu with ⟨_, rfl, rfl⟩; exact hu
      · intro ht
        obtain ⟨u, hu, hbu⟩ := hm.mpr ⟨.sq r c, ht, 𝒞.mpr ⟨0, 𝒜.mpr (by omega), rfl⟩⟩
        cases u <;> simp [liftTile3D] at hbu; rcases hbu with ⟨_, rfl, rfl⟩; exact hu
  · intro B hB
    rw [hmem3] at hB
    obtain ⟨T, hT, hTeq⟩ := h3D_lift_surj hk hm2k hB
    exact ⟨T, (hmem2 T).mpr hT, hTeq⟩

/-! ### Part 4B: Proposition 2.5, Theorem 2.8, and Theorem 2.9 (`k < m < 2k`) -/

private def HallM (k m : ℕ) : Finset (Tile2D k) :=
  (𝒠 m).image fun r => Tile2D.horiz r 0

private def VblockM (k m r0 : ℕ) : Finset (Tile2D k) :=
  outerHorizTiles k m 1 r0 ∪ (𝒠 k).image fun c => Tile2D.vert r0 c

private lemma faultFree2D_lt_k {k m n : ℕ} (hk : 2 ≤ k) (hkm : k < m) (hm2k : m < 2 * k)
    (hn : n < k) : faultFree2D k m n = ∅ := by
  by_cases hn0 : n = 0
  · subst hn0; simp [faultFree2D]
  rw [𝒶]
  intro T hT
  rw [mem_faultFree2D_iff (by omega) (by omega)] at hT
  obtain ⟨hTile, _⟩ := hT
  -- No horizontal tile fits in `[0, m) × [0, n)` because `n < k`:
  have hno_h : ∀ r c, Tile2D.horiz r c ∉ T := by
    intro r c ht
    have hmem : (r, c + (k - 1)) ∈ 𝒠 m ×ˢ 𝒠 n :=
      hTile.2 ▸ 𝒝.mpr ⟨_, ht, by rw [mem_cells2D_iff]; exact ⟨rfl, by omega, by omega⟩⟩
    rw [𝒡, 𝒜, 𝒜] at hmem; omega
  -- Cover `(0, 0)` with a vertical tile `vert r0 0`, which must have `r0 = 0`, then `(k, 0)` cannot be covered!
  have h00 : (0, 0) ∈ T.biUnion (cells2D k) :=
    hTile.2.symm ▸ 𝒡.mpr ⟨𝒜.mpr (by omega), 𝒜.mpr (by omega)⟩
  obtain ⟨t0, ht0, h0m⟩ := 𝒝.mp h00
  cases t0 with
  | horiz r c => exact hno_h r c ht0
  | vert r0 c0 =>
    rw [mem_cells2D_iff] at h0m
    have hr0 : r0 = 0 := by omega
    have hc0 : c0 = 0 := by omega
    subst hr0; subst hc0
    have hk0 : (k, 0) ∈ T.biUnion (cells2D k) :=
      hTile.2.symm ▸ 𝒡.mpr ⟨𝒜.mpr hkm, 𝒜.mpr (by omega)⟩
    obtain ⟨t1, ht1, hkm'⟩ := 𝒝.mp hk0
    cases t1 with
    | horiz r c => exact hno_h r c ht1
    | vert r1 c1 =>
      rw [mem_cells2D_iff] at hkm'
      have hc1 : c1 = 0 := hkm'.2.2.symm
      subst hc1
      have htop : (r1 + (k - 1), 0) ∈ 𝒠 m ×ˢ 𝒠 n :=
        hTile.2 ▸ 𝒝.mpr ⟨_, ht1, by rw [mem_cells2D_iff]; exact ⟨by omega, by omega, rfl⟩⟩
      rw [𝒡, 𝒜] at htop
      have hr1_lt : r1 < k := by omega
      have hne : (Tile2D.vert 0 0 : Tile2D k) ≠ Tile2D.vert r1 0 := fun h => by injection h; omega
      exact 𝒣.mp (hTile.1 ht0 ht1 hne)
        (show (r1, 0) ∈ cells2D k (.vert 0 0) by rw [mem_cells2D_iff]; omega)
        (show (r1, 0) ∈ cells2D k (.vert r1 0) by rw [mem_cells2D_iff]; omega)

private lemma HallM_mem_faultFree {k m : ℕ} (hk : 2 ≤ k) (hkm : k < m) :
    HallM k m ∈ faultFree2D k m k ∧ ((HallM k m).filter fun t => t.isVert).card = 0 := by
  have htile : IsTiling2D k m k (HallM k m) := by
    refine ⟨?_, ?_⟩
    · intro t1 ht1 t2 ht2 hne
      obtain ⟨r1, _, rfl⟩ := 𝒞.mp ht1
      obtain ⟨r2, _, rfl⟩ := 𝒞.mp ht2
      have hrne : r1 ≠ r2 := fun h => hne (congrArg (fun r => Tile2D.horiz r 0) h)
      rw [𝒦, 𝒣]
      intro p hp1 hp2; rw [mem_cells2D_iff] at hp1 hp2; omega
    · ext ⟨r, c⟩
      simp only [HallM, 𝒝, 𝒞, 𝒜,
        mem_cells2D_iff, 𝒡]
      constructor
      · rintro ⟨_, ⟨r0, hr0, rfl⟩, rfl, _, hc⟩; exact ⟨hr0, by omega⟩
      · rintro ⟨hr, hc⟩; exact ⟨.horiz r 0, ⟨r, hr, rfl⟩, rfl, by omega, by omega⟩
  refine ⟨?_, ?_⟩
  · rw [mem_faultFree2D_iff (by omega) (by omega)]
    refine ⟨htile, fun a ha1 ha2 hns => ?_⟩
    have h0 : Tile2D.horiz 0 0 ∈ HallM k m := 𝒞.mpr ⟨0, 𝒜.mpr (by omega), rfl⟩
    have := noStraddle_iff_horiz.mp hns 0 0 h0
    omega
  · rw [𝔴, 𝔭]
    intro t ht; obtain ⟨r, _, rfl⟩ := 𝒞.mp ht; simp [Tile2D.isVert]

private lemma VblockM_mem_faultFree {k m r0 : ℕ} (hk : 2 ≤ k) (hkm : k < m) (hr0 : r0 ≤ m - k) :
    VblockM k m r0 ∈ faultFree2D k m k ∧ ((VblockM k m r0).filter fun t => t.isVert).card = k := by
  have htile : IsTiling2D k m k (VblockM k m r0) := by
    refine ⟨?_, ?_⟩
    · intro t1 ht1 t2 ht2 hne
      rw [𝓋, VblockM, 𝒥] at ht1 ht2
      rw [𝒦, 𝒣]
      intro p hp1 hp2
      rcases ht1 with h1 | h1 <;> rcases ht2 with h2 | h2
      · simp only [outerHorizTiles, 𝒝, 𝒢, 𝒜, 𝒞] at h1 h2
        rcases h1 with ⟨r1, _, j1, hj1, rfl⟩; rcases h2 with ⟨r2, _, j2, hj2, rfl⟩
        rw [mem_cells2D_iff] at hp1 hp2
        have hj10 : j1 = 0 := by omega
        have hj20 : j2 = 0 := by omega
        subst hj10; subst hj20
        exact hne (congrArg (fun r => Tile2D.horiz r (0 * k)) (hp1.1.symm.trans hp2.1))
      · simp only [outerHorizTiles, 𝒝, 𝒢, 𝒜, 𝒞] at h1
        rcases h1 with ⟨r1, ⟨_, hout⟩, _, _, rfl⟩
        obtain ⟨c2, _, rfl⟩ := 𝒞.mp h2
        rw [mem_cells2D_iff] at hp1 hp2; omega
      · obtain ⟨c1, _, rfl⟩ := 𝒞.mp h1
        simp only [outerHorizTiles, 𝒝, 𝒢, 𝒜, 𝒞] at h2
        rcases h2 with ⟨r2, ⟨_, hout⟩, _, _, rfl⟩
        rw [mem_cells2D_iff] at hp1 hp2; omega
      · obtain ⟨c1, _, rfl⟩ := 𝒞.mp h1
        obtain ⟨c2, _, rfl⟩ := 𝒞.mp h2
        rw [mem_cells2D_iff] at hp1 hp2
        exact hne (congrArg (Tile2D.vert r0) (hp1.2.2.symm.trans hp2.2.2))
    · ext ⟨r, c⟩
      simp only [VblockM, outerHorizTiles, 𝓠, 𝒥, 𝒝, 𝒢, 𝒞, 𝒜,
        mem_cells2D_iff, 𝒡]
      constructor
      · rintro (⟨_, ⟨r1, ⟨hr1, _⟩, j1, hj1, rfl⟩, rfl, _, hc⟩ | ⟨_, ⟨c1, hc1, rfl⟩, hr1, hr2, rfl⟩)
        · have hj0 : j1 = 0 := by omega
          subst hj0; exact ⟨hr1, by omega⟩
        · exact ⟨by omega, hc1⟩
      · rintro ⟨hr, hc⟩
        by_cases hin : r0 ≤ r ∧ r < r0 + k
        · exact Or.inr ⟨.vert r0 c, ⟨c, hc, rfl⟩, hin.1, hin.2, rfl⟩
        · exact Or.inl ⟨.horiz r 0, ⟨r, ⟨hr, by omega⟩, 0, by omega, by simp⟩, rfl, by omega, by omega⟩
  refine ⟨?_, ?_⟩
  · rw [mem_faultFree2D_iff (by omega) (by omega)]
    refine ⟨htile, fun a ha1 ha2 hns => ?_⟩
    have hex_out : ∃ r < m, r < r0 ∨ r0 + k ≤ r := by
      by_cases h0 : r0 = 0; · exact ⟨k, hkm, Or.inr (by omega)⟩
      · exact ⟨0, by omega, Or.inl (by omega)⟩
    obtain ⟨ro, hro1, hro2⟩ := hex_out
    have hmem : Tile2D.horiz ro 0 ∈ VblockM k m r0 := 𝒯 _ (𝒝.mpr ⟨ro, 𝒢.mpr ⟨𝒜.mpr hro1, hro2⟩,
        𝒞.mpr ⟨0, 𝒜.mpr (by omega), by simp⟩⟩)
    have := noStraddle_iff_horiz.mp hns ro 0 hmem; omega
  · have hflt : (VblockM k m r0).filter (fun t => t.isVert) = (𝒠 k).image (fun c => Tile2D.vert r0 c) := by
      ext t; simp only [VblockM, outerHorizTiles, 𝒢, 𝒥, 𝒝, 𝒞, 𝒜]
      constructor
      · rintro ⟨(⟨r1, _, _, _, rfl⟩ | ⟨c1, hc1, rfl⟩), hv⟩
        · simp [Tile2D.isVert] at hv
        · exact ⟨c1, hc1, rfl⟩
      · rintro ⟨c1, hc1, rfl⟩; exact ⟨Or.inr ⟨c1, hc1, rfl⟩, rfl⟩
    rw [hflt, 𝒭 _ (fun a b h => by injection h), 𝒷]

private lemma faultFree2D_eq_k_class {k m : ℕ} (hk : 2 ≤ k) (hkm : k < m) (hm2k : m < 2 * k) :
    faultFree2D k m k = insert (HallM k m) ((𝒠 (m - k + 1)).image (VblockM k m)) ∧
    HallM k m ∉ (𝒠 (m - k + 1)).image (VblockM k m) ∧
    𝓨 (VblockM k m) := by
  have hinj : 𝓨 (VblockM k m) := by
    intro r1 r2 heq
    have hmem : Tile2D.vert r1 0 ∈ VblockM k m r2 := by
      rw [← heq]; exact 𝒪 _ (𝒞.mpr ⟨0, 𝒜.mpr (by omega), rfl⟩)
    simp only [VblockM, outerHorizTiles, 𝒥, 𝒝, 𝒞] at hmem
    rcases hmem with ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩
    · cases h
    · injection h with h1; exact h1.symm
  have hnotmem : HallM k m ∉ (𝒠 (m - k + 1)).image (VblockM k m) := by
    intro hmem
    obtain ⟨r0, _, hr0⟩ := 𝒞.mp hmem
    have hv : Tile2D.vert r0 0 ∈ HallM k m := by
      rw [← hr0]; exact 𝒪 _ (𝒞.mpr ⟨0, 𝒜.mpr (by omega), rfl⟩)
    obtain ⟨_, _, h⟩ := 𝒞.mp hv; cases h
  refine ⟨?_, hnotmem, hinj⟩
  ext T
  simp only [𝒳, 𝒞, 𝒜]
  constructor
  · intro hT
    rw [mem_faultFree2D_iff (by omega) (by omega)] at hT
    obtain ⟨hTile, _⟩ := hT
    by_cases hex_v : ∃ r0, Tile2D.vert r0 0 ∈ T
    · obtain ⟨r0, hr0_mem⟩ := hex_v
      have hr0_bnd : r0 ≤ m - k := by
        have htop : (r0 + (k - 1), 0) ∈ 𝒠 m ×ˢ 𝒠 k :=
          hTile.2 ▸ 𝒝.mpr ⟨_, hr0_mem, by rw [mem_cells2D_iff]; exact ⟨by omega, by omega, rfl⟩⟩
        rw [𝒡, 𝒜] at htop; omega
      right; refine ⟨r0, by omega, ?_⟩
      -- Every outer row `r ∉ [r0, r0 + k)` must have `horiz r 0 ∈ T`!
      have hout_h : ∀ r < m, (r < r0 ∨ r0 + k ≤ r) → Tile2D.horiz r 0 ∈ T := by
        intro r hr hout
        have h0 : (r, 0) ∈ T.biUnion (cells2D k) :=
          hTile.2.symm ▸ 𝒡.mpr ⟨𝒜.mpr hr, 𝒜.mpr (by omega)⟩
        obtain ⟨u, hu, hpu⟩ := 𝒝.mp h0
        cases u with
        | horiz r1 c1 =>
          rw [mem_cells2D_iff] at hpu; have hr1 : r1 = r := hpu.1.symm; have hc1 : c1 = 0 := by omega
          subst r1; subst c1; exact hu
        | vert r1 c1 =>
          rw [mem_cells2D_iff] at hpu; have hc1 : c1 = 0 := hpu.2.2.symm; subst c1
          have hr1_bnd : r1 + (k - 1) < m := by
            have htop : (r1 + (k - 1), 0) ∈ 𝒠 m ×ˢ 𝒠 k :=
              hTile.2 ▸ 𝒝.mpr ⟨_, hu, by rw [mem_cells2D_iff]; exact ⟨by omega, by omega, rfl⟩⟩
            exact 𝒜.mp (𝒡.mp htop).1
          have hne : (Tile2D.vert r0 0 : Tile2D k) ≠ Tile2D.vert r1 0 := fun h => by injection h; omega
          exact absurd (show (max r0 r1, 0) ∈ cells2D k (.vert r1 0) by rw [mem_cells2D_iff]; omega)
            (𝒣.mp (hTile.1 hr0_mem hu hne) (show (max r0 r1, 0) ∈ cells2D k (.vert r0 0) by rw [mem_cells2D_iff]; omega))
      -- Every `(r0, c)` (`c < k`) must be covered by `vert r0 c` (no `horiz` fits after col 0, and no other row fits):
      have hstrip_v : ∀ c < k, Tile2D.vert r0 c ∈ T := by
        intro c hc
        have h0 : (r0, c) ∈ T.biUnion (cells2D k) :=
          hTile.2.symm ▸ 𝒡.mpr ⟨𝒜.mpr (by omega), 𝒜.mpr hc⟩
        obtain ⟨u, hu, hpu⟩ := 𝒝.mp h0
        cases u with
        | horiz r1 c1 =>
          rw [mem_cells2D_iff] at hpu
          have htop : (r1, c1 + (k - 1)) ∈ 𝒠 m ×ˢ 𝒠 k :=
            hTile.2 ▸ 𝒝.mpr ⟨_, hu, by rw [mem_cells2D_iff]; exact ⟨rfl, by omega, by omega⟩⟩
          rw [𝒡, 𝒜, 𝒜] at htop
          have hc1 : c1 = 0 := by omega
          have hr1 : r1 = r0 := hpu.1.symm
          subst c1; subst r1
          exact absurd (show (r0, 0) ∈ cells2D k (.horiz r0 0) by rw [mem_cells2D_iff]; exact ⟨rfl, le_rfl, by omega⟩)
            (𝒣.mp (hTile.1 hr0_mem hu (by intro h; cases h)) (show (r0, 0) ∈ cells2D k (.vert r0 0) by rw [mem_cells2D_iff]; omega))
        | vert r1 c1 =>
          rw [mem_cells2D_iff] at hpu
          have hc1 : c1 = c := hpu.2.2.symm; subst c1
          by_cases heq : r1 = r0
          · subst r1; exact hu
          · exfalso
            have hr1_bnd : r1 + (k - 1) < m := by
              have htop : (r1 + (k - 1), c) ∈ 𝒠 m ×ˢ 𝒠 k :=
                hTile.2 ▸ 𝒝.mpr ⟨_, hu, by rw [mem_cells2D_iff]; exact ⟨by omega, by omega, rfl⟩⟩
              exact 𝒜.mp (𝒡.mp htop).1
            have hex_s : ∃ s < m, (s < r0 ∨ r0 + k ≤ s) ∧ r1 ≤ s ∧ s < r1 + k := by
              by_cases hlt : r1 < r0; · exact ⟨r1, by omega, Or.inl hlt, le_rfl, by omega⟩
              · exact ⟨r1 + k - 1, by omega, Or.inr (by omega), by omega, by omega⟩
            obtain ⟨s, hsm, hsout, hs1, hs2⟩ := hex_s
            have hhs := hout_h s hsm hsout
            exact 𝒣.mp (hTile.1 hhs hu (by intro h; cases h))
              (show (s, c) ∈ cells2D k (.horiz s 0) by rw [mem_cells2D_iff]; omega)
              (show (s, c) ∈ cells2D k (.vert r1 c) by rw [mem_cells2D_iff]; omega)
      have hsub : VblockM k m r0 ⊆ T := by
        intro u hu
        simp only [VblockM, outerHorizTiles, 𝒥, 𝒝, 𝒢, 𝒞, 𝒜] at hu
        rcases hu with ⟨r, ⟨hr, ho⟩, j, hj, rfl⟩ | ⟨c, hc, rfl⟩
        · have hj0 : j = 0 := by omega
          subst hj0; simpa using hout_h r hr ho
        · exact hstrip_v c hc
      have hVtile := (VblockM_mem_faultFree hk hkm hr0_bnd).1
      rw [mem_faultFree2D_iff (by omega) (by omega)] at hVtile
      ext u
      constructor
      · intro hu; exact hsub hu
      · intro hu
        by_contra hnot
        have hanch : (u.row, u.col) ∈ (VblockM k m r0).biUnion (cells2D k) := by
          rw [hVtile.1.2, ← hTile.2]; exact 𝒝.mpr ⟨u, hu, anchor_mem_cells2D (by omega) u⟩
        obtain ⟨v, hv, hpv⟩ := 𝒝.mp hanch
        have hne : v ≠ u := fun h => hnot (h ▸ hv)
        exact 𝒣.mp (hTile.1 (hsub hv) hu hne) hpv (anchor_mem_cells2D (by omega) u)
    · push Not at hex_v
      left
      have hrow0 : ∀ r < m, Tile2D.horiz r 0 ∈ T := by
        intro r hr
        have h0 : (r, 0) ∈ T.biUnion (cells2D k) :=
          hTile.2.symm ▸ 𝒡.mpr ⟨𝒜.mpr hr, 𝒜.mpr (by omega)⟩
        obtain ⟨u, hu, hpu⟩ := 𝒝.mp h0
        cases u with
        | vert r1 c1 => rw [mem_cells2D_iff] at hpu; have hc1 : c1 = 0 := hpu.2.2.symm; subst c1; exact absurd hu (hex_v r1)
        | horiz r1 c1 => rw [mem_cells2D_iff] at hpu; have hr1 : r1 = r := hpu.1.symm; have hc1 : c1 = 0 := (by omega); rw [hr1, hc1] at hu; exact hu
      have hsub : HallM k m ⊆ T := by
        intro u hu; obtain ⟨r, hr, rfl⟩ := 𝒞.mp hu; exact hrow0 r (𝒜.mp hr)
      have hHtile := (HallM_mem_faultFree hk hkm).1
      rw [mem_faultFree2D_iff (by omega) (by omega)] at hHtile
      ext u
      constructor
      · intro hu
        by_contra hnot
        have hanch : (u.row, u.col) ∈ (HallM k m).biUnion (cells2D k) := by
          rw [hHtile.1.2, ← hTile.2]; exact 𝒝.mpr ⟨u, hu, anchor_mem_cells2D (by omega) u⟩
        obtain ⟨v, hv, hpv⟩ := 𝒝.mp hanch
        have hne : v ≠ u := fun h => hnot (h ▸ hv)
        exact 𝒣.mp (hTile.1 (hsub hv) hu hne) hpv (anchor_mem_cells2D (by omega) u)
      · exact fun hu => hsub hu
  · rintro (rfl | ⟨r0, hr0, rfl⟩)
    · exact (HallM_mem_faultFree hk hkm).1
    · exact (VblockM_mem_faultFree hk hkm (by omega)).1

private lemma slotCol_strictMono {k ℓ : ℕ} (hk : 2 ≤ k) (s : Finset (Fin (k + ℓ - 3))) :
    StrictMono (slotCol k ℓ s) := by
  intro a b hab
  unfold slotCol
  have h1 : ∑ i ∈ 𝒠 a, (if slotIsVert k ℓ s i then 1 else k) <
      ∑ i ∈ 𝒠 (a + 1), (if slotIsVert k ℓ s i then 1 else k) := by
    rw [𝓶]; split_ifs <;> omega
  have h2 : ∑ i ∈ 𝒠 (a + 1), (if slotIsVert k ℓ s i then 1 else k) ≤
      ∑ i ∈ 𝒠 b, (if slotIsVert k ℓ s i then 1 else k) := 𝔝 (𝔌 (by omega))
  omega

private lemma slotCol_end {k ℓ : ℕ} (hk : 2 ≤ k) (hℓ : 2 ≤ ℓ)
    {s : Finset (Fin (k + ℓ - 3))} (hsc : s.card = k - 2) :
    slotCol k ℓ s (k + ℓ - 1) = k * ℓ ∧
    (∀ idx < k + ℓ - 1, slotIsVert k ℓ s idx = false →
      ∃ v h, 1 ≤ v ∧ v ≤ k - 1 ∧ slotCol k ℓ s idx = v + h * k ∧
        h = ((𝒠 idx).filter fun i => slotIsVert k ℓ s i = false).card) := by
  have hlen : k + ℓ - 1 = (k + ℓ - 3) + 2 := by omega
  have hcount_v : ((𝒠 (k + ℓ - 1)).filter fun i => slotIsVert k ℓ s i = true).card = k := by
    have hset : (𝒠 (k + ℓ - 1)).filter (fun i => slotIsVert k ℓ s i = true) =
        insert 0 (insert (k + ℓ - 2) (s.image fun x : Fin (k + ℓ - 3) => x.val + 1)) := by
      ext i
      rw [𝒢, 𝒜]
      simp only [𝒳, 𝒞, slotIsVert]
      constructor
      · rintro ⟨hi, ht⟩
        by_cases h0 : i = 0
        · exact Or.inl h0
        · right
          by_cases hlt : i - 1 < k + ℓ - 3
          · rw [if_neg h0, dif_pos hlt] at ht
            right; exact ⟨⟨i - 1, hlt⟩, of_decide_eq_true ht, by dsimp only; omega⟩
          · left; omega
      · rintro (rfl | rfl | ⟨x, hx, rfl⟩)
        · exact ⟨by omega, by simp⟩
        · refine ⟨by omega, ?_⟩
          rw [if_neg (by omega), dif_neg (by omega)]
        · have hxlt := x.isLt
          refine ⟨by omega, ?_⟩
          rw [if_neg (by omega), dif_pos (by omega)]
          exact decide_eq_true (by convert hx using 1; apply Fin.ext; simp)
    rw [hset, 𝒲, 𝒲, 𝒭 _ (fun a b h => Fin.ext (by omega)), hsc]
    · omega
    · simp only [𝒞]; rintro ⟨x, _, hx⟩; omega
    · simp only [𝒳, 𝒞]; rintro (h | ⟨x, _, hx⟩) <;> omega
  have hsum_split : ∀ m : ℕ, slotCol k ℓ s m =
      ((𝒠 m).filter fun i => slotIsVert k ℓ s i = true).card +
      ((𝒠 m).filter fun i => slotIsVert k ℓ s i = false).card * k := by
    intro m
    unfold slotCol
    rw [← 𝓒 (𝒠 m) (fun i => slotIsVert k ℓ s i = true)]
    have h1 : (∑ i ∈ (𝒠 m).filter (fun i => slotIsVert k ℓ s i = true),
        if slotIsVert k ℓ s i then 1 else k) =
        ((𝒠 m).filter fun i => slotIsVert k ℓ s i = true).card := by
      rw [𝒩 rfl (fun i hi => by rw [if_pos (𝒢.mp hi).2]), 𝒱, smul_eq_mul, mul_one]
    have h2 : (∑ i ∈ (𝒠 m).filter (fun i => ¬ slotIsVert k ℓ s i = true),
        if slotIsVert k ℓ s i then 1 else k) =
        ((𝒠 m).filter fun i => slotIsVert k ℓ s i = false).card * k := by
      have hflt : (𝒠 m).filter (fun i => ¬ slotIsVert k ℓ s i = true) =
          (𝒠 m).filter (fun i => slotIsVert k ℓ s i = false) := by
        ext i; simp only [𝒢]; cases slotIsVert k ℓ s i <;> simp
      rw [hflt, 𝒩 rfl (fun i hi => by rw [if_neg (by rw [(𝒢.mp hi).2]; decide)]), 𝒱, smul_eq_mul]
    rw [h1, h2]
  have htot_h : ((𝒠 (k + ℓ - 1)).filter fun i => slotIsVert k ℓ s i = false).card = ℓ - 1 := by
    have hadd := 𝓍 (s := 𝒠 (k + ℓ - 1))
      (p := fun i => slotIsVert k ℓ s i = true)
    have hflt : (𝒠 (k + ℓ - 1)).filter (fun i => ¬ slotIsVert k ℓ s i = true) =
        (𝒠 (k + ℓ - 1)).filter (fun i => slotIsVert k ℓ s i = false) := by
      ext i; simp only [𝒢]; cases slotIsVert k ℓ s i <;> simp
    rw [hflt, hcount_v, 𝒷] at hadd; omega
  refine ⟨?_, ?_⟩
  · rw [hsum_split, hcount_v, htot_h]
    have : k + (ℓ - 1) * k = k * ℓ := by
      cases ℓ with | zero => omega | succ ℓ' => simp [𝓂]; ring
    exact this
  · intro idx hidx hfalse
    have hidx0 : 0 < idx := by
      by_contra h; have h0 : idx = 0 := by omega
      subst h0; simp [slotIsVert] at hfalse
    have hidx_last : idx < k + ℓ - 2 := by
      by_contra h; have hl : idx = k + ℓ - 2 := by omega
      subst hl; simp only [slotIsVert, show ¬ (k + ℓ - 2 = 0) by omega, ↓reduceIte,
        show ¬ (k + ℓ - 2 - 1 < k + ℓ - 3) by omega, ↓reduceDIte] at hfalse
      cases hfalse
    refine ⟨((𝒠 idx).filter fun i => slotIsVert k ℓ s i = true).card,
            ((𝒠 idx).filter fun i => slotIsVert k ℓ s i = false).card, ?_, ?_, hsum_split idx, rfl⟩
    · exact 𝔱.mpr ⟨0, 𝒢.mpr ⟨𝒜.mpr hidx0, by simp [slotIsVert]⟩⟩
    · have hsub : (𝒠 idx).filter (fun i => slotIsVert k ℓ s i = true) ⊂
          (𝒠 (k + ℓ - 1)).filter (fun i => slotIsVert k ℓ s i = true) := by
        rw [𝔟 (𝔪 _ (𝔌 (by omega)))]
        refine ⟨k + ℓ - 2, 𝒢.mpr ⟨𝒜.mpr (by omega), ?_⟩, ?_⟩
        · simp only [slotIsVert, show ¬ (k + ℓ - 2 = 0) by omega, ↓reduceIte,
            show ¬ (k + ℓ - 2 - 1 < k + ℓ - 3) by omega, ↓reduceDIte]
        · simp only [𝒢, 𝒜]; omega
      have hlt := 𝔈 hsub
      omega

private lemma narrowFFOfData_props {k m ℓ : ℕ} (hk : 2 ≤ k) (hkm : k < m) (hm2k : m < 2 * k) (hℓ : 2 ≤ ℓ)
    (r0 : Fin (m - k + 1)) {s : Finset (Fin (k + ℓ - 3))} (hsc : s.card = k - 2) :
    narrowFFOfData k m ℓ r0 s ∈ faultFree2D k m (k * ℓ) ∧
    ((narrowFFOfData k m ℓ r0 s).filter fun t => t.isVert).card = k := by
  have hEnd := slotCol_end hk hℓ hsc
  have hwid : ∀ idx, slotCol k ℓ s (idx + 1) = slotCol k ℓ s idx + if slotIsVert k ℓ s idx then 1 else k := fun idx => by
    unfold slotCol; rw [𝓶]
  -- Cells covered by slot `idx`:
  have hslot_cells : ∀ idx, ((if slotIsVert k ℓ s idx then ({Tile2D.vert r0.val (slotCol k ℓ s idx)} : Finset (Tile2D k))
      else (𝒠 k).image fun d => Tile2D.horiz (r0.val + d) (slotCol k ℓ s idx)).biUnion (cells2D k)) = 𝔓 r0.val (r0.val + k) ×ˢ 𝔓 (slotCol k ℓ s idx) (slotCol k ℓ s (idx + 1)) := by
    intro idx; rw [hwid idx]
    split_ifs with hv
    · ext ⟨r, c⟩
      simp only [𝓓, mem_cells2D_iff, 𝒡, 𝓀]
      omega
    · ext ⟨r, c⟩
      simp only [𝒝, 𝒞, 𝒜, mem_cells2D_iff, 𝒡, 𝓀]
      constructor
      · rintro ⟨_, ⟨d, hd, rfl⟩, rfl, h1, h2⟩; exact ⟨⟨by omega, by omega⟩, h1, h2⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨_, ⟨r - r0.val, by omega, rfl⟩, by omega, h3, h4⟩
  have htile : IsTiling2D k m (k * ℓ) (narrowFFOfData k m ℓ r0 s) := by
    refine ⟨?_, ?_⟩
    · intro t1 ht1 t2 ht2 hne
      rw [𝓋, narrowFFOfData, 𝒥] at ht1 ht2
      rw [𝒦, 𝒣]
      intro p hp1 hp2
      have h_out_row : ∀ t ∈ outerHorizTiles k m ℓ r0.val, ∀ q ∈ cells2D k t, q.1 < r0.val ∨ r0.val + k ≤ q.1 := by
        intro t ht q hq
        simp only [outerHorizTiles, 𝒝, 𝒢, 𝒞] at ht
        rcases ht with ⟨r, ⟨_, ho⟩, _, _, rfl⟩
        rw [mem_cells2D_iff] at hq; rw [hq.1]; exact ho
      have h_in_row : ∀ t ∈ stripTilesOfSlots k ℓ r0.val s, ∀ q ∈ cells2D k t, r0.val ≤ q.1 ∧ q.1 < r0.val + k := by
        intro t ht q hq
        simp only [stripTilesOfSlots, 𝒝, 𝒜] at ht
        rcases ht with ⟨idx, _, hti⟩
        have hm := (hslot_cells idx) ▸ 𝒝.mpr ⟨t, hti, hq⟩
        exact 𝓀.mp (𝒡.mp hm).1
      rcases ht1 with h1 | h1 <;> rcases ht2 with h2 | h2
      · simp only [outerHorizTiles, 𝒝, 𝒢, 𝒞, 𝒜] at h1 h2
        rcases h1 with ⟨r1, _, j1, _, rfl⟩; rcases h2 with ⟨r2, _, j2, _, rfl⟩
        rw [mem_cells2D_iff] at hp1 hp2
        have hr : r1 = r2 := hp1.1.symm.trans hp2.1
        have hj : j1 = j2 := by
          by_contra hjne
          rcases lt_or_gt_of_ne hjne with hlt | hgt
          · have : j1 * k + k ≤ j2 * k := by
              have : (j1 + 1) * k ≤ j2 * k := 𝓃 k (by omega)
              linarith
            omega
          · have : j2 * k + k ≤ j1 * k := by
              have : (j2 + 1) * k ≤ j1 * k := 𝓃 k (by omega)
              linarith
            omega
        subst hr; subst hj; exact hne rfl
      · have := h_out_row t1 h1 p hp1; have := h_in_row t2 h2 p hp2; omega
      · have := h_in_row t1 h1 p hp1; have := h_out_row t2 h2 p hp2; omega
      · simp only [stripTilesOfSlots, 𝒝, 𝒜] at h1 h2
        rcases h1 with ⟨i1, hi1, ht1'⟩; rcases h2 with ⟨i2, hi2, ht2'⟩
        have hm1 := 𝓀.mp (𝒡.mp ((hslot_cells i1) ▸ 𝒝.mpr ⟨t1, ht1', hp1⟩)).2
        have hm2 := 𝓀.mp (𝒡.mp ((hslot_cells i2) ▸ 𝒝.mpr ⟨t2, ht2', hp2⟩)).2
        have hieq : i1 = i2 := by
          by_contra hine
          rcases lt_or_gt_of_ne hine with hlt | hgt
          · have := (slotCol_strictMono hk s).monotone (show i1 + 1 ≤ i2 by omega); omega
          · have := (slotCol_strictMono hk s).monotone (show i2 + 1 ≤ i1 by omega); omega
        subst hieq
        split_ifs at ht1' ht2' with hv
        · rw [𝒤] at ht1' ht2'; exact hne (ht1'.trans ht2'.symm)
        · obtain ⟨d1, _, rfl⟩ := 𝒞.mp ht1'
          obtain ⟨d2, _, rfl⟩ := 𝒞.mp ht2'
          rw [mem_cells2D_iff] at hp1 hp2
          have hd : d1 = d2 := by omega
          subst hd; exact hne rfl
    · rw [narrowFFOfData, 𝓠]
      ext ⟨r, c⟩
      simp only [𝒥, 𝒡, 𝒜]
      constructor
      · rintro (ho | hi)
        · simp only [outerHorizTiles, 𝒝, 𝒢, 𝒞, 𝒜] at ho
          rcases ho with ⟨t, ⟨r1, ⟨hr1, _⟩, j1, hj1, rfl⟩, hp⟩
          rw [mem_cells2D_iff] at hp
          have : j1 * k + k ≤ k * ℓ := by have hle := 𝓃 k (show j1 + 1 ≤ ℓ by omega); rw [add_mul, one_mul, mul_comm ℓ k] at hle; exact hle
          exact ⟨by omega, by omega⟩
        · rw [stripTilesOfSlots, 𝒵, 𝒝] at hi
          rcases hi with ⟨idx, hidx, hp⟩
          rw [𝒜] at hidx
          rw [hslot_cells idx, 𝒡, 𝓀, 𝓀] at hp
          have hle := (slotCol_strictMono hk s).monotone (show idx + 1 ≤ k + ℓ - 1 by omega)
          rw [hEnd.1] at hle
          exact ⟨by omega, by omega⟩
      · rintro ⟨hr, hc⟩
        by_cases hin : r0.val ≤ r ∧ r < r0.val + k
        · right
          rw [stripTilesOfSlots, 𝒵, 𝒝]
          have hex : ∃ idx, idx < k + ℓ - 1 ∧ c < slotCol k ℓ s (idx + 1) :=
            ⟨k + ℓ - 2, by omega, by rw [show k + ℓ - 2 + 1 = k + ℓ - 1 by omega, hEnd.1]; exact hc⟩
          let idx := 𝓥 hex
          have hspec := 𝓡 hex
          have hlo : slotCol k ℓ s idx ≤ c := by
            cases hidx : idx with
            | zero => simp [slotCol]
            | succ j =>
              by_contra hlt; push Not at hlt
              exact 𝓆 hex (show j < 𝓥 hex by omega) ⟨by omega, hlt⟩
          refine ⟨idx, 𝒜.mpr hspec.1, ?_⟩
          rw [hslot_cells idx, 𝒡, 𝓀, 𝓀]
          exact ⟨hin, hlo, hspec.2⟩
        · left
          refine 𝒝.mpr ⟨.horiz r ((c / k) * k), ?_, ?_⟩
          · refine 𝒝.mpr ⟨r, 𝒢.mpr ⟨𝒜.mpr hr, by omega⟩,
              𝒞.mpr ⟨c / k, 𝒜.mpr (by rw [𝓜 (by omega)]; rw [mul_comm]; exact hc), rfl⟩⟩
          · rw [mem_cells2D_iff]
            have hdm := 𝓴 c k
            have hml := 𝓾 c (show 0 < k by omega)
            exact ⟨rfl, by omega, by omega⟩
  refine ⟨?_, ?_⟩
  · rw [mem_faultFree2D_iff (by omega) (by nlinarith)]
    refine ⟨htile, fun a ha1 ha2 hns => ?_⟩
    -- Outer horizontal tiles force `k ∣ a`:
    have hex_out : ∃ r < m, r < r0.val ∨ r0.val + k ≤ r := by
      by_cases h0 : r0.val = 0; · exact ⟨k, hkm, Or.inr (by omega)⟩
      · exact ⟨0, by omega, Or.inl (by omega)⟩
    obtain ⟨ro, hro1, hro2⟩ := hex_out
    have hkdvd : k ∣ a := by
      have hjlt : a / k < ℓ := by rw [𝓜 (by omega), mul_comm]; exact ha2
      have hmem : Tile2D.horiz ro ((a / k) * k) ∈ narrowFFOfData k m ℓ r0 s := 𝒯 _ (𝒝.mpr ⟨ro, 𝒢.mpr ⟨𝒜.mpr hro1, hro2⟩,
          𝒞.mpr ⟨a / k, 𝒜.mpr hjlt, rfl⟩⟩)
      have hstr := noStraddle_iff_horiz.mp hns ro ((a / k) * k) hmem
      have hdm := 𝓴 a k
      have hml := 𝓾 a (show 0 < k by omega)
      have hmod0 : a % k = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero hmod0
    obtain ⟨j, rfl⟩ := hkdvd
    have hj_rng : 1 ≤ j ∧ j < ℓ := by
      have : 1 ≤ j := by
        rcases j with _ | j
        · simp at ha1
        · omega
      have : j < ℓ := by nlinarith
      exact ⟨‹_›, ‹_›⟩
    -- Find the `(j - 1)`-th false slot `idx < k + ℓ - 1`; it straddles `k * j`!
    have hex_f : ∃ idx < k + ℓ - 1, slotIsVert k ℓ s idx = false ∧
        ((𝒠 idx).filter fun i => slotIsVert k ℓ s i = false).card = j - 1 := by
      -- Walk `Finset.range (k + ℓ - 1)` until the false-count hits `j`:
      have htot_f : ((𝒠 (k + ℓ - 1)).filter fun i => slotIsVert k ℓ s i = false).card = ℓ - 1 := by
        have hsum_v : slotCol k ℓ s (k + ℓ - 1) =
            ((𝒠 (k + ℓ - 1)).filter fun i => slotIsVert k ℓ s i = true).card +
            ((𝒠 (k + ℓ - 1)).filter fun i => slotIsVert k ℓ s i = false).card * k := by
          unfold slotCol
          rw [← 𝓒 (𝒠 (k + ℓ - 1)) (fun i => slotIsVert k ℓ s i = true)]
          have h1 : (∑ i ∈ (𝒠 (k + ℓ - 1)).filter (fun i => slotIsVert k ℓ s i = true),
              if slotIsVert k ℓ s i then 1 else k) =
              ((𝒠 (k + ℓ - 1)).filter fun i => slotIsVert k ℓ s i = true).card := by
            rw [𝒩 rfl (fun i hi => by rw [if_pos (𝒢.mp hi).2]), 𝒱, smul_eq_mul, mul_one]
          have hflt : (𝒠 (k + ℓ - 1)).filter (fun i => ¬ slotIsVert k ℓ s i = true) =
              (𝒠 (k + ℓ - 1)).filter (fun i => slotIsVert k ℓ s i = false) := by
            ext i; simp only [𝒢]; cases slotIsVert k ℓ s i <;> simp
          rw [h1, hflt, 𝒩 rfl (fun i hi => by rw [if_neg (by rw [(𝒢.mp hi).2]; decide)]), 𝒱, smul_eq_mul]
        have hadd := 𝓍 (s := 𝒠 (k + ℓ - 1))
          (p := fun i => slotIsVert k ℓ s i = true)
        have hflt : (𝒠 (k + ℓ - 1)).filter (fun i => ¬ slotIsVert k ℓ s i = true) =
            (𝒠 (k + ℓ - 1)).filter (fun i => slotIsVert k ℓ s i = false) := by
          ext i; simp only [𝒢]; cases slotIsVert k ℓ s i <;> simp
        rw [hflt, 𝒷] at hadd
        rw [hEnd.1] at hsum_v
        have hmul : ((𝒠 (k + ℓ - 1)).filter fun i => slotIsVert k ℓ s i = false).card * (k - 1) = (ℓ - 1) * (k - 1) := by
          zify [show 1 ≤ k by omega, show 1 ≤ ℓ by omega, show 1 ≤ k + ℓ by omega] at hsum_v hadd ⊢
          linarith
        exact 𝓮 (by omega) hmul
      have hex_ge : ∃ m, m ≤ k + ℓ - 1 ∧ j ≤ ((𝒠 m).filter fun i => slotIsVert k ℓ s i = false).card :=
        ⟨k + ℓ - 1, le_rfl, by omega⟩
      set m0 := 𝓥 hex_ge with hm0_def
      have hm0 : m0 ≤ k + ℓ - 1 ∧ j ≤ ((𝒠 m0).filter fun i => slotIsVert k ℓ s i = false).card := 𝓡 hex_ge
      have hm0_pos : 1 ≤ m0 := by
        by_contra h0
        have hm00 : m0 = 0 := by omega
        rw [hm00] at hm0; simp at hm0; omega
      have hprev : ((𝒠 (m0 - 1)).filter fun i => slotIsVert k ℓ s i = false).card < j := by
        by_contra hge; push Not at hge
        exact 𝓆 hex_ge (show m0 - 1 < 𝓥 hex_ge by omega) ⟨by omega, hge⟩
      have hstep : ((𝒠 m0).filter fun i => slotIsVert k ℓ s i = false).card =
          ((𝒠 (m0 - 1)).filter fun i => slotIsVert k ℓ s i = false).card +
          if slotIsVert k ℓ s (m0 - 1) = false then 1 else 0 := by
        have hm0_eq : m0 = (m0 - 1) + 1 := by omega
        conv_lhs => rw [hm0_eq]
        rw [𝔢, 𝔫]
        split_ifs
        · rw [𝒲 (by simp [𝒢, 𝒜])]
        · rfl
      have hfls : slotIsVert k ℓ s (m0 - 1) = false := by
        by_contra hne; rw [if_neg hne, add_zero] at hstep; omega
      rw [if_pos hfls] at hstep
      exact ⟨m0 - 1, by omega, hfls, by omega⟩
    obtain ⟨idx, hidx, hfls, hcnt⟩ := hex_f
    obtain ⟨v, h, hv1, hv2, hcol, hheq⟩ := hEnd.2 idx hidx hfls
    have hhj : h = j - 1 := hheq.trans hcnt
    have hmem : Tile2D.horiz r0.val (slotCol k ℓ s idx) ∈ narrowFFOfData k m ℓ r0 s := 𝒪 _ (𝒝.mpr ⟨idx, 𝒜.mpr hidx, by
        rw [if_neg (by rw [hfls]; decide)]
        exact 𝒞.mpr ⟨0, 𝒜.mpr (by omega), by simp⟩⟩)
    have hstr := noStraddle_iff_horiz.mp hns r0.val (slotCol k ℓ s idx) hmem
    rw [hcol, hhj] at hstr
    have hmul : (j - 1) * k + k = k * j := by
      cases j with | zero => omega | succ j' => simp [𝓂]; ring
    omega
  · -- Count vertical tiles: exact bijection with `{idx < k + ℓ - 1 | slotIsVert idx = true}` (card = `k`)!
    have hflt : (narrowFFOfData k m ℓ r0 s).filter (fun t => t.isVert) =
        ((𝒠 (k + ℓ - 1)).filter fun i => slotIsVert k ℓ s i = true).image
          fun i => Tile2D.vert r0.val (slotCol k ℓ s i) := by
      ext t
      simp only [narrowFFOfData, outerHorizTiles, stripTilesOfSlots, 𝒢, 𝒥, 𝒝, 𝒞, 𝒜]
      constructor
      · rintro ⟨(⟨r1, _, _, _, rfl⟩ | ⟨idx, hidx, hti⟩), hv⟩
        · simp [Tile2D.isVert] at hv
        · split_ifs at hti with hvi
          · rw [𝒤] at hti; exact ⟨idx, ⟨hidx, hvi⟩, hti.symm⟩
          · obtain ⟨d, _, rfl⟩ := 𝒞.mp hti; simp [Tile2D.isVert] at hv
      · rintro ⟨idx, ⟨hidx, hvi⟩, rfl⟩
        exact ⟨Or.inr ⟨idx, hidx, by rw [if_pos hvi]; exact 𝒻 _⟩, rfl⟩
    rw [hflt, 𝒭 _ (fun a b h => (slotCol_strictMono hk s).injective (by injection h))]
    -- Reuse the count from `slotCol_end`:
    have hset : (𝒠 (k + ℓ - 1)).filter (fun i => slotIsVert k ℓ s i = true) =
        insert 0 (insert (k + ℓ - 2) (s.image fun x : Fin (k + ℓ - 3) => x.val + 1)) := by
      ext i
      rw [𝒢, 𝒜]
      simp only [𝒳, 𝒞, slotIsVert]
      constructor
      · rintro ⟨hi, ht⟩
        by_cases h0 : i = 0; · exact Or.inl h0
        · right; by_cases hlt : i - 1 < k + ℓ - 3
          · rw [if_neg h0, dif_pos hlt] at ht; right; exact ⟨⟨i - 1, hlt⟩, of_decide_eq_true ht, by dsimp only; omega⟩
          · left; omega
      · rintro (rfl | rfl | ⟨x, hx, rfl⟩)
        · exact ⟨by omega, by simp⟩
        · exact ⟨by omega, by rw [if_neg (by omega), dif_neg (by omega)]⟩
        · have hxlt := x.isLt
          exact ⟨by omega, by rw [if_neg (by omega), dif_pos (by omega)]; exact decide_eq_true (by convert hx using 1; apply Fin.ext; simp)⟩
    rw [hset, 𝒲, 𝒲, 𝒭 _ (fun a b h => Fin.ext (by omega)), hsc]
    · omega
    · simp only [𝒞]; rintro ⟨x, _, hx⟩; omega
    · simp only [𝒳, 𝒞]; rintro (h | ⟨x, _, hx⟩) <;> omega

private lemma narrowFFOfData_bij {k m ℓ : ℕ} (hk : 2 ≤ k) (hkm : k < m) (hm2k : m < 2 * k) (hℓ : 2 ≤ ℓ) :
    faultFree2D k m (k * ℓ) =
      ((𝒿 : Finset (Fin (m - k + 1))) ×ˢ
        𝓐 (k - 2) (𝒿 : Finset (Fin (k + ℓ - 3)))).image
          (fun p => narrowFFOfData k m ℓ p.1 p.2) ∧
    Set.InjOn (fun p : Fin (m - k + 1) × Finset (Fin (k + ℓ - 3)) => narrowFFOfData k m ℓ p.1 p.2)
      (((𝒿 : Finset (Fin (m - k + 1))) ×ˢ
        𝓐 (k - 2) (𝒿 : Finset (Fin (k + ℓ - 3)))) : Set _) := by
  have hinj : Set.InjOn (fun p : Fin (m - k + 1) × Finset (Fin (k + ℓ - 3)) => narrowFFOfData k m ℓ p.1 p.2)
      (((𝒿 : Finset (Fin (m - k + 1))) ×ˢ
        𝓐 (k - 2) (𝒿 : Finset (Fin (k + ℓ - 3)))) : Set _) := by
    rintro ⟨r1, s1⟩ h1 ⟨r2, s2⟩ h2 heq
    dsimp only at heq
    -- Recover `r1 = r2` from `vert r1 0 ∈ narrowFFOfData ...`:
    have hv1 : Tile2D.vert r1.val 0 ∈ narrowFFOfData k m ℓ r2 s2 := by
      rw [← heq]
      exact 𝒪 _ (𝒝.mpr ⟨0, 𝒜.mpr (by omega), by simp [slotIsVert, slotCol]⟩)
    have hr12 : r1 = r2 := by
      simp only [narrowFFOfData, outerHorizTiles, stripTilesOfSlots, 𝒥, 𝒝, 𝒞, 𝒜] at hv1
      rcases hv1 with ⟨_, _, _, _, h⟩ | ⟨idx, _, hti⟩
      · cases h
      · split_ifs at hti
        · rw [𝒤] at hti; injection hti with hre _
          exact Fin.ext hre
        · obtain ⟨_, _, h⟩ := 𝒞.mp hti; cases h
    subst hr12
    -- Recover `slotIsVert s1 idx = slotIsVert s2 idx` for all `idx < k + ℓ - 1` by strong induction on `idx`!
    have hslot_eq : ∀ idx < k + ℓ - 1, slotIsVert k ℓ s1 idx = slotIsVert k ℓ s2 idx ∧ slotCol k ℓ s1 idx = slotCol k ℓ s2 idx := by
      intro idx
      induction idx using 𝓙 with
      | h idx ih =>
        intro hidx
        have hcol : slotCol k ℓ s1 idx = slotCol k ℓ s2 idx := by
          unfold slotCol
          exact 𝒩 rfl fun i hi => by
            rw [𝒜] at hi; rw [(ih i hi (by omega)).1]
        refine ⟨?_, hcol⟩
        have hv_iff : ∀ (s : Finset (Fin (k + ℓ - 3))), idx < k + ℓ - 1 →
            (Tile2D.vert r1.val (slotCol k ℓ s idx) ∈ narrowFFOfData k m ℓ r1 s ↔ slotIsVert k ℓ s idx = true) := by
          intro s hi
          constructor
          · intro hmem
            simp only [narrowFFOfData, outerHorizTiles, stripTilesOfSlots, 𝒥, 𝒝, 𝒞, 𝒜] at hmem
            rcases hmem with ⟨_, _, _, _, h⟩ | ⟨j, _, htj⟩
            · cases h
            · split_ifs at htj with hvj
              · rw [𝒤] at htj
                injection htj with _ hce
                have hje : j = idx := (slotCol_strictMono hk s).injective hce.symm
                subst hje; exact hvj
              · obtain ⟨_, _, h⟩ := 𝒞.mp htj; cases h
          · intro hvt
            exact 𝒪 _ (𝒝.mpr ⟨idx, 𝒜.mpr hi, by rw [if_pos hvt]; exact 𝒻 _⟩)
        have h1' := hv_iff s1 hidx
        have h2' := hv_iff s2 hidx
        rw [hcol, heq] at h1'
        cases hb1 : slotIsVert k ℓ s1 idx <;> cases hb2 : slotIsVert k ℓ s2 idx <;> simp_all
    have hs12 : s1 = s2 := by
      ext x
      have hx := (hslot_eq (x.val + 1) (by omega)).1
      simp only [slotIsVert, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, 𝓇, x.isLt, ↓reduceDIte, decide_eq_decide] at hx
      exact hx
    subst hs12; rfl
  refine ⟨?_, hinj⟩
  ext T
  simp only [𝒞, 𝒡, 𝓢, true_and, 𝓲, 𝔞]
  constructor
  · intro hT
    have hkn : k < k * ℓ := by nlinarith
    obtain ⟨r0, hr0_bnd, hr0_v0, hall_v, _, houter⟩ := lemma24_structure hk hkm hm2k hkn hT
    rw [mem_faultFree2D_iff (by omega) (by nlinarith)] at hT
    obtain ⟨hTile, hnoF⟩ := hT
    have hdiv : (k * ℓ) / k = ℓ := 𝒬 ℓ (by omega)
    have hout_sub : outerHorizTiles k m ℓ r0 ⊆ T := by
      intro t ht
      simp only [outerHorizTiles, 𝒝, 𝒢, 𝒞, 𝒜] at ht
      rcases ht with ⟨r, ⟨hr, ho⟩, j, hj, rfl⟩
      exact houter r hr ho j (by omega)
    let S := T \ outerHorizTiles k m ℓ r0
    have hS_disj : (S : Set (Tile2D k)).PairwiseDisjoint (cells2D k) := hTile.1.subset (𝔯.mpr 𝓹)
    have hS_cov : S.biUnion (cells2D k) = (𝒠 k).image (· + r0) ×ˢ 𝒠 (k * ℓ) := by
      ext ⟨r, c⟩
      simp only [S, 𝒝, 𝒴, 𝒡, 𝒞, 𝒜]
      constructor
      · rintro ⟨t, ⟨htT, htno⟩, hp⟩
        have hbox : (r, c) ∈ 𝒠 m ×ˢ 𝒠 (k * ℓ) := hTile.2 ▸ 𝒝.mpr ⟨t, htT, hp⟩
        rw [𝒡, 𝒜, 𝒜] at hbox
        refine ⟨⟨r - r0, ?_, ?_⟩, hbox.2⟩
        · by_contra hge
          have hout : r < r0 ∨ r0 + k ≤ r := by omega
          have hjlt : c / k < ℓ := by rw [𝓜 (by omega), mul_comm]; exact hbox.2
          have hmem_o : Tile2D.horiz r ((c / k) * k) ∈ outerHorizTiles k m ℓ r0 :=
            𝒝.mpr ⟨r, 𝒢.mpr ⟨𝒜.mpr hbox.1, hout⟩,
              𝒞.mpr ⟨c / k, 𝒜.mpr hjlt, rfl⟩⟩
          have hne : t ≠ Tile2D.horiz r ((c / k) * k) := fun h => htno (h ▸ hmem_o)
          have hpc : (r, c) ∈ cells2D k (.horiz r ((c / k) * k)) := by
            rw [mem_cells2D_iff]
            have hdm := 𝓴 c k; have hml := 𝓾 c (show 0 < k by omega)
            exact ⟨rfl, by omega, by omega⟩
          exact 𝒣.mp (hTile.1 htT (hout_sub hmem_o) hne) hp hpc
        · by_contra hne
          have hlt : r < r0 := by omega
          have hjlt : c / k < ℓ := by rw [𝓜 (by omega), mul_comm]; exact hbox.2
          have hmem_o : Tile2D.horiz r ((c / k) * k) ∈ outerHorizTiles k m ℓ r0 :=
            𝒝.mpr ⟨r, 𝒢.mpr ⟨𝒜.mpr hbox.1, Or.inl hlt⟩,
              𝒞.mpr ⟨c / k, 𝒜.mpr hjlt, rfl⟩⟩
          have hne' : t ≠ Tile2D.horiz r ((c / k) * k) := fun h => htno (h ▸ hmem_o)
          have hpc : (r, c) ∈ cells2D k (.horiz r ((c / k) * k)) := by
            rw [mem_cells2D_iff]
            have hdm := 𝓴 c k; have hml := 𝓾 c (show 0 < k by omega)
            exact ⟨rfl, by omega, by omega⟩
          exact 𝒣.mp (hTile.1 htT (hout_sub hmem_o) hne') hp hpc
      · rintro ⟨⟨d, hd, rfl⟩, hc⟩
        have hbox : (d + r0, c) ∈ T.biUnion (cells2D k) :=
          hTile.2.symm ▸ 𝒡.mpr ⟨𝒜.mpr (by omega), 𝒜.mpr hc⟩
        obtain ⟨t, htT, hp⟩ := 𝒝.mp hbox
        refine ⟨t, ⟨htT, fun hto => ?_⟩, hp⟩
        simp only [outerHorizTiles, 𝒝, 𝒢, 𝒞] at hto
        rcases hto with ⟨r1, ⟨_, ho⟩, _, _, rfl⟩
        rw [mem_cells2D_iff] at hp; omega
    obtain ⟨L, hLsum, hSeq⟩ := strip_decomp_exists hk hS_disj hS_cov
    -- Helper: prefix width `w_pref j` of `L`:
    let wpref : ℕ → ℕ := fun j => ((L.take j).map fun b => if b then 1 else k).sum
    have hno_div_fault : ∀ j, 1 ≤ j → j < L.length → ¬ (k ∣ wpref j) := by
      intro j hj1 hjlt hdvd
      have hpos : 1 ≤ wpref j := by
        cases L with
        | nil => simp at hjlt
        | cons b tl =>
          dsimp only [wpref]
          rw [show j = (j - 1) + 1 by omega, 𝓅, 𝓗, 𝓖]
          cases b
          · simp; omega
          · simp
      have hlt_n : wpref j < k * ℓ := by
        have hspl : wpref j + ((L.drop j).map fun b => if b then 1 else k).sum = k * ℓ := by
          dsimp only [wpref]; rw [← 𝓦, ← 𝓧, 𝔹]; exact hLsum
        have hrem_pos : 1 ≤ ((L.drop j).map fun b => if b then 1 else k).sum := by
          have hne : L.drop j ≠ [] := by simp; omega
          cases hdj : L.drop j with
          | nil => exact absurd hdj hne
          | cons b tl =>
            rw [𝓗, 𝓖]
            cases b
            · simp; omega
            · simp
        omega
      apply hnoF (wpref j) hpos hlt_n
      rw [noStraddle_iff_horiz]
      intro r c hmem
      by_cases hmo : Tile2D.horiz r c ∈ outerHorizTiles k m ℓ r0
      · simp only [outerHorizTiles, 𝒝, 𝒞] at hmo
        rcases hmo with ⟨_, _, q, _, heq⟩; injection heq with _ hcq; subst hcq
        obtain ⟨d, hd⟩ := hdvd
        by_cases hqd : q < d
        · left; have : (q + 1) * k ≤ k * d := by rw [mul_comm k d]; exact 𝓃 k (by omega)
          nlinarith
        · right; have : k * d ≤ q * k := by rw [mul_comm k d]; exact 𝓃 k (by omega)
          nlinarith
      · have hms : Tile2D.horiz r c ∈ S := 𝒴.mpr ⟨hmem, hmo⟩
        rw [hSeq, 𝒝] at hms
        obtain ⟨idx, hidx, hti⟩ := hms
        rw [𝓉, 𝓚] at hidx
        split_ifs at hti with hv
        · rw [𝒤] at hti; cases hti
        · obtain ⟨d, _, heq⟩ := 𝒞.mp hti
          injection heq with _ hceq; subst hceq
          have hstep_w : ∀ a b, a ≤ b → wpref a ≤ wpref b := by
            intro a b hab
            dsimp only [wpref]
            have : L.take b = L.take a ++ (L.drop a).take (b - a) := by
              rw [← 𝔺, 𝒰 hab]
            rw [this, 𝓧, 𝓦]; omega
          have hstep1 : wpref (idx + 1) = wpref idx + k := by
            dsimp only [wpref]
            rw [𝓛, 𝓄 hidx, 𝓘, 𝓧, 𝓦]
            simp only [𝕀, 𝔾]
            have hgf : L[idx] = false := by
              have := 𝓸 L false hidx
              cases hli : L[idx]
              · rfl
              · rw [hli] at this; exact absurd this hv
            rw [hgf]; simp
          by_cases hlt : idx < j
          · left; change wpref idx + k ≤ wpref j; have := hstep_w (idx + 1) j (by omega); omega
          · right; exact hstep_w j idx (by omega)
    -- Count `true`s in `L`: let `v := L.count true` and `h := L.count false`!
    have hL_vh : L.count true + L.count false * k = k * ℓ ∧ L.count true + L.count false = L.length := by
      have hgen : ∀ M : List Bool, (M.map fun b => if b then 1 else k).sum = M.count true + M.count false * k ∧
          M.count true + M.count false = M.length := by
        intro M; induction M with
        | nil => simp
        | cons b tl ih => cases b <;> constructor <;> (simp [add_mul]; linarith [ih.1, ih.2])
      have := hgen L; exact ⟨this.1.symm.trans hLsum, this.2⟩
    -- `L` must have `L.getD 0 false = true` (because `vert r0 0 ∈ S`)!
    have hL0 : 0 < L.length ∧ L.getD 0 false = true := by
      have hv0S : Tile2D.vert r0 0 ∈ S := 𝒴.mpr ⟨hr0_v0, fun ho => by
        simp only [outerHorizTiles, 𝒝, 𝒞] at ho
        rcases ho with ⟨_, _, _, _, h⟩; cases h⟩
      rw [hSeq, 𝒝] at hv0S
      obtain ⟨idx, hidx, hti⟩ := hv0S
      rw [𝓉, 𝓚] at hidx
      split_ifs at hti with hvi
      · rw [𝒤] at hti
        injection hti with _ hc0
        have hidx0 : idx = 0 := by
          cases idx with
          | zero => rfl
          | succ j =>
            cases L with
            | nil => simp at hidx
            | cons b tl =>
              simp only [𝓅, 𝓗, 𝓖] at hc0
              cases b <;> simp at hc0 <;> omega
        subst hidx0; exact ⟨hidx, hvi⟩
      · obtain ⟨_, _, h⟩ := 𝒞.mp hti; cases h
    -- Prove `L.count true = k`: if `L.count true > k` (so `≥ 2k` since `k ∣ L.count true`), find prefix with `k` trues -> fault!
    have hv_eq_k : L.count true = k := by
      have hkdvd_v : k ∣ L.count true := by
        have : L.count true = k * (ℓ - L.count false) := by
          rw [𝔀, mul_comm k (L.count false)]
          exact Nat.eq_sub_of_add_eq hL_vh.1
        exact ⟨ℓ - L.count false, this⟩
      have hv_pos : 1 ≤ L.count true := by
        cases L with
        | nil => simp at hL0
        | cons b tl =>
          simp only [𝓩] at hL0; rw [hL0.2]; simp
      have hv_ge : k ≤ L.count true := 𝓿 (by omega) hkdvd_v
      by_contra hne
      have hv_gt : k < L.count true := by omega
      have hex_j : ∃ j, j ≤ L.length ∧ k ≤ (L.take j).count true := ⟨L.length, le_rfl, by simp [hv_ge]⟩
      set j0 := 𝓥 hex_j with hj0_def
      have hj0 : j0 ≤ L.length ∧ k ≤ (L.take j0).count true := 𝓡 hex_j
      have hj0_pos : 1 ≤ j0 := by
        by_contra h0
        have hj00 : j0 = 0 := by omega
        rw [hj00] at hj0; simp at hj0; omega
      have hj0_lt : j0 < L.length := by
        by_contra hge
        have hjeq : j0 = L.length := by omega
        have hprev : (L.take (L.length - 1)).count true < k := by
          by_contra hge'; push Not at hge'
          exact 𝓆 hex_j (show L.length - 1 < 𝓥 hex_j by omega) ⟨by omega, hge'⟩
        have hstep : L.count true ≤ (L.take (L.length - 1)).count true + 1 := by
          have : L = L.take (L.length - 1) ++ [L[L.length - 1]'(by omega)] := by
            have := 𝓛 (l := L) (i := L.length - 1)
            rw [show L.length - 1 + 1 = L.length by omega, 𝔏, 𝓄 (by omega), 𝓘] at this
            exact this
          conv_lhs => rw [this]
          rw [𝔎]; cases L[L.length - 1]'(by omega) <;> simp
        omega
      have hcnt_eq : (L.take j0).count true = k := by
        have hprev : (L.take (j0 - 1)).count true < k := by
          by_contra hge; push Not at hge
          exact 𝓆 hex_j (show j0 - 1 < 𝓥 hex_j by omega) ⟨by omega, hge⟩
        have hstep : (L.take j0).count true ≤ (L.take (j0 - 1)).count true + 1 := by
          have : L.take j0 = L.take (j0 - 1) ++ [L[j0 - 1]'(by omega)] := by
            have := 𝓛 (l := L) (i := j0 - 1)
            rw [show j0 - 1 + 1 = j0 by omega, 𝓄 (by omega), 𝓘] at this
            exact this
          rw [this, 𝔎]; cases L[j0 - 1]'(by omega) <;> simp
        omega
      have hkdvd_w : k ∣ wpref j0 := by
        have hgen : ∀ M : List Bool, (M.map fun b => if b then 1 else k).sum = M.count true + M.count false * k := by
          intro M; induction M with | nil => simp | cons b tl ih => cases b <;> (simp [ih, add_mul]; try ring)
        dsimp only [wpref]; rw [hgen, hcnt_eq]
        exact ⟨1 + (L.take j0).count false, by ring⟩
      exact hno_div_fault j0 hj0_pos hj0_lt hkdvd_w
    have hL_len : L.length = k + ℓ - 1 := by
      have hmul : (L.count false + 1) * k = ℓ * k := by linarith [hL_vh.1, hv_eq_k]
      have hf_eq : L.count false + 1 = ℓ := 𝓮 (by omega) hmul
      omega
    -- Also `L.getD (k + ℓ - 2) false = true` (else `wpref (k + ℓ - 2) = k * (ℓ - 1)` is a fault!):
    have hL_last : L.getD (k + ℓ - 2) false = true := by
      by_contra hne
      have hlast_f : L[k + ℓ - 2]'(by omega) = false := by
        have := 𝓸 L false (show k + ℓ - 2 < L.length by omega)
        cases h : L[k + ℓ - 2]'(by omega)
        · rfl
        · rw [h] at this; exact absurd this hne
      have hspl : wpref (k + ℓ - 2) + k = k * ℓ := by
        have h1 : L = L.take (k + ℓ - 2) ++ [L[k + ℓ - 2]'(by omega)] := by
          have := 𝓛 (l := L) (i := k + ℓ - 2)
          rw [show k + ℓ - 2 + 1 = L.length by omega, 𝔏, 𝓄 (by omega), 𝓘] at this
          exact this
        have h2 := hLsum
        conv_lhs at h2 => rw [h1]
        rw [𝓧, 𝓦, hlast_f] at h2
        simpa [wpref] using h2
      have hkdvd_w : k ∣ wpref (k + ℓ - 2) := ⟨ℓ - 1, by
        have : k * (ℓ - 1) + k = k * ℓ := by cases ℓ with | zero => omega | succ ℓ' => simp [𝓂]
        omega⟩
      exact hno_div_fault (k + ℓ - 2) (by omega) (by omega) hkdvd_w
    -- Build `s : Finset (Fin (k + ℓ - 3))` from the middle entries of `L`!
    let s : Finset (Fin (k + ℓ - 3)) := 𝒿.filter fun x => L.getD (x.val + 1) false = true
    have hslot_L : ∀ idx < k + ℓ - 1, slotIsVert k ℓ s idx = L.getD idx false := by
      intro idx hidx
      unfold slotIsVert
      by_cases h0 : idx = 0
      · subst h0; rw [if_pos rfl, hL0.2]
      · rw [if_neg h0]
        by_cases hlt : idx - 1 < k + ℓ - 3
        · rw [dif_pos hlt]; dsimp only [s]
          simp only [𝒢, 𝓢, true_and, 𝒧 (show 1 ≤ idx by omega)]
          cases L.getD idx false <;> rfl
        · rw [dif_neg hlt]
          have hidx_eq : idx = k + ℓ - 2 := by omega
          rw [hidx_eq]; exact hL_last.symm
    have hsc : s.card = k - 2 := by
      have hcnt : ((𝒠 (k + ℓ - 1)).filter fun idx => L.getD idx false = true).card = k := by
        have hgen : ∀ M : List Bool, ((𝒠 M.length).filter fun idx => M.getD idx false = true).card = M.count true := by
          intro M; induction M with
          | nil => simp
          | cons b tl ih =>
            rw [𝕂]
            have hbi : (𝒠 (tl.length + 1)).filter (fun idx => (b :: tl).getD idx false = true) =
                (if b = true then {0} else ∅) ∪
                ((𝒠 tl.length).filter fun idx => tl.getD idx false = true).image (· + 1) := by
              ext i; simp only [𝒢, 𝒜, 𝒥, 𝒞]
              cases i with
              | zero => cases b <;> simp
              | succ j => cases b <;> simp
            rw [hbi, 𝓼, 𝒭 _ (fun a b h => by omega), ih]
            · cases b <;> simp; omega
            · cases b <;> simp [𝒣]
        rw [← hL_len, hgen L, hv_eq_k]
      have hset : (𝒠 (k + ℓ - 1)).filter (fun idx => L.getD idx false = true) =
          insert 0 (insert (k + ℓ - 2) (s.image fun x : Fin (k + ℓ - 3) => x.val + 1)) := by
        ext i; simp only [𝒢, 𝒜, 𝒳, 𝒞, s, 𝓢, true_and]
        constructor
        · rintro ⟨hi, ht⟩
          by_cases h0 : i = 0; · exact Or.inl h0
          · right; by_cases hlt : i - 1 < k + ℓ - 3
            · right; exact ⟨⟨i - 1, hlt⟩, by dsimp only; rwa [𝒧 (by omega)], by dsimp only; omega⟩
            · left; omega
        · rintro (rfl | rfl | ⟨x, hx, rfl⟩)
          · exact ⟨by omega, hL0.2⟩
          · exact ⟨by omega, hL_last⟩
          · have := x.isLt; exact ⟨by omega, hx⟩
      rw [hset, 𝒲, 𝒲, 𝒭 _ (fun a b h => Fin.ext (by omega))] at hcnt
      · omega
      · simp only [𝒞]; rintro ⟨x, _, hx⟩; have := x.isLt; omega
      · simp only [𝒳, 𝒞]; rintro (h | ⟨x, _, hx⟩) <;> [omega; (have := x.isLt; omega)]
    refine ⟨(⟨r0, by omega⟩, s), hsc, ?_⟩
    have hS_eq : S = stripTilesOfSlots k ℓ r0 s := by
      rw [hSeq, stripTilesOfSlots, hL_len]
      have htr : (𝔖 (k + ℓ - 1)).toFinset = 𝒠 (k + ℓ - 1) := by
        ext i; simp
      rw [htr]
      refine 𝒸 rfl fun idx hidx => ?_
      rw [𝒜] at hidx
      have hcol : ((L.take idx).map fun b => if b then 1 else k).sum = slotCol k ℓ s idx := by
        unfold slotCol
        have hgen : ∀ (M : List Bool) (j : ℕ), j ≤ M.length →
            ((M.take j).map fun b => if b then 1 else k).sum =
              ∑ i ∈ 𝒠 j, if M.getD i false then 1 else k := by
          intro M j hj
          induction j with
          | zero => simp
          | succ j ih =>
            rw [𝓛, 𝓄 (by omega), 𝓘, 𝓧, 𝓦, ih (by omega), 𝓶, 𝓸 M false (by omega)]
            simp
        rw [hgen L idx (by omega)]
        exact 𝒩 rfl fun i hi => by rw [𝒜] at hi; rw [hslot_L i (by omega)]
      rw [hcol, hslot_L idx hidx]
    unfold narrowFFOfData; dsimp only
    rw [← hS_eq, 𝔘 hout_sub]
  · rintro ⟨⟨r0, s⟩, hsc, rfl⟩
    exact (narrowFFOfData_props hk hkm hm2k hℓ r0 hsc).1

private lemma prop25_narrow_ff {k m n : ℕ} (hk : 2 ≤ k) (hkm : k < m) (hm2k : m < 2 * k) :
    a2D k m n = (if n = k then m - k + 2
      else if k ∣ n ∧ 2 ≤ n / k then (m - k + 1) * (k + n / k - 3).choose (k - 2)
      else 0) ∧
    (∑ r ∈ 𝒠 (m * n + 1), (a2D_vert k m n r : ℚ) • (𝒨 : Polynomial ℚ) ^ r) =
      (if n = k then 1 + ((m - k + 1 : ℕ) : ℚ) • (𝒨 : Polynomial ℚ) ^ k
       else if k ∣ n ∧ 2 ≤ n / k then
         (((m - k + 1) * (k + n / k - 3).choose (k - 2) : ℕ) : ℚ) • (𝒨 : Polynomial ℚ) ^ k
       else 0) := by
  have hsum_poly : ∀ (S : Finset (Finset (Tile2D k))),
      (∀ T ∈ S, (T.filter fun t => t.isVert).card ≤ m * n) →
      (∑ r ∈ 𝒠 (m * n + 1),
        (((S.filter fun T => (T.filter fun t => t.isVert).card = r).card : ℕ) : ℚ) • (𝒨 : Polynomial ℚ) ^ r) =
      ∑ T ∈ S, (𝒨 : Polynomial ℚ) ^ (T.filter fun t => t.isVert).card := by
    intro S hle
    symm
    have hpart : (∑ T ∈ S, (𝒨 : Polynomial ℚ) ^ (T.filter fun t => t.isVert).card) =
        ∑ r ∈ 𝒠 (m * n + 1), ∑ T ∈ S.filter (fun T => (T.filter fun t => t.isVert).card = r),
          (𝒨 : Polynomial ℚ) ^ (T.filter fun t => t.isVert).card := by
      rw [← 𝓫]
      · congr 1; ext T; simp only [𝒝, 𝒢, 𝒜]
        constructor
        · intro hT; exact ⟨(T.filter fun t => t.isVert).card, by have := hle T hT; omega, hT, rfl⟩
        · rintro ⟨_, _, hT, _⟩; exact hT
      · intro a _ b _ hab; rw [𝒦, 𝒣]; intro T h1 h2
        rw [𝒢] at h1 h2; exact hab (h1.2.symm.trans h2.2)
    rw [hpart]
    refine 𝒩 rfl fun r _ => ?_
    rw [𝒩 rfl (fun T hT => by rw [(𝒢.mp hT).2]), 𝒱, nsmul_eq_mul, 𝒹]
    simp
  have hff_le : ∀ T ∈ faultFree2D k m n, (T.filter fun t => t.isVert).card ≤ m * n := by
    intro T hT
    by_cases hn0 : n = 0
    · subst hn0; simp [faultFree2D] at hT
    · rw [mem_faultFree2D_iff (by omega) (by omega)] at hT
      exact vertCount_le_area (by omega) hT.1
  unfold a2D_vert; rw [hsum_poly (faultFree2D k m n) hff_le]
  by_cases hnk : n = k
  · subst n
    rw [if_pos rfl, if_pos rfl]
    obtain ⟨hset, hnotmem, hinj⟩ := faultFree2D_eq_k_class hk hkm hm2k
    refine ⟨?_, ?_⟩
    · unfold a2D; rw [hset, 𝒲 hnotmem, 𝒭 _ hinj, 𝒷]
    · have hsum_v : ∑ r0 ∈ 𝒠 (m - k + 1), (𝒨 : Polynomial ℚ) ^ ((VblockM k m r0).filter fun t => t.isVert).card =
          ∑ _r0 ∈ 𝒠 (m - k + 1), (𝒨 : Polynomial ℚ) ^ k := 𝒩 rfl fun r0 hr0 => by
          rw [𝒜] at hr0; rw [(VblockM_mem_faultFree hk hkm (by omega)).2]
      rw [hset, 𝔋 hnotmem, (HallM_mem_faultFree hk hkm).2, pow_zero, 𝓱 (fun a _ b _ h => hinj h), hsum_v, 𝒱, 𝒷, nsmul_eq_mul, 𝒹]
      simp
  · rw [if_neg hnk, if_neg hnk]
    by_cases hlt : n < k
    · have hemp := faultFree2D_lt_k hk hkm hm2k hlt
      have hnc : ¬ (k ∣ n ∧ 2 ≤ n / k) := by
        rintro ⟨_, h2⟩; have : n / k = 0 := 𝔒 hlt; omega
      rw [if_neg hnc, if_neg hnc]; unfold a2D; rw [hemp]; simp
    · by_cases hdvd : k ∣ n
      · obtain ⟨ℓ, rfl⟩ := hdvd
        have hℓ2 : 2 ≤ ℓ := by
          rcases ℓ with _ | _ | ℓ'
          · omega
          · simp at hnk
          · omega
        have hdiv : (k * ℓ) / k = ℓ := 𝒬 ℓ (by omega)
        have hc : k ∣ k * ℓ ∧ 2 ≤ (k * ℓ) / k := ⟨dvd_mul_right k ℓ, by omega⟩
        rw [if_pos hc, if_pos hc, hdiv]
        obtain ⟨hset, hinj⟩ := narrowFFOfData_bij hk hkm hm2k hℓ2
        rw [← 𝔉] at hinj
        refine ⟨?_, ?_⟩
        · unfold a2D
          rw [hset, 𝔲 hinj, 𝓑, 𝓏, 𝓎, 𝓯, 𝓏, 𝓎]
        · rw [hset, 𝓱 (fun a ha b hb h => hinj ha hb h)]
          have hconst : ∀ p ∈ (𝒿 : Finset (Fin (m - k + 1))) ×ˢ
              𝓐 (k - 2) (𝒿 : Finset (Fin (k + ℓ - 3))),
              (𝒨 : Polynomial ℚ) ^ ((narrowFFOfData k m ℓ p.1 p.2).filter fun t => t.isVert).card =
                (𝒨 : Polynomial ℚ) ^ k := by
            rintro ⟨r0, s⟩ hp
            rw [𝒡, 𝓲] at hp
            rw [(narrowFFOfData_props hk hkm hm2k hℓ2 r0 hp.2.2).2]
          rw [𝒩 rfl hconst, 𝒱, 𝓑, 𝓏, 𝓎, 𝓯, 𝓏, 𝓎,
              nsmul_eq_mul, 𝒹]
          simp
      · have hemp : faultFree2D k m n = ∅ := by
          rw [𝒶]
          intro T hT
          obtain ⟨_, _, _, _, hkd, _⟩ := lemma24_structure hk hkm hm2k (by omega) hT
          exact hdvd hkd
        have hnc : ¬ (k ∣ n ∧ 2 ≤ n / k) := fun h => hdvd h.1
        rw [if_neg hnc, if_neg hnc]; unfold a2D; rw [hemp]; simp

private lemma theorem28_gf (k m : ℕ) (hk : 2 ≤ k) (hkm : k < m) (hm2k : m < 2 * k) :
    (((1 - X ^ k : PowerSeries ℚ) ^ k) - (((m - k + 1 : ℕ) : ℚ) • (X ^ k : PowerSeries ℚ))) *
      PowerSeries.mk (fun n => (h2D k m n : ℚ)) = (1 - X ^ k : PowerSeries ℚ) ^ (k - 1) := by
  have h1 := one_sub_mul_eq_one_of_rec (R := ℚ) (fun n => (a2D k m n : ℚ)) (fun n => (h2D k m n : ℚ))
    (by simp [a2D, faultFree2D])
    (by simp [h2D_zero k m (by omega)])
    (fun n hn => by exact_mod_cast (lemma21_decomp (k := k) (m := m) (by omega) hn).1)
  let G : PowerSeries ℚ := PowerSeries.mk fun n => if k ∣ n then ((n / k + (k - 2)).choose (k - 2) : ℚ) else 0
  have hA : PowerSeries.mk (fun n => (a2D k m n : ℚ)) =
      (X ^ k : PowerSeries ℚ) + (((m - k + 1 : ℕ) : ℚ) • (X ^ k : PowerSeries ℚ)) * G := by
    ext n
    rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_X_pow, smul_mul_assoc, map_smul,
        PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk, (prop25_narrow_ff hk hkm hm2k (n := n)).1]
    by_cases hnk : n = k
    · subst n; simp; ring
    · rw [if_neg hnk, if_neg hnk, zero_add]
      by_cases hdvd : k ∣ n ∧ 2 ≤ n / k
      · obtain ⟨⟨ℓ, rfl⟩, hℓ2⟩ := hdvd
        have hdiv : (k * ℓ) / k = ℓ := 𝒬 ℓ (by omega)
        rw [hdiv] at hℓ2
        have hkle : k ≤ k * ℓ := by nlinarith
        have hdvd' : k ∣ k * ℓ - k := ⟨ℓ - 1, by cases ℓ with | zero => omega | succ ℓ' => simp [𝓂]⟩
        have hdiv' : (k * ℓ - k) / k = ℓ - 1 := by
          have : k * ℓ - k = k * (ℓ - 1) := by cases ℓ with | zero => omega | succ ℓ' => simp [𝓂]
          rw [this, 𝒬 _ (by omega)]
        rw [if_pos ⟨dvd_mul_right k ℓ, by omega⟩, if_pos hkle, if_pos hdvd', hdiv, hdiv',
            show ℓ - 1 + (k - 2) = k + ℓ - 3 by omega, smul_eq_mul, 𝔔]
      · rw [if_neg hdvd]
        by_cases hkle : k ≤ n
        · rw [if_pos hkle]
          have hnd : ¬ (k ∣ n - k) := by
            intro h
            have hdn : k ∣ n := by have := 𝓰 h (dvd_refl k); rwa [𝒧 hkle] at this
            obtain ⟨ℓ, rfl⟩ := hdn
            have hℓ2 : 2 ≤ ℓ := by
              rcases ℓ with _ | _ | ℓ'
              · omega
              · simp at hnk
              · omega
            exact hdvd ⟨dvd_mul_right k ℓ, by rw [𝒬 _ (by omega)]; exact hℓ2⟩
          rw [if_neg hnd, smul_zero]; rfl
        · rw [if_neg hkle, smul_zero]; rfl
  have hnb := negBinom_pow_mul (R := ℚ) k (by omega) 1 (k - 2)
  have hnb' : (1 - X ^ k : PowerSeries ℚ) ^ (k - 1) * G = 1 := by
    have hk1 : k - 2 + 1 = k - 1 := by omega
    rw [hk1, map_one, one_mul] at hnb
    convert hnb using 2
    ext n; simp [G]
  have hmul := congrArg ((1 - X ^ k : PowerSeries ℚ) ^ (k - 1) * ·) h1
  rw [mul_one, ← mul_assoc, hA] at hmul
  have hfact : (1 - X ^ k : PowerSeries ℚ) ^ (k - 1) *
      (1 - ((X ^ k : PowerSeries ℚ) + (((m - k + 1 : ℕ) : ℚ) • (X ^ k : PowerSeries ℚ)) * G)) =
      ((1 - X ^ k : PowerSeries ℚ) ^ k) - (((m - k + 1 : ℕ) : ℚ) • (X ^ k : PowerSeries ℚ)) := by
    have hpow : (1 - X ^ k : PowerSeries ℚ) ^ (k - 1) * (1 - X ^ k : PowerSeries ℚ) =
        (1 - X ^ k : PowerSeries ℚ) ^ k := by
      rw [← pow_succ, 𝒧 (by omega)]
    calc (1 - X ^ k : PowerSeries ℚ) ^ (k - 1) *
          (1 - ((X ^ k : PowerSeries ℚ) + (((m - k + 1 : ℕ) : ℚ) • (X ^ k : PowerSeries ℚ)) * G))
        = (1 - X ^ k : PowerSeries ℚ) ^ (k - 1) * (1 - X ^ k : PowerSeries ℚ) -
          (((m - k + 1 : ℕ) : ℚ) • (X ^ k : PowerSeries ℚ)) * ((1 - X ^ k : PowerSeries ℚ) ^ (k - 1) * G) := by ring
      _ = ((1 - X ^ k : PowerSeries ℚ) ^ k) - (((m - k + 1 : ℕ) : ℚ) • (X ^ k : PowerSeries ℚ)) := by rw [hpow, hnb', mul_one]
  rwa [hfact] at hmul

private lemma theorem29_gf (k m : ℕ) (hk : 2 ≤ k) (hkm : k < m) (hm2k : m < 2 * k) :
    (((1 - X ^ k : PowerSeries (Polynomial ℚ)) ^ k) -
      ((C (𝒽 ((m - k + 1 : ℕ) : ℚ)) : PowerSeries (Polynomial ℚ)) *
        X ^ k * (C 𝒨 : PowerSeries (Polynomial ℚ)) ^ k)) *
      PowerSeries.mk (fun n =>
        ∑ r ∈ 𝒠 (m * n + 1), (b2D k m n r : ℚ) • (𝒨 : Polynomial ℚ) ^ r) =
      (1 - X ^ k : PowerSeries (Polynomial ℚ)) ^ (k - 1) := by
  let A_fn : ℕ → Polynomial ℚ := fun n =>
    ∑ r ∈ 𝒠 (m * n + 1), (a2D_vert k m n r : ℚ) • (𝒨 : Polynomial ℚ) ^ r
  let H_fn : ℕ → Polynomial ℚ := fun n =>
    ∑ r ∈ 𝒠 (m * n + 1), (b2D k m n r : ℚ) • (𝒨 : Polynomial ℚ) ^ r
  have hH0 : H_fn 0 = 1 := by
    dsimp only [H_fn]; simp only [mul_zero, zero_add, 𝔚, pow_zero]
    have hb0 : b2D k m 0 0 = 1 := by
      unfold b2D; rw [tilings2D_zero k m (by omega), 𝔩 (by simp), 𝓈]
    rw [hb0]; simp
  have hA0 : A_fn 0 = 0 := by
    dsimp only [A_fn]; simp [a2D_vert, faultFree2D]
  have h1 := one_sub_mul_eq_one_of_rec (R := Polynomial ℚ) A_fn H_fn hA0 hH0
    (fun n hn => (lemma21_decomp (k := k) (m := m) (by omega) hn).2)
  let G : PowerSeries (Polynomial ℚ) := PowerSeries.mk fun n =>
    if k ∣ n then 𝒽 (((n / k + (k - 2)).choose (k - 2) : ℕ) : ℚ) else 0
  have hA : PowerSeries.mk A_fn =
      (X ^ k : PowerSeries (Polynomial ℚ)) +
        ((C (𝒽 ((m - k + 1 : ℕ) : ℚ)) : PowerSeries (Polynomial ℚ)) *
          X ^ k * (C 𝒨 : PowerSeries (Polynomial ℚ)) ^ k) * G := by
    ext n
    rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_X_pow]
    have hcoeff_term : PowerSeries.coeff n
        (((C (𝒽 ((m - k + 1 : ℕ) : ℚ)) : PowerSeries (Polynomial ℚ)) *
          X ^ k * (C 𝒨 : PowerSeries (Polynomial ℚ)) ^ k) * G) = 𝒽 ((m - k + 1 : ℕ) : ℚ) * (𝒨 : Polynomial ℚ) ^ k *
          (if k ≤ n then PowerSeries.coeff (n - k) G else 0) := by
      have hre : ((C (𝒽 ((m - k + 1 : ℕ) : ℚ)) : PowerSeries (Polynomial ℚ)) *
          X ^ k * (C 𝒨 : PowerSeries (Polynomial ℚ)) ^ k) * G =
          C (𝒽 ((m - k + 1 : ℕ) : ℚ) * (𝒨 : Polynomial ℚ) ^ k) * (X ^ k * G) := by
        rw [map_mul, map_pow]; ring
      rw [hre, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    rw [hcoeff_term, PowerSeries.coeff_mk]
    dsimp only [A_fn]
    rw [(prop25_narrow_ff hk hkm hm2k (n := n)).2]
    by_cases hnk : n = k
    · subst n
      simp [𝒹]
    · rw [if_neg hnk, if_neg hnk, zero_add]
      by_cases hdvd : k ∣ n ∧ 2 ≤ n / k
      · obtain ⟨⟨ℓ, rfl⟩, hℓ2⟩ := hdvd
        have hdiv : (k * ℓ) / k = ℓ := 𝒬 ℓ (by omega)
        rw [hdiv] at hℓ2
        have hkle : k ≤ k * ℓ := by nlinarith
        have hdvd' : k ∣ k * ℓ - k := ⟨ℓ - 1, by cases ℓ with | zero => omega | succ ℓ' => simp [𝓂]⟩
        have hdiv' : (k * ℓ - k) / k = ℓ - 1 := by
          have : k * ℓ - k = k * (ℓ - 1) := by cases ℓ with | zero => omega | succ ℓ' => simp [𝓂]
          rw [this, 𝒬 _ (by omega)]
        rw [if_pos ⟨dvd_mul_right k ℓ, by omega⟩, if_pos hkle, if_pos hdvd', hdiv, hdiv',
            show ℓ - 1 + (k - 2) = k + ℓ - 3 by omega, 𝒹, 𝔔, map_mul]
        ring
      · rw [if_neg hdvd]
        by_cases hkle : k ≤ n
        · rw [if_pos hkle]
          have hnd : ¬ (k ∣ n - k) := by
            intro h
            have hdn : k ∣ n := by have := 𝓰 h (dvd_refl k); rwa [𝒧 hkle] at this
            obtain ⟨ℓ, rfl⟩ := hdn
            have hℓ2 : 2 ≤ ℓ := by
              rcases ℓ with _ | _ | ℓ'
              · omega
              · simp at hnk
              · omega
            exact hdvd ⟨dvd_mul_right k ℓ, by rw [𝒬 _ (by omega)]; exact hℓ2⟩
          rw [if_neg hnd, mul_zero]
        · rw [if_neg hkle, mul_zero]
  have hnb := negBinom_pow_mul (R := Polynomial ℚ) k (by omega) 1 (k - 2)
  have hnb' : (1 - X ^ k : PowerSeries (Polynomial ℚ)) ^ (k - 1) * G = 1 := by
    have hk1 : k - 2 + 1 = k - 1 := by omega
    rw [hk1, map_one, one_mul] at hnb
    convert hnb using 2
    ext n; simp [G]
  have hmul := congrArg ((1 - X ^ k : PowerSeries (Polynomial ℚ)) ^ (k - 1) * ·) h1
  rw [mul_one, ← mul_assoc, hA] at hmul
  have hfact : (1 - X ^ k : PowerSeries (Polynomial ℚ)) ^ (k - 1) *
      (1 - ((X ^ k : PowerSeries (Polynomial ℚ)) +
        ((C (𝒽 ((m - k + 1 : ℕ) : ℚ)) : PowerSeries (Polynomial ℚ)) *
          X ^ k * (C 𝒨 : PowerSeries (Polynomial ℚ)) ^ k) * G)) =
      ((1 - X ^ k : PowerSeries (Polynomial ℚ)) ^ k) -
        ((C (𝒽 ((m - k + 1 : ℕ) : ℚ)) : PowerSeries (Polynomial ℚ)) *
          X ^ k * (C 𝒨 : PowerSeries (Polynomial ℚ)) ^ k) := by
    have hpow : (1 - X ^ k : PowerSeries (Polynomial ℚ)) ^ (k - 1) * (1 - X ^ k : PowerSeries (Polynomial ℚ)) =
        (1 - X ^ k : PowerSeries (Polynomial ℚ)) ^ k := by
      rw [← pow_succ, 𝒧 (by omega)]
    calc (1 - X ^ k : PowerSeries (Polynomial ℚ)) ^ (k - 1) *
          (1 - ((X ^ k : PowerSeries (Polynomial ℚ)) +
            ((C (𝒽 ((m - k + 1 : ℕ) : ℚ)) : PowerSeries (Polynomial ℚ)) *
              X ^ k * (C 𝒨 : PowerSeries (Polynomial ℚ)) ^ k) * G))
        = (1 - X ^ k : PowerSeries (Polynomial ℚ)) ^ (k - 1) * (1 - X ^ k : PowerSeries (Polynomial ℚ)) -
          ((C (𝒽 ((m - k + 1 : ℕ) : ℚ)) : PowerSeries (Polynomial ℚ)) *
            X ^ k * (C 𝒨 : PowerSeries (Polynomial ℚ)) ^ k) *
            ((1 - X ^ k : PowerSeries (Polynomial ℚ)) ^ (k - 1) * G) := by ring
      _ = _ := by rw [hpow, hnb', mul_one]
  rwa [hfact] at hmul

/-! ### Part 5B: Fault-Free 2D-with-Squares Reduction & Theorem 3.3 -/

private def Tile2DSq.row {k : ℕ} : Tile2DSq k → ℕ
  | .horiz r _ => r
  | .vert r _ => r
  | .sq r _ => r

private def Tile2DSq.col {k : ℕ} : Tile2DSq k → ℕ
  | .horiz _ c => c
  | .vert _ c => c
  | .sq _ c => c

private def Tile2DSq.shiftCol {k : ℕ} (a : ℕ) : Tile2DSq k → Tile2DSq k
  | .horiz r c => .horiz r (c + a)
  | .vert r c => .vert r (c + a)
  | .sq r c => .sq r (c + a)

private def Tile2DSq.unshiftCol {k : ℕ} (a : ℕ) : Tile2DSq k → Tile2DSq k
  | .horiz r c => .horiz r (c - a)
  | .vert r c => .vert r (c - a)
  | .sq r c => .sq r (c - a)

private lemma anchor_mem_cells2DSq {k : ℕ} (hk : 1 ≤ k) (t : Tile2DSq k) :
    (t.row, t.col) ∈ cells2DSq k t := by
  cases t with
  | horiz r c => simp only [Tile2DSq.row, Tile2DSq.col, mem_cells2DSq_iff]; exact ⟨trivial, le_rfl, by omega⟩
  | vert r c => simp only [Tile2DSq.row, Tile2DSq.col, mem_cells2DSq_iff]; exact ⟨le_rfl, by omega, trivial⟩
  | sq r c => simp only [Tile2DSq.row, Tile2DSq.col, mem_cells2DSq_iff]; exact ⟨le_rfl, by omega, le_rfl, by omega⟩

private lemma mem_tilings2DSq_iff {k m n : ℕ} (hk : 1 ≤ k) {T : Finset (Tile2DSq k)} :
    T ∈ tilings2DSq k m n ↔ IsTiling2DSq k m n T := by
  unfold tilings2DSq
  rw [𝒢, 𝒾]
  refine ⟨And.right, fun hT => ⟨?_, hT⟩⟩
  intro t ht
  have hmem : (t.row, t.col) ∈ 𝒠 m ×ˢ 𝒠 n := by
    rw [← hT.2]; exact 𝒝.mpr ⟨t, ht, anchor_mem_cells2DSq hk t⟩
  rw [𝒡, 𝒜, 𝒜] at hmem
  unfold candidateTiles2DSq
  cases t with
  | horiz r c =>
    exact 𝒯 _ (𝒯 _ (𝒞.mpr ⟨(r, c),
      𝒡.mpr ⟨𝒜.mpr hmem.1, 𝒜.mpr hmem.2⟩, rfl⟩))
  | vert r c =>
    exact 𝒯 _ (𝒪 _ (𝒞.mpr ⟨(r, c),
      𝒡.mpr ⟨𝒜.mpr hmem.1, 𝒜.mpr hmem.2⟩, rfl⟩))
  | sq r c =>
    exact 𝒪 _ (𝒞.mpr ⟨(r, c),
      𝒡.mpr ⟨𝒜.mpr hmem.1, 𝒜.mpr hmem.2⟩, rfl⟩)

private lemma tilings2DSq_zero (k m : ℕ) (hk : 1 ≤ k) : tilings2DSq k m 0 = {∅} := by
  ext T
  rw [mem_tilings2DSq_iff hk, 𝒤]
  constructor
  · intro hT
    by_contra hne
    obtain ⟨t, ht⟩ := 𝓣.mpr hne
    have hmem : (t.row, t.col) ∈ 𝒠 m ×ˢ 𝒠 0 := by
      rw [← hT.2]; exact 𝒝.mpr ⟨t, ht, anchor_mem_cells2DSq hk t⟩
    simp at hmem
  · rintro rfl; exact ⟨by simp, by simp⟩

private def NoStraddleSq (k : ℕ) (T : Finset (Tile2DSq k)) (a : ℕ) : Prop :=
  ∀ t ∈ T, (∀ p ∈ cells2DSq k t, p.2 < a) ∨ (∀ p ∈ cells2DSq k t, a ≤ p.2)

private noncomputable def faultFree2DSq (k m n : ℕ) : Finset (Finset (Tile2DSq k)) :=
  if n = 0 then ∅
  else (tilings2DSq k m n).filter fun T => ∀ a, 1 ≤ a → a < n → ¬ NoStraddleSq k T a

private lemma mem_faultFree2DSq_iff {k m n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {T : Finset (Tile2DSq k)} :
    T ∈ faultFree2DSq k m n ↔ IsTiling2DSq k m n T ∧ ∀ a, 1 ≤ a → a < n → ¬ NoStraddleSq k T a := by
  simp only [faultFree2DSq, if_neg (by omega : n ≠ 0), 𝒢, mem_tilings2DSq_iff hk]

private lemma shiftColSq_inj {k : ℕ} (a : ℕ) : 𝓨 (Tile2DSq.shiftCol (k := k) a) := by
  intro t1 t2 h
  cases t1 <;> cases t2 <;> simp [Tile2DSq.shiftCol] at h
  · exact congrArg₂ Tile2DSq.horiz h.1 h.2
  · exact congrArg₂ Tile2DSq.vert h.1 h.2
  · exact congrArg₂ Tile2DSq.sq h.1 h.2

private lemma cells2DSq_shiftCol {k : ℕ} (a : ℕ) (t : Tile2DSq k) :
    cells2DSq k (t.shiftCol a) = (cells2DSq k t).image (fun p => (p.1, p.2 + a)) := by
  ext ⟨r, c⟩
  cases t with
  | horiz r0 c0 =>
    simp only [Tile2DSq.shiftCol, mem_cells2DSq_iff, 𝒞, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, h1, h2⟩; exact ⟨(r, c - a), ⟨rfl, by omega, by omega⟩, rfl, by omega⟩
    · rintro ⟨⟨r', c'⟩, ⟨rfl, h1, h2⟩, rfl, rfl⟩; exact ⟨rfl, by omega, by omega⟩
  | vert r0 c0 =>
    simp only [Tile2DSq.shiftCol, mem_cells2DSq_iff, 𝒞, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, rfl⟩; exact ⟨(r, c0), ⟨h1, h2, rfl⟩, rfl, rfl⟩
    · rintro ⟨⟨r', c'⟩, ⟨h1, h2, rfl⟩, rfl, rfl⟩; exact ⟨h1, h2, rfl⟩
  | sq r0 c0 =>
    simp only [Tile2DSq.shiftCol, mem_cells2DSq_iff, 𝒞, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨(r, c - a), ⟨h1, h2, by omega, by omega⟩, rfl, by omega⟩
    · rintro ⟨⟨r', c'⟩, ⟨h1, h2, h3, h4⟩, rfl, rfl⟩; exact ⟨h1, h2, by omega, by omega⟩

private lemma glue_tilings2DSq {k m a b : ℕ} (_hk : 1 ≤ k) {T1 T2 : Finset (Tile2DSq k)}
    (h1 : IsTiling2DSq k m a T1) (h2 : IsTiling2DSq k m b T2) :
    let T := T1 ∪ T2.image (Tile2DSq.shiftCol a)
    IsTiling2DSq k m (a + b) T ∧
    NoStraddleSq k T a ∧
    (∀ x, 1 ≤ x → x < a → (NoStraddleSq k T x ↔ NoStraddleSq k T1 x)) := by
  dsimp only
  set T2' := T2.image (Tile2DSq.shiftCol a)
  have h1_lt : ∀ t ∈ T1, ∀ p ∈ cells2DSq k t, p.2 < a := fun t ht p hp =>
    𝒜.mp (𝒡.mp (h1.2 ▸ 𝒝.mpr ⟨t, ht, hp⟩)).2
  have h2_ge : ∀ t ∈ T2', ∀ p ∈ cells2DSq k t, a ≤ p.2 := by
    intro t ht p hp
    obtain ⟨t0, _, rfl⟩ := 𝒞.mp ht
    rw [cells2DSq_shiftCol, 𝒞] at hp
    rcases hp with ⟨q, _, rfl⟩; dsimp only; omega
  have hdisj : ((T1 ∪ T2' : Finset (Tile2DSq k)) : Set (Tile2DSq k)).PairwiseDisjoint (cells2DSq k) := by
    intro t1 ht1 t2 ht2 hne
    rw [𝓋, 𝒥] at ht1 ht2
    rcases ht1 with h1a | h2a <;> rcases ht2 with h1b | h2b
    · exact h1.1 h1a h1b hne
    · rw [𝒦, 𝒣]; intro p hp1 hp2
      have := h1_lt _ h1a p hp1; have := h2_ge _ h2b p hp2; omega
    · rw [𝒦, 𝒣]; intro p hp1 hp2
      have := h2_ge _ h2a p hp1; have := h1_lt _ h1b p hp2; omega
    · obtain ⟨u1, hu1, rfl⟩ := 𝒞.mp h2a
      obtain ⟨u2, hu2, rfl⟩ := 𝒞.mp h2b
      have hd := h2.1 hu1 hu2 (fun h => hne (congrArg _ h))
      rw [𝒦, cells2DSq_shiftCol, cells2DSq_shiftCol, 𝒣]
      intro p hp1 hp2
      obtain ⟨q1, hq1, rfl⟩ := 𝒞.mp hp1
      obtain ⟨q2, hq2, hqeq⟩ := 𝒞.mp hp2
      have : q1 = q2 := Prod.ext (congrArg Prod.fst hqeq).symm (by have := congrArg Prod.snd hqeq; dsimp only at this; omega)
      subst this; exact 𝒣.mp hd hq1 hq2
  have hunion : (T1 ∪ T2').biUnion (cells2DSq k) = 𝒠 m ×ˢ 𝒠 (a + b) := by
    rw [𝓠, h1.2]
    have h2u : T2'.biUnion (cells2DSq k) = (𝒠 m ×ˢ 𝒠 b).image (fun p => (p.1, p.2 + a)) := by
      rw [← h2.2, 𝔅, 𝔄]
      exact 𝒸 rfl fun t _ => cells2DSq_shiftCol a t
    rw [h2u]; ext ⟨r, c⟩
    simp only [𝒥, 𝒡, 𝒜, 𝒞, Prod.mk.injEq]
    constructor
    · rintro (⟨hrm, hca⟩ | ⟨⟨r', c'⟩, ⟨hr', hc'⟩, rfl, rfl⟩)
      · exact ⟨hrm, by omega⟩
      · exact ⟨hr', by omega⟩
    · rintro ⟨hrm, hcab⟩
      by_cases hca : c < a
      · exact Or.inl ⟨hrm, hca⟩
      · exact Or.inr ⟨(r, c - a), ⟨hrm, by omega⟩, rfl, by omega⟩
  refine ⟨⟨hdisj, hunion⟩, fun t ht => ?_, fun x _ hxa => ?_⟩
  · rcases 𝒥.mp ht with ht1 | ht2
    · exact Or.inl (h1_lt t ht1)
    · exact Or.inr (h2_ge t ht2)
  · constructor
    · intro h t ht; exact h t (𝒯 _ ht)
    · intro h t ht; rcases 𝒥.mp ht with ht1 | ht2
      · exact h t ht1
      · exact Or.inr fun p hp => le_trans (le_of_lt hxa) (h2_ge t ht2 p hp)

private lemma lemma21_decomp_sq {k m n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    (tilings2DSq k m n).card =
      ∑ l ∈ 𝓊 1 n, (faultFree2DSq k m l).card * (tilings2DSq k m (n - l)).card := by
  let isLeastFault : Finset (Tile2DSq k) → ℕ → Prop := fun T l =>
    1 ≤ l ∧ l ≤ n ∧ NoStraddleSq k T l ∧ ∀ a, 1 ≤ a → a < l → ¬ NoStraddleSq k T a
  have hno_n : ∀ T ∈ tilings2DSq k m n, NoStraddleSq k T n := by
    intro T hT t ht
    rw [mem_tilings2DSq_iff hk] at hT
    left; intro p hp
    exact 𝒜.mp (𝒡.mp (hT.2 ▸ 𝒝.mpr ⟨t, ht, hp⟩)).2
  have hex_least : ∀ T ∈ tilings2DSq k m n, ∃! l ∈ 𝓊 1 n, isLeastFault T l := by
    intro T hT
    have hex : ∃ l, 1 ≤ l ∧ l ≤ n ∧ NoStraddleSq k T l := ⟨n, hn, le_rfl, hno_n T hT⟩
    let l0 := 𝓥 hex
    have hl0 := 𝓡 hex
    refine ⟨l0, ⟨𝓌.mpr ⟨hl0.1, hl0.2.1⟩, hl0.1, hl0.2.1, hl0.2.2, fun a ha1 ha2 hna => 𝓆 hex ha2 ⟨ha1, by omega, hna⟩⟩, ?_⟩
    rintro l ⟨_, hl1, hl2, hln, hlmin⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact 𝓆 hex hlt ⟨hl1, hl2, hln⟩
    · exact hlmin l0 hl0.1 hgt hl0.2.2
  have hpart : (tilings2DSq k m n).card =
      ∑ l ∈ 𝓊 1 n, ((tilings2DSq k m n).filter fun T => isLeastFault T l).card := by
    rw [← 𝓻]
    · congr 1; ext T; simp only [𝒝, 𝒢]
      constructor
      · intro hT; obtain ⟨l, ⟨hl, hlf⟩, _⟩ := hex_least T hT; exact ⟨l, hl, hT, hlf⟩
      · rintro ⟨_, _, hT, _⟩; exact hT
    · intro a ha b hb hab; rw [𝒦, 𝒣]; intro T h1 h2
      rw [𝒢] at h1 h2
      obtain ⟨_, _, huniq⟩ := hex_least T h1.1
      exact hab ((huniq a ⟨ha, h1.2⟩).trans (huniq b ⟨hb, h2.2⟩).symm)
  rw [hpart]
  refine 𝒩 rfl fun l hl => ?_
  rw [𝓌] at hl
  rw [← 𝓑]
  symm
  refine 𝓵 (fun p _ => p.1 ∪ p.2.image (Tile2DSq.shiftCol l)) ?_ ?_ ?_
  · rintro ⟨T1, T2⟩ hp
    rw [𝒡, mem_faultFree2DSq_iff hk hl.1, mem_tilings2DSq_iff hk] at hp
    have hgl := glue_tilings2DSq hk hp.1.1 hp.2
    dsimp only at hgl; rw [show l + (n - l) = n by omega] at hgl
    refine 𝒢.mpr ⟨(mem_tilings2DSq_iff hk).mpr hgl.1, hl.1, hl.2, hgl.2.1, fun a ha1 ha2 => ?_⟩
    rw [hgl.2.2 a ha1 ha2]; exact hp.1.2 a ha1 ha2
  · rintro ⟨T1, T2⟩ hp ⟨U1, U2⟩ hq heq
    rw [𝒡, mem_faultFree2DSq_iff hk hl.1, mem_tilings2DSq_iff hk] at hp hq
    have hT1_lt : ∀ t ∈ T1, t.col < l := fun t ht =>
      𝒜.mp (𝒡.mp (hp.1.1.2 ▸ 𝒝.mpr ⟨t, ht, anchor_mem_cells2DSq hk t⟩)).2
    have hU1_lt : ∀ t ∈ U1, t.col < l := fun t ht =>
      𝒜.mp (𝒡.mp (hq.1.1.2 ▸ 𝒝.mpr ⟨t, ht, anchor_mem_cells2DSq hk t⟩)).2
    have hsh_ge : ∀ t : Tile2DSq k, l ≤ (t.shiftCol l).col := fun t => by cases t <;> simp [Tile2DSq.shiftCol, Tile2DSq.col]
    have h1eq : T1 = U1 := by
      ext t; have hmem := 𝓁.mp heq t; simp only [𝒥, 𝒞] at hmem
      constructor
      · intro ht; rcases hmem.mp (Or.inl ht) with hu | ⟨u, _, rfl⟩; exact hu; have := hT1_lt _ ht; have := hsh_ge u; omega
      · intro hu; rcases hmem.mpr (Or.inl hu) with ht | ⟨u, _, rfl⟩; exact ht; have := hU1_lt _ hu; have := hsh_ge u; omega
    have h2eq : T2 = U2 := by
      ext t; have hmem := 𝓁.mp heq (t.shiftCol l); simp only [𝒥, 𝒞] at hmem
      constructor
      · intro ht; rcases hmem.mp (Or.inr ⟨t, ht, rfl⟩) with hu | ⟨u, hu, he⟩
        · have := hU1_lt _ hu; have := hsh_ge t; omega
        · exact (shiftColSq_inj l he) ▸ hu
      · intro hu; rcases hmem.mpr (Or.inr ⟨t, hu, rfl⟩) with ht | ⟨u, ht, he⟩
        · have := hT1_lt _ ht; have := hsh_ge t; omega
        · exact (shiftColSq_inj l he) ▸ ht
    exact Prod.ext h1eq h2eq
  · intro T hT
    rw [𝒢, mem_tilings2DSq_iff hk] at hT
    obtain ⟨hTile, _, _, hNoStr, hMin⟩ := hT
    let T1 := T.filter fun t => t.col < l
    let T2' := T.filter fun t => l ≤ t.col
    let T2 := T2'.image (Tile2DSq.unshiftCol l)
    have hT1_lt : ∀ t ∈ T1, ∀ p ∈ cells2DSq k t, p.2 < l := by
      intro t ht p hp; rw [𝒢] at ht
      rcases hNoStr t ht.1 with hlt | hge; exact hlt p hp
      have := hge _ (anchor_mem_cells2DSq hk t); omega
    have hT2'_ge : ∀ t ∈ T2', ∀ p ∈ cells2DSq k t, l ≤ p.2 := by
      intro t ht p hp; rw [𝒢] at ht
      rcases hNoStr t ht.1 with hlt | hge
      · have := hlt _ (anchor_mem_cells2DSq hk t); omega
      · exact hge p hp
    have hsh_un : ∀ t ∈ T2', (t.unshiftCol l).shiftCol l = t := by
      intro t ht; rw [𝒢] at ht
      cases t <;> simp only [Tile2DSq.col] at ht <;> simp [Tile2DSq.unshiftCol, Tile2DSq.shiftCol, 𝒧 ht.2]
    have hT_eq : T1 ∪ T2.image (Tile2DSq.shiftCol l) = T := by
      have hT2_back : T2.image (Tile2DSq.shiftCol l) = T2' := by
        ext t; simp only [T2, 𝒞]
        constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rwa [hsh_un u hu]
        · intro ht; exact ⟨t.unshiftCol l, ⟨t, ht, rfl⟩, hsh_un t ht⟩
      rw [hT2_back]; ext t; simp only [T1, T2', 𝒥, 𝒢]
      constructor
      · rintro (h | h); exact h.1; exact h.1
      · intro ht; by_cases h : t.col < l; exact Or.inl ⟨ht, h⟩; exact Or.inr ⟨ht, by omega⟩
    have hTile1 : IsTiling2DSq k m l T1 := by
      refine ⟨hTile.1.subset (𝓷 _ _), ?_⟩
      ext p; simp only [𝒝, 𝒡, 𝒜]
      constructor
      · rintro ⟨t, ht, hp⟩
        have hpR : p ∈ 𝒠 m ×ˢ 𝒠 n := hTile.2 ▸ 𝒝.mpr ⟨t, (𝒢.mp ht).1, hp⟩
        exact ⟨𝒜.mp (𝒡.mp hpR).1, hT1_lt t ht p hp⟩
      · rintro ⟨hpm, hpl⟩
        obtain ⟨t, ht, hp⟩ := 𝒝.mp (hTile.2.symm ▸ 𝒡.mpr ⟨𝒜.mpr hpm, 𝒜.mpr (by omega)⟩)
        refine ⟨t, 𝒢.mpr ⟨ht, by
          by_contra hge; push Not at hge; have := hT2'_ge t (𝒢.mpr ⟨ht, hge⟩) p hp; omega⟩, hp⟩
    have hTile2 : IsTiling2DSq k m (n - l) T2 := by
      have hcells_un : ∀ t ∈ T2', cells2DSq k (t.unshiftCol l) = (cells2DSq k t).image (fun p => (p.1, p.2 - l)) := by
        intro t ht; conv_rhs => rw [← hsh_un t ht, cells2DSq_shiftCol, 𝔦]
        have hid : ((fun p : ℕ × ℕ => (p.1, p.2 - l)) ∘ (fun p : ℕ × ℕ => (p.1, p.2 + l))) = id := by
          funext ⟨r, c⟩; simp
        rw [hid, 𝔧]
      refine ⟨?_, ?_⟩
      · intro u1 hu1 u2 hu2 hne
        obtain ⟨t1, ht1, rfl⟩ := 𝒞.mp hu1
        obtain ⟨t2, ht2, rfl⟩ := 𝒞.mp hu2
        have hd := hTile.1 (𝒢.mp ht1).1 (𝒢.mp ht2).1 (fun h => hne (congrArg _ h))
        rw [𝒦, hcells_un t1 ht1, hcells_un t2 ht2, 𝒣]
        intro p hp1 hp2
        obtain ⟨q1, hq1, rfl⟩ := 𝒞.mp hp1
        obtain ⟨q2, hq2, hqeq⟩ := 𝒞.mp hp2
        have h1 := hT2'_ge t1 ht1 q1 hq1; have h2 := hT2'_ge t2 ht2 q2 hq2
        have : q1 = q2 := Prod.ext (congrArg Prod.fst hqeq).symm (by have := congrArg Prod.snd hqeq; dsimp only at this; omega)
        subst this; exact 𝒣.mp hd hq1 hq2
      · ext ⟨r, c⟩
        simp only [𝒝, 𝒡, 𝒜]
        constructor
        · rintro ⟨u, hu, hp⟩
          obtain ⟨t, ht, rfl⟩ := 𝒞.mp hu
          rw [hcells_un t ht, 𝒞] at hp
          obtain ⟨q, hq, hqeq⟩ := hp
          have hqR := hTile.2 ▸ 𝒝.mpr ⟨t, (𝒢.mp ht).1, hq⟩
          rw [𝒡, 𝒜, 𝒜] at hqR
          have hge := hT2'_ge t ht q hq
          have hr' := congrArg Prod.fst hqeq; have hc' := congrArg Prod.snd hqeq; dsimp only at hr' hc'; omega
        · rintro ⟨hrm, hcnl⟩
          have hmem : (r, c + l) ∈ T.biUnion (cells2DSq k) :=
            hTile.2.symm ▸ 𝒡.mpr ⟨𝒜.mpr hrm, 𝒜.mpr (by omega)⟩
          obtain ⟨t, ht, hp⟩ := 𝒝.mp hmem
          have ht2 : t ∈ T2' := 𝒢.mpr ⟨ht, by
            by_contra hlt; push Not at hlt; have := hT1_lt t (𝒢.mpr ⟨ht, hlt⟩) _ hp; dsimp only at this; omega⟩
          exact ⟨t.unshiftCol l, 𝒺 _ ht2, by
            rw [hcells_un t ht2, 𝒞]; exact ⟨(r, c + l), hp, Prod.ext rfl (𝓇 c l)⟩⟩
    have hff1 : T1 ∈ faultFree2DSq k m l := by
      rw [mem_faultFree2DSq_iff hk (by omega)]
      refine ⟨hTile1, fun a ha1 ha2 hna => hMin a ha1 ha2 ?_⟩
      have hgl := glue_tilings2DSq hk hTile1 hTile2; dsimp only at hgl; rw [hT_eq] at hgl
      exact (hgl.2.2 a ha1 ha2).mpr hna
    exact ⟨(T1, T2), 𝒡.mpr ⟨hff1, (mem_tilings2DSq_iff hk).mpr hTile2⟩, hT_eq⟩

/-- Flatten each `k × k` square into `k` horizontal `1 × k` tiles: preserves exact cell coverage AND faults! -/
private def flattenTile (k : ℕ) : Tile2DSq k → Finset (Tile2D k)
  | .horiz r c => {.horiz r c}
  | .vert r c => {.vert r c}
  | .sq r c => (𝒠 k).image fun d => .horiz (r + d) c

private def flatten2DSq (k : ℕ) (T : Finset (Tile2DSq k)) : Finset (Tile2D k) :=
  T.biUnion (flattenTile k)

private lemma cells_flattenTile {k : ℕ} (t : Tile2DSq k) :
    (flattenTile k t).biUnion (cells2D k) = cells2DSq k t := by
  ext ⟨r, c⟩
  cases t with
  | horiz r0 c0 => simp [flattenTile, mem_cells2D_iff, mem_cells2DSq_iff]
  | vert r0 c0 => simp [flattenTile, mem_cells2D_iff, mem_cells2DSq_iff]
  | sq r0 c0 =>
    simp only [flattenTile, 𝒝, 𝒞, 𝒜,
      mem_cells2D_iff, mem_cells2DSq_iff]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, rfl, h1, h2⟩; exact ⟨by omega, by omega, h1, h2⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨_, ⟨r - r0, by omega, rfl⟩, by omega, h3, h4⟩

private lemma flatten_preserves_tiling_and_faults {k m n : ℕ} (hk : 2 ≤ k) {T : Finset (Tile2DSq k)}
    (hT : IsTiling2DSq k m n T) :
    IsTiling2D k m n (flatten2DSq k T) ∧
    ∀ a, NoStraddle k (flatten2DSq k T) a ↔ NoStraddleSq k T a := by
  have hdisj : ((flatten2DSq k T : Finset (Tile2D k)) : Set (Tile2D k)).PairwiseDisjoint (cells2D k) := by
    intro u1 hu1 u2 hu2 hne
    obtain ⟨t1, ht1, hu1'⟩ := 𝒝.mp hu1
    obtain ⟨t2, ht2, hu2'⟩ := 𝒝.mp hu2
    by_cases ht12 : t1 = t2
    · subst ht12
      cases t1 with
      | horiz r c => simp [flattenTile] at hu1' hu2'; exact absurd (hu1'.trans hu2'.symm) hne
      | vert r c => simp [flattenTile] at hu1' hu2'; exact absurd (hu1'.trans hu2'.symm) hne
      | sq r c =>
        obtain ⟨d1, _, rfl⟩ := 𝒞.mp hu1'
        obtain ⟨d2, _, rfl⟩ := 𝒞.mp hu2'
        have hdne : d1 ≠ d2 := fun h => hne (by rw [h])
        rw [𝒦, 𝒣]; intro p hp1 hp2
        rw [mem_cells2D_iff] at hp1 hp2; omega
    · have hd := hT.1 ht1 ht2 ht12
      rw [𝒦, 𝒣]; intro p hp1 hp2
      exact 𝒣.mp hd
        (cells_flattenTile t1 ▸ 𝒝.mpr ⟨u1, hu1', hp1⟩)
        (cells_flattenTile t2 ▸ 𝒝.mpr ⟨u2, hu2', hp2⟩)
  have hcov : (flatten2DSq k T).biUnion (cells2D k) = 𝒠 m ×ˢ 𝒠 n := by
    rw [flatten2DSq, 𝒵, 𝒸 rfl (fun t _ => cells_flattenTile t), hT.2]
  refine ⟨⟨hdisj, hcov⟩, fun a => ?_⟩
  constructor
  · intro h t ht
    cases t with
    | horiz r c =>
      have hu : Tile2D.horiz r c ∈ flatten2DSq k T := 𝒝.mpr ⟨_, ht, by simp [flattenTile]⟩
      rcases h _ hu with hlt | hge
      · left; intro p hp; exact hlt p (by simpa [mem_cells2D_iff, mem_cells2DSq_iff] using hp)
      · right; intro p hp; exact hge p (by simpa [mem_cells2D_iff, mem_cells2DSq_iff] using hp)
    | vert r c =>
      have hu : Tile2D.vert r c ∈ flatten2DSq k T := 𝒝.mpr ⟨_, ht, by simp [flattenTile]⟩
      rcases h _ hu with hlt | hge
      · left; intro p hp; exact hlt p (by simpa [mem_cells2D_iff, mem_cells2DSq_iff] using hp)
      · right; intro p hp; exact hge p (by simpa [mem_cells2D_iff, mem_cells2DSq_iff] using hp)
    | sq r c =>
      have hu : Tile2D.horiz r c ∈ flatten2DSq k T := 𝒝.mpr ⟨_, ht, 𝒞.mpr ⟨0, 𝒜.mpr (by omega), by simp⟩⟩
      rcases h _ hu with hlt | hge
      · left; intro p hp; rw [mem_cells2DSq_iff] at hp
        exact hlt (r, p.2) (by rw [mem_cells2D_iff]; exact ⟨rfl, hp.2.2.1, hp.2.2.2⟩)
      · right; intro p hp; rw [mem_cells2DSq_iff] at hp
        exact hge (r, p.2) (by rw [mem_cells2D_iff]; exact ⟨rfl, hp.2.2.1, hp.2.2.2⟩)
  · intro h u hu
    obtain ⟨t, ht, hu'⟩ := 𝒝.mp hu
    rcases h t ht with hlt | hge
    · left; intro p hp; exact hlt p (cells_flattenTile t ▸ 𝒝.mpr ⟨u, hu', hp⟩)
    · right; intro p hp; exact hge p (cells_flattenTile t ▸ 𝒝.mpr ⟨u, hu', hp⟩)

private lemma flatten_mem_faultFree2D {k m n : ℕ} (hk : 2 ≤ k) {T : Finset (Tile2DSq k)}
    (hT : T ∈ faultFree2DSq k m n) : flatten2DSq k T ∈ faultFree2D k m n := by
  by_cases hn0 : n = 0
  · subst hn0; simp [faultFree2DSq] at hT
  rw [mem_faultFree2DSq_iff (by omega) (by omega)] at hT
  rw [mem_faultFree2D_iff (by omega) (by omega)]
  have hp := flatten_preserves_tiling_and_faults hk hT.1
  exact ⟨hp.1, fun a ha1 ha2 hns => hT.2 a ha1 ha2 ((hp.2 a).mp hns)⟩

/-- Reconstruct `T` uniquely from `flatten2DSq k T` and its set of `.sq` anchors `Q`! -/
private lemma sq_fiber_ext {k m n : ℕ} (hk : 2 ≤ k) {T1 T2 : Finset (Tile2DSq k)}
    (h1 : IsTiling2DSq k m n T1) (h2 : IsTiling2DSq k m n T2)
    (hfl : flatten2DSq k T1 = flatten2DSq k T2)
    (hsq : ∀ r c, Tile2DSq.sq r c ∈ T1 ↔ Tile2DSq.sq r c ∈ T2) : T1 = T2 := by
  -- Every `u ∈ flatten2DSq k T` comes from a unique `t ∈ T` (disjoint cells)!
  have huniq : ∀ (T : Finset (Tile2DSq k)), IsTiling2DSq k m n T →
      ∀ t ∈ T, ∀ t' ∈ T, ∀ u ∈ flattenTile k t, u ∈ flattenTile k t' → t = t' := by
    intro T hT t ht t' ht' u hu hu'
    by_contra hne
    have hp1 : (u.row, u.col) ∈ cells2DSq k t :=
      cells_flattenTile t ▸ 𝒝.mpr ⟨u, hu, anchor_mem_cells2D (by omega) u⟩
    have hp2 : (u.row, u.col) ∈ cells2DSq k t' :=
      cells_flattenTile t' ▸ 𝒝.mpr ⟨u, hu', anchor_mem_cells2D (by omega) u⟩
    exact 𝒣.mp (hT.1 ht ht' hne) hp1 hp2
  ext t
  cases t with
  | sq r c => exact hsq r c
  | vert r c =>
    have hm := 𝓁.mp hfl (.vert r c)
    simp only [flatten2DSq, 𝒝] at hm
    constructor
    · intro ht
      obtain ⟨u, hu, hbu⟩ := hm.mp ⟨.vert r c, ht, by simp [flattenTile]⟩
      cases u with
      | vert r' c' => simp [flattenTile] at hbu; rcases hbu with ⟨rfl, rfl⟩; exact hu
      | horiz _ _ => simp [flattenTile] at hbu
      | sq _ _ => obtain ⟨_, _, h⟩ := 𝒞.mp hbu; cases h
    · intro ht
      obtain ⟨u, hu, hbu⟩ := hm.mpr ⟨.vert r c, ht, by simp [flattenTile]⟩
      cases u with
      | vert r' c' => simp [flattenTile] at hbu; rcases hbu with ⟨rfl, rfl⟩; exact hu
      | horiz _ _ => simp [flattenTile] at hbu
      | sq _ _ => obtain ⟨_, _, h⟩ := 𝒞.mp hbu; cases h
  | horiz r c =>
    have hm := 𝓁.mp hfl (.horiz r c)
    simp only [flatten2DSq, 𝒝] at hm
    constructor
    · intro ht
      obtain ⟨u, hu, hbu⟩ := hm.mp ⟨.horiz r c, ht, by simp [flattenTile]⟩
      cases u with
      | horiz r' c' => simp [flattenTile] at hbu; rcases hbu with ⟨rfl, rfl⟩; exact hu
      | vert _ _ => simp [flattenTile] at hbu
      | sq r' c' =>
        have hsq1 : Tile2DSq.sq r' c' ∈ T1 := (hsq r' c').mpr hu
        have heq := huniq T1 h1 (.horiz r c) ht (.sq r' c') hsq1 (.horiz r c) (by simp [flattenTile]) hbu
        cases heq
    · intro ht
      obtain ⟨u, hu, hbu⟩ := hm.mpr ⟨.horiz r c, ht, by simp [flattenTile]⟩
      cases u with
      | horiz r' c' => simp [flattenTile] at hbu; rcases hbu with ⟨rfl, rfl⟩; exact hu
      | vert _ _ => simp [flattenTile] at hbu
      | sq r' c' =>
        have hsq2 : Tile2DSq.sq r' c' ∈ T2 := (hsq r' c').mp hu
        have heq := huniq T2 h2 (.horiz r c) ht (.sq r' c') hsq2 (.horiz r c) (by simp [flattenTile]) hbu
        cases heq

private lemma a2DSq_narrow {k m n : ℕ} (hk : 2 ≤ k) (hkm : k < m) (hm2k : m < 2 * k) :
    (faultFree2DSq k m n).card =
      if n = k then 2 * m - 2 * k + 3
      else if k ∣ n ∧ 2 ≤ n / k then (m - k + 1) * (k + n / k - 3).choose (k - 2) * 2 ^ (n / k - 1)
      else 0 := by
  -- Partition `faultFree2DSq k m n` by `flatten2DSq k` into fibers over `U ∈ faultFree2D k m n`!
  have hfib_sum : (faultFree2DSq k m n).card =
      ∑ U ∈ faultFree2D k m n, ((faultFree2DSq k m n).filter fun T => flatten2DSq k T = U).card := by
    rw [← 𝓻]
    · congr 1; ext T; simp only [𝒝, 𝒢]
      constructor
      · intro hT; exact ⟨flatten2DSq k T, flatten_mem_faultFree2D hk hT, hT, rfl⟩
      · rintro ⟨_, _, hT, _⟩; exact hT
    · intro U1 _ U2 _ hne; rw [𝒦, 𝒣]; intro T h1 h2
      rw [𝒢] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  rw [hfib_sum]
  by_cases hnk : n = k
  · subst n; rw [if_pos rfl]
    obtain ⟨hset, hnotmem, hinj⟩ := faultFree2D_eq_k_class hk hkm hm2k
    rw [hset, 𝔋 hnotmem, 𝓱 (fun a _ b _ h => hinj h)]
    -- Fiber over `HallM k m` has card `m - k + 2` (0 squares OR 1 square at `r0 < m - k + 1`):
    have hfib_H : ((faultFree2DSq k m k).filter fun T => flatten2DSq k T = HallM k m).card = m - k + 2 := by
      let mkH : Option (Fin (m - k + 1)) → Finset (Tile2DSq k)
        | none => (𝒠 m).image fun r => Tile2DSq.horiz r 0
        | some r0 => insert (Tile2DSq.sq r0.val 0)
            (((𝒠 m).filter fun r => r < r0.val ∨ r0.val + k ≤ r).image fun r => Tile2DSq.horiz r 0)
      have hcard_opt : (𝒿 : Finset (Option (Fin (m - k + 1)))).card = m - k + 2 := by
        simp
      rw [← hcard_opt]
      symm
      refine 𝓵 (fun x _ => mkH x) ?_ ?_ ?_
      · intro x _
        rw [𝒢, mem_faultFree2DSq_iff (by omega) (by omega)]
        have hfl : flatten2DSq k (mkH x) = HallM k m := by
          cases x with
          | none =>
            ext u; simp only [mkH, flatten2DSq, HallM, 𝒝, 𝒞, 𝒜]
            constructor
            · rintro ⟨_, ⟨r, hr, rfl⟩, hu⟩; simp [flattenTile] at hu; exact ⟨r, hr, hu.symm⟩
            · rintro ⟨r, hr, rfl⟩; exact ⟨.horiz r 0, ⟨r, hr, rfl⟩, by simp [flattenTile]⟩
          | some r0 =>
            ext u; simp only [mkH, flatten2DSq, HallM, 𝒝, 𝒳, 𝒞, 𝒢, 𝒜]
            constructor
            · rintro ⟨_, rfl | ⟨r, ⟨hr, _⟩, rfl⟩, hu⟩
              · obtain ⟨d, hd, rfl⟩ := 𝒞.mp hu; rw [𝒜] at hd; have := r0.isLt; exact ⟨r0.val + d, by omega, rfl⟩
              · simp [flattenTile] at hu; exact ⟨r, hr, hu.symm⟩
            · rintro ⟨r, hr, rfl⟩
              by_cases hin : r0.val ≤ r ∧ r < r0.val + k
              · exact ⟨.sq r0.val 0, Or.inl rfl, 𝒞.mpr ⟨r - r0.val, 𝒜.mpr (by omega), by simp [𝒰 hin.1]⟩⟩
              · exact ⟨.horiz r 0, Or.inr ⟨r, ⟨hr, by omega⟩, rfl⟩, by simp [flattenTile]⟩
        have htile : IsTiling2DSq k m k (mkH x) := by
          refine ⟨?_, ?_⟩
          · intro t1 ht1 t2 ht2 hne
            cases x with
            | none =>
              obtain ⟨r1, _, rfl⟩ := 𝒞.mp ht1
              obtain ⟨r2, _, rfl⟩ := 𝒞.mp ht2
              rw [𝒦, 𝒣]; intro p hp1 hp2
              rw [mem_cells2DSq_iff] at hp1 hp2; exact hne (by rw [hp1.1.symm.trans hp2.1])
            | some r0 =>
              rw [𝓋, 𝒳] at ht1 ht2
              rw [𝒦, 𝒣]; intro p hp1 hp2
              rcases ht1 with rfl | h1 <;> rcases ht2 with rfl | h2
              · exact hne rfl
              · obtain ⟨r2, hr2, rfl⟩ := 𝒞.mp h2; rw [𝒢] at hr2
                rw [mem_cells2DSq_iff] at hp1 hp2; omega
              · obtain ⟨r1, hr1, rfl⟩ := 𝒞.mp h1; rw [𝒢] at hr1
                rw [mem_cells2DSq_iff] at hp1 hp2; omega
              · obtain ⟨r1, _, rfl⟩ := 𝒞.mp h1; obtain ⟨r2, _, rfl⟩ := 𝒞.mp h2
                rw [mem_cells2DSq_iff] at hp1 hp2; exact hne (by rw [hp1.1.symm.trans hp2.1])
          · rw [← 𝒸 rfl (fun t _ => cells_flattenTile t), ← 𝒵]
            change (flatten2DSq k (mkH x)).biUnion (cells2D k) = _
            rw [hfl]
            have hH := (HallM_mem_faultFree hk hkm).1
            rw [mem_faultFree2D_iff (by omega) (by omega)] at hH
            exact hH.1.2
        have hp := flatten_preserves_tiling_and_faults hk htile
        have hH := (HallM_mem_faultFree hk hkm).1
        rw [mem_faultFree2D_iff (by omega) (by omega)] at hH
        exact ⟨⟨htile, fun a ha1 ha2 hns => hH.2 a ha1 ha2 (hfl ▸ (hp.2 a).mpr hns)⟩, hfl⟩
      · intro x1 _ x2 _ heq
        cases x1 with
        | none =>
          cases x2 with
          | none => rfl
          | some r2 =>
            have hsq : Tile2DSq.sq r2.val 0 ∈ mkH none := by rw [heq]; exact 𝓳 _ _
            obtain ⟨_, _, h⟩ := 𝒞.mp hsq; cases h
        | some r1 =>
          cases x2 with
          | none =>
            have hsq : Tile2DSq.sq r1.val 0 ∈ mkH none := by rw [← heq]; exact 𝓳 _ _
            obtain ⟨_, _, h⟩ := 𝒞.mp hsq; cases h
          | some r2 =>
            have hsq : Tile2DSq.sq r1.val 0 ∈ mkH (some r2) := by rw [← heq]; exact 𝓳 _ _
            rcases 𝒳.mp hsq with h | h
            · injection h with hr; exact congrArg some (Fin.ext hr)
            · obtain ⟨_, _, h'⟩ := 𝒞.mp h; cases h'
      · intro T hT
        rw [𝒢, mem_faultFree2DSq_iff (by omega) (by omega)] at hT
        obtain ⟨⟨hTile, _⟩, hfl⟩ := hT
        by_cases hex : ∃ r0 c0, Tile2DSq.sq r0 c0 ∈ T
        · obtain ⟨r0, c0, hsqT⟩ := hex
          have hc0 : c0 = 0 := by
            have hu : Tile2D.horiz r0 c0 ∈ HallM k m := hfl ▸ 𝒝.mpr ⟨_, hsqT, 𝒞.mpr ⟨0, 𝒜.mpr (by omega), by simp⟩⟩
            obtain ⟨_, _, heq⟩ := 𝒞.mp hu; injection heq with _ hc; exact hc.symm
          subst hc0
          have hr0 : r0 ≤ m - k := by
            have htop : (r0 + (k - 1), 0) ∈ 𝒠 m ×ˢ 𝒠 k :=
              hTile.2 ▸ 𝒝.mpr ⟨_, hsqT, by rw [mem_cells2DSq_iff]; omega⟩
            rw [𝒡, 𝒜] at htop; omega
          have huniq_sq : ∀ r1 c1, Tile2DSq.sq r1 c1 ∈ T → r1 = r0 ∧ c1 = 0 := by
            intro r1 c1 hsq1
            have hc1 : c1 = 0 := by
              have hu : Tile2D.horiz r1 c1 ∈ HallM k m := hfl ▸ 𝒝.mpr ⟨_, hsq1, 𝒞.mpr ⟨0, 𝒜.mpr (by omega), by simp⟩⟩
              obtain ⟨_, _, heq⟩ := 𝒞.mp hu; injection heq with _ hc; exact hc.symm
            subst hc1
            refine ⟨?_, rfl⟩
            by_contra hne
            have hr1 : r1 + (k - 1) < m := by
              have htop : (r1 + (k - 1), 0) ∈ 𝒠 m ×ˢ 𝒠 k :=
                hTile.2 ▸ 𝒝.mpr ⟨_, hsq1, by rw [mem_cells2DSq_iff]; omega⟩
              exact 𝒜.mp (𝒡.mp htop).1
            exact 𝒣.mp (hTile.1 hsq1 hsqT (fun h => hne (by injection h)))
              (show (max r1 r0, 0) ∈ cells2DSq k (.sq r1 0) by rw [mem_cells2DSq_iff]; omega)
              (show (max r1 r0, 0) ∈ cells2DSq k (.sq r0 0) by rw [mem_cells2DSq_iff]; omega)
          refine ⟨some ⟨r0, by omega⟩, 𝓢 _, ?_⟩
          have hmk_fl : flatten2DSq k (mkH (some ⟨r0, by omega⟩)) = HallM k m := by
            ext u; simp only [mkH, flatten2DSq, HallM, 𝒝, 𝒳, 𝒞, 𝒢, 𝒜]
            constructor
            · rintro ⟨_, rfl | ⟨r, ⟨hr, _⟩, rfl⟩, hu⟩
              · obtain ⟨d, hd, rfl⟩ := 𝒞.mp hu; rw [𝒜] at hd; exact ⟨r0 + d, by omega, rfl⟩
              · simp [flattenTile] at hu; exact ⟨r, hr, hu.symm⟩
            · rintro ⟨r, hr, rfl⟩
              by_cases hin : r0 ≤ r ∧ r < r0 + k
              · exact ⟨.sq r0 0, Or.inl rfl, 𝒞.mpr ⟨r - r0, 𝒜.mpr (by omega), by simp [𝒰 hin.1]⟩⟩
              · exact ⟨.horiz r 0, Or.inr ⟨r, ⟨hr, by omega⟩, rfl⟩, by simp [flattenTile]⟩
          have hmk_tile : IsTiling2DSq k m k (mkH (some ⟨r0, by omega⟩)) := by
            refine ⟨?_, ?_⟩
            · intro t1 ht1 t2 ht2 hne
              rw [𝓋, 𝒳] at ht1 ht2
              rw [𝒦, 𝒣]; intro p hp1 hp2
              rcases ht1 with rfl | h1 <;> rcases ht2 with rfl | h2
              · exact hne rfl
              · obtain ⟨r2, hr2, rfl⟩ := 𝒞.mp h2; rw [𝒢] at hr2; rw [mem_cells2DSq_iff] at hp1 hp2; omega
              · obtain ⟨r1, hr1, rfl⟩ := 𝒞.mp h1; rw [𝒢] at hr1; rw [mem_cells2DSq_iff] at hp1 hp2; omega
              · obtain ⟨r1, _, rfl⟩ := 𝒞.mp h1; obtain ⟨r2, _, rfl⟩ := 𝒞.mp h2
                rw [mem_cells2DSq_iff] at hp1 hp2; exact hne (by rw [hp1.1.symm.trans hp2.1])
            · rw [← 𝒸 rfl (fun t _ => cells_flattenTile t), ← 𝒵]
              change (flatten2DSq k (mkH (some ⟨r0, by omega⟩))).biUnion (cells2D k) = _
              rw [hmk_fl]
              have hH := (HallM_mem_faultFree hk hkm).1
              rw [mem_faultFree2D_iff (by omega) (by omega)] at hH
              exact hH.1.2
          exact sq_fiber_ext hk hmk_tile hTile (hmk_fl.trans hfl.symm) fun r c => by
            simp only [mkH, 𝒳, 𝒞]
            constructor
            · rintro (h | ⟨_, _, h⟩)
              · injection h with hr hc; rw [hr, hc]; exact hsqT
              · cases h
            · intro hs; obtain ⟨rfl, rfl⟩ := huniq_sq r c hs; exact Or.inl rfl
        · push Not at hex
          refine ⟨none, 𝓢 _, ?_⟩
          have hmk_fl : flatten2DSq k (mkH none) = HallM k m := by
            ext u; simp only [mkH, flatten2DSq, HallM, 𝒝, 𝒞, 𝒜]
            constructor
            · rintro ⟨_, ⟨r, hr, rfl⟩, hu⟩; simp [flattenTile] at hu; exact ⟨r, hr, hu.symm⟩
            · rintro ⟨r, hr, rfl⟩; exact ⟨.horiz r 0, ⟨r, hr, rfl⟩, by simp [flattenTile]⟩
          have hmk_tile : IsTiling2DSq k m k (mkH none) := by
            refine ⟨?_, ?_⟩
            · intro t1 ht1 t2 ht2 hne
              obtain ⟨r1, _, rfl⟩ := 𝒞.mp ht1; obtain ⟨r2, _, rfl⟩ := 𝒞.mp ht2
              rw [𝒦, 𝒣]; intro p hp1 hp2
              rw [mem_cells2DSq_iff] at hp1 hp2; exact hne (by rw [hp1.1.symm.trans hp2.1])
            · rw [← 𝒸 rfl (fun t _ => cells_flattenTile t), ← 𝒵]
              change (flatten2DSq k (mkH none)).biUnion (cells2D k) = _
              rw [hmk_fl]
              have hH := (HallM_mem_faultFree hk hkm).1
              rw [mem_faultFree2D_iff (by omega) (by omega)] at hH
              exact hH.1.2
          exact sq_fiber_ext hk hmk_tile hTile (hmk_fl.trans hfl.symm) fun r c => by
            simp only [mkH, 𝒞]
            exact ⟨(by rintro ⟨_, _, h⟩; cases h), fun hs => absurd hs (hex r c)⟩
    -- Fiber over each `VblockM k m r0` has card `1` (no `.sq` fits because `m - k < k` outer rows)!
    have hfib_V : ∀ r0 ∈ 𝒠 (m - k + 1),
        ((faultFree2DSq k m k).filter fun T => flatten2DSq k T = VblockM k m r0).card = 1 := by
      intro r0 hr0
      rw [𝒜] at hr0
      let liftV : Finset (Tile2DSq k) := (VblockM k m r0).image fun t => match t with
        | .horiz r c => .horiz r c | .vert r c => .vert r c
      have hflV : flatten2DSq k liftV = VblockM k m r0 := by
        ext u; simp only [liftV, flatten2DSq, 𝒝, 𝒞]
        constructor
        · rintro ⟨_, ⟨t, ht, rfl⟩, hu⟩; cases t <;> simp [flattenTile] at hu <;> rwa [hu]
        · intro hu; exact ⟨_, ⟨u, hu, rfl⟩, by cases u <;> simp [flattenTile]⟩
      have htileV : IsTiling2DSq k m k liftV := by
        have hV := (VblockM_mem_faultFree hk hkm (show r0 ≤ m - k by omega)).1
        rw [mem_faultFree2D_iff (by omega) (by omega)] at hV
        refine ⟨?_, ?_⟩
        · intro t1 ht1 t2 ht2 hne
          obtain ⟨u1, hu1, rfl⟩ := 𝒞.mp ht1
          obtain ⟨u2, hu2, rfl⟩ := 𝒞.mp ht2
          have hd := hV.1.1 hu1 hu2 (fun h => hne (by rw [h]))
          rw [𝒦, 𝒣]; intro p hp1 hp2
          exact 𝒣.mp hd
            (by cases u1 <;> simpa [mem_cells2D_iff, mem_cells2DSq_iff] using hp1)
            (by cases u2 <;> simpa [mem_cells2D_iff, mem_cells2DSq_iff] using hp2)
        · rw [← 𝒸 rfl (fun t _ => cells_flattenTile t), ← 𝒵]
          change (flatten2DSq k liftV).biUnion (cells2D k) = _; rw [hflV]; exact hV.1.2
      have hsetV : (faultFree2DSq k m k).filter (fun T => flatten2DSq k T = VblockM k m r0) = {liftV} := by
        ext T; rw [𝒢, 𝒤, mem_faultFree2DSq_iff (by omega) (by omega)]
        constructor
        · rintro ⟨⟨hTile, _⟩, hfl⟩
          have hnosq : ∀ r c, Tile2DSq.sq r c ∉ T := by
            intro r c hsq
            -- `[r, r + k)` intersects `[r0, r0 + k)` at `max r r0`, which must be `horiz (max r r0) c ∈ VblockM`, impossible!
            have hr_bnd : r + (k - 1) < m := by
              have htop : (r + (k - 1), c) ∈ 𝒠 m ×ˢ 𝒠 k := hTile.2 ▸ 𝒝.mpr ⟨_, hsq, by rw [mem_cells2DSq_iff]; omega⟩
              exact 𝒜.mp (𝒡.mp htop).1
            have hmax_in : r ≤ max r r0 ∧ max r r0 < r + k ∧ r0 ≤ max r r0 ∧ max r r0 < r0 + k := by omega
            have hmem : Tile2D.horiz (max r r0) c ∈ VblockM k m r0 := hfl ▸ 𝒝.mpr
              ⟨_, hsq, 𝒞.mpr ⟨max r r0 - r, 𝒜.mpr (by omega), by simp [𝒰 hmax_in.1]⟩⟩
            simp only [VblockM, outerHorizTiles, 𝒥, 𝒝, 𝒢, 𝒞] at hmem
            rcases hmem with ⟨r', ⟨_, ho⟩, _, _, heq⟩ | ⟨_, _, h⟩
            · injection heq with hr'; omega
            · cases h
          exact sq_fiber_ext hk hTile htileV (hfl.trans hflV.symm) fun r c => by
            refine ⟨fun h => absurd h (hnosq r c), fun h => ?_⟩
            obtain ⟨u, _, hu⟩ := 𝒞.mp h; cases u <;> cases hu
        · rintro rfl
          have hV := (VblockM_mem_faultFree hk hkm (show r0 ≤ m - k by omega)).1
          rw [mem_faultFree2D_iff (by omega) (by omega)] at hV
          have hp := flatten_preserves_tiling_and_faults hk htileV
          exact ⟨⟨htileV, fun a ha1 ha2 hns => hV.2 a ha1 ha2 (hflV ▸ (hp.2 a).mpr hns)⟩, hflV⟩
      rw [hsetV, 𝓈]
    rw [hfib_H, 𝒩 rfl hfib_V, 𝒱, 𝒷, smul_eq_mul, mul_one]
    omega
  · rw [if_neg hnk]
    by_cases hlt : n < k
    · have hemp := faultFree2D_lt_k hk hkm hm2k hlt
      have hnc : ¬ (k ∣ n ∧ 2 ≤ n / k) := by rintro ⟨_, h2⟩; have : n / k = 0 := 𝔒 hlt; omega
      rw [if_neg hnc, hemp, 𝔍]
    · by_cases hdvd : k ∣ n
      · obtain ⟨ℓ, rfl⟩ := hdvd
        have hℓ2 : 2 ≤ ℓ := by
          rcases ℓ with _ | _ | ℓ'
          · omega
          · simp at hnk
          · omega
        have hdiv : (k * ℓ) / k = ℓ := 𝒬 ℓ (by omega)
        have hc : k ∣ k * ℓ ∧ 2 ≤ (k * ℓ) / k := ⟨dvd_mul_right k ℓ, by omega⟩
        rw [if_pos hc, hdiv]
        obtain ⟨hset, hinj⟩ := narrowFFOfData_bij hk hkm hm2k hℓ2
        rw [← 𝔉] at hinj
        rw [hset, 𝓱 (fun a ha b hb h => hinj ha hb h)]
        -- Every fiber over `narrowFFOfData k m ℓ r0 s` has card `2 ^ (ℓ - 1)`!
        have hfib_U : ∀ p ∈ (𝒿 : Finset (Fin (m - k + 1))) ×ˢ
            𝓐 (k - 2) (𝒿 : Finset (Fin (k + ℓ - 3))),
            ((faultFree2DSq k m (k * ℓ)).filter fun T => flatten2DSq k T = narrowFFOfData k m ℓ p.1 p.2).card =
              2 ^ (ℓ - 1) := by
          rintro ⟨r0, s⟩ hp
          rw [𝒡, 𝓲] at hp
          have hsc : s.card = k - 2 := hp.2.2
          have hEnd := slotCol_end hk hℓ2 hsc
          let F : Finset ℕ := (𝒠 (k + ℓ - 1)).filter fun idx => slotIsVert k ℓ s idx = false
          have hFcard : F.card = ℓ - 1 := by
            have hadd := 𝓍 (s := 𝒠 (k + ℓ - 1))
              (p := fun i => slotIsVert k ℓ s i = true)
            have hflt : (𝒠 (k + ℓ - 1)).filter (fun i => ¬ slotIsVert k ℓ s i = true) = F := by
              ext i; simp only [F, 𝒢]; cases slotIsVert k ℓ s i <;> simp
            have hsum_v : slotCol k ℓ s (k + ℓ - 1) =
                ((𝒠 (k + ℓ - 1)).filter fun i => slotIsVert k ℓ s i = true).card +
                F.card * k := by
              unfold slotCol
              rw [← 𝓒 (𝒠 (k + ℓ - 1)) (fun i => slotIsVert k ℓ s i = true)]
              have h1 : (∑ i ∈ (𝒠 (k + ℓ - 1)).filter (fun i => slotIsVert k ℓ s i = true),
                  if slotIsVert k ℓ s i then 1 else k) =
                  ((𝒠 (k + ℓ - 1)).filter fun i => slotIsVert k ℓ s i = true).card := by
                rw [𝒩 rfl (fun i hi => by rw [if_pos (𝒢.mp hi).2]), 𝒱, smul_eq_mul, mul_one]
              rw [h1, hflt, 𝒩 rfl (fun i hi => by rw [if_neg (by rw [(𝒢.mp hi).2]; decide)]), 𝒱, smul_eq_mul]
            rw [hflt, 𝒷] at hadd
            rw [hEnd.1] at hsum_v
            have hmul : F.card * (k - 1) = (ℓ - 1) * (k - 1) := by
              zify [show 1 ≤ k by omega, show 1 ≤ ℓ by omega, show 1 ≤ k + ℓ by omega] at hsum_v hadd ⊢
              linarith
            exact 𝓮 (by omega) hmul
          -- Bijection `B ∈ F.powerset ↦ liftB B` replacing the `k` horiz tiles at each `idx ∈ B` by `.sq r0 (slotCol idx)`!
          let liftB : Finset ℕ → Finset (Tile2DSq k) := fun B =>
            ((outerHorizTiles k m ℓ r0.val).image fun t => match t with | .horiz r c => .horiz r c | .vert r c => .vert r c) ∪
            (𝒠 (k + ℓ - 1)).biUnion fun idx =>
              let c := slotCol k ℓ s idx
              if slotIsVert k ℓ s idx then {.vert r0.val c}
              else if idx ∈ B then {.sq r0.val c}
              else (𝒠 k).image fun d => .horiz (r0.val + d) c
          have hfl_B : ∀ B ⊆ F, flatten2DSq k (liftB B) = narrowFFOfData k m ℓ r0 s := by
            intro B hBF
            ext u
            simp only [liftB, flatten2DSq, narrowFFOfData, stripTilesOfSlots, 𝒝, 𝒥, 𝒞, 𝒜]
            constructor
            · rintro ⟨t, ⟨w, hw, rfl⟩ | ⟨idx, hidx, hti⟩, hu⟩
              · left; cases w <;> simp [flattenTile] at hu <;> rwa [hu]
              · right; refine ⟨idx, hidx, ?_⟩
                split_ifs at hti with hvi hB
                · rw [𝒤] at hti; subst hti; rw [if_pos hvi]; simpa [flattenTile] using hu
                · rw [𝒤] at hti; subst hti; rw [if_neg hvi]; exact hu
                · obtain ⟨d, hd, rfl⟩ := 𝒞.mp hti; rw [if_neg hvi]
                  simp [flattenTile] at hu; subst hu; exact 𝒞.mpr ⟨d, hd, rfl⟩
            · rintro (ho | ⟨idx, hidx, hti⟩)
              · cases u with
                | horiz r c => exact ⟨.horiz r c, Or.inl ⟨.horiz r c, ho, rfl⟩, by simp [flattenTile]⟩
                | vert r c => exact ⟨.vert r c, Or.inl ⟨.vert r c, ho, rfl⟩, by simp [flattenTile]⟩
              · split_ifs at hti with hvi
                · rw [𝒤] at hti; subst hti
                  exact ⟨.vert r0.val (slotCol k ℓ s idx), Or.inr ⟨idx, hidx, by rw [if_pos hvi]; exact 𝒻 _⟩, by simp [flattenTile]⟩
                · obtain ⟨d, hd, rfl⟩ := 𝒞.mp hti
                  by_cases hB : idx ∈ B
                  · exact ⟨.sq r0.val (slotCol k ℓ s idx), Or.inr ⟨idx, hidx, by rw [if_neg hvi, if_pos hB]; exact 𝒻 _⟩,
                      𝒞.mpr ⟨d, hd, rfl⟩⟩
                  · exact ⟨.horiz (r0.val + d) (slotCol k ℓ s idx),
                      Or.inr ⟨idx, hidx, by rw [if_neg hvi, if_neg hB]; exact 𝒞.mpr ⟨d, hd, rfl⟩⟩, by simp [flattenTile]⟩
          have htile_B : ∀ B ⊆ F, IsTiling2DSq k m (k * ℓ) (liftB B) := by
            intro B hBF
            have hUff := (narrowFFOfData_props hk hkm hm2k hℓ2 r0 hsc).1
            rw [mem_faultFree2D_iff (by omega) (by nlinarith)] at hUff
            refine ⟨?_, ?_⟩
            · intro t1 ht1 t2 ht2 hne
              rw [𝒦, 𝒣]; intro p hp1 hp2
              rw [← cells_flattenTile t1, 𝒝] at hp1
              rw [← cells_flattenTile t2, 𝒝] at hp2
              obtain ⟨u1, hu1, hp1'⟩ := hp1; obtain ⟨u2, hu2, hp2'⟩ := hp2
              have hu1U : u1 ∈ narrowFFOfData k m ℓ r0 s := hfl_B B hBF ▸ 𝒝.mpr ⟨t1, ht1, hu1⟩
              have hu2U : u2 ∈ narrowFFOfData k m ℓ r0 s := hfl_B B hBF ▸ 𝒝.mpr ⟨t2, ht2, hu2⟩
              by_cases hu12 : u1 = u2
              · subst hu12
                -- Show `t1 = t2` from having a common flattened tile `u1`:
                have hloc : ∀ t ∈ liftB B, u1 ∈ flattenTile k t →
                    (u1.row < r0.val ∨ r0.val + k ≤ u1.row → t = match u1 with | .horiz r c => .horiz r c | .vert r c => .vert r c) ∧
                    (r0.val ≤ u1.row ∧ u1.row < r0.val + k →
                      ∃ idx < k + ℓ - 1, slotCol k ℓ s idx = u1.col ∧
                        t ∈ (if slotIsVert k ℓ s idx then ({.vert r0.val (slotCol k ℓ s idx)} : Finset (Tile2DSq k))
                             else if idx ∈ B then {.sq r0.val (slotCol k ℓ s idx)}
                             else (𝒠 k).image fun d => .horiz (r0.val + d) (slotCol k ℓ s idx))) := by
                  intro t ht hu
                  rw [𝒥] at ht
                  rcases ht with ho | hi
                  · obtain ⟨w, hw, rfl⟩ := 𝒞.mp ho
                    have hw_out : w.row < r0.val ∨ r0.val + k ≤ w.row := by
                      simp only [outerHorizTiles, 𝒝, 𝒢, 𝒞] at hw
                      rcases hw with ⟨r, ⟨_, ho'⟩, _, _, rfl⟩; exact ho'
                    have hwu : w = u1 := by cases w <;> simp [flattenTile] at hu <;> exact hu.symm
                    subst hwu; exact ⟨fun _ => by cases w <;> rfl, fun h => by omega⟩
                  · obtain ⟨idx, hidx, hti⟩ := 𝒝.mp hi
                    rw [𝒜] at hidx
                    have hrc : r0.val ≤ u1.row ∧ u1.row < r0.val + k ∧ u1.col = slotCol k ℓ s idx := by
                      split_ifs at hti
                      · rw [𝒤] at hti; subst hti; simp [flattenTile] at hu; subst hu; simp [Tile2D.row, Tile2D.col]; omega
                      · rw [𝒤] at hti; subst hti; obtain ⟨d, hd, rfl⟩ := 𝒞.mp hu
                        rw [𝒜] at hd; simp [Tile2D.row, Tile2D.col]; omega
                      · obtain ⟨d, hd, rfl⟩ := 𝒞.mp hti; rw [𝒜] at hd
                        simp [flattenTile] at hu; subst hu; simp [Tile2D.row, Tile2D.col]; omega
                    exact ⟨fun h => by omega, fun _ => ⟨idx, hidx, hrc.2.2.symm, hti⟩⟩
                have hl1 := hloc t1 ht1 hu1; have hl2 := hloc t2 ht2 hu2
                by_cases hin : r0.val ≤ u1.row ∧ u1.row < r0.val + k
                · obtain ⟨i1, _, hc1, ht1'⟩ := hl1.2 hin
                  obtain ⟨i2, _, hc2, ht2'⟩ := hl2.2 hin
                  have hi12 : i1 = i2 := (slotCol_strictMono hk s).injective (hc1.trans hc2.symm)
                  subst hi12
                  split_ifs at ht1' ht2'
                  · rw [𝒤] at ht1' ht2'; exact hne (ht1'.trans ht2'.symm)
                  · rw [𝒤] at ht1' ht2'; exact hne (ht1'.trans ht2'.symm)
                  · obtain ⟨d1, _, rfl⟩ := 𝒞.mp ht1'; obtain ⟨d2, _, rfl⟩ := 𝒞.mp ht2'
                    simp [flattenTile] at hu1 hu2; rw [hu1] at hu2; exact hne (by injection hu2 with h1 h2; rw [h1, h2])
                · exact hne ((hl1.1 (by omega)).trans (hl2.1 (by omega)).symm)
              · exact 𝒣.mp (hUff.1.1 hu1U hu2U hu12) hp1' hp2'
            · rw [← 𝒸 rfl (fun t _ => cells_flattenTile t), ← 𝒵]
              change (flatten2DSq k (liftB B)).biUnion (cells2D k) = _; rw [hfl_B B hBF]; exact hUff.1.2
          rw [← hFcard, ← 𝔰]
          symm
          refine 𝓵 (fun B _ => liftB B) ?_ ?_ ?_
          · intro B hB
            rw [𝒾] at hB
            rw [𝒢, mem_faultFree2DSq_iff (by omega) (by nlinarith)]
            have hUff := (narrowFFOfData_props hk hkm hm2k hℓ2 r0 hsc).1
            rw [mem_faultFree2D_iff (by omega) (by nlinarith)] at hUff
            have hp := flatten_preserves_tiling_and_faults hk (htile_B B hB)
            exact ⟨⟨htile_B B hB, fun a ha1 ha2 hns => hUff.2 a ha1 ha2 (hfl_B B hB ▸ (hp.2 a).mpr hns)⟩, hfl_B B hB⟩
          · intro B1 hB1 B2 hB2 heq
            rw [𝒾] at hB1 hB2
            ext idx
            have hiff : ∀ B ⊆ F, idx ∈ B ↔ Tile2DSq.sq r0.val (slotCol k ℓ s idx) ∈ liftB B := by
              intro B hBF
              constructor
              · intro hidx
                have hF := 𝒢.mp (hBF hidx)
                rw [𝒜] at hF
                exact 𝒪 _ (𝒝.mpr ⟨idx, 𝒜.mpr hF.1,
                  by rw [if_neg (by rw [hF.2]; decide), if_pos hidx]; exact 𝒻 _⟩)
              · intro hsq
                rcases 𝒥.mp hsq with ho | hi
                · obtain ⟨w, _, hw⟩ := 𝒞.mp ho; cases w <;> cases hw
                · obtain ⟨j, _, htj⟩ := 𝒝.mp hi
                  split_ifs at htj with hv hB
                  · rw [𝒤] at htj; cases htj
                  · rw [𝒤] at htj; injection htj with _ hc
                    have hj : j = idx := (slotCol_strictMono hk s).injective hc.symm
                    rwa [← hj]
                  · obtain ⟨_, _, h⟩ := 𝒞.mp htj; cases h
            rw [hiff B1 hB1, heq, ← hiff B2 hB2]
          · intro T hT
            rw [𝒢, mem_faultFree2DSq_iff (by omega) (by nlinarith)] at hT
            obtain ⟨⟨hTile, _⟩, hfl⟩ := hT
            -- Every `.sq r c ∈ T` must have `r = r0` and `c = slotCol idx` for some `idx ∈ F`!
            have hsq_char : ∀ r c, Tile2DSq.sq r c ∈ T → r = r0.val ∧ ∃ idx ∈ F, c = slotCol k ℓ s idx := by
              intro r c hsq
              have hr_bnd : r + (k - 1) < m := by
                have htop : (r + (k - 1), c) ∈ 𝒠 m ×ˢ 𝒠 (k * ℓ) := hTile.2 ▸ 𝒝.mpr ⟨_, hsq, by rw [mem_cells2DSq_iff]; omega⟩
                exact 𝒜.mp (𝒡.mp htop).1
              have hmax_in : r ≤ max r r0.val ∧ max r r0.val < r + k ∧ r0.val ≤ max r r0.val ∧ max r r0.val < r0.val + k := by omega
              have hmem_in : Tile2D.horiz (max r r0.val) c ∈ narrowFFOfData k m ℓ r0 s :=
                hfl ▸ 𝒝.mpr ⟨_, hsq, 𝒞.mpr ⟨max r r0.val - r, 𝒜.mpr (by omega), by simp [𝒰 hmax_in.1]⟩⟩
              -- Extract `idx ∈ F` with `c = slotCol idx` from `hmem_in`:
              have hex_idx : ∃ idx ∈ F, c = slotCol k ℓ s idx := by
                rcases 𝒥.mp hmem_in with ho | hi
                · simp only [outerHorizTiles, 𝒝, 𝒢, 𝒞] at ho
                  rcases ho with ⟨r', ⟨_, ho'⟩, _, _, heq⟩; injection heq with hr'; omega
                · obtain ⟨idx, hidx, hti⟩ := 𝒝.mp hi
                  rw [𝒜] at hidx
                  split_ifs at hti with hv
                  · rw [𝒤] at hti; cases hti
                  · obtain ⟨d, _, heq⟩ := 𝒞.mp hti
                    injection heq with _ hc
                    have hfls : slotIsVert k ℓ s idx = false := by cases h : slotIsVert k ℓ s idx; rfl; exact absurd h hv
                    exact ⟨idx, 𝒢.mpr ⟨𝒜.mpr hidx, hfls⟩, hc.symm⟩
              obtain ⟨idx, hidxF, hc_eq⟩ := hex_idx
              -- By `slotCol_end`, `¬ (k ∣ c)`, so `r` CANNOT contain any outer row (which only has `c = j * k`), hence `r = r0`!
              have hndvd : ¬ (k ∣ c) := by
                have hFm := 𝒢.mp hidxF
                obtain ⟨v, h, hv1, hv2, hcol, _⟩ := hEnd.2 idx (𝒜.mp hFm.1) hFm.2
                rw [hc_eq, hcol]; intro ⟨q, hq⟩
                have hmod := congrArg (· % k) hq
                rw [Nat.mul_mod_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmod
                omega
              have hreq : r = r0.val := by
                by_contra hne
                have hex_o : ∃ ro, r ≤ ro ∧ ro < r + k ∧ (ro < r0.val ∨ r0.val + k ≤ ro) := by
                  by_cases hlt' : r < r0.val; · exact ⟨r, le_rfl, by omega, Or.inl hlt'⟩
                  · exact ⟨r + k - 1, by omega, by omega, Or.inr (by omega)⟩
                obtain ⟨ro, hro1, hro2, hro_out⟩ := hex_o
                have hmem_o : Tile2D.horiz ro c ∈ narrowFFOfData k m ℓ r0 s :=
                  hfl ▸ 𝒝.mpr ⟨_, hsq, 𝒞.mpr ⟨ro - r, 𝒜.mpr (by omega), by simp [𝒰 hro1]⟩⟩
                rcases 𝒥.mp hmem_o with ho | hi
                · simp only [outerHorizTiles, 𝒝, 𝒞] at ho
                  rcases ho with ⟨_, _, j, _, heq⟩; injection heq with _ hc'
                  exact hndvd ⟨j, by rw [← hc', mul_comm]⟩
                · obtain ⟨i', _, hti⟩ := 𝒝.mp hi
                  split_ifs at hti
                  · rw [𝒤] at hti; cases hti
                  · obtain ⟨d, hd, heq⟩ := 𝒞.mp hti
                    rw [𝒜] at hd; injection heq with hr'; omega
              exact ⟨hreq, idx, hidxF, hc_eq⟩
            let B : Finset ℕ := F.filter fun idx => Tile2DSq.sq r0.val (slotCol k ℓ s idx) ∈ T
            have hBF : B ⊆ F := 𝓷 _ _
            refine ⟨B, 𝒾.mpr hBF, ?_⟩
            exact sq_fiber_ext hk (htile_B B hBF) hTile ((hfl_B B hBF).trans hfl.symm) fun r c => by
              constructor
              · intro hsq
                rcases 𝒥.mp hsq with ho | hi
                · obtain ⟨w, _, hw⟩ := 𝒞.mp ho; cases w <;> cases hw
                · obtain ⟨j, _, htj⟩ := 𝒝.mp hi
                  split_ifs at htj with hv hB
                  · rw [𝒤] at htj; cases htj
                  · rw [𝒤] at htj; injection htj with hr hc
                    subst hr; subst hc; exact (𝒢.mp hB).2
                  · obtain ⟨_, _, h⟩ := 𝒞.mp htj; cases h
              · intro hsq
                obtain ⟨rfl, idx, hidxF, rfl⟩ := hsq_char r c hsq
                have hidxB : idx ∈ B := 𝒢.mpr ⟨hidxF, hsq⟩
                have hFm := 𝒢.mp hidxF
                exact 𝒪 _ (𝒝.mpr ⟨idx, hFm.1,
                  by rw [if_neg (by rw [hFm.2]; decide), if_pos hidxB]; exact 𝒻 _⟩)
        rw [𝒩 rfl hfib_U, 𝒱, 𝓑, 𝓏, 𝓎, 𝓯, 𝓏, 𝓎, smul_eq_mul]
      · have hemp : faultFree2D k m n = ∅ := by
          rw [𝒶]
          intro T hT
          obtain ⟨_, _, _, _, hkd, _⟩ := lemma24_structure hk hkm hm2k (by omega) hT
          exact hdvd hkd
        have hnc : ¬ (k ∣ n ∧ 2 ≤ n / k) := fun h => hdvd h.1
        rw [if_neg hnc, hemp, 𝔍]

private lemma theorem33_gf (k m : ℕ) (hk : 2 ≤ k) (hkm : k < m) (hm2k : m < 2 * k) :
    (((1 - (2 : ℚ) • X ^ k : PowerSeries ℚ) ^ (k - 1) *
        (1 - (((m - k + 2 : ℕ) : ℚ) • (X ^ k : PowerSeries ℚ)))) -
      (((m - k + 1 : ℕ) : ℚ) • (X ^ k : PowerSeries ℚ))) *
      PowerSeries.mk (fun n => (h3D k m n : ℚ)) =
      (1 - (2 : ℚ) • X ^ k : PowerSeries ℚ) ^ (k - 1) := by
  have hH_eq : PowerSeries.mk (fun n => (h3D k m n : ℚ)) =
      PowerSeries.mk (fun n => ((tilings2DSq k m n).card : ℚ)) := by
    ext n; simp [h3D_eq_tilings2DSq k m n hk hm2k]
  rw [hH_eq]
  have h1 := one_sub_mul_eq_one_of_rec (R := ℚ)
    (fun n => ((faultFree2DSq k m n).card : ℚ))
    (fun n => ((tilings2DSq k m n).card : ℚ))
    (by simp [faultFree2DSq])
    (by simp [tilings2DSq_zero k m (by omega)])
    (fun n hn => by exact_mod_cast lemma21_decomp_sq (k := k) (m := m) (by omega) hn)
  let G : PowerSeries ℚ := PowerSeries.mk fun n =>
    if k ∣ n then ((n / k + (k - 2)).choose (k - 2) : ℚ) * (2 : ℚ) ^ (n / k) else 0
  have hA : PowerSeries.mk (fun n => ((faultFree2DSq k m n).card : ℚ)) =
      (((m - k + 2 : ℕ) : ℚ) • (X ^ k : PowerSeries ℚ)) +
      (((m - k + 1 : ℕ) : ℚ) • (X ^ k : PowerSeries ℚ)) * G := by
    ext n
    rw [PowerSeries.coeff_mk, map_add, map_smul, PowerSeries.coeff_X_pow,
        smul_mul_assoc, map_smul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
        a2DSq_narrow hk hkm hm2k]
    by_cases hnk : n = k
    · subst n
      have hcast : ((2 * m - 2 * k + 3 : ℕ) : ℚ) = ((m - k + 2 : ℕ) : ℚ) + ((m - k + 1 : ℕ) : ℚ) := by
        have : 2 * m - 2 * k + 3 = (m - k + 2) + (m - k + 1) := by omega
        rw [this, 𝔕]
      simp [hcast]
    · rw [if_neg hnk, if_neg hnk, smul_zero, zero_add]
      by_cases hdvd : k ∣ n ∧ 2 ≤ n / k
      · obtain ⟨⟨ℓ, rfl⟩, hℓ2⟩ := hdvd
        have hdiv : (k * ℓ) / k = ℓ := 𝒬 ℓ (by omega)
        rw [hdiv] at hℓ2
        have hkle : k ≤ k * ℓ := by nlinarith
        have hdvd' : k ∣ k * ℓ - k := ⟨ℓ - 1, by cases ℓ with | zero => omega | succ ℓ' => simp [𝓂]⟩
        have hdiv' : (k * ℓ - k) / k = ℓ - 1 := by
          have : k * ℓ - k = k * (ℓ - 1) := by cases ℓ with | zero => omega | succ ℓ' => simp [𝓂]
          rw [this, 𝒬 _ (by omega)]
        rw [if_pos ⟨dvd_mul_right k ℓ, by omega⟩, if_pos hkle, if_pos hdvd', hdiv, hdiv',
            show ℓ - 1 + (k - 2) = k + ℓ - 3 by omega, smul_eq_mul]
        push_cast; ring
      · rw [if_neg hdvd]
        by_cases hkle : k ≤ n
        · rw [if_pos hkle]
          have hnd : ¬ (k ∣ n - k) := by
            intro h
            have hdn : k ∣ n := by have := 𝓰 h (dvd_refl k); rwa [𝒧 hkle] at this
            obtain ⟨ℓ, rfl⟩ := hdn
            have hℓ2 : 2 ≤ ℓ := by
              rcases ℓ with _ | _ | ℓ'
              · omega
              · simp at hnk
              · omega
            exact hdvd ⟨dvd_mul_right k ℓ, by rw [𝒬 _ (by omega)]; exact hℓ2⟩
          rw [if_neg hnd, smul_zero]; rfl
        · rw [if_neg hkle, smul_zero]; rfl
  have hnb := negBinom_pow_mul (R := ℚ) k (by omega) 2 (k - 2)
  have hnb' : (1 - (2 : ℚ) • X ^ k : PowerSeries ℚ) ^ (k - 1) * G = 1 := by
    have hk1 : k - 2 + 1 = k - 1 := by omega
    rw [hk1] at hnb
    have hsm : (PowerSeries.C (2 : ℚ)) * (X : PowerSeries ℚ) ^ k = (2 : ℚ) • (X ^ k : PowerSeries ℚ) := by
      ext n; simp [PowerSeries.coeff_C_mul]
    rwa [hsm] at hnb
  have hmul := congrArg ((1 - (2 : ℚ) • X ^ k : PowerSeries ℚ) ^ (k - 1) * ·) h1
  rw [mul_one, ← mul_assoc, hA] at hmul
  have hfact : (1 - (2 : ℚ) • X ^ k : PowerSeries ℚ) ^ (k - 1) *
      (1 - ((((m - k + 2 : ℕ) : ℚ) • (X ^ k : PowerSeries ℚ)) +
        (((m - k + 1 : ℕ) : ℚ) • (X ^ k : PowerSeries ℚ)) * G)) =
      (((1 - (2 : ℚ) • X ^ k : PowerSeries ℚ) ^ (k - 1) *
        (1 - (((m - k + 2 : ℕ) : ℚ) • (X ^ k : PowerSeries ℚ)))) -
      (((m - k + 1 : ℕ) : ℚ) • (X ^ k : PowerSeries ℚ))) := by
    calc (1 - (2 : ℚ) • X ^ k : PowerSeries ℚ) ^ (k - 1) *
          (1 - ((((m - k + 2 : ℕ) : ℚ) • (X ^ k : PowerSeries ℚ)) +
            (((m - k + 1 : ℕ) : ℚ) • (X ^ k : PowerSeries ℚ)) * G))
        = (1 - (2 : ℚ) • X ^ k : PowerSeries ℚ) ^ (k - 1) *
            (1 - (((m - k + 2 : ℕ) : ℚ) • (X ^ k : PowerSeries ℚ))) -
          (((m - k + 1 : ℕ) : ℚ) • (X ^ k : PowerSeries ℚ)) *
            ((1 - (2 : ℚ) • X ^ k : PowerSeries ℚ) ^ (k - 1) * G) := by ring
      _ = _ := by rw [hnb', mul_one]
  rwa [hfact] at hmul

end OMA.S_arxiv_2206_04437_Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_04437.main :=
  ⟨OMA.S_arxiv_2206_04437_Proof.prop22_gf,
   OMA.S_arxiv_2206_04437_Proof.theorem28_gf,
   OMA.S_arxiv_2206_04437_Proof.theorem29_gf,
   OMA.S_arxiv_2206_04437_Proof.theorem33_gf⟩
