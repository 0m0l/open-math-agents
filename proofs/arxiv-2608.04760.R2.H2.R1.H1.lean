import OMAReductions.R_arxiv_2608_04760_R2_H2_R1
open Bool renaming and_eq_true → 𝓰,not_true → 𝔹,not_eq_true' → 𝔺,false_or → 𝔾
open Finset renaming Icc → 𝒜,mem_Icc → 𝒝,mem_image → 𝒞,mem_filter → 𝒠,mem_range → 𝒡,mem_inter → 𝒢,range → 𝒣,mem_sdiff → 𝒤,mem_powersetCard → 𝒥,mem_singleton → 𝒦,mem_of_mem_erase → 𝒧,mem_powerset → 𝒨,mem_insert → 𝒩,card_le_card → 𝒬,ne_of_mem_erase → 𝒯,card_image_of_injOn → 𝒰,card_erase_of_mem → 𝒱,card_insert_of_notMem → 𝒳,card_image_of_injective → 𝒴,card_pos → 𝒶,card_sdiff_add_card_inter → 𝒹,mem_union → 𝒺,card_union_add_card_inter → 𝒻,card_union_of_disjoint → 𝒼,mem_erase → 𝒽,eq_of_subset_of_card_le → 𝒾,card_singleton → 𝒿,inter_subset_right → 𝓀,mem_union_right → 𝓁,mem_univ → 𝓂,card_le_card_of_injOn → 𝓃,disjoint_left → 𝓅,univ → 𝓉,mem_union_left → 𝓎,mem_insert_of_mem → 𝓏,card_sdiff_add_card_eq_card → 𝓓,one_lt_card → 𝓠,inter_comm → 𝓢,card_range → 𝓣,mem_insert_self → 𝓥,filter_subset → 𝓫,insert_erase → 𝓬,inter_subset_left → 𝓮,subset_insert → 𝓳,card_filter_add_card_filter_not → 𝓴,union_subset → 𝓷,notMem_erase → 𝓸,subset_univ → 𝓹,mem_product → 𝓺,card_univ → 𝓾,singleton_subset_iff → 𝔂,insert_subset_iff → 𝔄,sum_add_distrib → 𝔅,inter_eq_left → 𝔈,filter_congr → 𝔊,card_le_two → 𝔌,card_empty → 𝔎,sum_congr → 𝔐,sum_boole → 𝔑,sum_bij → 𝔙,card → 𝔝,union_sdiff_of_subset → 𝔥,two_lt_card → 𝔦,sum_sub_distrib → 𝔧,sum_neg_distrib → 𝔨,sum_const → 𝔩,sdiff_subset → 𝔪,not_nonempty_iff_eq_empty → 𝔫,min'_mem → 𝔬,min'_le → 𝔭,insert_subset → 𝔮,card_union → 𝔯,card_sdiff_of_subset → 𝔰,card_le_three → 𝔱,card_le_one → 𝔲
open Function renaming Periodic → 𝓄
open List renaming toFinset_cons → 𝒪,toFinset_nil → 𝒭,toFinset → 𝒷,mem_toFinset → 𝓒,not_mem_nil → 𝓔,mem_cons → 𝓛,map_cons → 𝓜,map_nil → 𝓧,all_eq_true → 𝓪,range' → 𝓶,any_eq_true → 𝔀,toFinset_card_of_nodup → 𝔃,toFinset_append → 𝔋,filter_sublist → 𝔍,card_toFinset → 𝔏,mem_sublists → 𝔔,mem_range'_1 → 𝔕,mem_filter → 𝔜,mem_map → 𝔞,range → 𝔴,nodup_range' → 𝔵,nodup_dedup → 𝔶,mem_range → 𝔷,any_eq_false → 𝔸
open Nat renaming mod_eq_of_lt → 𝒵,add_mod → 𝓆,cast_add → 𝓇,card_Icc → 𝓈,mod_mod_of_dvd → 𝓊,cast_ofNat → 𝓍,add_assoc → 𝓘,mod_lt → 𝓙,mod_add_div → 𝓡,sub_zero → 𝓨,mod_eq_zero_of_dvd → 𝓩,zero_add → 𝓭,mod_mod → 𝓯,mul_div_cancel_left → 𝓱,gcd_pos_of_pos_left → 𝓲,div_lt_iff_lt_mul → 𝓵,mul_div_cancel' → 𝓻,le_of_dvd → 𝓼,mul_mod_right → 𝓿,gcd_dvd_left → 𝔁,strong_induction_on → 𝔇,add_comm → 𝔉,pos_of_ne_zero → 𝔒,mod_eq_sub_mod → 𝔓,gcd_dvd_right → 𝔗,add_mod_right → 𝔘,le_induction → 𝔚,gcd_mul_left → 𝔛,zero_mod → 𝔟,mod_self → 𝔡,cast_one → 𝔢,cast → 𝔤
open Set renaming InjOn → 𝔆
open ZMod renaming natCast_zmod_val → 𝒲,val_natCast_of_lt → 𝒸,val_natCast → 𝓋,natCast_self → 𝓌,natCast_eq_zero_iff → 𝓐,val_lt → 𝓑,val_injective → 𝓖,val_zero → 𝓗,val → 𝓚,castHom → 𝓦,val_add → 𝓽,card → 𝔖,isUnit_iff_coprime → 𝔳


-- Step arxiv-2608.04760.R2.H2.R1.H1: hypothesis H1 of reduction arxiv-2608.04760.R2.H2.R1
-- Same statement as the merged step arxiv-2608.04760.R2.H1 (only line breaks differ); its proof is reused unchanged.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2608.04760.R2.H1.lean (via LTS Wiki)

/-! The helper bound `|2^A| >= 2k - 3`, copied from `reductions/arxiv-2608.04760.R1.lean` (our own reduction),
so that this file needs only the step statements of `arxiv-2608.04760.R2`. -/
namespace PortR1
open OMA.R_arxiv_2608_04760_R2 (add_mem_restrictedSumset)

/-- `|2^A| ≥ 2k - 3`: the sums of the least element with the others, and of the largest element with the others
except the least, are `2k - 3` distinct restricted sums. -/
theorem two_mul_card_sub_three_le (A : Finset ℕ) (hA : 2 ≤ A.card) :
    2 * A.card - 3 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card := by
  have hne : A.Nonempty := 𝒶.mp (by omega)
  set m := A.min' hne with hm
  set M := A.max' hne with hM
  have hmA : m ∈ A := A.min'_mem hne
  have hMA : M ∈ A := A.max'_mem hne
  have hmM : m < M := A.min'_lt_max'_of_card (by omega)
  set S1 := (A.erase m).image (fun a => m + a) with hS1
  set S2 := ((A.erase m).erase M).image (fun a => a + M) with hS2
  have h1 : S1 ⊆ OMA.S_arxiv_2608_04760.restrictedSumset A := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := 𝒞.mp hs
    exact add_mem_restrictedSumset hmA (𝒧 ha) (𝒯 ha).symm
  have h2 : S2 ⊆ OMA.S_arxiv_2608_04760.restrictedSumset A := by
    intro s hs
    obtain ⟨a, ha, rfl⟩ := 𝒞.mp hs
    have ha' := 𝒧 ha
    exact add_mem_restrictedSumset (𝒧 ha') hMA (𝒯 ha)
  have hdisj : Disjoint S1 S2 := by
    rw [𝓅]
    intro s hs1 hs2
    obtain ⟨a, ha, rfl⟩ := 𝒞.mp hs1
    obtain ⟨b, hb, hba⟩ := 𝒞.mp hs2
    have haM : a ≤ M := A.le_max' a (𝒧 ha)
    have hbA : b ∈ A := 𝒧 (𝒧 hb)
    have hbm : b ≠ m := 𝒯 (𝒧 hb)
    have hmb : m ≤ b := A.min'_le b hbA
    omega
  have hc1 : S1.card = A.card - 1 := by
    rw [𝒴 _ (add_right_injective m), 𝒱 hmA]
  have hc2 : S2.card = A.card - 2 := by
    rw [𝒴 _ (add_left_injective M), 𝒱 (𝒽.mpr ⟨hmM.ne', hMA⟩), 𝒱 hmA]
    omega
  have hle := 𝒬 (𝓷 h1 h2)
  rw [𝒼 hdisj, hc1, hc2] at hle
  omega

end PortR1
namespace H2Proof

def small_mod (n t s : ℕ) (ht : t < 2 * n) (_hs : s < n)
    (h : t % n = s) : t = s ∨ t = s + n := by
  by_cases hn : t < n
  · rw [𝒵 hn] at h
    exact Or.inl h
  · have htn : n ≤ t := by omega
    have hsub : t - n < n := by omega
    rw [𝔓 htn, 𝒵 hsub] at h
    exact Or.inr (by omega)

def double_val {n : ℕ} [NeZero n] (x s : ZMod n) (h : x + x = s) :
    2 * x.val = s.val ∨ 2 * x.val = s.val + n := by
  have hv := congrArg 𝓚 h
  rw [𝓽] at hv
  have hx := 𝓑 x
  simpa only [two_mul] using small_mod n (x.val + x.val) s.val
    (by omega) (𝓑 s) hv

def fixed_card_bound (n : ℕ) [NeZero n] (s : ZMod n) :
    (𝓉.filter (fun x : ZMod n => x + x = s)).card ≤ 2 - n % 2 := by
  classical
  let F := 𝓉.filter (fun x : ZMod n => x + x = s)
  have hinj := 𝓖 n
  by_cases hn : n % 2 = 0
  · rw [hn]
    change F.card ≤ 2
    apply (𝓃 (fun x : ZMod n => x.val)
      (t := {s.val / 2, (s.val + n) / 2}) ?_ (by
        intro a ha b hb he
        exact hinj he)).trans 𝔌
    intro x hx
    have he := double_val x s (𝒠.mp hx).2
    change x.val ∈ ({s.val / 2, (s.val + n) / 2} : Finset ℕ)
    simp only [𝒩, 𝒦]
    omega
  · have hn1 : n % 2 = 1 := by omega
    rw [hn1]
    change F.card ≤ 1
    by_cases hs : s.val % 2 = 0
    · apply (𝓃 (fun x : ZMod n => x.val)
        (t := {s.val / 2}) ?_ (by
          intro a ha b hb he
          exact hinj he)).trans (by simp)
      intro x hx
      have he := double_val x s (𝒠.mp hx).2
      change x.val ∈ ({s.val / 2} : Finset ℕ)
      simp only [𝒦]
      omega
    · apply (𝓃 (fun x : ZMod n => x.val)
        (t := {(s.val + n) / 2}) ?_ (by
          intro a ha b hb he
          exact hinj he)).trans (by simp)
      intro x hx
      have he := double_val x s (𝒠.mp hx).2
      change x.val ∈ ({(s.val + n) / 2} : Finset ℕ)
      simp only [𝒦]
      omega

def cyclic_reflection (n : ℕ) [NeZero n] (B : Finset (ZMod n))
    (hB : B.card = n / 2 + 1) (s : ZMod n)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x + y = s → x = y) :
    (∀ x : ZMod n, (if x ∈ B then (1 : ℤ) else 0) +
      (if s - x ∈ B then (1 : ℤ) else 0) = 1 +
      (if x + x = s then (1 : ℤ) else 0)) ∧
      ∃ x : ZMod n, x + x = s := by
  classical
  let C := B.image (fun x => s - x)
  let F := 𝓉.filter (fun x : ZMod n => x + x = s)
  have hC : C.card = B.card := 𝒴 _
    (fun x y h => sub_right_injective h)
  have hi : B ∩ C ⊆ F := by
    intro x hx
    obtain ⟨hxB, hxC⟩ := 𝒢.mp hx
    obtain ⟨y, hy, he⟩ := 𝒞.mp hxC
    have hxy : x + y = s := by rw [← he]; abel
    have hsame := hs x hxB y hy hxy
    exact 𝒠.mpr ⟨𝓂 _, by simpa [hsame] using hxy⟩
  have huc : (B ∪ C).card ≤ n := by
    simpa only [𝓾, 𝔖] using 𝒬 (𝓹 (B ∪ C))
  have hic := 𝒬 hi
  have hfc := fixed_card_bound n s
  change F.card ≤ 2 - n % 2 at hfc
  have hcount := 𝒻 B C
  rw [hC, hB] at hcount
  have heuc : (B ∪ C).card = n := by omega
  have heic : F.card ≤ (B ∩ C).card := by omega
  have heI : B ∩ C = F := 𝒾                              hi heic
  have heU : B ∪ C = 𝓉           := 𝒾                             
    (𝓹 _) (by simpa only [𝓾, 𝔖] using heuc.ge)
  have hmemC (x : ZMod n) : x ∈ C ↔ s - x ∈ B := by
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := 𝒞.mp hx
      have hsy : s - x = y := by rw [← he]; abel
      simpa only [hsy] using hy
    · intro hx
      exact 𝒞.mpr ⟨s - x, hx, by abel⟩
  constructor
  · intro x
    have hu : x ∈ B ∨ s - x ∈ B := by
      rw [← hmemC, ← 𝒺, heU]
      exact 𝓂 x
    have hf : (x ∈ B ∧ s - x ∈ B) ↔ x + x = s := by
      rw [← hmemC, ← 𝒢, heI]
      simp only [F, 𝒠, 𝓂, true_and]
    split_ifs <;> simp_all
  · have hpos : 0 < F.card := by omega
    obtain ⟨x, hx⟩ := 𝒶.mp hpos
    exact ⟨x, (𝒠.mp hx).2⟩

def three_missing (n : ℕ) [NeZero n] (B : Finset (ZMod n))
    (hB : B.card = n / 2 + 1) (s t u : ZMod n)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x + y = s → x = y)
    (ht : ∀ x ∈ B, ∀ y ∈ B, x + y = t → x = y)
    (hu : ∀ x ∈ B, ∀ y ∈ B, x + y = u → x = y)
    (hst : s ≠ t) (hsu : s ≠ u) : t + t = u + u := by
  classical
  let f := fun x : ZMod n => if x ∈ B then (1 : ℤ) else 0
  have hb (x : ZMod n) : 0 ≤ f x ∧ f x ≤ 1 := by
    dsimp [f]
    split_ifs <;> omega
  obtain ⟨hrS, a, ha⟩ := cyclic_reflection n B hB s hs
  have hrT := (cyclic_reflection n B hB t ht).1
  have hrU := (cyclic_reflection n B hB u hu).1
  change ∀ x, f x + f (s - x) = 1 + if x + x = s then 1 else 0 at hrS
  change ∀ x, f x + f (t - x) = 1 + if x + x = t then 1 else 0 at hrT
  change ∀ x, f x + f (u - x) = 1 + if x + x = u then 1 else 0 at hrU
  have hsa : s - a = a := by rw [← ha]; abel
  have hfa : f a = 1 := by
    have hh := hrS a
    rw [hsa, if_pos ha] at hh
    omega
  have hft : f (t - a) = 0 := by
    have hh := hrT a
    rw [hfa, if_neg (by simpa only [ha] using hst)] at hh
    omega
  have hfu : f (u - a) = 0 := by
    have hh := hrU a
    rw [hfa, if_neg (by simpa only [ha] using hsu)] at hh
    omega
  have hftu : f (t - (u - a)) = 1 := by
    have hh := hrT (u - a)
    have hhbound := hb (t - (u - a))
    rw [hfu] at hh
    split_ifs at hh <;> omega
  have hfut : f (u - (t - a)) = 1 := by
    have hh := hrU (t - a)
    have hhbound := hb (u - (t - a))
    rw [hft] at hh
    split_ifs at hh <;> omega
  have hearg : s - (t - (u - a)) = u - (t - a) := by rw [← ha]; abel
  have he : (t - (u - a)) + (t - (u - a)) = s := by
    have hh := hrS (t - (u - a))
    rw [hearg, hftu, hfut] at hh
    split_ifs at hh with hhfix
    · exact hhfix
    · omega
  linear_combination he - ha

def cyclic_missing_bound (n : ℕ) [NeZero n] (B M : Finset (ZMod n))
    (hB : B.card = n / 2 + 1)
    (hM : ∀ s ∈ M, ∀ x ∈ B, ∀ y ∈ B, x + y = s → x = y) :
    M.card ≤ 2 := by
  classical
  by_contra hc
  obtain ⟨s, hs, t, ht, u, hu, hst, hsu, htu⟩ := 𝔦.mp
    (by omega : 2 < M.card)
  have htu2 := three_missing n B hB s t u (hM s hs) (hM t ht) (hM u hu) hst hsu
  have hsu2 := three_missing n B hB t s u (hM t ht) (hM s hs) (hM u hu) hst.symm htu
  have hsub : ({s, t, u} : Finset (ZMod n)) ⊆
      𝓉.filter (fun x => x + x = u + u) := by
    intro x hx
    simp only [𝒩, 𝒦] at hx
    rcases hx with rfl | rfl | rfl <;> simp [hsu2, htu2]
  have hcard : ({s, t, u} : Finset (ZMod n)).card = 3 := by
    simp [hst, hsu, htu]
  have hc1 := 𝒬 hsub
  have hc2 := fixed_card_bound n (u + u)
  rw [hcard] at hc1
  omega

def sumset_subset (A : Finset ℕ) (l : ℕ) (hA : ∀ a ∈ A, a ≤ l) :
    OMA.S_arxiv_2608_04760.restrictedSumset A ⊆ 𝒜 1 (2 * l - 1) := by
  intro s hs
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := 𝒞.mp hs
  obtain ⟨habA, hne⟩ := 𝒠.mp hab
  obtain ⟨ha, hb⟩ := 𝓺.mp habA
  have hal := hA a ha
  have hbl := hA b hb
  apply 𝒝.mpr
  change a ≠ b at hne
  change 1 ≤ a + b ∧ a + b ≤ 2 * l - 1
  omega

def missing_info (A : Finset ℕ) (l s : ℕ) (hlpos : 0 < l)
    (h0 : 0 ∈ A) (hl : l ∈ A)
    (hs : s ∈ 𝒜 1 (2 * l - 1))
    (hsS : s ∉ OMA.S_arxiv_2608_04760.restrictedSumset A) :
    0 < (if s < l then s else s - l) ∧
      (if s < l then s else s - l) < l ∧
      (if s < l then s else s - l) ∉ A := by
  have hbounds := 𝒝.mp hs
  have hsl : s ≠ l := by
    intro he
    have hmem := OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset h0 hl
      (Nat.ne_of_lt hlpos)
    apply hsS
    simpa only [𝓭, he] using hmem
  by_cases h : s < l
  · simp only [if_pos h]
    refine ⟨by omega, h, ?_⟩
    intro hsA
    have hmem := OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset h0 hsA
      (by omega : 0 ≠ s)
    exact hsS (by simpa only [𝓭] using hmem)
  · simp only [if_neg h]
    have hls : l < s := by omega
    have hdiff : s - l < l := by omega
    refine ⟨by omega, hdiff, ?_⟩
    intro hsA
    have hmem := OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset hl hsA
      (Nat.ne_of_gt hdiff)
    have he : l + (s - l) = s := by omega
    exact hsS (he ▸ hmem)


def gap_count (A : Finset ℕ) (l : ℕ) (hlpos : 0 < l)
    (h0 : 0 ∈ A) (hl : l ∈ A) (hA : ∀ a ∈ A, a ≤ l) :
    let R := OMA.S_arxiv_2608_04760.restrictedSumset A
    let H := 𝒣 (l + 1) \ A
    R.card + (H.filter (fun b => b ∉ R ∧ l + b ∉ R)).card + 2 =
      l + A.card + (H.filter (fun b => b ∈ R ∧ l + b ∈ R)).card := by
  classical
  let R := OMA.S_arxiv_2608_04760.restrictedSumset A
  let H := 𝒣 (l + 1) \ A
  let L := H.filter (fun b => b ∉ R)
  let U := H.filter (fun b => l + b ∉ R)
  let M := 𝒜 1 (2 * l - 1) \ R
  have hH (b : ℕ) (hb : b ∈ H) : 0 < b ∧ b < l := by
    obtain ⟨hbI, hbA⟩ := 𝒤.mp hb
    have hbnd := 𝒡.mp hbI
    have hb0 : b ≠ 0 := fun he => hbA (he ▸ h0)
    have hbl : b ≠ l := fun he => hbA (he ▸ hl)
    omega
  have heM : M = L ∪ U.image (fun b => l + b) := by
    ext s
    constructor
    · intro hs
      obtain ⟨hsI, hsR⟩ := 𝒤.mp hs
      have hi := missing_info A l s hlpos h0 hl hsI hsR
      by_cases hsl : s < l
      · simp only [if_pos hsl] at hi
        apply 𝓎
        exact 𝒠.mpr ⟨𝒤.mpr
          ⟨𝒡.mpr (by omega), hi.2.2⟩, hsR⟩
      · simp only [if_neg hsl] at hi
        apply 𝓁
        have he : l + (s - l) = s := by omega
        refine 𝒞.mpr ⟨s - l, ?_, he⟩
        exact 𝒠.mpr ⟨𝒤.mpr
          ⟨𝒡.mpr (by omega), hi.2.2⟩, by rwa [he]⟩
    · intro hs
      rcases 𝒺.mp hs with hs | hs
      · obtain ⟨hsH, hsR⟩ := 𝒠.mp hs
        have hi := hH s hsH
        exact 𝒤.mpr ⟨𝒝.mpr (by omega), hsR⟩
      · obtain ⟨b, hb, rfl⟩ := 𝒞.mp hs
        obtain ⟨hbH, hbR⟩ := 𝒠.mp hb
        have hi := hH b hbH
        exact 𝒤.mpr ⟨𝒝.mpr (by omega), hbR⟩
  have hd : Disjoint L (U.image (fun b => l + b)) := by
    rw [𝓅]
    intro s hs ht
    have hi := hH s (𝒠.mp hs).1
    obtain ⟨b, hb, he⟩ := 𝒞.mp ht
    omega
  have hcM : M.card = L.card + U.card := by
    rw [heM, 𝒼 hd, 𝒴 _ (add_right_injective l)]
  have heW : H.filter (fun b => b ∉ R ∧ l + b ∉ R) = L ∩ U := by
    ext b
    simp only [L, U, 𝒠, 𝒢]
    tauto
  have heD : H.filter (fun b => b ∈ R ∧ l + b ∈ R) = H \ (L ∪ U) := by
    ext b
    simp only [L, U, 𝒠, 𝒤, 𝒺]
    tauto
  have hsub : L ∪ U ⊆ H := 𝓷 (𝓫 _ _)
    (𝓫 _ _)
  have hcD := 𝓓 hsub
  have hcLU := 𝒻 L U
  have hcH := 𝓓 (show A ⊆ 𝒣 (l + 1) from
    fun a ha => 𝒡.mpr (Nat.lt_succ_of_le (hA a ha)))
  change H.card + A.card = (𝒣 (l + 1)).card at hcH
  rw [𝓣] at hcH
  have hcR := 𝓓 (sumset_subset A l hA)
  change M.card + R.card = (𝒜 1 (2 * l - 1)).card at hcR
  rw [𝓈] at hcR
  change R.card + (H.filter (fun b => b ∉ R ∧ l + b ∉ R)).card + 2 =
    l + A.card + (H.filter (fun b => b ∈ R ∧ l + b ∈ R)).card
  rw [heW, heD]
  omega

def cast_injective_below (n : ℕ) [NeZero n] {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have hv := congrArg 𝓚 h
  simpa only [𝓋, 𝒵 ha, 𝒵 hb] using hv

def cyclic_image_card (A : Finset ℕ) (n : ℕ) [NeZero n]
    (hn : n ∈ A) (hA : ∀ a ∈ A, a ≤ n) :
    ((A.erase n).image (fun a : ℕ => (a : ZMod n))).card = A.card - 1 := by
  rw [𝒰, 𝒱 hn]
  intro a ha b hb he
  have ha1 := hA a (𝒧 ha)
  have ha2 := 𝒯 ha
  have hb1 := hA b (𝒧 hb)
  have hb2 := 𝒯 hb
  exact cast_injective_below n (by omega) (by omega) he

def mem_cyclic_image (A : Finset ℕ) (n x : ℕ) [NeZero n]
    (hA : ∀ a ∈ A, a ≤ n) (hx : x < n) :
    (x : ZMod n) ∈ (A.erase n).image (fun a : ℕ => (a : ZMod n)) ↔ x ∈ A := by
  constructor
  · intro hh
    obtain ⟨a, ha, he⟩ := 𝒞.mp hh
    have ha1 := hA a (𝒧 ha)
    have ha2 := 𝒯 ha
    have hae := cast_injective_below n (by omega : a < n) hx he
    exact hae ▸ 𝒧 ha
  · intro hh
    exact 𝒞.mpr ⟨x, 𝒽.mpr ⟨by omega, hh⟩, rfl⟩

def nat_cyclic_missing (A : Finset ℕ) (n w : ℕ) [NeZero n]
    (hA : ∀ a ∈ A, a ≤ n) (hw : w < n)
    (hwR : w ∉ OMA.S_arxiv_2608_04760.restrictedSumset A)
    (hnwR : n + w ∉ OMA.S_arxiv_2608_04760.restrictedSumset A) :
    ∀ x ∈ (A.erase n).image (fun a : ℕ => (a : ZMod n)),
    ∀ y ∈ (A.erase n).image (fun a : ℕ => (a : ZMod n)),
      x + y = (w : ZMod n) → x = y := by
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := 𝒞.mp hx
  obtain ⟨b, hb, rfl⟩ := 𝒞.mp hy
  have haA := 𝒧 ha
  have hbA := 𝒧 hb
  have han := hA a haA
  have hbn := hA b hbA
  have hane := 𝒯 ha
  have hbne := 𝒯 hb
  by_cases hab : a = b
  · exact congrArg 𝔤 hab
  · have hs := OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset haA hbA hab
    have hv : (a + b) % n = w := by
      have hh := congrArg 𝓚 hxy
      simpa only [← 𝓇, 𝓋, 𝒵 hw] using hh
    rcases small_mod n (a + b) w (by omega) hw hv with he | he
    · exact False.elim (hwR (he ▸ hs))
    · exact False.elim (hnwR (by simpa only [he, 𝔉 w n] using hs))

def gap_bound (A : Finset ℕ) (n : ℕ) (hnpos : 0 < n)
    (hn : n ∈ A) (hA : ∀ a ∈ A, a ≤ n)
    (hd : A.card = n / 2 + 2) :
    ((𝒣 (n + 1) \ A).filter (fun b =>
      b ∉ OMA.S_arxiv_2608_04760.restrictedSumset A ∧
      n + b ∉ OMA.S_arxiv_2608_04760.restrictedSumset A)).card ≤ 2 := by
  classical
  have : NeZero n := ⟨by omega⟩
  let W := (𝒣 (n + 1) \ A).filter (fun b =>
      b ∉ OMA.S_arxiv_2608_04760.restrictedSumset A ∧
      n + b ∉ OMA.S_arxiv_2608_04760.restrictedSumset A)
  let B := (A.erase n).image (fun a : ℕ => (a : ZMod n))
  have hW (w : ℕ) (hw : w ∈ W) : w < n := by
    obtain ⟨hh, _⟩ := 𝒠.mp hw
    obtain ⟨hi, ha⟩ := 𝒤.mp hh
    have hi' := 𝒡.mp hi
    have hne : w ≠ n := fun he => ha (he ▸ hn)
    omega
  have hcB : B.card = n / 2 + 1 := by
    dsimp [B]
    rw [cyclic_image_card A n hn hA, hd]
    omega
  have hcW : (W.image (fun a : ℕ => (a : ZMod n))).card = W.card := by
    apply 𝒰
    intro a ha b hb he
    exact cast_injective_below n (hW a ha) (hW b hb) he
  have hh := cyclic_missing_bound n B (W.image (fun a : ℕ => (a : ZMod n))) hcB (by
    intro s hs
    obtain ⟨w, hw, rfl⟩ := 𝒞.mp hs
    obtain ⟨_, hw1, hw2⟩ := 𝒠.mp hw
    exact nat_cyclic_missing A n w hA (hW w hw) hw1 hw2)
  rwa [hcW] at hh

def odd_diameter_bound (A : Finset ℕ) (n : ℕ) (hk : 7 < A.card)
    (h0 : 0 ∈ A) (hn : n ∈ A) (hA : ∀ a ∈ A, a ≤ n)
    (hd : n + 3 = 2 * A.card) :
    3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card := by
  have hnpos : 0 < n := by omega
  have hc := gap_count A n hnpos h0 hn hA
  have hw := gap_bound A n hnpos hn hA (by omega)
  dsimp only at hc
  omega

def periodic_gcd (n h : ℕ) (f : ZMod n → ℤ)
    (hp : 𝓄 f (h : ZMod n)) :
    𝓄 f (n.gcd h : ZMod n) := by
  have he : (n.gcd h : ZMod n) = (n.gcdB h : ℤ) • (h : ZMod n) := by
    have hh := congrArg (fun z : ℤ => (z : ZMod n)) (Nat.gcd_eq_gcd_ab n h)
    simpa only [Int.cast_natCast, Int.cast_add, Int.cast_mul, 𝓌,
      zero_mul, mul_zero, zero_add, zsmul_eq_mul, mul_comm] using hh
  rw [he]
  exact hp.zsmul (n.gcdB h)

def periodic_residue (n q : ℕ) [NeZero n] (f : ZMod n → ℤ)
    (hp : 𝓄 f (q : ZMod n)) (x y : ZMod n)
    (he : x.val % q = y.val % q) : f x = f y := by
  have hv (z : ZMod n) : f z = f (z.val % q : ZMod n) := by
    have hz : z = (z.val % q : ZMod n) + (z.val / q) • (q : ZMod n) := by
      rw [nsmul_eq_mul, ← Nat.cast_mul, ← 𝓇,
        Nat.mul_comm (z.val / q) q, 𝓡, 𝒲]
    conv_lhs => rw [hz]
    exact hp.nsmul (z.val / q) (z.val % q : ZMod n)
  rw [hv x, hv y, he]

def even_double_roots (m : ℕ) [NeZero (2 * m)] (a x : ZMod (2 * m)) :
    x + x = a + a ↔ x = a ∨ x = a + (m : ZMod (2 * m)) := by
  have hm : (m : ZMod (2 * m)) + m = 0 := by
    rw [← 𝓇, ← two_mul, 𝓌]
  constructor
  · intro he
    have hh : (x - a) + (x - a) = 0 := by linear_combination he
    have hv := double_val (x - a) 0 hh
    simp only [𝓗, 𝓭] at hv
    rcases hv with hv | hv
    · left
      have hhval : (x - a).val = 0 := by omega
      have hhzero : x - a = 0 := by
        apply 𝓖 (2 * m)
        simpa only [𝓗] using hhval
      exact sub_eq_zero.mp hhzero
    · right
      have hhval : (x - a).val = m := by omega
      have hhcast : x - a = (m : ZMod (2 * m)) := by
        rw [← 𝒲 (x - a), hhval]
      linear_combination hhcast
  · rintro (rfl | rfl)
    · rfl
    · linear_combination hm

def even_translation (m : ℕ) [NeZero (2 * m)] (B : Finset (ZMod (2 * m)))
    (hB : B.card = m + 1) (u v : ZMod (2 * m))
    (hu : ∀ x ∈ B, ∀ y ∈ B, x + y = u + u → x = y)
    (hv : ∀ x ∈ B, ∀ y ∈ B, x + y = v + v → x = y) :
    let f := fun x => if x ∈ B then (1 : ℤ) else 0
    (∀ x, f (x + (v + v - (u + u))) - f x =
      (if x + x = (u + u - v) + (u + u - v) then 1 else 0) -
      (if x + x = u + u then 1 else 0)) ∧
    𝓄 (fun x => f (x + (m : ZMod (2 * m))) - f x)
      (v + v - (u + u)) := by
  classical
  let f := fun x => if x ∈ B then (1 : ℤ) else 0
  have hc : B.card = (2 * m) / 2 + 1 := by omega
  have hru := (cyclic_reflection (2 * m) B hc (u + u) hu).1
  have hrv := (cyclic_reflection (2 * m) B hc (v + v) hv).1
  have he (x : ZMod (2 * m)) : f (x + (v + v - (u + u))) - f x =
      (if x + x = (u + u - v) + (u + u - v) then 1 else 0) -
      (if x + x = u + u then 1 else 0) := by
    have hh1 := hru x
    have hh2 := hrv (u + u - x)
    have harg : v + v - (u + u - x) = x + (v + v - (u + u)) := by abel
    have hfix : (u + u - x) + (u + u - x) = v + v ↔
        x + x = (u + u - v) + (u + u - v) := by
      constructor <;> intro h <;> linear_combination -h
    simp only [harg, hfix] at hh2
    change f x + f (u + u - x) = _ at hh1
    change f (u + u - x) + f (x + (v + v - (u + u))) = _ at hh2
    omega
  refine ⟨he, ?_⟩
  intro x
  have hm : (m : ZMod (2 * m)) + m = 0 := by
    rw [← 𝓇, ← two_mul, 𝓌]
  have hh1 := he x
  have hh2 := he (x + (m : ZMod (2 * m)))
  have hdbl : (x + (m : ZMod (2 * m))) + (x + m) = x + x := by
    linear_combination hm
  rw [hdbl] at hh2
  have harg : x + (m : ZMod (2 * m)) + (v + v - (u + u)) =
      x + (v + v - (u + u)) + m := by abel
  rw [harg] at hh2
  change f (x + (v + v - (u + u)) + m) - f (x + (v + v - (u + u))) =
    f (x + m) - f x
  omega

def support_same_fiber {G K : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup K] (f : G → ℤ) (ψ : G →+ K) (h a u z : G)
    (hh : ψ h = 0)
    (hd : ∀ x, f (x + h) - f x =
      (if x = a ∨ x = a + z then 1 else 0) -
      (if x = u ∨ x = u + z then 1 else 0)) :
    ψ a = ψ u ∨ ψ (a + z) = ψ u := by
  classical
  by_contra hc
  have hn1 : ψ a ≠ ψ u := fun he => hc (Or.inl he)
  have hn2 : ψ (a + z) ≠ ψ u := fun he => hc (Or.inr he)
  let C := 𝓉.filter (fun x => ψ x = ψ u)
  have hsum : ∑ x ∈ C, f (x + h) = ∑ x ∈ C, f x := by
    apply 𝔙 (fun x _ => x + h)
    · intro x hx
      have hx1 := (𝒠.mp hx).2
      exact 𝒠.mpr ⟨𝓂 _, by simp [hx1, hh]⟩
    · intro x hx y hy he
      exact add_right_cancel he
    · intro y hy
      refine ⟨y - h, ?_, by abel⟩
      have hy1 := (𝒠.mp hy).2
      exact 𝒠.mpr ⟨𝓂 _, by simp [hy1, hh]⟩
    · intro x hx
      rfl
  have hz : ∑ x ∈ C, (f (x + h) - f x) = 0 := by
    rw [𝔧, hsum, sub_self]
  have he : ∑ x ∈ C, (f (x + h) - f x) =
      -(∑ x ∈ C, if x = u ∨ x = u + z then (1 : ℤ) else 0) := by
    rw [← 𝔨]
    apply 𝔐 rfl
    intro x hx
    have hxc := (𝒠.mp hx).2
    have hne : ¬(x = a ∨ x = a + z) := by
      rintro (rfl | rfl)
      · exact hn1 hxc
      · exact hn2 hxc
    rw [hd x, if_neg hne, zero_sub]
  rw [he, 𝔑] at hz
  have hpos : 0 < (C.filter (fun x => x = u ∨ x = u + z)).card := by
    apply 𝒶.mpr
    exact ⟨u, 𝒠.mpr ⟨𝒠.mpr
      ⟨𝓂 _, rfl⟩, Or.inl rfl⟩⟩
  omega

def even_orbit_odd (m d : ℕ) [NeZero (2 * m)]
    (hdpos : 0 < d) (hdm : d < m) (f : ZMod (2 * m) → ℤ)
    (u : ZMod (2 * m))
    (hd : ∀ x, f (x + (2 * d : ℕ)) - f x =
      (if x = u - (d : ZMod (2 * m)) ∨ x = u - d + m then 1 else 0) -
      (if x = u ∨ x = u + m then 1 else 0)) :
    ((2 * m) / (2 * m).gcd (2 * d)) % 2 = 1 ∧
      3 ≤ (2 * m) / (2 * m).gcd (2 * d) := by
  let q := (2 * m).gcd (2 * d)
  let r := (2 * m) / q
  have hmpos : 0 < m := by omega
  have hqpos : 0 < q := 𝓲                       _ (by omega)
  have hqn : q ∣ 2 * m := 𝔁                _ _
  have hqh : q ∣ 2 * d := 𝔗 _ _
  have hqr : q * r = 2 * m := by
    dsimp [r]
    exact 𝓻 hqn
  have hqg : q = 2 * m.gcd d := 𝔛 2 m d
  have hqle : q ≤ 2 * d := 𝓼 (by omega) hqh
  have hrgt : 1 < r := by nlinarith
  have hrodd : r % 2 = 1 := by
    by_contra hodd
    have heven : r = 2 * (r / 2) := by omega
    have hqm : q ∣ m := by
      refine ⟨r / 2, ?_⟩
      nlinarith [hqr]
    let ψ := 𝓦 hqn (ZMod q)
    have hψh : ψ (2 * d : ℕ) = 0 := by
      simpa only [map_natCast] using (𝓐 (2 * d) q).mpr hqh
    have hψm : (m : ZMod q) = 0 := (𝓐 m q).mpr hqm
    have hs := support_same_fiber f ψ.toAddMonoidHom (2 * d : ℕ)
      (u - (d : ZMod (2 * m))) u (m : ℕ) hψh hd
    have hψd : (d : ZMod q) = 0 := by
      rcases hs with hs | hs
      · change ψ (u - d) = ψ u at hs
        simp only [map_sub, map_natCast] at hs
        linear_combination -hs
      · change ψ (u - d + m) = ψ u at hs
        simp only [map_add, map_sub, map_natCast, hψm, add_zero] at hs
        linear_combination -hs
    have hqd : q ∣ d := (𝓐 d q).mp hψd
    have hqgcd : q ∣ m.gcd d := Nat.dvd_gcd hqm hqd
    have hgpos : 0 < m.gcd d := 𝓲 _ hmpos
    have hle := 𝓼 hgpos hqgcd
    omega
  change r % 2 = 1 ∧ 3 ≤ r
  exact ⟨hrodd, by omega⟩

def residue_add {n q : ℕ} [NeZero n] (hqn : q ∣ n) (x y : ZMod n) :
    (x + y).val % q = (x.val + y.val) % q := by
  rw [𝓽, 𝓊 _ hqn]

def residue_natCast {n q : ℕ} (hqn : q ∣ n) (x : ℕ) :
    (x : ZMod n).val % q = x % q := by
  rw [𝓋, 𝓊 _ hqn]

def residue_class_card (n q c : ℕ) [NeZero n] (hq : 0 < q)
    (hqn : q ∣ n) (hc : c < q) :
    (𝓉.filter (fun x : ZMod n => x.val % q = c)).card = n / q := by
  classical
  let S := (𝒣 (n / q)).image (fun i : ℕ => ((c + q * i : ℕ) : ZMod n))
  have hn : q * (n / q) = n := 𝓻 hqn
  have hlt (i : ℕ) (hi : i < n / q) : c + q * i < n := by nlinarith
  have he : 𝓉.filter           (fun x : ZMod n => x.val % q = c) = S := by
    ext x
    constructor
    · intro hx
      have hr := (𝒠.mp hx).2
      refine 𝒞.mpr ⟨x.val / q, 𝒡.mpr ?_, ?_⟩
      · exact (𝓵 hq).mpr (by nlinarith [𝓑 x])
      · rw [← hr, 𝓡, 𝒲]
    · intro hx
      obtain ⟨i, hi, rfl⟩ := 𝒞.mp hx
      have hival := hlt i (𝒡.mp hi)
      simp only [𝒠, 𝓂, true_and, 𝒸 hival]
      simp [𝓆, 𝒵 hc]
  rw [he, 𝒰, 𝓣]
  intro i hi j hj hij
  have hnateq := cast_injective_below n (hlt i (𝒡.mp hi))
    (hlt j (𝒡.mp hj)) hij
  nlinarith

def reflection_count (n : ℕ) [NeZero n] (B C : Finset (ZMod n))
    (hB : B.card = n / 2 + 1) (s : ZMod n)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x + y = s → x = y)
    (hC : ∀ x, x ∈ C ↔ s - x ∈ C) :
    2 * (C.filter (fun x => x ∈ B)).card = C.card +
      (C.filter (fun x => x + x = s)).card := by
  classical
  let f := fun x : ZMod n => if x ∈ B then (1 : ℤ) else 0
  have he : ∑ x ∈ C, f (s - x) = ∑ x ∈ C, f x := by
    apply 𝔙 (fun x _ => s - x)
    · intro x hx
      exact (hC x).mp hx
    · intro x hx y hy he
      exact sub_right_injective he
    · intro y hy
      refine ⟨s - y, (hC y).mp hy, ?_⟩
      abel
    · intro x hx
      rfl
  have hh := 𝔐 (s₁ := C) (s₂ := C) rfl
    (fun x _ => (cyclic_reflection n B hB s hs).1 x)
  change (∑ x ∈ C, (f x + f (s - x))) = _ at hh
  rw [𝔅, he] at hh
  simp only [f, 𝔑, 𝔅, 𝔩, nsmul_eq_mul, mul_one] at hh
  omega

def residue_add_multiple {n q : ℕ} [NeZero n] (hqn : q ∣ n)
    (x : ZMod n) (d : ℕ) (hd : q ∣ d) :
    (x + (d : ZMod n)).val % q = x.val % q := by
  rw [residue_add hqn, 𝓆, residue_natCast hqn, 𝓩 hd, add_zero, 𝓯]

def residue_sub_multiple {n q : ℕ} [NeZero n] (hqn : q ∣ n)
    (x : ZMod n) (d : ℕ) (hd : q ∣ d) :
    (x - (d : ZMod n)).val % q = x.val % q := by
  have hh := residue_add_multiple hqn (x - (d : ZMod n)) d hd
  rw [sub_add_cancel] at hh
  exact hh.symm

def same_mod_half (t a b : ℕ) (ht : 0 < t) (ha : a < 2 * t)
    (hb : b < 2 * t) (he : a % t = b % t) :
    a = b ∨ a = (b + t) % (2 * t) := by
  have ha' := small_mod t a (a % t) ha (𝓙 _ ht) rfl
  have hb' := small_mod t b (b % t) hb (𝓙 _ ht) rfl
  rw [he] at ha'
  rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
  · left; omega
  · right
    have hle : 2 * t ≤ b + t := by omega
    have hlt : b + t - 2 * t < 2 * t := by omega
    rw [𝔓 hle, 𝒵 hlt]
    omega
  · right
    rw [𝒵 (by have := 𝓙 b ht; omega)]
    omega
  · left; omega

def even_half_period (m d t : ℕ) [NeZero (2 * m)]
    (ht : 0 < t) (hq : (2 * m).gcd (2 * d) = 2 * t)
    (hmrem : m % (2 * t) = t) (f : ZMod (2 * m) → ℤ)
    (u : ZMod (2 * m))
    (hg : 𝓄 (fun x => f (x + (m : ZMod (2 * m))) - f x)
      (2 * d : ℕ))
    (hu : f u = f (u + (m : ZMod (2 * m)))) :
    ∀ x, x.val % t = u.val % t → f (x + (m : ZMod (2 * m))) = f x := by
  let g := fun x : ZMod (2 * m) => f (x + (m : ZMod (2 * m))) - f x
  have hgq : 𝓄 g (2 * t : ℕ) := by
    simpa only [hq] using periodic_gcd (2 * m) (2 * d) g hg
  have hqn : 2 * t ∣ 2 * m := hq ▸ 𝔁 (2 * m) (2 * d)
  have htm : t ∣ 2 * t := dvd_mul_left t 2
  have hgu : g u = 0 := by dsimp [g]; omega
  have hgum : g (u + (m : ZMod (2 * m))) = 0 := by
    have harg : u + (m : ZMod (2 * m)) + m = u := by
      have hh : (m : ZMod (2 * m)) + m = 0 := by
        rw [← 𝓇, ← two_mul, 𝓌]
      linear_combination hh
    dsimp [g]
    rw [harg]
    omega
  intro x hx
  have ha : x.val % (2 * t) < 2 * t := 𝓙 _ (by omega)
  have hb : u.val % (2 * t) < 2 * t := 𝓙 _ (by omega)
  have he : (x.val % (2 * t)) % t = (u.val % (2 * t)) % t := by
    simpa only [𝓊 _ htm] using hx
  have hum : (u + (m : ZMod (2 * m))).val % (2 * t) =
      (u.val % (2 * t) + t) % (2 * t) := by
    rw [residue_add hqn, 𝓆, residue_natCast hqn, hmrem]
  have hgx : g x = 0 := by
    rcases same_mod_half t _ _ ht ha hb he with he | he
    · exact (periodic_residue (2 * m) (2 * t) g hgq x u he).trans hgu
    · rw [← hum] at he
      exact (periodic_residue (2 * m) (2 * t) g hgq x (u + m) he).trans hgum
  dsimp [g] at hgx
  omega

def even_constant_classes (m d t : ℕ) [NeZero (2 * m)]
    (hq : (2 * m).gcd (2 * d) = 2 * t) (htm : t ∣ m) (htd : t ∣ d)
    (f : ZMod (2 * m) → ℤ) (u : ZMod (2 * m))
    (hd : ∀ x, f (x + (2 * d : ℕ)) - f x =
      (if x = u - (d : ZMod (2 * m)) ∨ x = u - d + m then 1 else 0) -
      (if x = u ∨ x = u + m then 1 else 0)) :
    ∀ x y, x.val % (2 * t) = y.val % (2 * t) →
      x.val % t ≠ u.val % t → f x = f y := by
  classical
  let F := fun x : ZMod (2 * m) => if x.val % t = u.val % t then (0 : ℤ) else f x
  have htn : t ∣ 2 * m := dvd_mul_of_dvd_right htm 2
  have hth : t ∣ 2 * d := dvd_mul_of_dvd_right htd 2
  have hu1 : (u - (d : ZMod (2 * m))).val % t = u.val % t :=
    residue_sub_multiple htn u d htd
  have hu2 : (u - (d : ZMod (2 * m)) + m).val % t = u.val % t := by
    rw [residue_add_multiple htn _ m htm, hu1]
  have hu3 : (u + (m : ZMod (2 * m))).val % t = u.val % t :=
    residue_add_multiple htn u m htm
  have hFp : 𝓄 F (2 * d : ℕ) := by
    intro x
    have hshift := residue_add_multiple htn x (2 * d) hth
    dsimp [F]
    rw [hshift]
    by_cases hx : x.val % t = u.val % t
    · simp only [if_pos hx]
    · simp only [if_neg hx]
      have hn1 : ¬(x = u - (d : ZMod (2 * m)) ∨ x = u - d + m) := by
        rintro (rfl | rfl)
        · exact hx hu1
        · exact hx hu2
      have hn2 : ¬(x = u ∨ x = u + (m : ZMod (2 * m))) := by
        rintro (rfl | rfl)
        · exact hx rfl
        · exact hx hu3
      have hh := hd x
      rw [if_neg hn1, if_neg hn2] at hh
      omega
  have hFq : 𝓄 F (2 * t : ℕ) := by
    simpa only [hq] using periodic_gcd (2 * m) (2 * d) F hFp
  intro x y hxy hx
  have hxy' : x.val % t = y.val % t := by
    have hh := congrArg (fun a => a % t) hxy
    simpa only [𝓊 _ (dvd_mul_left t 2)] using hh
  have hy : y.val % t ≠ u.val % t := by rwa [← hxy']
  have hh := periodic_residue (2 * m) (2 * t) F hFq x y hxy
  simpa only [F, if_neg hx, if_neg hy] using hh

def residue_eq_cast {n q : ℕ} [NeZero n] [NeZero q] (hqn : q ∣ n)
    (x y : ZMod n) : x.val % q = y.val % q ↔
      𝓦 hqn (ZMod q) x = 𝓦 hqn (ZMod q) y := by
  have hv (z : ZMod n) : (𝓦 hqn (ZMod q) z).val = z.val % q := by
    conv_lhs => rw [← 𝒲 z]
    rw [map_natCast, 𝓋]
  constructor
  · intro he
    apply 𝓖 q
    rwa [hv, hv]
  · intro he
    have hh := congrArg 𝓚 he
    rwa [hv, hv] at hh

def center_class_count (m q : ℕ) [NeZero (2 * m)] [NeZero q]
    (hqn : q ∣ 2 * m) (B : Finset (ZMod (2 * m)))
    (hB : B.card = m + 1) (a : ZMod (2 * m))
    (ha : ∀ x ∈ B, ∀ y ∈ B, x + y = a + a → x = y) :
    2 * ((𝓉.filter (fun x : ZMod (2 * m) => x.val % q = a.val % q)).filter
      (fun x => x ∈ B)).card = (2 * m) / q + if q ∣ m then 2 else 1 := by
  classical
  let C := 𝓉.filter (fun x : ZMod (2 * m) => x.val % q = a.val % q)
  have hqpos : 0 < q := 𝔒 (NeZero.ne q)
  have hmpos : 0 < m := by have := NeZero.ne (2 * m); omega
  let ψ := 𝓦 hqn (ZMod q)
  have hC : ∀ x, x ∈ C ↔ a + a - x ∈ C := by
    intro x
    simp only [C, 𝒠, 𝓂, true_and]
    rw [residue_eq_cast hqn, residue_eq_cast hqn]
    change ψ x = ψ a ↔ ψ (a + a - x) = ψ a
    simp only [map_sub, map_add]
    constructor <;> intro hh <;> linear_combination -hh
  have hshift : (a + (m : ZMod (2 * m))).val % q = a.val % q ↔ q ∣ m := by
    rw [residue_eq_cast hqn]
    change ψ (a + (m : ZMod (2 * m))) = ψ a ↔ q ∣ m
    rw [map_add, map_natCast, add_eq_left, 𝓐]
  have hane : a ≠ a + (m : ZMod (2 * m)) := by
    intro he
    have hz : (m : ZMod (2 * m)) = 0 := by linear_combination -he
    have hh := congrArg 𝓚 hz
    rw [𝒸 (by omega), 𝓗] at hh
    omega
  have hF : (C.filter (fun x => x + x = a + a)).card = if q ∣ m then 2 else 1 := by
    by_cases hqm : q ∣ m
    · rw [if_pos hqm]
      have he : C.filter (fun x => x + x = a + a) = {a, a + (m : ZMod (2 * m))} := by
        ext x
        simp only [C, 𝒠, 𝓂, true_and,
          even_double_roots, 𝒩, 𝒦]
        constructor
        · exact fun hh => hh.2
        · rintro (rfl | rfl)
          · exact ⟨rfl, Or.inl rfl⟩
          · exact ⟨hshift.mpr hqm, Or.inr rfl⟩
      rw [he]
      simp [hane]
    · rw [if_neg hqm]
      have he : C.filter (fun x => x + x = a + a) = {a} := by
        ext x
        simp only [C, 𝒠, 𝓂, true_and,
          even_double_roots, 𝒦]
        constructor
        · rintro ⟨hx, rfl | rfl⟩
          · rfl
          · exact False.elim (hqm (hshift.mp hx))
        · rintro rfl
          exact ⟨rfl, Or.inl rfl⟩
      rw [he, 𝒿]
  have hc := reflection_count (2 * m) B C (by omega) (a + a) ha hC
  have hcc : C.card = (2 * m) / q :=
    residue_class_card (2 * m) q (a.val % q) hqpos hqn (𝓙 _ hqpos)
  rw [hcc, hF] at hc
  exact hc

def paired_card (m : ℕ) [NeZero (2 * m)] (P : Finset (ZMod (2 * m)))
    (hp : ∀ x, x ∈ P ↔ x + (m : ZMod (2 * m)) ∈ P) :
    P.card = 2 * ((𝒣 m).filter (fun x : ℕ => (x : ZMod (2 * m)) ∈ P)).card := by
  classical
  let E := (𝒣 m).filter (fun x : ℕ => (x : ZMod (2 * m)) ∈ P)
  let L := E.image (fun x : ℕ => (x : ZMod (2 * m)))
  let U := E.image (fun x : ℕ => ((x + m : ℕ) : ZMod (2 * m)))
  have hm : 0 < m := by have := NeZero.ne (2 * m); omega
  have hE (x : ℕ) (hx : x ∈ E) : x < m :=
    𝒡.mp (𝒠.mp hx).1
  have he : P = L ∪ U := by
    ext z
    constructor
    · intro hz
      have hzlt := 𝓑 z
      by_cases hzlo : z.val < m
      · apply 𝓎
        refine 𝒞.mpr ⟨z.val, ?_, 𝒲 z⟩
        exact 𝒠.mpr ⟨𝒡.mpr hzlo, by
          simpa only [𝒲] using hz⟩
      · have hsub : z.val - m < m := by omega
        have hsum : z.val - m + m = z.val := by omega
        have hzcast : ((z.val - m : ℕ) : ZMod (2 * m)) + m = z := by
          rw [← 𝓇, hsum, 𝒲]
        apply 𝓁
        refine 𝒞.mpr ⟨z.val - m, ?_, ?_⟩
        · exact 𝒠.mpr ⟨𝒡.mpr hsub,
            (hp _).mpr (by rwa [hzcast])⟩
        · rw [hsum, 𝒲]
    · intro hz
      rcases 𝒺.mp hz with hz | hz
      · obtain ⟨x, hx, rfl⟩ := 𝒞.mp hz
        exact (𝒠.mp hx).2
      · obtain ⟨x, hx, rfl⟩ := 𝒞.mp hz
        rw [𝓇]
        exact (hp _).mp (𝒠.mp hx).2
  have hd : Disjoint L U := by
    rw [𝓅]
    intro z hzL hzU
    obtain ⟨x, hx, rfl⟩ := 𝒞.mp hzL
    obtain ⟨y, hy, he⟩ := 𝒞.mp hzU
    have hxlt := hE x hx
    have hylt := hE y hy
    have hnat := cast_injective_below (2 * m) (by omega : y + m < 2 * m)
      (by omega : x < 2 * m) he
    omega
  have hL : L.card = E.card := by
    apply 𝒰
    intro x hx y hy he
    exact cast_injective_below (2 * m) (by have := hE x hx; omega)
      (by have := hE y hy; omega) he
  have hU : U.card = E.card := by
    apply 𝒰
    intro x hx y hy he
    have hnat := cast_injective_below (2 * m) (by have := hE x hx; omega : x + m < 2 * m)
      (by have := hE y hy; omega : y + m < 2 * m) he
    omega
  change P.card = 2 * E.card
  calc
    P.card = L.card + U.card := by rw [he, 𝒼 hd]
    _ = 2 * E.card := by rw [hL, hU]; omega

def doubled_sum_mem (A : Finset ℕ) (m x y : ℕ)
    (hx : x < m) (hy : y < m) (hne : x ≠ y)
    (hxA : x ∈ A) (hxmA : x + m ∈ A) (hyA : y ∈ A) (hymA : y + m ∈ A)
    (hD : ∀ b, b < 2 * m → b ∉ A →
      b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A →
      2 * m + b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A → False) :
    x + y ∈ A := by
  by_contra hh
  apply hD (x + y) (by omega) hh
  · exact OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset hxA hyA hne
  · have hs := OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset hxmA hymA
      (by omega : x + m ≠ y + m)
    have he : x + m + (y + m) = 2 * m + (x + y) := by omega
    exact he ▸ hs

def cyclic_period_from_lower (A : Finset ℕ) (m : ℕ) [NeZero (2 * m)]
    (hA : ∀ a ∈ A, a ≤ 2 * m)
    (hp : ∀ x, x < m → (x ∈ A ↔ x + m ∈ A)) :
    ∀ x : ZMod (2 * m),
      x ∈ (A.erase (2 * m)).image (fun a : ℕ => (a : ZMod (2 * m))) ↔
      x + m ∈ (A.erase (2 * m)).image (fun a : ℕ => (a : ZMod (2 * m))) := by
  intro x
  have hxlt := 𝓑 x
  have hx : x = (x.val : ZMod (2 * m)) := (𝒲 x).symm
  by_cases hlo : x.val < m
  · rw [hx, ← 𝓇, mem_cyclic_image A (2 * m) x.val hA hxlt,
      mem_cyclic_image A (2 * m) (x.val + m) hA (by omega)]
    exact hp x.val hlo
  · have hsub : x.val - m < m := by omega
    have hsum : x.val - m + m = x.val := by omega
    have he : (x.val : ZMod (2 * m)) + m = ((x.val - m : ℕ) : ZMod (2 * m)) := by
      have hh : x.val + m = (x.val - m) + 2 * m := by omega
      rw [← 𝓇, hh, 𝓇, 𝓌, add_zero]
    rw [hx, he, mem_cyclic_image A (2 * m) x.val hA hxlt,
      mem_cyclic_image A (2 * m) (x.val - m) hA (by omega)]
    simpa only [hsum] using (hp (x.val - m) hsub).symm

def periodic_no_double_impossible (A : Finset ℕ) (m : ℕ) (hm : 6 ≤ m)
    (hn : 2 * m ∈ A) (hA : ∀ a ∈ A, a ≤ 2 * m) (hk : A.card = m + 2)
    (hp : ∀ x, x < m → (x ∈ A ↔ x + m ∈ A))
    (hD : ∀ b, b < 2 * m → b ∉ A →
      b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A →
      2 * m + b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A → False) : False := by
  classical
  have : NeZero m := ⟨by omega⟩
  have : NeZero (2 * m) := ⟨by omega⟩
  let B := (A.erase (2 * m)).image (fun a : ℕ => (a : ZMod (2 * m)))
  let E := (𝒣 m).filter (fun a => a ∈ A)
  let C := E.image (fun a : ℕ => (a : ZMod m))
  have hE (a : ℕ) (ha : a ∈ E) : a < m ∧ a ∈ A := by
    obtain ⟨ha1, ha2⟩ := 𝒠.mp ha
    exact ⟨𝒡.mp ha1, ha2⟩
  have hCB : B.card = m + 1 := by
    rw [cyclic_image_card A (2 * m) hn hA, hk]
    omega
  have hEB : ((𝒣 m).filter (fun x : ℕ => (x : ZMod (2 * m)) ∈ B)) = E := by
    apply 𝔊
    intro x hx
    exact mem_cyclic_image A (2 * m) x hA (by have := 𝒡.mp hx; omega)
  have h2E : 2 * E.card = m + 1 := by
    have hh := paired_card m B (cyclic_period_from_lower A m hA hp)
    rw [hCB, hEB] at hh
    exact hh.symm
  have hCC : C.card = E.card := by
    apply 𝒰
    intro a ha b hb he
    exact cast_injective_below m (hE a ha).1 (hE b hb).1 he
  have hCdense : C.card = m / 2 + 1 := by omega
  have hmiss : ∀ s ∈ 𝓉           \ C, ∀ x ∈ C, ∀ y ∈ C, x + y = s → x = y := by
    intro s hs x hx y hy hxy
    have hsnot := (𝒤.mp hs).2
    obtain ⟨a, ha, rfl⟩ := 𝒞.mp hx
    obtain ⟨b, hb, rfl⟩ := 𝒞.mp hy
    by_cases hab : a = b
    · exact congrArg 𝔤 hab
    · have ha1 := hE a ha
      have hb1 := hE b hb
      have hsA := doubled_sum_mem A m a b ha1.1 hb1.1 hab ha1.2
        ((hp a ha1.1).mp ha1.2) hb1.2 ((hp b hb1.1).mp hb1.2) hD
      let z := (a + b) % m
      have hz : z < m := 𝓙 _ (by omega)
      have hzA : z ∈ A := by
        rcases small_mod m (a + b) z (by omega) hz rfl with he | he
        · exact he ▸ hsA
        · exact (hp z hz).mpr (he ▸ hsA)
      have hzE : z ∈ E := 𝒠.mpr ⟨𝒡.mpr hz, hzA⟩
      have hcast : (z : ZMod m) = (a : ZMod m) + b := by simp [z, 𝓇]
      exact False.elim (hsnot (𝒞.mpr ⟨z, hzE, hcast.trans hxy⟩))
  have hmisscard := cyclic_missing_bound m C (𝓉 \ C) hCdense hmiss
  have htotal := 𝓓 (𝓹 C)
  rw [𝓾, 𝔖] at htotal
  omega

def natural_class_card (A : Finset ℕ) (n q c : ℕ) [NeZero n]
    (hA : ∀ a ∈ A, a ≤ n) :
    ((𝓉.filter (fun x : ZMod n => x.val % q = c)).filter
      (fun x => x ∈ (A.erase n).image (fun a : ℕ => (a : ZMod n)))).card =
    ((𝒣 n).filter (fun a => a % q = c ∧ a ∈ A)).card := by
  classical
  let E := (𝒣 n).filter (fun a => a % q = c ∧ a ∈ A)
  have he : E.image (fun a : ℕ => (a : ZMod n)) =
      (𝓉.filter (fun x : ZMod n => x.val % q = c)).filter
      (fun x => x ∈ (A.erase n).image (fun a : ℕ => (a : ZMod n))) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, rfl⟩ := 𝒞.mp hx
      obtain ⟨ha1, ha2, ha3⟩ := 𝒠.mp ha
      have hal := 𝒡.mp ha1
      exact 𝒠.mpr ⟨𝒠.mpr ⟨𝓂 _, by
        simpa only [𝒸 hal] using ha2⟩,
        (mem_cyclic_image A n a hA hal).mpr ha3⟩
    · intro hx
      obtain ⟨hx1, hx2⟩ := 𝒠.mp hx
      have hxrem := (𝒠.mp hx1).2
      refine 𝒞.mpr ⟨x.val, 𝒠.mpr
        ⟨𝒡.mpr (𝓑 x), hxrem, ?_⟩, 𝒲 x⟩
      exact (mem_cyclic_image A n x.val hA (𝓑 x)).mp
        (by simpa only [𝒲] using hx2)
  rw [← he]
  apply 𝒰
  intro a ha b hb hab
  exact cast_injective_below n (𝒡.mp (𝒠.mp ha).1)
    (𝒡.mp (𝒠.mp hb).1) hab

def indicator_membership {α : Type*} [DecidableEq α] (B : Finset α) (x y : α)
    (h : (if x ∈ B then (1 : ℤ) else 0) = (if y ∈ B then (1 : ℤ) else 0)) :
    x ∈ B ↔ y ∈ B := by
  split_ifs at h <;> simp_all

def three_mod (t p x : ℕ) (ht : 0 < t) (hx : x < 3 * t)
    (he : x % t = p) : x = p ∨ x = p + t ∨ x = p + 2 * t := by
  have hq : x / t < 3 := (𝓵 ht).mpr (by omega)
  have hh := 𝓡 x t
  rw [he] at hh
  interval_cases h : x / t <;> omega

def mod_double_class (t p x : ℕ) (ht : 0 < t) (hp : p < t)
    (hx : x % t = p) : x % (2 * t) = p ∨ x % (2 * t) = p + t := by
  have hlt := 𝓙 x (by omega : 0 < 2 * t)
  have hmod : x % (2 * t) % t = p := by
    rwa [𝓊 _ (dvd_mul_left t 2)]
  exact small_mod t _ p hlt hp hmod

def same_class_sum (t p x y : ℕ) (ht : 0 < t) (hp : p < t)
    (hx : x % t = p) (hxy : x % (2 * t) = y % (2 * t)) :
    (x + y) % (2 * t) = 2 * p := by
  rw [𝓆, ← hxy]
  rcases mod_double_class t p x ht hp hx with hh | hh
  · rw [hh, 𝒵 (by omega)]
    omega
  · rw [hh]
    have he : p + t + (p + t) = 2 * p + 2 * t := by omega
    rw [he, 𝔘, 𝒵 (by omega)]

def full_zero_no_double_impossible (A : Finset ℕ) (m t r p : ℕ)
    (ht : 0 < t) (hp : 0 < p) (hpt : p < t) (hr : 3 ≤ r) (hm : m = t * r)
    (hEcard : 2 * ((𝒣 m).filter (fun x => x % t = p ∧ x ∈ A)).card = r + 1)
    (hpair : ∀ x, x < m → x % t = p → (x ∈ A ↔ x + m ∈ A))
    (hfull : ∀ x, x < 2 * m → x % (2 * t) = 0 → x ∈ A)
    (hempty : ∀ x, x < 2 * m → x % (2 * t) = 2 * p → x ∉ A)
    (hD : ∀ b, b < 2 * m → b ∉ A →
      b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A →
      2 * m + b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A → False) : False := by
  classical
  let E := (𝒣 m).filter (fun x => x % t = p ∧ x ∈ A)
  have hi (x : ℕ) (hx : x ∈ E) : x < m ∧ x % t = p ∧ x ∈ A := by
    obtain ⟨hx1, hx2, hx3⟩ := 𝒠.mp hx
    exact ⟨𝒡.mp hx1, hx2, hx3⟩
  have hinj : 𝔆 (fun x => x % (2 * t)) (E : Set ℕ) := by
    intro x hx y hy hxy
    by_contra hne
    have hxi := hi x hx
    have hyi := hi y hy
    have hs := doubled_sum_mem A m x y hxi.1 hyi.1 hne hxi.2.2
      ((hpair x hxi.1 hxi.2.1).mp hxi.2.2) hyi.2.2
      ((hpair y hyi.1 hyi.2.1).mp hyi.2.2) hD
    exact hempty (x + y) (by omega) (same_class_sum t p x y ht hpt hxi.2.1 hxy) hs
  have hE2 : E.card ≤ 2 := by
    apply (𝓃 (fun x => x % (2 * t))
      (t := {p, p + t}) ?_ hinj).trans 𝔌
    intro x hx
    change x % (2 * t) ∈ ({p, p + t} : Finset ℕ)
    simp only [𝒩, 𝒦]
    exact mod_double_class t p x ht hpt (hi x hx).2.1
  change 2 * E.card = r + 1 at hEcard
  have hr3 : r = 3 := by omega
  have hEeq : E.card = 2 := by omega
  have hm3 : m = 3 * t := by rw [hm, hr3]; omega
  have hsub : E ⊆ {p, p + t, p + 2 * t} := by
    intro x hx
    have hxi := hi x hx
    simp only [𝒩, 𝒦]
    exact three_mod t p x ht (by omega) hxi.2.1
  have hnotboth : ¬(p ∈ E ∧ p + 2 * t ∈ E) := by
    rintro ⟨h1, h2⟩
    have he := hinj h1 h2 (by simp [𝔘])
    omega
  have hmiddle : p + t ∈ E := by
    by_contra hh
    have hsmall : E.card ≤ 1 := by
      apply 𝔲.mpr
      intro x hx y hy
      have hx1 := hsub hx
      have hy1 := hsub hy
      simp only [𝒩, 𝒦] at hx1 hy1
      rcases hx1 with rfl | rfl | rfl <;> rcases hy1 with rfl | rfl | rfl
      all_goals first | rfl | exact False.elim (hh hx) | exact False.elim (hh hy) |
        exact False.elim (hnotboth ⟨hx, hy⟩) | exact False.elim (hnotboth ⟨hy, hx⟩)
    omega
  have hends : p ∈ E ∨ p + 2 * t ∈ E := by
    by_contra hh
    have hsmall : E.card ≤ 1 := by
      apply (𝒬 (show E ⊆ {p + t} from ?_)).trans (by simp)
      intro x hx
      have hx1 := hsub hx
      simp only [𝒩, 𝒦] at hx1 ⊢
      rcases hx1 with rfl | rfl | rfl
      · exact False.elim (hh (Or.inl hx))
      · rfl
      · exact False.elim (hh (Or.inr hx))
    omega
  have h2t : 2 * t ∈ A := hfull (2 * t) (by omega) (by simp)
  have h4t : 4 * t ∈ A := hfull (4 * t) (by omega) (by
    have he : 4 * t = 2 * t * 2 := by omega
    rw [he, 𝓿])
  have hmidA : p + t ∈ A := (hi _ hmiddle).2.2
  rcases hends with hleft | hright
  · have hleftA := (hi _ hleft).2.2
    have hrightnot : p + 2 * t ∉ A := by
      intro hh
      exact hnotboth ⟨hleft, 𝒠.mpr ⟨𝒡.mpr (by omega),
        by simp [𝓆, 𝒵 hpt], hh⟩⟩
    have hhigh : p + 4 * t ∈ A := by
      have hh := (hpair (p + t) (by omega) (by simp [𝒵 hpt])).mp hmidA
      have he : p + t + m = p + 4 * t := by omega
      exact he ▸ hh
    apply hD (p + 2 * t) (by omega) hrightnot
    · exact OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset hleftA h2t (by omega)
    · have hh := OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset hhigh h4t (by omega)
      have he : p + 4 * t + 4 * t = 2 * m + (p + 2 * t) := by omega
      exact he ▸ hh
  · have hrightA := (hi _ hright).2.2
    have hleftnot : p ∉ A := by
      intro hh
      exact hnotboth ⟨𝒠.mpr ⟨𝒡.mpr (by omega), 𝒵 hpt, hh⟩, hright⟩
    have hholenot : p + 3 * t ∉ A := by
      intro hh
      apply hleftnot
      apply (hpair p (by omega) (𝒵 hpt)).mpr
      simpa only [hm3] using hh
    have hhigh : p + 5 * t ∈ A := by
      have hh := (hpair (p + 2 * t) (by omega)
        (by simp [𝓆, 𝒵 hpt])).mp hrightA
      have he : p + 2 * t + m = p + 5 * t := by omega
      exact he ▸ hh
    apply hD (p + 3 * t) (by omega) hholenot
    · have hh := OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset hmidA h2t (by omega)
      have he : p + t + 2 * t = p + 3 * t := by omega
      exact he ▸ hh
    · have hh := OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset hhigh h4t (by omega)
      have he : p + 5 * t + 4 * t = 2 * m + (p + 3 * t) := by omega
      exact he ▸ hh

set_option maxHeartbeats 800000 in
def shifted_full_no_double_impossible (A : Finset ℕ) (m t r c : ℕ)
    (ht : 0 < t) (hr : 3 ≤ r) (hm : m = t * r) (hmrem : m % (2 * t) = t)
    (hc : c < 2 * t) (hcpart : c % t ≠ 0) (hcA : c ∈ A) (hcmA : c + m ∉ A)
    (hclass : 2 ≤ ((𝒣 (2 * m)).filter (fun x => x % (2 * t) = t ∧ x ∈ A)).card)
    (hconst : ∀ x y, x < 2 * m → y < 2 * m → x % (2 * t) = y % (2 * t) →
      x % t ≠ 0 → (x ∈ A ↔ y ∈ A))
    (hD : ∀ b, b < 2 * m → b ∉ A →
      b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A →
      2 * m + b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A → False) : False := by
  classical
  let S := (𝒣 (2 * m)).filter (fun x => x % (2 * t) = t ∧ x ∈ A)
  change 2 ≤ S.card at hclass
  have hordered : ∃ x ∈ S, ∃ y ∈ S, x < y := by
    obtain ⟨x, hx, y, hy, hne⟩ := 𝓠.mp (by omega : 1 < S.card)
    rcases lt_or_gt_of_ne hne with hh | hh
    · exact ⟨x, hx, y, hy, hh⟩
    · exact ⟨y, hy, x, hx, hh⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hordered
  obtain ⟨hx1, hxr, hxA⟩ := 𝒠.mp hx
  obtain ⟨hy1, hyr, hyA⟩ := 𝒠.mp hy
  have hxn := 𝒡.mp hx1
  have hyn := 𝒡.mp hy1
  have hxd := 𝓡 x (2 * t)
  have hyd := 𝓡 y (2 * t)
  rw [hxr] at hxd
  rw [hyr] at hyd
  have hquot : x / (2 * t) < y / (2 * t) := by
    by_contra hh
    have hmul := Nat.mul_le_mul_left (2 * t) (by omega : y / (2 * t) ≤ x / (2 * t))
    omega
  have hyquot : y / (2 * t) < r := (𝓵 (by omega)).mpr (by nlinarith)
  let j := y / (2 * t) - x / (2 * t)
  have hj : 1 ≤ j ∧ j < r := by
    exact (show ∀ a b k : ℕ, a < b → b < k → 1 ≤ b - a ∧ b - a < k by
      intro a b k hab hbk
      omega) _ _ _ hquot hyquot
  have hjq : x / (2 * t) + j = y / (2 * t) := by dsimp only [j]; omega
  have hstep : y = x + j * (2 * t) := by
    have hmul := congrArg (fun a => (2 * t) * a) hjq
    nlinarith only [hxd, hyd, hmul]
  let z := c + (r - j) * (2 * t)
  have hcn : c < 2 * m := by nlinarith
  have hcmn : c + m < 2 * m := by nlinarith
  have hzn : z < 2 * m := by
    have hmul := Nat.mul_le_mul_right (2 * t) (show r - j + 1 ≤ r by omega)
    dsimp only [z]
    nlinarith only [hm, hc, hmul]
  have hzr : z % (2 * t) = c := by
    dsimp [z]
    simp [𝓆, 𝒵 hc]
  have hzt : z % t = c % t := by
    dsimp [z]
    simp [𝓆, Nat.mul_mod]
  have hzA : z ∈ A := (hconst z c hzn hcn (by rwa [𝒵 hc])
    (by rwa [hzt])).mpr hcA
  have hxt : x % t = 0 := by
    have hh := congrArg (fun a => a % t) hxr
    simpa only [𝓊 _ (dvd_mul_left t 2), 𝔡] using hh
  have hxc : x ≠ c := by
    intro he
    rw [he] at hxt
    exact hcpart hxt
  have hyz : y ≠ z := by
    intro he
    have hyt : y % t = 0 := by
      have hh := congrArg (fun a => a % t) hyr
      simpa only [𝓊 _ (dvd_mul_left t 2), 𝔡] using hh
    rw [he, hzt] at hyt
    exact hcpart hyt
  have hsum : 2 * m + (x + c) = y + z := by
    dsimp only [z]
    have hjr : r - j + j = r := by omega
    have hmul := congrArg (fun a => a * (2 * t)) hjr
    nlinarith only [hm, hstep, hmul]
  have hbn : x + c < 2 * m := by omega
  have hbr : (x + c) % (2 * t) = (c + m) % (2 * t) := by
    rw [𝓆, hxr, 𝓆 c m, hmrem]
    exact congrArg (fun z => z % (2 * t)) (𝔉 t (c % (2 * t)))
  have hbt : (x + c) % t ≠ 0 := by
    simpa only [𝓆, hxt, zero_add, 𝓯] using hcpart
  have hbnot : x + c ∉ A := fun hh => hcmA ((hconst (x + c) (c + m) hbn hcmn hbr hbt).mp hh)
  apply hD (x + c) hbn hbnot
  · exact OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset hxA hcA hxc
  · rw [hsum]
    exact OMA.R_arxiv_2608_04760_R2.add_mem_restrictedSumset hyA hzA hyz

def partial_zero_no_double_impossible (A : Finset ℕ) (m t r : ℕ)
    (ht : 0 < t) (hr : 3 ≤ r) (hm : m = t * r) (hmrem : m % (2 * t) = t)
    (hm6 : 6 ≤ m) (hn : 2 * m ∈ A) (hA : ∀ a ∈ A, a ≤ 2 * m) (hk : A.card = m + 2)
    (hclass : 2 ≤ ((𝒣 (2 * m)).filter (fun x => x % (2 * t) = t ∧ x ∈ A)).card)
    (hconst : ∀ x y, x < 2 * m → y < 2 * m → x % (2 * t) = y % (2 * t) →
      x % t ≠ 0 → (x ∈ A ↔ y ∈ A))
    (hpair : ∀ x, x < m → x % t = 0 → (x ∈ A ↔ x + m ∈ A))
    (hD : ∀ b, b < 2 * m → b ∉ A →
      b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A →
      2 * m + b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A → False) : False := by
  by_cases hs : ∃ c, c < 2 * t ∧ c % t ≠ 0 ∧ c ∈ A ∧ c + m ∉ A
  · obtain ⟨c, hc, hct, hcA, hcmA⟩ := hs
    exact shifted_full_no_double_impossible A m t r c ht hr hm hmrem hc hct hcA hcmA hclass hconst hD
  · have hshift (c : ℕ) (hc : c < 2 * t) (hct : c % t ≠ 0) (hcA : c ∈ A) : c + m ∈ A := by
      by_contra hh
      exact hs ⟨c, hc, hct, hcA, hh⟩
    have htm : t ∣ m := ⟨r, hm⟩
    have hqn : 2 * t ∣ 2 * m := ⟨r, by nlinarith⟩
    have hforward (x y : ℕ) (hxn : x < 2 * m) (hyn : y < 2 * m)
        (hxt : x % t ≠ 0) (hyt : y % t ≠ 0)
        (hxy : y % (2 * t) = (x + m) % (2 * t)) (hxA : x ∈ A) : y ∈ A := by
      let c := x % (2 * t)
      have hc : c < 2 * t := 𝓙 _ (by omega)
      have hcn : c < 2 * m := by nlinarith
      have hcmn : c + m < 2 * m := by nlinarith
      have hct : c % t ≠ 0 := by
        dsimp [c]
        rwa [𝓊 _ (dvd_mul_left t 2)]
      have hcA : c ∈ A := (hconst x c hxn hcn
        (by dsimp [c]; rw [𝓯]) hxt).mp hxA
      have hcmA := hshift c hc hct hcA
      have hrem : y % (2 * t) = (c + m) % (2 * t) := by
        rw [hxy]
        dsimp [c]
        simp only [𝓆, 𝓯]
      exact (hconst y (c + m) hyn hcmn hrem hyt).mpr hcmA
    have hp : ∀ x, x < m → (x ∈ A ↔ x + m ∈ A) := by
      intro x hx
      by_cases hxt : x % t = 0
      · exact hpair x hx hxt
      · have hxmt : (x + m) % t ≠ 0 := by
          simpa only [𝓆, 𝓩 htm, add_zero, 𝓯] using hxt
        constructor
        · exact hforward x (x + m) (by omega) (by omega) hxt hxmt rfl
        · apply hforward (x + m) x (by omega) (by omega) hxmt hxt
          have he : x + m + m = x + 2 * m := by omega
          rw [he, 𝓆, 𝓩 hqn, add_zero, 𝓯]
    exact periodic_no_double_impossible A m hm6 hn hA hk hp hD

set_option maxHeartbeats 1000000 in
def even_centers_no_double_impossible (A : Finset ℕ) (m u v : ℕ)
    (hm6 : 6 ≤ m) (h0 : 0 ∈ A) (hn : 2 * m ∈ A) (hA : ∀ a ∈ A, a ≤ 2 * m)
    (hk : A.card = m + 2) (huv : u < v) (hvm : v < m) (huA : 2 * u ∉ A)
    (huR : 2 * u ∉ OMA.S_arxiv_2608_04760.restrictedSumset A)
    (humR : 2 * m + 2 * u ∉ OMA.S_arxiv_2608_04760.restrictedSumset A)
    (hvR : 2 * v ∉ OMA.S_arxiv_2608_04760.restrictedSumset A)
    (hvmR : 2 * m + 2 * v ∉ OMA.S_arxiv_2608_04760.restrictedSumset A)
    (hD : ∀ b, b < 2 * m → b ∉ A →
      b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A →
      2 * m + b ∈ OMA.S_arxiv_2608_04760.restrictedSumset A → False) : False := by
  classical
  have : NeZero (2 * m) := ⟨by omega⟩
  let B := (A.erase (2 * m)).image (fun a : ℕ => (a : ZMod (2 * m)))
  let f := fun x : ZMod (2 * m) => if x ∈ B then (1 : ℤ) else 0
  let d := v - u
  let t := m.gcd d
  let r := m / t
  let p := u % t
  have hum : u < m := by omega
  have hdpos : 0 < d := by dsimp only [d]; omega
  have hdm : d < m := by dsimp only [d]; omega
  have ht : 0 < t := 𝓲                       d (by omega)
  have : NeZero t := ⟨by omega⟩
  have : NeZero (2 * t) := ⟨by omega⟩
  have htm : t ∣ m := 𝔁                m d
  have htd : t ∣ d := 𝔗                 m d
  have hm : m = t * r := (𝓻 htm).symm
  have hq : (2 * m).gcd (2 * d) = 2 * t := 𝔛 2 m d
  have hqn : 2 * t ∣ 2 * m := ⟨r, by nlinarith only [hm]⟩
  have htn : t ∣ 2 * m := dvd_mul_of_dvd_right htm 2
  have hpt : p < t := 𝓙          u ht
  have hBc : B.card = m + 1 := by
    rw [cyclic_image_card A (2 * m) hn hA, hk]
    omega
  have huc : ∀ x ∈ B, ∀ y ∈ B, x + y = (u : ZMod (2 * m)) + u → x = y := by
    intro x hx y hy hxy
    have he : ((2 * u : ℕ) : ZMod (2 * m)) = (u : ZMod (2 * m)) + u := by push_cast; ring
    exact nat_cyclic_missing A (2 * m) (2 * u) hA (by omega) huR humR x hx y hy (hxy.trans he.symm)
  have hvc : ∀ x ∈ B, ∀ y ∈ B, x + y = (v : ZMod (2 * m)) + v → x = y := by
    intro x hx y hy hxy
    have he : ((2 * v : ℕ) : ZMod (2 * m)) = (v : ZMod (2 * m)) + v := by push_cast; ring
    exact nat_cyclic_missing A (2 * m) (2 * v) hA (by omega) hvR hvmR x hx y hy (hxy.trans he.symm)
  have hvud : u + d = v := by dsimp only [d]; omega
  have hvudc : (u : ZMod (2 * m)) + d = v := by rw [← 𝓇           , hvud]
  have hshift : (v : ZMod (2 * m)) + v - (u + u) = ((2 * d : ℕ) : ZMod (2 * m)) := by
    push_cast
    linear_combination -2 * hvudc
  have hcenter : (u : ZMod (2 * m)) + u - v = u - d := by linear_combination hvudc
  have htr := even_translation m B hBc (u : ZMod (2 * m)) v huc hvc
  have htrans : ∀ x, f (x + (2 * d : ℕ)) - f x =
      (if x = (u : ZMod (2 * m)) - d ∨ x = u - d + m then 1 else 0) -
      (if x = (u : ZMod (2 * m)) ∨ x = u + m then 1 else 0) := by
    simpa only [hshift, hcenter, even_double_roots] using htr.1
  have hg : 𝓄 (fun x => f (x + (m : ZMod (2 * m))) - f x) (2 * d : ℕ) := by
    simpa only [hshift] using htr.2
  have hrdiv : (2 * m) / (2 * m).gcd (2 * d) = r := by
    rw [hq, show 2 * m = (2 * t) * r by nlinarith only [hm]]
    exact 𝓱 r (by omega)
  have horbit := even_orbit_odd m d hdpos hdm f (u : ZMod (2 * m)) htrans
  rw [hrdiv] at horbit
  obtain ⟨hrodd, hr⟩ := horbit
  have hmrem : m % (2 * t) = t := by
    have hrform : r = 2 * (r / 2) + 1 := by omega
    have hmul := congrArg (fun a => t * a) hrform
    have he : m = (2 * t) * (r / 2) + t := by nlinarith only [hm, hmul]
    rw [he, 𝓆, 𝓿, zero_add]
    simp only [𝒵 (show t < 2 * t by omega)]
  have hmzero : (m : ZMod (2 * m)) + m = 0 := by
    rw [← 𝓇, ← two_mul, 𝓌]
  have hfixed (x : ZMod (2 * m)) (hx : x + x = (u : ZMod (2 * m)) + u) : f x = 1 := by
    have hh := (cyclic_reflection (2 * m) B (by omega) ((u : ZMod (2 * m)) + u) huc).1 x
    have harg : (u : ZMod (2 * m)) + u - x = x := by linear_combination -hx
    rw [harg, if_pos hx] at hh
    change f x + f x = _ at hh
    omega
  have hfu := hfixed (u : ZMod (2 * m)) rfl
  have hfum := hfixed ((u : ZMod (2 * m)) + m) (by linear_combination hmzero)
  have hhalf := even_half_period m d t ht hq hmrem f (u : ZMod (2 * m)) hg (hfu.trans hfum.symm)
  have hconstant := even_constant_classes m d t hq htm htd f (u : ZMod (2 * m)) htrans
  have hpair : ∀ x, x < m → x % t = p → (x ∈ A ↔ x + m ∈ A) := by
    intro x hx hxp
    have hh := hhalf (x : ZMod (2 * m)) (by
      simpa only [𝒸 (by omega : x < 2 * m), 𝒸 (by omega : u < 2 * m)] using hxp)
    have hi := indicator_membership B ((x : ZMod (2 * m)) + m) (x : ZMod (2 * m)) hh
    rw [← 𝓇, mem_cyclic_image A (2 * m) (x + m) hA (by omega),
      mem_cyclic_image A (2 * m) x hA (by omega)] at hi
    exact hi.symm
  have hconst : ∀ x y, x < 2 * m → y < 2 * m → x % (2 * t) = y % (2 * t) →
      x % t ≠ p → (x ∈ A ↔ y ∈ A) := by
    intro x y hx hy hxy hxp
    have hh := hconstant (x : ZMod (2 * m)) (y : ZMod (2 * m))
      (by simpa only [𝒸 hx, 𝒸 hy] using hxy)
      (by simpa only [𝒸 hx, 𝒸 (by omega : u < 2 * m)] using hxp)
    have hi := indicator_membership B (x : ZMod (2 * m)) (y : ZMod (2 * m)) hh
    rwa [mem_cyclic_image A (2 * m) x hA hx, mem_cyclic_image A (2 * m) y hA hy] at hi
  let P := (𝓉.filter (fun x : ZMod (2 * m) => x.val % t = (u : ZMod (2 * m)).val % t)).filter
    (fun x => x ∈ B)
  have hPc : P.card = r + 1 := by
    have hh := center_class_count m t htn B hBc (u : ZMod (2 * m)) huc
    change 2 * P.card = _ at hh
    rw [if_pos htm] at hh
    have hdiv : (2 * m) / t = 2 * r := by
      rw [show 2 * m = t * (2 * r) by nlinarith only [hm]]
      exact 𝓱 (2 * r) ht
    rw [hdiv] at hh
    omega
  have hPperiod : ∀ x, x ∈ P ↔ x + (m : ZMod (2 * m)) ∈ P := by
    intro x
    have hres := residue_add_multiple htn x m htm
    simp only [P, 𝒠, 𝓂, true_and, hres]
    by_cases hx : x.val % t = (u : ZMod (2 * m)).val % t
    · have hh := indicator_membership B (x + (m : ZMod (2 * m))) x (hhalf x hx)
      exact and_congr Iff.rfl hh.symm
    · simp only [hx, false_and]
  have hEident : (𝒣 m).filter (fun x : ℕ => (x : ZMod (2 * m)) ∈ P) =
      (𝒣 m).filter (fun x => x % t = p ∧ x ∈ A) := by
    apply 𝔊
    intro x hx
    have hxl := 𝒡.mp hx
    simp only [P, B, 𝒠, 𝓂, true_and, 𝒸 (by omega : x < 2 * m), 𝒸 (by omega : u < 2 * m),
      mem_cyclic_image A (2 * m) x hA (by omega)]
    rfl
  have hEcard : 2 * ((𝒣 m).filter (fun x => x % t = p ∧ x ∈ A)).card = r + 1 := by
    have hh := paired_card m P hPperiod
    rw [hPc, hEident] at hh
    exact hh.symm
  by_cases hp0 : p = 0
  · have hclass : 2 ≤ ((𝒣 (2 * m)).filter (fun x => x % (2 * t) = t ∧ x ∈ A)).card := by
      have haex : ∃ a : ZMod (2 * m), a.val % (2 * t) = t ∧ a + a = (u : ZMod (2 * m)) + u := by
        have huclasses := mod_double_class t p u ht hpt rfl
        rw [hp0, zero_add] at huclasses
        rcases huclasses with hh | hh
        · refine ⟨(u : ZMod (2 * m)) + m, ?_, by linear_combination hmzero⟩
          rw [residue_add hqn, 𝓆, residue_natCast hqn, residue_natCast hqn,
            hh, hmrem, zero_add, 𝒵 (by omega)]
        · exact ⟨(u : ZMod (2 * m)), by rwa [residue_natCast hqn], rfl⟩
      obtain ⟨a, har, ha2⟩ := haex
      have haM : ∀ x ∈ B, ∀ y ∈ B, x + y = a + a → x = y := by
        intro x hx y hy he
        exact huc x hx y hy (he.trans ha2)
      have hh := center_class_count m (2 * t) hqn B hBc a haM
      have hnmid : ¬(2 * t ∣ m) := by
        intro hh
        have hz := 𝓩 hh
        omega
      rw [har, natural_class_card A (2 * m) (2 * t) t hA, if_neg hnmid] at hh
      have hdiv : (2 * m) / (2 * t) = r := by
        rw [show 2 * m = (2 * t) * r by nlinarith only [hm]]
        exact 𝓱 r (by omega)
      rw [hdiv] at hh
      omega
    apply partial_zero_no_double_impossible A m t r ht hr hm hmrem hm6 hn hA hk hclass
    · simpa only [hp0] using hconst
    · simpa only [hp0] using hpair
    · exact hD
  · have hppos : 0 < p := by omega
    have hfull : ∀ x, x < 2 * m → x % (2 * t) = 0 → x ∈ A := by
      intro x hx hxr
      have hxt : x % t = 0 := by
        have hh := congrArg (fun a => a % t) hxr
        simpa only [𝓊 _ (dvd_mul_left t 2), 𝔟] using hh
      exact (hconst x 0 hx (by omega) (by simpa only [𝔟] using hxr)
        (by omega)).mpr h0
    have hu2rem : (2 * u) % (2 * t) = 2 * p := by
      have hh := 𝓡 u t
      change p + t * (u / t) = u at hh
      have he : 2 * u = 2 * p + (2 * t) * (u / t) := by nlinarith only [hh]
      rw [he, 𝓆, 𝓿, add_zero]
      simp only [𝒵 (show 2 * p < 2 * t by omega)]
    have hempty : ∀ x, x < 2 * m → x % (2 * t) = 2 * p → x ∉ A := by
      intro x hx hxr hxA
      have hxt : x % t ≠ p := by
        intro he
        have hh := mod_double_class t p x ht hpt he
        omega
      exact huA ((hconst x (2 * u) hx (by omega) (hxr.trans hu2rem.symm) hxt).mp hxA)
    exact full_zero_no_double_impossible A m t r p ht hppos hpt hr hm hEcard hpair hfull hempty hD

def even_gap_parity (A : Finset ℕ) (m w : ℕ) (hm : 0 < m)
    (hn : 2 * m ∈ A) (hA : ∀ a ∈ A, a ≤ 2 * m) (hk : A.card = m + 2)
    (hw : w < 2 * m)
    (hwR : w ∉ OMA.S_arxiv_2608_04760.restrictedSumset A)
    (hmwR : 2 * m + w ∉ OMA.S_arxiv_2608_04760.restrictedSumset A) :
    w = 2 * (w / 2) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  let B := (A.erase (2 * m)).image (fun a : ℕ => (a : ZMod (2 * m)))
  have hc : B.card = (2 * m) / 2 + 1 := by
    rw [cyclic_image_card A (2 * m) hn hA, hk]
    omega
  obtain ⟨x, hx⟩ := (cyclic_reflection (2 * m) B hc (w : ZMod (2 * m))
    (nat_cyclic_missing A (2 * m) w hA hw hwR hmwR)).2
  have hh := double_val x (w : ZMod (2 * m)) hx
  rw [𝒸 hw] at hh
  omega

def even_gap_refinement (A : Finset ℕ) (m : ℕ) (hm : 6 ≤ m)
    (h0 : 0 ∈ A) (hn : 2 * m ∈ A) (hA : ∀ a ∈ A, a ≤ 2 * m) (hk : A.card = m + 2) :
    let R := OMA.S_arxiv_2608_04760.restrictedSumset A
    let H := 𝒣 (2 * m + 1) \ A
    2 ≤ (H.filter (fun w => w ∉ R ∧ 2 * m + w ∉ R)).card →
      0 < (H.filter (fun b => b ∈ R ∧ 2 * m + b ∈ R)).card := by
  classical
  let R := OMA.S_arxiv_2608_04760.restrictedSumset A
  let H := 𝒣 (2 * m + 1) \ A
  let W := H.filter (fun w => w ∉ R ∧ 2 * m + w ∉ R)
  let D := H.filter (fun b => b ∈ R ∧ 2 * m + b ∈ R)
  change 2 ≤ W.card → 0 < D.card
  intro hW
  by_contra hDzero
  have hD : ∀ b, b < 2 * m → b ∉ A → b ∈ R → 2 * m + b ∈ R → False := by
    intro b hb hbA hbR hmbR
    apply hDzero
    exact 𝒶.mpr ⟨b, 𝒠.mpr ⟨𝒤.mpr
      ⟨𝒡.mpr (by omega), hbA⟩, hbR, hmbR⟩⟩
  have hwinfo (w : ℕ) (hw : w ∈ W) : w < 2 * m ∧ w ∉ A ∧ w ∉ R ∧ 2 * m + w ∉ R := by
    obtain ⟨hwH, hwR, hmwR⟩ := 𝒠.mp hw
    obtain ⟨hwr, hwA⟩ := 𝒤.mp hwH
    have hwb := 𝒡.mp hwr
    have hwne : w ≠ 2 * m := fun he => hwA (he ▸ hn)
    exact ⟨by omega, hwA, hwR, hmwR⟩
  have hordered : ∃ w ∈ W, ∃ z ∈ W, w < z := by
    obtain ⟨w, hw, z, hz, hne⟩ := 𝓠.mp                  (by omega : 1 < W.card)
    rcases lt_or_gt_of_ne hne with he | he
    · exact ⟨w, hw, z, hz, he⟩
    · exact ⟨z, hz, w, hw, he⟩
  obtain ⟨w, hw, z, hz, hwz⟩ := hordered
  obtain ⟨hwm, hwA, hwR, hmwR⟩ := hwinfo w hw
  obtain ⟨hzm, hzA, hzR, hmzR⟩ := hwinfo z hz
  have hwe := even_gap_parity A m w (by omega) hn hA hk hwm hwR hmwR
  have hze := even_gap_parity A m z (by omega) hn hA hk hzm hzR hmzR
  apply even_centers_no_double_impossible A m (w / 2) (z / 2) hm h0 hn hA hk
    (by omega) (by omega)
  · simpa only [← hwe] using hwA
  · simpa only [← hwe] using hwR
  · simpa only [← hwe] using hmwR
  · simpa only [← hze] using hzR
  · simpa only [← hze] using hmzR
  · exact hD

def even_diameter_bound (A : Finset ℕ) (n : ℕ) (hk : 7 < A.card)
    (h0 : 0 ∈ A) (hn : n ∈ A) (hA : ∀ a ∈ A, a ≤ n)
    (hd : n + 4 = 2 * A.card) :
    3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card := by
  classical
  let m := A.card - 2
  have hm : 6 ≤ m := by dsimp only [m]; omega
  have hkc : A.card = m + 2 := by dsimp only [m]; omega
  have hnm : n = 2 * m := by omega
  have hnpos : 0 < n := by omega
  let R := OMA.S_arxiv_2608_04760.restrictedSumset A
  let H := 𝒣 (n + 1) \ A
  let W := H.filter (fun w => w ∉ R ∧ n + w ∉ R)
  let D := H.filter (fun b => b ∈ R ∧ n + b ∈ R)
  have hc := gap_count A n hnpos h0 hn hA
  change R.card + W.card + 2 = n + A.card + D.card at hc
  have hW := gap_bound A n hnpos hn hA (by omega)
  change W.card ≤ 2 at hW
  have hD : 2 ≤ W.card → 0 < D.card := by
    have hh := even_gap_refinement A m hm h0 (by rwa [← hnm])
      (by simpa only [← hnm] using hA) hkc
    simpa only [← hnm] using hh
  change 3 * A.card - 7 ≤ R.card
  by_cases hh : 2 ≤ W.card
  · have hpos := hD hh
    omega
  · omega

end H2Proof

def h2_proved :
    ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    A.gcd id = 1 → 2 * A.card ≤ l + 4 → l + 3 ≤ 2 * A.card →
      3 * A.card - 7 ≤ (OMA.S_arxiv_2608_04760.restrictedSumset A).card := by
  intro A l hk h0 hl hA _hg hlo hhi
  by_cases hd : l + 3 = 2 * A.card
  · exact H2Proof.odd_diameter_bound A l hk h0 hl hA hd
  · exact H2Proof.even_diameter_bound A l hk h0 hl hA (by omega)


namespace H3Proof

open OMA.S_arxiv_2608_04760
open OMA.R_arxiv_2608_04760_R2 (add_mem_restrictedSumset)

def mem_restricted {A : Finset ℕ} {s : ℕ} :
    s ∈ restrictedSumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ a + b = s := by
  constructor
  · intro hs
    obtain ⟨⟨a, b⟩, hp, he⟩ := 𝒞.mp hs
    obtain ⟨hm, hn⟩ := 𝒠.mp hp
    obtain ⟨ha, hb⟩ := 𝓺.mp hm
    exact ⟨a, ha, b, hb, hn, he⟩
  · rintro ⟨a, ha, b, hb, hn, rfl⟩
    exact add_mem_restrictedSumset ha hb hn

def restricted_mono {A B : Finset ℕ} (h : A ⊆ B) :
    restrictedSumset A ⊆ restrictedSumset B := by
  intro s hs
  obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hs
  exact add_mem_restrictedSumset (h ha) (h hb) hn

def restricted_pos {A : Finset ℕ} {s : ℕ} (hs : s ∈ restrictedSumset A) : 0 < s := by
  obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hs
  omega

def restricted_translate (C : Finset ℕ) (l : ℕ) :
    restrictedSumset (C.image (fun a => l + a)) =
      (restrictedSumset C).image (fun a => 2 * l + a) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a, ha, b, hb, hn, he⟩ := mem_restricted.mp hs
    obtain ⟨x, hx, rfl⟩ := 𝒞.mp ha
    obtain ⟨y, hy, rfl⟩ := 𝒞.mp hb
    apply 𝒞.mpr
    refine ⟨x + y, add_mem_restrictedSumset hx hy (by omega), ?_⟩
    omega
  · intro hs
    obtain ⟨v, hv, rfl⟩ := 𝒞.mp hs
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hv
    apply mem_restricted.mpr
    refine ⟨l + a, 𝒞.mpr ⟨a, ha, rfl⟩,
      l + b, 𝒞.mpr ⟨b, hb, rfl⟩, by omega, by omega⟩

def restricted_insert (C : Finset ℕ) (l : ℕ) (hl : l ∉ C) :
    restrictedSumset (insert l C) = restrictedSumset C ∪ C.image (fun a => l + a) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hs
    rcases 𝒩.mp ha with hla | haC
    · subst a
      have hbC : b ∈ C := (𝒩.mp hb).resolve_left (Ne.symm hn)
      exact 𝓁 _ (𝒞.mpr ⟨b, hbC, rfl⟩)
    · rcases 𝒩.mp hb with hlb | hbC
      · subst b
        exact 𝓁 _ (𝒞.mpr ⟨a, haC, 𝔉 _ _⟩)
      · exact 𝓎 _ (add_mem_restrictedSumset haC hbC hn)
  · intro hs
    rcases 𝒺.mp hs with hs | hs
    · exact restricted_mono (𝓳 _ _) hs
    · obtain ⟨a, ha, rfl⟩ := 𝒞.mp hs
      exact add_mem_restrictedSumset (𝓥 _ _)
        (𝓏 ha) (fun he => hl (he ▸ ha))

def erase_count (A : Finset ℕ) (l : ℕ) (hl : l ∈ A) :
    (restrictedSumset A).card = (A.erase l).card +
      (restrictedSumset (A.erase l) \ (A.erase l).image (fun a => l + a)).card := by
  have he : A = insert l (A.erase l) := (𝓬 hl).symm
  conv_lhs => rw [he, restricted_insert _ _ (𝓸 _ _)]
  have hu := 𝒻 (restrictedSumset (A.erase l)) ((A.erase l).image (fun a => l + a))
  have hd := 𝒹 (restrictedSumset (A.erase l)) ((A.erase l).image (fun a => l + a))
  rw [𝒴 _ (add_right_injective l)] at hu
  omega

def low_count (C : Finset ℕ) (N l : ℕ) (hNl : N < l) (hl : l ∉ C) :
    N + C.card ≤ (restrictedSumset (insert l C)).card +
      (𝒜 1 N \ restrictedSumset C).card := by
  let S := restrictedSumset C
  let T := C.image (fun a => l + a)
  have hlow : S ∩ 𝒜 1 N ⊆ S \ T := by
    intro s hs
    obtain ⟨hsS, hsI⟩ := 𝒢.mp hs
    refine 𝒤.mpr ⟨hsS, ?_⟩
    intro hsT
    obtain ⟨a, ha, he⟩ := 𝒞.mp hsT
    have hb := 𝒝.mp hsI
    omega
  have hc := 𝒬 hlow
  have hp := 𝒹 (𝒜 1 N) S
  rw [𝓈, 𝓢 (𝒜 1 N) S] at hp
  have hu : (restrictedSumset (insert l C)).card = C.card + (S \ T).card := by
    rw [restricted_insert C l hl]
    have hu := 𝒻 S T
    have hd := 𝒹 S T
    have ht : T.card = C.card := 𝒴 _ (add_right_injective l)
    change (S ∪ T).card = C.card + (S \ T).card
    omega
  change N + C.card ≤ (restrictedSumset (insert l C)).card + (𝒜 1 N \ S).card
  omega

def at_most_two_holes (A : Finset ℕ) (l : ℕ) (hk : 7 < A.card)
    (hl : l ∈ A) (hlow : 2 * A.card ≤ l + 2)
    (hh : (𝒜 1 (2 * A.card - 4) \ restrictedSumset (A.erase l)).card ≤ 2) :
    3 * A.card - 7 ≤ (restrictedSumset A).card := by
  have hc := 𝒱 hl
  have hh' := low_count (A.erase l) (2 * A.card - 4) l (by omega) (𝓸 _ _)
  rw [𝓬 hl] at hh'
  omega

def endpoint_cutoff (C : Finset ℕ) (l : ℕ) (hc : 2 ≤ C.card)
    (hl : l ∉ C) (hs : ∀ s ∈ restrictedSumset C, s ≤ l) :
    3 * C.card - 4 ≤ (restrictedSumset (insert l C)).card := by
  let S := restrictedSumset C
  let T := C.image (fun a => l + a)
  have hi : S ∩ T ⊆ {l} := by
    intro s h
    obtain ⟨hsS, hsT⟩ := 𝒢.mp h
    obtain ⟨a, ha, he⟩ := 𝒞.mp hsT
    have hb := hs s hsS
    exact 𝒦.mpr (by omega)
  have hic : (S ∩ T).card ≤ 1 := (𝒬 hi).trans (by simp)
  have hsc := PortR1.two_mul_card_sub_three_le C hc
  have hu := 𝒻 S T
  have htc : T.card = C.card := 𝒴 _ (add_right_injective l)
  rw [restricted_insert C l hl]
  change 3 * C.card - 4 ≤ (S ∪ T).card
  change 2 * C.card - 3 ≤ S.card at hsc
  omega

def large_endpoint (A : Finset ℕ) (l : ℕ) (hk : 7 < A.card)
    (hl : l ∈ A) (hbound : ∀ a ∈ A, a ≠ l → a + 4 < 2 * A.card)
    (hlarge : 4 * A.card - 11 ≤ l) :
    3 * A.card - 7 ≤ (restrictedSumset A).card := by
  have hc := 𝒱 hl
  have hs : ∀ s ∈ restrictedSumset (A.erase l), s ≤ l := by
    intro s hs
    obtain ⟨a, ha, b, hb, hn, rfl⟩ := mem_restricted.mp hs
    have ha' := hbound a (𝒧 ha) (𝒯 ha)
    have hb' := hbound b (𝒧 hb) (𝒯 hb)
    omega
  have hh := endpoint_cutoff (A.erase l) l (by omega) (𝓸 _ _) hs
  rw [𝓬 hl] at hh
  omega

def interval_reflection (C : Finset ℕ) (p t : ℕ) (hpt : 2 * p ≤ t)
    (hmiss : t ∉ restrictedSumset C)
    (hdense : (𝒜 p (t - p)).card ≤ 2 * (C ∩ 𝒜 p (t - p)).card) :
    (∀ x, p ≤ x → x ≤ t - p →
      (x ∈ C ∨ t - x ∈ C) ∧ (x ∈ C ∧ t - x ∈ C ↔ 2 * x = t)) ∧
    2 * (C ∩ 𝒜 p (t - p)).card = t - 2 * p + 1 + (t + 1) % 2 := by
  let I := 𝒜 p (t - p)
  let E := C ∩ I
  let F := E.image (fun x => t - x)
  have hE (x : ℕ) (hx : x ∈ E) : x ∈ C ∧ p ≤ x ∧ x ≤ t - p := by
    obtain ⟨hxC, hxI⟩ := 𝒢.mp hx
    exact ⟨hxC, 𝒝.mp hxI⟩
  have hF : F.card = E.card := by
    apply 𝒰
    intro x hx y hy he
    have hi := hE x hx
    have hj := hE y hy
    change t - x = t - y at he
    omega
  have hsub : E ∪ F ⊆ I := by
    intro x hx
    rcases 𝒺.mp hx with hxE | hxF
    · exact (𝒢.mp hxE).2
    · obtain ⟨y, hy, rfl⟩ := 𝒞.mp hxF
      have hyb := hE y hy
      exact 𝒝.mpr (by omega)
  have hfixed : E ∩ F ⊆ (if t % 2 = 0 then {t / 2} else ∅) := by
    intro x hx
    obtain ⟨hxE, hxF⟩ := 𝒢.mp hx
    obtain ⟨y, hy, he⟩ := 𝒞.mp hxF
    have hxb := hE x hxE
    have hyb := hE y hy
    have heq : x = y := by
      by_contra hn
      have hh := add_mem_restrictedSumset hxb.1 hyb.1 hn
      have hsum : x + y = t := by omega
      exact hmiss (hsum ▸ hh)
    have ht : 2 * x = t := by omega
    have hpar : t % 2 = 0 := by omega
    rw [if_pos hpar, 𝒦]
    omega
  have hcap : (E ∩ F).card ≤ (t + 1) % 2 := by
    have hh := 𝒬 hfixed
    by_cases ht : t % 2 = 0
    · rw [if_pos ht, 𝒿] at hh
      omega
    · rw [if_neg ht, 𝔎] at hh
      omega
  have huc := 𝒬 hsub
  have hsum := 𝒻 E F
  rw [hF] at hsum
  have hIc : I.card = t - 2 * p + 1 := by
    dsimp [I]
    rw [𝓈]
    omega
  change I.card ≤ 2 * E.card at hdense
  have heuc : (E ∪ F).card = I.card := by omega
  have hecount : 2 * E.card = t - 2 * p + 1 + (t + 1) % 2 := by omega
  have heU : E ∪ F = I := 𝒾                              hsub (by omega)
  refine ⟨?_, hecount⟩
  intro x hxp hxt
  have hxI : x ∈ I := 𝒝.mpr ⟨hxp, hxt⟩
  have href : x ∈ F ↔ t - x ∈ C := by
    constructor
    · intro hx
      obtain ⟨y, hy, he⟩ := 𝒞.mp hx
      have hyb := hE y hy
      have he' : t - x = y := by omega
      exact he' ▸ hyb.1
    · intro hx
      refine 𝒞.mpr ⟨t - x,
        𝒢.mpr ⟨hx, 𝒝.mpr (by omega)⟩, by omega⟩
  have hor : x ∈ C ∨ t - x ∈ C := by
    have hxU : x ∈ E ∪ F := heU.symm ▸ hxI
    rcases 𝒺.mp hxU with hxE | hxF
    · exact Or.inl (hE x hxE).1
    · exact Or.inr (href.mp hxF)
  refine ⟨hor, ?_⟩
  constructor
  · rintro ⟨hx, hy⟩
    by_contra hn
    have hne : x ≠ t - x := by omega
    have hh := add_mem_restrictedSumset hx hy hne
    have he : x + (t - x) = t := by omega
    exact hmiss (he ▸ hh)
  · intro he
    have hx : t - x = x := by omega
    simpa only [hx, or_self, and_self] using hor

def prefix_missing (C : Finset ℕ) (N b : ℕ) (h0 : 0 ∈ C)
    (hdense : ∀ t ≤ N, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card)
    (hb : 0 < b) (hbN : b ≤ N) (hmiss : b ∉ restrictedSumset C) :
    b % 2 = 0 ∧ b ∉ C ∧ b / 2 ∈ C ∧
      (C ∩ 𝒜 0 b).card = b / 2 + 1 ∧
      (∀ x ≤ b, x ≠ b / 2 → (x ∈ C ↔ b - x ∉ C)) := by
  have hd := hdense b hbN
  have hr := interval_reflection C 0 b (by omega) hmiss (by
    rw [𝓨, 𝓈]
    omega)
  simp only [𝓨, Nat.mul_zero] at hr
  have hpar : b % 2 = 0 := by omega
  have hnot : b ∉ C := by
    intro hbC
    have hh := add_mem_restrictedSumset h0 hbC (by omega)
    exact hmiss (by simpa only [𝓭] using hh)
  have hmid : b / 2 ∈ C := ((hr.1 (b / 2) (by omega) (by omega)).2.mpr (by omega)).1
  refine ⟨hpar, hnot, hmid, by omega, ?_⟩
  intro x hxb hne
  have hx := hr.1 x (by omega) hxb
  constructor
  · intro hxC hrC
    have hh := hx.2.mp ⟨hxC, hrC⟩
    omega
  · intro hrC
    exact hx.1.resolve_right hrC

def missing_successor (C : Finset ℕ) (N b : ℕ)
    (hdense : ∀ t ≤ N, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card)
    (hb : b < N) (hc : 2 * (C ∩ 𝒜 0 b).card = b + 2) : b + 1 ∈ C := by
  by_contra hn
  have he : C ∩ 𝒜 0 (b + 1) = C ∩ 𝒜 0 b := by
    ext x
    simp only [𝒢, 𝒝]
    constructor
    · rintro ⟨hxC, hx0, hxB⟩
      refine ⟨hxC, hx0, ?_⟩
      have hne : x ≠ b + 1 := fun he => hn (he ▸ hxC)
      omega
    · rintro ⟨hxC, hx0, hxB⟩
      exact ⟨hxC, hx0, by omega⟩
  have hd := hdense (b + 1) (by omega)
  rw [he] at hd
  omega

def prefix_split (C : Finset ℕ) (b d : ℕ) (hbd : b ≤ d) :
    (C ∩ 𝒜 0 b).card + (C ∩ 𝒜 (b + 1) d).card =
      (C ∩ 𝒜 0 d).card := by
  have he : C ∩ 𝒜 0 d = (C ∩ 𝒜 0 b) ∪ (C ∩ 𝒜 (b + 1) d) := by
    ext x
    simp only [𝒢, 𝒺, 𝒝]
    constructor
    · rintro ⟨hxC, hx0, hxd⟩
      by_cases hxb : x ≤ b
      · exact Or.inl ⟨hxC, hx0, hxb⟩
      · exact Or.inr ⟨hxC, by omega, hxd⟩
    · rintro (⟨hxC, hx0, hxb⟩ | ⟨hxC, hxb, hxd⟩)
      · exact ⟨hxC, hx0, by omega⟩
      · exact ⟨hxC, by omega, hxd⟩
  have hd : Disjoint (C ∩ 𝒜          0 b) (C ∩ 𝒜          (b + 1) d) := by
    rw [𝓅]
    intro x hx hy
    have hxI := 𝒝.mp (𝒢.mp hx).2
    have hyI := 𝒝.mp (𝒢.mp hy).2
    omega
  rw [he, 𝒼 hd]

def complementary_interval_count (C : Finset ℕ) (p q t : ℕ) (hpq : p ≤ q) (hqt : q ≤ t)
    (hr : ∀ x, p ≤ x → x ≤ q → (x ∈ C ↔ t - x ∉ C)) :
    (C ∩ 𝒜 p q).card + (C ∩ 𝒜 (t - q) (t - p)).card = q - p + 1 := by
  classical
  let I := 𝒜 p q
  have he : (I \ C).image (fun x => t - x) = C ∩ 𝒜 (t - q) (t - p) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := 𝒞.mp hy
      obtain ⟨hxI, hxC⟩ := 𝒤.mp hx
      obtain ⟨hxp, hxq⟩ := 𝒝.mp hxI
      have hyC : t - x ∈ C := by
        by_contra hyC
        exact hxC ((hr x hxp hxq).mpr hyC)
      exact 𝒢.mpr ⟨hyC, 𝒝.mpr (by omega)⟩
    · intro hy
      obtain ⟨hyC, hyI⟩ := 𝒢.mp hy
      obtain ⟨hyp, hyq⟩ := 𝒝.mp hyI
      have hxp : p ≤ t - y := by omega
      have hxq : t - y ≤ q := by omega
      have hxy : t - (t - y) = y := by omega
      refine 𝒞.mpr ⟨t - y, 𝒤.mpr
        ⟨𝒝.mpr ⟨hxp, hxq⟩, ?_⟩, hxy⟩
      intro hxC
      exact ((hr (t - y) hxp hxq).mp hxC) (hxy.symm ▸ hyC)
  have hinj : 𝔆 (fun x => t - x) (↑(I \ C) : Set ℕ) := by
    intro x hx y hy he
    have hxi := 𝒝.mp (𝒤.mp hx).1
    have hyi := 𝒝.mp (𝒤.mp hy).1
    change t - x = t - y at he
    omega
  have hc := 𝒰 hinj
  rw [he] at hc
  have hd := 𝒹 I C
  rw [𝓢 I C] at hd
  have hI : I.card = q - p + 1 := by dsimp [I]; rw [𝓈]; omega
  change (I \ C).card + (C ∩ 𝒜 p q).card = I.card at hd
  omega

def missing_spacing (C : Finset ℕ) (N b d : ℕ) (h0 : 0 ∈ C)
    (hdense : ∀ t ≤ N, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card)
    (hb : 0 < b) (hbd : b < d) (hdN : d ≤ N)
    (hbmiss : b ∉ restrictedSumset C) (hdmiss : d ∉ restrictedSumset C) :
    2 * b + 2 ≤ d := by
  have hi := prefix_missing C N b h0 hdense hb (by omega) hbmiss
  have hj := prefix_missing C N d h0 hdense (by omega) hdN hdmiss
  by_contra hn
  have hdb : d ≤ 2 * b := by omega
  have hc := complementary_interval_count C 0 (d - b - 1) d (by omega) (by omega) (by
    intro x hx0 hxb
    apply hj.2.2.2.2 x (by omega)
    omega)
  have hleft : d - (d - b - 1) = b + 1 := by omega
  rw [hleft, 𝓨] at hc
  have hsplit := prefix_split C b d (by omega)
  have hp := hdense (d - b - 1) (by omega)
  omega

def high_reflection (C : Finset ℕ) (n b u : ℕ) (hn : 2 ≤ n)
    (h0 : 0 ∈ C)
    (hdense : ∀ t ≤ 2 * n - 2, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card)
    (hb : 0 < b) (hbn : b < n - 1) (hu : 1 ≤ u) (hub : u ≤ b)
    (hbmiss : b ∉ restrictedSumset C)
    (htmiss : 2 * n - 2 + u ∉ restrictedSumset C) :
    (C ∩ 𝒜 (b + 1) (2 * n - 2 + u - (b + 1))).card = n - b - 1 + u / 2 ∧
    (∀ x, b + 1 ≤ x → x ≤ 2 * n - 2 + u - (b + 1) →
      (x ∈ C ∨ 2 * n - 2 + u - x ∈ C) ∧
      (x ∈ C ∧ 2 * n - 2 + u - x ∈ C ↔ 2 * x = 2 * n - 2 + u)) := by
  have hbi := prefix_missing C (2 * n - 2) b h0 hdense hb (by omega) hbmiss
  have hd := hdense (2 * n - 2 + u - (b + 1)) (by omega)
  have hc := prefix_split C b (2 * n - 2 + u - (b + 1)) (by omega)
  have hr := interval_reflection C (b + 1) (2 * n - 2 + u) (by omega) htmiss (by
    rw [𝓈]
    omega)
  refine ⟨?_, hr.1⟩
  have he := hr.2
  omega

def reflection_step (C : Finset ℕ) (p t e x : ℕ)
    (hx : p ≤ x) (hxt : x ≤ t - p) (hne : 2 * x ≠ t) (hne' : 2 * x + e ≠ t)
    (hr : ∀ y, p ≤ y → y ≤ t - p →
      (y ∈ C ∨ t - y ∈ C) ∧ (y ∈ C ∧ t - y ∈ C ↔ 2 * y = t))
    (hr' : ∀ y, p ≤ y → y ≤ t + e - p →
      (y ∈ C ∨ t + e - y ∈ C) ∧ (y ∈ C ∧ t + e - y ∈ C ↔ 2 * y = t + e)) :
    x ∈ C ↔ x + e ∈ C := by
  have ht : p ≤ t := by omega
  have hxle : x ≤ t := by omega
  have h1 := hr x hx hxt
  have h2 := hr' (t - x) (by omega) (by omega)
  have he : t + e - (t - x) = x + e := by omega
  rw [he] at h2
  constructor
  · intro hxC
    have hyC : t - x ∉ C := fun hyC => hne (h1.2.mp ⟨hxC, hyC⟩)
    exact h2.1.resolve_left hyC
  · intro hxC
    have hyC : t - x ∉ C := by
      intro hyC
      have hh := h2.2.mp ⟨hyC, hxC⟩
      omega
    exact h1.1.resolve_right hyC

def parity_interval (C : Finset ℕ) (p r : ℕ) (hp : p ∈ C) (hp1 : p + 1 ∉ C)
    (hstep : ∀ x, p ≤ x → x + 2 ≤ r → (x ∈ C ↔ x + 2 ∈ C)) :
    ∀ x, p ≤ x → x ≤ r → (x ∈ C ↔ x % 2 = p % 2) := by
  intro x
  induction x using 𝔇 with
  | h x ih =>
    intro hxp hxr
    by_cases hx : x = p
    · subst x
      simp only [hp]
    by_cases hx1 : x = p + 1
    · subst x
      simp only [hp1, false_iff]
      omega
    have hx2 : p ≤ x - 2 := by omega
    have hle : x - 2 + 2 = x := by omega
    have hs := hstep (x - 2) hx2 (by omega)
    rw [hle] at hs
    rw [← hs, ih (x - 2) (by omega) hx2 (by omega)]
    omega

def no_distance_two (C : Finset ℕ) (n b d u : ℕ) (hn : 2 ≤ n)
    (h0 : 0 ∈ C)
    (hdense : ∀ t ≤ 2 * n - 2, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card)
    (hb : 0 < b) (hbd : b < d) (hdN : d ≤ 2 * n - 2)
    (hu : 1 ≤ u) (hub : u + 2 ≤ b)
    (hbmiss : b ∉ restrictedSumset C) (hdmiss : d ∉ restrictedSumset C)
    (htmiss : 2 * n - 2 + u ∉ restrictedSumset C)
    (ht2miss : 2 * n - 2 + u + 2 ∉ restrictedSumset C) : False := by
  have hspace := missing_spacing C (2 * n - 2) b d h0 hdense hb hbd hdN hbmiss hdmiss
  have hbn : b < n - 1 := by omega
  have hbi := prefix_missing C (2 * n - 2) b h0 hdense hb (by omega) hbmiss
  have hdi := prefix_missing C (2 * n - 2) d h0 hdense (by omega) hdN hdmiss
  have hpC := missing_successor C (2 * n - 2) b hdense (by omega) (by omega)
  let p := b + 1
  let t := 2 * n - 2 + u
  have hpt : 2 * p < t := by dsimp [p, t]; omega
  have hr1 := high_reflection C n b u hn h0 hdense hb hbn hu (by omega) hbmiss htmiss
  have hr2 := high_reflection C n b (u + 2) hn h0 hdense hb hbn (by omega) hub hbmiss (by
    simpa only [𝓘] using ht2miss)
  change (C ∩ 𝒜 p (t - p)).card = n - b - 1 + u / 2 ∧
    (∀ x, p ≤ x → x ≤ t - p →
      (x ∈ C ∨ t - x ∈ C) ∧ (x ∈ C ∧ t - x ∈ C ↔ 2 * x = t)) at hr1
  change (C ∩ 𝒜 p (t + 2 - p)).card = n - b - 1 + (u + 2) / 2 ∧
    (∀ x, p ≤ x → x ≤ t + 2 - p →
      (x ∈ C ∨ t + 2 - x ∈ C) ∧ (x ∈ C ∧ t + 2 - x ∈ C ↔ 2 * x = t + 2)) at hr2
  have hw : t + 2 - p ∉ C := by
    intro hw
    have hh := add_mem_restrictedSumset hpC hw (by change p ≠ t + 2 - p; omega)
    have he : b + 1 + (t + 2 - p) = t + 2 := by dsimp [p]; omega
    exact ht2miss (he ▸ hh)
  have hv : t + 1 - p ∈ C := by
    by_contra hv
    have he : C ∩ 𝒜 p (t + 2 - p) = C ∩ 𝒜 p (t - p) := by
      ext x
      simp only [𝒢, 𝒝]
      constructor
      · rintro ⟨hxC, hxp, hxt⟩
        have hn1 : x ≠ t + 1 - p := fun he => hv (he ▸ hxC)
        have hn2 : x ≠ t + 2 - p := fun he => hw (he ▸ hxC)
        exact ⟨hxC, hxp, by omega⟩
      · rintro ⟨hxC, hxp, hxt⟩
        exact ⟨hxC, hxp, by omega⟩
    have hc1 := hr1.1
    have hc2 := hr2.1
    rw [he] at hc2
    omega
  have hp1 : p + 1 ∉ C := by
    intro hp1
    have hh := add_mem_restrictedSumset hp1 hv (by omega : p + 1 ≠ t + 1 - p)
    have he : p + 1 + (t + 1 - p) = t + 2 := by omega
    exact ht2miss (he ▸ hh)
  have hmid : d / 2 ∈ C := hdi.2.2.1
  have hpMid : p ≤ d / 2 := by dsimp [p]; omega
  have hMidSmall : d / 2 ≤ n - 1 := by omega
  have hnotEqual : d / 2 ≠ p := by
    intro he
    have hbne : b ≠ d / 2 := by dsimp [p] at he; omega
    have hbr := hdi.2.2.2.2 b (by omega) hbne
    have hh : d - b ∈ C := by
      by_contra hh
      exact hbi.2.1 (hbr.mpr hh)
    have hsum : d - b = p + 1 := by dsimp [p] at *; omega
    exact hp1 (hsum ▸ hh)
  by_cases htodd : t % 2 = 1
  · have hpar := parity_interval C p (t + 2 - p) hpC hp1 (by
      intro x hxp hxr
      exact reflection_step C p t 2 x hxp (by omega) (by omega) (by omega) hr1.2 hr2.2)
    have hmidpar := (hpar (d / 2) hpMid (by dsimp [p, t] at *; omega)).mp hmid
    have hleft : p ≤ d / 2 - 2 := by omega
    have hright : d / 2 + 2 ≤ t + 2 - p := by dsimp [p, t] at *; omega
    have hlC := (hpar (d / 2 - 2) hleft (by omega)).mpr (by omega)
    have hrC := (hpar (d / 2 + 2) (by omega) hright).mpr (by omega)
    have hh := add_mem_restrictedSumset hlC hrC (by omega)
    have he : d / 2 - 2 + (d / 2 + 2) = d := by omega
    exact hdmiss (he ▸ hh)
  · have htEven : t % 2 = 0 := by omega
    have hpar := parity_interval C p (t / 2) hpC hp1 (by
      intro x hxp hxr
      exact reflection_step C p t 2 x hxp (by omega) (by omega) (by omega) hr1.2 hr2.2)
    have hrC : t / 2 ∈ C := ((hr1.2 (t / 2) (by omega) (by omega)).2.mpr (by omega)).1
    have hrpar := (hpar (t / 2) (by omega) (by omega)).mp hrC
    have hmidlt : d / 2 < t / 2 := by dsimp [t] at *; omega
    have hmidpar := (hpar (d / 2) hpMid (by omega)).mp hmid
    have hleft : p ≤ d / 2 - 2 := by omega
    have hright : d / 2 + 2 ≤ t / 2 := by omega
    have hlC := (hpar (d / 2 - 2) hleft (by omega)).mpr (by omega)
    have hrC := (hpar (d / 2 + 2) (by omega) hright).mpr (by omega)
    have hh := add_mem_restrictedSumset hlC hrC (by omega)
    have he : d / 2 - 2 + (d / 2 + 2) = d := by omega
    exact hdmiss (he ▸ hh)

def interval_restricted_mem (C : Finset ℕ) (p r z : ℕ)
    (hC : ∀ x, p ≤ x → x ≤ r → x ∈ C)
    (hzlo : 2 * p + 1 ≤ z) (hzhi : z ≤ 2 * r - 1) : z ∈ restrictedSumset C := by
  by_cases hz : z ≤ p + r
  · have hp := hC p (by omega) (by omega)
    have hzp := hC (z - p) (by omega) (by omega)
    have hh := add_mem_restrictedSumset hp hzp (by omega)
    have he : p + (z - p) = z := by omega
    exact he ▸ hh
  · have hzC := hC (z - r) (by omega) (by omega)
    have hr := hC r (by omega) (by omega)
    have hh := add_mem_restrictedSumset hzC hr (by omega)
    have he : z - r + r = z := by omega
    exact he ▸ hh

def adjacent_structure (C : Finset ℕ) (n b d u : ℕ) (hn : 2 ≤ n)
    (h0 : 0 ∈ C)
    (hdense : ∀ t ≤ 2 * n - 2, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card)
    (hb : 0 < b) (hbd : b < d) (hdN : d ≤ 2 * n - 2)
    (hu : 1 ≤ u) (hub : u + 1 ≤ b)
    (hbmiss : b ∉ restrictedSumset C) (hdmiss : d ∉ restrictedSumset C)
    (htmiss : 2 * n - 2 + u ∉ restrictedSumset C)
    (ht1miss : 2 * n - 2 + u + 1 ∉ restrictedSumset C) :
    u % 2 = 0 ∧ d = 2 * b + 2 ∧ 2 * n - 2 + u = 3 * b + 2 ∧
      (∀ x ≤ b / 2, x ∈ C) ∧
      (∀ x, b + 1 ≤ x → x ≤ 3 * (b / 2) + 1 → x ∈ C) := by
  have hspace := missing_spacing C (2 * n - 2) b d h0 hdense hb hbd hdN hbmiss hdmiss
  have hbn : b < n - 1 := by omega
  have hbi := prefix_missing C (2 * n - 2) b h0 hdense hb (by omega) hbmiss
  have hdi := prefix_missing C (2 * n - 2) d h0 hdense (by omega) hdN hdmiss
  have hpC := missing_successor C (2 * n - 2) b hdense (by omega) (by omega)
  let p := b + 1
  let t := 2 * n - 2 + u
  have hpt : 2 * p < t := by dsimp [p, t]; omega
  have hr1 := high_reflection C n b u hn h0 hdense hb hbn hu (by omega) hbmiss htmiss
  have hr2 := high_reflection C n b (u + 1) hn h0 hdense hb hbn (by omega) hub hbmiss (by
    simpa only [𝓘] using ht1miss)
  change (C ∩ 𝒜 p (t - p)).card = n - b - 1 + u / 2 ∧
    (∀ x, p ≤ x → x ≤ t - p →
      (x ∈ C ∨ t - x ∈ C) ∧ (x ∈ C ∧ t - x ∈ C ↔ 2 * x = t)) at hr1
  change (C ∩ 𝒜 p (t + 1 - p)).card = n - b - 1 + (u + 1) / 2 ∧
    (∀ x, p ≤ x → x ≤ t + 1 - p →
      (x ∈ C ∨ t + 1 - x ∈ C) ∧ (x ∈ C ∧ t + 1 - x ∈ C ↔ 2 * x = t + 1)) at hr2
  have hE : t + 1 - p ∉ C := by
    intro hE
    have hh := add_mem_restrictedSumset hpC hE (by change p ≠ t + 1 - p; omega)
    have he : b + 1 + (t + 1 - p) = t + 1 := by dsimp [p]; omega
    exact ht1miss (he ▸ hh)
  have huEven : u % 2 = 0 := by
    have he : C ∩ 𝒜 p (t + 1 - p) = C ∩ 𝒜 p (t - p) := by
      ext x
      simp only [𝒢, 𝒝]
      constructor
      · rintro ⟨hxC, hxp, hxt⟩
        have hne : x ≠ t + 1 - p := fun he => hE (he ▸ hxC)
        exact ⟨hxC, hxp, by omega⟩
      · rintro ⟨hxC, hxp, hxt⟩
        exact ⟨hxC, hxp, by omega⟩
    have hc1 := hr1.1
    have hc2 := hr2.1
    rw [he] at hc2
    omega
  have htEven : t % 2 = 0 := by dsimp [t]; omega
  let r := t / 2
  have htr : t = 2 * r := by dsimp [r]; omega
  have hpr : p < r := by omega
  have hpres : ∀ x, p ≤ x → x ≤ r → x ∈ C := by
    intro x hxp
    induction x, hxp using 𝔚 with
    | base => exact fun _ => hpC
    | succ x hxp ih =>
      intro hxr
      have hxC := ih (by omega)
      have hs := reflection_step C p t 1 x hxp (by omega) (by omega) (by omega) hr1.2 hr2.2
      exact hs.mp hxC
  have habs : ∀ x, r + 1 ≤ x → x ≤ t + 1 - p → x ∉ C := by
    intro x hxr hxt hxC
    have hyC := hpres (t + 1 - x) (by omega) (by omega)
    have hh := (hr2.2 x (by omega) hxt).2.mp ⟨hxC, hyC⟩
    omega
  have hdEq : d = 2 * p := by
    by_contra hn
    have hh := interval_restricted_mem C p r d hpres (by dsimp [p] at *; omega)
      (by dsimp [t] at *; omega)
    exact hdmiss hh
  have hrd : r < d := by
    by_contra hn
    have hdC := hpres d (by omega) (by omega)
    exact hdi.2.1 hdC
  have hEd : t + 1 - p ≤ d := by
    by_cases hd : d < 2 * n - 2
    · have hd1 := missing_successor C (2 * n - 2) d hdense hd (by omega)
      by_contra hn
      exact habs (d + 1) (by omega) (by omega) hd1
    · dsimp [t, p] at *
      omega
  let q := d - (t + 1 - p)
  have hqeq : q + (t + 1 - p) = d := by dsimp [q]; omega
  have hqbound : q ≤ d - r - 1 ∧ d - r - 1 ≤ b := by dsimp [p] at *; omega
  have hlowPresent : ∀ x, q ≤ x → x ≤ d - r - 1 → x ∈ C := by
    intro x hxq hxr
    have hyAbs := habs (d - x) (by omega) (by omega)
    exact (hdi.2.2.2.2 x (by omega) (by omega)).mpr hyAbs
  have hlowAbsent : ∀ x, d - r ≤ x → x ≤ b → x ∉ C := by
    intro x hxlo hxhi hxC
    have hyC := hpres (d - x) (by dsimp [p] at *; omega) (by omega)
    have hh := add_mem_restrictedSumset hxC hyC (by dsimp [p] at *; omega)
    have he : x + (d - x) = d := by omega
    exact hdmiss (he ▸ hh)
  have hq0 : q = 0 := by
    by_contra hnq
    have hqpos : 0 < q := by omega
    have he : C ∩ 𝒜          0 b = (C ∩ 𝒜          0 (q - 1)) ∪ 𝒜          q (d - r - 1) := by
      ext x
      simp only [𝒢, 𝒺, 𝒝]
      constructor
      · rintro ⟨hxC, hx0, hxb⟩
        by_cases hxq : x < q
        · exact Or.inl ⟨hxC, hx0, by omega⟩
        · have hx : x < d - r := by
            by_contra hn
            exact hlowAbsent x (by omega) hxb hxC
          exact Or.inr ⟨by omega, by omega⟩
      · rintro (⟨hxC, hx0, hxq⟩ | ⟨hxq, hxr⟩)
        · exact ⟨hxC, hx0, by omega⟩
        · exact ⟨hlowPresent x hxq hxr, by omega, by omega⟩
    have hdisj : Disjoint (C ∩ 𝒜          0 (q - 1)) (𝒜          q (d - r - 1)) := by
      rw [𝓅]
      intro x hx hy
      have hxI := 𝒝.mp (𝒢.mp hx).2
      have hyI := 𝒝.mp hy
      omega
    have hc := congrArg 𝔝 he
    rw [𝒼 hdisj, 𝓈] at hc
    have hpref := hdense (q - 1) (by omega)
    have hcLow := hbi.2.2.2.1
    have hbEven := hbi.1
    clear * - hc hpref hcLow hbEven hqeq hqbound htr hdEq hrd hEd hpt hpr hqpos
    dsimp only [p] at *
    omega
  have htEq : t = 3 * b + 2 := by dsimp [p] at *; omega
  have hrEq : r = 3 * (b / 2) + 1 := by omega
  refine ⟨huEven, by dsimp [p] at hdEq; omega, htEq, ?_, ?_⟩
  · intro x hx
    exact hlowPresent x (by omega) (by dsimp [p] at *; omega)
  · intro x hx hy
    exact hpres x hx (by omega)

def no_adjacent (C : Finset ℕ) (n a b d u : ℕ) (hn : 2 ≤ n)
    (h0 : 0 ∈ C)
    (hdense : ∀ t ≤ 2 * n - 2, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card)
    (ha : 0 < a) (hab : a < b) (hbd : b < d) (hdN : d ≤ 2 * n - 2)
    (hu : 1 ≤ u) (hub : u + 1 ≤ b)
    (hamiss : a ∉ restrictedSumset C) (hbmiss : b ∉ restrictedSumset C)
    (hdmiss : d ∉ restrictedSumset C)
    (htmiss : 2 * n - 2 + u ∉ restrictedSumset C)
    (ht1miss : 2 * n - 2 + u + 1 ∉ restrictedSumset C) : False := by
  have hs := adjacent_structure C n b d u hn h0 hdense (by omega) hbd hdN hu hub hbmiss hdmiss htmiss ht1miss
  have hbi := prefix_missing C (2 * n - 2) b h0 hdense (by omega) (by omega) hbmiss
  exact hamiss (interval_restricted_mem C 0 (b / 2) a (fun x _ hx => hs.2.2.2.1 x hx)
    (by omega) (by omega))

def spaced_card (B : Finset ℕ) (b : ℕ)
    (hb : ∀ x ∈ B, 1 ≤ x ∧ x ≤ b)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x < y → x + 3 ≤ y) :
    B.card ≤ (b + 2) / 3 := by
  have hi : 𝔆 (fun x => (x - 1) / 3) (B : Set ℕ) := by
    intro x hx y hy he
    have hxb := hb x hx
    have hyb := hb y hy
    change (x - 1) / 3 = (y - 1) / 3 at he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have hh := hs x hx y hy hlt
      omega
    · have hh := hs y hy x hx hgt
      omega
  have hc := 𝓃 (fun x => (x - 1) / 3)
    (t := 𝒣 ((b + 2) / 3)) (by
      intro x hx
      have hxb := hb x hx
      apply 𝒡.mpr
      change (x - 1) / 3 < (b + 2) / 3
      omega) hi
  simpa only [𝓣] using hc

def high_count (C : Finset ℕ) (n a b d : ℕ) (hn : 2 ≤ n)
    (h0 : 0 ∈ C)
    (hdense : ∀ t ≤ 2 * n - 2, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card)
    (ha : 0 < a) (hab : a < b) (hbd : b < d) (hdN : d ≤ 2 * n - 2)
    (hamiss : a ∉ restrictedSumset C) (hbmiss : b ∉ restrictedSumset C)
    (hdmiss : d ∉ restrictedSumset C) :
    (2 * b) / 3 ≤ ((𝒜 1 b).filter (fun u => 2 * n - 2 + u ∈ restrictedSumset C)).card := by
  let B := (𝒜 1 b).filter (fun u => 2 * n - 2 + u ∉ restrictedSumset C)
  have hB (u : ℕ) (hu : u ∈ B) : 1 ≤ u ∧ u ≤ b ∧ 2 * n - 2 + u ∉ restrictedSumset C := by
    obtain ⟨huI, huR⟩ := 𝒠.mp hu
    exact ⟨(𝒝.mp huI).1, (𝒝.mp huI).2, huR⟩
  have hc := spaced_card B b (fun u hu => ⟨(hB u hu).1, (hB u hu).2.1⟩) (by
    intro u hu v hv huv
    have hui := hB u hu
    have hvi := hB v hv
    by_contra hnuv
    have he : v = u + 1 ∨ v = u + 2 := by omega
    rcases he with rfl | rfl
    · exact no_adjacent C n a b d u hn h0 hdense ha hab hbd hdN hui.1 hvi.2.1
        hamiss hbmiss hdmiss hui.2.2 (by simpa only [𝓘] using hvi.2.2)
    · exact no_distance_two C n b d u hn h0 hdense (by omega) hbd hdN hui.1 hvi.2.1
        hbmiss hdmiss hui.2.2 (by simpa only [𝓘] using hvi.2.2))
  have hp := 𝓴
    (s := 𝒜 1 b) (p := fun u => 2 * n - 2 + u ∈ restrictedSumset C)
  rw [𝓈] at hp
  change _ + B.card = b + 1 - 1 at hp
  omega

def count_three_regions (C : Finset ℕ) (n b l : ℕ) (hc : C.card = n)
    (hl : l ∉ C) (hNl : 2 * n ≤ l) (hb : b % 2 = 0)
    (hprefix : (C ∩ 𝒜 0 b).card = b / 2 + 1)
    (hhigh : (2 * b) / 3 ≤ ((𝒜 1 b).filter
      (fun u => 2 * n - 2 + u ∈ restrictedSumset C)).card) :
    3 * n + b / 6 ≤ (restrictedSumset (insert l C)).card +
      (𝒜 1 (2 * n - 2) \ restrictedSumset C).card + 3 := by
  let N := 2 * n - 2
  let S := restrictedSumset C
  let L := S ∩ 𝒜 1 N
  let D := (𝒜 1 b).filter (fun u => N + u ∈ S)
  let H := D.image (fun u => N + u)
  let T := (C \ 𝒜 0 b).image (fun x => l + x)
  have hLow (x : ℕ) (hx : x ∈ L) : x ∈ S ∧ 1 ≤ x ∧ x ≤ N := by
    obtain ⟨hxS, hxI⟩ := 𝒢.mp hx
    exact ⟨hxS, 𝒝.mp hxI⟩
  have hHigh (x : ℕ) (hx : x ∈ H) : x ∈ S ∧ N < x ∧ x ≤ N + b := by
    obtain ⟨u, hu, rfl⟩ := 𝒞.mp hx
    obtain ⟨huI, huS⟩ := 𝒠.mp hu
    have hi := 𝒝.mp huI
    exact ⟨huS, by omega, by omega⟩
  have hTop (x : ℕ) (hx : x ∈ T) : N + b < x ∧ x ∈ restrictedSumset (insert l C) := by
    obtain ⟨a, ha, rfl⟩ := 𝒞.mp hx
    obtain ⟨haC, haI⟩ := 𝒤.mp ha
    have hba : b < a := by
      by_contra hn
      exact haI (𝒝.mpr ⟨by omega, by omega⟩)
    refine ⟨by dsimp [N]; omega, ?_⟩
    exact add_mem_restrictedSumset (𝓥 _ _)
      (𝓏 haC) (fun he => hl (he ▸ haC))
  have hLH : Disjoint L H := by
    rw [𝓅]
    intro x hx hy
    have hi := hLow x hx
    have hj := hHigh x hy
    omega
  have hLT : Disjoint (L ∪ H) T := by
    rw [𝓅]
    intro x hx hy
    have ht := hTop x hy
    rcases 𝒺.mp hx with hxL | hxH
    · have hi := hLow x hxL
      omega
    · have hi := hHigh x hxH
      omega
  have hsub : L ∪ H ∪ T ⊆ restrictedSumset (insert l C) := by
    intro x hx
    rcases 𝒺.mp hx with hxLH | hxT
    · rcases 𝒺.mp hxLH with hxL | hxH
      · exact restricted_mono (𝓳 _ _) (hLow x hxL).1
      · exact restricted_mono (𝓳 _ _) (hHigh x hxH).1
    · exact (hTop x hxT).2
  have hcard := 𝒬 hsub
  rw [𝒼 hLT, 𝒼 hLH] at hcard
  have hHc : H.card = D.card := 𝒴 _ (add_right_injective N)
  have hTc : T.card + (C ∩ 𝒜 0 b).card = n := by
    rw [𝒴 _ (add_right_injective l)]
    simpa only [hc] using 𝒹 C (𝒜 0 b)
  have hLc := 𝒹 (𝒜 1 N) S
  rw [𝓈, 𝓢 (𝒜 1 N) S] at hLc
  change (𝒜 1 N \ S).card + L.card = N + 1 - 1 at hLc
  change (2 * b) / 3 ≤ D.card at hhigh
  change 3 * n + b / 6 ≤ (restrictedSumset (insert l C)).card + (𝒜 1 N \ S).card + 3
  have hn : 1 ≤ n := by omega
  clear * - hcard hHc hTc hLc hhigh hb hprefix hn
  dsimp only [N] at *
  omega

def doubling_card_bound (B : Finset ℕ) (b : ℕ)
    (hb : ∀ x ∈ B, 2 ≤ x ∧ x ≤ b)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x < y → 2 * x + 2 ≤ y) :
    2 ^ (B.card + 1) ≤ b + 2 := by
  have main : ∀ c : ℕ, ∀ D : Finset ℕ, D.card = c → ∀ z : ℕ,
      (∀ x ∈ D, 2 ≤ x ∧ x ≤ z) →
      (∀ x ∈ D, ∀ y ∈ D, x < y → 2 * x + 2 ≤ y) → 2 ^ (c + 1) ≤ z + 2 := by
    intro c
    induction c using 𝔇 with
    | h c ih =>
      intro D hc z hz hspace
      by_cases hD : D.Nonempty
      · let m := D.max' hD
        have hm : m ∈ D := D.max'_mem hD
        have hmz := hz m hm
        have hec := 𝒱 hm
        have hcpos : 0 < c := by simpa only [hc] using 𝒶.mpr hD
        have hrec := ih (D.erase m).card (by omega) (D.erase m) rfl ((m - 2) / 2) (by
          intro x hx
          have hxD := 𝒧 hx
          have hxne := 𝒯 hx
          have hxm := D.le_max' x hxD
          have hstep := hspace x hxD m hm (by omega)
          exact ⟨(hz x hxD).1, by omega⟩) (by
          intro x hx y hy hxy
          exact hspace x (𝒧 hx) y (𝒧 hy) hxy)
        by_cases hc1 : c = 1
        · rw [hc1]
          norm_num
          omega
        · have hpow : 2 ^ (c + 1) = 2 * 2 ^ ((D.erase m).card + 1) := by
            have he : c = (D.erase m).card + 1 := by omega
            rw [he, pow_succ]
            omega
          rw [hpow]
          have hEpos : 0 < (D.erase m).card := by omega
          obtain ⟨x, hx⟩ := 𝒶.mp hEpos
          have hxD := 𝒧 hx
          have hxm := D.le_max' x hxD
          have hxne := 𝒯 hx
          have hstep := hspace x hxD m hm (by omega)
          omega
      · have hDe : D = ∅ := 𝔫.mp hD
        have hc0 : c = 0 := by simpa only [hDe, 𝔎] using hc.symm
        rw [hc0]
        norm_num
  exact main B.card B rfl b hb hs

def reflected_prefix (C : Finset ℕ) (b : ℕ) (hb : 4 ≤ b) (hbe : b % 2 = 0)
    (h0 : 0 ∈ C) (h1 : 1 ∈ C) (hm : b / 2 ∈ C)
    (hr : ∀ x ≤ b, x ≠ b / 2 → (x ∈ C ↔ b - x ∉ C)) :
    C ∩ 𝒜 0 b = {0, 1, b / 2} ∪ (C ∩ 𝒜 2 (b / 2 - 1)) ∪
      ((𝒜 2 (b / 2 - 1) \ (C ∩ 𝒜 2 (b / 2 - 1))).image (fun x => b - x)) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨hxC, hxI⟩ := 𝒢.mp hx
    have hxb := (𝒝.mp hxI).2
    by_cases hx0 : x = 0
    · subst x
      simp
    by_cases hx1 : x = 1
    · subst x
      simp
    by_cases hxm : x = b / 2
    · subst x
      simp
    by_cases hxlo : x < b / 2
    · apply 𝓎
      apply 𝓁
      exact 𝒢.mpr ⟨hxC, 𝒝.mpr (by omega)⟩
    · apply 𝓁
      have hyNot := (hr x hxb hxm).mp hxC
      have hxNotb : x ≠ b := by
        intro he
        have hy0 : b - x = 0 := by omega
        exact hyNot (hy0.symm ▸ h0)
      have hxNotb1 : x ≠ b - 1 := by
        intro he
        have hy1 : b - x = 1 := by omega
        exact hyNot (hy1.symm ▸ h1)
      refine 𝒞.mpr ⟨b - x, 𝒤.mpr
        ⟨𝒝.mpr (by omega), ?_⟩, by omega⟩
      exact fun hh => hyNot (𝒢.mp hh).1
  · intro hx
    rcases 𝒺.mp hx with hxL | hxR
    · rcases 𝒺.mp hxL with hxF | hxC
      · simp only [𝒩, 𝒦] at hxF
        rcases hxF with rfl | rfl | rfl
        · exact 𝒢.mpr ⟨h0, 𝒝.mpr (by omega)⟩
        · exact 𝒢.mpr ⟨h1, 𝒝.mpr (by omega)⟩
        · exact 𝒢.mpr ⟨hm, 𝒝.mpr (by omega)⟩
      · obtain ⟨hxC, hxI⟩ := 𝒢.mp hxC
        have hi := 𝒝.mp hxI
        exact 𝒢.mpr ⟨hxC, 𝒝.mpr (by omega)⟩
    · obtain ⟨y, hy, rfl⟩ := 𝒞.mp hxR
      obtain ⟨hyI, hyN⟩ := 𝒤.mp hy
      have hyb := 𝒝.mp hyI
      have hyNot : y ∉ C := fun hyC => hyN (𝒢.mpr ⟨hyC, hyI⟩)
      have hxC : b - y ∈ C := by
        by_contra hxN
        exact hyNot ((hr y (by omega) (by omega)).mpr hxN)
      exact 𝒢.mpr ⟨hxC, 𝒝.mpr (by omega)⟩

def restricted_prefix (C : Finset ℕ) (b s : ℕ) (hs : s ≤ b) :
    s ∈ restrictedSumset (C ∩ 𝒜 0 b) ↔ s ∈ restrictedSumset C := by
  constructor
  · intro h
    exact restricted_mono 𝓮 h
  · intro h
    obtain ⟨x, hx, y, hy, hn, he⟩ := mem_restricted.mp h
    exact mem_restricted.mpr ⟨x, 𝒢.mpr ⟨hx, 𝒝.mpr (by omega)⟩,
      y, 𝒢.mpr ⟨hy, 𝒝.mpr (by omega)⟩, hn, he⟩

def prefix_holes (C : Finset ℕ) (b : ℕ) :
    𝒜 1 b \ restrictedSumset (C ∩ 𝒜 0 b) = 𝒜 1 b \ restrictedSumset C := by
  ext s
  simp only [𝒤]
  constructor
  · rintro ⟨hsI, hsR⟩
    exact ⟨hsI, fun h => hsR ((restricted_prefix C b s (𝒝.mp hsI).2).mpr h)⟩
  · rintro ⟨hsI, hsR⟩
    exact ⟨hsI, fun h => hsR ((restricted_prefix C b s (𝒝.mp hsI).2).mp h)⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def prefix6_certificate :
    ∀ Y ∈ (𝒜 2 (6 / 2 - 1)).powerset,
    let P := ({0, 1, 6 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (6 / 2 - 1) \ Y).image (fun x => 6 - x))
    (∀ t ∈ 𝒣 (6 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) →
    (𝒜 1 6 \ restrictedSumset P).card = 2 →
      P = {0, 1, 3, 4} := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def prefix8_certificate :
    ∀ Y ∈ (𝒜 2 (8 / 2 - 1)).powerset,
    let P := ({0, 1, 8 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (8 / 2 - 1) \ Y).image (fun x => 8 - x))
    (∀ t ∈ 𝒣 (8 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) →
    (𝒜 1 8 \ restrictedSumset P).card = 2 →
      P = {0, 1, 3, 4, 6} := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def prefix10_certificate :
    ∀ Y ∈ (𝒜 2 (10 / 2 - 1)).powerset,
    let P := ({0, 1, 10 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (10 / 2 - 1) \ Y).image (fun x => 10 - x))
    (∀ t ∈ 𝒣 (10 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) →
    (𝒜 1 10 \ restrictedSumset P).card = 2 →
      P = {0, 1, 3, 4, 5, 8} ∨
      P = {0, 1, 3, 5, 6, 8} ∨
      P = {0, 1, 2, 5, 6, 7} := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def prefix14_certificate :
    ∀ Y ∈ (𝒜 2 (14 / 2 - 1)).powerset,
    let P := ({0, 1, 14 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (14 / 2 - 1) \ Y).image (fun x => 14 - x))
    (∀ t ∈ 𝒣 (14 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) →
    (𝒜 1 14 \ restrictedSumset P).card = 3 →
      P = {0, 1, 3, 4, 7, 8, 9, 12} := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
def prefix16_certificate :
    ∀ Y ∈ (𝒜 2 (16 / 2 - 1)).powerset,
    let P := ({0, 1, 16 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (16 / 2 - 1) \ Y).image (fun x => 16 - x))
    (∀ t ∈ 𝒣 (16 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) →
    (𝒜 1 16 \ restrictedSumset P).card = 3 →
      P = {0, 1, 3, 4, 7, 8, 10, 11, 14} := by decide +kernel

def power_linear (h : ℕ) (hh : 5 ≤ h) : 6 * h + 2 ≤ 2 ^ h := by
  induction h, hh using 𝔚 with
  | base => norm_num
  | succ h hh ih =>
    rw [pow_succ]
    omega

def small_parameters (h b : ℕ) (hh : 3 ≤ h) (hb : b % 2 = 0)
    (hpow : 2 ^ h ≤ b + 2) (hsmall : b / 6 < h - 1) :
    (h = 3 ∧ (b = 6 ∨ b = 8 ∨ b = 10)) ∨ (h = 4 ∧ (b = 14 ∨ b = 16)) := by
  have hlt : h < 5 := by
    by_contra hn
    have hp := power_linear h (by omega)
    omega
  have hc : h = 3 ∨ h = 4 := by omega
  rcases hc with rfl | rfl
  · norm_num at hpow
    exact Or.inl ⟨rfl, by omega⟩
  · norm_num at hpow
    exact Or.inr ⟨rfl, by omega⟩

def prefix_prefix (C : Finset ℕ) (b t : ℕ) (ht : t ≤ b) :
    (C ∩ 𝒜 0 b) ∩ 𝒜 0 t = C ∩ 𝒜 0 t := by
  ext x
  simp only [𝒢, 𝒝]
  constructor
  · rintro ⟨⟨hx, h0, hb⟩, ht⟩
    exact ⟨hx, ht⟩
  · rintro ⟨hx, h0, hxt⟩
    exact ⟨⟨hx, h0, by omega⟩, h0, hxt⟩

def strict_reduction (C : Finset ℕ) (n l : ℕ) (hn : 2 ≤ n) (hc : C.card = n)
    (h0 : 0 ∈ C) (hl : l ∉ C) (hNl : 2 * n ≤ l)
    (hdense : ∀ t ≤ 2 * n - 2, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card) :
    3 * n - 4 ≤ (restrictedSumset (insert l C)).card ∨
    ∃ h a b d : ℕ,
      (𝒜 1 (2 * n - 2) \ restrictedSumset C).card = h ∧
      (𝒜 1 b \ restrictedSumset C).card = h - 1 ∧
      0 < a ∧ a < b ∧ b < d ∧ d ≤ 2 * n - 2 ∧
      a ∉ restrictedSumset C ∧ b ∉ restrictedSumset C ∧ d ∉ restrictedSumset C ∧
      ((h = 3 ∧ (b = 6 ∨ b = 8 ∨ b = 10)) ∨ (h = 4 ∧ (b = 14 ∨ b = 16))) := by
  let B := 𝒜 1 (2 * n - 2) \ restrictedSumset C
  have hB (x : ℕ) (hx : x ∈ B) : 0 < x ∧ x ≤ 2 * n - 2 ∧ x ∉ restrictedSumset C := by
    obtain ⟨hxI, hxS⟩ := 𝒤.mp hx
    have hi := 𝒝.mp hxI
    exact ⟨by omega, hi.2, hxS⟩
  by_cases hh : B.card ≤ 2
  · left
    have hh' := low_count C (2 * n - 2) l (by omega) hl
    change 2 * n - 2 + C.card ≤ (restrictedSumset (insert l C)).card + B.card at hh'
    omega
  have hc3 : 3 ≤ B.card := by omega
  have hne : B.Nonempty := 𝒶.mp               (by omega)
  let d := B.max' hne
  have hdB : d ∈ B := B.max'_mem hne
  have hdi := hB d hdB
  let E := B.erase d
  have hcE : E.card = B.card - 1 := 𝒱 hdB
  have hneE : E.Nonempty := 𝒶.mp (by omega)
  let b := E.max' hneE
  have hbE : b ∈ E := E.max'_mem hneE
  have hbB : b ∈ B := 𝒧 hbE
  have hbi := hB b hbB
  have hbd : b < d := by
    have hle := B.le_max' b hbB
    have hne := 𝒯 hbE
    omega
  have hcF : (E.erase b).card = E.card - 1 := 𝒱 hbE
  obtain ⟨a, haF⟩ := 𝒶.mp (by omega : 0 < (E.erase b).card)
  have haE := 𝒧 haF
  have haB : a ∈ B := 𝒧 haE
  have hai := hB a haB
  have hab : a < b := by
    have hle := E.le_max' a haE
    have hne := 𝒯 haF
    omega
  have hbinfo := prefix_missing C (2 * n - 2) b h0 hdense hbi.1 hbi.2.1 hbi.2.2
  have hhigh := high_count C n a b d hn h0 hdense hai.1 hab hbd hdi.2.1 hai.2.2 hbi.2.2 hdi.2.2
  have hcount := count_three_regions C n b l hc hl hNl hbinfo.1 hbinfo.2.2.2.1 hhigh
  by_cases hgood : B.card - 1 ≤ b / 6
  · left
    change 3 * n + b / 6 ≤ (restrictedSumset (insert l C)).card + B.card + 3 at hcount
    omega
  have hsmall : b / 6 < B.card - 1 := by omega
  have hpow : 2 ^ B.card ≤ b + 2 := by
    have hp := doubling_card_bound E b (by
      intro x hx
      have hxi := hB x (𝒧 hx)
      have hpar := (prefix_missing C (2 * n - 2) x h0 hdense hxi.1 hxi.2.1 hxi.2.2).1
      exact ⟨by omega, E.le_max' x hx⟩) (by
      intro x hx y hy hxy
      have hxi := hB x (𝒧 hx)
      have hyi := hB y (𝒧 hy)
      exact missing_spacing C (2 * n - 2) x y h0 hdense hxi.1 hxy hyi.2.1 hxi.2.2 hyi.2.2)
    have he : E.card + 1 = B.card := by omega
    rwa [he] at hp
  have hEq : E = 𝒜          1 b \ restrictedSumset C := by
    ext x
    constructor
    · intro hx
      have hi := hB x (𝒧 hx)
      exact 𝒤.mpr ⟨𝒝.mpr ⟨by omega, E.le_max' x hx⟩, hi.2.2⟩
    · intro hx
      obtain ⟨hxI, hxS⟩ := 𝒤.mp hx
      have hi := 𝒝.mp hxI
      exact 𝒽.mpr ⟨by omega, 𝒤.mpr
        ⟨𝒝.mpr ⟨hi.1, by omega⟩, hxS⟩⟩
  right
  refine ⟨B.card, a, b, d, rfl, ?_, hai.1, hab, hbd, hdi.2.1, hai.2.2, hbi.2.2, hdi.2.2,
    small_parameters B.card b hc3 hbinfo.1 hpow hsmall⟩
  rwa [← hEq]

def outside_partition_count (C : Finset ℕ) (N l : ℕ) (hl : l ∉ C) (hNl : N < l) :
    (restrictedSumset (insert l C)).card + (𝒜 1 N \ restrictedSumset C).card =
      N + C.card + ((restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => N < s)).card := by
  let S := restrictedSumset C
  let T := C.image (fun x => l + x)
  let L := S ∩ 𝒜 1 N
  let H := (S \ T).filter (fun s => N < s)
  have he : S \ T = L ∪ H := by
    ext s
    constructor
    · intro hs
      obtain ⟨hsS, hsT⟩ := 𝒤.mp hs
      by_cases hsn : N < s
      · exact 𝓁 _ (𝒠.mpr ⟨𝒤.mpr ⟨hsS, hsT⟩, hsn⟩)
      · exact 𝓎 _ (𝒢.mpr
          ⟨hsS, 𝒝.mpr ⟨restricted_pos hsS, by omega⟩⟩)
    · intro hs
      rcases 𝒺.mp hs with hsL | hsH
      · obtain ⟨hsS, hsI⟩ := 𝒢.mp hsL
        have hb := 𝒝.mp hsI
        refine 𝒤.mpr ⟨hsS, ?_⟩
        intro hsT
        obtain ⟨x, hx, he⟩ := 𝒞.mp hsT
        omega
      · exact (𝒠.mp hsH).1
  have hd : Disjoint L H := by
    rw [𝓅]
    intro s hs ht
    have hb := 𝒝.mp (𝒢.mp hs).2
    have htN := (𝒠.mp ht).2
    omega
  have hc := 𝒹 S T
  have hu := 𝒻 S T
  have htc : T.card = C.card := 𝒴 _ (add_right_injective l)
  have hpc := 𝒹 (𝒜 1 N) S
  rw [𝓈, 𝓢 (𝒜 1 N) S] at hpc
  have hec : (S \ T).card = L.card + H.card := by rw [he, 𝒼 hd]
  rw [restricted_insert C l hl]
  change (S ∪ T).card + (𝒜 1 N \ S).card = N + C.card + H.card
  change (𝒜 1 N \ S).card + L.card = N + 1 - 1 at hpc
  omega

def density_support (C : Finset ℕ) (n : ℕ) (hn : 2 ≤ n) (hc : C.card = n)
    (hdense : ∀ t ≤ 2 * n - 2, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card) :
    ∀ x ∈ C, x ≤ 2 * n - 3 := by
  have hp := hdense (2 * n - 3) (by omega)
  have he : C ∩ 𝒜 0 (2 * n - 3) = C := 𝒾 𝓮 (by omega)
  intro x hx
  have hxI := (𝒢.mp (he.symm ▸ hx)).2
  exact (𝒝.mp hxI).2

def one_mem_of_density (C : Finset ℕ) (n : ℕ) (hn : 2 ≤ n) (h0 : 0 ∈ C)
    (hdense : ∀ t ≤ 2 * n - 2, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card) : 1 ∈ C := by
  exact missing_successor C (2 * n - 2) 0 hdense (by omega) (by simp [h0])

def prefix_membership (C P : Finset ℕ) (b : ℕ) (hp : C ∩ 𝒜 0 b = P)
    (x : ℕ) (hx : x ≤ b) : x ∈ C ↔ x ∈ P := by
  rw [← hp]
  simp only [𝒢, 𝒝, Nat.zero_le, hx, and_self, and_true]

def offset_translate_iff (C P : Finset ℕ) (b delta u : ℕ)
    (hp : C ∩ 𝒜 0 b = P) (hu : u ≤ b + delta) :
    u ∈ C.image (fun x => delta + x) ↔ delta ≤ u ∧ u - delta ∈ P := by
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := 𝒞.mp h
    have hxu : x ≤ b := by omega
    have hxp := (prefix_membership C P b hp x hxu).mp hx
    have hxEq : u - delta = x := by omega
    exact ⟨by omega, hxEq.symm ▸ hxp⟩
  · rintro ⟨hd, hxP⟩
    have hxC := (prefix_membership C P b hp (u - delta) (by omega)).mpr hxP
    exact 𝒞.mpr ⟨u - delta, hxC, by omega⟩

def offset_coverage (C P D : Finset ℕ) (b delta k : ℕ)
    (hp : C ∩ 𝒜 0 b = P) (hD : D ⊆ 𝒜 1 b) (hk : k ≤ delta) :
    (D ∩ C.image (fun x => delta + x)).card ≤ (P ∩ 𝒜 0 (b - k)).card := by
  have hsub : D ∩ C.image (fun x => delta + x) ⊆
      (P ∩ 𝒜 0 (b - k)).image (fun x => delta + x) := by
    intro u hu
    obtain ⟨huD, huC⟩ := 𝒢.mp hu
    obtain ⟨x, hx, he⟩ := 𝒞.mp huC
    have hi := 𝒝.mp (hD huD)
    have hxb : x ≤ b := by omega
    exact 𝒞.mpr ⟨x, 𝒢.mpr
      ⟨(prefix_membership C P b hp x hxb).mp hx, 𝒝.mpr (by omega)⟩, he⟩
  have hc := 𝒬 hsub
  rwa [𝒴 _ (add_right_injective delta)] at hc

def offset_outside_card (C D : Finset ℕ) (N l delta : ℕ) (hl : l = N + delta)
    (hD : ∀ u ∈ D, 0 < u ∧ N + u ∈ restrictedSumset C) :
    (D \ C.image (fun x => delta + x)).card ≤
      ((restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => N < s)).card := by
  apply 𝓃 (fun u => N + u)
  · intro u hu
    dsimp only
    obtain ⟨huD, huT⟩ := 𝒤.mp hu
    have hi := hD u huD
    refine 𝒠.mpr ⟨𝒤.mpr ⟨hi.2, ?_⟩, by omega⟩
    intro hsT
    obtain ⟨x, hx, he⟩ := 𝒞.mp hsT
    exact huT (𝒞.mpr ⟨x, hx, by omega⟩)
  · intro x hx y hy he
    change N + x = N + y at he
    omega

def odd_high_reflection (C : Finset ℕ) (n : ℕ) (hn : 2 ≤ n) (hc : C.card = n)
    (hbound : ∀ x ∈ C, x ≤ 2 * n - 3)
    (hmiss : 2 * n - 1 ∉ restrictedSumset C) :
    ∀ x ≤ 2 * n - 1, (x ∈ C ↔ 2 * n - 1 - x ∉ C) := by
  have he : C ∩ 𝒜 0 (2 * n - 1) = C := by
    apply 𝔈.mpr
    intro x hx
    have hb := hbound x hx
    exact 𝒝.mpr (by omega)
  have hr := interval_reflection C 0 (2 * n - 1) (by omega) hmiss (by
    rw [𝓨, he, hc, 𝓈]
    omega)
  simp only [𝓨] at hr
  intro x hx
  have hh := hr.1 x (by omega) hx
  constructor
  · intro hxC hyC
    have hd := hh.2.mp ⟨hxC, hyC⟩
    omega
  · intro hyC
    exact hh.1.resolve_right hyC

def high_descent (C : Finset ℕ) (n t x : ℕ) (hn : 2 ≤ n) (hc : C.card = n)
    (hbound : ∀ a ∈ C, a ≤ 2 * n - 3)
    (hfirst : 2 * n - 1 ∉ restrictedSumset C)
    (hmiss : 2 * n - 2 + t ∉ restrictedSumset C)
    (hx : x ∈ C) (hlo : t ≤ x + 1) (hhi : x ≤ 2 * n - 3)
    (hne : 2 * x ≠ 2 * n - 2 + t) : x + 1 - t ∈ C := by
  have hy : 2 * n - 2 + t - x ∉ C := by
    intro hy
    have hh := add_mem_restrictedSumset hx hy (by omega)
    have he : x + (2 * n - 2 + t - x) = 2 * n - 2 + t := by omega
    exact hmiss (he ▸ hh)
  have hr := odd_high_reflection C n hn hc hbound hfirst (x + 1 - t) (by omega)
  apply hr.mpr
  have he : 2 * n - 1 - (x + 1 - t) = 2 * n - 2 + t - x := by omega
  rwa [he]

def coverage_lower (C P : Finset ℕ) (n b l delta k : ℕ)
    (hl : l = 2 * n - 2 + delta) (hp : C ∩ 𝒜 0 b = P) (hk : k ≤ delta)
    (hhigh : (2 * b) / 3 ≤ ((𝒜 1 b).filter
      (fun u => 2 * n - 2 + u ∈ restrictedSumset C)).card) :
    (2 * b) / 3 ≤ ((restrictedSumset C \ C.image (fun x => l + x)).filter
      (fun s => 2 * n - 2 < s)).card + (P ∩ 𝒜 0 (b - k)).card := by
  let D := (𝒜 1 b).filter (fun u => 2 * n - 2 + u ∈ restrictedSumset C)
  have hcover := offset_coverage C P D b delta k hp (𝓫 _ _) hk
  have hout := offset_outside_card C D (2 * n - 2) l delta hl (by
    intro u hu
    obtain ⟨huI, huS⟩ := 𝒠.mp hu
    exact ⟨(𝒝.mp huI).1, huS⟩)
  have hsum := 𝒹 D (C.image (fun x => delta + x))
  change (2 * b) / 3 ≤ D.card at hhigh
  omega

def high_pair_present (C : Finset ℕ) (n a b d : ℕ) (hn : 2 ≤ n)
    (h0 : 0 ∈ C)
    (hdense : ∀ t ≤ 2 * n - 2, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card)
    (ha : 0 < a) (hab : a < b) (hbd : b < d) (hdN : d ≤ 2 * n - 2)
    (hamiss : a ∉ restrictedSumset C) (hbmiss : b ∉ restrictedSumset C)
    (hdmiss : d ∉ restrictedSumset C) :
    ∀ u v, 1 ≤ u → u < v → v ≤ b → v ≤ u + 2 →
      2 * n - 2 + u ∈ restrictedSumset C ∨ 2 * n - 2 + v ∈ restrictedSumset C := by
  intro u v hu huv hvb hvu
  by_contra hh
  have huM : 2 * n - 2 + u ∉ restrictedSumset C := fun h => hh (Or.inl h)
  have hvM : 2 * n - 2 + v ∉ restrictedSumset C := fun h => hh (Or.inr h)
  have hv : v = u + 1 ∨ v = u + 2 := by omega
  rcases hv with rfl | rfl
  · exact no_adjacent C n a b d u hn h0 hdense ha hab hbd hdN hu hvb
      hamiss hbmiss hdmiss huM (by simpa only [𝓘] using hvM)
  · exact no_distance_two C n b d u hn h0 hdense (by omega) hbd hdN hu hvb
      hbmiss hdmiss huM (by simpa only [𝓘] using hvM)

def outside_offset_mem (C : Finset ℕ) (N l delta u : ℕ) (hl : l = N + delta)
    (hu : 0 < u) (hs : N + u ∈ restrictedSumset C)
    (hout : u ∉ C.image (fun x => delta + x)) :
    N + u ∈ ((restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => N < s)) := by
  refine 𝒠.mpr ⟨𝒤.mpr ⟨hs, ?_⟩, by omega⟩
  intro ht
  obtain ⟨x, hx, he⟩ := 𝒞.mp ht
  exact hout (𝒞.mpr ⟨x, hx, by omega⟩)

def missing_if_no_outside (C : Finset ℕ) (N l delta u : ℕ) (hl : l = N + delta)
    (hu : 0 < u) (hout : u ∉ C.image (fun x => delta + x))
    (hzero : ((restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => N < s)).card = 0) :
    N + u ∉ restrictedSumset C := by
  intro hs
  have hh := 𝒶.mpr ⟨N + u, outside_offset_mem C N l delta u hl hu hs hout⟩
  omega

def pair_extra (C : Finset ℕ) (N l delta u v : ℕ) (hl : l = N + delta)
    (hu : 0 < u) (huv : u < v)
    (hs : N + u ∈ restrictedSumset C ∨ N + v ∈ restrictedSumset C)
    (huout : u ∉ C.image (fun x => delta + x))
    (hvout : v ∉ C.image (fun x => delta + x)) :
    ∃ s ∈ ((restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => N < s)),
      N + u ≤ s ∧ s ≤ N + v := by
  rcases hs with hus | hvs
  · exact ⟨N + u, outside_offset_mem C N l delta u hl hu hus huout, by omega, by omega⟩
  · exact ⟨N + v, outside_offset_mem C N l delta v hl (by omega) hvs hvout, by omega, by omega⟩

def after_missing_next (C : Finset ℕ) (N b : ℕ)
    (hdense : ∀ t ≤ N, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card)
    (hb : b % 2 = 0) (hbN : b + 3 ≤ N)
    (hc : (C ∩ 𝒜 0 b).card = b / 2 + 1) : b + 2 ∈ C ∨ b + 3 ∈ C := by
  by_contra hh
  have hnot2 : b + 2 ∉ C := fun h => hh (Or.inl h)
  have hnot3 : b + 3 ∉ C := fun h => hh (Or.inr h)
  have hsub : C ∩ 𝒜 (b + 1) (b + 3) ⊆ {b + 1} := by
    intro x hx
    obtain ⟨hxC, hxI⟩ := 𝒢.mp hx
    have hi := 𝒝.mp hxI
    have hn2 : x ≠ b + 2 := fun he => hnot2 (he ▸ hxC)
    have hn3 : x ≠ b + 3 := fun he => hnot3 (he ▸ hxC)
    exact 𝒦.mpr (by omega)
  have hupper : (C ∩ 𝒜 (b + 1) (b + 3)).card ≤ 1 :=
    (𝒬 hsub).trans (by simp)
  have hsplit := prefix_split C b (b + 3) (by omega)
  have hd := hdense (b + 3) hbN
  omega

def prefix6_form (C : Finset ℕ) (N : ℕ) (h0 : 0 ∈ C) (h1 : 1 ∈ C)
    (hdense : ∀ t ≤ N, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card)
    (hbN : 6 ≤ N) (hmiss : 6 ∉ restrictedSumset C)
    (hholes : (𝒜 1 6 \ restrictedSumset C).card = 2) :
    C ∩ 𝒜 0 6 = {0, 1, 3, 4} := by
  have hi := prefix_missing C N 6 h0 hdense (by decide) hbN hmiss
  have he := reflected_prefix C 6 (by decide) (by decide) h0 h1 hi.2.2.1 hi.2.2.2.2
  have hh := prefix6_certificate (C ∩ 𝒜 2 (6 / 2 - 1))
    (𝒨.mpr 𝓀)
  dsimp only at hh
  rw [← he] at hh
  apply hh
  · intro t ht
    have ht' := 𝒡.mp ht
    rw [prefix_prefix C 6 t (by omega)]
    exact hdense t (by omega)
  · rwa [prefix_holes]

def prefix8_form (C : Finset ℕ) (N : ℕ) (h0 : 0 ∈ C) (h1 : 1 ∈ C)
    (hdense : ∀ t ≤ N, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card)
    (hbN : 8 ≤ N) (hmiss : 8 ∉ restrictedSumset C)
    (hholes : (𝒜 1 8 \ restrictedSumset C).card = 2) :
    C ∩ 𝒜 0 8 = {0, 1, 3, 4, 6} := by
  have hi := prefix_missing C N 8 h0 hdense (by decide) hbN hmiss
  have he := reflected_prefix C 8 (by decide) (by decide) h0 h1 hi.2.2.1 hi.2.2.2.2
  have hh := prefix8_certificate (C ∩ 𝒜 2 (8 / 2 - 1))
    (𝒨.mpr 𝓀)
  dsimp only at hh
  rw [← he] at hh
  apply hh
  · intro t ht
    have ht' := 𝒡.mp ht
    rw [prefix_prefix C 8 t (by omega)]
    exact hdense t (by omega)
  · rwa [prefix_holes]

def prefix10_form (C : Finset ℕ) (N : ℕ) (h0 : 0 ∈ C) (h1 : 1 ∈ C)
    (hdense : ∀ t ≤ N, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card)
    (hbN : 10 ≤ N) (hmiss : 10 ∉ restrictedSumset C)
    (hholes : (𝒜 1 10 \ restrictedSumset C).card = 2) :
    C ∩ 𝒜 0 10 = {0, 1, 3, 4, 5, 8} ∨
      C ∩ 𝒜 0 10 = {0, 1, 3, 5, 6, 8} ∨
      C ∩ 𝒜 0 10 = {0, 1, 2, 5, 6, 7} := by
  have hi := prefix_missing C N 10 h0 hdense (by decide) hbN hmiss
  have he := reflected_prefix C 10 (by decide) (by decide) h0 h1 hi.2.2.1 hi.2.2.2.2
  have hh := prefix10_certificate (C ∩ 𝒜 2 (10 / 2 - 1))
    (𝒨.mpr 𝓀)
  dsimp only at hh
  rw [← he] at hh
  apply hh
  · intro t ht
    have ht' := 𝒡.mp ht
    rw [prefix_prefix C 10 t (by omega)]
    exact hdense t (by omega)
  · rwa [prefix_holes]

def prefix14_form (C : Finset ℕ) (N : ℕ) (h0 : 0 ∈ C) (h1 : 1 ∈ C)
    (hdense : ∀ t ≤ N, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card)
    (hbN : 14 ≤ N) (hmiss : 14 ∉ restrictedSumset C)
    (hholes : (𝒜 1 14 \ restrictedSumset C).card = 3) :
    C ∩ 𝒜 0 14 = {0, 1, 3, 4, 7, 8, 9, 12} := by
  have hi := prefix_missing C N 14 h0 hdense (by decide) hbN hmiss
  have he := reflected_prefix C 14 (by decide) (by decide) h0 h1 hi.2.2.1 hi.2.2.2.2
  have hh := prefix14_certificate (C ∩ 𝒜 2 (14 / 2 - 1))
    (𝒨.mpr 𝓀)
  dsimp only at hh
  rw [← he] at hh
  apply hh
  · intro t ht
    have ht' := 𝒡.mp ht
    rw [prefix_prefix C 14 t (by omega)]
    exact hdense t (by omega)
  · rwa [prefix_holes]

def prefix16_form (C : Finset ℕ) (N : ℕ) (h0 : 0 ∈ C) (h1 : 1 ∈ C)
    (hdense : ∀ t ≤ N, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card)
    (hbN : 16 ≤ N) (hmiss : 16 ∉ restrictedSumset C)
    (hholes : (𝒜 1 16 \ restrictedSumset C).card = 3) :
    C ∩ 𝒜 0 16 = {0, 1, 3, 4, 7, 8, 10, 11, 14} := by
  have hi := prefix_missing C N 16 h0 hdense (by decide) hbN hmiss
  have he := reflected_prefix C 16 (by decide) (by decide) h0 h1 hi.2.2.1 hi.2.2.2.2
  have hh := prefix16_certificate (C ∩ 𝒜 2 (16 / 2 - 1))
    (𝒨.mpr 𝓀)
  dsimp only at hh
  rw [← he] at hh
  apply hh
  · intro t ht
    have ht' := 𝒡.mp ht
    rw [prefix_prefix C 16 t (by omega)]
    exact hdense t (by omega)
  · rwa [prefix_holes]

def prefix6_exception (C : Finset ℕ) (n : ℕ) (hn : 8 ≤ n) (hc : C.card = n)
    (hdense : ∀ t ≤ 2 * n - 2, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card)
    (hp : C ∩ 𝒜 0 6 = {0, 1, 3, 4})
    (hout : ((restrictedSumset C \ C.image (fun x => 2 * n + x)).filter
      (fun s => 2 * n - 2 < s)).card = 0) : False := by
  have hbound := density_support C n (by omega) hc hdense
  have hnot (x : ℕ) (hx : x ≤ 6) (hpnot : x ∉ ({0, 1, 3, 4} : Finset ℕ)) : x ∉ C := by
    rwa [prefix_membership C _ 6 hp x hx]
  have hmiss1 : 2 * n - 1 ∉ restrictedSumset C := by
    have hh := missing_if_no_outside C (2 * n - 2) (2 * n) 2 1 (by omega) (by omega) (by
      rw [offset_translate_iff C _ 6 2 1 hp (by omega)]
      norm_num) hout
    have he : 2 * n - 2 + 1 = 2 * n - 1 := by omega
    rwa [he] at hh
  have hmiss4 : 2 * n + 2 ∉ restrictedSumset C := by
    have hh := missing_if_no_outside C (2 * n - 2) (2 * n) 2 4 (by omega) (by omega) (by
      rw [offset_translate_iff C _ 6 2 4 hp (by omega)]
      norm_num) hout
    have he : 2 * n - 2 + 4 = 2 * n + 2 := by omega
    rwa [he] at hh
  have href := odd_high_reflection C n (by omega) hc hbound hmiss1
  have hN4 : 2 * n - 6 ∈ C := by
    apply (href (2 * n - 6) (by omega)).mpr
    have he : 2 * n - 1 - (2 * n - 6) = 5 := by omega
    rw [he]
    exact hnot 5 (by decide) (by decide)
  have hN5 : 2 * n - 7 ∈ C := by
    apply (href (2 * n - 7) (by omega)).mpr
    have he : 2 * n - 1 - (2 * n - 7) = 6 := by omega
    rw [he]
    exact hnot 6 (by decide) (by decide)
  have hnext : 8 ∈ C ∨ 9 ∈ C := by
    exact after_missing_next C (2 * n - 2) 6 hdense (by decide) (by omega) (by rw [hp]; decide)
  have hnot8 : 8 ∉ C := by
    intro h8
    have hh := add_mem_restrictedSumset h8 hN4 (by omega)
    have he : 8 + (2 * n - 6) = 2 * n + 2 := by omega
    exact hmiss4 (he ▸ hh)
  have h9 : 9 ∈ C := hnext.resolve_left hnot8
  have hn8 : n = 8 := by
    by_contra hn8
    have hh := add_mem_restrictedSumset h9 hN5 (by omega)
    have he : 9 + (2 * n - 7) = 2 * n + 2 := by omega
    exact hmiss4 (he ▸ hh)
  rw [hn8] at href hout
  have h13 : 13 ∈ C := (href 13 (by decide)).mpr (by
    norm_num
    exact hnot 2 (by decide) (by decide))
  have hmiss8 := missing_if_no_outside C 14 16 2 8 rfl (by decide) (by
    rw [offset_translate_iff C _ 6 2 8 hp (by decide)]
    norm_num) hout
  have hh := add_mem_restrictedSumset h9 h13 (by decide)
  exact hmiss8 hh

def prefix8_exception (C : Finset ℕ) (n : ℕ) (hn : 10 ≤ n) (hc : C.card = n)
    (hdense : ∀ t ≤ 2 * n - 2, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card)
    (hp : C ∩ 𝒜 0 8 = {0, 1, 3, 4, 6})
    (hout : ((restrictedSumset C \ C.image (fun x => 2 * n + x)).filter
      (fun s => 2 * n - 2 < s)).card = 0) : False := by
  have hbound := density_support C n (by omega) hc hdense
  have hnot (x : ℕ) (hx : x ≤ 8) (hpnot : x ∉ ({0, 1, 3, 4, 6} : Finset ℕ)) : x ∉ C := by
    rwa [prefix_membership C _ 8 hp x hx]
  have hmiss1 : 2 * n - 1 ∉ restrictedSumset C := by
    have hh := missing_if_no_outside C (2 * n - 2) (2 * n) 2 1 (by omega) (by omega) (by
      rw [offset_translate_iff C _ 8 2 1 hp (by omega)]
      norm_num) hout
    have he : 2 * n - 2 + 1 = 2 * n - 1 := by omega
    rwa [he] at hh
  have hmiss4 : 2 * n - 2 + 4 ∉ restrictedSumset C :=
    missing_if_no_outside C (2 * n - 2) (2 * n) 2 4 (by omega) (by omega) (by
      rw [offset_translate_iff C _ 8 2 4 hp (by omega)]
      norm_num) hout
  have hmiss7 : 2 * n - 2 + 7 ∉ restrictedSumset C :=
    missing_if_no_outside C (2 * n - 2) (2 * n) 2 7 (by omega) (by omega) (by
      rw [offset_translate_iff C _ 8 2 7 hp (by omega)]
      norm_num) hout
  have hnext : 10 ∈ C ∨ 11 ∈ C :=
    after_missing_next C (2 * n - 2) 8 hdense (by decide) (by omega) (by rw [hp]; decide)
  have hnot10 : 10 ∉ C := by
    intro h10
    have hh := high_descent C n 4 10 (by omega) hc hbound hmiss1 hmiss4 h10
      (by omega) (by omega) (by omega)
    exact hnot 7 (by decide) (by decide) hh
  have h11 : 11 ∈ C := hnext.resolve_left hnot10
  have hn10 : n = 10 := by
    by_contra hn10
    have hh := high_descent C n 4 11 (by omega) hc hbound hmiss1 hmiss4 h11
      (by omega) (by omega) (by omega)
    exact hnot 8 (by decide) (by decide) hh
  have hh := high_descent C n 7 11 (by omega) hc hbound hmiss1 hmiss7 h11
    (by omega) (by omega) (by omega)
  exact hnot 5 (by decide) (by decide) hh

set_option maxHeartbeats 1000000 in
def strict_density_bound (C : Finset ℕ) (n l : ℕ) (hn : 2 ≤ n) (hc : C.card = n)
    (h0 : 0 ∈ C) (hl : l ∉ C) (hNl : 2 * n ≤ l)
    (hdense : ∀ t ≤ 2 * n - 2, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card) :
    3 * n - 4 ≤ (restrictedSumset (insert l C)).card := by
  by_contra hbad
  rcases strict_reduction C n l hn hc h0 hl hNl hdense with hg | hs
  · exact hbad hg
  obtain ⟨h, a, b, d, hholes, hprefixholes, ha, hab, hbd, hdN, hamiss, hbmiss, hdmiss, hcases⟩ := hs
  let H := (restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => 2 * n - 2 < s)
  have hcount := outside_partition_count C (2 * n - 2) l hl (by omega)
  change (restrictedSumset (insert l C)).card + (𝒜 1 (2 * n - 2) \ restrictedSumset C).card =
    2 * n - 2 + C.card + H.card at hcount
  have hH : H.card + 3 ≤ h := by omega
  have h1 := one_mem_of_density C n hn h0 hdense
  have hhigh := high_count C n a b d hn h0 hdense ha hab hbd hdN hamiss hbmiss hdmiss
  have hpairs := high_pair_present C n a b d hn h0 hdense ha hab hbd hdN hamiss hbmiss hdmiss
  have hspace := missing_spacing C (2 * n - 2) b d h0 hdense (by omega) hbd hdN hbmiss hdmiss
  let delta := l - (2 * n - 2)
  have hdelta : 2 ≤ delta := by dsimp [delta]; omega
  have hleq : l = 2 * n - 2 + delta := by dsimp [delta]; omega
  have hget (u v : ℕ) (hu : 1 ≤ u) (huv : u < v) (hvb : v ≤ b) (hvu : v ≤ u + 2)
      (huout : u ∉ C.image (fun x => delta + x))
      (hvout : v ∉ C.image (fun x => delta + x)) :
      ∃ s ∈ H, 2 * n - 2 + u ≤ s ∧ s ≤ 2 * n - 2 + v :=
    pair_extra C (2 * n - 2) l delta u v hleq hu huv (hpairs u v hu huv hvb hvu) huout hvout
  rcases hcases with ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · have hp := prefix6_form C (2 * n - 2) h0 h1 hdense (by omega) hbmiss hprefixholes
    by_cases hd : 3 ≤ delta
    · have hh := coverage_lower C {0, 1, 3, 4} n 6 l delta 3 hleq hp hd hhigh
      have he : ({0, 1, 3, 4} ∩ 𝒜 0 (6 - 3) : Finset ℕ).card = 3 := by decide
      rw [he] at hh
      change (2 * 6) / 3 ≤ H.card + 3 at hh
      omega
    · have hd2 : delta = 2 := by omega
      have hlEq : l = 2 * n := by omega
      have hzero : H.card = 0 := by omega
      apply prefix6_exception C n (by omega) hc hdense hp
      simpa only [H, hlEq] using hzero
  · have hp := prefix8_form C (2 * n - 2) h0 h1 hdense (by omega) hbmiss hprefixholes
    by_cases hd : 3 ≤ delta
    · have hh := coverage_lower C {0, 1, 3, 4, 6} n 8 l delta 3 hleq hp hd hhigh
      have he : ({0, 1, 3, 4, 6} ∩ 𝒜 0 (8 - 3) : Finset ℕ).card = 4 := by decide
      rw [he] at hh
      change (2 * 8) / 3 ≤ H.card + 4 at hh
      omega
    · have hd2 : delta = 2 := by omega
      have hlEq : l = 2 * n := by omega
      have hzero : H.card = 0 := by omega
      apply prefix8_exception C n (by omega) hc hdense hp
      simpa only [H, hlEq] using hzero
  · have hp := prefix10_form C (2 * n - 2) h0 h1 hdense (by omega) hbmiss hprefixholes
    rcases hp with hp | hp | hp
    · by_cases hd : 3 ≤ delta
      · have hh := coverage_lower C {0, 1, 3, 4, 5, 8} n 10 l delta 3 hleq hp hd hhigh
        have he : ({0, 1, 3, 4, 5, 8} ∩ 𝒜 0 (10 - 3) : Finset ℕ).card = 5 := by decide
        rw [he] at hh
        change 20 / 3 ≤ H.card + 5 at hh
        omega
      · have hd2 : delta = 2 := by omega
        obtain ⟨s, hs, hsb⟩ := hget 8 9 (by decide) (by decide) (by decide) (by decide)
          (by rw [offset_translate_iff C {0, 1, 3, 4, 5, 8} 10 delta 8 hp (by omega)]; norm_num [hd2])
          (by rw [offset_translate_iff C {0, 1, 3, 4, 5, 8} 10 delta 9 hp (by omega)]; norm_num [hd2])
        have hpos : 0 < H.card := 𝒶.mpr ⟨s, hs⟩
        omega
    · by_cases hd : 3 ≤ delta
      · have hh := coverage_lower C {0, 1, 3, 5, 6, 8} n 10 l delta 3 hleq hp hd hhigh
        have he : ({0, 1, 3, 5, 6, 8} ∩ 𝒜 0 (10 - 3) : Finset ℕ).card = 5 := by decide
        rw [he] at hh
        change 20 / 3 ≤ H.card + 5 at hh
        omega
      · have hd2 : delta = 2 := by omega
        obtain ⟨s, hs, hsb⟩ := hget 4 6 (by decide) (by decide) (by decide) (by decide)
          (by rw [offset_translate_iff C {0, 1, 3, 5, 6, 8} 10 delta 4 hp (by omega)]; norm_num [hd2])
          (by rw [offset_translate_iff C {0, 1, 3, 5, 6, 8} 10 delta 6 hp (by omega)]; norm_num [hd2])
        have hpos : 0 < H.card := 𝒶.mpr ⟨s, hs⟩
        omega
    · by_cases hd : 4 ≤ delta
      · have hh := coverage_lower C {0, 1, 2, 5, 6, 7} n 10 l delta 4 hleq hp hd hhigh
        have he : ({0, 1, 2, 5, 6, 7} ∩ 𝒜 0 (10 - 4) : Finset ℕ).card = 5 := by decide
        rw [he] at hh
        change 20 / 3 ≤ H.card + 5 at hh
        omega
      · have hdd : delta = 2 ∨ delta = 3 := by omega
        rcases hdd with hd2 | hd3
        · obtain ⟨s, hs, hsb⟩ := hget 5 6 (by decide) (by decide) (by decide) (by decide)
            (by rw [offset_translate_iff C {0, 1, 2, 5, 6, 7} 10 delta 5 hp (by omega)]; norm_num [hd2])
            (by rw [offset_translate_iff C {0, 1, 2, 5, 6, 7} 10 delta 6 hp (by omega)]; norm_num [hd2])
          have hpos : 0 < H.card := 𝒶.mpr ⟨s, hs⟩
          omega
        · obtain ⟨s, hs, hsb⟩ := hget 1 2 (by decide) (by decide) (by decide) (by decide)
            (by rw [offset_translate_iff C {0, 1, 2, 5, 6, 7} 10 delta 1 hp (by omega)]; norm_num [hd3])
            (by rw [offset_translate_iff C {0, 1, 2, 5, 6, 7} 10 delta 2 hp (by omega)]; norm_num [hd3])
          have hpos : 0 < H.card := 𝒶.mpr ⟨s, hs⟩
          omega
  · have hp := prefix14_form C (2 * n - 2) h0 h1 hdense (by omega) hbmiss hprefixholes
    by_cases hd : 3 ≤ delta
    · have hh := coverage_lower C {0, 1, 3, 4, 7, 8, 9, 12} n 14 l delta 3 hleq hp hd hhigh
      have he : ({0, 1, 3, 4, 7, 8, 9, 12} ∩ 𝒜 0 (14 - 3) : Finset ℕ).card = 7 := by decide
      rw [he] at hh
      change (2 * 14) / 3 ≤ H.card + 7 at hh
      omega
    · have hd2 : delta = 2 := by omega
      obtain ⟨s1, hs1, hb1⟩ := hget 7 8 (by decide) (by decide) (by decide) (by decide)
        (by rw [offset_translate_iff C {0, 1, 3, 4, 7, 8, 9, 12} 14 delta 7 hp (by omega)]; norm_num [hd2])
        (by rw [offset_translate_iff C {0, 1, 3, 4, 7, 8, 9, 12} 14 delta 8 hp (by omega)]; norm_num [hd2])
      obtain ⟨s2, hs2, hb2⟩ := hget 12 13 (by decide) (by decide) (by decide) (by decide)
        (by rw [offset_translate_iff C {0, 1, 3, 4, 7, 8, 9, 12} 14 delta 12 hp (by omega)]; norm_num [hd2])
        (by rw [offset_translate_iff C {0, 1, 3, 4, 7, 8, 9, 12} 14 delta 13 hp (by omega)]; norm_num [hd2])
      have htwo : 1 < H.card := 𝓠.mpr ⟨s1, hs1, s2, hs2, by omega⟩
      omega
  · have hp := prefix16_form C (2 * n - 2) h0 h1 hdense (by omega) hbmiss hprefixholes
    by_cases hd : 3 ≤ delta
    · have hh := coverage_lower C {0, 1, 3, 4, 7, 8, 10, 11, 14} n 16 l delta 3 hleq hp hd hhigh
      have he : ({0, 1, 3, 4, 7, 8, 10, 11, 14} ∩ 𝒜 0 (16 - 3) : Finset ℕ).card = 8 := by decide
      rw [he] at hh
      change (2 * 16) / 3 ≤ H.card + 8 at hh
      omega
    · have hd2 : delta = 2 := by omega
      obtain ⟨s1, hs1, hb1⟩ := hget 7 8 (by decide) (by decide) (by decide) (by decide)
        (by rw [offset_translate_iff C {0, 1, 3, 4, 7, 8, 10, 11, 14} 16 delta 7 hp (by omega)]; norm_num [hd2])
        (by rw [offset_translate_iff C {0, 1, 3, 4, 7, 8, 10, 11, 14} 16 delta 8 hp (by omega)]; norm_num [hd2])
      obtain ⟨s2, hs2, hb2⟩ := hget 14 15 (by decide) (by decide) (by decide) (by decide)
        (by rw [offset_translate_iff C {0, 1, 3, 4, 7, 8, 10, 11, 14} 16 delta 14 hp (by omega)]; norm_num [hd2])
        (by rw [offset_translate_iff C {0, 1, 3, 4, 7, 8, 10, 11, 14} 16 delta 15 hp (by omega)]; norm_num [hd2])
      have htwo : 1 < H.card := 𝓠.mpr ⟨s1, hs1, s2, hs2, by omega⟩
      omega

end H3Proof

namespace H3Proof

def odd_double_cancel (L : ℕ) [NeZero L] (hodd : L % 2 = 1) (x y : ZMod L)
    (he : x + x = y + y) : x = y := by
  have hh : (x - y) + (x - y) = 0 := by linear_combination he
  have hv := H2Proof.double_val (x - y) 0 hh
  simp only [𝓗, 𝓭] at hv
  have hz : (x - y).val = 0 := by omega
  have hz' : x - y = 0 := by
    apply 𝓖 L
    simpa only [𝓗] using hz
  exact sub_eq_zero.mp hz'

def cyclic_reflection_or (L : ℕ) [NeZero L] (B : Finset (ZMod L))
    (hc : B.card = L / 2 + 1) (s : ZMod L)
    (hs : ∀ x ∈ B, ∀ y ∈ B, x + y = s → x = y) (x : ZMod L) :
    x ∈ B ∨ s - x ∈ B := by
  classical
  have hh := (H2Proof.cyclic_reflection L B hc s hs).1 x
  by_cases hx : x ∈ B
  · exact Or.inl hx
  · right
    by_contra hy
    rw [if_neg hx, if_neg hy] at hh
    split_ifs at hh <;> omega

def cyclic_shift_present (L : ℕ) [NeZero L] (hodd : L % 2 = 1)
    (B : Finset (ZMod L)) (hc : B.card = L / 2 + 1) (a b x : ZMod L)
    (ha : ∀ u ∈ B, ∀ v ∈ B, u + v = a + a → u = v)
    (hb : ∀ u ∈ B, ∀ v ∈ B, u + v = b + b → u = v)
    (hx : x ∈ B) (hxa : x ≠ a) : x + (b + b - (a + a)) ∈ B := by
  have hy : a + a - x ∉ B := by
    intro hy
    have he := ha x hx (a + a - x) hy (by abel)
    have hh : x + x = a + a := by linear_combination he
    exact hxa (odd_double_cancel L hodd x a hh)
  have hh := (cyclic_reflection_or L B hc (b + b) hb (a + a - x)).resolve_left hy
  have he : b + b - (a + a - x) = x + (b + b - (a + a)) := by abel
  rwa [he] at hh

def cyclic_fiber_forward (L : ℕ) [NeZero L] (hodd : L % 2 = 1)
    (B : Finset (ZMod L)) (hc : B.card = L / 2 + 1) (a b w x : ZMod L)
    (ha : ∀ u ∈ B, ∀ v ∈ B, u + v = a + a → u = v)
    (hb : ∀ u ∈ B, ∀ v ∈ B, u + v = b + b → u = v)
    (hx : x ∈ B ∧ w - x ∈ B) (hxa : x ≠ a) (hxb : w - x ≠ b) :
    x + (b + b - (a + a)) ∈ B ∧ w - (x + (b + b - (a + a))) ∈ B := by
  refine ⟨cyclic_shift_present L hodd B hc a b x ha hb hx.1 hxa, ?_⟩
  have hh := cyclic_shift_present L hodd B hc b a (w - x) hb ha hx.2 hxb
  convert hh using 1 <;> abel

def cyclic_fiber_backward (L : ℕ) [NeZero L] (hodd : L % 2 = 1)
    (B : Finset (ZMod L)) (hc : B.card = L / 2 + 1) (a b w x : ZMod L)
    (ha : ∀ u ∈ B, ∀ v ∈ B, u + v = a + a → u = v)
    (hb : ∀ u ∈ B, ∀ v ∈ B, u + v = b + b → u = v)
    (hx : x ∈ B ∧ w - x ∈ B) (hxb : x ≠ b) (hxa : w - x ≠ a) :
    x - (b + b - (a + a)) ∈ B ∧ w - (x - (b + b - (a + a))) ∈ B := by
  have hh := cyclic_fiber_forward L hodd B hc b a w x hb ha hx hxb hxa
  convert hh using 1 <;> congr 1 <;> abel

def cyclic_fiber_neighbor (L : ℕ) [NeZero L] (hodd : L % 2 = 1)
    (B : Finset (ZMod L)) (hc : B.card = L / 2 + 1) (a b w x : ZMod L)
    (hab : a ≠ b) (hwa : w ≠ a + a) (hwb : w ≠ b + b)
    (ha : ∀ u ∈ B, ∀ v ∈ B, u + v = a + a → u = v)
    (hb : ∀ u ∈ B, ∀ v ∈ B, u + v = b + b → u = v)
    (hx : x ∈ B ∧ w - x ∈ B) :
    (x + (b + b - (a + a)) ∈ B ∧ w - (x + (b + b - (a + a))) ∈ B) ∨
    (x - (b + b - (a + a)) ∈ B ∧ w - (x - (b + b - (a + a))) ∈ B) := by
  by_cases hxa : x = a
  · right
    apply cyclic_fiber_backward L hodd B hc a b w x ha hb hx
    · simpa only [hxa] using hab
    · intro he
      apply hwa
      linear_combination he + congrArg (fun z => z) hxa
  · by_cases hxb : w - x = b
    · right
      apply cyclic_fiber_backward L hodd B hc a b w x ha hb hx
      · intro he
        apply hwb
        linear_combination hxb + he
      · simpa only [hxb] using hab.symm
    · exact Or.inl (cyclic_fiber_forward L hodd B hc a b w x ha hb hx hxa hxb)

def cyclic_endpoint (L : ℕ) [NeZero L] (hodd : L % 2 = 1)
    (B : Finset (ZMod L)) (hc : B.card = L / 2 + 1) (a b x y : ZMod L)
    (ha : ∀ u ∈ B, ∀ v ∈ B, u + v = a + a → u = v)
    (hb : ∀ u ∈ B, ∀ v ∈ B, u + v = b + b → u = v)
    (hx : x ∈ B) (hy : y ∈ B)
    (hback : ¬(x - (b + b - (a + a)) ∈ B ∧ y + (b + b - (a + a)) ∈ B)) :
    x = b ∨ y = a := by
  by_cases he : x = b
  · exact Or.inl he
  · right
    by_contra hyne
    apply hback
    have hh := cyclic_fiber_backward L hodd B hc a b (x + y) x ha hb
      ⟨hx, by simpa only [add_sub_cancel_left] using hy⟩ he (by simpa only [add_sub_cancel_left] using hyne)
    convert hh using 1 <;> congr 1 <;> abel

def cyclic_pair_end (L : ℕ) [NeZero L] (hodd : L % 2 = 1)
    (B : Finset (ZMod L)) (hc : B.card = L / 2 + 1) (a b x y : ZMod L)
    (hab : a ≠ b) (hxy : x ≠ y)
    (ha : ∀ u ∈ B, ∀ v ∈ B, u + v = a + a → u = v)
    (hb : ∀ u ∈ B, ∀ v ∈ B, u + v = b + b → u = v)
    (hx : x ∈ B) (hy : y ∈ B)
    (hf : ∀ z, z ∈ B → x + y - z ∈ B → z = x ∨ z = y)
    (hstep : y = x + (b + b - (a + a))) :
    x = b ∨ y = a := by
  apply cyclic_endpoint L hodd B hc a b x y ha hb hx hy
  rintro ⟨hx', hy'⟩
  have hh := hf (x - (b + b - (a + a))) hx' (by convert hy' using 1 <;> abel)
  rcases hh with he | he
  · apply hab
    apply odd_double_cancel L hodd a b
    linear_combination he
  · have hd : (b + b - (a + a)) + (b + b - (a + a)) = 0 := by
      linear_combination -hstep - he
    have hz := odd_double_cancel L hodd (b + b - (a + a)) 0 (by simpa using hd)
    apply hab
    apply odd_double_cancel L hodd a b
    linear_combination -hz

def cyclic_two_fiber (L : ℕ) [NeZero L] (hodd : L % 2 = 1)
    (B : Finset (ZMod L)) (hc : B.card = L / 2 + 1) (a b x y : ZMod L)
    (hab : a ≠ b) (hxy : x ≠ y)
    (ha : ∀ u ∈ B, ∀ v ∈ B, u + v = a + a → u = v)
    (hb : ∀ u ∈ B, ∀ v ∈ B, u + v = b + b → u = v)
    (hx : x ∈ B) (hy : y ∈ B)
    (hf : ∀ z, z ∈ B → x + y - z ∈ B → z = x ∨ z = y) :
    ∃ e s : ZMod L,
      ((e = x ∧ s = y - x) ∨ (e = y ∧ s = x - y)) ∧
      (∀ u ∈ B, ∀ v ∈ B, u + v = e + e → u = v) ∧
      (∀ u ∈ B, ∀ v ∈ B, u + v = e + e - s → u = v) := by
  let d := b + b - (a + a)
  have hd : d ≠ 0 := by
    intro he
    apply hab
    apply odd_double_cancel L hodd a b
    linear_combination -he
  have hwA : x + y ≠ a + a := fun he => hxy (ha x hx y hy he)
  have hwB : x + y ≠ b + b := fun he => hxy (hb x hx y hy he)
  have hh := cyclic_fiber_neighbor L hodd B hc a b (x + y) x hab hwA hwB ha hb
    ⟨hx, by simpa only [add_sub_cancel_left] using hy⟩
  have hcase : y = x + d ∨ x = y + d := by
    rcases hh with hh | hh
    · have he := hf (x + d) hh.1 hh.2
      rcases he with he | he
      · exact False.elim (hd (by linear_combination he))
      · exact Or.inl he.symm
    · have he := hf (x - d) hh.1 hh.2
      rcases he with he | he
      · exact False.elim (hd (by linear_combination -he))
      · exact Or.inr (by linear_combination he)
  rcases hcase with hstep | hstep
  · have he := cyclic_pair_end L hodd B hc a b x y hab hxy ha hb hx hy hf hstep
    rcases he with he | he
    · refine ⟨x, d, Or.inl ⟨rfl, by linear_combination -hstep⟩, ?_, ?_⟩
      · simpa only [he] using hb
      · have hs : x + x - d = a + a := by dsimp [d]; rw [he]; abel
        simpa only [hs] using ha
    · refine ⟨y, -d, Or.inr ⟨rfl, by linear_combination hstep⟩, ?_, ?_⟩
      · simpa only [he] using ha
      · have hs : y + y - -d = b + b := by dsimp [d]; rw [he]; abel
        simpa only [hs] using hb
  · have hf' : ∀ z, z ∈ B → y + x - z ∈ B → z = y ∨ z = x := by
      intro z hz hz'
      exact (hf z hz (by simpa only [add_comm y x] using hz')).symm
    have he := cyclic_pair_end L hodd B hc a b y x hab hxy.symm ha hb hy hx hf' hstep
    rcases he with he | he
    · refine ⟨y, d, Or.inr ⟨rfl, by linear_combination -hstep⟩, ?_, ?_⟩
      · simpa only [he] using hb
      · have hs : y + y - d = a + a := by dsimp [d]; rw [he]; abel
        simpa only [hs] using ha
    · refine ⟨x, -d, Or.inl ⟨rfl, by linear_combination hstep⟩, ?_, ?_⟩
      · simpa only [he] using ha
      · have hs : x + x - -d = b + b := by dsimp [d]; rw [he]; abel
        simpa only [hs] using hb

def cyclic_triple_end (L : ℕ) [NeZero L] (hodd : L % 2 = 1)
    (B : Finset (ZMod L)) (hc : B.card = L / 2 + 1) (a b x y m : ZMod L)
    (hab : a ≠ b) (hthree : (y - x) + (y - x) + (y - x) ≠ 0)
    (ha : ∀ u ∈ B, ∀ v ∈ B, u + v = a + a → u = v)
    (hb : ∀ u ∈ B, ∀ v ∈ B, u + v = b + b → u = v)
    (hx : x ∈ B) (hy : y ∈ B)
    (hf : ∀ z, z ∈ B → x + y - z ∈ B → z = x ∨ z = y ∨ z = m)
    (hmidstep : m = x + (b + b - (a + a)))
    (hstep : y = x + (b + b - (a + a)) + (b + b - (a + a))) :
    x = b ∨ y = a := by
  apply cyclic_endpoint L hodd B hc a b x y ha hb hx hy
  rintro ⟨hx', hy'⟩
  have hh := hf (x - (b + b - (a + a))) hx' (by convert hy' using 1 <;> abel)
  rcases hh with he | he | he
  · apply hab
    apply odd_double_cancel L hodd a b
    linear_combination he
  · apply hthree
    linear_combination hstep - 2 * he
  · have hd : (b + b - (a + a)) + (b + b - (a + a)) = 0 := by
      linear_combination -hmidstep - he
    have hz := odd_double_cancel L hodd (b + b - (a + a)) 0 (by simpa using hd)
    apply hab
    apply odd_double_cancel L hodd a b
    linear_combination -hz

def cyclic_three_fiber (L : ℕ) [NeZero L] (hodd : L % 2 = 1)
    (B : Finset (ZMod L)) (hc : B.card = L / 2 + 1) (a b x y m : ZMod L)
    (hab : a ≠ b) (hxy : x ≠ y) (hthree : (y - x) + (y - x) + (y - x) ≠ 0)
    (ha : ∀ u ∈ B, ∀ v ∈ B, u + v = a + a → u = v)
    (hb : ∀ u ∈ B, ∀ v ∈ B, u + v = b + b → u = v)
    (hx : x ∈ B) (hy : y ∈ B) (hm : m ∈ B) (hmxy : m + m = x + y)
    (hf : ∀ z, z ∈ B → x + y - z ∈ B → z = x ∨ z = y ∨ z = m) :
    ∃ e s : ZMod L,
      ((e = x ∧ s + s = y - x) ∨ (e = y ∧ s + s = x - y)) ∧
      (∀ u ∈ B, ∀ v ∈ B, u + v = e + e → u = v) ∧
      (∀ u ∈ B, ∀ v ∈ B, u + v = e + e - s → u = v) := by
  let d := b + b - (a + a)
  have hd : d ≠ 0 := by
    intro he
    apply hab
    apply odd_double_cancel L hodd a b
    linear_combination -he
  have hwA : x + y ≠ a + a := fun he => hxy (ha x hx y hy he)
  have hwB : x + y ≠ b + b := fun he => hxy (hb x hx y hy he)
  have hh := cyclic_fiber_neighbor L hodd B hc a b (x + y) m hab hwA hwB ha hb
    ⟨hm, by convert hm using 1; linear_combination -hmxy⟩
  have hmplus : m + d ∈ B ∧ x + y - (m + d) ∈ B := by
    rcases hh with hforward | hback
    · exact hforward
    · constructor
      · convert hback.2 using 1
        linear_combination hmxy
      · convert hback.1 using 1
        linear_combination -hmxy
  have hcase : m + d = x ∨ m + d = y := by
    rcases hf (m + d) hmplus.1 hmplus.2 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hd (by linear_combination h))
  rcases hcase with hstep | hstep
  · have hmid : m = y + d := by linear_combination hmxy - hstep
    have hfull : x = y + d + d := by linear_combination hmxy - 2 * hstep
    have hf' : ∀ z, z ∈ B → y + x - z ∈ B → z = y ∨ z = x ∨ z = m := by
      intro z hz hz'
      rcases hf z hz (by simpa only [add_comm y x] using hz') with he | he | he
      · exact Or.inr (Or.inl he)
      · exact Or.inl he
      · exact Or.inr (Or.inr he)
    have hthree' : (x - y) + (x - y) + (x - y) ≠ 0 := by
      intro he
      apply hthree
      linear_combination -he
    have he := cyclic_triple_end L hodd B hc a b y x m hab hthree' ha hb hy hx hf' hmid hfull
    rcases he with he | he
    · refine ⟨y, d, Or.inr ⟨rfl, by linear_combination -hfull⟩, ?_, ?_⟩
      · simpa only [he] using hb
      · have hs : y + y - d = a + a := by dsimp [d]; rw [he]; abel
        simpa only [hs] using ha
    · refine ⟨x, -d, Or.inl ⟨rfl, by linear_combination hfull⟩, ?_, ?_⟩
      · simpa only [he] using ha
      · have hs : x + x - -d = b + b := by dsimp [d]; rw [he]; abel
        simpa only [hs] using hb
  · have hmid : m = x + d := by linear_combination hmxy - hstep
    have hfull : y = x + d + d := by linear_combination hmxy - 2 * hstep
    have he := cyclic_triple_end L hodd B hc a b x y m hab hthree ha hb hx hy hf hmid hfull
    rcases he with he | he
    · refine ⟨x, d, Or.inl ⟨rfl, by linear_combination -hfull⟩, ?_, ?_⟩
      · simpa only [he] using hb
      · have hs : x + x - d = a + a := by dsimp [d]; rw [he]; abel
        simpa only [hs] using ha
    · refine ⟨y, -d, Or.inr ⟨rfl, by linear_combination hfull⟩, ?_, ?_⟩
      · simpa only [he] using ha
      · have hs : y + y - -d = b + b := by dsimp [d]; rw [he]; abel
        simpa only [hs] using hb

def unit_progression (L : ℕ) [NeZero L] (hodd : L % 2 = 1)
    (B : Finset (ZMod L)) (hc : B.card = L / 2 + 1) (e s : ZMod L) (hs : IsUnit s)
    (hfirst : ∀ u ∈ B, ∀ v ∈ B, u + v = e + e → u = v)
    (hsecond : ∀ u ∈ B, ∀ v ∈ B, u + v = e + e - s → u = v) :
    (∀ i : ℕ, i ≤ L / 2 → e + (i : ZMod L) * s ∈ B) ∧
    (∀ x ∈ B, ∃ i : ℕ, i ≤ L / 2 ∧ e + (i : ZMod L) * s = x) := by
  classical
  have hL : 0 < L := 𝔒 (NeZero.ne L)
  have hstart : e ∈ B := by
    have hh := cyclic_reflection_or L B hc (e + e) hfirst e
    simpa only [add_sub_cancel_left, or_self] using hh
  have hpres : ∀ i : ℕ, i ≤ L / 2 → e + (i : ZMod L) * s ∈ B := by
    intro i
    induction i with
    | zero => simpa using hstart
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      let y := e + e - s - (e + (i : ZMod L) * s)
      have hy : y ∉ B := by
        intro hy
        have he := hsecond (e + (i : ZMod L) * s) hprev y hy (by dsimp [y]; ring)
        have hmul : ((2 * i + 1 : ℕ) : ZMod L) * s = 0 * s := by
          push_cast
          dsimp [y] at he
          linear_combination he
        have hcast := hs.mul_right_cancel hmul
        have hdiv := (𝓐 (2 * i + 1) L).mp hcast
        have hle := 𝓼 (by omega : 0 < 2 * i + 1) hdiv
        omega
      have hh := (cyclic_reflection_or L B hc (e + e) hfirst y).resolve_left hy
      convert hh using 1
      dsimp [y]
      push_cast
      ring
  let P := (𝒣 (L / 2 + 1)).image (fun i : ℕ => e + (i : ZMod L) * s)
  have hsub : P ⊆ B := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := 𝒞.mp hx
    exact hpres i (by have := 𝒡.mp hi; omega)
  have hPc : P.card = L / 2 + 1 := by
    rw [𝒰, 𝓣]
    intro i hi j hj he
    have hi' := 𝒡.mp hi
    have hj' := 𝒡.mp hj
    have hmul : (i : ZMod L) * s = (j : ZMod L) * s := add_left_cancel he
    exact H2Proof.cast_injective_below L (by omega) (by omega) (hs.mul_right_cancel hmul)
  have hPB : P = B := 𝒾 hsub (by omega)
  refine ⟨hpres, ?_⟩
  intro x hx
  have hxP : x ∈ P := hPB.symm ▸ hx
  obtain ⟨i, hi, he⟩ := 𝒞.mp hxP
  exact ⟨i, by have := 𝒡.mp hi; omega, he⟩

def three_class_obstruction (L : ℕ) [NeZero L] (hL : 5 ≤ L) (hodd : L % 2 = 1)
    (B : Finset (ZMod L)) (hc : B.card = L / 2 + 1) (h0 : 0 ∈ B) (h1 : 1 ∈ B)
    (hdiv : 3 ∣ L) (e s : ZMod L)
    (he : 𝓦 hdiv (ZMod 3) e = 2)
    (hs : s + s = 3 ∨ s + s = -3)
    (hf : ∀ u ∈ B, ∀ v ∈ B, u + v = e + e → u = v)
    (hg : ∀ u ∈ B, ∀ v ∈ B, u + v = e + e - s → u = v) : False := by
  classical
  let ψ := 𝓦 hdiv (ZMod 3)
  change ψ e = 2 at he
  have hthree : (3 : ZMod 3) = 0 := by decide
  have hsψ : ψ s = 0 := by
    apply odd_double_cancel 3 (by decide) (ψ s) 0
    rcases hs with hs | hs
    · have hh := congrArg ψ hs
      simpa only [map_add, map_ofNat, hthree, zero_add] using hh
    · have hh := congrArg ψ hs
      simpa only [map_add, map_neg, map_ofNat, hthree, neg_zero, zero_add] using hh
  obtain ⟨a, ha⟩ := (H2Proof.cyclic_reflection L B hc (e + e - s) hg).2
  have haψ : ψ a = 2 := by
    apply odd_double_cancel 3 (by decide) (ψ a) 2
    have hh := congrArg ψ ha
    simpa only [map_add, map_sub, hsψ, sub_zero, he] using hh
  have haMiss : ∀ u ∈ B, ∀ v ∈ B, u + v = a + a → u = v := by
    simpa only [ha] using hg
  have hstep : e + e - (a + a) = s := by linear_combination -ha
  let F := fun x : ZMod L => if ψ x = 1 then (if x ∈ B then (1 : ℤ) else 0) else 0
  have hp : 𝓄                 F s := by
    intro x
    have hψ : ψ (x + s) = ψ x := by rw [map_add, hsψ, add_zero]
    dsimp only [F]
    rw [hψ]
    by_cases hx : ψ x = 1
    · simp only [if_pos hx]
      have hxa : x ≠ a := by intro heq; rw [heq, haψ] at hx; exact (by decide : (2 : ZMod 3) ≠ 1) hx
      have hxe : x + s ≠ e := by intro heq; rw [heq, he] at hψ; rw [hx] at hψ; exact (by decide : (2 : ZMod 3) ≠ 1) hψ
      have hiff : x + s ∈ B ↔ x ∈ B := by
        constructor
        · intro hxB
          have hh := cyclic_shift_present L hodd B hc e a (x + s) hf haMiss hxB hxe
          have heq : x + s + (a + a - (e + e)) = x := by linear_combination ha
          rwa [heq] at hh
        · intro hxB
          have hh := cyclic_shift_present L hodd B hc a e x haMiss hf hxB hxa
          rwa [hstep] at hh
      simp only [hiff]
    · simp only [if_neg hx]
  have hp3 : 𝓄 F (3 : ZMod L) := by
    have hh := hp.nsmul 2
    rw [two_nsmul] at hh
    rcases hs with hs | hs
    · rwa [hs] at hh
    · rw [hs] at hh
      simpa only [neg_neg] using hh.neg
  have hψee : ψ (e + e) = 1 := by rw [map_add, he]; decide
  have hval (x : ZMod L) : (ψ x).val = x.val % 3 := by
    conv_lhs => rw [← 𝒲 x]
    rw [map_natCast, 𝓋]
  have hrem : (e + e).val % 3 = (1 : ZMod L).val % 3 := by
    rw [← hval, ← hval, hψee, map_one]
  have hEq := H2Proof.periodic_residue L 3 F hp3 (e + e) 1 hrem
  have heeB : e + e ∈ B := by
    by_contra hn
    dsimp only [F] at hEq
    rw [if_pos hψee, if_pos (map_one ψ), if_neg hn, if_pos h1] at hEq
    omega
  have hz := hf 0 h0 (e + e) heeB (by simp)
  have hzψ := congrArg ψ hz
  rw [map_zero, hψee] at hzψ
  exact (by decide : (0 : ZMod 3) ≠ 1) hzψ

def terminal_endpoint_obstruction (L : ℕ) [NeZero L] (hL : 11 ≤ L) (hodd : L % 2 = 1)
    (B : Finset (ZMod L)) (hc : B.card = L / 2 + 1) (h0 : 0 ∈ B) (h1 : 1 ∈ B)
    (e s : ZMod L)
    (hes : (e = -4 ∧ s + s = 3) ∨ (e = -1 ∧ s + s = -3))
    (hf : ∀ u ∈ B, ∀ v ∈ B, u + v = e + e → u = v)
    (hg : ∀ u ∈ B, ∀ v ∈ B, u + v = e + e - s → u = v) : False := by
  by_cases hdiv : 3 ∣ L
  · apply three_class_obstruction L (by omega) hodd B hc h0 h1 hdiv e s
    · rcases hes with ⟨he, hs⟩ | ⟨he, hs⟩ <;> simp only [he, map_neg, map_ofNat, map_one] <;> decide
    · exact hes.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
    · exact hf
    · exact hg
  have h3unit : IsUnit (3 : ZMod L) :=
    (𝔳 3 L).mpr (((by decide : Nat.Prime 3).coprime_iff_not_dvd).mpr hdiv)
  have hsunit : IsUnit s := by
    apply isUnit_of_mul_isUnit_right (x := (2 : ZMod L))
    rw [two_mul]
    rcases hes with ⟨he, hs⟩ | ⟨he, hs⟩
    · rw [hs]; exact h3unit
    · rw [hs]; exact h3unit.neg
  have hp := unit_progression L hodd B hc e s hsunit hf hg
  obtain ⟨i, hi, hie⟩ := hp.2 0 h0
  obtain ⟨j, hj, hje⟩ := hp.2 1 h1
  rcases hes with ⟨he, hs⟩ | ⟨he, hs⟩
  · rw [he] at hie hje
    have hi3 : ((3 * i : ℕ) : ZMod L) = ((8 : ℕ) : ZMod L) := by
      push_cast
      linear_combination 2 * hie - (i : ZMod L) * hs
    have hj3 : ((3 * j : ℕ) : ZMod L) = ((10 : ℕ) : ZMod L) := by
      push_cast
      linear_combination 2 * hje - (j : ZMod L) * hs
    have hiv : (3 * i) % L = 8 := by
      have hh := congrArg 𝓚 hi3
      simpa only [𝓋, 𝒵 (show 8 < L by omega)] using hh
    have hjv : (3 * j) % L = 10 := by
      have hh := congrArg 𝓚 hj3
      simpa only [𝓋, 𝒵 (show 10 < L by omega)] using hh
    have hia := H2Proof.small_mod L (3 * i) 8 (by omega) (by omega) hiv
    have hja := H2Proof.small_mod L (3 * j) 10 (by omega) (by omega) hjv
    omega
  · rw [he] at hie hje
    have hi3 : ((3 * i + 2 : ℕ) : ZMod L) = 0 := by
      push_cast
      linear_combination (i : ZMod L) * hs - 2 * hie
    have hj3 : ((3 * j + 4 : ℕ) : ZMod L) = 0 := by
      push_cast
      linear_combination (j : ZMod L) * hs - 2 * hje
    have hiv : (3 * i + 2) % L = 0 := by
      have hh := congrArg 𝓚 hi3
      simpa only [𝓋, 𝓗] using hh
    have hjv : (3 * j + 4) % L = 0 := by
      have hh := congrArg 𝓚 hj3
      simpa only [𝓋, 𝓗] using hh
    have hia := H2Proof.small_mod L (3 * i + 2) 0 (by omega) (by omega) hiv
    have hja := H2Proof.small_mod L (3 * j + 4) 0 (by omega) (by omega) hjv
    omega

def boundary_endpoint_obstruction (L : ℕ) [NeZero L] (hL : 7 ≤ L) (hodd : L % 2 = 1)
    (B : Finset (ZMod L)) (hc : B.card = L / 2 + 1) (h0 : 0 ∈ B) (h1 : 1 ∉ B)
    (hzero : ¬(∀ u ∈ B, ∀ v ∈ B, u + v = 0 → u = v))
    (e s : ZMod L)
    (hes : (e = 2 ∧ s = 1) ∨ (e = 3 ∧ s = -1) ∨
      (e = 2 ∧ s + s = 1) ∨ (e = 3 ∧ s + s = -1))
    (hf : ∀ u ∈ B, ∀ v ∈ B, u + v = e + e → u = v)
    (hg : ∀ u ∈ B, ∀ v ∈ B, u + v = e + e - s → u = v) : False := by
  have hsunit : IsUnit s := by
    rcases hes with ⟨he, hs⟩ | ⟨he, hs⟩ | ⟨he, hs⟩ | ⟨he, hs⟩
    · rw [hs]; exact isUnit_one
    · rw [hs]; exact isUnit_one.neg
    · apply isUnit_of_mul_isUnit_right (x := (2 : ZMod L))
      rw [two_mul, hs]; exact isUnit_one
    · apply isUnit_of_mul_isUnit_right (x := (2 : ZMod L))
      rw [two_mul, hs]; exact isUnit_one.neg
  have hp := unit_progression L hodd B hc e s hsunit hf hg
  obtain ⟨i, hi, hie⟩ := hp.2 0 h0
  rcases hes with ⟨he, hs⟩ | ⟨he, hs⟩ | ⟨he, hs⟩ | ⟨he, hs⟩
  · rw [he, hs, mul_one] at hie
    have hcast : ((i + 2 : ℕ) : ZMod L) = (0 : ℕ) := by
      push_cast
      linear_combination hie
    have hh := H2Proof.cast_injective_below L (by omega) (by omega) hcast
    omega
  · rw [he, hs, mul_neg_one] at hie
    have hcast : (i : ZMod L) = (3 : ℕ) := by linear_combination -hie
    have hival := H2Proof.cast_injective_below L (by omega) (by omega) hcast
    have hh := hp.1 2 (by omega)
    rw [he, hs] at hh
    norm_num at hh
    exact h1 hh
  · rw [he] at hie
    have hcast : ((i + 4 : ℕ) : ZMod L) = 0 := by
      push_cast
      linear_combination 2 * hie - (i : ZMod L) * hs
    have hv : (i + 4) % L = 0 := by
      have hh := congrArg 𝓚 hcast
      simpa only [𝓋, 𝓗] using hh
    have hival := H2Proof.small_mod L (i + 4) 0 (by omega) (by omega) hv
    have hL7 : L = 7 := by omega
    have hseven : (7 : ZMod L) = 0 := by
      have hh : ((L : ℕ) : ZMod L) = 0 := 𝓌                 L
      norm_num only [hL7, 𝓍] at hh
      exact hh
    have htwice : (e + e - s) + (e + e - s) = 0 := by
      rw [he]
      linear_combination -hs + hseven
    have hz := odd_double_cancel L hodd (e + e - s) 0 (by simpa using htwice)
    apply hzero
    simpa only [hz] using hg
  · rw [he] at hie
    have hcast : (i : ZMod L) = (6 : ℕ) := by
      linear_combination (i : ZMod L) * hs - 2 * hie
    have hival := H2Proof.cast_injective_below L (by omega) (by omega) hcast
    have hh := hp.1 4 (by omega)
    have harg : e + (4 : ZMod L) * s = 1 := by
      apply odd_double_cancel L hodd
      rw [he]
      linear_combination 4 * hs
    norm_num only [𝓍] at hh
    rw [harg] at hh
    exact h1 hh

end H3Proof

namespace H3Proof

open OMA.S_arxiv_2608_04760
open OMA.R_arxiv_2608_04760_R2 (add_mem_restrictedSumset)

def odd_boundary_equality (C : Finset ℕ) (L : ℕ) [NeZero L]
    (hk : 3 ≤ C.card) (h0 : 0 ∈ C) (hL : L ∈ C) (hbound : ∀ x ∈ C, x ≤ L)
    (hdiam : L + 3 = 2 * C.card) (heq : (restrictedSumset C).card = 3 * C.card - 7) :
    let B := (C.erase L).image (fun x : ℕ => (x : ZMod L))
    B.card = L / 2 + 1 ∧
    (∀ w, w < L → w ∉ C → w ∈ restrictedSumset C → L + w ∈ restrictedSumset C → False) ∧
    (∃ a b : ZMod L, a ≠ b ∧
      (∀ x ∈ B, ∀ y ∈ B, x + y = a + a → x = y) ∧
      (∀ x ∈ B, ∀ y ∈ B, x + y = b + b → x = y)) ∧
    ¬(∀ x ∈ B, ∀ y ∈ B, x + y = 0 → x = y) := by
  classical
  let R := restrictedSumset C
  let W := (𝒣 (L + 1) \ C).filter (fun w => w ∉ R ∧ L + w ∉ R)
  let D := (𝒣 (L + 1) \ C).filter (fun w => w ∈ R ∧ L + w ∈ R)
  let B := (C.erase L).image (fun x : ℕ => (x : ZMod L))
  have hLp : 0 < L := by omega
  have hc := H2Proof.gap_count C L hLp h0 hL hbound
  change R.card + W.card + 2 = L + C.card + D.card at hc
  have hw := H2Proof.gap_bound C L hLp hL hbound (by omega)
  change W.card ≤ 2 at hw
  change R.card = 3 * C.card - 7 at heq
  have hWc : W.card = 2 := by omega
  have hDc : D.card = 0 := by omega
  have hBc : B.card = L / 2 + 1 := by
    rw [H2Proof.cyclic_image_card C L hL hbound]
    omega
  have hW (w : ℕ) (hw : w ∈ W) : 0 < w ∧ w < L ∧ w ∉ R ∧ L + w ∉ R := by
    obtain ⟨hwH, hwR, hwLR⟩ := 𝒠.mp hw
    obtain ⟨hwI, hwC⟩ := 𝒤.mp hwH
    have hi := 𝒡.mp hwI
    have hw0 : w ≠ 0 := fun he => hwC (he ▸ h0)
    have hwL : w ≠ L := fun he => hwC (he ▸ hL)
    exact ⟨by omega, by omega, hwR, hwLR⟩
  obtain ⟨w, hwW, z, hzW, hwz⟩ := 𝓠.mp                  (by omega : 1 < W.card)
  have hwi := hW w hwW
  have hzi := hW z hzW
  have hwMiss := H2Proof.nat_cyclic_missing C L w hbound hwi.2.1 hwi.2.2.1 hwi.2.2.2
  have hzMiss := H2Proof.nat_cyclic_missing C L z hbound hzi.2.1 hzi.2.2.1 hzi.2.2.2
  have hwzCast : (w : ZMod L) ≠ (z : ZMod L) := fun he =>
    hwz (H2Proof.cast_injective_below L hwi.2.1 hzi.2.1 he)
  have hw0Cast : (w : ZMod L) ≠ 0 := by
    intro he
    have hh := H2Proof.cast_injective_below L hwi.2.1 hLp (show (w : ZMod L) = (0 : ℕ) by simpa using he)
    omega
  have hz0Cast : (z : ZMod L) ≠ 0 := by
    intro he
    have hh := H2Proof.cast_injective_below L hzi.2.1 hLp (show (z : ZMod L) = (0 : ℕ) by simpa using he)
    omega
  refine ⟨hBc, ?_, ?_, ?_⟩
  · intro v hv hvC hvR hvLR
    have hpos : 0 < D.card := 𝒶.mpr ⟨v, 𝒠.mpr
      ⟨𝒤.mpr ⟨𝒡.mpr (by omega), hvC⟩, hvR, hvLR⟩⟩
    omega
  · obtain ⟨a, ha⟩ := (H2Proof.cyclic_reflection L B hBc (w : ZMod L) hwMiss).2
    obtain ⟨b, hb⟩ := (H2Proof.cyclic_reflection L B hBc (z : ZMod L) hzMiss).2
    refine ⟨a, b, ?_, ?_, ?_⟩
    · intro he
      exact hwzCast (ha.symm.trans ((congrArg (fun x => x + x) he).trans hb))
    · simpa only [ha] using hwMiss
    · simpa only [hb] using hzMiss
  · intro hzero
    have hh := H2Proof.cyclic_missing_bound L B ({(w : ZMod L), (z : ZMod L), 0}) hBc (by
      intro s hs
      simp only [𝒩, 𝒦] at hs
      rcases hs with rfl | rfl | rfl
      · exact hwMiss
      · exact hzMiss
      · exact hzero)
    have hcc : ({(w : ZMod L), (z : ZMod L), 0} : Finset (ZMod L)).card = 3 := by
      simp [hwzCast, hw0Cast, hz0Cast]
    omega

def missing_prefix_capacity (C : Finset ℕ) (t : ℕ) (hmiss : t ∉ restrictedSumset C) :
    2 * (C ∩ 𝒜 0 t).card ≤ t + 2 := by
  let E := C ∩ 𝒜 0 t
  let F := E.image (fun x => t - x)
  have hE (x : ℕ) (hx : x ∈ E) : x ∈ C ∧ x ≤ t := by
    obtain ⟨hxC, hxI⟩ := 𝒢.mp hx
    exact ⟨hxC, (𝒝.mp hxI).2⟩
  have hFc : F.card = E.card := by
    apply 𝒰
    intro x hx y hy he
    have hi := hE x hx
    have hj := hE y hy
    change t - x = t - y at he
    omega
  have hU : E ∪ F ⊆ 𝒜 0 t := by
    intro x hx
    rcases 𝒺.mp hx with hxE | hxF
    · exact (𝒢.mp hxE).2
    · obtain ⟨y, hy, rfl⟩ := 𝒞.mp hxF
      exact 𝒝.mpr (by omega)
  have hI : E ∩ F ⊆ {t / 2} := by
    intro x hx
    obtain ⟨hxE, hxF⟩ := 𝒢.mp hx
    obtain ⟨y, hy, he⟩ := 𝒞.mp hxF
    have hxi := hE x hxE
    have hyi := hE y hy
    have hxy : x = y := by
      by_contra hn
      have hh := add_mem_restrictedSumset hxi.1 hyi.1 hn
      have he' : x + y = t := by omega
      exact hmiss (he' ▸ hh)
    exact 𝒦.mpr (by omega)
  have hu := 𝒬 hU
  rw [𝓈] at hu
  have hi : (E ∩ F).card ≤ 1 := (𝒬 hI).trans (by simp)
  have hc := 𝒻 E F
  rw [hFc] at hc
  change 2 * E.card ≤ t + 2
  omega

def natCast_sub_modulus (L c : ℕ) (hc : c ≤ L) :
    ((L - c : ℕ) : ZMod L) = -(c : ZMod L) := by
  rw [Nat.cast_sub hc, 𝓌, zero_sub]

def small_cast_nonzero (L c : ℕ) [NeZero L] (hc : 0 < c) (hcl : c < L) :
    (c : ZMod L) ≠ 0 := by
  intro he
  have hd := (𝓐 c L).mp he
  have hh := 𝓼 hc hd
  omega

end H3Proof

namespace H3Proof

open OMA.S_arxiv_2608_04760
open OMA.R_arxiv_2608_04760_R2 (add_mem_restrictedSumset)

def terminal_local_contradiction (C : Finset ℕ) (L : ℕ) [NeZero L]
    (hk : 7 ≤ C.card) (h0 : 0 ∈ C) (hL : L ∈ C) (hbound : ∀ x ∈ C, x ≤ L)
    (hdiam : L + 3 = 2 * C.card) (heq : (restrictedSumset C).card = 3 * C.card - 7)
    (hgap : ∀ x ∈ C, x ≠ L → x ≠ L - 1 → x ≤ L - 4)
    (h1 : 1 ∈ C) (hm : L - 4 ∈ C) (htop : L - 1 ∈ C)
    (hmiss : L - 5 ∉ restrictedSumset C) (hmid : (L - 5) / 2 ∈ C) : False := by
  classical
  have hlarge : 11 ≤ L := by omega
  have hodd : L % 2 = 1 := by omega
  let B := (C.erase L).image (fun x : ℕ => (x : ZMod L))
  have hinfo := odd_boundary_equality C L (by omega) h0 hL hbound hdiam heq
  change B.card = _ ∧ _ at hinfo
  obtain ⟨a, b, hab, ha, hb⟩ := hinfo.2.2.1
  have hmem (x : ℕ) (hx : x < L) (hxC : x ∈ C) : (x : ZMod L) ∈ B :=
    (H2Proof.mem_cyclic_image C L x hbound hx).mpr hxC
  have hvalmem (z : ZMod L) (hz : z ∈ B) : z.val ∈ C :=
    (H2Proof.mem_cyclic_image C L z.val hbound (𝓑 z)).mp (by simpa only [𝒲] using hz)
  let x : ZMod L := ((L - 4 : ℕ) : ZMod L)
  let y : ZMod L := ((L - 1 : ℕ) : ZMod L)
  let m : ZMod L := (((L - 5) / 2 : ℕ) : ZMod L)
  have hx : x = -4 := by simpa only [𝓍] using natCast_sub_modulus L 4 (by omega)
  have hy : y = -1 := by simpa only [𝔢] using natCast_sub_modulus L 1 (by omega)
  have hw : ((L - 5 : ℕ) : ZMod L) = -5 := by
    simpa only [𝓍] using natCast_sub_modulus L 5 (by omega)
  have hxy : x + y = ((L - 5 : ℕ) : ZMod L) := by rw [hx, hy, hw]; ring
  have hmidEq : m + m = x + y := by
    rw [hxy]
    have he : (L - 5) / 2 + (L - 5) / 2 = L - 5 := by omega
    dsimp only [m]
    rw [← 𝓇, he]
  have hxne : x ≠ y := by
    intro he
    have hh := H2Proof.cast_injective_below L (by omega : L - 4 < L) (by omega : L - 1 < L) he
    omega
  have hthree : (y - x) + (y - x) + (y - x) ≠ 0 := by
    intro he
    have h9 := small_cast_nonzero L 9 (by decide) (by omega)
    apply h9
    norm_num only [𝓍]
    rw [hx, hy] at he
    linear_combination he
  have hf : ∀ z, z ∈ B → x + y - z ∈ B → z = x ∨ z = y ∨ z = m := by
    intro z hz hv
    let v := x + y - z
    have hzC := hvalmem z hz
    have hvC := hvalmem v hv
    have hzb := 𝓑 z
    have hvb := 𝓑 v
    by_cases hsame : z = v
    · right; right
      apply odd_double_cancel L hodd z m
      rw [hmidEq]
      dsimp [v] at hsame
      linear_combination hsame
    have hne : z.val ≠ v.val := fun he => hsame (𝓖 L he)
    have hsum : z + v = ((L - 5 : ℕ) : ZMod L) := by dsimp [v]; rw [← hxy]; abel
    have hmod : (z.val + v.val) % L = L - 5 := by
      have hh := congrArg 𝓚 hsum
      rwa [𝓽, 𝒸 (by omega)] at hh
    rcases H2Proof.small_mod L (z.val + v.val) (L - 5) (by omega) (by omega) hmod with hlo | hhi
    · have hh := add_mem_restrictedSumset hzC hvC hne
      exact False.elim (hmiss (hlo ▸ hh))
    · by_cases hzTop : z.val = L - 1
      · right; left
        change z = ((L - 1 : ℕ) : ZMod L)
        rw [← hzTop, 𝒲]
      · have hzSmall := hgap z.val hzC (by omega) hzTop
        have hvTop : v.val = L - 1 := by
          by_contra hn
          have hvSmall := hgap v.val hvC (by omega) hn
          omega
        have hzEq : z.val = L - 4 := by omega
        left
        change z = ((L - 4 : ℕ) : ZMod L)
        rw [← hzEq, 𝒲]
  obtain ⟨e, s, hes, heMiss, hsMiss⟩ := cyclic_three_fiber L hodd B hinfo.1 a b x y m hab hxne hthree ha hb
    (hmem (L - 4) (by omega) hm) (hmem (L - 1) (by omega) htop)
    (hmem ((L - 5) / 2) (by omega) hmid) hmidEq hf
  apply terminal_endpoint_obstruction L hlarge hodd B hinfo.1
    (by simpa using hmem 0 (by omega) h0) (by simpa using hmem 1 (by omega) h1) e s
  · rcases hes with ⟨he, hs⟩ | ⟨he, hs⟩
    · exact Or.inl ⟨he.trans hx, by rw [hs, hx, hy]; ring⟩
    · exact Or.inr ⟨he.trans hy, by rw [hs, hx, hy]; ring⟩
  · exact heMiss
  · exact hsMiss

end H3Proof

namespace H3Proof

open OMA.S_arxiv_2608_04760
open OMA.R_arxiv_2608_04760_R2 (add_mem_restrictedSumset)

set_option maxHeartbeats 2000000 in
def terminal_three_new (C : Finset ℕ) (L ell : ℕ) (hk : 7 ≤ C.card)
    (h0 : 0 ∈ C) (hL : L ∈ C) (htop : L - 1 ∈ C) (hbound : ∀ x ∈ C, x ≤ L)
    (hdiam : L + 3 = 2 * C.card) (heq : (restrictedSumset C).card = 3 * C.card - 7)
    (hgap : ∀ x ∈ C, x ≠ L → x ≠ L - 1 → x ≤ L - 4) (hell : L + 3 ≤ ell) :
    3 ≤ (C.image (fun x => ell + x) \ restrictedSumset C).card := by
  classical
  have hlarge : 11 ≤ L := by omega
  have : NeZero L := ⟨by omega⟩
  by_contra hbad
  let R := restrictedSumset C
  let U := C.image (fun x => ell + x)
  have hR (s : ℕ) (hs : s ∈ R) : s ≤ 2 * L - 1 :=
    (𝒝.mp (H2Proof.sumset_subset C L hbound hs)).2
  have hsub : ({ell + L, ell + (L - 1)} : Finset ℕ) ⊆ U \ R := by
    intro s hs
    simp only [𝒩, 𝒦] at hs
    rcases hs with rfl | rfl
    · exact 𝒤.mpr ⟨𝒞.mpr ⟨L, hL, rfl⟩, fun hh => by have := hR _ hh; omega⟩
    · exact 𝒤.mpr ⟨𝒞.mpr ⟨L - 1, htop, rfl⟩, fun hh => by have := hR _ hh; omega⟩
  have htwo : ({ell + L, ell + (L - 1)} : Finset ℕ).card = 2 := by
    rw [𝒳 (by simp only [𝒦]; omega), 𝒿]
  have hnew : U \ R = {ell + L, ell + (L - 1)} :=
    (𝒾 hsub (by change ¬3 ≤ (U \ R).card at hbad; omega)).symm
  let E := (C.erase L).erase (L - 1)
  have hEc : E.card = C.card - 2 := by
    dsimp [E]
    rw [𝒱 (𝒽.mpr ⟨by omega, htop⟩), 𝒱 hL]
    omega
  have hEi (x : ℕ) (hx : x ∈ E) : x ∈ C ∧ x ≠ L ∧ x ≠ L - 1 := by
    have hx' := 𝒧 hx
    exact ⟨𝒧 hx', 𝒯 hx', 𝒯 hx⟩
  have hne : E.Nonempty := 𝒶.mp (by omega)
  let m := E.max' hne
  have hmE : m ∈ E := E.max'_mem hne
  have hmi := hEi m hmE
  have hmL : m ≤ L - 4 := hgap m hmi.1 hmi.2.1 hmi.2.2
  have hm4 : 4 ≤ m := by
    have hsubE : E ⊆ 𝒣 (m + 1) := fun x hx => 𝒡.mpr (by have := E.le_max' x hx; omega)
    have hh := 𝒬 hsubE
    rw [𝓣] at hh
    omega
  let F := E.erase m
  have hFc : F.card = C.card - 3 := by rw [𝒱 hmE, hEc]; omega
  have hFne : F.Nonempty := 𝒶.mp               (by omega)
  let t := F.max' hFne
  have htF : t ∈ F := F.max'_mem hFne
  have htE : t ∈ E := 𝒧 htF
  have htm : t < m := by
    have hle := E.le_max' t htE
    have hne := 𝒯 htF
    omega
  have hclass (x : ℕ) (hx : x ∈ C) : x = L ∨ x = L - 1 ∨ x ≤ m := by
    by_cases hxL : x = L
    · exact Or.inl hxL
    by_cases hxT : x = L - 1
    · exact Or.inr (Or.inl hxT)
    exact Or.inr (Or.inr (E.le_max' x (𝒽.mpr ⟨hxT, 𝒽.mpr ⟨hxL, hx⟩⟩)))
  have hclass' (x : ℕ) (hx : x ∈ C) : x = L ∨ x = L - 1 ∨ x = m ∨ x ≤ t := by
    by_cases hxL : x = L
    · exact Or.inl hxL
    by_cases hxT : x = L - 1
    · exact Or.inr (Or.inl hxT)
    by_cases hxm : x = m
    · exact Or.inr (Or.inr (Or.inl hxm))
    exact Or.inr (Or.inr (Or.inr (F.le_max' x (𝒽.mpr
      ⟨hxm, 𝒽.mpr ⟨hxT, 𝒽.mpr ⟨hxL, hx⟩⟩⟩))))
  have htrans (x : ℕ) (hx : x ∈ E) : ell + x ∈ R := by
    by_contra hn
    have hxU : ell + x ∈ U \ R := 𝒤.mpr ⟨𝒞.mpr ⟨x, (hEi x hx).1, rfl⟩, hn⟩
    rw [hnew] at hxU
    simp only [𝒩, 𝒦] at hxU
    have hi := hEi x hx
    omega
  have hem : ell + m = 2 * L - 1 := by
    obtain ⟨x, hx, y, hy, hxy, he⟩ := mem_restricted.mp (htrans m hmE)
    have hxc := hclass x hx
    have hyc := hclass y hy
    omega
  have hmt : t + 3 ≤ m := by
    obtain ⟨x, hx, y, hy, hxy, he⟩ := mem_restricted.mp (htrans t htE)
    have hxc := hclass' x hx
    have hyc := hclass' y hy
    omega
  have hm1 : m - 1 ∉ C := by
    intro hh
    have hi := hclass' (m - 1) hh
    omega
  have hm2 : m - 2 ∉ C := by
    intro hh
    have hi := hclass' (m - 2) hh
    omega
  have hmissing : m - 1 ∉ R := by
    intro hh
    have hinfo := odd_boundary_equality C L (by omega) h0 hL hbound hdiam heq
    apply hinfo.2.1 (m - 1) (by omega) hm1 hh
    have hs := add_mem_restrictedSumset htop hmi.1 (by omega : L - 1 ≠ m)
    have he : L - 1 + m = L + (m - 1) := by omega
    exact he ▸ hs
  have hprefix : C ∩ 𝒜          0 (m - 1) = F := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxC, hxI⟩ := 𝒢.mp hx
      have hi := 𝒝.mp hxI
      exact 𝒽.mpr ⟨by omega, 𝒽.mpr
        ⟨by omega, 𝒽.mpr ⟨by omega, hxC⟩⟩⟩
    · intro hx
      have hxE := 𝒧 hx
      have hxi := hEi x hxE
      have hxm := E.le_max' x hxE
      have hne := 𝒯 hx
      exact 𝒢.mpr ⟨hxi.1, 𝒝.mpr (by omega)⟩
  have hcap := missing_prefix_capacity C (m - 1) hmissing
  rw [hprefix, hFc] at hcap
  have hmEq : m = L - 4 := by omega
  have hr := interval_reflection C 0 (m - 1) (by omega) hmissing (by
    rw [𝓨, hprefix, hFc, 𝓈]
    omega)
  simp only [𝓨] at hr
  have h1 : 1 ∈ C := by
    have hh := (hr.1 1 (by omega) (by omega)).1
    have he : m - 1 - 1 = m - 2 := by omega
    rw [he] at hh
    exact hh.resolve_right hm2
  have hmid : (m - 1) / 2 ∈ C :=
    ((hr.1 ((m - 1) / 2) (by omega) (by omega)).2.mpr (by omega)).1
  apply terminal_local_contradiction C L hk h0 hL hbound hdiam heq hgap h1
    (hmEq ▸ hmi.1) htop
  · have he : m - 1 = L - 5 := by omega
    rwa [← he]
  · have he : m - 1 = L - 5 := by omega
    rwa [← he]

end H3Proof

namespace H3Proof

open OMA.S_arxiv_2608_04760
open OMA.R_arxiv_2608_04760_R2 (add_mem_restrictedSumset)

def restricted_reflect (P : Finset ℕ) (L : ℕ) (hP : ∀ x ∈ P, x ≤ L) :
    restrictedSumset (P.image (fun x => L - x)) = (restrictedSumset P).image (fun s => 2 * L - s) := by
  ext s
  constructor
  · intro hs
    obtain ⟨x, hx, y, hy, hxy, he⟩ := mem_restricted.mp hs
    obtain ⟨a, ha, rfl⟩ := 𝒞.mp hx
    obtain ⟨b, hb, rfl⟩ := 𝒞.mp hy
    have haL := hP a ha
    have hbL := hP b hb
    exact 𝒞.mpr ⟨a + b, add_mem_restrictedSumset ha hb (by omega), by omega⟩
  · intro hs
    obtain ⟨u, hu, rfl⟩ := 𝒞.mp hs
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_restricted.mp hu
    have haL := hP a ha
    have hbL := hP b hb
    have hh := add_mem_restrictedSumset (𝒞.mpr ⟨a, ha, rfl⟩)
      (𝒞.mpr ⟨b, hb, rfl⟩) (by omega : L - a ≠ L - b)
    have he : L - a + (L - b) = 2 * L - (a + b) := by omega
    exact he ▸ hh

def reflected_membership (P : Finset ℕ) (L a : ℕ) (hP : ∀ x ∈ P, x ≤ L) (ha : a ≤ L) :
    a ∈ P.image (fun x => L - x) ↔ L - a ∈ P := by
  constructor
  · intro hx
    obtain ⟨x, hx, he⟩ := 𝒞.mp hx
    have hb := hP x hx
    have he' : L - a = x := by omega
    exact he'.symm ▸ hx
  · intro hx
    exact 𝒞.mpr ⟨L - a, hx, by omega⟩

def boundary_prefix (P : Finset ℕ) (L : ℕ) (hk : 4 ≤ P.card)
    (h0 : 0 ∈ P) (hL : L ∈ P) (hbound : ∀ x ∈ P, x ≤ L)
    (hdiam : L + 3 = 2 * P.card) (heq : (restrictedSumset P).card = 3 * P.card - 7)
    (h2 : L - 2 ∈ P) (h3 : L - 3 ∈ P) (h1 : L - 1 ∉ P) : L - 5 ∈ P := by
  classical
  have hL5 : 5 ≤ L := by omega
  by_cases hsmall : L = 5
  · simpa only [hsmall, Nat.sub_self] using h0
  have hlarge : 7 ≤ L := by omega
  have hodd : L % 2 = 1 := by omega
  have : NeZero L := ⟨by omega⟩
  let F := P.image (fun x => L - x)
  have hFc : F.card = P.card := by
    apply 𝒰
    intro x hx y hy he
    have hxL := hbound x hx
    have hyL := hbound y hy
    change L - x = L - y at he
    omega
  have hFbound : ∀ x ∈ F, x ≤ L := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := 𝒞.mp hx
    omega
  have hFmem (a : ℕ) (ha : a ≤ L) : a ∈ F ↔ L - a ∈ P := reflected_membership P L a hbound ha
  have hF0 : 0 ∈ F := (hFmem 0 (by omega)).mpr (by simpa using hL)
  have hFL : L ∈ F := (hFmem L (by omega)).mpr (by simpa using h0)
  have hF2 : 2 ∈ F := (hFmem 2 (by omega)).mpr h2
  have hF3 : 3 ∈ F := (hFmem 3 (by omega)).mpr h3
  have hF1 : 1 ∉ F := fun hh => h1 ((hFmem 1 (by omega)).mp hh)
  have hRcard : (restrictedSumset F).card = (restrictedSumset P).card := by
    rw [restricted_reflect P L hbound]
    apply 𝒰
    intro x hx y hy he
    have hxb := (𝒝.mp (H2Proof.sumset_subset P L hbound hx)).2
    have hyb := (𝒝.mp (H2Proof.sumset_subset P L hbound hy)).2
    change 2 * L - x = 2 * L - y at he
    omega
  have hinfo := odd_boundary_equality F L (by omega) hF0 hFL hFbound (by omega) (by omega)
  let B := (F.erase L).image (fun x : ℕ => (x : ZMod L))
  change B.card = _ ∧ _ at hinfo
  by_contra hn
  have hF5 : 5 ∉ F := fun hh => hn ((hFmem 5 (by omega)).mp hh)
  have h5S : 5 ∈ restrictedSumset F := by
    have hh := add_mem_restrictedSumset hF2 hF3 (by decide)
    exact hh
  have hL5S : L + 5 ∉ restrictedSumset F := fun hh => hinfo.2.1 5 (by omega) hF5 h5S hh
  have hmem (a : ℕ) (ha : a < L) (haF : a ∈ F) : (a : ZMod L) ∈ B :=
    (H2Proof.mem_cyclic_image F L a hFbound ha).mpr haF
  have hvalmem (z : ZMod L) (hz : z ∈ B) : z.val ∈ F :=
    (H2Proof.mem_cyclic_image F L z.val hFbound (𝓑 z)).mp (by simpa only [𝒲] using hz)
  have hB0 : (0 : ZMod L) ∈ B := by simpa using hmem 0 (by omega) hF0
  have hB2 : (2 : ZMod L) ∈ B := by simpa only [𝓍] using hmem 2 (by omega) hF2
  have hB3 : (3 : ZMod L) ∈ B := by simpa only [𝓍] using hmem 3 (by omega) hF3
  have hB1 : (1 : ZMod L) ∉ B := by
    intro hh
    have hv := hvalmem 1 hh
    have hval : (1 : ZMod L).val = 1 := by
      have hh := 𝒸 (show 1 < L by omega)
      simpa only [𝔢] using hh
    rw [hval] at hv
    exact hF1 hv
  let m : ZMod L := (((L + 5) / 2 : ℕ) : ZMod L)
  have hmid : m + m = (2 : ZMod L) + 3 := by
    have he : (L + 5) / 2 + (L + 5) / 2 = L + 5 := by omega
    have hh := congrArg (fun k : ℕ => (k : ZMod L)) he
    push_cast at hh
    rw [𝓌] at hh
    change m + m = 2 + 3
    linear_combination hh
  have h23 : (2 : ZMod L) ≠ 3 := by
    intro he
    have hh := H2Proof.cast_injective_below L (by omega : 2 < L) (by omega : 3 < L)
      (show ((2 : ℕ) : ZMod L) = ((3 : ℕ) : ZMod L) by simpa only [𝓍] using he)
    omega
  have hthree : ((3 : ZMod L) - 2) + (3 - 2) + (3 - 2) ≠ 0 := by
    intro he
    apply small_cast_nonzero L 3 (by decide) (by omega)
    norm_num only [𝓍]
    linear_combination he
  have hf : ∀ z, z ∈ B → (2 : ZMod L) + 3 - z ∈ B → z = 2 ∨ z = 3 ∨ z = m := by
    intro z hz hv
    let v := (2 : ZMod L) + 3 - z
    have hzF := hvalmem z hz
    have hvF := hvalmem v hv
    have hzb := 𝓑 z
    have hvb := 𝓑 v
    by_cases he : z = v
    · right; right
      apply odd_double_cancel L hodd z m
      rw [hmid]
      dsimp [v] at he
      linear_combination he
    have hne : z.val ≠ v.val := fun hh => he (𝓖 L hh)
    have hmod : (z.val + v.val) % L = 5 := by
      have hsum : z + v = ((5 : ℕ) : ZMod L) := by dsimp [v]; norm_num
      have hh := congrArg 𝓚 hsum
      rwa [𝓽, 𝒸 (by omega)] at hh
    rcases H2Proof.small_mod L (z.val + v.val) 5 (by omega) (by omega) hmod with hlo | hhi
    · have hz1 : z.val ≠ 1 := fun he => hF1 (he ▸ hzF)
      have hv1 : v.val ≠ 1 := fun he => hF1 (he ▸ hvF)
      have hz5 : z.val ≠ 5 := fun he => hF5 (he ▸ hzF)
      have hv5 : v.val ≠ 5 := fun he => hF5 (he ▸ hvF)
      have hcases : z.val = 2 ∨ z.val = 3 := by omega
      rcases hcases with he | he
      · left
        have hh := 𝒲 z
        simpa only [he, 𝓍] using hh.symm
      · right; left
        have hh := 𝒲 z
        simpa only [he, 𝓍] using hh.symm
    · have hh := add_mem_restrictedSumset hzF hvF hne
      have he' : z.val + v.val = L + 5 := by omega
      exact False.elim (hL5S (he' ▸ hh))
  obtain ⟨a, b, hab, ha, hb⟩ := hinfo.2.2.1
  by_cases hmB : m ∈ B
  · obtain ⟨e, s, hes, heMiss, hsMiss⟩ := cyclic_three_fiber L hodd B hinfo.1 a b 2 3 m hab h23 hthree ha hb hB2 hB3 hmB hmid hf
    apply boundary_endpoint_obstruction L hlarge hodd B hinfo.1 hB0 hB1 hinfo.2.2.2 e s
    · rcases hes with ⟨he, hs⟩ | ⟨he, hs⟩
      · exact Or.inr (Or.inr (Or.inl ⟨he, by linear_combination hs⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨he, by linear_combination hs⟩))
    · exact heMiss
    · exact hsMiss
  · obtain ⟨e, s, hes, heMiss, hsMiss⟩ := cyclic_two_fiber L hodd B hinfo.1 a b 2 3 hab h23 ha hb hB2 hB3 (by
      intro z hz hz'
      rcases hf z hz hz' with he | he | he
      · exact Or.inl he
      · exact Or.inr he
      · exact False.elim (hmB (he ▸ hz)))
    apply boundary_endpoint_obstruction L hlarge hodd B hinfo.1 hB0 hB1 hinfo.2.2.2 e s
    · rcases hes with ⟨he, hs⟩ | ⟨he, hs⟩
      · exact Or.inl ⟨he, by linear_combination hs⟩
      · exact Or.inr (Or.inl ⟨he, by linear_combination hs⟩)
    · exact heMiss
    · exact hsMiss

end H3Proof



namespace H3Proof

open OMA.S_arxiv_2608_04760

def spacing_trace (Q E T : Finset ℕ) (k : ℕ) (R : Finset ℕ → Prop)
    (hT : T ⊆ Q) (hE : E.card ≤ k)
    (hs : ∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x + 3 ≤ y)
    (htest : ∀ F ∈ T.powerset, F.card ≤ k →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) → F.card = k ∧ R F) : R E := by
  classical
  let F := E ∩ T
  have hsub : F ⊆ E := 𝓮
  have hcard : F.card ≤ k := (𝒬 hsub).trans hE
  have hf := htest F (𝒨.mpr 𝓀) hcard (by
    intro x hx y hy hxy
    have hmem (z : ℕ) (hz : z ∈ T \ F) : z ∈ Q \ E := by
      obtain ⟨hzT, hzF⟩ := 𝒤.mp hz
      exact 𝒤.mpr ⟨hT hzT, fun hzE => hzF (𝒢.mpr ⟨hzE, hzT⟩)⟩
    exact hs x (hmem x hx) y (hmem y hy) hxy)
  have heq : F = E := 𝒾 hsub (by omega)
  exact heq ▸ hf.2


def prefixList (b : ℕ) (y : List ℕ) : List ℕ :=
  [0, 1, b / 2] ++ y ++
    ((𝓶 2 (b / 2 - 2)).filter (fun x => !y.contains x)).map (fun x => b - x)

def sumContains (p : List ℕ) (z : ℕ) : Bool :=
  p.any (fun x => p.any (fun y => decide (x ≠ y ∧ x + y = z)))

def prefixValid (b h : ℕ) (p : List ℕ) : Bool :=
  (𝔴 (b + 1)).all (fun t =>
    decide (t + 2 ≤ 2 * (p.dedup.filter (fun x => decide (x ≤ t))).length)) &&
  (if h = 2 then p.contains 2 else
    p.contains 2 || (p.contains 3 && !p.contains 4 && p.contains 5)) &&
  decide (((𝓶 1 b).filter (fun z => !sumContains p z)).length = h - 1)

def prefixList_finset (b : ℕ) (hb : 4 ≤ b) (y : List ℕ) :
    (prefixList b y).toFinset = {0, 1, b / 2} ∪ y.toFinset ∪
      ((𝒜 2 (b / 2 - 1) \ y.toFinset).image (fun x => b - x)) := by
  have hr : (𝓶 2 (b / 2 - 2)).toFinset = 𝒜 2 (b / 2 - 1) := by
    ext x
    simp only [𝓒, 𝔕, 𝒝]
    omega
  have hm (x : ℕ) : x ∈ 𝓶 2 (b / 2 - 2) ↔ x ∈ 𝒜 2 (b / 2 - 1) := by
    rw [← hr, 𝓒]
  ext x
  simp [prefixList, hm]

def sumContains_iff (p : List ℕ) (z : ℕ) :
    sumContains p z = true ↔ z ∈ restrictedSumset p.toFinset := by
  simp [sumContains, restrictedSumset, 𝔀, 𝒞, 𝒠, 𝓺]
  aesop

def prefixValid_iff (b h : ℕ) (p : List ℕ) :
    prefixValid b h p = true ↔
      (∀ t ∈ 𝒣 (b + 1), t + 2 ≤ 2 * (p.toFinset ∩ 𝒜 0 t).card) ∧
      (if h = 2 then 2 ∈ p.toFinset else
        2 ∈ p.toFinset ∨ (3 ∈ p.toFinset ∧ 4 ∉ p.toFinset ∧ 5 ∈ p.toFinset)) ∧
      (𝒜 1 b \ restrictedSumset p.toFinset).card = h - 1 := by
  have hcount (t : ℕ) : (p.dedup.filter (fun x => decide (x ≤ t))).length =
      (p.toFinset ∩ 𝒜 0 t).card := by
    rw [← 𝔃 ((𝔶 p).filter _)]
    congr 1
    ext x
    simp
  have hholes : ((𝓶 1 b).filter (fun z => !sumContains p z)).length =
      (𝒜 1 b \ restrictedSumset p.toFinset).card := by
    rw [← 𝔃 ((𝔵 (s := 1) (n := b)).filter _)]
    congr 1
    ext x
    have hn : sumContains p x = false ↔ x ∉ restrictedSumset p.toFinset := by
      rw [← sumContains_iff]
      cases sumContains p x <;> simp
    simp [𝔕, hn]
    omega
  simp only [prefixValid, 𝓰, 𝓪, 𝔷,
    decide_eq_true_eq, hcount, hholes, 𝒡]
  by_cases hh : h = 2 <;> simp [hh, and_assoc]

def prefix_cover_from_list (b h : ℕ) (hb : 4 ≤ b)
    (base domain : List ℕ) (allowed : List (List ℕ))
    (hc : domain.sublists.all (fun y =>
      !prefixValid b h (prefixList b (base ++ y)) ||
        allowed.any (fun a => decide (base ++ y = a))) = true)
    (Z : Finset ℕ) (hZ : Z ⊆ domain.toFinset)
    (hv : let Y := base.toFinset ∪ Z
      let P := ({0, 1, b / 2} : Finset ℕ) ∪ Y ∪
        ((𝒜 2 (b / 2 - 1) \ Y).image (fun x => b - x))
      (∀ t ∈ 𝒣 (b + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
        (if h = 2 then 2 ∈ P else 2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧
        (𝒜 1 b \ restrictedSumset P).card = h - 1) :
    base.toFinset ∪ Z ∈ allowed.map 𝒷 := by
  classical
  let y := domain.filter (fun x => decide (x ∈ Z))
  have hy : y ∈ domain.sublists := 𝔔.mpr 𝔍
  have he : y.toFinset = Z := by
    ext x
    simp only [y, 𝓒, 𝔜, decide_eq_true_eq]
    exact ⟨fun hx => hx.2, fun hx => ⟨𝓒.mp (hZ hx), hx⟩⟩
  have hp : (prefixList b (base ++ y)).toFinset =
      {0, 1, b / 2} ∪ (base.toFinset ∪ Z) ∪
      ((𝒜 2 (b / 2 - 1) \ (base.toFinset ∪ Z)).image (fun x => b - x)) := by
    rw [prefixList_finset b hb, 𝔋, he]
  have hvb : prefixValid b h (prefixList b (base ++ y)) = true := by
    rw [prefixValid_iff, hp]
    exact hv
  have hc' := 𝓪.mp hc y hy
  simp only [hvb, 𝔹, 𝔾, 𝔀, decide_eq_true_eq] at hc'
  obtain ⟨a, ha, heq⟩ := hc'
  apply 𝔞.mpr
  refine ⟨a, ha, ?_⟩
  rw [← heq, 𝔋, he]

def traceValid (b delta k : ℕ) (p t : List ℕ) (allowed : List (List ℕ)) : Bool :=
  t.all (fun x => decide (1 ≤ x ∧ x ≤ b) &&
    !(p.any (fun y => decide (delta + y = x)))) &&
  t.sublists.all (fun f =>
    if decide (f.dedup.length ≤ k) &&
      (t.filter (fun x => !f.contains x)).all (fun x =>
        (t.filter (fun x => !f.contains x)).all (fun y => decide (x < y → x + 3 ≤ y)))
    then decide (f.dedup.length = k) && allowed.any (fun a => decide (f = a))
    else true)

def trace_from_list (b delta k : ℕ) (p t : List ℕ) (allowed : List (List ℕ))
    (hc : traceValid b delta k p t allowed = true) :
    t.toFinset ⊆ 𝒜 1 b \ p.toFinset.image (fun x => delta + x) ∧
    ∀ F ∈ t.toFinset.powerset, F.card ≤ k →
      (∀ x ∈ t.toFinset \ F, ∀ y ∈ t.toFinset \ F, x < y → x + 3 ≤ y) →
      F.card = k ∧ F ∈ allowed.map 𝒷 := by
  classical
  simp only [traceValid, 𝓰] at hc
  obtain ⟨hcT, hcF⟩ := hc
  constructor
  · intro x hx
    have hh := 𝓪.mp hcT x (𝓒.mp hx)
    simpa only [𝓰, decide_eq_true_eq, 𝔺, 𝔸, decide_eq_false_iff_not, 𝒤, 𝒝, 𝒞, 𝓒, not_exists,
      not_and] using hh
  · intro F hF hcard hspace
    let f := t.filter (fun x => decide (x ∈ F))
    have hf : f ∈ t.sublists := 𝔔.mpr 𝔍
    have he : f.toFinset = F := by
      ext x
      simp only [f, 𝓒, 𝔜, decide_eq_true_eq]
      exact ⟨fun hx => hx.2, fun hx =>
        ⟨𝓒.mp (𝒨.mp hF hx), hx⟩⟩
    have hrem (x : ℕ) : x ∈ t.filter (fun x => !f.contains x) ↔ x ∈ t.toFinset \ F := by
      rw [← he]
      simp
    have hsmall : decide (f.dedup.length ≤ k) = true := by
      simpa only [decide_eq_true_eq, ← 𝔏, he] using hcard
    have hsp : (t.filter (fun x => !f.contains x)).all (fun x =>
        (t.filter (fun x => !f.contains x)).all (fun y => decide (x < y → x + 3 ≤ y))) = true := by
      simpa only [𝓪, hrem, decide_eq_true_eq] using hspace
    have hh := 𝓪.mp hcF f hf
    simp only [hsmall, hsp, true_and, ↓reduceIte, 𝓰,
      decide_eq_true_eq, 𝔀] at hh
    constructor
    · simpa only [← 𝔏, he] using hh.1
    · obtain ⟨a, ha, hfa⟩ := hh.2
      exact 𝔞.mpr ⟨a, ha, by rw [← hfa, he]⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def equality_prefix_cover_2_4 :
    ∀ Y ∈ (𝒜 2 (4 / 2 - 1)).powerset,
    let P := ({0, 1, 4 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (4 / 2 - 1) \ Y).image (fun x => 4 - x))
    (∀ t ∈ 𝒣 (4 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      2 ∈ P ∧ (𝒜 1 4 \ restrictedSumset P).card = 1 →
      Y = ∅ := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([] : List ℕ).sublists.all (fun y =>
      !prefixValid 4 2 (prefixList 4 ([] ++ y)) ||
        ([[]] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([] : List ℕ).toFinset = 𝒜 2 1 := by decide
  have hz : Y ⊆ ([] : List ℕ).toFinset := by
    rw [hd]
    exact 𝒨.mp hY
  have hh := prefix_cover_from_list 4 2 (by omega) [] [] [[]]
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_2_4_0 :
    ∀ delta ∈ 𝒜 2 (4 + 1),
    let P := ({0, 1, 2} : Finset ℕ)
    let T := (if delta = 2 then ∅ else {1, 2} : Finset ℕ)
    T ⊆ 𝒜 1 4 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 0 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 0 ∧ (delta = 2 ∧ ((P = {0, 1, 2} ∧ F = ∅))) := by
  intro delta hd
  dsimp only
  have hc : traceValid 4 delta 0 [0, 1, 2] (if delta = 2 then [] else [1, 2])
      (if delta = 2 then [[]] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 4 delta 0 [0, 1, 2] (if delta = 2 then [] else [1, 2])
    (if delta = 2 then [[]] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  split_ifs at hallowed with hd2
  · subst delta
    simp only [𝓜, 𝓧, 𝓛, 𝓔, 𝒪, 𝒭, or_false] at hallowed
    rcases hallowed with rfl <;> decide
  · simp at hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def equality_certificate_2_4 :
    ∀ Y ∈ (𝒜 2 (4 / 2 - 1)).powerset,
    let P := ({0, 1, 4 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (4 / 2 - 1) \ Y).image (fun x => 4 - x))
    if (∀ t ∈ 𝒣 (4 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      2 ∈ P ∧ (𝒜 1 4 \ restrictedSumset P).card = 1 then
    ∀ delta ∈ 𝒜 2 (4 + 1),
    let Q := 𝒜 1 4 \ P.image (fun x => delta + x)
    ∀ e ∈ 𝒣 1, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x + 3 ≤ y) →
      delta = 2 ∧ ((P = {0, 1, 2} ∧ E = ∅))
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := equality_prefix_cover_2_4 Y hY hvalid
  rcases hcover with rfl
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 4 / 2} : Finset ℕ) ∪ ∅ ∪
        ((𝒜 2 (4 / 2 - 1) \ ∅).image (fun x => 4 - x)) = {0, 1, 2} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 0 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_2_4_0 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 0 _ ht.1 hEc hs ht.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def equality_prefix_cover_2_6 :
    ∀ Y ∈ (𝒜 2 (6 / 2 - 1)).powerset,
    let P := ({0, 1, 6 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (6 / 2 - 1) \ Y).image (fun x => 6 - x))
    (∀ t ∈ 𝒣 (6 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      2 ∈ P ∧ (𝒜 1 6 \ restrictedSumset P).card = 1 →
      Y = {2} := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([2] : List ℕ).sublists.all (fun y =>
      !prefixValid 6 2 (prefixList 6 ([] ++ y)) ||
        ([[2]] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2] : List ℕ).toFinset = 𝒜 2 2 := by decide
  have hz : Y ⊆ ([2] : List ℕ).toFinset := by
    rw [hd]
    exact 𝒨.mp hY
  have hh := prefix_cover_from_list 6 2 (by omega) [] [2] [[2]]
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_2_6_0 :
    ∀ delta ∈ 𝒜 2 (6 + 1),
    let P := ({0, 1, 2, 3} : Finset ℕ)
    let T := (if delta = 2 then ∅ else {1, 2} : Finset ℕ)
    T ⊆ 𝒜 1 6 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 0 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 0 ∧ (delta = 2 ∧ ((P = {0, 1, 2, 3} ∧ F = ∅))) := by
  intro delta hd
  dsimp only
  have hc : traceValid 6 delta 0 [0, 1, 2, 3] (if delta = 2 then [] else [1, 2])
      (if delta = 2 then [[]] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 6 delta 0 [0, 1, 2, 3] (if delta = 2 then [] else [1, 2])
    (if delta = 2 then [[]] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  split_ifs at hallowed with hd2
  · subst delta
    simp only [𝓜, 𝓧, 𝓛, 𝓔, 𝒪, 𝒭, or_false] at hallowed
    rcases hallowed with rfl <;> decide
  · simp at hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def equality_certificate_2_6 :
    ∀ Y ∈ (𝒜 2 (6 / 2 - 1)).powerset,
    let P := ({0, 1, 6 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (6 / 2 - 1) \ Y).image (fun x => 6 - x))
    if (∀ t ∈ 𝒣 (6 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      2 ∈ P ∧ (𝒜 1 6 \ restrictedSumset P).card = 1 then
    ∀ delta ∈ 𝒜 2 (6 + 1),
    let Q := 𝒜 1 6 \ P.image (fun x => delta + x)
    ∀ e ∈ 𝒣 1, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x + 3 ≤ y) →
      delta = 2 ∧ ((P = {0, 1, 2, 3} ∧ E = ∅))
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := equality_prefix_cover_2_6 Y hY hvalid
  rcases hcover with rfl
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 6 / 2} : Finset ℕ) ∪ {2} ∪
        ((𝒜 2 (6 / 2 - 1) \ {2}).image (fun x => 6 - x)) = {0, 1, 2, 3} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 0 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_2_6_0 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 0 _ ht.1 hEc hs ht.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def equality_prefix_cover_2_8 :
    ∀ Y ∈ (𝒜 2 (8 / 2 - 1)).powerset,
    let P := ({0, 1, 8 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (8 / 2 - 1) \ Y).image (fun x => 8 - x))
    (∀ t ∈ 𝒣 (8 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      2 ∈ P ∧ (𝒜 1 8 \ restrictedSumset P).card = 1 →
      Y = {2} ∨ Y = {2, 3} := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([2, 3] : List ℕ).sublists.all (fun y =>
      !prefixValid 8 2 (prefixList 8 ([] ++ y)) ||
        ([[2], [2, 3]] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2, 3] : List ℕ).toFinset = 𝒜 2 3 := by decide
  have hz : Y ⊆ ([2, 3] : List ℕ).toFinset := by
    rw [hd]
    exact 𝒨.mp hY
  have hh := prefix_cover_from_list 8 2 (by omega) [] [2, 3] [[2], [2, 3]]
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_2_8_0 :
    ∀ delta ∈ 𝒜 2 (8 + 1),
    let P := ({0, 1, 2, 4, 5} : Finset ℕ)
    let T := (if delta = 2 then ∅ else {1, 2} : Finset ℕ)
    T ⊆ 𝒜 1 8 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 0 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 0 ∧ (delta = 2 ∧ ((P = {0, 1, 2, 4, 5} ∧ F = ∅))) := by
  intro delta hd
  dsimp only
  have hc : traceValid 8 delta 0 [0, 1, 2, 4, 5] (if delta = 2 then [] else [1, 2])
      (if delta = 2 then [[]] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 8 delta 0 [0, 1, 2, 4, 5] (if delta = 2 then [] else [1, 2])
    (if delta = 2 then [[]] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  split_ifs at hallowed with hd2
  · subst delta
    simp only [𝓜, 𝓧, 𝓛, 𝓔, 𝒪, 𝒭, or_false] at hallowed
    rcases hallowed with rfl <;> decide
  · simp at hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_2_8_1 :
    ∀ delta ∈ 𝒜 2 (8 + 1),
    let P := ({0, 1, 2, 3, 4} : Finset ℕ)
    let T := (if delta = 2 then {7, 8} else {1, 2} : Finset ℕ)
    T ⊆ 𝒜 1 8 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 0 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 0 ∧ (delta = 2 ∧ ((P = {0, 1, 2, 4, 5} ∧ F = ∅))) := by
  intro delta hd
  dsimp only
  have hc : traceValid 8 delta 0 [0, 1, 2, 3, 4] (if delta = 2 then [7, 8] else [1, 2])
      (if delta = 2 then [] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 8 delta 0 [0, 1, 2, 3, 4] (if delta = 2 then [7, 8] else [1, 2])
    (if delta = 2 then [] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def equality_certificate_2_8 :
    ∀ Y ∈ (𝒜 2 (8 / 2 - 1)).powerset,
    let P := ({0, 1, 8 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (8 / 2 - 1) \ Y).image (fun x => 8 - x))
    if (∀ t ∈ 𝒣 (8 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      2 ∈ P ∧ (𝒜 1 8 \ restrictedSumset P).card = 1 then
    ∀ delta ∈ 𝒜 2 (8 + 1),
    let Q := 𝒜 1 8 \ P.image (fun x => delta + x)
    ∀ e ∈ 𝒣 1, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x + 3 ≤ y) →
      delta = 2 ∧ ((P = {0, 1, 2, 4, 5} ∧ E = ∅))
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := equality_prefix_cover_2_8 Y hY hvalid
  rcases hcover with rfl | rfl
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 8 / 2} : Finset ℕ) ∪ {2} ∪
        ((𝒜 2 (8 / 2 - 1) \ {2}).image (fun x => 8 - x)) = {0, 1, 2, 4, 5} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 0 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_2_8_0 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 0 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 8 / 2} : Finset ℕ) ∪ {2, 3} ∪
        ((𝒜 2 (8 / 2 - 1) \ {2, 3}).image (fun x => 8 - x)) = {0, 1, 2, 3, 4} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 0 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_2_8_1 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 0 _ ht.1 hEc hs ht.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def equality_prefix_cover_2_10 :
    ∀ Y ∈ (𝒜 2 (10 / 2 - 1)).powerset,
    let P := ({0, 1, 10 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (10 / 2 - 1) \ Y).image (fun x => 10 - x))
    (∀ t ∈ 𝒣 (10 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      2 ∈ P ∧ (𝒜 1 10 \ restrictedSumset P).card = 1 →
      Y = {2, 3} ∨ Y = {2, 4} ∨ Y = {2, 3, 4} := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([2, 3, 4] : List ℕ).sublists.all (fun y =>
      !prefixValid 10 2 (prefixList 10 ([] ++ y)) ||
        ([[2, 3], [2, 4], [2, 3, 4]] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2, 3, 4] : List ℕ).toFinset = 𝒜 2 4 := by decide
  have hz : Y ⊆ ([2, 3, 4] : List ℕ).toFinset := by
    rw [hd]
    exact 𝒨.mp hY
  have hh := prefix_cover_from_list 10 2 (by omega) [] [2, 3, 4] [[2, 3], [2, 4], [2, 3, 4]]
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_2_10_0 :
    ∀ delta ∈ 𝒜 2 (10 + 1),
    let P := ({0, 1, 2, 3, 5, 6} : Finset ℕ)
    let T := (if delta = 2 then {9, 10} else {1, 2} : Finset ℕ)
    T ⊆ 𝒜 1 10 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 0 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 0 ∧ (False) := by
  intro delta hd
  dsimp only
  have hc : traceValid 10 delta 0 [0, 1, 2, 3, 5, 6] (if delta = 2 then [9, 10] else [1, 2])
      (if delta = 2 then [] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 10 delta 0 [0, 1, 2, 3, 5, 6] (if delta = 2 then [9, 10] else [1, 2])
    (if delta = 2 then [] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_2_10_1 :
    ∀ delta ∈ 𝒜 2 (10 + 1),
    let P := ({0, 1, 2, 4, 5, 7} : Finset ℕ)
    let T := (if delta = 2 then {8, 10} else {1, 2} : Finset ℕ)
    T ⊆ 𝒜 1 10 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 0 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 0 ∧ (False) := by
  intro delta hd
  dsimp only
  have hc : traceValid 10 delta 0 [0, 1, 2, 4, 5, 7] (if delta = 2 then [8, 10] else [1, 2])
      (if delta = 2 then [] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 10 delta 0 [0, 1, 2, 4, 5, 7] (if delta = 2 then [8, 10] else [1, 2])
    (if delta = 2 then [] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_2_10_2 :
    ∀ delta ∈ 𝒜 2 (10 + 1),
    let P := ({0, 1, 2, 3, 4, 5} : Finset ℕ)
    let T := (if delta = 2 then {8, 9} else {1, 2} : Finset ℕ)
    T ⊆ 𝒜 1 10 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 0 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 0 ∧ (False) := by
  intro delta hd
  dsimp only
  have hc : traceValid 10 delta 0 [0, 1, 2, 3, 4, 5] (if delta = 2 then [8, 9] else [1, 2])
      (if delta = 2 then [] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 10 delta 0 [0, 1, 2, 3, 4, 5] (if delta = 2 then [8, 9] else [1, 2])
    (if delta = 2 then [] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def equality_certificate_2_10 :
    ∀ Y ∈ (𝒜 2 (10 / 2 - 1)).powerset,
    let P := ({0, 1, 10 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (10 / 2 - 1) \ Y).image (fun x => 10 - x))
    if (∀ t ∈ 𝒣 (10 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      2 ∈ P ∧ (𝒜 1 10 \ restrictedSumset P).card = 1 then
    ∀ delta ∈ 𝒜 2 (10 + 1),
    let Q := 𝒜 1 10 \ P.image (fun x => delta + x)
    ∀ e ∈ 𝒣 1, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x + 3 ≤ y) →
      False
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := equality_prefix_cover_2_10 Y hY hvalid
  rcases hcover with rfl | rfl | rfl
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 10 / 2} : Finset ℕ) ∪ {2, 3} ∪
        ((𝒜 2 (10 / 2 - 1) \ {2, 3}).image (fun x => 10 - x)) = {0, 1, 2, 3, 5, 6} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 0 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_2_10_0 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 0 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 10 / 2} : Finset ℕ) ∪ {2, 4} ∪
        ((𝒜 2 (10 / 2 - 1) \ {2, 4}).image (fun x => 10 - x)) = {0, 1, 2, 4, 5, 7} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 0 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_2_10_1 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 0 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 10 / 2} : Finset ℕ) ∪ {2, 3, 4} ∪
        ((𝒜 2 (10 / 2 - 1) \ {2, 3, 4}).image (fun x => 10 - x)) = {0, 1, 2, 3, 4, 5} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 0 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_2_10_2 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 0 _ ht.1 hEc hs ht.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def equality_prefix_cover_3_6 :
    ∀ Y ∈ (𝒜 2 (6 / 2 - 1)).powerset,
    let P := ({0, 1, 6 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (6 / 2 - 1) \ Y).image (fun x => 6 - x))
    (∀ t ∈ 𝒣 (6 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 6 \ restrictedSumset P).card = 2 →
      False := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([2] : List ℕ).sublists.all (fun y =>
      !prefixValid 6 3 (prefixList 6 ([] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2] : List ℕ).toFinset = 𝒜 2 2 := by decide
  have hz : Y ⊆ ([2] : List ℕ).toFinset := by
    rw [hd]
    exact 𝒨.mp hY
  have hh := prefix_cover_from_list 6 3 (by omega) [] [2] []
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def equality_certificate_3_6 :
    ∀ Y ∈ (𝒜 2 (6 / 2 - 1)).powerset,
    let P := ({0, 1, 6 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (6 / 2 - 1) \ Y).image (fun x => 6 - x))
    if (∀ t ∈ 𝒣 (6 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 6 \ restrictedSumset P).card = 2 then
    ∀ delta ∈ 𝒜 2 (6 + 1),
    let Q := 𝒜 1 6 \ P.image (fun x => delta + x)
    ∀ e ∈ 𝒣 2, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x + 3 ≤ y) →
      False
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := equality_prefix_cover_3_6 Y hY hvalid
  exact False.elim hcover

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def equality_prefix_cover_3_8 :
    ∀ Y ∈ (𝒜 2 (8 / 2 - 1)).powerset,
    let P := ({0, 1, 8 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (8 / 2 - 1) \ Y).image (fun x => 8 - x))
    (∀ t ∈ 𝒣 (8 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 8 \ restrictedSumset P).card = 2 →
      False := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([2, 3] : List ℕ).sublists.all (fun y =>
      !prefixValid 8 3 (prefixList 8 ([] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2, 3] : List ℕ).toFinset = 𝒜 2 3 := by decide
  have hz : Y ⊆ ([2, 3] : List ℕ).toFinset := by
    rw [hd]
    exact 𝒨.mp hY
  have hh := prefix_cover_from_list 8 3 (by omega) [] [2, 3] []
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def equality_certificate_3_8 :
    ∀ Y ∈ (𝒜 2 (8 / 2 - 1)).powerset,
    let P := ({0, 1, 8 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (8 / 2 - 1) \ Y).image (fun x => 8 - x))
    if (∀ t ∈ 𝒣 (8 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 8 \ restrictedSumset P).card = 2 then
    ∀ delta ∈ 𝒜 2 (8 + 1),
    let Q := 𝒜 1 8 \ P.image (fun x => delta + x)
    ∀ e ∈ 𝒣 2, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x + 3 ≤ y) →
      False
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := equality_prefix_cover_3_8 Y hY hvalid
  exact False.elim hcover

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def equality_prefix_cover_3_10 :
    ∀ Y ∈ (𝒜 2 (10 / 2 - 1)).powerset,
    let P := ({0, 1, 10 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (10 / 2 - 1) \ Y).image (fun x => 10 - x))
    (∀ t ∈ 𝒣 (10 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 10 \ restrictedSumset P).card = 2 →
      Y = {2} ∨ Y = {3} := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([2, 3, 4] : List ℕ).sublists.all (fun y =>
      !prefixValid 10 3 (prefixList 10 ([] ++ y)) ||
        ([[2], [3]] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2, 3, 4] : List ℕ).toFinset = 𝒜 2 4 := by decide
  have hz : Y ⊆ ([2, 3, 4] : List ℕ).toFinset := by
    rw [hd]
    exact 𝒨.mp hY
  have hh := prefix_cover_from_list 10 3 (by omega) [] [2, 3, 4] [[2], [3]]
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_3_10_0 :
    ∀ delta ∈ 𝒜 2 (10 + 1),
    let P := ({0, 1, 2, 5, 6, 7} : Finset ℕ)
    let T := (if delta = 2 then {5, 6} else if delta = 3 then {1, 2, 6, 7} else {1, 2, 3} : Finset ℕ)
    T ⊆ 𝒜 1 10 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 1 ∧ (delta = 2 ∧ ((P = {0, 1, 2, 5, 6, 7} ∧ F = {5}) ∨ (P = {0, 1, 2, 5, 6, 7} ∧ F = {6}) ∨ (P = {0, 1, 3, 5, 6, 8} ∧ F = {4}) ∨ (P = {0, 1, 3, 5, 6, 8} ∧ F = {6}))) := by
  intro delta hd
  dsimp only
  have hc : traceValid 10 delta 1 [0, 1, 2, 5, 6, 7] (if delta = 2 then [5, 6] else if delta = 3 then [1, 2, 6, 7] else [1, 2, 3])
      (if delta = 2 then [[5], [6]] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 10 delta 1 [0, 1, 2, 5, 6, 7] (if delta = 2 then [5, 6] else if delta = 3 then [1, 2, 6, 7] else [1, 2, 3])
    (if delta = 2 then [[5], [6]] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  split_ifs at hallowed with hd2
  · subst delta
    simp only [𝓜, 𝓧, 𝓛, 𝓔, 𝒪, 𝒭, or_false] at hallowed
    rcases hallowed with rfl | rfl <;> decide
  · simp at hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_3_10_1 :
    ∀ delta ∈ 𝒜 2 (10 + 1),
    let P := ({0, 1, 3, 5, 6, 8} : Finset ℕ)
    let T := (if delta = 2 then {4, 6} else if delta = 3 then {1, 2, 5, 7} else {1, 2, 3} : Finset ℕ)
    T ⊆ 𝒜 1 10 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 1 ∧ (delta = 2 ∧ ((P = {0, 1, 2, 5, 6, 7} ∧ F = {5}) ∨ (P = {0, 1, 2, 5, 6, 7} ∧ F = {6}) ∨ (P = {0, 1, 3, 5, 6, 8} ∧ F = {4}) ∨ (P = {0, 1, 3, 5, 6, 8} ∧ F = {6}))) := by
  intro delta hd
  dsimp only
  have hc : traceValid 10 delta 1 [0, 1, 3, 5, 6, 8] (if delta = 2 then [4, 6] else if delta = 3 then [1, 2, 5, 7] else [1, 2, 3])
      (if delta = 2 then [[4], [6]] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 10 delta 1 [0, 1, 3, 5, 6, 8] (if delta = 2 then [4, 6] else if delta = 3 then [1, 2, 5, 7] else [1, 2, 3])
    (if delta = 2 then [[4], [6]] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  split_ifs at hallowed with hd2
  · subst delta
    simp only [𝓜, 𝓧, 𝓛, 𝓔, 𝒪, 𝒭, or_false] at hallowed
    rcases hallowed with rfl | rfl <;> decide
  · simp at hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def equality_certificate_3_10 :
    ∀ Y ∈ (𝒜 2 (10 / 2 - 1)).powerset,
    let P := ({0, 1, 10 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (10 / 2 - 1) \ Y).image (fun x => 10 - x))
    if (∀ t ∈ 𝒣 (10 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 10 \ restrictedSumset P).card = 2 then
    ∀ delta ∈ 𝒜 2 (10 + 1),
    let Q := 𝒜 1 10 \ P.image (fun x => delta + x)
    ∀ e ∈ 𝒣 2, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x + 3 ≤ y) →
      delta = 2 ∧ ((P = {0, 1, 2, 5, 6, 7} ∧ E = {5}) ∨ (P = {0, 1, 2, 5, 6, 7} ∧ E = {6}) ∨ (P = {0, 1, 3, 5, 6, 8} ∧ E = {4}) ∨ (P = {0, 1, 3, 5, 6, 8} ∧ E = {6}))
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := equality_prefix_cover_3_10 Y hY hvalid
  rcases hcover with rfl | rfl
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 10 / 2} : Finset ℕ) ∪ {2} ∪
        ((𝒜 2 (10 / 2 - 1) \ {2}).image (fun x => 10 - x)) = {0, 1, 2, 5, 6, 7} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 1 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_3_10_0 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 10 / 2} : Finset ℕ) ∪ {3} ∪
        ((𝒜 2 (10 / 2 - 1) \ {3}).image (fun x => 10 - x)) = {0, 1, 3, 5, 6, 8} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 1 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_3_10_1 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def equality_prefix_cover_3_12 :
    ∀ Y ∈ (𝒜 2 (12 / 2 - 1)).powerset,
    let P := ({0, 1, 12 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (12 / 2 - 1) \ Y).image (fun x => 12 - x))
    (∀ t ∈ 𝒣 (12 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 12 \ restrictedSumset P).card = 2 →
      Y = {2, 5} ∨ Y = {3, 5} := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([2, 3, 4, 5] : List ℕ).sublists.all (fun y =>
      !prefixValid 12 3 (prefixList 12 ([] ++ y)) ||
        ([[2, 5], [3, 5]] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2, 3, 4, 5] : List ℕ).toFinset = 𝒜 2 5 := by decide
  have hz : Y ⊆ ([2, 3, 4, 5] : List ℕ).toFinset := by
    rw [hd]
    exact 𝒨.mp hY
  have hh := prefix_cover_from_list 12 3 (by omega) [] [2, 3, 4, 5] [[2, 5], [3, 5]]
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_3_12_0 :
    ∀ delta ∈ 𝒜 2 (12 + 1),
    let P := ({0, 1, 2, 5, 6, 8, 9} : Finset ℕ)
    let T := (if delta = 2 then {5, 6} else if delta = 3 then {1, 2, 6, 7} else {1, 2, 3} : Finset ℕ)
    T ⊆ 𝒜 1 12 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 1 ∧ (delta = 2 ∧ ((P = {0, 1, 2, 5, 6, 8, 9} ∧ F = {5}) ∨ (P = {0, 1, 2, 5, 6, 8, 9} ∧ F = {6}))) := by
  intro delta hd
  dsimp only
  have hc : traceValid 12 delta 1 [0, 1, 2, 5, 6, 8, 9] (if delta = 2 then [5, 6] else if delta = 3 then [1, 2, 6, 7] else [1, 2, 3])
      (if delta = 2 then [[5], [6]] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 12 delta 1 [0, 1, 2, 5, 6, 8, 9] (if delta = 2 then [5, 6] else if delta = 3 then [1, 2, 6, 7] else [1, 2, 3])
    (if delta = 2 then [[5], [6]] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  split_ifs at hallowed with hd2
  · subst delta
    simp only [𝓜, 𝓧, 𝓛, 𝓔, 𝒪, 𝒭, or_false] at hallowed
    rcases hallowed with rfl | rfl <;> decide
  · simp at hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_3_12_1 :
    ∀ delta ∈ 𝒜 2 (12 + 1),
    let P := ({0, 1, 3, 5, 6, 8, 10} : Finset ℕ)
    let T := (if delta = 2 then {4, 6, 9, 11} else if delta = 3 then {1, 2, 5, 7} else {1, 2, 3} : Finset ℕ)
    T ⊆ 𝒜 1 12 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 1 ∧ (delta = 2 ∧ ((P = {0, 1, 2, 5, 6, 8, 9} ∧ F = {5}) ∨ (P = {0, 1, 2, 5, 6, 8, 9} ∧ F = {6}))) := by
  intro delta hd
  dsimp only
  have hc : traceValid 12 delta 1 [0, 1, 3, 5, 6, 8, 10] (if delta = 2 then [4, 6, 9, 11] else if delta = 3 then [1, 2, 5, 7] else [1, 2, 3])
      (if delta = 2 then [] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 12 delta 1 [0, 1, 3, 5, 6, 8, 10] (if delta = 2 then [4, 6, 9, 11] else if delta = 3 then [1, 2, 5, 7] else [1, 2, 3])
    (if delta = 2 then [] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def equality_certificate_3_12 :
    ∀ Y ∈ (𝒜 2 (12 / 2 - 1)).powerset,
    let P := ({0, 1, 12 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (12 / 2 - 1) \ Y).image (fun x => 12 - x))
    if (∀ t ∈ 𝒣 (12 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 12 \ restrictedSumset P).card = 2 then
    ∀ delta ∈ 𝒜 2 (12 + 1),
    let Q := 𝒜 1 12 \ P.image (fun x => delta + x)
    ∀ e ∈ 𝒣 2, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x + 3 ≤ y) →
      delta = 2 ∧ ((P = {0, 1, 2, 5, 6, 8, 9} ∧ E = {5}) ∨ (P = {0, 1, 2, 5, 6, 8, 9} ∧ E = {6}))
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := equality_prefix_cover_3_12 Y hY hvalid
  rcases hcover with rfl | rfl
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 12 / 2} : Finset ℕ) ∪ {2, 5} ∪
        ((𝒜 2 (12 / 2 - 1) \ {2, 5}).image (fun x => 12 - x)) = {0, 1, 2, 5, 6, 8, 9} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 1 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_3_12_0 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 12 / 2} : Finset ℕ) ∪ {3, 5} ∪
        ((𝒜 2 (12 / 2 - 1) \ {3, 5}).image (fun x => 12 - x)) = {0, 1, 3, 5, 6, 8, 10} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 1 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_3_12_1 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def equality_prefix_cover_3_14 :
    ∀ Y ∈ (𝒜 2 (14 / 2 - 1)).powerset,
    let P := ({0, 1, 14 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (14 / 2 - 1) \ Y).image (fun x => 14 - x))
    (∀ t ∈ 𝒣 (14 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 14 \ restrictedSumset P).card = 2 →
      Y = {2, 3} ∨ Y = {2, 5} ∨ Y = {3, 5} ∨ Y = {2, 5, 6} ∨ Y = {3, 5, 6} := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([2, 3, 4, 5, 6] : List ℕ).sublists.all (fun y =>
      !prefixValid 14 3 (prefixList 14 ([] ++ y)) ||
        ([[2, 3], [2, 5], [3, 5], [2, 5, 6], [3, 5, 6]] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2, 3, 4, 5, 6] : List ℕ).toFinset = 𝒜 2 6 := by decide
  have hz : Y ⊆ ([2, 3, 4, 5, 6] : List ℕ).toFinset := by
    rw [hd]
    exact 𝒨.mp hY
  have hh := prefix_cover_from_list 14 3 (by omega) [] [2, 3, 4, 5, 6] [[2, 3], [2, 5], [3, 5], [2, 5, 6], [3, 5, 6]]
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_3_14_0 :
    ∀ delta ∈ 𝒜 2 (14 + 1),
    let P := ({0, 1, 2, 3, 7, 8, 9, 10} : Finset ℕ)
    let T := (if delta = 2 then {6, 7, 8} else if delta = 3 then {7, 8, 9} else {1, 2, 3} : Finset ℕ)
    T ⊆ 𝒜 1 14 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 1 ∧ (delta = 2 ∧ ((P = {0, 1, 2, 5, 7, 8, 10, 11} ∧ F = {6}))) := by
  intro delta hd
  dsimp only
  have hc : traceValid 14 delta 1 [0, 1, 2, 3, 7, 8, 9, 10] (if delta = 2 then [6, 7, 8] else if delta = 3 then [7, 8, 9] else [1, 2, 3])
      (if delta = 2 then [] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 14 delta 1 [0, 1, 2, 3, 7, 8, 9, 10] (if delta = 2 then [6, 7, 8] else if delta = 3 then [7, 8, 9] else [1, 2, 3])
    (if delta = 2 then [] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_3_14_1 :
    ∀ delta ∈ 𝒜 2 (14 + 1),
    let P := ({0, 1, 2, 5, 7, 8, 10, 11} : Finset ℕ)
    let T := (if delta = 2 then {5, 6, 8} else if delta = 3 then {1, 2, 6, 7} else {1, 2, 3} : Finset ℕ)
    T ⊆ 𝒜 1 14 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 1 ∧ (delta = 2 ∧ ((P = {0, 1, 2, 5, 7, 8, 10, 11} ∧ F = {6}))) := by
  intro delta hd
  dsimp only
  have hc : traceValid 14 delta 1 [0, 1, 2, 5, 7, 8, 10, 11] (if delta = 2 then [5, 6, 8] else if delta = 3 then [1, 2, 6, 7] else [1, 2, 3])
      (if delta = 2 then [[6]] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 14 delta 1 [0, 1, 2, 5, 7, 8, 10, 11] (if delta = 2 then [5, 6, 8] else if delta = 3 then [1, 2, 6, 7] else [1, 2, 3])
    (if delta = 2 then [[6]] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  split_ifs at hallowed with hd2
  · subst delta
    simp only [𝓜, 𝓧, 𝓛, 𝓔, 𝒪, 𝒭, or_false] at hallowed
    rcases hallowed with rfl <;> decide
  · simp at hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_3_14_2 :
    ∀ delta ∈ 𝒜 2 (14 + 1),
    let P := ({0, 1, 3, 5, 7, 8, 10, 12} : Finset ℕ)
    let T := (if delta = 2 then {4, 6, 11, 13} else if delta = 3 then {1, 2, 5, 7} else {1, 2, 3} : Finset ℕ)
    T ⊆ 𝒜 1 14 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 1 ∧ (delta = 2 ∧ ((P = {0, 1, 2, 5, 7, 8, 10, 11} ∧ F = {6}))) := by
  intro delta hd
  dsimp only
  have hc : traceValid 14 delta 1 [0, 1, 3, 5, 7, 8, 10, 12] (if delta = 2 then [4, 6, 11, 13] else if delta = 3 then [1, 2, 5, 7] else [1, 2, 3])
      (if delta = 2 then [] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 14 delta 1 [0, 1, 3, 5, 7, 8, 10, 12] (if delta = 2 then [4, 6, 11, 13] else if delta = 3 then [1, 2, 5, 7] else [1, 2, 3])
    (if delta = 2 then [] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_3_14_3 :
    ∀ delta ∈ 𝒜 2 (14 + 1),
    let P := ({0, 1, 2, 5, 6, 7, 10, 11} : Finset ℕ)
    let T := (if delta = 2 then {5, 6, 10, 11} else if delta = 3 then {1, 2, 6, 7} else {1, 2, 3} : Finset ℕ)
    T ⊆ 𝒜 1 14 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 1 ∧ (delta = 2 ∧ ((P = {0, 1, 2, 5, 7, 8, 10, 11} ∧ F = {6}))) := by
  intro delta hd
  dsimp only
  have hc : traceValid 14 delta 1 [0, 1, 2, 5, 6, 7, 10, 11] (if delta = 2 then [5, 6, 10, 11] else if delta = 3 then [1, 2, 6, 7] else [1, 2, 3])
      (if delta = 2 then [] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 14 delta 1 [0, 1, 2, 5, 6, 7, 10, 11] (if delta = 2 then [5, 6, 10, 11] else if delta = 3 then [1, 2, 6, 7] else [1, 2, 3])
    (if delta = 2 then [] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_3_14_4 :
    ∀ delta ∈ 𝒜 2 (14 + 1),
    let P := ({0, 1, 3, 5, 6, 7, 10, 12} : Finset ℕ)
    let T := (if delta = 2 then {4, 6, 10, 11} else if delta = 3 then {1, 2, 5, 7} else {1, 2, 3} : Finset ℕ)
    T ⊆ 𝒜 1 14 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 1 ∧ (delta = 2 ∧ ((P = {0, 1, 2, 5, 7, 8, 10, 11} ∧ F = {6}))) := by
  intro delta hd
  dsimp only
  have hc : traceValid 14 delta 1 [0, 1, 3, 5, 6, 7, 10, 12] (if delta = 2 then [4, 6, 10, 11] else if delta = 3 then [1, 2, 5, 7] else [1, 2, 3])
      (if delta = 2 then [] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 14 delta 1 [0, 1, 3, 5, 6, 7, 10, 12] (if delta = 2 then [4, 6, 10, 11] else if delta = 3 then [1, 2, 5, 7] else [1, 2, 3])
    (if delta = 2 then [] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def equality_certificate_3_14 :
    ∀ Y ∈ (𝒜 2 (14 / 2 - 1)).powerset,
    let P := ({0, 1, 14 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (14 / 2 - 1) \ Y).image (fun x => 14 - x))
    if (∀ t ∈ 𝒣 (14 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 14 \ restrictedSumset P).card = 2 then
    ∀ delta ∈ 𝒜 2 (14 + 1),
    let Q := 𝒜 1 14 \ P.image (fun x => delta + x)
    ∀ e ∈ 𝒣 2, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x + 3 ≤ y) →
      delta = 2 ∧ ((P = {0, 1, 2, 5, 7, 8, 10, 11} ∧ E = {6}))
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := equality_prefix_cover_3_14 Y hY hvalid
  rcases hcover with rfl | rfl | rfl | rfl | rfl
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 14 / 2} : Finset ℕ) ∪ {2, 3} ∪
        ((𝒜 2 (14 / 2 - 1) \ {2, 3}).image (fun x => 14 - x)) = {0, 1, 2, 3, 7, 8, 9, 10} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 1 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_3_14_0 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 14 / 2} : Finset ℕ) ∪ {2, 5} ∪
        ((𝒜 2 (14 / 2 - 1) \ {2, 5}).image (fun x => 14 - x)) = {0, 1, 2, 5, 7, 8, 10, 11} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 1 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_3_14_1 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 14 / 2} : Finset ℕ) ∪ {3, 5} ∪
        ((𝒜 2 (14 / 2 - 1) \ {3, 5}).image (fun x => 14 - x)) = {0, 1, 3, 5, 7, 8, 10, 12} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 1 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_3_14_2 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 14 / 2} : Finset ℕ) ∪ {2, 5, 6} ∪
        ((𝒜 2 (14 / 2 - 1) \ {2, 5, 6}).image (fun x => 14 - x)) = {0, 1, 2, 5, 6, 7, 10, 11} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 1 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_3_14_3 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 14 / 2} : Finset ℕ) ∪ {3, 5, 6} ∪
        ((𝒜 2 (14 / 2 - 1) \ {3, 5, 6}).image (fun x => 14 - x)) = {0, 1, 3, 5, 6, 7, 10, 12} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 1 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_3_14_4 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def equality_prefix_cover_3_16 :
    ∀ Y ∈ (𝒜 2 (16 / 2 - 1)).powerset,
    let P := ({0, 1, 16 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (16 / 2 - 1) \ Y).image (fun x => 16 - x))
    (∀ t ∈ 𝒣 (16 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 16 \ restrictedSumset P).card = 2 →
      Y = {2, 3, 7} ∨ Y = {2, 5, 6} ∨ Y = {2, 5, 7} ∨ Y = {3, 5, 6} ∨ Y = {3, 5, 7} ∨ Y = {2, 5, 6, 7} ∨ Y = {3, 5, 6, 7} := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([2, 3, 4, 5, 6, 7] : List ℕ).sublists.all (fun y =>
      !prefixValid 16 3 (prefixList 16 ([] ++ y)) ||
        ([[2, 3, 7], [2, 5, 6], [2, 5, 7], [3, 5, 6], [3, 5, 7], [2, 5, 6, 7], [3, 5, 6, 7]] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2, 3, 4, 5, 6, 7] : List ℕ).toFinset = 𝒜 2 7 := by decide
  have hz : Y ⊆ ([2, 3, 4, 5, 6, 7] : List ℕ).toFinset := by
    rw [hd]
    exact 𝒨.mp hY
  have hh := prefix_cover_from_list 16 3 (by omega) [] [2, 3, 4, 5, 6, 7] [[2, 3, 7], [2, 5, 6], [2, 5, 7], [3, 5, 6], [3, 5, 7], [2, 5, 6, 7], [3, 5, 6, 7]]
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_3_16_0 :
    ∀ delta ∈ 𝒜 2 (16 + 1),
    let P := ({0, 1, 2, 3, 7, 8, 10, 11, 12} : Finset ℕ)
    let T := (if delta = 2 then {6, 7, 8} else if delta = 3 then {7, 8, 9} else {1, 2, 3} : Finset ℕ)
    T ⊆ 𝒜 1 16 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 1 ∧ (False) := by
  intro delta hd
  dsimp only
  have hc : traceValid 16 delta 1 [0, 1, 2, 3, 7, 8, 10, 11, 12] (if delta = 2 then [6, 7, 8] else if delta = 3 then [7, 8, 9] else [1, 2, 3])
      (if delta = 2 then [] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 16 delta 1 [0, 1, 2, 3, 7, 8, 10, 11, 12] (if delta = 2 then [6, 7, 8] else if delta = 3 then [7, 8, 9] else [1, 2, 3])
    (if delta = 2 then [] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_3_16_1 :
    ∀ delta ∈ 𝒜 2 (16 + 1),
    let P := ({0, 1, 2, 5, 6, 8, 9, 12, 13} : Finset ℕ)
    let T := (if delta = 2 then {5, 6, 12, 13} else if delta = 3 then {1, 2, 6, 7} else {1, 2, 3} : Finset ℕ)
    T ⊆ 𝒜 1 16 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 1 ∧ (False) := by
  intro delta hd
  dsimp only
  have hc : traceValid 16 delta 1 [0, 1, 2, 5, 6, 8, 9, 12, 13] (if delta = 2 then [5, 6, 12, 13] else if delta = 3 then [1, 2, 6, 7] else [1, 2, 3])
      (if delta = 2 then [] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 16 delta 1 [0, 1, 2, 5, 6, 8, 9, 12, 13] (if delta = 2 then [5, 6, 12, 13] else if delta = 3 then [1, 2, 6, 7] else [1, 2, 3])
    (if delta = 2 then [] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_3_16_2 :
    ∀ delta ∈ 𝒜 2 (16 + 1),
    let P := ({0, 1, 2, 5, 7, 8, 10, 12, 13} : Finset ℕ)
    let T := (if delta = 2 then {5, 6, 11, 13} else if delta = 3 then {1, 2, 6, 7} else {1, 2, 3} : Finset ℕ)
    T ⊆ 𝒜 1 16 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 1 ∧ (False) := by
  intro delta hd
  dsimp only
  have hc : traceValid 16 delta 1 [0, 1, 2, 5, 7, 8, 10, 12, 13] (if delta = 2 then [5, 6, 11, 13] else if delta = 3 then [1, 2, 6, 7] else [1, 2, 3])
      (if delta = 2 then [] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 16 delta 1 [0, 1, 2, 5, 7, 8, 10, 12, 13] (if delta = 2 then [5, 6, 11, 13] else if delta = 3 then [1, 2, 6, 7] else [1, 2, 3])
    (if delta = 2 then [] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_3_16_3 :
    ∀ delta ∈ 𝒜 2 (16 + 1),
    let P := ({0, 1, 3, 5, 6, 8, 9, 12, 14} : Finset ℕ)
    let T := (if delta = 2 then {4, 6, 12, 13} else if delta = 3 then {1, 2, 5, 7} else {1, 2, 3} : Finset ℕ)
    T ⊆ 𝒜 1 16 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 1 ∧ (False) := by
  intro delta hd
  dsimp only
  have hc : traceValid 16 delta 1 [0, 1, 3, 5, 6, 8, 9, 12, 14] (if delta = 2 then [4, 6, 12, 13] else if delta = 3 then [1, 2, 5, 7] else [1, 2, 3])
      (if delta = 2 then [] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 16 delta 1 [0, 1, 3, 5, 6, 8, 9, 12, 14] (if delta = 2 then [4, 6, 12, 13] else if delta = 3 then [1, 2, 5, 7] else [1, 2, 3])
    (if delta = 2 then [] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_3_16_4 :
    ∀ delta ∈ 𝒜 2 (16 + 1),
    let P := ({0, 1, 3, 5, 7, 8, 10, 12, 14} : Finset ℕ)
    let T := (if delta = 2 then {4, 6, 11, 13} else if delta = 3 then {1, 2, 5, 7} else {1, 2, 3} : Finset ℕ)
    T ⊆ 𝒜 1 16 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 1 ∧ (False) := by
  intro delta hd
  dsimp only
  have hc : traceValid 16 delta 1 [0, 1, 3, 5, 7, 8, 10, 12, 14] (if delta = 2 then [4, 6, 11, 13] else if delta = 3 then [1, 2, 5, 7] else [1, 2, 3])
      (if delta = 2 then [] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 16 delta 1 [0, 1, 3, 5, 7, 8, 10, 12, 14] (if delta = 2 then [4, 6, 11, 13] else if delta = 3 then [1, 2, 5, 7] else [1, 2, 3])
    (if delta = 2 then [] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_3_16_5 :
    ∀ delta ∈ 𝒜 2 (16 + 1),
    let P := ({0, 1, 2, 5, 6, 7, 8, 12, 13} : Finset ℕ)
    let T := (if delta = 2 then {11, 12, 13} else if delta = 3 then {12, 13, 14} else {1, 2, 3} : Finset ℕ)
    T ⊆ 𝒜 1 16 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 1 ∧ (False) := by
  intro delta hd
  dsimp only
  have hc : traceValid 16 delta 1 [0, 1, 2, 5, 6, 7, 8, 12, 13] (if delta = 2 then [11, 12, 13] else if delta = 3 then [12, 13, 14] else [1, 2, 3])
      (if delta = 2 then [] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 16 delta 1 [0, 1, 2, 5, 6, 7, 8, 12, 13] (if delta = 2 then [11, 12, 13] else if delta = 3 then [12, 13, 14] else [1, 2, 3])
    (if delta = 2 then [] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_3_16_6 :
    ∀ delta ∈ 𝒜 2 (16 + 1),
    let P := ({0, 1, 3, 5, 6, 7, 8, 12, 14} : Finset ℕ)
    let T := (if delta = 2 then {11, 12, 13} else if delta = 3 then {12, 13, 14} else {1, 2, 3} : Finset ℕ)
    T ⊆ 𝒜 1 16 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 1 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 1 ∧ (False) := by
  intro delta hd
  dsimp only
  have hc : traceValid 16 delta 1 [0, 1, 3, 5, 6, 7, 8, 12, 14] (if delta = 2 then [11, 12, 13] else if delta = 3 then [12, 13, 14] else [1, 2, 3])
      (if delta = 2 then [] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 16 delta 1 [0, 1, 3, 5, 6, 7, 8, 12, 14] (if delta = 2 then [11, 12, 13] else if delta = 3 then [12, 13, 14] else [1, 2, 3])
    (if delta = 2 then [] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def equality_certificate_3_16 :
    ∀ Y ∈ (𝒜 2 (16 / 2 - 1)).powerset,
    let P := ({0, 1, 16 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (16 / 2 - 1) \ Y).image (fun x => 16 - x))
    if (∀ t ∈ 𝒣 (16 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 16 \ restrictedSumset P).card = 2 then
    ∀ delta ∈ 𝒜 2 (16 + 1),
    let Q := 𝒜 1 16 \ P.image (fun x => delta + x)
    ∀ e ∈ 𝒣 2, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x + 3 ≤ y) →
      False
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := equality_prefix_cover_3_16 Y hY hvalid
  rcases hcover with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 16 / 2} : Finset ℕ) ∪ {2, 3, 7} ∪
        ((𝒜 2 (16 / 2 - 1) \ {2, 3, 7}).image (fun x => 16 - x)) = {0, 1, 2, 3, 7, 8, 10, 11, 12} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 1 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_3_16_0 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 16 / 2} : Finset ℕ) ∪ {2, 5, 6} ∪
        ((𝒜 2 (16 / 2 - 1) \ {2, 5, 6}).image (fun x => 16 - x)) = {0, 1, 2, 5, 6, 8, 9, 12, 13} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 1 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_3_16_1 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 16 / 2} : Finset ℕ) ∪ {2, 5, 7} ∪
        ((𝒜 2 (16 / 2 - 1) \ {2, 5, 7}).image (fun x => 16 - x)) = {0, 1, 2, 5, 7, 8, 10, 12, 13} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 1 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_3_16_2 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 16 / 2} : Finset ℕ) ∪ {3, 5, 6} ∪
        ((𝒜 2 (16 / 2 - 1) \ {3, 5, 6}).image (fun x => 16 - x)) = {0, 1, 3, 5, 6, 8, 9, 12, 14} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 1 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_3_16_3 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 16 / 2} : Finset ℕ) ∪ {3, 5, 7} ∪
        ((𝒜 2 (16 / 2 - 1) \ {3, 5, 7}).image (fun x => 16 - x)) = {0, 1, 3, 5, 7, 8, 10, 12, 14} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 1 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_3_16_4 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 16 / 2} : Finset ℕ) ∪ {2, 5, 6, 7} ∪
        ((𝒜 2 (16 / 2 - 1) \ {2, 5, 6, 7}).image (fun x => 16 - x)) = {0, 1, 2, 5, 6, 7, 8, 12, 13} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 1 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_3_16_5 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 16 / 2} : Finset ℕ) ∪ {3, 5, 6, 7} ∪
        ((𝒜 2 (16 / 2 - 1) \ {3, 5, 6, 7}).image (fun x => 16 - x)) = {0, 1, 3, 5, 6, 7, 8, 12, 14} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 1 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_3_16_6 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 1 _ ht.1 hEc hs ht.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def equality_prefix_cover_4_14 :
    ∀ Y ∈ (𝒜 2 (14 / 2 - 1)).powerset,
    let P := ({0, 1, 14 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (14 / 2 - 1) \ Y).image (fun x => 14 - x))
    (∀ t ∈ 𝒣 (14 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 14 \ restrictedSumset P).card = 3 →
      False := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([2, 3, 4, 5, 6] : List ℕ).sublists.all (fun y =>
      !prefixValid 14 4 (prefixList 14 ([] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2, 3, 4, 5, 6] : List ℕ).toFinset = 𝒜 2 6 := by decide
  have hz : Y ⊆ ([2, 3, 4, 5, 6] : List ℕ).toFinset := by
    rw [hd]
    exact 𝒨.mp hY
  have hh := prefix_cover_from_list 14 4 (by omega) [] [2, 3, 4, 5, 6] []
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def equality_certificate_4_14 :
    ∀ Y ∈ (𝒜 2 (14 / 2 - 1)).powerset,
    let P := ({0, 1, 14 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (14 / 2 - 1) \ Y).image (fun x => 14 - x))
    if (∀ t ∈ 𝒣 (14 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 14 \ restrictedSumset P).card = 3 then
    ∀ delta ∈ 𝒜 2 (14 + 1),
    let Q := 𝒜 1 14 \ P.image (fun x => delta + x)
    ∀ e ∈ 𝒣 3, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x + 3 ≤ y) →
      False
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := equality_prefix_cover_4_14 Y hY hvalid
  exact False.elim hcover

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def equality_prefix_cover_4_16 :
    ∀ Y ∈ (𝒜 2 (16 / 2 - 1)).powerset,
    let P := ({0, 1, 16 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (16 / 2 - 1) \ Y).image (fun x => 16 - x))
    (∀ t ∈ 𝒣 (16 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 16 \ restrictedSumset P).card = 3 →
      False := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([2, 3, 4, 5, 6, 7] : List ℕ).sublists.all (fun y =>
      !prefixValid 16 4 (prefixList 16 ([] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2, 3, 4, 5, 6, 7] : List ℕ).toFinset = 𝒜 2 7 := by decide
  have hz : Y ⊆ ([2, 3, 4, 5, 6, 7] : List ℕ).toFinset := by
    rw [hd]
    exact 𝒨.mp hY
  have hh := prefix_cover_from_list 16 4 (by omega) [] [2, 3, 4, 5, 6, 7] []
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def equality_certificate_4_16 :
    ∀ Y ∈ (𝒜 2 (16 / 2 - 1)).powerset,
    let P := ({0, 1, 16 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (16 / 2 - 1) \ Y).image (fun x => 16 - x))
    if (∀ t ∈ 𝒣 (16 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 16 \ restrictedSumset P).card = 3 then
    ∀ delta ∈ 𝒜 2 (16 + 1),
    let Q := 𝒜 1 16 \ P.image (fun x => delta + x)
    ∀ e ∈ 𝒣 3, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x + 3 ≤ y) →
      False
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := equality_prefix_cover_4_16 Y hY hvalid
  exact False.elim hcover

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def equality_prefix_cover_4_18 :
    ∀ Y ∈ (𝒜 2 (18 / 2 - 1)).powerset,
    let P := ({0, 1, 18 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (18 / 2 - 1) \ Y).image (fun x => 18 - x))
    (∀ t ∈ 𝒣 (18 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 18 \ restrictedSumset P).card = 3 →
      False := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([2, 3, 4, 5, 6, 7, 8] : List ℕ).sublists.all (fun y =>
      !prefixValid 18 4 (prefixList 18 ([] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2, 3, 4, 5, 6, 7, 8] : List ℕ).toFinset = 𝒜 2 8 := by decide
  have hz : Y ⊆ ([2, 3, 4, 5, 6, 7, 8] : List ℕ).toFinset := by
    rw [hd]
    exact 𝒨.mp hY
  have hh := prefix_cover_from_list 18 4 (by omega) [] [2, 3, 4, 5, 6, 7, 8] []
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def equality_certificate_4_18 :
    ∀ Y ∈ (𝒜 2 (18 / 2 - 1)).powerset,
    let P := ({0, 1, 18 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (18 / 2 - 1) \ Y).image (fun x => 18 - x))
    if (∀ t ∈ 𝒣 (18 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 18 \ restrictedSumset P).card = 3 then
    ∀ delta ∈ 𝒜 2 (18 + 1),
    let Q := 𝒜 1 18 \ P.image (fun x => delta + x)
    ∀ e ∈ 𝒣 3, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x + 3 ≤ y) →
      False
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := equality_prefix_cover_4_18 Y hY hvalid
  exact False.elim hcover

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def equality_prefix_cover_4_20 :
    ∀ Y ∈ (𝒜 2 (20 / 2 - 1)).powerset,
    let P := ({0, 1, 20 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (20 / 2 - 1) \ Y).image (fun x => 20 - x))
    (∀ t ∈ 𝒣 (20 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 20 \ restrictedSumset P).card = 3 →
      False := by
  intro Y hY
  dsimp only
  intro hv
  have hc : ([2, 3, 4, 5, 6, 7, 8, 9] : List ℕ).sublists.all (fun y =>
      !prefixValid 20 4 (prefixList 20 ([] ++ y)) ||
        ([] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([2, 3, 4, 5, 6, 7, 8, 9] : List ℕ).toFinset = 𝒜 2 9 := by decide
  have hz : Y ⊆ ([2, 3, 4, 5, 6, 7, 8, 9] : List ℕ).toFinset := by
    rw [hd]
    exact 𝒨.mp hY
  have hh := prefix_cover_from_list 20 4 (by omega) [] [2, 3, 4, 5, 6, 7, 8, 9] []
    hc Y hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def equality_certificate_4_20 :
    ∀ Y ∈ (𝒜 2 (20 / 2 - 1)).powerset,
    let P := ({0, 1, 20 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (20 / 2 - 1) \ Y).image (fun x => 20 - x))
    if (∀ t ∈ 𝒣 (20 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 20 \ restrictedSumset P).card = 3 then
    ∀ delta ∈ 𝒜 2 (20 + 1),
    let Q := 𝒜 1 20 \ P.image (fun x => delta + x)
    ∀ e ∈ 𝒣 3, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x + 3 ≤ y) →
      False
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := equality_prefix_cover_4_20 Y hY hvalid
  exact False.elim hcover

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def equality_cover22_part_0 :
    ∀ Z ∈ (𝒜 5 10).powerset,
    let P := ({0, 1, 22 / 2} : Finset ℕ) ∪ (∅ ∪ Z) ∪
      ((𝒜 2 (22 / 2 - 1) \ (∅ ∪ Z)).image (fun x => 22 - x))
    (∀ t ∈ 𝒣 (22 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 22 \ restrictedSumset P).card = 3 →
      (∅ ∪ Z) = {2, 5, 6, 7} ∨ (∅ ∪ Z) = {3, 5, 6, 8} := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8, 9, 10] : List ℕ).sublists.all (fun y =>
      !prefixValid 22 4 (prefixList 22 ([] ++ y)) ||
        ([[2, 5, 6, 7], [3, 5, 6, 8]] : List (List ℕ)).any (fun a => decide ([] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset = 𝒜 5 10 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset := by
    rw [hd]
    exact 𝒨.mp hZ
  have hh := prefix_cover_from_list 22 4 (by omega) [] [5, 6, 7, 8, 9, 10] [[2, 5, 6, 7], [3, 5, 6, 8]]
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def equality_cover22_part_1 :
    ∀ Z ∈ (𝒜 5 10).powerset,
    let P := ({0, 1, 22 / 2} : Finset ℕ) ∪ ({2} ∪ Z) ∪
      ((𝒜 2 (22 / 2 - 1) \ ({2} ∪ Z)).image (fun x => 22 - x))
    (∀ t ∈ 𝒣 (22 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 22 \ restrictedSumset P).card = 3 →
      ({2} ∪ Z) = {2, 5, 6, 7} ∨ ({2} ∪ Z) = {3, 5, 6, 8} := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8, 9, 10] : List ℕ).sublists.all (fun y =>
      !prefixValid 22 4 (prefixList 22 ([2] ++ y)) ||
        ([[2, 5, 6, 7], [3, 5, 6, 8]] : List (List ℕ)).any (fun a => decide ([2] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset = 𝒜 5 10 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset := by
    rw [hd]
    exact 𝒨.mp hZ
  have hh := prefix_cover_from_list 22 4 (by omega) [2] [5, 6, 7, 8, 9, 10] [[2, 5, 6, 7], [3, 5, 6, 8]]
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def equality_cover22_part_2 :
    ∀ Z ∈ (𝒜 5 10).powerset,
    let P := ({0, 1, 22 / 2} : Finset ℕ) ∪ ({3} ∪ Z) ∪
      ((𝒜 2 (22 / 2 - 1) \ ({3} ∪ Z)).image (fun x => 22 - x))
    (∀ t ∈ 𝒣 (22 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 22 \ restrictedSumset P).card = 3 →
      ({3} ∪ Z) = {2, 5, 6, 7} ∨ ({3} ∪ Z) = {3, 5, 6, 8} := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8, 9, 10] : List ℕ).sublists.all (fun y =>
      !prefixValid 22 4 (prefixList 22 ([3] ++ y)) ||
        ([[2, 5, 6, 7], [3, 5, 6, 8]] : List (List ℕ)).any (fun a => decide ([3] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset = 𝒜 5 10 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset := by
    rw [hd]
    exact 𝒨.mp hZ
  have hh := prefix_cover_from_list 22 4 (by omega) [3] [5, 6, 7, 8, 9, 10] [[2, 5, 6, 7], [3, 5, 6, 8]]
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def equality_cover22_part_3 :
    ∀ Z ∈ (𝒜 5 10).powerset,
    let P := ({0, 1, 22 / 2} : Finset ℕ) ∪ ({4} ∪ Z) ∪
      ((𝒜 2 (22 / 2 - 1) \ ({4} ∪ Z)).image (fun x => 22 - x))
    (∀ t ∈ 𝒣 (22 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 22 \ restrictedSumset P).card = 3 →
      ({4} ∪ Z) = {2, 5, 6, 7} ∨ ({4} ∪ Z) = {3, 5, 6, 8} := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8, 9, 10] : List ℕ).sublists.all (fun y =>
      !prefixValid 22 4 (prefixList 22 ([4] ++ y)) ||
        ([[2, 5, 6, 7], [3, 5, 6, 8]] : List (List ℕ)).any (fun a => decide ([4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset = 𝒜 5 10 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset := by
    rw [hd]
    exact 𝒨.mp hZ
  have hh := prefix_cover_from_list 22 4 (by omega) [4] [5, 6, 7, 8, 9, 10] [[2, 5, 6, 7], [3, 5, 6, 8]]
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def equality_cover22_part_4 :
    ∀ Z ∈ (𝒜 5 10).powerset,
    let P := ({0, 1, 22 / 2} : Finset ℕ) ∪ ({2, 3} ∪ Z) ∪
      ((𝒜 2 (22 / 2 - 1) \ ({2, 3} ∪ Z)).image (fun x => 22 - x))
    (∀ t ∈ 𝒣 (22 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 22 \ restrictedSumset P).card = 3 →
      ({2, 3} ∪ Z) = {2, 5, 6, 7} ∨ ({2, 3} ∪ Z) = {3, 5, 6, 8} := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8, 9, 10] : List ℕ).sublists.all (fun y =>
      !prefixValid 22 4 (prefixList 22 ([2, 3] ++ y)) ||
        ([[2, 5, 6, 7], [3, 5, 6, 8]] : List (List ℕ)).any (fun a => decide ([2, 3] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset = 𝒜 5 10 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset := by
    rw [hd]
    exact 𝒨.mp hZ
  have hh := prefix_cover_from_list 22 4 (by omega) [2, 3] [5, 6, 7, 8, 9, 10] [[2, 5, 6, 7], [3, 5, 6, 8]]
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def equality_cover22_part_5 :
    ∀ Z ∈ (𝒜 5 10).powerset,
    let P := ({0, 1, 22 / 2} : Finset ℕ) ∪ ({2, 4} ∪ Z) ∪
      ((𝒜 2 (22 / 2 - 1) \ ({2, 4} ∪ Z)).image (fun x => 22 - x))
    (∀ t ∈ 𝒣 (22 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 22 \ restrictedSumset P).card = 3 →
      ({2, 4} ∪ Z) = {2, 5, 6, 7} ∨ ({2, 4} ∪ Z) = {3, 5, 6, 8} := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8, 9, 10] : List ℕ).sublists.all (fun y =>
      !prefixValid 22 4 (prefixList 22 ([2, 4] ++ y)) ||
        ([[2, 5, 6, 7], [3, 5, 6, 8]] : List (List ℕ)).any (fun a => decide ([2, 4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset = 𝒜 5 10 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset := by
    rw [hd]
    exact 𝒨.mp hZ
  have hh := prefix_cover_from_list 22 4 (by omega) [2, 4] [5, 6, 7, 8, 9, 10] [[2, 5, 6, 7], [3, 5, 6, 8]]
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def equality_cover22_part_6 :
    ∀ Z ∈ (𝒜 5 10).powerset,
    let P := ({0, 1, 22 / 2} : Finset ℕ) ∪ ({3, 4} ∪ Z) ∪
      ((𝒜 2 (22 / 2 - 1) \ ({3, 4} ∪ Z)).image (fun x => 22 - x))
    (∀ t ∈ 𝒣 (22 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 22 \ restrictedSumset P).card = 3 →
      ({3, 4} ∪ Z) = {2, 5, 6, 7} ∨ ({3, 4} ∪ Z) = {3, 5, 6, 8} := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8, 9, 10] : List ℕ).sublists.all (fun y =>
      !prefixValid 22 4 (prefixList 22 ([3, 4] ++ y)) ||
        ([[2, 5, 6, 7], [3, 5, 6, 8]] : List (List ℕ)).any (fun a => decide ([3, 4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset = 𝒜 5 10 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset := by
    rw [hd]
    exact 𝒨.mp hZ
  have hh := prefix_cover_from_list 22 4 (by omega) [3, 4] [5, 6, 7, 8, 9, 10] [[2, 5, 6, 7], [3, 5, 6, 8]]
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def equality_cover22_part_7 :
    ∀ Z ∈ (𝒜 5 10).powerset,
    let P := ({0, 1, 22 / 2} : Finset ℕ) ∪ ({2, 3, 4} ∪ Z) ∪
      ((𝒜 2 (22 / 2 - 1) \ ({2, 3, 4} ∪ Z)).image (fun x => 22 - x))
    (∀ t ∈ 𝒣 (22 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 22 \ restrictedSumset P).card = 3 →
      ({2, 3, 4} ∪ Z) = {2, 5, 6, 7} ∨ ({2, 3, 4} ∪ Z) = {3, 5, 6, 8} := by
  intro Z hZ
  dsimp only
  intro hv
  have hc : ([5, 6, 7, 8, 9, 10] : List ℕ).sublists.all (fun y =>
      !prefixValid 22 4 (prefixList 22 ([2, 3, 4] ++ y)) ||
        ([[2, 5, 6, 7], [3, 5, 6, 8]] : List (List ℕ)).any (fun a => decide ([2, 3, 4] ++ y = a))) = true := by
    decide +kernel
  have hd : ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset = 𝒜 5 10 := by decide
  have hz : Z ⊆ ([5, 6, 7, 8, 9, 10] : List ℕ).toFinset := by
    rw [hd]
    exact 𝒨.mp hZ
  have hh := prefix_cover_from_list 22 4 (by omega) [2, 3, 4] [5, 6, 7, 8, 9, 10] [[2, 5, 6, 7], [3, 5, 6, 8]]
    hc Z hz (by simpa using hv)
  simpa using hh

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
def equality_prefix_cover_4_22 :
    ∀ Y ∈ (𝒜 2 (22 / 2 - 1)).powerset,
    let P := ({0, 1, 22 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (22 / 2 - 1) \ Y).image (fun x => 22 - x))
    (∀ t ∈ 𝒣 (22 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 22 \ restrictedSumset P).card = 3 →
      Y = {2, 5, 6, 7} ∨ Y = {3, 5, 6, 8} := by
  intro Y hY
  let Z := Y ∩ 𝒜 5 10
  have hZ : Z ∈ (𝒜 5 10).powerset := 𝒨.mpr 𝓀
  have hsplit : Y = (Y ∩ 𝒜 2 4) ∪ Z := by
    ext x
    constructor
    · intro hx
      have hi := 𝒝.mp (𝒨.mp hY hx)
      by_cases hx4 : x ≤ 4
      · exact 𝓎 _ (𝒢.mpr ⟨hx,𝒝.mpr (by omega)⟩)
      · exact 𝓁 _ (𝒢.mpr ⟨hx,𝒝.mpr (by omega)⟩)
    · intro hx
      rcases 𝒺.mp hx with hh | hh
      · exact (𝒢.mp hh).1
      · exact (𝒢.mp hh).1
  rw [hsplit]
  have hlow : (Y ∩ 𝒜 2 4) ∈ (𝒜 2 4).powerset :=
    𝒨.mpr 𝓀
  generalize hH : Y ∩ 𝒜 2 4 = H at hlow ⊢
  fin_cases hlow
  all_goals first
    | exact equality_cover22_part_0 Z hZ
    | exact equality_cover22_part_1 Z hZ
    | exact equality_cover22_part_2 Z hZ
    | exact equality_cover22_part_3 Z hZ
    | exact equality_cover22_part_4 Z hZ
    | exact equality_cover22_part_5 Z hZ
    | exact equality_cover22_part_6 Z hZ
    | exact equality_cover22_part_7 Z hZ

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_4_22_0 :
    ∀ delta ∈ 𝒜 2 (22 + 1),
    let P := ({0, 1, 2, 5, 6, 7, 11, 12, 13, 14, 18, 19} : Finset ℕ)
    let T := (if delta = 2 then {5, 6, 10, 11, 12} else if delta = 3 then {1, 2, 11, 12, 13} else if delta = 4 then {1, 2, 3, 7, 8} else if delta = 5 then {1, 2, 3, 8, 9} else {1, 2, 3, 4, 5} : Finset ℕ)
    T ⊆ 𝒜 1 22 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 2 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 2 ∧ (False) := by
  intro delta hd
  dsimp only
  have hc : traceValid 22 delta 2 [0, 1, 2, 5, 6, 7, 11, 12, 13, 14, 18, 19] (if delta = 2 then [5, 6, 10, 11, 12] else if delta = 3 then [1, 2, 11, 12, 13] else if delta = 4 then [1, 2, 3, 7, 8] else if delta = 5 then [1, 2, 3, 8, 9] else [1, 2, 3, 4, 5])
      (if delta = 2 then [] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 22 delta 2 [0, 1, 2, 5, 6, 7, 11, 12, 13, 14, 18, 19] (if delta = 2 then [5, 6, 10, 11, 12] else if delta = 3 then [1, 2, 11, 12, 13] else if delta = 4 then [1, 2, 3, 7, 8] else if delta = 5 then [1, 2, 3, 8, 9] else [1, 2, 3, 4, 5])
    (if delta = 2 then [] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
def equality_trace_4_22_1 :
    ∀ delta ∈ 𝒜 2 (22 + 1),
    let P := ({0, 1, 3, 5, 6, 8, 11, 12, 13, 15, 18, 20} : Finset ℕ)
    let T := (if delta = 2 then {4, 6, 9, 11, 16, 18} else if delta = 3 then {1, 2, 5, 7, 10, 12} else if delta = 4 then {1, 2, 3, 6, 8} else if delta = 5 then {1, 2, 3, 7, 9} else {1, 2, 3, 4, 5} : Finset ℕ)
    T ⊆ 𝒜 1 22 \ P.image (fun x => delta + x) ∧
    ∀ F ∈ T.powerset, F.card ≤ 2 →
      (∀ x ∈ T \ F, ∀ y ∈ T \ F, x < y → x + 3 ≤ y) →
      F.card = 2 ∧ (False) := by
  intro delta hd
  dsimp only
  have hc : traceValid 22 delta 2 [0, 1, 3, 5, 6, 8, 11, 12, 13, 15, 18, 20] (if delta = 2 then [4, 6, 9, 11, 16, 18] else if delta = 3 then [1, 2, 5, 7, 10, 12] else if delta = 4 then [1, 2, 3, 6, 8] else if delta = 5 then [1, 2, 3, 7, 9] else [1, 2, 3, 4, 5])
      (if delta = 2 then [] else []) = true := by
    obtain ⟨hlo, hhi⟩ := 𝒝.mp hd
    norm_num at hhi
    interval_cases delta <;> decide +kernel
  have hh := trace_from_list 22 delta 2 [0, 1, 3, 5, 6, 8, 11, 12, 13, 15, 18, 20] (if delta = 2 then [4, 6, 9, 11, 16, 18] else if delta = 3 then [1, 2, 5, 7, 10, 12] else if delta = 4 then [1, 2, 3, 6, 8] else if delta = 5 then [1, 2, 3, 7, 9] else [1, 2, 3, 4, 5])
    (if delta = 2 then [] else []) hc
  simp only [𝒪, 𝒭, apply_ite 𝒷] at hh
  refine ⟨hh.1, ?_⟩
  intro F hF hcard hspace
  obtain ⟨hcount, hallowed⟩ := hh.2 F hF hcard hspace
  refine ⟨hcount, ?_⟩
  simpa using hallowed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
def equality_certificate_4_22 :
    ∀ Y ∈ (𝒜 2 (22 / 2 - 1)).powerset,
    let P := ({0, 1, 22 / 2} : Finset ℕ) ∪ Y ∪
      ((𝒜 2 (22 / 2 - 1) \ Y).image (fun x => 22 - x))
    if (∀ t ∈ 𝒣 (22 + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card) ∧
      (2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P)) ∧ (𝒜 1 22 \ restrictedSumset P).card = 3 then
    ∀ delta ∈ 𝒜 2 (22 + 1),
    let Q := 𝒜 1 22 \ P.image (fun x => delta + x)
    ∀ e ∈ 𝒣 3, ∀ E ∈ Q.powersetCard e,
    (∀ x ∈ Q \ E, ∀ y ∈ Q \ E, x < y → x + 3 ≤ y) →
      False
    else True := by
  intro Y hY
  dsimp only
  split_ifs with hvalid
  have hcover := equality_prefix_cover_4_22 Y hY hvalid
  rcases hcover with rfl | rfl
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 22 / 2} : Finset ℕ) ∪ {2, 5, 6, 7} ∪
        ((𝒜 2 (22 / 2 - 1) \ {2, 5, 6, 7}).image (fun x => 22 - x)) = {0, 1, 2, 5, 6, 7, 11, 12, 13, 14, 18, 19} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 2 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_4_22_0 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 2 _ ht.1 hEc hs ht.2
  · intro delta hdelta e he E hE hs
    have hP : ({0, 1, 22 / 2} : Finset ℕ) ∪ {3, 5, 6, 8} ∪
        ((𝒜 2 (22 / 2 - 1) \ {3, 5, 6, 8}).image (fun x => 22 - x)) = {0, 1, 3, 5, 6, 8, 11, 12, 13, 15, 18, 20} := by decide
    simp only [hP] at hE hs ⊢
    have hEc : E.card ≤ 2 := by
      have hec := (𝒥.mp hE).2
      have hei := 𝒡.mp he
      omega
    have ht := equality_trace_4_22_1 delta hdelta
    simpa only [eq_self] using spacing_trace _ E _ 2 _ ht.1 hEc hs ht.2

set_option maxHeartbeats 2000000 in
def equality_patterns (h b delta : ℕ) (P E Y : Finset ℕ)
    (hconfig : (h, b) ∈ ({(2, 4), (2, 6), (2, 8), (2, 10), (3, 6), (3, 8), (3, 10), (3, 12), (3, 14), (3, 16), (4, 14), (4, 16), (4, 18), (4, 20), (4, 22)} : Finset (ℕ × ℕ)))
    (hY : Y ⊆ 𝒜 2 (b / 2 - 1))
    (hP : P = {0, 1, b / 2} ∪ Y ∪ ((𝒜 2 (b / 2 - 1) \ Y).image (fun x => b - x)))
    (hdense : ∀ t ∈ 𝒣 (b + 1), t + 2 ≤ 2 * (P ∩ 𝒜 0 t).card)
    (hbad : if h = 2 then 2 ∈ P else 2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P))
    (hholes : (𝒜 1 b \ restrictedSumset P).card = h - 1)
    (hdelta : delta ∈ 𝒜 2 (b + 1))
    (hE : E ⊆ 𝒜 1 b \ P.image (fun x => delta + x))
    (hEc : E.card ≤ h - 2)
    (hspace : ∀ x ∈ (𝒜 1 b \ P.image (fun x => delta + x)) \ E,
      ∀ y ∈ (𝒜 1 b \ P.image (fun x => delta + x)) \ E, x < y → x + 3 ≤ y) :
    delta = 2 ∧ (h, b, P, E) ∈ ({(2, 4, {0, 1, 2}, ∅),
        (2, 6, {0, 1, 2, 3}, ∅),
        (2, 8, {0, 1, 2, 4, 5}, ∅),
        (3, 10, {0, 1, 2, 5, 6, 7}, {5}),
        (3, 10, {0, 1, 2, 5, 6, 7}, {6}),
        (3, 10, {0, 1, 3, 5, 6, 8}, {4}),
        (3, 10, {0, 1, 3, 5, 6, 8}, {6}),
        (3, 12, {0, 1, 2, 5, 6, 8, 9}, {5}),
        (3, 12, {0, 1, 2, 5, 6, 8, 9}, {6}),
        (3, 14, {0, 1, 2, 5, 7, 8, 10, 11}, {6})} : Finset (ℕ × ℕ × Finset ℕ × Finset ℕ)) := by
  simp only [𝒩, 𝒦, Prod.mk.injEq] at hconfig
  rcases hconfig with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hh := equality_certificate_2_4 Y (𝒨.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (𝒡.mpr (by omega)) E
      (𝒥.mpr ⟨hE, rfl⟩) hspace
    refine ⟨hr.1, ?_⟩
    rcases hr.2 with ⟨rfl, rfl⟩ <;> decide
  · have hh := equality_certificate_2_6 Y (𝒨.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (𝒡.mpr (by omega)) E
      (𝒥.mpr ⟨hE, rfl⟩) hspace
    refine ⟨hr.1, ?_⟩
    rcases hr.2 with ⟨rfl, rfl⟩ <;> decide
  · have hh := equality_certificate_2_8 Y (𝒨.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (𝒡.mpr (by omega)) E
      (𝒥.mpr ⟨hE, rfl⟩) hspace
    refine ⟨hr.1, ?_⟩
    rcases hr.2 with ⟨rfl, rfl⟩ <;> decide
  · have hh := equality_certificate_2_10 Y (𝒨.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (𝒡.mpr (by omega)) E
      (𝒥.mpr ⟨hE, rfl⟩) hspace
    exact False.elim hr
  · have hh := equality_certificate_3_6 Y (𝒨.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P) := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (𝒡.mpr (by omega)) E
      (𝒥.mpr ⟨hE, rfl⟩) hspace
    exact False.elim hr
  · have hh := equality_certificate_3_8 Y (𝒨.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P) := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (𝒡.mpr (by omega)) E
      (𝒥.mpr ⟨hE, rfl⟩) hspace
    exact False.elim hr
  · have hh := equality_certificate_3_10 Y (𝒨.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P) := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (𝒡.mpr (by omega)) E
      (𝒥.mpr ⟨hE, rfl⟩) hspace
    refine ⟨hr.1, ?_⟩
    rcases hr.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · have hh := equality_certificate_3_12 Y (𝒨.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P) := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (𝒡.mpr (by omega)) E
      (𝒥.mpr ⟨hE, rfl⟩) hspace
    refine ⟨hr.1, ?_⟩
    rcases hr.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · have hh := equality_certificate_3_14 Y (𝒨.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P) := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (𝒡.mpr (by omega)) E
      (𝒥.mpr ⟨hE, rfl⟩) hspace
    refine ⟨hr.1, ?_⟩
    rcases hr.2 with ⟨rfl, rfl⟩ <;> decide
  · have hh := equality_certificate_3_16 Y (𝒨.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P) := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (𝒡.mpr (by omega)) E
      (𝒥.mpr ⟨hE, rfl⟩) hspace
    exact False.elim hr
  · have hh := equality_certificate_4_14 Y (𝒨.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P) := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (𝒡.mpr (by omega)) E
      (𝒥.mpr ⟨hE, rfl⟩) hspace
    exact False.elim hr
  · have hh := equality_certificate_4_16 Y (𝒨.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P) := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (𝒡.mpr (by omega)) E
      (𝒥.mpr ⟨hE, rfl⟩) hspace
    exact False.elim hr
  · have hh := equality_certificate_4_18 Y (𝒨.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P) := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (𝒡.mpr (by omega)) E
      (𝒥.mpr ⟨hE, rfl⟩) hspace
    exact False.elim hr
  · have hh := equality_certificate_4_20 Y (𝒨.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P) := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (𝒡.mpr (by omega)) E
      (𝒥.mpr ⟨hE, rfl⟩) hspace
    exact False.elim hr
  · have hh := equality_certificate_4_22 Y (𝒨.mpr hY)
    dsimp only at hh
    rw [← hP] at hh
    have hbad' : 2 ∈ P ∨ (3 ∈ P ∧ 4 ∉ P ∧ 5 ∈ P) := by simpa using hbad
    rw [if_pos ⟨hdense, hbad', hholes⟩] at hh
    have hr := hh delta hdelta E.card (𝒡.mpr (by omega)) E
      (𝒥.mpr ⟨hE, rfl⟩) hspace
    exact False.elim hr

end H3Proof

namespace H3Proof

open OMA.S_arxiv_2608_04760
open OMA.R_arxiv_2608_04760_R2 (add_mem_restrictedSumset)

def adjacent_first_present (C : Finset ℕ) (n b d u : ℕ) (hn : 2 ≤ n)
    (h0 : 0 ∈ C)
    (hdense : ∀ t ≤ 2 * n - 2, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card)
    (hb : 0 < b) (hbd : b < d) (hdN : d ≤ 2 * n - 2)
    (hu : 1 ≤ u) (hub : u + 1 ≤ b)
    (hbmiss : b ∉ restrictedSumset C) (hdmiss : d ∉ restrictedSumset C)
    (htmiss : 2 * n - 2 + u ∉ restrictedSumset C)
    (ht1miss : 2 * n - 2 + u + 1 ∉ restrictedSumset C) :
    2 * n - 1 ∈ restrictedSumset C := by
  have hh := adjacent_structure C n b d u hn h0 hdense hb hbd hdN hu hub hbmiss hdmiss htmiss ht1miss
  have hbi := prefix_missing C (2 * n - 2) b h0 hdense hb (by omega) hbmiss
  apply interval_restricted_mem C (b + 1) (3 * (b / 2) + 1) (2 * n - 1) hh.2.2.2.2
  · omega
  · omega

def high_count_of_spacing (C : Finset ℕ) (N b : ℕ)
    (hs : ∀ u v, 1 ≤ u → u < v → v ≤ b → N + u ∉ restrictedSumset C →
      N + v ∉ restrictedSumset C → u + 3 ≤ v) :
    (2 * b) / 3 ≤ ((𝒜 1 b).filter (fun u => N + u ∈ restrictedSumset C)).card := by
  let B := (𝒜 1 b).filter (fun u => N + u ∉ restrictedSumset C)
  have hB (u : ℕ) (hu : u ∈ B) : 1 ≤ u ∧ u ≤ b ∧ N + u ∉ restrictedSumset C := by
    obtain ⟨huI, huR⟩ := 𝒠.mp hu
    exact ⟨(𝒝.mp huI).1, (𝒝.mp huI).2, huR⟩
  have hc := spaced_card B b (fun u hu => ⟨(hB u hu).1, (hB u hu).2.1⟩) (by
    intro u hu v hv huv
    exact hs u v (hB u hu).1 huv (hB v hv).2.1 (hB u hu).2.2 (hB v hv).2.2)
  have hp := 𝓴
    (s := 𝒜 1 b) (p := fun u => N + u ∈ restrictedSumset C)
  rw [𝓈] at hp
  change _ + B.card = b + 1 - 1 at hp
  omega

def two_holes_bad_initial (C : Finset ℕ) (n l : ℕ) (hn : 5 ≤ n) (hc : C.card = n)
    (hNl : 2 * n ≤ l) (hbound : ∀ x ∈ C, x ≤ 2 * n - 3)
    (hfirst : 2 * n - 1 ∉ restrictedSumset C)
    (h2 : 2 ∉ C) (h3 : 3 ∈ C) (h5 : 5 ∈ C)
    (hout : ((restrictedSumset C \ C.image (fun x => l + x)).filter
      (fun s => 2 * n - 2 < s)).card = 0) : False := by
  have hlast : 2 * n - 3 ∈ C := by
    apply (odd_high_reflection C n (by omega) hc hbound hfirst (2 * n - 3) (by omega)).mpr
    have he : 2 * n - 1 - (2 * n - 3) = 2 := by omega
    rwa [he]
  have hs : 2 * n ∈ restrictedSumset C := by
    have hh := add_mem_restrictedSumset h3 hlast (by omega)
    have he : 3 + (2 * n - 3) = 2 * n := by omega
    exact he ▸ hh
  have hsT : 2 * n ∈ C.image (fun x => l + x) := by
    by_contra hh
    have hpos : 0 < ((restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => 2 * n - 2 < s)).card := 𝒶.mpr ⟨2 * n, 𝒠.mpr
      ⟨𝒤.mpr ⟨hs, hh⟩, by omega⟩⟩
    omega
  obtain ⟨x, hx, he⟩ := 𝒞.mp hsT
  have hl : l = 2 * n := by omega
  have hm := missing_if_no_outside C (2 * n - 2) l 2 4 (by omega) (by omega) (by
    intro hh
    obtain ⟨x, hx, he⟩ := 𝒞.mp hh
    have he' : x = 2 := by omega
    exact h2 (he' ▸ hx)) hout
  have hh := add_mem_restrictedSumset h5 hlast (by omega)
  have he' : 5 + (2 * n - 3) = 2 * n - 2 + 4 := by omega
  exact hm (he' ▸ hh)

def equality_parameters (h b : ℕ) (hh : 2 ≤ h) (hb : b % 2 = 0)
    (hpow : 2 ^ h ≤ b + 2) (hbound : b / 6 ≤ h - 1) (h2 : h = 2 → 4 ≤ b) :
    (h, b) ∈ ({(2,4),(2,6),(2,8),(2,10),
      (3,6),(3,8),(3,10),(3,12),(3,14),(3,16),
      (4,14),(4,16),(4,18),(4,20),(4,22)} : Finset (ℕ × ℕ)) := by
  have hlt : h < 5 := by
    by_contra hn
    have hp := power_linear h (by omega)
    omega
  have hcases : h = 2 ∨ h = 3 ∨ h = 4 := by omega
  rcases hcases with rfl | rfl | rfl
  all_goals
    norm_num at hpow
    simp only [𝒩, 𝒦, Prod.mk.injEq]
    norm_num
    omega

end H3Proof

namespace H3Proof

open OMA.S_arxiv_2608_04760
open OMA.R_arxiv_2608_04760_R2 (add_mem_restrictedSumset)

set_option maxHeartbeats 2000000 in
def strict_equality_reduction (C : Finset ℕ) (n l : ℕ) (hn : 3 ≤ n) (hc : C.card = n)
    (h0 : 0 ∈ C) (hl : l ∉ C) (hNl : 2 * n ≤ l)
    (hdense : ∀ t ≤ 2 * n - 2, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card)
    (heq : (restrictedSumset (insert l C)).card = 3 * n - 4)
    (hbad : 2 ∈ C ∨ (3 ∈ C ∧ 4 ∉ C ∧ 5 ∈ C)) :
    ∃ h b : ℕ, ∃ P E : Finset ℕ,
      l = 2 * n ∧ 2 * b + 2 ≤ 2 * n - 2 ∧ C ∩ 𝒜 0 b = P ∧
      (𝒜 1 (2 * n - 2) \ restrictedSumset C).card = h ∧
      ((restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => 2 * n - 2 < s)).card + 2 = h ∧
      b ∉ restrictedSumset C ∧
      (∀ u ∈ E, 2 * n - 2 + u ∈ ((restrictedSumset C \ C.image (fun x => l + x)).filter
        (fun s => 2 * n - 2 < s))) ∧
      (∀ u, 1 ≤ u → u ≤ b → u ∉ P.image (fun x => 2 + x) → u ∉ E →
        2 * n - 2 + u ∉ restrictedSumset C) ∧
      (h, b, P, E) ∈ ({(2,4,{0,1,2},∅),(2,6,{0,1,2,3},∅),(2,8,{0,1,2,4,5},∅),
        (3,10,{0,1,2,5,6,7},{5}),(3,10,{0,1,2,5,6,7},{6}),
        (3,10,{0,1,3,5,6,8},{4}),(3,10,{0,1,3,5,6,8},{6}),
        (3,12,{0,1,2,5,6,8,9},{5}),(3,12,{0,1,2,5,6,8,9},{6}),
        (3,14,{0,1,2,5,7,8,10,11},{6})} : Finset (ℕ × ℕ × Finset ℕ × Finset ℕ)) := by
  classical
  let B := 𝒜 1 (2 * n - 2) \ restrictedSumset C
  let H := (restrictedSumset C \ C.image (fun x => l + x)).filter (fun s => 2 * n - 2 < s)
  have hcount := outside_partition_count C (2 * n - 2) l hl (by omega)
  change (restrictedSumset (insert l C)).card + B.card = 2 * n - 2 + C.card + H.card at hcount
  have hH : H.card + 2 = B.card := by omega
  have hBc : 2 ≤ B.card := by omega
  have hB (x : ℕ) (hx : x ∈ B) : 0 < x ∧ x ≤ 2 * n - 2 ∧ x ∉ restrictedSumset C := by
    obtain ⟨hxI, hxS⟩ := 𝒤.mp hx
    have hi := 𝒝.mp hxI
    exact ⟨by omega, hi.2, hxS⟩
  have hne : B.Nonempty := 𝒶.mp               (by omega)
  let d := B.max' hne
  have hdB : d ∈ B := B.max'_mem hne
  have hdi := hB d hdB
  let F := B.erase d
  have hFc : F.card = B.card - 1 := 𝒱 hdB
  have hFne : F.Nonempty := 𝒶.mp (by omega)
  let b := F.max' hFne
  have hbF : b ∈ F := F.max'_mem hFne
  have hbB : b ∈ B := 𝒧 hbF
  have hbi := hB b hbB
  have hbd : b < d := by
    have hle := B.le_max' b hbB
    have hne := 𝒯 hbF
    omega
  have hbinfo := prefix_missing C (2 * n - 2) b h0 hdense hbi.1 hbi.2.1 hbi.2.2
  have hdinfo := prefix_missing C (2 * n - 2) d h0 hdense hdi.1 hdi.2.1 hdi.2.2
  have hbdspace := missing_spacing C (2 * n - 2) b d h0 hdense hbi.1 hbd hdi.2.1 hbi.2.2 hdi.2.2
  have h1 := one_mem_of_density C n (by omega) h0 hdense
  have hbound := density_support C n (by omega) hc hdense
  let delta := l - (2 * n - 2)
  have hdelta : 2 ≤ delta := by dsimp [delta]; omega
  have hleq : l = 2 * n - 2 + delta := by dsimp [delta]; omega
  have hfirst (hh : B.card = 2) : 2 * n - 1 ∉ restrictedSumset C := by
    have hzero : H.card = 0 := by omega
    have hm := missing_if_no_outside C (2 * n - 2) l delta 1 hleq (by omega) (by
      intro ht
      obtain ⟨x, hx, he⟩ := 𝒞.mp ht
      omega) hzero
    have he : 2 * n - 2 + 1 = 2 * n - 1 := by omega
    rwa [he] at hm
  have hbad2 (hh : B.card = 2) : 2 ∈ C := by
    by_contra h2
    obtain ⟨h3, h4, h5⟩ := hbad.resolve_left h2
    have h6 := add_mem_restrictedSumset h1 h5 (by decide : (1 : ℕ) ≠ 5)
    have hd6 : d ≠ 6 := fun he => hdi.2.2 (he.symm ▸ h6)
    have hn5 : 5 ≤ n := by omega
    exact two_holes_bad_initial C n l hn5 hc hNl hbound (hfirst hh) h2 h3 h5 (by change H.card = 0; omega)
  have hnoadj (u : ℕ) (hu : 1 ≤ u) (hub : u + 1 ≤ b)
      (hm1 : 2 * n - 2 + u ∉ restrictedSumset C)
      (hm2 : 2 * n - 2 + u + 1 ∉ restrictedSumset C) : False := by
    by_cases hh : B.card = 2
    · exact hfirst hh (adjacent_first_present C n b d u (by omega) h0 hdense hbi.1 hbd hdi.2.1 hu hub hbi.2.2 hdi.2.2 hm1 hm2)
    · have hcb := 𝒱 hbF
      obtain ⟨a, ha⟩ := 𝒶.mp (by omega : 0 < (F.erase b).card)
      have haF := 𝒧 ha
      have hai := hB a (𝒧 haF)
      have hab : a < b := by
        have hle := F.le_max' a haF
        have hne := 𝒯 ha
        omega
      exact no_adjacent C n a b d u (by omega) h0 hdense hai.1 hab hbd hdi.2.1 hu hub
        hai.2.2 hbi.2.2 hdi.2.2 hm1 hm2
  have hspacing : ∀ u v, 1 ≤ u → u < v → v ≤ b →
      2 * n - 2 + u ∉ restrictedSumset C → 2 * n - 2 + v ∉ restrictedSumset C → u + 3 ≤ v := by
    intro u v hu huv hvb huM hvM
    by_contra hh
    have hv : v = u + 1 ∨ v = u + 2 := by omega
    rcases hv with rfl | rfl
    · exact hnoadj u hu hvb huM (by simpa only [𝓘] using hvM)
    · exact no_distance_two C n b d u (by omega) h0 hdense hbi.1 hbd hdi.2.1 hu hvb
        hbi.2.2 hdi.2.2 huM (by simpa only [𝓘] using hvM)
  have hhigh := high_count_of_spacing C (2 * n - 2) b hspacing
  have hthree := count_three_regions C n b l hc hl hNl hbinfo.1 hbinfo.2.2.2.1 hhigh
  change 3 * n + b / 6 ≤ (restrictedSumset (insert l C)).card + B.card + 3 at hthree
  have hsmall : b / 6 ≤ B.card - 1 := by omega
  have hpow : 2 ^ B.card ≤ b + 2 := by
    have hp := doubling_card_bound F b (by
      intro x hx
      have hxi := hB x (𝒧 hx)
      have hpar := (prefix_missing C (2 * n - 2) x h0 hdense hxi.1 hxi.2.1 hxi.2.2).1
      exact ⟨by omega, F.le_max' x hx⟩) (by
      intro x hx y hy hxy
      have hxi := hB x (𝒧 hx)
      have hyi := hB y (𝒧 hy)
      exact missing_spacing C (2 * n - 2) x y h0 hdense hxi.1 hxy hyi.2.1 hxi.2.2 hyi.2.2)
    have he : F.card + 1 = B.card := by omega
    rwa [he] at hp
  have hconfig := equality_parameters B.card b hBc hbinfo.1 hpow hsmall (by
    intro hh
    have h2 := hbad2 hh
    have h2sum := add_mem_restrictedSumset h0 h2 (by decide : (0 : ℕ) ≠ 2)
    have hb2 : b ≠ 2 := by intro he; exact hbi.2.2 (by simpa only [he, 𝓭] using h2sum)
    omega)
  have hnum : 4 ≤ b ∧ 2 * B.card ≤ b ∧ (B.card ≠ 2 → 6 ≤ b) := by
    simp only [𝒩, 𝒦, Prod.mk.injEq] at hconfig
    omega
  have hdeltaHi : delta ≤ b + 1 := by
    by_contra hh
    let D := (𝒜 1 b).filter (fun u => 2 * n - 2 + u ∈ restrictedSumset C)
    have he : D \ C.image (fun x => delta + x) = D := by
      apply Finset.Subset.antisymm 𝔪
      intro u hu
      refine 𝒤.mpr ⟨hu,?_⟩
      intro ht
      have hui := 𝒝.mp (𝒠.mp hu).1
      obtain ⟨x, hx, he⟩ := 𝒞.mp ht
      omega
    have hout := offset_outside_card C D (2 * n - 2) l delta hleq (by
      intro u hu
      obtain ⟨huI, huS⟩ := 𝒠.mp hu
      exact ⟨(𝒝.mp huI).1, huS⟩)
    rw [he] at hout
    change D.card ≤ H.card at hout
    change 2 * b / 3 ≤ D.card at hhigh
    omega
  let P := C ∩ 𝒜 0 b
  let Q := 𝒜 1 b \ P.image (fun x => delta + x)
  let E := Q.filter (fun u => 2 * n - 2 + u ∈ restrictedSumset C)
  have hQ (u : ℕ) (hu : u ∈ Q) : 1 ≤ u ∧ u ≤ b ∧ u ∉ C.image (fun x => delta + x) := by
    obtain ⟨huI, huT⟩ := 𝒤.mp hu
    have hi := 𝒝.mp huI
    refine ⟨hi.1, hi.2, ?_⟩
    intro ht
    obtain ⟨x, hx, he⟩ := 𝒞.mp ht
    have hxP : x ∈ P := 𝒢.mpr ⟨hx, 𝒝.mpr (by omega)⟩
    exact huT (𝒞.mpr ⟨x, hxP, he⟩)
  have hEout : ∀ u ∈ E, 2 * n - 2 + u ∈ H := by
    intro u hu
    obtain ⟨huQ, huS⟩ := 𝒠.mp hu
    have hi := hQ u huQ
    exact outside_offset_mem C (2 * n - 2) l delta u hleq hi.1 huS hi.2.2
  have hEc : E.card ≤ B.card - 2 := by
    have hh := 𝓃 (fun u => 2 * n - 2 + u) hEout (by
      intro x hx y hy he
      change 2 * n - 2 + x = 2 * n - 2 + y at he
      omega)
    omega
  have hEmissing (u : ℕ) (hu : u ∈ Q \ E) : 2 * n - 2 + u ∉ restrictedSumset C := by
    obtain ⟨huQ, huE⟩ := 𝒤.mp hu
    exact fun hs => huE (𝒠.mpr ⟨huQ, hs⟩)
  have hF : F = 𝒜 1 b \ restrictedSumset C := by
    ext x
    constructor
    · intro hx
      have hi := hB x (𝒧 hx)
      exact 𝒤.mpr ⟨𝒝.mpr ⟨by omega, F.le_max' x hx⟩, hi.2.2⟩
    · intro hx
      obtain ⟨hxI, hxS⟩ := 𝒤.mp hx
      have hi := 𝒝.mp hxI
      exact 𝒽.mpr ⟨by omega, 𝒤.mpr
        ⟨𝒝.mpr ⟨hi.1, by omega⟩, hxS⟩⟩
  have hform := reflected_prefix C b hnum.1 hbinfo.1 h0 h1 hbinfo.2.2.1 hbinfo.2.2.2.2
  have hpat := equality_patterns B.card b delta P E (C ∩ 𝒜 2 (b / 2 - 1))
    hconfig 𝓀 hform (by
      intro t ht
      rw [prefix_prefix C b t (by have := 𝒡.mp ht; omega)]
      exact hdense t (by have := 𝒡.mp ht; omega)) (by
      by_cases hh : B.card = 2
      · rw [if_pos hh]
        exact (prefix_membership C P b rfl 2 (by omega)).mp (hbad2 hh)
      · rw [if_neg hh]
        have hb6 := hnum.2.2 hh
        simpa only [← prefix_membership C P b rfl 2 (by omega),
          ← prefix_membership C P b rfl 3 (by omega),
          ← prefix_membership C P b rfl 4 (by omega),
          ← prefix_membership C P b rfl 5 (by omega)] using hbad)
    (by rw [prefix_holes, ← hF]; exact hFc) (𝒝.mpr ⟨hdelta, hdeltaHi⟩)
    (𝓫 _ _) hEc (by
      intro x hx y hy hxy
      have hxi := hQ x (𝒤.mp hx).1
      have hyi := hQ y (𝒤.mp hy).1
      exact hspacing x y hxi.1 hxy hyi.2.1 (hEmissing x hx) (hEmissing y hy))
  refine ⟨B.card, b, P, E, by omega, by omega, rfl, rfl, hH, hbi.2.2, hEout, ?_, hpat.2⟩
  intro u hu hub huT huE
  apply hEmissing u
  refine 𝒤.mpr ⟨𝒤.mpr ⟨𝒝.mpr ⟨hu, hub⟩, ?_⟩, huE⟩
  simpa only [hpat.1] using huT

end H3Proof

namespace H3Proof

open OMA.S_arxiv_2608_04760
open OMA.R_arxiv_2608_04760_R2 (add_mem_restrictedSumset)

def density_force (C D : Finset ℕ) (N t x : ℕ)
    (hdense : ∀ t ≤ N, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card)
    (ht : t ≤ N) (hsmall : 2 * (𝒜 0 t \ insert x D).card < t + 2)
    (hD : ∀ d ∈ D, d ∉ C) : x ∈ C := by
  by_contra hn
  have hsub : C ∩ 𝒜 0 t ⊆ 𝒜 0 t \ insert x D := by
    intro y hy
    obtain ⟨hyC, hyI⟩ := 𝒢.mp hy
    refine 𝒤.mpr ⟨hyI, ?_⟩
    intro hh
    rcases 𝒩.mp hh with rfl | hyD
    · exact hn hyC
    · exact hD y hyD hyC
  have hc := 𝒬 hsub
  have hd := hdense t ht
  omega

def descent_diagonal (C : Finset ℕ) (n t x : ℕ) (hn : 2 ≤ n) (hc : C.card = n)
    (hbound : ∀ a ∈ C, a ≤ 2 * n - 3)
    (hfirst : 2 * n - 1 ∉ restrictedSumset C)
    (hmiss : 2 * n - 2 + t ∉ restrictedSumset C)
    (hx : x ∈ C) (hlo : t ≤ x + 1) (habs : x + 1 - t ∉ C) :
    2 * x = 2 * n - 2 + t := by
  by_contra hnEq
  exact habs (high_descent C n t x hn hc hbound hfirst hmiss hx hlo (hbound x hx) hnEq)

set_option maxHeartbeats 3000000 in
def equality_rows_impossible (C : Finset ℕ) (n h b : ℕ) (P E : Finset ℕ)
    (hn : 3 ≤ n) (hc : C.card = n) (h0 : 0 ∈ C)
    (hdense : ∀ t ≤ 2 * n - 2, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card)
    (hbN : 2 * b + 2 ≤ 2 * n - 2) (hp : C ∩ 𝒜 0 b = P)
    (hholes : (𝒜 1 (2 * n - 2) \ restrictedSumset C).card = h)
    (hout : ((restrictedSumset C \ C.image (fun x => 2 * n + x)).filter
      (fun s => 2 * n - 2 < s)).card + 2 = h)
    (hbmiss : b ∉ restrictedSumset C)
    (hEout : ∀ u ∈ E, 2 * n - 2 + u ∈ ((restrictedSumset C \ C.image
      (fun x => 2 * n + x)).filter (fun s => 2 * n - 2 < s)))
    (hmissing : ∀ u, 1 ≤ u → u ≤ b → u ∉ P.image (fun x => 2 + x) → u ∉ E →
      2 * n - 2 + u ∉ restrictedSumset C)
    (hrow : (h, b, P, E) ∈ ({(2,4,{0,1,2},∅),(2,6,{0,1,2,3},∅),(2,8,{0,1,2,4,5},∅),
      (3,10,{0,1,2,5,6,7},{5}),(3,10,{0,1,2,5,6,7},{6}),
      (3,10,{0,1,3,5,6,8},{4}),(3,10,{0,1,3,5,6,8},{6}),
      (3,12,{0,1,2,5,6,8,9},{5}),(3,12,{0,1,2,5,6,8,9},{6}),
      (3,14,{0,1,2,5,7,8,10,11},{6})} : Finset (ℕ × ℕ × Finset ℕ × Finset ℕ))) : False := by
  have hbound := density_support C n (by omega) hc hdense
  have hnext := after_missing_next C (2 * n - 2) b hdense
  have hzero (hh : h = 2) (u : ℕ) (hu : 0 < u) (hup : u ≤ b + 2)
      (huT : u ∉ P.image (fun x => 2 + x)) : 2 * n - 2 + u ∉ restrictedSumset C := by
    apply missing_if_no_outside C (2 * n - 2) (2 * n) 2 u (by omega) hu
    · intro ht
      exact huT ((offset_translate_iff C P b 2 u hp hup).mp ht |>.2 |> fun h =>
        𝒞.mpr ⟨u - 2, h, by have := (offset_translate_iff C P b 2 u hp hup).mp ht; omega⟩)
    · omega
  simp only [𝒩, 𝒦, Prod.mk.injEq] at hrow
  rcases hrow with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  all_goals
    have hfirst' := hmissing 1 (by decide) (by decide) (by decide) (by decide)
    have hfirst : 2 * n - 1 ∉ restrictedSumset C := by
      have he : 2 * n - 2 + 1 = 2 * n - 1 := by omega
      rwa [he] at hfirst'
    have hpm := prefix_membership C _ _ hp
  · have h3 : 3 ∉ C := by rw [hpm 3 (by decide)]; decide
    have h4 : 4 ∉ C := by rw [hpm 4 (by decide)]; decide
    have h5 := missing_successor C (2 * n - 2) 4 hdense (by omega) (by rw [hp]; decide)
    have hm5 := hzero rfl 5 (by decide) (by decide) (by decide)
    have hm6 := hzero rfl 6 (by decide) (by decide) (by decide)
    have h7 : 7 ∉ C := by
      intro hh
      have hdiag := descent_diagonal C n 5 7 (by omega) hc hbound hfirst hm5 hh (by decide) (by simpa using h3)
      omega
    have h6 : 6 ∈ C := (hnext (by decide) (by omega) (by rw [hp]; decide)).resolve_right h7
    have h8 : 8 ∉ C := by
      intro hh
      have hdiag := descent_diagonal C n 5 8 (by omega) hc hbound hfirst hm5 hh (by decide) (by simpa using h4)
      omega
    have h9 : 9 ∈ C := density_force C {3,4,7,8} (2 * n - 2) 9 9 hdense (by omega) (by decide) (by
      intro x hx
      simp only [𝒩, 𝒦] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    have hdiag := descent_diagonal C n 6 9 (by omega) hc hbound hfirst hm6 h9 (by decide) (by simpa using h4)
    have hn7 : n = 7 := by omega
    have h10 : 10 ∈ C := by
      have hr := odd_high_reflection C n (by omega) hc hbound hfirst 10 (by omega)
      apply hr.mpr
      have he : 2 * n - 1 - 10 = 3 := by omega
      rwa [he]
    have hsub : ({0,1,2,5,6,9,10} : Finset ℕ) ⊆ C := by
      intro x hx
      simp only [𝒩, 𝒦] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact (hpm 1 (by decide)).mpr (by decide)
      · exact (hpm 2 (by decide)).mpr (by decide)
      · exact h5
      · exact h6
      · exact h9
      · exact h10
    have hle := 𝒬 (show
      𝒜 1 (2 * n - 2) \ restrictedSumset C ⊆
        𝒜 1 (2 * n - 2) \ restrictedSumset {0,1,2,5,6,9,10} from by
      intro x hx
      obtain ⟨hxI,hxS⟩ := 𝒤.mp hx
      exact 𝒤.mpr ⟨hxI, fun hh => hxS (restricted_mono hsub hh)⟩)
    have hsmall : (𝒜 1 (2 * n - 2) \ restrictedSumset {0,1,2,5,6,9,10}).card = 1 := by rw [hn7]; decide
    omega
  · have h4 : 4 ∉ C := by rw [hpm 4 (by decide)]; decide
    have h5 : 5 ∉ C := by rw [hpm 5 (by decide)]; decide
    have h6 : 6 ∉ C := by rw [hpm 6 (by decide)]; decide
    have hm6 := hzero rfl 6 (by decide) (by decide) (by decide)
    have hm7 := hzero rfl 7 (by decide) (by decide) (by decide)
    have h9 : 9 ∉ C := by
      intro hh
      have hdiag := descent_diagonal C n 6 9 (by omega) hc hbound hfirst hm6 hh (by decide) (by simpa using h4)
      omega
    have h8 : 8 ∈ C := (hnext (by decide) (by omega) (by rw [hp]; decide)).resolve_right h9
    have h11 : 11 ∉ C := by
      intro hh
      have hdiag := descent_diagonal C n 7 11 (by omega) hc hbound hfirst hm7 hh (by decide) (by simpa using h5)
      omega
    have h10 : 10 ∈ C := density_force C {4,5,6,9,11} (2 * n - 2) 11 10 hdense (by omega) (by decide) (by
      intro x hx
      simp only [𝒩, 𝒦] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
    have hdiag := descent_diagonal C n 6 10 (by omega) hc hbound hfirst hm6 h10 (by decide) (by simpa using h5)
    have hn8 : n = 8 := by omega
    apply h11
    have hr := odd_high_reflection C n (by omega) hc hbound hfirst 11 (by omega)
    apply hr.mpr
    have he : 2 * n - 1 - 11 = 4 := by omega
    rwa [he]
  · have hm5 := hzero rfl 5 (by decide) (by decide) (by decide)
    have h6 : 6 ∉ C := by rw [hpm 6 (by decide)]; decide
    have h7 : 7 ∉ C := by rw [hpm 7 (by decide)]; decide
    rcases hnext (by decide) (by omega) (by rw [hp]; decide) with h10 | h11
    · have hdiag := descent_diagonal C n 5 10 (by omega) hc hbound hfirst hm5 h10 (by decide) (by simpa using h6)
      omega
    · have hdiag := descent_diagonal C n 5 11 (by omega) hc hbound hfirst hm5 h11 (by decide) (by simpa using h7)
      omega
  · have hm10 := hmissing 10 (by decide) (by decide) (by decide) (by decide)
    have h3 : 3 ∉ C := by rw [hpm 3 (by decide)]; decide
    have h4 : 4 ∉ C := by rw [hpm 4 (by decide)]; decide
    rcases hnext (by decide) (by omega) (by rw [hp]; decide) with h12 | h13
    · have hdiag := descent_diagonal C n 10 12 (by omega) hc hbound hfirst hm10 h12 (by decide) (by simpa using h3)
      omega
    · have hdiag := descent_diagonal C n 10 13 (by omega) hc hbound hfirst hm10 h13 (by decide) (by simpa using h4)
      omega
  · have hm5 := hmissing 5 (by decide) (by decide) (by decide) (by decide)
    have h7 : 7 ∈ C := (hpm 7 (by decide)).mpr (by decide)
    have h3 : 3 ∉ C := by rw [hpm 3 (by decide)]; decide
    have hdiag := descent_diagonal C n 5 7 (by omega) hc hbound hfirst hm5 h7 (by decide) (by simpa using h3)
    omega
  · have hm9 := hmissing 9 (by decide) (by decide) (by decide) (by decide)
    have h4 : 4 ∉ C := by rw [hpm 4 (by decide)]; decide
    have h2 : 2 ∉ C := by rw [hpm 2 (by decide)]; decide
    have h10 : 10 ∉ C := by rw [hpm 10 (by decide)]; decide
    have h12 : 12 ∉ C := by
      intro hh
      have hdiag := descent_diagonal C n 9 12 (by omega) hc hbound hfirst hm9 hh (by decide) (by simpa using h4)
      omega
    have h13 : 13 ∈ C := (hnext (by decide) (by omega) (by rw [hp]; decide)).resolve_left h12
    have hm12 : 2 * n - 2 + 12 ∉ restrictedSumset C := by
      intro hs
      have hT : 12 ∉ C.image (fun x => 2 + x) := by
        intro ht
        obtain ⟨x, hx, he⟩ := 𝒞.mp ht
        have hex : x = 10 := by omega
        exact h10 (hex ▸ hx)
      have hout12 := outside_offset_mem C (2 * n - 2) (2 * n) 2 12 (by omega) (by decide) hs hT
      have hout4 := hEout 4 (by simp)
      have hsub : ({2 * n - 2 + 4, 2 * n - 2 + 12} : Finset ℕ) ⊆
          ((restrictedSumset C \ C.image (fun x => 2 * n + x)).filter (fun s => 2 * n - 2 < s)) := by
        simpa only [𝔄, 𝔂] using And.intro hout4 hout12
      have hcard := 𝒬 hsub
      have htwo : ({2 * n - 2 + 4, 2 * n - 2 + 12} : Finset ℕ).card = 2 := by
        rw [𝒳 (by simp only [𝒦]; omega), 𝒿]
      omega
    have hdiag := descent_diagonal C n 12 13 (by omega) hc hbound hfirst hm12 h13 (by decide) (by simpa using h2)
    omega
  · have hm4 := hmissing 4 (by decide) (by decide) (by decide) (by decide)
    have h5 : 5 ∈ C := (hpm 5 (by decide)).mpr (by decide)
    have h2 : 2 ∉ C := by rw [hpm 2 (by decide)]; decide
    have hdiag := descent_diagonal C n 4 5 (by omega) hc hbound hfirst hm4 h5 (by decide) (by simpa using h2)
    omega
  · have hm6 := hmissing 6 (by decide) (by decide) (by decide) (by decide)
    have h8 : 8 ∈ C := (hpm 8 (by decide)).mpr (by decide)
    have h3 : 3 ∉ C := by rw [hpm 3 (by decide)]; decide
    have hdiag := descent_diagonal C n 6 8 (by omega) hc hbound hfirst hm6 h8 (by decide) (by simpa using h3)
    omega
  · have hm5 := hmissing 5 (by decide) (by decide) (by decide) (by decide)
    have h8 : 8 ∈ C := (hpm 8 (by decide)).mpr (by decide)
    have h4 : 4 ∉ C := by rw [hpm 4 (by decide)]; decide
    have hdiag := descent_diagonal C n 5 8 (by omega) hc hbound hfirst hm5 h8 (by decide) (by simpa using h4)
    omega
  · have hm5 := hmissing 5 (by decide) (by decide) (by decide) (by decide)
    have h7 : 7 ∈ C := (hpm 7 (by decide)).mpr (by decide)
    have h3 : 3 ∉ C := by rw [hpm 3 (by decide)]; decide
    have hdiag := descent_diagonal C n 5 7 (by omega) hc hbound hfirst hm5 h7 (by decide) (by simpa using h3)
    omega

end H3Proof

namespace H3Proof

open OMA.S_arxiv_2608_04760
open OMA.R_arxiv_2608_04760_R2 (add_mem_restrictedSumset)

def strict_equality_initial (C : Finset ℕ) (n l : ℕ) (hn : 3 ≤ n) (hc : C.card = n)
    (h0 : 0 ∈ C) (hl : l ∉ C) (hNl : 2 * n ≤ l)
    (hdense : ∀ t ≤ 2 * n - 2, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card)
    (heq : (restrictedSumset (insert l C)).card = 3 * n - 4) :
    4 ≤ n ∧ 2 ∉ C ∧ 3 ∈ C ∧ 4 ∈ C := by
  have hnotbad : ¬(2 ∈ C ∨ (3 ∈ C ∧ 4 ∉ C ∧ 5 ∈ C)) := by
    intro hh
    obtain ⟨h,b,P,E,hell,hbN,hp,hholes,hout,hbmiss,hEout,hmissing,hrow⟩ :=
      strict_equality_reduction C n l hn hc h0 hl hNl hdense heq hh
    subst l
    exact equality_rows_impossible C n h b P E hn hc h0 hdense hbN hp hholes hout hbmiss hEout hmissing hrow
  have h2 : 2 ∉ C := fun hh => hnotbad (Or.inl hh)
  have h3 : 3 ∈ C := density_force C {2} (2 * n - 2) 3 3 hdense (by omega) (by decide) (by simpa using h2)
  have h1 := one_mem_of_density C n (by omega) h0 hdense
  have hcB := outside_partition_count C (2 * n - 2) l hl (by omega)
  have hBc : 2 ≤ (𝒜 1 (2 * n - 2) \ restrictedSumset C).card := by omega
  have hn4 : 4 ≤ n := by
    by_contra hh
    have hn3 : n = 3 := by omega
    have hs1 : 1 ∈ restrictedSumset C := by simpa using add_mem_restrictedSumset h0 h1 (by decide : (0 : ℕ) ≠ 1)
    have hs3 : 3 ∈ restrictedSumset C := by simpa using add_mem_restrictedSumset h0 h3 (by decide : (0 : ℕ) ≠ 3)
    have hs4 : 4 ∈ restrictedSumset C := by simpa using add_mem_restrictedSumset h1 h3 (by decide : (1 : ℕ) ≠ 3)
    have hsub : 𝒜 1 (2 * n - 2) \ restrictedSumset C ⊆ {2} := by
      intro x hx
      obtain ⟨hxI, hxS⟩ := 𝒤.mp hx
      have hi := 𝒝.mp hxI
      have hnx1 : x ≠ 1 := fun he => hxS (he.symm ▸ hs1)
      have hnx3 : x ≠ 3 := fun he => hxS (he.symm ▸ hs3)
      have hnx4 : x ≠ 4 := fun he => hxS (he.symm ▸ hs4)
      exact 𝒦.mpr (by omega)
    have hsmall := 𝒬 hsub
    rw [𝒿] at hsmall
    omega
  refine ⟨hn4,h2,h3,?_⟩
  by_contra h4
  have h5 : 5 ∈ C := density_force C {2,4} (2 * n - 2) 5 5 hdense (by omega) (by decide) (by
    intro x hx
    simp only [𝒩, 𝒦] at hx
    rcases hx with rfl | rfl <;> assumption)
  exact hnotbad (Or.inr ⟨h3,h4,h5⟩)

end H3Proof

namespace H3Proof

open OMA.S_arxiv_2608_04760
open OMA.R_arxiv_2608_04760_R2 (add_mem_restrictedSumset)

def density_from_odd (C : Finset ℕ) (n : ℕ) (hn : 2 ≤ n) (h0 : 0 ∈ C)
    (hodd : ∀ i, 1 ≤ i → i ≤ n - 1 → i + 1 ≤ (C ∩ 𝒜 0 (2 * i - 1)).card) :
    ∀ t ≤ 2 * n - 2, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card := by
  intro t ht
  by_cases hz : t = 0
  · subst t
    simp [h0]
  · let i := (t + 1) / 2
    have hi1 : 1 ≤ i := by dsimp [i]; omega
    have hin : i ≤ n - 1 := by dsimp [i]; omega
    have hi := hodd i hi1 hin
    have hsub : C ∩ 𝒜          0 (2 * i - 1) ⊆ C ∩ 𝒜          0 t := by
      intro x hx
      obtain ⟨hxC,hxI⟩ := 𝒢.mp hx
      have hxi := 𝒝.mp hxI
      exact 𝒢.mpr ⟨hxC,𝒝.mpr (by dsimp [i] at hxi; omega)⟩
    have hc := 𝒬 hsub
    dsimp [i] at hi hc
    omega

set_option maxHeartbeats 1000000 in
def last_density_failure (C : Finset ℕ) (n : ℕ) (hn : 3 ≤ n) (hc : C.card = n)
    (h0 : 0 ∈ C) (hbound : ∀ x ∈ C, x ≤ 2 * n - 3)
    (hfail : ¬∀ t ≤ 2 * n - 2, t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card) :
    ∃ r, 1 ≤ r ∧ r ≤ n - 2 ∧ (C ∩ 𝒜 0 (2 * r - 1)).card = r ∧
      2 * r ∈ C ∧ 2 * r + 1 ∈ C ∧
      ∀ t, 2 * r + 1 ≤ t → t ≤ 2 * n - 2 → t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card := by
  classical
  let B := (𝒜 1 (n - 1)).filter (fun i => (C ∩ 𝒜 0 (2 * i - 1)).card ≤ i)
  have hne : B.Nonempty := by
    by_contra he
    apply hfail
    apply density_from_odd C n (by omega) h0
    intro i hi hin
    by_contra hh
    exact he ⟨i, 𝒠.mpr ⟨𝒝.mpr ⟨hi,hin⟩,by omega⟩⟩
  let r := B.max' hne
  have hrB : r ∈ B := B.max'_mem hne
  obtain ⟨hrI,hrbad⟩ := 𝒠.mp hrB
  obtain ⟨hr1,hrn⟩ := 𝒝.mp hrI
  have hrn2 : r ≤ n - 2 := by
    have hfull : C ∩ 𝒜 0 (2 * (n - 1) - 1) = C := by
      apply 𝔈.mpr
      intro x hx
      have hh := hbound x hx
      exact 𝒝.mpr (by omega)
    by_contra hh
    have he : r = n - 1 := by omega
    rw [he,hfull,hc] at hrbad
    omega
  have hodd (i : ℕ) (hir : r < i) (hin : i ≤ n - 1) :
      i + 1 ≤ (C ∩ 𝒜 0 (2 * i - 1)).card := by
    by_contra hh
    have hiB : i ∈ B := 𝒠.mpr ⟨𝒝.mpr ⟨by omega,hin⟩,by omega⟩
    have hle := B.le_max' i hiB
    omega
  have hlate (t : ℕ) (htlo : 2 * r + 1 ≤ t) (hthi : t ≤ 2 * n - 2) :
      t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card := by
    let i := (t + 1) / 2
    have hi := hodd i (by dsimp [i]; omega) (by dsimp [i]; omega)
    have hsub : C ∩ 𝒜 0 (2 * i - 1) ⊆ C ∩ 𝒜 0 t := by
      intro x hx
      obtain ⟨hxC,hxI⟩ := 𝒢.mp hx
      have hxi := 𝒝.mp hxI
      exact 𝒢.mpr ⟨hxC,𝒝.mpr (by dsimp [i] at hxi; omega)⟩
    have hcc := 𝒬 hsub
    dsimp [i] at hi hcc
    omega
  have hnext := hodd (r + 1) (by omega) (by omega)
  have he : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
  rw [he] at hnext
  have hsplit := prefix_split C (2 * r - 1) (2 * r + 1) (by omega)
  have he' : 2 * r - 1 + 1 = 2 * r := by omega
  rw [he'] at hsplit
  have hsub : C ∩ 𝒜          (2 * r) (2 * r + 1) ⊆ {2 * r, 2 * r + 1} := by
    intro x hx
    have hi := 𝒝.mp (𝒢.mp hx).2
    simp only [𝒩, 𝒦]
    omega
  have htwo : ({2 * r,2 * r + 1} : Finset ℕ).card = 2 := by simp
  have hle := 𝒬 hsub
  have hEq : C ∩ 𝒜          (2 * r) (2 * r + 1) = {2 * r,2 * r + 1} := 𝒾                              hsub (by omega)
  refine ⟨r,hr1,hrn2,by omega,?_,?_,hlate⟩
  · exact (𝒢.mp                (hEq.symm ▸ (show 2 * r ∈ ({2 * r,2 * r + 1} : Finset ℕ) by simp))).1
  · exact (𝒢.mp                (hEq.symm ▸ (show 2 * r + 1 ∈ ({2 * r,2 * r + 1} : Finset ℕ) by simp))).1

end H3Proof

namespace H3Proof

open OMA.S_arxiv_2608_04760
open OMA.R_arxiv_2608_04760_R2 (add_mem_restrictedSumset)

def tail_density (C : Finset ℕ) (n r : ℕ) (hr : 1 ≤ r) (hrn : r + 2 ≤ n)
    (hc : C.card = n) (hp : (C ∩ 𝒜 0 (2 * r - 1)).card = r)
    (hx : 2 * r ∈ C)
    (hlate : ∀ t, 2 * r + 1 ≤ t → t ≤ 2 * n - 2 → t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card) :
    let D := (C.filter (fun a => 2 * r ≤ a)).image (fun a => a - 2 * r)
    D.card = n - r ∧ 0 ∈ D ∧
      ∀ t ≤ 2 * (n - r) - 2, t + 2 ≤ 2 * (D ∩ 𝒜 0 t).card := by
  classical
  let T := C.filter (fun a => 2 * r ≤ a)
  let D := T.image (fun a => a - 2 * r)
  have hT (a : ℕ) (ha : a ∈ T) : a ∈ C ∧ 2 * r ≤ a := 𝒠.mp ha
  have hinj : 𝔆 (fun a => a - 2 * r) (↑T : Set ℕ) := by
    intro a ha b hb he
    have hi := hT a ha
    have hj := hT b hb
    change a - 2 * r = b - 2 * r at he
    omega
  have hsplit : C = (C ∩ 𝒜 0 (2 * r - 1)) ∪ T := by
    ext a
    constructor
    · intro ha
      by_cases hsmall : a ≤ 2*r-1
      · exact 𝓎 _ (𝒢.mpr ⟨ha,𝒝.mpr (by omega)⟩)
      · exact 𝓁 _ (𝒠.mpr ⟨ha,by omega⟩)
    · intro ha
      rcases 𝒺.mp ha with hh | hh
      · exact (𝒢.mp hh).1
      · exact (𝒠.mp hh).1
  have hdis : Disjoint (C ∩ 𝒜 0 (2 * r - 1)) T := by
    rw [𝓅]
    intro a ha hb
    have hi := 𝒝.mp (𝒢.mp ha).2
    have hj := hT a hb
    omega
  have hTc : T.card = n - r := by
    have hh := congrArg 𝔝 hsplit
    rw [𝒼 hdis,hp,hc] at hh
    omega
  have hDc : D.card = n - r := by rw [𝒰 hinj,hTc]
  have hD0 : 0 ∈ D := 𝒞.mpr                ⟨2*r,𝒠.mpr                 ⟨hx,by omega⟩,by omega⟩
  refine ⟨hDc,hD0,?_⟩
  intro t ht
  change t + 2 ≤ 2 * (D ∩ 𝒜 0 t).card
  by_cases ht0 : t = 0
  · subst t
    simp [hD0]
  have heq : D ∩ 𝒜 0 t = (C ∩ 𝒜 (2 * r) (2 * r + t)).image (fun a => a - 2 * r) := by
    ext a
    constructor
    · intro ha
      obtain ⟨haD,haI⟩ := 𝒢.mp ha
      obtain ⟨b,hb,rfl⟩ := 𝒞.mp haD
      have hbi := hT b hb
      have hai := 𝒝.mp haI
      exact 𝒞.mpr ⟨b,𝒢.mpr ⟨hbi.1,𝒝.mpr (by omega)⟩,rfl⟩
    · intro ha
      obtain ⟨b,hb,rfl⟩ := 𝒞.mp ha
      obtain ⟨hbC,hbI⟩ := 𝒢.mp hb
      have hi := 𝒝.mp hbI
      exact 𝒢.mpr ⟨𝒞.mpr ⟨b,𝒠.mpr ⟨hbC,hi.1⟩,rfl⟩,
        𝒝.mpr (by omega)⟩
  have hcard : (D ∩ 𝒜 0 t).card = (C ∩ 𝒜 (2*r) (2*r+t)).card := by
    rw [heq]
    apply 𝒰
    intro a ha b hb he
    have hi := 𝒝.mp (𝒢.mp ha).2
    have hj := 𝒝.mp (𝒢.mp hb).2
    change a - 2 * r = b - 2 * r at he
    omega
  have hps := prefix_split C (2*r-1) (2*r+t) (by omega)
  have he : 2 * r - 1 + 1 = 2 * r := by omega
  rw [he,hp] at hps
  have hd := hlate (2*r+t) (by omega) (by omega)
  rw [hcard]
  omega

def next_after_failure (C : Finset ℕ) (n r : ℕ) (hr : 1 ≤ r) (hrn : r + 3 ≤ n)
    (hp : (C ∩ 𝒜 0 (2 * r - 1)).card = r)
    (hlate : ∀ t, 2 * r + 1 ≤ t → t ≤ 2 * n - 2 → t + 2 ≤ 2 * (C ∩ 𝒜 0 t).card) :
    2 * r + 2 ∈ C ∨ 2 * r + 3 ∈ C := by
  by_contra hh
  have h2 : 2*r+2 ∉ C := fun h => hh (Or.inl h)
  have h3 : 2*r+3 ∉ C := fun h => hh (Or.inr h)
  have hsub : C ∩ 𝒜 (2*r) (2*r+3) ⊆ {2*r,2*r+1} := by
    intro x hx
    obtain ⟨hxC,hxI⟩ := 𝒢.mp hx
    have hi := 𝒝.mp hxI
    have hn2 : x ≠ 2*r+2 := fun he => h2 (he ▸ hxC)
    have hn3 : x ≠ 2*r+3 := fun he => h3 (he ▸ hxC)
    simp only [𝒩,𝒦]
    omega
  have hle := 𝒬 hsub
  have hc2 : ({2*r,2*r+1} : Finset ℕ).card = 2 := by
    rw [𝒳 (by simp only [𝒦]; omega), 𝒿]
  have hsplit := prefix_split C (2*r-1) (2*r+3) (by omega)
  have he : 2*r-1+1 = 2*r := by omega
  rw [he,hp] at hsplit
  have hd := hlate (2*r+3) (by omega) (by omega)
  omega

def split_prefix_card (C : Finset ℕ) (r e : ℕ) (hr : 1 ≤ r) (he : e = 2 ∨ e = 3)
    (hp : (C ∩ 𝒜 0 (2*r-1)).card = r)
    (hx : 2*r ∈ C) (hx1 : 2*r+1 ∈ C) (hxe : 2*r+e ∈ C)
    (hgap : e = 3 → 2*r+2 ∉ C) :
    (C ∩ 𝒜 0 (2*r+e)).card = r + 3 := by
  have hset : C ∩ 𝒜 (2*r) (2*r+e) = {2*r,2*r+1,2*r+e} := by
    ext a
    simp only [𝒢,𝒝,𝒩,𝒦]
    constructor
    · rintro ⟨ha,hlo,hhi⟩
      rcases he with rfl | rfl
      · omega
      · have hn : a ≠ 2*r+2 := fun heq => hgap rfl (heq ▸ ha)
        omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨hx,by omega,by omega⟩
      · exact ⟨hx1,by omega,by omega⟩
      · exact ⟨hxe,by omega,by omega⟩
  have hthree : ({2*r,2*r+1,2*r+e} : Finset ℕ).card = 3 := by
    rw [𝒳 (by simp only [𝒩,𝒦]; omega), 𝒳 (by simp only [𝒦]; omega), 𝒿]
  have hsplit := prefix_split C (2*r-1) (2*r+e) (by omega)
  have hpred : 2*r-1+1 = 2*r := by omega
  rw [hpred,hset,hthree,hp] at hsplit
  omega

end H3Proof

namespace H3Proof

open OMA.S_arxiv_2608_04760
open OMA.R_arxiv_2608_04760_R2 (add_mem_restrictedSumset)

def odd_boundary_bound (C : Finset ℕ) (L : ℕ) (hc : 3 ≤ C.card)
    (h0 : 0 ∈ C) (hL : L ∈ C) (hbound : ∀ x ∈ C, x ≤ L)
    (hdiam : L + 3 = 2 * C.card) : 3 * C.card - 7 ≤ (restrictedSumset C).card := by
  have hp : 0 < L := by omega
  have hcount := H2Proof.gap_count C L hp h0 hL hbound
  have hgap := H2Proof.gap_bound C L hp hL hbound (by omega)
  omega

def restricted_upper (C : Finset ℕ) (L : ℕ) (hbound : ∀ x ∈ C, x ≤ L)
    (z : ℕ) (hz : z ∈ restrictedSumset C) : z + 1 ≤ 2 * L := by
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_restricted.mp hz
  have haL := hbound a ha
  have hbL := hbound b hb
  omega

def two_top_new (C : Finset ℕ) (L ell : ℕ) (hL : L ∈ C) (hT : L - 1 ∈ C)
    (hLp : 0 < L) (hbound : ∀ x ∈ C, x ≤ L) (hell : L + 1 ≤ ell) :
    2 ≤ (C.image (fun x => ell + x) \ restrictedSumset C).card := by
  have hsub : ({ell + L,ell + (L - 1)} : Finset ℕ) ⊆
      C.image (fun x => ell + x) \ restrictedSumset C := by
    intro z hz
    simp only [𝒩, 𝒦] at hz
    rcases hz with rfl | rfl
    · exact 𝒤.mpr ⟨𝒞.mpr ⟨L,hL,rfl⟩, fun hs => by
        have := restricted_upper C L hbound _ hs; omega⟩
    · exact 𝒤.mpr ⟨𝒞.mpr ⟨L-1,hT,rfl⟩, fun hs => by
        have := restricted_upper C L hbound _ hs; omega⟩
  have hc := 𝒬 hsub
  have he : ({ell + L,ell + (L - 1)} : Finset ℕ).card = 2 := by
    rw [𝒳 (by simp only [𝒦]; omega), 𝒿]
  omega

def terminal_bound (C : Finset ℕ) (n ell : ℕ) (hn : 7 ≤ n) (hc : C.card = n)
    (h0 : 0 ∈ C) (hL : 2 * n - 3 ∈ C) (hT : 2 * n - 4 ∈ C)
    (hbound : ∀ x ∈ C, x ≤ 2 * n - 3) (hell : 2 * n ≤ ell) :
    3 * n - 4 ≤ (restrictedSumset (insert ell C)).card := by
  classical
  let L := 2 * n - 3
  have hLp : 0 < L := by dsimp [L]; omega
  have hdiam : L + 3 = 2 * C.card := by dsimp [L]; omega
  have htop : L - 1 ∈ C := by
    have he : L - 1 = 2 * n - 4 := by dsimp [L]; omega
    rwa [he]
  have hnew2 := two_top_new C L ell hL htop hLp hbound (by dsimp [L]; omega)
  have hbase := odd_boundary_bound C L (by omega) h0 hL hbound hdiam
  have hellnot : ell ∉ C := fun hh => by have := hbound ell hh; omega
  have hcount : (restrictedSumset (insert ell C)).card = (restrictedSumset C).card +
      (C.image (fun x => ell + x) \ restrictedSumset C).card := by
    rw [restricted_insert C ell hellnot, 𝔯]
    have hh := 𝒹 (C.image (fun x => ell + x)) (restrictedSumset C)
    rw [𝓢] at hh
    omega
  by_cases heq : (restrictedSumset C).card = 3 * C.card - 7
  · have hnew3 : 3 ≤ (C.image (fun x => ell + x) \ restrictedSumset C).card := by
      by_cases hgap : ∀ x ∈ C, x ≠ L → x ≠ L - 1 → x ≤ L - 4
      · exact terminal_three_new C L ell (by omega) h0 hL htop hbound hdiam heq hgap (by omega)
      · push_neg at hgap
        obtain ⟨x,hx,hxL,hxT,hxlarge⟩ := hgap
        have hxbound := hbound x hx
        have hxnew : ell + x ∈ C.image (fun x => ell + x) \ restrictedSumset C := by
          refine 𝒤.mpr ⟨𝒞.mpr ⟨x,hx,rfl⟩, ?_⟩
          intro hs
          have hh := restricted_upper C L hbound _ hs
          omega
        have hsub : ({ell + L,ell + (L-1),ell + x} : Finset ℕ) ⊆
            C.image (fun x => ell + x) \ restrictedSumset C := by
          intro z hz
          simp only [𝒩, 𝒦] at hz
          rcases hz with rfl | rfl | rfl
          · exact 𝒤.mpr ⟨𝒞.mpr ⟨L,hL,rfl⟩, fun hs => by
              have := restricted_upper C L hbound _ hs; omega⟩
          · exact 𝒤.mpr ⟨𝒞.mpr ⟨L-1,htop,rfl⟩, fun hs => by
              have := restricted_upper C L hbound _ hs; omega⟩
          · exact hxnew
        have hc3 : ({ell + L,ell + (L-1),ell + x} : Finset ℕ).card = 3 := by
          rw [𝒳 (by simp only [𝒩,𝒦]; omega), 𝒳 (by simp only [𝒦]; omega),𝒿]
        have hh := 𝒬 hsub
        omega
    omega
  · omega

end H3Proof

namespace H3Proof

open OMA.S_arxiv_2608_04760
open OMA.R_arxiv_2608_04760_R2 (add_mem_restrictedSumset)

def even_prefix_small :
    ∀ r ∈ 𝒜 2 4, ∀ Y ∈ (𝒜 1 (2*r-1)).powersetCard (r-1),
      3 * (r+3) - 7 ≤ (restrictedSumset (({0,2*r,2*r+1,2*r+2} : Finset ℕ) ∪ Y)).card := by decide +kernel

def prefix_boundary_bound (P : Finset ℕ) (r e : ℕ) (hr : 1 ≤ r) (he : e = 2 ∨ e = 3)
    (hc : P.card = r + 3) (h0 : 0 ∈ P) (hx : 2*r ∈ P) (hx1 : 2*r+1 ∈ P)
    (hxe : 2*r+e ∈ P) (hbound : ∀ a ∈ P, a ≤ 2*r+e) :
    3 * P.card - 7 ≤ (restrictedSumset P).card := by
  rcases he with rfl | rfl
  · by_cases hlarge : 7 < P.card
    · exact H2Proof.even_diameter_bound P (2*r+2) hlarge h0 hxe hbound (by omega)
    · by_cases hr1 : r = 1
      · have hh := PortR1.two_mul_card_sub_three_le P (by omega)
        omega
      · have hrange : r ∈ 𝒜 2 4 := 𝒝.mpr (by omega)
        let Y := P \ {0,2*r,2*r+1,2*r+2}
        have hsub : ({0,2*r,2*r+1,2*r+2} : Finset ℕ) ⊆ P := by
          simp only [𝔄,𝔂]
          exact ⟨h0,hx,hx1,hxe⟩
        have hfour : ({0,2*r,2*r+1,2*r+2} : Finset ℕ).card = 4 := by
          rw [𝒳 (by simp only [𝒩,𝒦]; omega), 𝒳 (by simp only [𝒩,𝒦]; omega), 𝒳 (by simp only [𝒦]; omega),𝒿]
        have hYc : Y.card = r - 1 := by rw [𝔰 hsub,hc,hfour]; omega
        have hYsub : Y ⊆ 𝒜          1 (2*r-1) := by
          intro a ha
          obtain ⟨haP,haN⟩ := 𝒤.mp ha
          have hb := hbound a haP
          simp only [𝒩,𝒦,not_or] at haN
          exact 𝒝.mpr (by omega)
        have hEq : ({0,2*r,2*r+1,2*r+2} : Finset ℕ) ∪ Y = P := 𝔥 hsub
        have hh := even_prefix_small r hrange Y (𝒥.mpr ⟨hYsub,hYc⟩)
        rwa [hEq,← hc] at hh
  · exact odd_boundary_bound P (2*r+3) (by omega) h0 hxe hbound (by omega)

end H3Proof

namespace H3Proof

open OMA.S_arxiv_2608_04760
open OMA.R_arxiv_2608_04760_R2 (add_mem_restrictedSumset)

set_option maxHeartbeats 2000000 in
def gap_g (A P C : Finset ℕ) (x n l : ℕ) (hx : 2 ≤ x) (hn : 4 ≤ n)
    (hPA : P ⊆ A) (hQA : (insert l C).image (fun a => x + a) ⊆ A)
    (hP0 : 0 ∈ P) (hPx : x ∈ P) (hPx1 : x+1 ∈ P) (hPx3 : x+3 ∈ P)
    (hPx2 : x+2 ∉ P) (hPb : ∀ a ∈ P, a ≤ x+3)
    (hPdiam : x+6 = 2*P.card) (hPeq : (restrictedSumset P).card = 3*P.card-7)
    (hc : C.card = n) (h0 : 0 ∈ C) (h1 : 1 ∈ C) (h2 : 2 ∉ C) (h3 : 3 ∈ C) (h4 : 4 ∈ C)
    (hl : l ∉ C) (hNl : 2*n ≤ l)
    (hdense : ∀ t ≤ 2*n-2, t+2 ≤ 2*(C ∩ 𝒜 0 t).card)
    (heq : (restrictedSumset (insert l C)).card = 3*n-4) :
    ∃ z ∈ restrictedSumset A, z ∉ restrictedSumset P ∧
      z ∉ restrictedSumset ((insert l C).image (fun a => x+a)) := by
  have hPcard : 4 ≤ P.card := by omega
  have hxminus : x-2 ∈ P := by
    have hh := boundary_prefix P (x+3) hPcard hP0 hPx3 hPb (by omega) hPeq
      (by simpa using hPx1) (by simpa using hPx) (by simpa using hPx2)
    have he : x+3-5 = x-2 := by omega
    rwa [he] at hh
  have hPgap (a : ℕ) (ha : a ∈ P) (hne : a ≠ x+3) : a ≤ x+1 := by
    have hb := hPb a ha
    have hn2 : a ≠ x+2 := fun he => hPx2 (he ▸ ha)
    omega
  have hPsum (z : ℕ) (hz : z ∈ restrictedSumset P) : z ≤ 2*x+4 := by
    obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_restricted.mp hz
    have haB := hPb a ha
    have hbB := hPb b hb
    by_cases haT : a = x+3
    · have hbG := hPgap b hb (by omega)
      omega
    · by_cases hbT : b = x+3
      · have haG := hPgap a ha haT
        omega
      · have haG := hPgap a ha haT
        have hbG := hPgap b hb hbT
        omega
  have hAtrans (a : ℕ) (ha : a ∈ insert l C) : x+a ∈ A := hQA (𝒞.mpr ⟨a,ha,rfl⟩)
  have hQmiss (b : ℕ) (hb : b < l) (hm : b ∉ restrictedSumset C) :
      2*x+b ∉ restrictedSumset ((insert l C).image (fun a => x+a)) := by
    rw [restricted_translate]
    intro hs
    obtain ⟨v,hv,he⟩ := 𝒞.mp hs
    have hvb : v = b := by omega
    rw [hvb,restricted_insert C l hl] at hv
    rcases 𝒺.mp hv with hh | hh
    · exact hm hh
    · obtain ⟨a,ha,hea⟩ := 𝒞.mp hh
      omega
  have hmiss2 : 2 ∉ restrictedSumset C := by
    intro hs
    obtain ⟨a,ha,b,hb,hab,he⟩ := mem_restricted.mp hs
    have hna : a ≠ 2 := fun he => h2 (he ▸ ha)
    have hnb : b ≠ 2 := fun he => h2 (he ▸ hb)
    omega
  by_cases hprev : x-1 ∈ P
  · let B := 𝒜 1 (2*n-2) \ restrictedSumset C
    let H := (restrictedSumset C \ C.image (fun a => l+a)).filter (fun s => 2*n-2 < s)
    have hcount := outside_partition_count C (2*n-2) l hl (by omega)
    change (restrictedSumset (insert l C)).card+B.card = 2*n-2+C.card+H.card at hcount
    have hBc : 2 ≤ B.card := by omega
    have h2B : 2 ∈ B := 𝒤.mpr                ⟨𝒝.mpr              (by omega),hmiss2⟩
    have hEc := 𝒱 h2B
    have hne : (B.erase 2).Nonempty := 𝒶.mp (by omega)
    let b := (B.erase 2).min' hne
    have hbE : b ∈ B.erase 2 := 𝔬 _ hne
    have hb2 : b ≠ 2 := 𝒯 hbE
    obtain ⟨hbI,hbmiss⟩ := 𝒤.mp (𝒧 hbE)
    have hbi := 𝒝.mp hbI
    have hbinfo := prefix_missing C (2*n-2) b h0 hdense (by omega) hbi.2 hbmiss
    have hmiss4 : 4 ∈ restrictedSumset C := by simpa using add_mem_restrictedSumset h1 h3 (by decide : (1:ℕ) ≠ 3)
    have hb4 : b ≠ 4 := fun he => hbmiss (he.symm ▸ hmiss4)
    have hb6 : 6 ≤ b := by omega
    by_cases hbN : b < 2*n-2
    · have hbnext := missing_successor C (2*n-2) b hdense hbN (by have hh := hbinfo.2.2.2.1; omega)
      refine ⟨2*x+b,?_,?_,hQmiss b (by omega) hbmiss⟩
      · have hs := add_mem_restrictedSumset (hPA hprev) (hAtrans (b+1) (𝓏 hbnext)) (by omega)
        have he : x-1+(x+(b+1)) = 2*x+b := by omega
        exact he ▸ hs
      · intro hs
        have hh := hPsum _ hs
        omega
    · have hbN' : b = 2*n-2 := by omega
      have hBsub : B ⊆ {2,2*n-2} := by
        intro u hu
        by_cases hu2 : u = 2
        · simp [hu2]
        · have huE : u ∈ B.erase 2 := 𝒽.mpr ⟨hu2,hu⟩
          have hle := 𝔭 _ u huE
          have hui := 𝒝.mp (𝒤.mp hu).1
          have hue : u = 2*n-2 := by omega
          simp [hue]
      have hBupper := 𝒬 hBsub
      have htwo : ({2,2*n-2} : Finset ℕ).card = 2 := by
        rw [𝒳 (by simp only [𝒦]; omega),𝒿]
      have hH0 : H.card = 0 := by omega
      have hbound := density_support C n (by omega) hc hdense
      have hfirst : 2*n-1 ∉ restrictedSumset C := by
        have hh := missing_if_no_outside C (2*n-2) l (l-(2*n-2)) 1 (by omega) (by decide) (by
          intro ht
          obtain ⟨a,ha,he⟩ := 𝒞.mp ht
          omega) hH0
        have he : 2*n-2+1 = 2*n-1 := by omega
        rwa [he] at hh
      have hlast : 2*n-3 ∈ C := by
        have hh := odd_high_reflection C n (by omega) hc hbound hfirst (2*n-3) (by omega)
        apply hh.mpr
        have he : 2*n-1-(2*n-3) = 2 := by omega
        rwa [he]
      have hsN : 2*n ∈ restrictedSumset C := by
        have hh := add_mem_restrictedSumset h3 hlast (by omega)
        have he : 3+(2*n-3)=2*n := by omega
        exact he ▸ hh
      have hsT : 2*n ∈ C.image (fun a => l+a) := by
        by_contra ht
        have hpH : 0 < H.card := 𝒶.mpr ⟨2*n,𝒠.mpr
          ⟨𝒤.mpr ⟨hsN,ht⟩,by omega⟩⟩
        omega
      obtain ⟨a,ha,he⟩ := 𝒞.mp hsT
      have hell : l = 2*n := by omega
      refine ⟨2*x+b,?_,?_,hQmiss b (by omega) hbmiss⟩
      · have hs := add_mem_restrictedSumset (hPA hxminus) (hAtrans l (𝓥 _ _)) (by omega)
        have he : x-2+(x+l) = 2*x+b := by omega
        exact he ▸ hs
      · intro hs
        have hh := hPsum _ hs
        omega
  · refine ⟨2*x+2,?_,?_,hQmiss 2 (by omega) hmiss2⟩
    · have hs := add_mem_restrictedSumset (hPA hxminus) (hAtrans 4 (𝓏 h4)) (by omega)
      have he : x-2+(x+4) = 2*x+2 := by omega
      exact he ▸ hs
    · intro hs
      obtain ⟨a,ha,b,hb,hab,he⟩ := mem_restricted.mp hs
      by_cases haT : a = x+3
      · have hbE : b = x-1 := by omega
        exact hprev (hbE ▸ hb)
      · by_cases hbT : b = x+3
        · have haE : a = x-1 := by omega
          exact hprev (haE ▸ ha)
        · have haG := hPgap a ha haT
          have hbG := hPgap b hb hbT
          omega

end H3Proof

namespace H3Proof

open OMA.S_arxiv_2608_04760
open OMA.R_arxiv_2608_04760_R2 (add_mem_restrictedSumset)

def overlap_three (P C : Finset ℕ) (x e : ℕ) (he : e = 2 ∨ e = 3)
    (hP : ∀ a ∈ P, a ≤ x+e) (hPgap : e = 3 → x+2 ∉ P)
    (hCgap : e = 3 → 2 ∉ C) :
    (restrictedSumset P ∩ restrictedSumset (C.image (fun a => x+a))).card ≤ 3 := by
  have hsub : restrictedSumset P ∩ restrictedSumset (C.image (fun a => x+a)) ⊆
      {2*x+1,2*x+e,2*x+e+1} := by
    intro z hz
    obtain ⟨hzP,hzQ⟩ := 𝒢.mp hz
    obtain ⟨a,ha,b,hb,hab,habz⟩ := mem_restricted.mp hzP
    have haB := hP a ha
    have hbB := hP b hb
    obtain ⟨u,hu,v,hv,huv,huvz⟩ := mem_restricted.mp hzQ
    obtain ⟨c,hc,rfl⟩ := 𝒞.mp hu
    obtain ⟨d,hd,rfl⟩ := 𝒞.mp hv
    have hcd : c ≠ d := by omega
    simp only [𝒩,𝒦]
    rcases he with rfl | rfl
    · omega
    · have hna : a ≠ x+2 := fun hh => hPgap rfl (hh ▸ ha)
      have hnb : b ≠ x+2 := fun hh => hPgap rfl (hh ▸ hb)
      have hnc : c ≠ 2 := fun hh => hCgap rfl (hh ▸ hc)
      have hnd : d ≠ 2 := fun hh => hCgap rfl (hh ▸ hd)
      omega
  exact (𝒬 hsub).trans (𝔱)

set_option maxHeartbeats 1500000 in
def split_sum_bound (A P C : Finset ℕ) (r n e l : ℕ) (hr : 1 ≤ r) (hn : 3 ≤ n)
    (he : e = 2 ∨ e = 3) (hPc : P.card = r+3)
    (hPA : P ⊆ A) (hQA : (insert l C).image (fun a => 2*r+a) ⊆ A)
    (hP0 : 0 ∈ P) (hPx : 2*r ∈ P) (hPx1 : 2*r+1 ∈ P) (hPxe : 2*r+e ∈ P)
    (hPb : ∀ a ∈ P, a ≤ 2*r+e) (hPg : e = 3 → 2*r+2 ∉ P)
    (hc : C.card = n) (h0 : 0 ∈ C) (heC : e ∈ C) (hCg : e = 3 → 2 ∉ C)
    (hl : l ∉ C) (hNl : 2*n ≤ l)
    (hdense : ∀ t ≤ 2*n-2, t+2 ≤ 2*(C ∩ 𝒜 0 t).card) :
    3*(r+n)-4 ≤ (restrictedSumset A).card := by
  classical
  let Q := (insert l C).image (fun a => 2*r+a)
  have hPbound := prefix_boundary_bound P r e hr he hPc hP0 hPx hPx1 hPxe hPb
  have hCbound := strict_density_bound C n l (by omega) hc h0 hl hNl hdense
  have hQcard : (restrictedSumset Q).card = (restrictedSumset (insert l C)).card := by
    rw [restricted_translate,𝒴 _ (add_right_injective (2*(2*r)))]
  have hI := overlap_three P (insert l C) (2*r) e he hPb hPg (by
    intro he3 ht
    rcases 𝒩.mp ht with hh | hh
    · omega
    · exact hCg he3 hh)
  change (restrictedSumset P ∩ restrictedSumset Q).card ≤ 3 at hI
  have hUsub : restrictedSumset P ∪ restrictedSumset Q ⊆ restrictedSumset A := 𝓷 (restricted_mono hPA) (restricted_mono hQA)
  have hUle := 𝒬 hUsub
  have hUcard := 𝒻 (restrictedSumset P) (restrictedSumset Q)
  by_cases hPeq : (restrictedSumset P).card = 3*P.card-7
  · by_cases hCeq : (restrictedSumset (insert l C)).card = 3*n-4
    · have hi := strict_equality_initial C n l hn hc h0 hl hNl hdense hCeq
      have he3 : e = 3 := by rcases he with hh | hh; exact False.elim (hi.2.1 (hh ▸ heC)); exact hh
      have h1 := one_mem_of_density C n (by omega) h0 hdense
      obtain ⟨z,hzA,hzP,hzQ⟩ := gap_g A P C (2*r) n l (by omega) hi.1 hPA hQA hP0 hPx hPx1
        (by simpa only [he3] using hPxe) (hPg he3) (by simpa only [he3] using hPb)
        (by omega) hPeq hc h0 h1 hi.2.1 hi.2.2.1 hi.2.2.2 hl hNl hdense hCeq
      have hzU : z ∉ restrictedSumset P ∪ restrictedSumset Q := by
        intro hh
        rcases 𝒺.mp hh with hh | hh
        · exact hzP hh
        · exact hzQ hh
      have hsub : insert z (restrictedSumset P ∪ restrictedSumset Q) ⊆ restrictedSumset A := 𝔮 hzA hUsub
      have hh := 𝒬 hsub
      rw [𝒳 hzU] at hh
      omega
    · omega
  · omega

end H3Proof

namespace H3Proof

open OMA.S_arxiv_2608_04760
open OMA.R_arxiv_2608_04760_R2 (add_mem_restrictedSumset)

set_option maxHeartbeats 2000000 in
def h3_core (C : Finset ℕ) (n l : ℕ) (hn : 7 ≤ n) (hc : C.card = n)
    (h0 : 0 ∈ C) (hbound : ∀ a ∈ C, a ≤ 2*n-3) (hNl : 2*n ≤ l) :
    3*n-4 ≤ (restrictedSumset (insert l C)).card := by
  classical
  have hl : l ∉ C := fun hh => by have := hbound l hh; omega
  by_cases hdense : ∀ t ≤ 2*n-2, t+2 ≤ 2*(C ∩ 𝒜          0 t).card
  · exact strict_density_bound C n l (by omega) hc h0 hl hNl hdense
  · obtain ⟨r,hr,hrn,hprefix,hx,hx1,hlate⟩ := last_density_failure C n (by omega) hc h0 hbound hdense
    by_cases hterminal : r = n-2
    · apply terminal_bound C n l hn hc h0
      · have he : 2*r+1 = 2*n-3 := by omega
        exact he ▸ hx1
      · have he : 2*r = 2*n-4 := by omega
        exact he ▸ hx
      · exact hbound
      · exact hNl
    have hrn3 : r+3 ≤ n := by omega
    have hnext := next_after_failure C n r hr hrn3 hprefix hlate
    obtain ⟨e,he,heC,hgap⟩ : ∃ e, (e = 2 ∨ e = 3) ∧ 2*r+e ∈ C ∧
        (e = 3 → 2*r+2 ∉ C) := by
      by_cases h2 : 2*r+2 ∈ C
      · exact ⟨2,Or.inl rfl,h2,by intro hh; omega⟩
      · exact ⟨3,Or.inr rfl,hnext.resolve_left h2,fun _ => h2⟩
    let P := C ∩ 𝒜 0 (2*r+e)
    let D := (C.filter (fun a => 2*r ≤ a)).image (fun a => a-2*r)
    have hdi := tail_density C n r hr (by omega) hc hprefix hx hlate
    change D.card = n-r ∧ 0 ∈ D ∧ _ at hdi
    have hDb := density_support D (n-r) (by omega) hdi.1 hdi.2.2
    have hlD : l-2*r ∉ D := fun hh => by have := hDb (l-2*r) hh; omega
    have hDl : 2*(n-r) ≤ l-2*r := by omega
    have hDmem (a : ℕ) (ha : 2*r+a ∈ C) : a ∈ D := by
      exact 𝒞.mpr ⟨2*r+a,𝒠.mpr ⟨ha,by omega⟩,by omega⟩
    have hDgap : e = 3 → 2 ∉ D := by
      intro he3 hh
      obtain ⟨a,ha,hea⟩ := 𝒞.mp hh
      obtain ⟨haC,haR⟩ := 𝒠.mp ha
      have heq : a = 2*r+2 := by omega
      exact hgap he3 (heq ▸ haC)
    have hPc : P.card = r+3 := split_prefix_card C r e hr he hprefix hx hx1 heC hgap
    have hPA : P ⊆ insert l C := fun a ha => 𝓏 (𝒢.mp ha).1
    have hQA : (insert (l-2*r) D).image (fun a => 2*r+a) ⊆ insert l C := by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := 𝒞.mp hz
      rcases 𝒩.mp ha with rfl | haD
      · have heq : 2*r+(l-2*r) = l := by omega
        rw [heq]
        exact 𝓥 _ _
      · obtain ⟨b,hb,heq⟩ := 𝒞.mp haD
        obtain ⟨hbC,hbR⟩ := 𝒠.mp hb
        have hsum : 2*r+a = b := by omega
        rw [hsum]
        exact 𝓏 hbC
    have hPmem (a : ℕ) (ha : a ∈ C) (hab : a ≤ 2*r+e) : a ∈ P :=
      𝒢.mpr ⟨ha,𝒝.mpr ⟨by omega,hab⟩⟩
    have hh := split_sum_bound (insert l C) P D r (n-r) e (l-2*r) hr (by omega) he hPc hPA hQA
      (hPmem 0 h0 (by omega)) (hPmem (2*r) hx (by omega)) (hPmem (2*r+1) hx1 (by omega))
      (hPmem (2*r+e) heC (by omega))
      (by intro a ha; exact (𝒝.mp (𝒢.mp ha).2).2)
      (by intro he3 hh; exact hgap he3 (𝒢.mp hh).1)
      hdi.1 hdi.2.1 (hDmem e heC) hDgap hlD hDl hdi.2.2
    have heq : r+(n-r) = n := by omega
    rwa [heq] at hh

end H3Proof

theorem OMA.solution : OMA.R_arxiv_2608_04760_R2_H2_R1.H1 := by
  intro A l hk h0 hl _hbound _hg hlarge hsmall
  let C := A.erase l
  have hc : C.card = A.card-1 := 𝒱 hl
  have hlpos : 0 < l := by omega
  have hC0 : 0 ∈ C := 𝒽.mpr                ⟨by omega,h0⟩
  have hCb : ∀ a ∈ C, a ≤ 2*C.card-3 := by
    intro a ha
    have haA := 𝒧 ha
    have hane := 𝒯 ha
    have hh := hsmall a haA hane
    omega
  have hh := H3Proof.h3_core C C.card l (by omega) rfl hC0 hCb (by omega)
  have hEq : insert l C = A := 𝓬 hl
  rw [hEq] at hh
  omega
