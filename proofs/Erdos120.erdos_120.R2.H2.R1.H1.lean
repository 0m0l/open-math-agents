import OMAReductions.R_Erdos120_erdos_120_R2_H2_R1
open ENNReal renaming ofReal → 𝒦,ofReal_le_ofReal → 𝓀,ofReal_add → 𝓐,ofReal_natCast → 𝓗,ofReal_mul → 𝓦,ofReal_lt_ofReal_iff → 𝓪,toReal_ofReal → 𝓰,toReal_nonneg → 𝓱,ofReal_toReal → 𝓲,ofReal_ne_top → 𝓳,ofReal_lt_top → 𝓴,toReal_mono → 𝓶,tsum_le_tsum → 𝔤,ofReal_tsum_of_nonneg → 𝔥,ofReal_sum_of_nonneg → 𝔦,ofReal_one → 𝔧,ofReal_eq_zero → 𝔨,add_ne_top → 𝔩,add_lt_add_left → 𝔪
open Finset renaming univ → 𝒜,mem_univ → 𝒢,mem_filter → 𝒥,Icc → 𝒯,sum_const → 𝒱,card_univ → 𝒵,disjoint_left → 𝒷,sum_congr → 𝒽,sum_le_sum → 𝒿,mem_image → 𝓁,mem_biUnion → 𝓃,mem_Icc → 𝓊,mem_insert → 𝓓,mem_insert_of_mem → 𝓔,mem_insert_self → 𝓙,card_bij → 𝓜,sum_const_zero → 𝓠,card_biUnion → 𝓣,sum_ite → 𝓫,sum_div → 𝓬,card_biUnion_le → 𝓯,induction_on → 𝓷,card_product → 𝓸,card_le_card → 𝓹,prod_const → 𝓽,prod_congr → 𝓾,sum_mul → 𝔇,mem_map → 𝔈,range → 𝔑,univ_nonempty → 𝔫,sum_nonneg → 𝔬,sum_lt_sum_of_nonempty → 𝔭,sum_insert → 𝔮,sum_comm → 𝔯,sum_add_distrib → 𝔰,subset_insert → 𝔱,set_biUnion_insert → 𝔲,prod_insert → 𝔳,notMem_empty → 𝔴,mem_union_right → 𝔵,mem_union_left → 𝔶,mem_union → 𝔷,mem_singleton_self → 𝔸,mem_range → 𝔹,mem_product → 𝔾,max'_mem → 𝕀,le_max' → 𝕁,filter → 𝕂,disjoint_union_left → 𝕃,disjoint_singleton → 𝕄,disjoint_right → 𝕆,disjoint_empty_left → 𝕊,disjoint_biUnion_left → 𝕌,coe_subset → 𝕍,card_union_of_disjoint → 𝕎,card_union_le → 𝕏,card_insert_le → 𝕐,card_image_of_injective → 𝕒,card_image_le → 𝕓,card_filter_le → 𝕔,card → 𝕕
open Fintype renaming card → 𝒞,card_ne_zero → 𝒶,card_fin → 𝒹,card_congr → 𝓏,card_prod → 𝓑,card_bool → 𝓺,card_sigma → 𝔢,card_pos → 𝔣
open Int renaming floor → 𝒩,lt_floor_add_one → 𝒸,floor_le → 𝓈,emod_nonneg → 𝓉,floor_eq_iff → 𝓛,dvd_iff_emod_eq_zero → 𝓵,toNat_of_nonneg → 𝔁,emod_lt_of_pos → 𝔄,floor_nonneg → 𝔐,zero_emod → 𝔗,sub_emod → 𝔛,le_floor → 𝔜
open Nat renaming mul_le_mul_right → 𝒰,mul_le_mul_left → 𝒲,lt_succ_self → 𝒴,lt_two_pow_self → 𝒻,find_spec → 𝒾,cast_ne_zero → 𝓂,exists_eq_succ_of_ne_zero → 𝓅,pow_le_pow_right → 𝓇,find → 𝓋,mul_le_mul → 𝓌,zero_le → 𝓍,cast_le → 𝓖,find_min → 𝓢,add_mul → 𝓥,ceil → 𝓭,mul_pos → 𝓻,le_ceil → 𝓼,pow_le_pow_left → 𝔀,mod_lt → 𝔂,add_sub_cancel → 𝔃,one_le_pow → 𝔒,sub_zero → 𝔘,card_Icc → 𝔙,add_comm → 𝔚,le_succ → 𝔞,find_le → 𝔟
open Real renaming exp → 𝒬,log → 𝒳,volume_Icc → 𝓎,exp_nat_mul → 𝓘,add_one_le_exp → 𝓧,log_two_lt_d9 → 𝓿,volume_Ioo → 𝔍,log_lt_log → 𝔎,exp_le_exp → 𝔏,log_pow → 𝔓,exp_pos → 𝔔,exp_neg → 𝔖,volume_preimage_mul_left → 𝕖,rpow_lt_rpow → 𝕗,rpow_def_of_pos → 𝕘,one_lt_rpow → 𝕙,log_exp → 𝕚,exp_one_lt_d9 → 𝕛,exp_lt_exp → 𝕜,exp_log → 𝕝,exp_add → 𝕞
open Set renaming mem_ofPred_eq → 𝒪,mem_inter_iff → 𝓆,mem_iInter → 𝓒,univ → 𝓚,mem_image → 𝓨,disjoint_left → 𝓩,mem_iUnion → 𝓮,mem_compl_iff → 𝔅,mem_preimage → 𝔊,range → 𝔡


/-!
# Proof of `Erdos120.erdos_120.R2.H2.R1.H1` (Superlacunary finite-prefix routing tree)

Given a strictly decreasing positive null sequence `a : ℕ → ℝ` with `a (n + 1) / a n → 0`
satisfying the window-averaged blockwise sub-polylogarithmic ratio bound:
for every `η > 0` and tail threshold `K₀`, there exists `R ≥ 1` such that for every `N₀ ≥ 16`
there exist `k₀ ≥ K₀` and `N ≥ N₀` with
`a u / a v ≤ ((Real.log N) ^ η) ^ (v - u)` whenever `k₀ ≤ u`, `u + R ≤ v ≤ k₀ + N`,
we prove `Erdos120For (Set.range a)`.

## Proof Outline
1. Pass to a tail `b n = a (n + K₁)` where `b (n + 1) ≤ (1 / 2) * b n` everywhere, preserving
   the window-averaged blockwise sub-polylogarithmic ratio condition.
2. Localize the finite `(m + 1)`-ary preorder routing tree so its configuration requires only
   the finite window ratio bound `b (uStart e) / b (vStar e) ≤ (α⁻¹) ^ (2 * r (d - depth e))`
   rather than a global lower ratio bound on all adjacent terms.
3. For each dyadic scale window `[s₀, 2 * s₀]` and measure budget `ε > 0`, fix `q = max 1 ⌈4 / ε⌉`
   and `η = 1 / (32 * q)`. Define explicit `m`-parameterized tree dimensions
   `d m = D₀ * 2 ^ m`, `g m = (m + 2) * (d m + 1) + G₀`, `r₀ m = R₀ * (m + 1)`,
   and show purely in `ℕ` that the maximum tree index `vStar e` is bounded by
   `N_tree m ≤ 2 ^ (2 ^ (2 * m))` for all `m ≥ m₁`.
4. Pull a block `[k₀, k₀ + N]` with `N ≥ 2 ^ (2 ^ (2 * m₀))` from the hypothesis, pick `m ≥ m₀`
   maximal with `2 ^ (2 ^ (2 * m)) ≤ N`, and set `α = ((Real.log N) ^ η)⁻¹`. Then
   `Real.log N < 2 ^ (2 * m + 2)` yields `(1 - 1 / (2 * q)) ^ m ≤ α ^ 2 / 2`, while
   `vStar e ≤ N_tree m ≤ N` and `vStar e - uStart e ≥ R` yield the exact finite window bound `hwin`.
5. Combine the resulting open hitting sets across all dyadic scale windows `[s₀(j), 2 * s₀(j)]`
   and symmetrize under `y ↦ 1 - y` to produce a measurable subset `E ⊆ [0, 1]` of positive
   Lebesgue measure avoiding every nontrivial affine copy of `Set.range a`.
-/

namespace OMA.P_Erdos120_R2_H2_R1_H1

open Filter Topology MeasureTheory Set Erdos120

/- ### Section 2: Finite product-space counting and independence -/

private noncomputable def finCard {Ω : Type*} [Fintype Ω] (A : Set Ω) : ℕ :=
  @𝕕           Ω (@𝕂             Ω (· ∈ A) (Classical.decPred _) 𝒜          )

private lemma finCard_eq_card_filter {Ω : Type*} [Fintype Ω] (A : Set Ω)
    [DecidablePred (· ∈ A)] :
    finCard A = (𝒜.filter           (· ∈ A)).card := by
  unfold finCard
  congr 1
  ext ω
  simp

private noncomputable def finProb {Ω : Type*} [Fintype Ω] (A : Set Ω) : ℝ :=
  (finCard A : ℝ) / (𝒞            Ω : ℝ)

private lemma finProb_nonneg {Ω : Type*} [Fintype Ω] (A : Set Ω) : 0 ≤ finProb A := by
  unfold finProb
  positivity

private lemma finProb_le_one {Ω : Type*} [Fintype Ω] (A : Set Ω) : finProb A ≤ 1 := by
  classical
  unfold finProb
  rw [finCard_eq_card_filter]
  by_cases h0 : 𝒞            Ω = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (𝒞            Ω : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    rw [div_le_one hpos]
    exact_mod_cast 𝕔                     𝒜           (· ∈ A)

private lemma finProb_mono {Ω : Type*} [Fintype Ω] {A B : Set Ω} (h : A ⊆ B) :
    finProb A ≤ finProb B := by
  classical
  unfold finProb
  rw [finCard_eq_card_filter A, finCard_eq_card_filter B]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : 𝒜.filter           (· ∈ A) ⊆ 𝒜.filter           (· ∈ B) := by
    intro ω hω
    simp only [𝒥                , 𝒢              , true_and] at hω ⊢
    exact h hω
  exact_mod_cast 𝓹                   hsub

private lemma finProb_univ {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    finProb (𝓚        : Set Ω) = 1 := by
  classical
  unfold finProb
  rw [finCard_eq_card_filter]
  have hpos : (𝒞            Ω : ℝ) ≠ 0 := 𝓂.mpr                𝒶                   
  simp [hpos]

private lemma finProb_empty {Ω : Type*} [Fintype Ω] :
    finProb (∅ : Set Ω) = 0 := by
  classical
  unfold finProb
  rw [finCard_eq_card_filter]
  simp

private lemma finProb_compl {Ω : Type*} [Fintype Ω] [Nonempty Ω] (A : Set Ω) :
    finProb Aᶜ = 1 - finProb A := by
  classical
  unfold finProb
  rw [finCard_eq_card_filter A, finCard_eq_card_filter Aᶜ]
  have hpos : (𝒞            Ω : ℝ) ≠ 0 := 𝓂.mpr                𝒶                   
  have hunion : 𝒜.filter           (· ∈ A) ∪ 𝒜.filter           (· ∈ Aᶜ) = 𝒜           := by
    ext ω
    simp [𝔅                , em]
  have hdisj : Disjoint (𝒜.filter           (· ∈ A)) (𝒜.filter           (· ∈ Aᶜ)) := by
    rw [𝒷                   ]
    intro ω h1 h2
    simp only [𝒥                , 𝒢              , true_and, 𝔅                ] at h1 h2
    exact h2 h1
  have hadd : (𝒜.filter           (· ∈ A)).card + (𝒜.filter           (· ∈ Aᶜ)).card =
      𝒞            Ω := by
    rw [← 𝕎                             hdisj, hunion, 𝒵               ]
  have haddR : ((𝒜.filter           (· ∈ A)).card : ℝ) +
      ((𝒜.filter           (· ∈ Aᶜ)).card : ℝ) = (𝒞            Ω : ℝ) := by
    exact_mod_cast hadd
  rw [eq_sub_iff_add_eq, ← add_div, add_comm, haddR, div_self hpos]

private lemma finProb_union_le {Ω : Type*} [Fintype Ω] (A B : Set Ω) :
    finProb (A ∪ B) ≤ finProb A + finProb B := by
  classical
  unfold finProb
  rw [finCard_eq_card_filter (A ∪ B), finCard_eq_card_filter A, finCard_eq_card_filter B,
    ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsub : 𝒜.filter           (· ∈ A ∪ B) ⊆
      𝒜.filter           (· ∈ A) ∪ 𝒜.filter           (· ∈ B) := by
    intro ω hω
    simp only [𝒥                , 𝒢              , true_and, 𝔷               ,
      Set.mem_union] at hω ⊢
    exact hω
  have hcard : (𝒜.filter           (· ∈ A ∪ B)).card ≤
      (𝒜.filter           (· ∈ A)).card + (𝒜.filter           (· ∈ B)).card :=
    le_trans (𝓹                   hsub) (𝕏                    _ _)
  exact_mod_cast hcard

private lemma finProb_biUnion_le {Ω κ : Type*} [Fintype Ω] (K : Finset κ) (E : κ → Set Ω) :
    finProb (⋃ k ∈ K, E k) ≤ ∑ k ∈ K, finProb (E k) := by
  classical
  induction K using 𝓷                   with
  | empty => simp [finProb_empty]
  | insert k s hk ih =>
    rw [𝔲                        , 𝔮                 hk]
    exact le_trans (finProb_union_le _ _) (add_le_add_right ih (finProb (E k)))

private lemma finProb_biUnion_disjoint {Ω κ : Type*} [Fintype Ω] (K : Finset κ) (E : κ → Set Ω)
    (hdisj : (K : Set κ).PairwiseDisjoint E) :
    finProb (⋃ k ∈ K, E k) = ∑ k ∈ K, finProb (E k) := by
  classical
  unfold finProb
  rw [finCard_eq_card_filter]
  simp_rw [finCard_eq_card_filter]
  rw [← 𝓬             ]
  congr 1
  have heq : 𝒜.filter           (· ∈ ⋃ k ∈ K, E k) =
      K.biUnion (fun k => 𝒜.filter           (· ∈ E k)) := by
    ext ω
    simp
  rw [heq, 𝓣                  ]
  · simp
  · intro i hi j hj hij
    change Disjoint (𝒜.filter           (· ∈ E i)) (𝒜.filter           (· ∈ E j))
    rw [𝒷                   ]
    intro ω hωi hωj
    simp only [𝒥                , 𝒢              , true_and] at hωi hωj
    exact 𝓩.mp                 (hdisj hi hj hij) hωi hωj

private def DependsOn {ι : Type*} {α : ι → Type*} (S : Finset ι)
    (A : Set ((i : ι) → α i)) : Prop :=
  ∀ ω ω', (∀ i ∈ S, ω i = ω' i) → (ω ∈ A ↔ ω' ∈ A)

private lemma DependsOn.mono {ι : Type*} {α : ι → Type*} {S T : Finset ι}
    {A : Set ((i : ι) → α i)} (hST : S ⊆ T) (hA : DependsOn S A) : DependsOn T A :=
  fun ω ω' h => hA ω ω' fun i hi => h i (hST hi)

private lemma DependsOn.compl {ι : Type*} {α : ι → Type*} {S : Finset ι}
    {A : Set ((i : ι) → α i)} (hA : DependsOn S A) : DependsOn S Aᶜ :=
  fun ω ω' h => not_congr (hA ω ω' h)

private lemma DependsOn.inter {ι : Type*} [DecidableEq ι] {α : ι → Type*} {S T : Finset ι}
    {A B : Set ((i : ι) → α i)} (hA : DependsOn S A) (hB : DependsOn T B) :
    DependsOn (S ∪ T) (A ∩ B) := by
  intro ω ω' h
  have h1 := hA ω ω' fun i hi => h i (𝔶                     T hi)
  have h2 := hB ω ω' fun i hi => h i (𝔵                      S hi)
  exact and_congr h1 h2

private lemma DependsOn.biInter {ι κ : Type*} [DecidableEq ι] {α : ι → Type*}
    (K : Finset κ) (S : κ → Finset ι) (E : κ → Set ((i : ι) → α i))
    (hE : ∀ k ∈ K, DependsOn (S k) (E k)) :
    DependsOn (K.biUnion S) (⋂ k ∈ K, E k) := by
  intro ω ω' h
  simp only [𝓒             ]
  exact forall₂_congr fun k hk => hE k hk ω ω' fun i hi => h i (𝓃.mpr                  ⟨k, hk, hi⟩)

private lemma finProb_inter_of_disjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    {S T : Finset ι} (hST : Disjoint S T)
    {A B : Set ((i : ι) → α i)} (hA : DependsOn S A) (hB : DependsOn T B) :
    finProb (A ∩ B) = finProb A * finProb B := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (p := fun i : ι => i ∈ S) α
  let Ω₁ := (i : {i : ι // i ∈ S}) → α i.1
  let Ω₂ := (i : {i : ι // i ∉ S}) → α i.1
  obtain ⟨ω₀⟩ : Nonempty ((i : ι) → α i) := inferInstance
  let p₁ : Ω₁ → Prop := fun x => e.symm (x, (e ω₀).2) ∈ A
  let p₂ : Ω₂ → Prop := fun y => e.symm ((e ω₀).1, y) ∈ B
  have he_symm_pos : ∀ (x : Ω₁) (y : Ω₂) (i : ι) (hi : i ∈ S),
      e.symm (x, y) i = x ⟨i, hi⟩ := by
    intro x y i hi
    have h1 : (e (e.symm (x, y))).1 ⟨i, hi⟩ = x ⟨i, hi⟩ := by rw [Equiv.apply_symm_apply]
    exact h1
  have he_symm_neg : ∀ (x : Ω₁) (y : Ω₂) (i : ι) (hi : i ∉ S),
      e.symm (x, y) i = y ⟨i, hi⟩ := by
    intro x y i hi
    have h1 : (e (e.symm (x, y))).2 ⟨i, hi⟩ = y ⟨i, hi⟩ := by rw [Equiv.apply_symm_apply]
    exact h1
  have hA_iff : ∀ ω, ω ∈ A ↔ p₁ (e ω).1 := by
    intro ω
    apply hA ω (e.symm ((e ω).1, (e ω₀).2))
    intro i hi
    rw [he_symm_pos _ _ i hi]
    rfl
  have hB_iff : ∀ ω, ω ∈ B ↔ p₂ (e ω).2 := by
    intro ω
    apply hB ω (e.symm ((e ω₀).1, (e ω).2))
    intro i hi
    have hiS : i ∉ S := 𝕆.mp                     hST hi
    rw [he_symm_neg _ _ i hiS]
    rfl
  have hcard_prod : ∀ (q₁ : Ω₁ → Prop) (q₂ : Ω₂ → Prop),
      (𝒜.filter           (fun ω : (i : ι) → α i => q₁ (e ω).1 ∧ q₂ (e ω).2)).card =
      (𝒜.filter           q₁).card * (𝒜.filter           q₂).card := by
    intro q₁ q₂
    have hbi : (𝒜.filter           (fun ω : (i : ι) → α i => q₁ (e ω).1 ∧ q₂ (e ω).2)).card =
        (𝒜.filter           (fun z : Ω₁ × Ω₂ => q₁ z.1 ∧ q₂ z.2)).card := by
      refine 𝓜               (fun ω _ => e ω) ?_ ?_ ?_
      · intro ω hω
        simp only [𝒥                , 𝒢              , true_and] at hω ⊢
        exact hω
      · intro ω₁ _ ω₂ _ h; exact e.injective h
      · intro z hz
        simp only [𝒥                , 𝒢              , true_and] at hz
        exact ⟨e.symm z, by simp [hz], by simp⟩
    rw [hbi]
    have hfilt : 𝒜.filter           (fun z : Ω₁ × Ω₂ => q₁ z.1 ∧ q₂ z.2) =
        (𝒜.filter           q₁) ×ˢ (𝒜.filter           q₂) := by
      ext z
      simp
    rw [hfilt, 𝓸                  ]
  have hAB : (𝒜.filter           (· ∈ A ∩ B)).card =
      (𝒜.filter           p₁).card * (𝒜.filter           p₂).card := by
    have heq : 𝒜.filter           (· ∈ A ∩ B) =
        𝒜.filter           (fun ω => p₁ (e ω).1 ∧ p₂ (e ω).2) := by
      ext ω; simp [𝓆                , hA_iff, hB_iff]
    rw [heq]
    exact hcard_prod p₁ p₂
  have hAc : (𝒜.filter           (· ∈ A)).card =
      (𝒜.filter           p₁).card * 𝒞            Ω₂ := by
    have heq : 𝒜.filter           (· ∈ A) =
        𝒜.filter           (fun ω => p₁ (e ω).1 ∧ True) := by
      ext ω; simp [hA_iff]
    rw [heq]
    simpa using hcard_prod p₁ (fun _ : Ω₂ => True)
  have hBc : (𝒜.filter           (· ∈ B)).card =
      𝒞            Ω₁ * (𝒜.filter           p₂).card := by
    have heq : 𝒜.filter           (· ∈ B) =
        𝒜.filter           (fun ω => True ∧ p₂ (e ω).2) := by
      ext ω; simp [hB_iff]
    rw [heq]
    simpa using hcard_prod (fun _ : Ω₁ => True) p₂
  have hΩ : 𝒞            ((i : ι) → α i) = 𝒞            Ω₁ * 𝒞            Ω₂ := by
    rw [𝓏                  e, 𝓑                ]
  have hΩ₁ : (𝒞            Ω₁ : ℝ) ≠ 0 := 𝓂.mpr                𝒶                   
  have hΩ₂ : (𝒞            Ω₂ : ℝ) ≠ 0 := 𝓂.mpr                𝒶                   
  unfold finProb
  rw [finCard_eq_card_filter (A ∩ B), finCard_eq_card_filter A, finCard_eq_card_filter B,
    hAB, hAc, hBc, hΩ]
  push_cast
  have h1 : ((𝒜.filter           p₁).card : ℝ) * (𝒞            Ω₂ : ℝ) /
      ((𝒞            Ω₁ : ℝ) * (𝒞            Ω₂ : ℝ)) =
      ((𝒜.filter           p₁).card : ℝ) / (𝒞            Ω₁ : ℝ) :=
    mul_div_mul_right _ _ hΩ₂
  have h2 : (𝒞            Ω₁ : ℝ) * ((𝒜.filter           p₂).card : ℝ) /
      ((𝒞            Ω₁ : ℝ) * (𝒞            Ω₂ : ℝ)) =
      ((𝒜.filter           p₂).card : ℝ) / (𝒞            Ω₂ : ℝ) :=
    mul_div_mul_left _ _ hΩ₁
  rw [h1, h2, mul_div_mul_comm]

private lemma finProb_inter_biInter_of_disjoint {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (K : Finset κ) (S₀ : Finset ι) (S : κ → Finset ι)
    (hdisj0 : ∀ k ∈ K, Disjoint S₀ (S k))
    (hdisj : (K : Set κ).PairwiseDisjoint S)
    {A : Set ((i : ι) → α i)} {E : κ → Set ((i : ι) → α i)}
    (hA : DependsOn S₀ A) (hE : ∀ k ∈ K, DependsOn (S k) (E k)) :
    finProb (A ∩ ⋂ k ∈ K, E k) = finProb A * ∏ k ∈ K, finProb (E k) := by
  classical
  induction K using 𝓷                   with
  | empty => simp
  | insert k s hk ih =>
    have hdisj0' : ∀ j ∈ s, Disjoint S₀ (S j) := fun j hj =>
      hdisj0 j (𝓔                        hj)
    have hdisj' : (s : Set κ).PairwiseDisjoint S :=
      hdisj.subset (𝕍.mpr                 (𝔱                    k s))
    have hE' : ∀ j ∈ s, DependsOn (S j) (E j) := fun j hj =>
      hE j (𝓔                        hj)
    have hset : A ∩ ⋂ j ∈ insert k s, E j = (A ∩ ⋂ j ∈ s, E j) ∩ E k := by
      ext ω
      simp only [𝓆                , 𝓒             , 𝓓                ]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun j hj => h2 j (Or.inr hj)⟩, h2 k (Or.inl rfl)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun j hj => ?_⟩
        rcases hj with rfl | hj
        · exact h3
        · exact h2 j hj
    rw [hset, 𝔳                  hk]
    have hdep_lhs : DependsOn (S₀ ∪ s.biUnion S) (A ∩ ⋂ j ∈ s, E j) :=
      hA.inter (DependsOn.biInter s S E hE')
    have hdisj_k : Disjoint (S₀ ∪ s.biUnion S) (S k) := by
      rw [𝕃                         ]
      refine ⟨hdisj0 k (𝓙                      k s), ?_⟩
      rw [𝕌                           ]
      intro j hj
      exact hdisj (𝓔                        hj) (𝓙                      k s) (fun h => hk (h ▸ hj))
    rw [finProb_inter_of_disjoint hdisj_k hdep_lhs (hE k (𝓙                      k s)),
      ih hdisj0' hdisj' hE']
    ring

private lemma finProb_coord_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (i₀ : ι) (v₀ : α i₀) :
    finProb {ω : (i : ι) → α i | ω i₀ = v₀} = 1 / (𝒞            (α i₀) : ℝ) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (p := fun i : ι => i = i₀) α
  let Ω₁ := (i : {i : ι // i = i₀}) → α i.1
  let Ω₂ := (i : {i : ι // i ≠ i₀}) → α i.1
  let he1 : Ω₁ ≃ α i₀ :=
    { toFun := fun f => f ⟨i₀, rfl⟩
      invFun := fun v j => j.2.symm ▸ v
      left_inv := fun f => by
        funext ⟨j, hj⟩
        subst hj
        rfl
      right_inv := fun v => rfl }
  have hcard1 : 𝒞            Ω₁ = 𝒞            (α i₀) := 𝓏                  he1
  have hcard_filt : (𝒜.filter           (fun ω : (i : ι) → α i => ω i₀ = v₀)).card =
      𝒞            Ω₂ := by
    refine 𝓜               (fun ω _ => (e ω).2) ?_ ?_ ?_
    · intro _ _; exact 𝒢               _
    · intro ω₁ h₁ ω₂ h₂ h2
      simp only [𝒥                , 𝒢              , true_and] at h₁ h₂
      funext i
      by_cases hi : i = i₀
      · subst hi; exact h₁.trans h₂.symm
      · exact congrFun h2 ⟨i, hi⟩
    · intro y _
      refine ⟨e.symm (he1.symm v₀, y), ?_, ?_⟩
      · simp only [𝒥                , 𝒢              , true_and]
        have h : (e (e.symm (he1.symm v₀, y))).1 ⟨i₀, rfl⟩ = he1.symm v₀ ⟨i₀, rfl⟩ := by
          rw [Equiv.apply_symm_apply]
        exact h
      · simp
  have hΩ : 𝒞            ((i : ι) → α i) = 𝒞            (α i₀) * 𝒞            Ω₂ := by
    rw [𝓏                  e, 𝓑                , hcard1]
  have hΩ₂ : (𝒞            Ω₂ : ℝ) ≠ 0 := 𝓂.mpr                𝒶                   
  unfold finProb
  rw [finCard_eq_card_filter]
  simp only [𝒪                ]
  rw [hcard_filt, hΩ]
  push_cast
  field_simp [hΩ₂]

private lemma finProb_split_const_fiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (p : ι → Prop) [DecidablePred p]
    (A : Set ((i : ι) → α i)) (P : ((i : {i // p i}) → α i.1) → Prop) (c : ℝ)
    (hzero : ∀ x y, ¬ P x →
      (Equiv.piEquivPiSubtypeProd p α).symm (x, y) ∉ A)
    (hconst : ∀ x, P x →
      finProb {y : (i : {i // ¬ p i}) → α i.1 |
        (Equiv.piEquivPiSubtypeProd p α).symm (x, y) ∈ A} = c) :
    finProb A = finProb {ω : (i : ι) → α i | P ((Equiv.piEquivPiSubtypeProd p α) ω).1} * c := by
  classical
  let e := Equiv.piEquivPiSubtypeProd p α
  let Ω₁ := (i : {i // p i}) → α i.1
  let Ω₂ := (i : {i // ¬ p i}) → α i.1
  have hΩ : 𝒞            ((i : ι) → α i) = 𝒞            Ω₁ * 𝒞            Ω₂ := by
    rw [𝓏                  e, 𝓑                ]
  have hcardA : (𝒜.filter           (· ∈ A)).card =
      ∑ x : Ω₁, (𝒜.filter           (fun y : Ω₂ => e.symm (x, y) ∈ A)).card := by
    have hbi : (𝒜.filter           (· ∈ A)).card =
        (𝒜.filter           (fun z : Ω₁ × Ω₂ => e.symm z ∈ A)).card := by
      refine 𝓜               (fun ω _ => e ω) ?_ ?_ ?_
      · intro ω hω; simp only [𝒥                , 𝒢              , true_and] at hω ⊢; simpa using hω
      · intro _ _ _ _ h; exact e.injective h
      · intro z hz; simp only [𝒥                , 𝒢              , true_and] at hz
        exact ⟨e.symm z, by simp [hz], by simp⟩
    rw [hbi]
    let emb : Ω₁ → Ω₂ ↪ Ω₁ × Ω₂ := fun x => ⟨fun y => (x, y), fun _ _ h => (Prod.mk.inj h).2⟩
    have hpart : 𝒜.filter           (fun z : Ω₁ × Ω₂ => e.symm z ∈ A) =
        (𝒜           : Finset Ω₁).biUnion
          (fun x => (𝒜.filter           (fun y : Ω₂ => e.symm (x, y) ∈ A)).map (emb x)) := by
      ext ⟨x, y⟩
      simp only [𝒥                , 𝒢              , true_and, 𝓃                 ,
        𝔈             , emb]
      constructor
      · intro h; exact ⟨x, y, h, rfl⟩
      · rintro ⟨x', y', h, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact h
    rw [hpart, 𝓣                  ]
    · simp
    · intro x₁ _ x₂ _ hne
      change Disjoint
        ((𝒜.filter           (fun y : Ω₂ => e.symm (x₁, y) ∈ A)).map (emb x₁))
        ((𝒜.filter           (fun y : Ω₂ => e.symm (x₂, y) ∈ A)).map (emb x₂))
      rw [𝒷                   ]
      intro z hz₁ hz₂
      simp only [𝔈             , emb] at hz₁ hz₂
      obtain ⟨_, _, rfl⟩ := hz₁
      obtain ⟨_, _, h2⟩ := hz₂
      exact hne (Prod.mk.inj h2).1.symm
  have hcardP : (𝒜.filter           (fun ω : (i : ι) → α i => P (e ω).1)).card =
      (𝒜.filter           P).card * 𝒞            Ω₂ := by
    have hbi : (𝒜.filter           (fun ω : (i : ι) → α i => P (e ω).1)).card =
        ((𝒜.filter           P) ×ˢ (𝒜           : Finset Ω₂)).card := by
      refine 𝓜               (fun ω _ => e ω) ?_ ?_ ?_
      · intro ω hω; simp only [𝒥                , 𝒢              , true_and] at hω
        simp [hω]
      · intro _ _ _ _ h; exact e.injective h
      · intro z hz; simp only [𝔾                 , 𝒥                , 𝒢              ,
          true_and, and_true] at hz
        exact ⟨e.symm z, by simp [hz], by simp⟩
    rw [hbi, 𝓸                  , 𝒵               ]
  have hΩ₁ : (𝒞            Ω₁ : ℝ) ≠ 0 := 𝓂.mpr                𝒶                   
  have hΩ₂ : (𝒞            Ω₂ : ℝ) ≠ 0 := 𝓂.mpr                𝒶                   
  have hsum : (∑ x : Ω₁,
      ((𝒜.filter           (fun y : Ω₂ => e.symm (x, y) ∈ A)).card : ℝ)) =
      ((𝒜.filter           P).card : ℝ) * (c * (𝒞            Ω₂ : ℝ)) := by
    have hterm : ∀ x : Ω₁,
        ((𝒜.filter           (fun y : Ω₂ => e.symm (x, y) ∈ A)).card : ℝ) =
        if P x then c * (𝒞            Ω₂ : ℝ) else 0 := by
      intro x
      split_ifs with hx
      · have hc := hconst x hx
        unfold finProb at hc
        rw [finCard_eq_card_filter] at hc
        simp only [𝒪                ] at hc
        rw [← hc, div_mul_cancel₀ _ hΩ₂]
      · have hempty : 𝒜.filter           (fun y : Ω₂ => e.symm (x, y) ∈ A) = ∅ := by
          ext y
          simp only [𝒥                , 𝒢              , true_and, 𝔴                  , iff_false]
          exact hzero x y hx
        simp [hempty]
    simp_rw [hterm]
    rw [𝓫             , 𝓠                    , add_zero, 𝒱               , nsmul_eq_mul]
  unfold finProb
  rw [finCard_eq_card_filter A, finCard_eq_card_filter]
  simp only [𝒪                ]
  rw [hcardA, hcardP, hΩ]
  push_cast
  rw [hsum]
  field_simp [hΩ₁, hΩ₂]

/- ### Section 3: Nested dyadic grids, cell indices, and crossing counts -/

private lemma exists_two_pow_ge (x : ℝ) : ∃ k : ℕ, x ≤ (2 : ℝ) ^ k := by
  obtain ⟨n, hn⟩ := exists_nat_ge x
  refine ⟨n, le_trans hn ?_⟩
  exact_mod_cast le_of_lt (𝒻                   (n := n))

private noncomputable def gridExp (b : ℕ → ℝ) (j : ℕ) : ℕ := by
  classical exact 𝓋        (exists_two_pow_ge (1 / b j))

private noncomputable def gridSize (b : ℕ → ℝ) (j : ℕ) : ℕ :=
  2 ^ gridExp b j

private lemma gridSize_pos (b : ℕ → ℝ) (j : ℕ) : 0 < gridSize b j := by
  unfold gridSize
  positivity

private lemma inv_le_gridSize (b : ℕ → ℝ) (j : ℕ) :
    1 / b j ≤ (gridSize b j : ℝ) := by
  classical
  unfold gridSize gridExp
  simpa using 𝒾             (exists_two_pow_ge (1 / b j))

private lemma four_le_gridSize {b : ℕ → ℝ} (hb : StrictAnti b) (hpos : ∀ n, 0 < b n)
    (hb0 : 2 * b 0 < 1 / 2) (j : ℕ) : 4 ≤ gridSize b j := by
  have hbj : b j ≤ b 0 := hb.antitone (𝓍           j)
  have h4 : (4 : ℝ) < 1 / b j := by
    rw [lt_div_iff₀ (hpos j)]
    linarith
  have hle : (4 : ℝ) ≤ (gridSize b j : ℝ) := le_trans (le_of_lt h4) (inv_le_gridSize b j)
  exact_mod_cast hle

private lemma gridSize_lt_two_div {b : ℕ → ℝ} (hb : StrictAnti b) (hpos : ∀ n, 0 < b n)
    (hb0 : 2 * b 0 < 1 / 2) (j : ℕ) : (gridSize b j : ℝ) < 2 / b j := by
  classical
  have hbj : b j ≤ b 0 := hb.antitone (𝓍           j)
  have hgt1 : (1 : ℝ) < 1 / b j := by
    rw [lt_div_iff₀ (hpos j)]
    linarith
  have hk_ne : gridExp b j ≠ 0 := by
    intro h0
    have hle := inv_le_gridSize b j
    rw [gridSize, h0, pow_zero] at hle
    norm_num at hle
    have : 1 / b j = (b j)⁻¹ := one_div (b j)
    linarith
  obtain ⟨k, hk⟩ := 𝓅                             hk_ne
  have hmin : ¬ (1 / b j ≤ (2 : ℝ) ^ k) :=
    𝓢            (exists_two_pow_ge (1 / b j)) (by rw [← gridExp, hk]; omega)
  have hlt : (2 : ℝ) ^ k < 1 / b j := not_le.mp hmin
  unfold gridSize
  rw [hk, pow_succ]
  push_cast
  have h2 : 2 * (1 / b j) = 2 / b j := by ring
  linarith

private lemma gridExp_mono {b : ℕ → ℝ} (hb : StrictAnti b) (hpos : ∀ n, 0 < b n) :
    Monotone (gridExp b) := by
  classical
  intro i j hij
  unfold gridExp
  apply 𝔟          
  have h1 : b j ≤ b i := hb.antitone hij
  have h2 : 1 / b i ≤ 1 / b j := one_div_le_one_div_of_le (hpos j) h1
  exact le_trans h2 (𝒾             (exists_two_pow_ge (1 / b j)))

private lemma gridSize_dvd {b : ℕ → ℝ} (hb : StrictAnti b) (hpos : ∀ n, 0 < b n)
    {i j : ℕ} (hij : i ≤ j) : gridSize b i ∣ gridSize b j :=
  pow_dvd_pow 2 (gridExp_mono hb hpos hij)

private noncomputable def cellIdx (N : ℕ) (hN : 0 < N) (z : ℝ) : Fin N :=
  ⟨(𝒩         ((N : ℝ) * z) % (N : ℤ)).toNat, by
    have hN0 : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
    have hnn : 0 ≤ 𝒩         ((N : ℝ) * z) % (N : ℤ) := 𝓉               _ (ne_of_gt hN0)
    have hlt : 𝒩         ((N : ℝ) * z) % (N : ℤ) < (N : ℤ) := 𝔄                  _ hN0
    omega⟩

private lemma cellIdx_eq_of_floor_eq {N : ℕ} (hN : 0 < N) {z₁ z₂ : ℝ}
    (h : 𝒩         ((N : ℝ) * z₁) = 𝒩         ((N : ℝ) * z₂)) :
    cellIdx N hN z₁ = cellIdx N hN z₂ := by
  ext
  simp [cellIdx, h]

private lemma floor_mul_eq_ediv {N q : ℕ} (hq : 0 < q) (z : ℝ) :
    𝒩         ((N : ℝ) * z) = 𝒩         (((N * q : ℕ) : ℝ) * z) / (q : ℤ) := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set k : ℤ := 𝒩         (((N * q : ℕ) : ℝ) * z)
  set m : ℤ := k / (q : ℤ)
  have hrem_nn : 0 ≤ k % (q : ℤ) := 𝓉               k (ne_of_gt hqZ)
  have hrem_lt : k % (q : ℤ) < (q : ℤ) := 𝔄                  k hqZ
  have hdiv : (q : ℤ) * m + k % (q : ℤ) = k := by
    have := Int.emod_add_mul_ediv k (q : ℤ)
    linarith
  have h1 : (m : ℝ) * (q : ℝ) ≤ (k : ℝ) := by
    have : m * (q : ℤ) ≤ k := by linarith
    exact_mod_cast this
  have h2 : (k : ℝ) + 1 ≤ ((m : ℝ) + 1) * (q : ℝ) := by
    have : k + 1 ≤ (m + 1) * (q : ℤ) := by linarith
    exact_mod_cast this
  have hfl_le : (k : ℝ) ≤ ((N * q : ℕ) : ℝ) * z := 𝓈            _
  have hfl_lt : ((N * q : ℕ) : ℝ) * z < (k : ℝ) + 1 := 𝒸                    _
  have hmul : ((N * q : ℕ) : ℝ) * z = ((N : ℝ) * z) * (q : ℝ) := by push_cast; ring
  rw [hmul] at hfl_le hfl_lt
  have hlo : (m : ℝ) ≤ (N : ℝ) * z := le_of_mul_le_mul_right (le_trans h1 hfl_le) hqR
  have hhi : (N : ℝ) * z < (m : ℝ) + 1 := lt_of_mul_lt_mul_right (lt_of_lt_of_le hfl_lt h2) hqR.le
  exact 𝓛.mpr                ⟨hlo, hhi⟩

private lemma cellIdx_eq_of_dvd {N N' : ℕ} (hN : 0 < N) (hN' : 0 < N') (hdvd : N ∣ N')
    {z₁ z₂ : ℝ} (h : cellIdx N' hN' z₁ = cellIdx N' hN' z₂) :
    cellIdx N hN z₁ = cellIdx N hN z₂ := by
  obtain ⟨q, rfl⟩ := hdvd
  have hq : 0 < q := by
    by_contra hq0
    have hqeq : q = 0 := by omega
    subst hqeq
    omega
  have hval : (𝒩         (((N * q : ℕ) : ℝ) * z₁) % ((N * q : ℕ) : ℤ)).toNat =
      (𝒩         (((N * q : ℕ) : ℝ) * z₂) % ((N * q : ℕ) : ℤ)).toNat :=
    congrArg Fin.val h
  have hN'Z : (0 : ℤ) < ((N * q : ℕ) : ℤ) := by exact_mod_cast hN'
  have hmod : 𝒩         (((N * q : ℕ) : ℝ) * z₁) % ((N * q : ℕ) : ℤ) =
      𝒩         (((N * q : ℕ) : ℝ) * z₂) % ((N * q : ℕ) : ℤ) := by
    have hnn1 := 𝓉               (𝒩         (((N * q : ℕ) : ℝ) * z₁)) (ne_of_gt hN'Z)
    have hnn2 := 𝓉               (𝒩         (((N * q : ℕ) : ℝ) * z₂)) (ne_of_gt hN'Z)
    omega
  set k₁ := 𝒩         (((N * q : ℕ) : ℝ) * z₁)
  set k₂ := 𝒩         (((N * q : ℕ) : ℝ) * z₂)
  have hdvdZ : ((N * q : ℕ) : ℤ) ∣ (k₂ - k₁) := by
    rw [𝓵                       , 𝔛           , hmod, sub_self, 𝔗            ]
  obtain ⟨c, hc⟩ := hdvdZ
  have hk2 : k₂ = k₁ + (q : ℤ) * ((N : ℤ) * c) := by push_cast at hc; linarith
  have hqZ : (q : ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hq)
  have hediv : k₂ / (q : ℤ) = k₁ / (q : ℤ) + (N : ℤ) * c := by
    rw [hk2, Int.add_mul_ediv_left _ _ hqZ]
  have hmodN : (k₂ / (q : ℤ)) % (N : ℤ) = (k₁ / (q : ℤ)) % (N : ℤ) := by
    rw [hediv, Int.add_mul_emod_self_left]
  ext
  simp only [cellIdx]
  rw [floor_mul_eq_ediv hq z₁, floor_mul_eq_ediv hq z₂]
  exact congrArg Int.toNat hmodN.symm

private lemma cellIdx_ne_of_sep {N : ℕ} (hN4 : 4 ≤ N) {y₁ y₂ : ℝ}
    (hlo : 1 / (N : ℝ) ≤ y₂ - y₁) (hhi : y₂ - y₁ < 1 / 2) :
    cellIdx N (by omega) y₁ ≠ cellIdx N (by omega) y₂ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set k₁ := 𝒩         ((N : ℝ) * y₁)
  set k₂ := 𝒩         ((N : ℝ) * y₂)
  have h1 : (k₁ : ℝ) + 1 ≤ (N : ℝ) * y₂ := by
    have hfl := 𝓈            ((N : ℝ) * y₁)
    have hmul : 1 ≤ (N : ℝ) * (y₂ - y₁) := by
      have := mul_le_mul_of_nonneg_left hlo (le_of_lt hNpos)
      rwa [mul_one_div_cancel (ne_of_gt hNpos)] at this
    linarith
  have hk12 : k₁ + 1 ≤ k₂ := by
    have hle : ((k₁ + 1 : ℤ) : ℝ) ≤ (N : ℝ) * y₂ := by push_cast; linarith
    exact 𝔜.mpr            hle
  have h2 : (k₂ : ℝ) < (k₁ : ℝ) + (N : ℝ) := by
    have hfl1 := 𝒸                    ((N : ℝ) * y₁)
    have hfl2 := 𝓈            ((N : ℝ) * y₂)
    have hN4R : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    nlinarith
  have hkdiff : k₂ - k₁ < (N : ℤ) := by
    have : (k₂ : ℝ) - (k₁ : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this
  intro heq
  have hval : (k₁ % (N : ℤ)).toNat = (k₂ % (N : ℤ)).toNat := congrArg Fin.val heq
  have hNZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast (by omega : 0 < N)
  have hnn1 := 𝓉               k₁ (ne_of_gt hNZ)
  have hnn2 := 𝓉               k₂ (ne_of_gt hNZ)
  have hmod : k₁ % (N : ℤ) = k₂ % (N : ℤ) := by omega
  have hdvd : (N : ℤ) ∣ (k₂ - k₁) := by
    rw [𝓵                       , 𝔛           , hmod, sub_self, 𝔗            ]
  have hpos_diff : 0 < k₂ - k₁ := by omega
  have hle_diff : (N : ℤ) ≤ k₂ - k₁ := Int.le_of_dvd hpos_diff hdvd
  omega

private lemma window_cells_distinct {b : ℕ → ℝ} (hb : StrictAnti b) (hpos : ∀ n, 0 < b n)
    (hb0 : 2 * b 0 < 1 / 2) (hup : ∀ n, b (n + 1) ≤ (1 / 2) * b n)
    {u v j : ℕ} (hvj : v ≤ j) (x : ℝ) {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    (∀ n ∈ Icc u v, cellIdx (gridSize b j) (gridSize_pos b j) (x + t * b n) ≠
        cellIdx (gridSize b j) (gridSize_pos b j) x) ∧
    (∀ n₁ ∈ Icc u v, ∀ n₂ ∈ Icc u v, n₁ ≠ n₂ →
        cellIdx (gridSize b j) (gridSize_pos b j) (x + t * b n₁) ≠
        cellIdx (gridSize b j) (gridSize_pos b j) (x + t * b n₂)) := by
  have hN4 : 4 ≤ gridSize b v := four_le_gridSize hb hpos hb0 v
  have hdvd : gridSize b v ∣ gridSize b j := gridSize_dvd hb hpos hvj
  have hinv : 1 / (gridSize b v : ℝ) ≤ b v := by
    have h1 := inv_le_gridSize b v
    have hNpos : (0 : ℝ) < (gridSize b v : ℝ) := by exact_mod_cast gridSize_pos b v
    rw [div_le_iff₀ hNpos]
    rw [div_le_iff₀ (hpos v)] at h1
    linarith
  constructor
  · intro n hn heq
    have heqv := cellIdx_eq_of_dvd (gridSize_pos b v) (gridSize_pos b j) hdvd heq
    have hlo : 1 / (gridSize b v : ℝ) ≤ (x + t * b n) - x := by
      have hbn : b v ≤ b n := hb.antitone hn.2
      nlinarith [ht.1, hpos v]
    have hhi : (x + t * b n) - x < 1 / 2 := by
      have hbn : b n ≤ b 0 := hb.antitone (𝓍           n)
      nlinarith [ht.2, hpos n]
    exact cellIdx_ne_of_sep hN4 hlo hhi heqv.symm
  · intro n₁ hn₁ n₂ hn₂ hne heq
    have heqv := cellIdx_eq_of_dvd (gridSize_pos b v) (gridSize_pos b j) hdvd heq
    wlog hlt : n₁ < n₂ generalizing n₁ n₂
    · exact this n₂ hn₂ n₁ hn₁ hne.symm heq.symm heqv.symm (by omega)
    have hstep : b n₂ ≤ (1 / 2) * b n₁ := by
      have h1 : b n₂ ≤ b (n₁ + 1) := hb.antitone (by omega)
      exact le_trans h1 (hup n₁)
    have hbn1 : b v ≤ (1 / 2) * b n₁ := by
      have hv_ge : n₁ + 1 ≤ v := Nat.succ_le_of_lt (lt_of_lt_of_le hlt hn₂.2)
      have h1 : b v ≤ b (n₁ + 1) := hb.antitone hv_ge
      exact le_trans h1 (hup n₁)
    have hlo : 1 / (gridSize b v : ℝ) ≤ (x + t * b n₁) - (x + t * b n₂) := by
      nlinarith [ht.1, hpos n₁]
    have hhi : (x + t * b n₁) - (x + t * b n₂) < 1 / 2 := by
      have hbn : b n₁ ≤ b 0 := hb.antitone (𝓍           n₁)
      nlinarith [ht.1, ht.2, hpos n₂]
    exact cellIdx_ne_of_sep hN4 hlo hhi heqv.symm

private noncomputable def crossingFinset (N : ℕ) (x δ : ℝ) : Finset ℝ := by
  classical
  exact (𝒯          (𝒩         ((N : ℝ) * (x + δ)) + 1)
    (𝒩         ((N : ℝ) * (x + 2 * δ)))).image (fun k : ℤ => ((k : ℝ) / (N : ℝ) - x) / δ)

private lemma crossingFinset_subset_Ioc {N : ℕ} (hN : 0 < N) (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ s ∈ crossingFinset N x δ, s ∈ Ioc (1 : ℝ) 2 := by
  classical
  intro s hs
  unfold crossingFinset at hs
  rw [𝓁               ] at hs
  obtain ⟨k, hk, rfl⟩ := hs
  rw [𝓊             ] at hk
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hlo : (N : ℝ) * (x + δ) < (k : ℝ) := by
    have h1 : (𝒩         ((N : ℝ) * (x + δ)) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk.1
    linarith [𝒸                    ((N : ℝ) * (x + δ))]
  have hhi : (k : ℝ) ≤ (N : ℝ) * (x + 2 * δ) :=
    le_trans (by exact_mod_cast hk.2) (𝓈            _)
  constructor
  · rw [lt_div_iff₀ hδ]
    have hdiv : x + δ < (k : ℝ) / (N : ℝ) := (lt_div_iff₀ hNpos).mpr (by linarith)
    linarith
  · rw [div_le_iff₀ hδ]
    have hdiv : (k : ℝ) / (N : ℝ) ≤ x + 2 * δ := (div_le_iff₀ hNpos).mpr (by linarith)
    linarith

private lemma card_crossingFinset_le {N : ℕ} (hN : 0 < N) (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ((crossingFinset N x δ).card : ℝ) ≤ (N : ℝ) * δ + 1 := by
  classical
  unfold crossingFinset
  have hle : ((𝒯          (𝒩         ((N : ℝ) * (x + δ)) + 1)
      (𝒩         ((N : ℝ) * (x + 2 * δ)))).image
      (fun k : ℤ => ((k : ℝ) / (N : ℝ) - x) / δ)).card ≤
      (𝒯          (𝒩         ((N : ℝ) * (x + δ)) + 1)
      (𝒩         ((N : ℝ) * (x + 2 * δ)))).card := 𝕓                   
  refine le_trans (𝓖.mpr           hle) ?_
  rw [Int.card_Icc]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set a := 𝒩         ((N : ℝ) * (x + δ))
  set c := 𝒩         ((N : ℝ) * (x + 2 * δ))
  by_cases h : c + 1 - (a + 1) ≤ 0
  · have hz : (c + 1 - (a + 1)).toNat = 0 := Int.toNat_of_nonpos h
    rw [hz]
    simp only [Nat.cast_zero]
    positivity
  · push Not at h
    have hto : ((c + 1 - (a + 1)).toNat : ℝ) = (c : ℝ) - (a : ℝ) := by
      have h1 : ((c + 1 - (a + 1)).toNat : ℤ) = c - a := by omega
      exact_mod_cast h1
    rw [hto]
    have hfa := 𝒸                    ((N : ℝ) * (x + δ))
    have hfc := 𝓈            ((N : ℝ) * (x + 2 * δ))
    linarith

private lemma floor_eq_of_no_crossing {N : ℕ} (hN : 0 < N) (x : ℝ) {δ : ℝ} (hδ : 0 < δ)
    {t₀ t : ℝ} (ht₀ : 1 ≤ t₀) (hle : t₀ ≤ t) (ht : t ≤ 2)
    (hno : ∀ s ∈ crossingFinset N x δ, ¬ (t₀ < s ∧ s ≤ t)) :
    𝒩         ((N : ℝ) * (x + t * δ)) = 𝒩         ((N : ℝ) * (x + t₀ * δ)) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNδ : 0 < (N : ℝ) * δ := mul_pos hNpos hδ
  set m : ℤ := 𝒩         ((N : ℝ) * (x + t₀ * δ))
  apply 𝓛.mpr               
  constructor
  · have h1 : (m : ℝ) ≤ (N : ℝ) * (x + t₀ * δ) := 𝓈            _
    have h2 : (N : ℝ) * (x + t₀ * δ) ≤ (N : ℝ) * (x + t * δ) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hNpos.le
    exact le_trans h1 h2
  · by_contra hge
    push Not at hge
    set s : ℝ := (((m + 1 : ℤ) : ℝ) / (N : ℝ) - x) / δ
    have hm_gt : (N : ℝ) * (x + t₀ * δ) < ((m + 1 : ℤ) : ℝ) := by
      push_cast; exact 𝒸                    _
    have hs_gt : t₀ < s := by
      rw [lt_div_iff₀ hδ]
      have : x + t₀ * δ < ((m + 1 : ℤ) : ℝ) / (N : ℝ) := (lt_div_iff₀ hNpos).mpr (by linarith)
      linarith
    have hs_le : s ≤ t := by
      rw [div_le_iff₀ hδ]
      have : ((m + 1 : ℤ) : ℝ) / (N : ℝ) ≤ x + t * δ := (div_le_iff₀ hNpos).mpr (by push_cast; linarith)
      linarith
    have hmem : s ∈ crossingFinset N x δ := by
      unfold crossingFinset
      rw [𝓁               ]
      refine ⟨m + 1, ?_, rfl⟩
      rw [𝓊             ]
      constructor
      · have h1 : (N : ℝ) * (x + δ) ≤ (N : ℝ) * (x + t₀ * δ) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hNpos.le
        have h2 : 𝒩         ((N : ℝ) * (x + δ)) ≤ m := Int.floor_mono h1
        omega
      · have h1 : (N : ℝ) * (x + t * δ) ≤ (N : ℝ) * (x + 2 * δ) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hNpos.le
        have h2 : ((m + 1 : ℤ) : ℝ) ≤ (N : ℝ) * (x + 2 * δ) := by push_cast; linarith
        exact 𝔜.mpr            h2
    exact hno s hmem ⟨hs_gt, hs_le⟩

/- ### Section 4: Complete (m + 1)-ary routing tree, preorder windows, and local tests -/

private abbrev InternalNode (m d : ℕ) := Σ k : Fin d, (Fin k.1 → Fin (m + 1))

private abbrev Edge (m d : ℕ) := InternalNode m d × Fin m

private abbrev Leaf (m d : ℕ) := Fin d → Fin (m + 1)

private def treeSpan (m g : ℕ) (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | h + 1 => m * (r (h + 1) + g + treeSpan m g r h + g) + treeSpan m g r h

private def startPath (m d g : ℕ) (r : ℕ → ℕ) : (k : ℕ) → (Fin k → Fin (m + 1)) → ℕ
  | 0, _ => 0
  | k + 1, p =>
    let prev : Fin k → Fin (m + 1) := fun i => p i.castSucc
    let c := p (Fin.last k)
    let h := d - (k + 1)
    startPath m d g r k prev +
      c.1 * (r (h + 1) + g + treeSpan m g r h + g) +
      (if c.1 < m then r (h + 1) + g else 0)

private lemma startPath_snoc (m d g : ℕ) (r : ℕ → ℕ) {k : ℕ}
    (p : Fin k → Fin (m + 1)) (c : Fin (m + 1)) :
    startPath m d g r (k + 1) (Fin.snoc p c) =
      startPath m d g r k p +
      c.1 * (r (d - (k + 1) + 1) + g + treeSpan m g r (d - (k + 1)) + g) +
      (if c.1 < m then r (d - (k + 1) + 1) + g else 0) := by
  simp only [startPath, Fin.snoc_castSucc, Fin.snoc_last]

private lemma startPath_step_bounds (m d g : ℕ) (r : ℕ → ℕ) {k : ℕ} (hk : k < d)
    (p : Fin (k + 1) → Fin (m + 1)) :
    startPath m d g r k (fun i => p i.castSucc) ≤ startPath m d g r (k + 1) p ∧
    startPath m d g r (k + 1) p + treeSpan m g r (d - (k + 1)) ≤
      startPath m d g r k (fun i => p i.castSucc) + treeSpan m g r (d - k) := by
  have hd_eq : d - k = d - (k + 1) + 1 := by omega
  set h := d - (k + 1)
  set c := p (Fin.last k)
  set blk := r (h + 1) + g + treeSpan m g r h + g
  simp only [startPath]
  constructor
  · omega
  · rw [hd_eq, treeSpan]
    by_cases hcm : c.1 < m
    · rw [if_pos hcm]
      have h1 : (c.1 + 1) * blk ≤ m * blk := 𝒰                    blk hcm
      have h2 : c.1 * blk + (r (h + 1) + g) + treeSpan m g r h ≤ (c.1 + 1) * blk := by
        rw [𝓥          , one_mul]; omega
      change startPath m d g r k (fun i => p i.castSucc) + c.1 * blk + (r (h + 1) + g) +
        treeSpan m g r h ≤
        startPath m d g r k (fun i => p i.castSucc) + (m * blk + treeSpan m g r h)
      omega
    · have hceq : c.1 = m := by omega
      rw [if_neg hcm]
      change startPath m d g r k (fun i => p i.castSucc) + c.1 * blk + 0 + treeSpan m g r h ≤
        startPath m d g r k (fun i => p i.castSucc) + (m * blk + treeSpan m g r h)
      rw [hceq]
      omega

private lemma startPath_prefix_bounds (m d g : ℕ) (r : ℕ → ℕ) :
    ∀ {k₂ : ℕ}, k₂ ≤ d → ∀ {k₁ : ℕ} (hk₁ : k₁ ≤ k₂) (p : Fin k₂ → Fin (m + 1)),
      startPath m d g r k₁ (fun i => p ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩) ≤ startPath m d g r k₂ p ∧
      startPath m d g r k₂ p + treeSpan m g r (d - k₂) ≤
        startPath m d g r k₁ (fun i => p ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩) + treeSpan m g r (d - k₁) := by
  intro k₂
  induction k₂ with
  | zero =>
    intro _ k₁ hk₁ p
    have hk10 : k₁ = 0 := by omega
    subst hk10
    simp [startPath]
  | succ k₂ ih =>
    intro hk₂ k₁ hk₁ p
    by_cases heq : k₁ = k₂ + 1
    · subst heq
      have hp : (fun i : Fin (k₂ + 1) => p ⟨i.1, i.2⟩) = p := by funext i; rfl
      rw [hp]
      exact ⟨le_rfl, le_rfl⟩
    · have hk₁' : k₁ ≤ k₂ := by omega
      have hprev := ih (by omega) hk₁' (fun i : Fin k₂ => p i.castSucc)
      have hstep := startPath_step_bounds m d g r (by omega : k₂ < d) p
      have hpeq : (fun i : Fin k₁ => (fun j : Fin k₂ => p j.castSucc) ⟨i.1, lt_of_lt_of_le i.2 hk₁'⟩) =
          (fun i : Fin k₁ => p ⟨i.1, lt_of_lt_of_le i.2 hk₁⟩) := by
        funext i; rfl
      rw [hpeq] at hprev
      exact ⟨le_trans hprev.1 hstep.1, by omega⟩

private def uStart (m d g : ℕ) (r : ℕ → ℕ) (e : Edge m d) : ℕ :=
  startPath m d g r e.1.1.1 e.1.2 +
    e.2.1 * (r (d - e.1.1.1) + g + treeSpan m g r (d - e.1.1.1 - 1) + g)

private def vEnd (m d g : ℕ) (r : ℕ → ℕ) (e : Edge m d) : ℕ :=
  uStart m d g r e + r (d - e.1.1.1) - 1

private def vStar (m d g : ℕ) (r : ℕ → ℕ) (e : Edge m d) : ℕ :=
  uStart m d g r e + 2 * r (d - e.1.1.1) - 1

private def leafParent (m d : ℕ) (hd : 1 ≤ d) (ℓ : Leaf m d) : InternalNode m d :=
  ⟨⟨d - 1, by omega⟩, fun i => ℓ ⟨i.1, by omega⟩⟩

private def leafIdx (m d g : ℕ) (r : ℕ → ℕ) (hm : 1 ≤ m) (hd : 1 ≤ d) (ℓ : Leaf m d) : ℕ :=
  let c := ℓ ⟨d - 1, by omega⟩
  if hc : c.1 < m then
    vEnd m d g r (leafParent m d hd ℓ, ⟨c.1, hc⟩)
  else
    vEnd m d g r (leafParent m d hd ℓ, ⟨m - 1, by omega⟩)

private structure Cfg where
  b : ℕ → ℝ
  hb : StrictAnti b
  hpos : ∀ n, 0 < b n
  hb0 : 2 * b 0 < 1 / 2
  hup : ∀ n, b (n + 1) ≤ (1 / 2) * b n
  α : ℝ
  hα_pos : 0 < α
  hα_le1 : α ≤ 1
  m : ℕ
  hm : 1 ≤ m
  d : ℕ
  hd : 1 ≤ d
  g : ℕ
  q : ℕ
  hq : 1 ≤ q
  r : ℕ → ℕ
  hr : ∀ h, 1 ≤ h → 1 ≤ r h ∧ g + treeSpan m g r (h - 1) ≤ r h
  hwin : ∀ e : Edge m d,
    b (uStart m d g r e) / b (vStar m d g r e) ≤ (α⁻¹) ^ (2 * r (d - e.1.1.1))


private lemma Cfg.r_pos (C : Cfg) {h : ℕ} (hh : 1 ≤ h) : 1 ≤ C.r h :=
  (C.hr h hh).1

private lemma Cfg.r_ge_span (C : Cfg) {h : ℕ} (hh : 1 ≤ h) :
    C.g + treeSpan C.m C.g C.r (h - 1) ≤ C.r h :=
  (C.hr h hh).2

private lemma Cfg.uStart_le_vEnd (C : Cfg) (e : Edge C.m C.d) :
    uStart C.m C.d C.g C.r e ≤ vEnd C.m C.d C.g C.r e := by
  have hr1 : 1 ≤ C.r (C.d - e.1.1.1) := C.r_pos (by have := e.1.1.2; omega)
  unfold vEnd
  omega

private lemma Cfg.vEnd_add_one (C : Cfg) (e : Edge C.m C.d) :
    vEnd C.m C.d C.g C.r e + 1 = uStart C.m C.d C.g C.r e + C.r (C.d - e.1.1.1) := by
  have hr1 : 1 ≤ C.r (C.d - e.1.1.1) := C.r_pos (by have := e.1.1.2; omega)
  unfold vEnd
  omega

private lemma Cfg.vEnd_le_vStar (C : Cfg) (e : Edge C.m C.d) :
    vEnd C.m C.d C.g C.r e ≤ vStar C.m C.d C.g C.r e := by
  unfold vEnd vStar
  omega

private lemma Cfg.vStar_sub_uStart (C : Cfg) (e : Edge C.m C.d) :
    vStar C.m C.d C.g C.r e - uStart C.m C.d C.g C.r e ≤ 2 * C.r (C.d - e.1.1.1) := by
  unfold vStar
  omega

private lemma Cfg.vEnd_lt_start_add_span (C : Cfg) (e : Edge C.m C.d) :
    vEnd C.m C.d C.g C.r e <
      startPath C.m C.d C.g C.r e.1.1.1 e.1.2 + treeSpan C.m C.g C.r (C.d - e.1.1.1) := by
  have hk : e.1.1.1 < C.d := e.1.1.2
  have hd_eq : C.d - e.1.1.1 = (C.d - e.1.1.1 - 1) + 1 := by omega
  set h := C.d - e.1.1.1 - 1
  set blk := C.r (h + 1) + C.g + treeSpan C.m C.g C.r h + C.g
  have h1 : (e.2.1 + 1) * blk ≤ C.m * blk := 𝒰                    blk e.2.2
  have hr1 : 1 ≤ C.r (h + 1) := C.r_pos (by omega)
  have hsub_eq : h + 1 - 1 = h := 𝔃                  h 1
  have hv : vEnd C.m C.d C.g C.r e + 1 =
      startPath C.m C.d C.g C.r e.1.1.1 e.1.2 + e.2.1 * blk + C.r (h + 1) := by
    rw [C.vEnd_add_one, uStart, hd_eq, hsub_eq]
  rw [hd_eq, treeSpan]
  have h2 : e.2.1 * blk + C.r (h + 1) ≤ (e.2.1 + 1) * blk := by
    rw [𝓥          , one_mul]; omega
  change vEnd C.m C.d C.g C.r e <
    startPath C.m C.d C.g C.r e.1.1.1 e.1.2 + (C.m * blk + treeSpan C.m C.g C.r h)
  omega

private lemma Cfg.vEnd_lt_treeSpan (C : Cfg) (e : Edge C.m C.d) :
    vEnd C.m C.d C.g C.r e < treeSpan C.m C.g C.r C.d := by
  have h1 := C.vEnd_lt_start_add_span e
  have h2 := (startPath_prefix_bounds C.m C.d C.g C.r (le_of_lt e.1.1.2)
    (𝓍           e.1.1.1) e.1.2).2
  simp only [startPath, 𝔘           , zero_add] at h2
  omega

private lemma Cfg.leafIdx_lt_treeSpan (C : Cfg) (ℓ : Leaf C.m C.d) :
    leafIdx C.m C.d C.g C.r C.hm C.hd ℓ < treeSpan C.m C.g C.r C.d := by
  unfold leafIdx
  dsimp only
  split_ifs
  · exact C.vEnd_lt_treeSpan _
  · exact C.vEnd_lt_treeSpan _

private lemma Cfg.edge_inSubtree_bounds (C : Cfg) (P : InternalNode C.m C.d) (i : Fin C.m)
    (e' : Edge C.m C.d) (hgt : P.1.1 < e'.1.1.1)
    (hpref : ∀ a : Fin P.1.1, e'.1.2 ⟨a.1, lt_trans a.2 hgt⟩ = P.2 a)
    (hstep : e'.1.2 ⟨P.1.1, hgt⟩ = i.castSucc) :
    vEnd C.m C.d C.g C.r (P, i) + C.g + 1 ≤ uStart C.m C.d C.g C.r e' ∧
    vEnd C.m C.d C.g C.r e' ≤ vStar C.m C.d C.g C.r (P, i) := by
  set k := P.1.1
  have hk : k < C.d := P.1.2
  have hk1 : k + 1 ≤ e'.1.1.1 := by omega
  have hb := startPath_prefix_bounds C.m C.d C.g C.r (le_of_lt e'.1.1.2) hk1 e'.1.2
  have hpeq : (fun a : Fin (k + 1) => e'.1.2 ⟨a.1, lt_of_lt_of_le a.2 hk1⟩) =
      Fin.snoc P.2 i.castSucc := by
    funext ⟨a, ha⟩
    by_cases hlt : a < k
    · have h1 : (⟨a, ha⟩ : Fin (k + 1)) = (⟨a, hlt⟩ : Fin k).castSucc := rfl
      rw [h1, Fin.snoc_castSucc]
      exact hpref ⟨a, hlt⟩
    · have heq : a = k := by omega
      subst heq
      have h1 : (⟨k, ha⟩ : Fin (k + 1)) = Fin.last k := rfl
      rw [h1, Fin.snoc_last]
      exact hstep
  rw [hpeq, startPath_snoc] at hb
  have hd_eq : C.d - (k + 1) + 1 = C.d - k := by omega
  have hd_eq2 : C.d - (k + 1) = C.d - k - 1 := by omega
  rw [hd_eq, hd_eq2, Fin.val_castSucc, if_pos i.2] at hb
  have hstart_eq : startPath C.m C.d C.g C.r k P.2 +
      i.1 * (C.r (C.d - k) + C.g + treeSpan C.m C.g C.r (C.d - k - 1) + C.g) +
      (C.r (C.d - k) + C.g) = vEnd C.m C.d C.g C.r (P, i) + C.g + 1 := by
    have hv := C.vEnd_add_one (P, i)
    unfold uStart at hv
    change vEnd C.m C.d C.g C.r (P, i) + 1 =
      startPath C.m C.d C.g C.r k P.2 +
      i.1 * (C.r (C.d - k) + C.g + treeSpan C.m C.g C.r (C.d - k - 1) + C.g) + C.r (C.d - k) at hv
    omega
  rw [hstart_eq] at hb
  constructor
  · have hu : startPath C.m C.d C.g C.r e'.1.1.1 e'.1.2 ≤ uStart C.m C.d C.g C.r e' := by
      unfold uStart; omega
    exact le_trans hb.1 hu
  · have hlt_span := C.vEnd_lt_start_add_span e'
    have hr_span := C.r_ge_span (h := C.d - k) (by omega)
    have hv1 := C.vEnd_add_one (P, i)
    change vEnd C.m C.d C.g C.r (P, i) + 1 = uStart C.m C.d C.g C.r (P, i) + C.r (C.d - k) at hv1
    unfold vStar
    change vEnd C.m C.d C.g C.r e' ≤ uStart C.m C.d C.g C.r (P, i) + 2 * C.r (C.d - k) - 1
    omega

private lemma Cfg.leaf_inSubtree_bounds (C : Cfg) (P : InternalNode C.m C.d) (i : Fin C.m)
    (ℓ : Leaf C.m C.d)
    (hpref : ∀ a : Fin P.1.1, ℓ ⟨a.1, lt_trans a.2 P.1.2⟩ = P.2 a)
    (hstep : ℓ ⟨P.1.1, P.1.2⟩ = i.castSucc) :
    vEnd C.m C.d C.g C.r (P, i) ≤ leafIdx C.m C.d C.g C.r C.hm C.hd ℓ ∧
    leafIdx C.m C.d C.g C.r C.hm C.hd ℓ ≤ vStar C.m C.d C.g C.r (P, i) := by
  by_cases hlast : P.1.1 = C.d - 1
  · have hpar : leafParent C.m C.d C.hd ℓ = P := by
      rcases P with ⟨⟨k, hk⟩, p⟩
      dsimp only at hlast hpref hstep
      subst hlast
      unfold leafParent
      congr 1
      funext a
      exact hpref a
    have hlc : ℓ ⟨C.d - 1, by omega⟩ = i.castSucc := by
      simpa [hlast] using hstep
    unfold leafIdx
    have hlt : (ℓ ⟨C.d - 1, by omega⟩).1 < C.m := by rw [hlc]; exact i.2
    rw [dif_pos hlt]
    have hfeq : (⟨(ℓ ⟨C.d - 1, by omega⟩).1, hlt⟩ : Fin C.m) = i := by
      ext; simp [hlc]
    rw [hpar, hfeq]
    exact ⟨le_rfl, C.vEnd_le_vStar (P, i)⟩
  · have hgt : P.1.1 < (leafParent C.m C.d C.hd ℓ).1.1 := by
      simp only [leafParent]
      have := P.1.2
      omega
    have hpref' : ∀ a : Fin P.1.1,
        (leafParent C.m C.d C.hd ℓ).2 ⟨a.1, lt_trans a.2 hgt⟩ = P.2 a := fun a => hpref a
    have hstep' : (leafParent C.m C.d C.hd ℓ).2 ⟨P.1.1, hgt⟩ = i.castSucc := hstep
    unfold leafIdx
    dsimp only
    split_ifs with hc
    · have hb := C.edge_inSubtree_bounds P i (leafParent C.m C.d C.hd ℓ, ⟨_, hc⟩) hgt hpref' hstep'
      have hu := C.uStart_le_vEnd (leafParent C.m C.d C.hd ℓ, ⟨_, hc⟩)
      exact ⟨by omega, hb.2⟩
    · have hb := C.edge_inSubtree_bounds P i (leafParent C.m C.d C.hd ℓ, ⟨C.m - 1, by have := C.hm; omega⟩)
        hgt hpref' hstep'
      have hu := C.uStart_le_vEnd (leafParent C.m C.d C.hd ℓ, ⟨C.m - 1, by have := C.hm; omega⟩)
      exact ⟨by omega, hb.2⟩

private lemma Cfg.preorder_gap_ancestor (C : Cfg) (P U : InternalNode C.m C.d)
    (hgt : P.1.1 < U.1.1)
    (hpref : ∀ a : Fin P.1.1, U.2 ⟨a.1, lt_trans a.2 hgt⟩ = P.2 a)
    (j : Fin C.m) (hjc : j.1 ≤ (U.2 ⟨P.1.1, hgt⟩).1) (i : Fin C.m) :
    vEnd C.m C.d C.g C.r (P, j) + C.g + 1 ≤ uStart C.m C.d C.g C.r (U, i) := by
  set k := P.1.1
  set c := U.2 ⟨k, hgt⟩
  have hk : k < C.d := P.1.2
  have hk1 : k + 1 ≤ U.1.1 := by omega
  have hb := (startPath_prefix_bounds C.m C.d C.g C.r (le_of_lt U.1.2) hk1 U.2).1
  have hpeq : (fun a : Fin (k + 1) => U.2 ⟨a.1, lt_of_lt_of_le a.2 hk1⟩) =
      Fin.snoc P.2 c := by
    funext ⟨a, ha⟩
    by_cases hlt : a < k
    · have h1 : (⟨a, ha⟩ : Fin (k + 1)) = (⟨a, hlt⟩ : Fin k).castSucc := rfl
      rw [h1, Fin.snoc_castSucc]
      exact hpref ⟨a, hlt⟩
    · have heq : a = k := by omega
      subst heq
      have h1 : (⟨k, ha⟩ : Fin (k + 1)) = Fin.last k := rfl
      rw [h1, Fin.snoc_last]
      rfl
  rw [hpeq, startPath_snoc] at hb
  have hd_eq : C.d - (k + 1) + 1 = C.d - k := by omega
  have hd_eq2 : C.d - (k + 1) = C.d - k - 1 := by omega
  rw [hd_eq, hd_eq2] at hb
  set blk := C.r (C.d - k) + C.g + treeSpan C.m C.g C.r (C.d - k - 1) + C.g
  have hv : vEnd C.m C.d C.g C.r (P, j) + C.g + 1 =
      startPath C.m C.d C.g C.r k P.2 + j.1 * blk + (C.r (C.d - k) + C.g) := by
    have h1 := C.vEnd_add_one (P, j)
    unfold uStart at h1
    dsimp only at h1
    change vEnd C.m C.d C.g C.r (P, j) + 1 =
      startPath C.m C.d C.g C.r k P.2 + j.1 * blk + C.r (C.d - k) at h1
    omega
  have hu : startPath C.m C.d C.g C.r U.1.1 U.2 ≤ uStart C.m C.d C.g C.r (U, i) := by
    unfold uStart; dsimp only; omega
  have hle_mid : vEnd C.m C.d C.g C.r (P, j) + C.g + 1 ≤
      startPath C.m C.d C.g C.r k P.2 + c.1 * blk +
      (if c.1 < C.m then C.r (C.d - k) + C.g else 0) := by
    rw [hv]
    by_cases heq : j.1 = c.1
    · have hcm : c.1 < C.m := by omega
      rw [if_pos hcm, heq]
    · have hlt : j.1 + 1 ≤ c.1 := by omega
      have h1 : (j.1 + 1) * blk ≤ c.1 * blk := 𝒰                    blk hlt
      have h2 : j.1 * blk + (C.r (C.d - k) + C.g) ≤ (j.1 + 1) * blk := by
        rw [𝓥          , one_mul]; omega
      omega
  exact le_trans hle_mid (le_trans hb hu)

private lemma Cfg.preorder_gap_sibling (C : Cfg) (U : InternalNode C.m C.d)
    (j i : Fin C.m) (hji : j.1 < i.1) :
    vEnd C.m C.d C.g C.r (U, j) + C.g + 1 ≤ uStart C.m C.d C.g C.r (U, i) := by
  set blk := C.r (C.d - U.1.1) + C.g + treeSpan C.m C.g C.r (C.d - U.1.1 - 1) + C.g
  have hv := C.vEnd_add_one (U, j)
  unfold uStart at hv ⊢
  dsimp only at hv ⊢
  change vEnd C.m C.d C.g C.r (U, j) + 1 =
    startPath C.m C.d C.g C.r U.1.1 U.2 + j.1 * blk + C.r (C.d - U.1.1) at hv
  change vEnd C.m C.d C.g C.r (U, j) + C.g + 1 ≤
    startPath C.m C.d C.g C.r U.1.1 U.2 + i.1 * blk
  have h1 : (j.1 + 1) * blk ≤ i.1 * blk := 𝒰                    blk hji
  have h2 : j.1 * blk + C.r (C.d - U.1.1) + C.g ≤ (j.1 + 1) * blk := by
    rw [𝓥          , one_mul]; omega
  omega

/- Coordinates and sample space for a tree configuration `C` -/

private abbrev RouteCoord (C : Cfg) :=
  Σ e : Edge C.m C.d, Fin (gridSize C.b (vEnd C.m C.d C.g C.r e))

private abbrev LeafCoord (C : Cfg) :=
  Σ ℓ : Leaf C.m C.d, Fin (gridSize C.b (leafIdx C.m C.d C.g C.r C.hm C.hd ℓ))

private abbrev Coord (C : Cfg) := RouteCoord C ⊕ LeafCoord C

private def CoordVal (C : Cfg) : Coord C → Type
  | Sum.inl _ => Bool
  | Sum.inr _ => Fin C.q

private instance (C : Cfg) (a : Coord C) : Fintype (CoordVal C a) := by
  cases a with
  | inl _ => exact inferInstanceAs (Fintype Bool)
  | inr _ => exact inferInstanceAs (Fintype (Fin C.q))

private instance (C : Cfg) (a : Coord C) : Nonempty (CoordVal C a) := by
  cases a with
  | inl _ => exact ⟨false⟩
  | inr _ => exact ⟨⟨0, C.hq⟩⟩

private abbrev Sample (C : Cfg) := (a : Coord C) → CoordVal C a

private noncomputable def edgeCell (C : Cfg) (e : Edge C.m C.d) (z : ℝ) :
    Fin (gridSize C.b (vEnd C.m C.d C.g C.r e)) :=
  cellIdx (gridSize C.b (vEnd C.m C.d C.g C.r e)) (gridSize_pos C.b _) z

private noncomputable def leafCell (C : Cfg) (ℓ : Leaf C.m C.d) (z : ℝ) :
    Fin (gridSize C.b (leafIdx C.m C.d C.g C.r C.hm C.hd ℓ)) :=
  cellIdx (gridSize C.b (leafIdx C.m C.d C.g C.r C.hm C.hd ℓ)) (gridSize_pos C.b _) z

private noncomputable def routeVal {C : Cfg} (ω : Sample C) (e : Edge C.m C.d) (z : ℝ) : Bool :=
  ω (Sum.inl ⟨e, edgeCell C e z⟩)

private noncomputable def leafVal {C : Cfg} (ω : Sample C) (ℓ : Leaf C.m C.d) (z : ℝ) : Fin C.q :=
  ω (Sum.inr ⟨ℓ, leafCell C ℓ z⟩)

private noncomputable def routeStep {C : Cfg} (ω : Sample C) (z : ℝ)
    (P : InternalNode C.m C.d) : Fin (C.m + 1) := by
  classical
  exact if h : ∃ i : ℕ, ∃ hi : i < C.m, routeVal ω (P, ⟨i, hi⟩) z = true then
    ⟨𝓋        h, by have := (𝒾             h).1; omega⟩
  else
    Fin.last C.m

private lemma routeStep_eq_last_iff {C : Cfg} (ω : Sample C) (z : ℝ)
    (P : InternalNode C.m C.d) :
    routeStep ω z P = Fin.last C.m ↔ ∀ j : Fin C.m, routeVal ω (P, j) z = false := by
  classical
  unfold routeStep
  split_ifs with h
  · constructor
    · intro heq
      have hv : 𝓋        h = C.m := congrArg Fin.val heq
      have hlt : 𝓋        h < C.m := (𝒾             h).1
      omega
    · intro hall
      obtain ⟨i, hi, htrue⟩ := h
      have := hall ⟨i, hi⟩
      rw [htrue] at this
      exact Bool.noConfusion this
  · constructor
    · intro _ j
      cases hval : routeVal ω (P, j) z with
      | false => rfl
      | true => exact False.elim (h ⟨j.1, j.2, hval⟩)
    · intro _; rfl

private lemma routeStep_eq_castSucc_iff {C : Cfg} (ω : Sample C) (z : ℝ)
    (P : InternalNode C.m C.d) (i : Fin C.m) :
    routeStep ω z P = i.castSucc ↔
      (∀ j : Fin C.m, j.1 < i.1 → routeVal ω (P, j) z = false) ∧
      routeVal ω (P, i) z = true := by
  classical
  unfold routeStep
  split_ifs with h
  · constructor
    · intro heq
      have hv : 𝓋        h = i.1 := congrArg Fin.val heq
      refine ⟨fun j hj => ?_, ?_⟩
      · cases hval : routeVal ω (P, j) z with
        | false => rfl
        | true =>
          have hmin := 𝓢            h (by omega : j.1 < 𝓋        h)
          exact False.elim (hmin ⟨j.2, hval⟩)
      · have hspec := (𝒾             h).2
        have hfeq : (⟨𝓋        h, (𝒾             h).1⟩ : Fin C.m) = i := Fin.ext hv
        simpa [hfeq] using hspec
    · rintro ⟨hprev, htrue⟩
      ext
      dsimp only [Fin.val_castSucc]
      apply le_antisymm
      · exact 𝔟           ⟨i.2, htrue⟩
      · by_contra hlt
        push Not at hlt
        have hspec := 𝒾             h
        have hf := hprev ⟨𝓋        h, hspec.1⟩ hlt
        rw [hspec.2] at hf
        exact Bool.noConfusion hf
  · constructor
    · intro heq
      have hv : C.m = i.1 := congrArg Fin.val heq
      omega
    · rintro ⟨_, htrue⟩
      exact False.elim (h ⟨i.1, i.2, htrue⟩)

private noncomputable def routePrefix {C : Cfg} (ω : Sample C) (z : ℝ) :
    (k : ℕ) → k ≤ C.d → (Fin k → Fin (C.m + 1))
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let prev := routePrefix ω z k (by omega)
    Fin.snoc prev (routeStep ω z ⟨⟨k, by omega⟩, prev⟩)

private lemma routePrefix_prefix {C : Cfg} (ω : Sample C) (z : ℝ) :
    ∀ {k₂ : ℕ} (hk₂ : k₂ ≤ C.d) {k₁ : ℕ} (hk₁ : k₁ ≤ k₂) (a : Fin k₁),
      routePrefix ω z k₂ hk₂ ⟨a.1, lt_of_lt_of_le a.2 hk₁⟩ =
      routePrefix ω z k₁ (le_trans hk₁ hk₂) a := by
  intro k₂
  induction k₂ with
  | zero =>
    intro _ k₁ hk₁ a
    have hk10 : k₁ = 0 := by omega
    subst hk10
    exact Fin.elim0 a
  | succ k₂ ih =>
    intro hk₂ k₁ hk₁ a
    by_cases heq : k₁ = k₂ + 1
    · subst heq; rfl
    · have hk₁' : k₁ ≤ k₂ := by omega
      have h1 : (⟨a.1, lt_of_lt_of_le a.2 hk₁⟩ : Fin (k₂ + 1)) =
          (⟨a.1, lt_of_lt_of_le a.2 hk₁'⟩ : Fin k₂).castSucc := rfl
      rw [routePrefix, h1, Fin.snoc_castSucc]
      exact ih (by omega) hk₁' a

private noncomputable def routeLeaf {C : Cfg} (ω : Sample C) (z : ℝ) : Leaf C.m C.d :=
  routePrefix ω z C.d le_rfl

private def inB {C : Cfg} (ω : Sample C) (z : ℝ) : Prop :=
  leafVal ω (routeLeaf ω z) z = ⟨0, C.hq⟩

private noncomputable def routeFrom {C : Cfg} (ω : Sample C) (z : ℝ) :
    (s : ℕ) → (k : ℕ) → k + s = C.d → (Fin k → Fin (C.m + 1)) → Leaf C.m C.d
  | 0, k, h, p => fun i => p ⟨i.1, by omega⟩
  | s + 1, k, h, p =>
    routeFrom ω z s (k + 1) (by omega) (Fin.snoc p (routeStep ω z ⟨⟨k, by omega⟩, p⟩))

private lemma routeFrom_eq_routeLeaf {C : Cfg} (ω : Sample C) (z : ℝ) :
    ∀ (s k : ℕ) (h : k + s = C.d),
      routeFrom ω z s k h (routePrefix ω z k (by omega)) = routeLeaf ω z := by
  intro s
  induction s with
  | zero =>
    intro k h
    have hkd : k = C.d := by omega
    subst hkd
    funext i
    rfl
  | succ s ih =>
    intro k h
    simp only [routeFrom]
    have hstep : Fin.snoc (routePrefix ω z k (by omega))
        (routeStep ω z ⟨⟨k, by omega⟩, routePrefix ω z k (by omega)⟩) =
        routePrefix ω z (k + 1) (by omega) := rfl
    rw [hstep]
    exact ih (k + 1) (by omega)

private lemma routeFrom_preserves_prefix {C : Cfg} (ω : Sample C) (z : ℝ) :
    ∀ (s k : ℕ) (h : k + s = C.d) (p : Fin k → Fin (C.m + 1)) (a : Fin k),
      routeFrom ω z s k h p ⟨a.1, by omega⟩ = p a := by
  intro s
  induction s with
  | zero =>
    intro k h p a
    rfl
  | succ s ih =>
    intro k h p a
    simp only [routeFrom]
    have h1 := ih (k + 1) (by omega) (Fin.snoc p (routeStep ω z ⟨⟨k, by omega⟩, p⟩)) a.castSucc
    simpa [Fin.snoc_castSucc] using h1

private noncomputable def subtreeLeaf {C : Cfg} (ω : Sample C) (U : InternalNode C.m C.d)
    (i : Fin C.m) (z : ℝ) : Leaf C.m C.d :=
  routeFrom ω z (C.d - (U.1.1 + 1)) (U.1.1 + 1) (by omega) (Fin.snoc U.2 i.castSucc)

private lemma subtreeLeaf_prefix {C : Cfg} (ω : Sample C) (U : InternalNode C.m C.d)
    (i : Fin C.m) (z : ℝ) :
    (∀ a : Fin U.1.1, subtreeLeaf ω U i z ⟨a.1, lt_trans a.2 U.1.2⟩ = U.2 a) ∧
    subtreeLeaf ω U i z ⟨U.1.1, U.1.2⟩ = i.castSucc := by
  constructor
  · intro a
    have h := routeFrom_preserves_prefix ω z (C.d - (U.1.1 + 1)) (U.1.1 + 1) (by omega)
      (Fin.snoc U.2 i.castSucc) a.castSucc
    simpa [subtreeLeaf, Fin.snoc_castSucc] using h
  · have h := routeFrom_preserves_prefix ω z (C.d - (U.1.1 + 1)) (U.1.1 + 1) (by omega)
      (Fin.snoc U.2 i.castSucc) (Fin.last U.1.1)
    simpa [subtreeLeaf, Fin.snoc_last] using h

private def localTestQ {C : Cfg} (ω : Sample C) (U : InternalNode C.m C.d)
    (i : Fin C.m) (z : ℝ) : Prop :=
  routeVal ω (U, i) z = true ∧ leafVal ω (subtreeLeaf ω U i z) z = ⟨0, C.hq⟩

private def NoDefault {C : Cfg} (ω : Sample C) (z : ℝ) : Prop :=
  ∀ k (hk : k < C.d),
    routeStep ω z ⟨⟨k, hk⟩, routePrefix ω z k (le_of_lt hk)⟩ ≠ Fin.last C.m

private def FirstDefaultAt {C : Cfg} (ω : Sample C) (z : ℝ) (U : InternalNode C.m C.d) : Prop :=
  routePrefix ω z U.1.1 (le_of_lt U.1.2) = U.2 ∧
  (∀ j (hj : j < U.1.1),
    routeStep ω z ⟨⟨j, lt_trans hj U.1.2⟩, routePrefix ω z j (le_of_lt (lt_trans hj U.1.2))⟩ ≠
      Fin.last C.m) ∧
  routeStep ω z U = Fin.last C.m

private lemma noDefault_or_exists_firstDefault {C : Cfg} (ω : Sample C) (z : ℝ) :
    NoDefault ω z ∨ ∃ U : InternalNode C.m C.d, FirstDefaultAt ω z U := by
  classical
  by_cases h : NoDefault ω z
  · exact Or.inl h
  · right
    have hex : ∃ k : ℕ, ∃ hk : k < C.d,
        routeStep ω z ⟨⟨k, hk⟩, routePrefix ω z k (le_of_lt hk)⟩ = Fin.last C.m := by
      unfold NoDefault at h
      push Not at h
      exact h
    set k0 := 𝓋        hex
    have hspec := 𝒾             hex
    refine ⟨⟨⟨k0, hspec.1⟩, routePrefix ω z k0 (le_of_lt hspec.1)⟩, rfl, ?_, hspec.2⟩
    intro j hj heq
    exact 𝓢            hex hj ⟨lt_trans hj hspec.1, heq⟩

private lemma firstDefaultAt_pairwiseDisjoint (C : Cfg) (z : ℝ) :
    (𝓚        : Set (InternalNode C.m C.d)).PairwiseDisjoint
      (fun U => {ω : Sample C | FirstDefaultAt ω z U}) := by
  intro U₁ _ U₂ _ hne
  change Disjoint _ _
  rw [𝓩                ]
  intro ω h1 h2
  have hk : U₁.1.1 = U₂.1.1 := by
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hlt | hgt
    · have hnd := h2.2.1 U₁.1.1 hlt
      rw [h1.1] at hnd
      exact hnd h1.2.2
    · have hnd := h1.2.1 U₂.1.1 hgt
      rw [h2.1] at hnd
      exact hnd h2.2.2
  apply hne
  rcases U₁ with ⟨⟨k₁, hk₁⟩, p₁⟩
  rcases U₂ with ⟨⟨k₂, hk₂⟩, p₂⟩
  dsimp only at hk
  subst hk
  congr 1
  exact h1.1.symm.trans h2.1

/- Stability of a center `x` and Lemma 4.1 (`localTestQ_imp_inB`) -/

private def IsStable (C : Cfg) (x : ℝ) : Prop :=
  ∀ (e : Edge C.m C.d) (n : ℕ), vEnd C.m C.d C.g C.r e + C.g + 1 ≤ n →
    ∀ t ∈ Icc (1 : ℝ) 2, edgeCell C e (x + t * C.b n) = edgeCell C e x

private lemma localTestQ_imp_inB {C : Cfg} (ω : Sample C) {x : ℝ} (hstab : IsStable C x)
    {U : InternalNode C.m C.d} (hdef : FirstDefaultAt ω x U)
    {i : Fin C.m} {n : ℕ}
    (hn : n ∈ Icc (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i)))
    {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2)
    (hQ : localTestQ ω U i (x + t * C.b n)) :
    inB ω (x + t * C.b n) := by
  set y := x + t * C.b n
  have hpref_eq : ∀ (k : ℕ) (hk : k ≤ U.1.1),
      routePrefix ω y k (le_trans hk (le_of_lt U.1.2)) =
      routePrefix ω x k (le_trans hk (le_of_lt U.1.2)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' : k < U.1.1 := by omega
      have hprev := ih (le_of_lt hk')
      simp only [routePrefix]
      rw [hprev]
      congr 1
      set P : InternalNode C.m C.d :=
        ⟨⟨k, lt_trans hk' U.1.2⟩, routePrefix ω x k (le_of_lt (lt_trans hk' U.1.2))⟩
      have hnd := hdef.2.1 k hk'
      set c := routeStep ω x P
      have hcm : c.1 < C.m := by
        have hlt := c.2
        have hne : c.1 ≠ C.m := fun h => hnd (Fin.ext h)
        omega
      let ci : Fin C.m := ⟨c.1, hcm⟩
      have hceq : routeStep ω x P = ci.castSucc := Fin.ext rfl
      have hchar := (routeStep_eq_castSucc_iff ω x P ci).mp hceq
      have hU_pref : ∀ a : Fin P.1.1, U.2 ⟨a.1, lt_trans a.2 hk'⟩ = P.2 a := by
        intro a
        rw [← hdef.1]
        exact routePrefix_prefix ω x (le_of_lt U.1.2) (le_of_lt hk') a
      have hU_step : U.2 ⟨P.1.1, hk'⟩ = ci.castSucc := by
        rw [← hdef.1]
        have h1 := routePrefix_prefix ω x (le_of_lt U.1.2) hk (Fin.last k)
        have h2 : routePrefix ω x (k + 1) (le_trans hk (le_of_lt U.1.2)) (Fin.last k) =
            routeStep ω x P := by
          simp only [routePrefix, Fin.snoc_last]
          rfl
        exact h1.trans (h2.trans hceq)
      have hval_eq : ∀ j : Fin C.m, j.1 ≤ ci.1 → routeVal ω (P, j) y = routeVal ω (P, j) x := by
        intro j hj
        have hgap := C.preorder_gap_ancestor P U hk' hU_pref j (by rw [hU_step]; exact hj) i
        have hcell := hstab (P, j) n (le_trans hgap hn.1) t ht
        unfold routeVal
        rw [hcell]
      change routeStep ω y P = routeStep ω x P
      rw [hceq, routeStep_eq_castSucc_iff]
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [hval_eq j (le_of_lt hj)]; exact hchar.1 j hj
      · rw [hval_eq ci le_rfl]; exact hchar.2
  have hreach_U : routePrefix ω y U.1.1 (le_of_lt U.1.2) = U.2 :=
    (hpref_eq U.1.1 le_rfl).trans hdef.1
  have hstep_U : routeStep ω y U = i.castSucc := by
    rw [routeStep_eq_castSucc_iff]
    refine ⟨fun j hj => ?_, hQ.1⟩
    have hgap := C.preorder_gap_sibling U j i hj
    have hcell := hstab (U, j) n (le_trans hgap hn.1) t ht
    have hfx := (routeStep_eq_last_iff ω x U).mp hdef.2.2 j
    unfold routeVal at hfx ⊢
    rw [hcell]
    exact hfx
  have hpref_U1 : routePrefix ω y (U.1.1 + 1) U.1.2 = Fin.snoc U.2 i.castSucc := by
    simp only [routePrefix, hreach_U, hstep_U]
  have hleaf : routeLeaf ω y = subtreeLeaf ω U i y := by
    unfold subtreeLeaf
    rw [← hpref_U1]
    exact (routeFrom_eq_routeLeaf ω y (C.d - (U.1.1 + 1)) (U.1.1 + 1) (by omega)).symm
  unfold inB
  rw [hleaf]
  exact hQ.2

/- Coordinate-dependence and exact finite probabilities -/

private lemma routeStep_congr {C : Cfg} {ω ω' : Sample C} {z : ℝ} {P : InternalNode C.m C.d}
    (h : ∀ j : Fin C.m, ω (Sum.inl ⟨(P, j), edgeCell C (P, j) z⟩) =
      ω' (Sum.inl ⟨(P, j), edgeCell C (P, j) z⟩)) :
    routeStep ω z P = routeStep ω' z P := by
  classical
  have hrv : ∀ j : Fin C.m, routeVal ω (P, j) z = routeVal ω' (P, j) z := h
  unfold routeStep
  simp_rw [hrv]

private lemma routePrefix_congr_route {C : Cfg} {ω ω' : Sample C} {z : ℝ}
    (h : ∀ a : RouteCoord C, ω (Sum.inl a) = ω' (Sum.inl a)) :
    ∀ (k : ℕ) (hk : k ≤ C.d), routePrefix ω z k hk = routePrefix ω' z k hk := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [routePrefix]
    rw [ih (by omega), routeStep_congr (fun j => h _)]

private lemma routeFrom_congr_route {C : Cfg} {ω ω' : Sample C} {z : ℝ}
    (h : ∀ a : RouteCoord C, ω (Sum.inl a) = ω' (Sum.inl a)) :
    ∀ (s k : ℕ) (hk : k + s = C.d) (p : Fin k → Fin (C.m + 1)),
      routeFrom ω z s k hk p = routeFrom ω' z s k hk p := by
  intro s
  induction s with
  | zero => intro _ _ _; rfl
  | succ s ih =>
    intro k hk p
    simp only [routeFrom]
    rw [routeStep_congr (fun j => h _)]
    exact ih (k + 1) (by omega) _

private lemma routeFrom_congr_subtree {C : Cfg} {ω ω' : Sample C} {z : ℝ}
    (U : InternalNode C.m C.d) (i : Fin C.m) :
    ∀ (s k : ℕ) (hk : k + s = C.d) (p : Fin k → Fin (C.m + 1))
      (hge : U.1.1 + 1 ≤ k)
      (_hpref : ∀ a : Fin U.1.1, p ⟨a.1, lt_of_lt_of_le (lt_trans a.2 (𝒴                _)) hge⟩ = U.2 a)
      (_hstep : p ⟨U.1.1, lt_of_lt_of_le (𝒴                _) hge⟩ = i.castSucc),
      (∀ (e' : Edge C.m C.d) (hgt : U.1.1 < e'.1.1.1),
        (∀ a : Fin U.1.1, e'.1.2 ⟨a.1, lt_trans a.2 hgt⟩ = U.2 a) →
        e'.1.2 ⟨U.1.1, hgt⟩ = i.castSucc →
        ω (Sum.inl ⟨e', edgeCell C e' z⟩) = ω' (Sum.inl ⟨e', edgeCell C e' z⟩)) →
      routeFrom ω z s k hk p = routeFrom ω' z s k hk p := by
  intro s
  induction s with
  | zero => intro _ _ _ _ _ _ _; rfl
  | succ s ih =>
    intro k hk p hge hpref hstep hagree
    simp only [routeFrom]
    have hgt : U.1.1 < k := by omega
    have hrs : routeStep ω z ⟨⟨k, by omega⟩, p⟩ = routeStep ω' z ⟨⟨k, by omega⟩, p⟩ :=
      routeStep_congr fun j => hagree (⟨⟨k, by omega⟩, p⟩, j) hgt hpref hstep
    rw [hrs]
    refine ih (k + 1) (by omega) (Fin.snoc p (routeStep ω' z ⟨⟨k, by omega⟩, p⟩)) (by omega)
      ?_ ?_ hagree
    · intro a
      have h1 : (⟨a.1, by omega⟩ : Fin (k + 1)) = (⟨a.1, by omega⟩ : Fin k).castSucc := rfl
      rw [h1, Fin.snoc_castSucc]
      exact hpref a
    · have h1 : (⟨U.1.1, by omega⟩ : Fin (k + 1)) = (⟨U.1.1, by omega⟩ : Fin k).castSucc := rfl
      rw [h1, Fin.snoc_castSucc]
      exact hstep

private lemma finProb_inB (C : Cfg) (z : ℝ) :
    finProb {ω : Sample C | inB ω z} = 1 / (C.q : ℝ) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (p := fun a : Coord C => Sum.isLeft a = true) (CoordVal C)
  have hsplit := finProb_split_const_fiber (p := fun a : Coord C => Sum.isLeft a = true)
    (α := CoordVal C) (A := {ω : Sample C | inB ω z}) (P := fun _ => True)
    (c := 1 / (C.q : ℝ)) (by intro _ _ h; exact False.elim (h trivial)) ?_
  · have huniv : {ω : Sample C | True} = 𝓚        := rfl
    rw [hsplit, huniv, finProb_univ, one_mul]
  · intro x _
    obtain ⟨y₀⟩ : Nonempty ((a : {a : Coord C // ¬ (Sum.isLeft a = true)}) → CoordVal C a.1) :=
      inferInstance
    set ω₀ : Sample C := e.symm (x, y₀)
    set ℓ₀ : Leaf C.m C.d := routeLeaf ω₀ z
    have hleaf_eq : ∀ y, routeLeaf (e.symm (x, y)) z = ℓ₀ := by
      intro y
      apply routePrefix_congr_route
      intro a
      have h1 : (e (e.symm (x, y))).1 ⟨Sum.inl a, rfl⟩ = x ⟨Sum.inl a, rfl⟩ := by
        rw [Equiv.apply_symm_apply]
      have h2 : (e (e.symm (x, y₀))).1 ⟨Sum.inl a, rfl⟩ = x ⟨Sum.inl a, rfl⟩ := by
        rw [Equiv.apply_symm_apply]
      exact h1.trans h2.symm
    let coord₀ : {a : Coord C // ¬ (Sum.isLeft a = true)} :=
      ⟨Sum.inr ⟨ℓ₀, leafCell C ℓ₀ z⟩, by simp⟩
    have hset : {y : (a : {a : Coord C // ¬ (Sum.isLeft a = true)}) → CoordVal C a.1 |
        e.symm (x, y) ∈ {ω : Sample C | inB ω z}} =
        {y | y coord₀ = ⟨0, C.hq⟩} := by
      ext y
      simp only [𝒪                , inB, leafVal]
      rw [hleaf_eq y]
      have h1 : (e (e.symm (x, y))).2 coord₀ = y coord₀ := by rw [Equiv.apply_symm_apply]
      change e.symm (x, y) coord₀.1 = (⟨0, C.hq⟩ : Fin C.q) ↔ y coord₀ = (⟨0, C.hq⟩ : Fin C.q)
      have h2 : e.symm (x, y) coord₀.1 = y coord₀ := h1
      rw [h2]
    rw [hset]
    have hprob := finProb_coord_eq (α := fun a : {a : Coord C // ¬ (Sum.isLeft a = true)} =>
      CoordVal C a.1) coord₀ (⟨0, C.hq⟩ : Fin C.q)
    have hcard_q : 𝒞            (CoordVal C coord₀.1) = C.q := by
      change 𝒞            (Fin C.q) = C.q
      exact 𝒹                C.q
    rw [hprob, hcard_q]

private lemma finProb_localTestQ (C : Cfg) (U : InternalNode C.m C.d) (i : Fin C.m) (z : ℝ) :
    finProb {ω : Sample C | localTestQ ω U i z} = 1 / (2 * (C.q : ℝ)) := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (p := fun a : Coord C => Sum.isLeft a = true) (CoordVal C)
  let c₀ : {a : Coord C // Sum.isLeft a = true} := ⟨Sum.inl ⟨(U, i), edgeCell C (U, i) z⟩, rfl⟩
  let P : ((a : {a : Coord C // Sum.isLeft a = true}) → CoordVal C a.1) → Prop :=
    fun x => x c₀ = true
  have hsplit := finProb_split_const_fiber (p := fun a : Coord C => Sum.isLeft a = true)
    (α := CoordVal C) (A := {ω : Sample C | localTestQ ω U i z}) (P := P)
    (c := 1 / (C.q : ℝ)) ?_ ?_
  · rw [hsplit]
    let a₀ : Coord C := Sum.inl ⟨(U, i), edgeCell C (U, i) z⟩
    have hsetP : {ω : Sample C | P (e ω).1} = {ω : Sample C | ω a₀ = true} := by
      ext ω
      rfl
    rw [hsetP]
    have hprob := finProb_coord_eq (α := CoordVal C) a₀ (true : Bool)
    have hcard_b : 𝒞            (CoordVal C a₀) = 2 := by
      change 𝒞            Bool = 2
      exact 𝓺                
    rw [hprob, hcard_b]
    push_cast
    ring
  · intro x y hP hmem
    apply hP
    have h1 : (e (e.symm (x, y))).1 c₀ = x c₀ := by rw [Equiv.apply_symm_apply]
    exact h1.symm.trans hmem.1
  · intro x hP
    obtain ⟨y₀⟩ : Nonempty ((a : {a : Coord C // ¬ (Sum.isLeft a = true)}) → CoordVal C a.1) :=
      inferInstance
    set ω₀ : Sample C := e.symm (x, y₀)
    set ℓ₀ : Leaf C.m C.d := subtreeLeaf ω₀ U i z
    have hleaf_eq : ∀ y, subtreeLeaf (e.symm (x, y)) U i z = ℓ₀ := by
      intro y
      apply routeFrom_congr_route
      intro a
      have h1 : (e (e.symm (x, y))).1 ⟨Sum.inl a, rfl⟩ = x ⟨Sum.inl a, rfl⟩ := by
        rw [Equiv.apply_symm_apply]
      have h2 : (e (e.symm (x, y₀))).1 ⟨Sum.inl a, rfl⟩ = x ⟨Sum.inl a, rfl⟩ := by
        rw [Equiv.apply_symm_apply]
      exact h1.trans h2.symm
    let coord₀ : {a : Coord C // ¬ (Sum.isLeft a = true)} :=
      ⟨Sum.inr ⟨ℓ₀, leafCell C ℓ₀ z⟩, by simp⟩
    have hset : {y : (a : {a : Coord C // ¬ (Sum.isLeft a = true)}) → CoordVal C a.1 |
        e.symm (x, y) ∈ {ω : Sample C | localTestQ ω U i z}} =
        {y | y coord₀ = ⟨0, C.hq⟩} := by
      ext y
      have hrt : routeVal (e.symm (x, y)) (U, i) z = true := by
        have h1 : (e (e.symm (x, y))).1 c₀ = x c₀ := by rw [Equiv.apply_symm_apply]
        exact h1.trans hP
      simp only [𝒪                , localTestQ, hrt, true_and, leafVal]
      rw [hleaf_eq y]
      have h1 : (e (e.symm (x, y))).2 coord₀ = y coord₀ := by rw [Equiv.apply_symm_apply]
      change e.symm (x, y) coord₀.1 = (⟨0, C.hq⟩ : Fin C.q) ↔ y coord₀ = (⟨0, C.hq⟩ : Fin C.q)
      have h2 : e.symm (x, y) coord₀.1 = y coord₀ := h1
      rw [h2]
    rw [hset]
    have hprob := finProb_coord_eq (α := fun a : {a : Coord C // ¬ (Sum.isLeft a = true)} =>
      CoordVal C a.1) coord₀ (⟨0, C.hq⟩ : Fin C.q)
    have hcard_q : 𝒞            (CoordVal C coord₀.1) = C.q := by
      change 𝒞            (Fin C.q) = C.q
      exact 𝒹                C.q
    rw [hprob, hcard_q]

private lemma finProb_routeStep_eq_last (C : Cfg) (P : InternalNode C.m C.d) (z : ℝ) :
    finProb {ω : Sample C | routeStep ω z P = Fin.last C.m} = (1 / 2 : ℝ) ^ C.m := by
  classical
  let edgeA : Fin C.m → Coord C := fun j => Sum.inl ⟨(P, j), edgeCell C (P, j) z⟩
  have hset : {ω : Sample C | routeStep ω z P = Fin.last C.m} =
      𝓚        ∩ ⋂ j ∈ (𝒜           : Finset (Fin C.m)),
        {ω : Sample C | ω (edgeA j) = (false : Bool)} := by
    ext ω
    simp only [𝒪                , routeStep_eq_last_iff, routeVal, Set.univ_inter,
      𝓒             , 𝒢              , forall_true_left, edgeA]
    exact Iff.rfl
  rw [hset]
  let S : Fin C.m → Finset (Coord C) := fun j => {edgeA j}
  have hdisj0 : ∀ j ∈ (𝒜           : Finset (Fin C.m)), Disjoint (∅ : Finset (Coord C)) (S j) :=
    fun _ _ => 𝕊                          _
  have hdisj : ((𝒜           : Finset (Fin C.m)) : Set (Fin C.m)).PairwiseDisjoint S := by
    intro j₁ _ j₂ _ hne
    change Disjoint (S j₁) (S j₂)
    simp only [S, 𝕄                        ]
    intro heq
    have h1 := Sum.inl.inj heq
    have h2 : (P, j₁) = (P, j₂) := congrArg Sigma.fst h1
    exact hne (Prod.mk.inj h2).2
  have hdep0 : DependsOn (∅ : Finset (Coord C)) (𝓚        : Set (Sample C)) := fun _ _ _ => Iff.rfl
  have hdep : ∀ j ∈ (𝒜           : Finset (Fin C.m)),
      DependsOn (S j) {ω : Sample C | ω (edgeA j) = (false : Bool)} := by
    intro j _ ω ω' h
    have h1 := h (edgeA j) (𝔸                         _)
    simp [h1]
  rw [finProb_inter_biInter_of_disjoint 𝒜           ∅ S hdisj0 hdisj hdep0 hdep,
    finProb_univ, one_mul]
  have hterm : ∀ j ∈ (𝒜           : Finset (Fin C.m)),
      finProb {ω : Sample C | ω (edgeA j) = (false : Bool)} = (1 / 2 : ℝ) := by
    intro j _
    have h := finProb_coord_eq (α := CoordVal C) (edgeA j) (false : Bool)
    have hcard_b : 𝒞            (CoordVal C (edgeA j)) = 2 := by
      change 𝒞            Bool = 2
      exact 𝓺                
    rw [h, hcard_b]
    norm_num
  rw [𝓾                 rfl hterm, 𝓽                , 𝒵               , 𝒹               ]

private lemma finProb_noDefault (C : Cfg) (x : ℝ) :
    finProb {ω : Sample C | NoDefault ω x} = (1 - (1 / 2 : ℝ) ^ C.m) ^ C.d := by
  classical
  let NoDefUpTo (k : ℕ) (hk : k ≤ C.d) : Set (Sample C) :=
    {ω : Sample C | ∀ j (hj : j < k),
      routeStep ω x ⟨⟨j, lt_of_lt_of_le hj hk⟩, routePrefix ω x j (le_of_lt (lt_of_lt_of_le hj hk))⟩ ≠
        Fin.last C.m}
  have hind : ∀ (k : ℕ) (hk : k ≤ C.d),
      finProb (NoDefUpTo k hk) = (1 - (1 / 2 : ℝ) ^ C.m) ^ k := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h : NoDefUpTo 0 hk = 𝓚        := by ext ω; simp [NoDefUpTo]
      rw [h, finProb_univ, pow_zero]
    | succ k ih =>
      intro hk
      let Reach (p : Fin k → Fin (C.m + 1)) : Set (Sample C) :=
        NoDefUpTo k (by omega) ∩ {ω : Sample C | routePrefix ω x k (by omega) = p}
      let NonDefAt (p : Fin k → Fin (C.m + 1)) : Set (Sample C) :=
        {ω : Sample C | routeStep ω x ⟨⟨k, by omega⟩, p⟩ ≠ Fin.last C.m}
      have hpart_k : NoDefUpTo k (by omega) =
          ⋃ p ∈ (𝒜           : Finset (Fin k → Fin (C.m + 1))), Reach p := by
        ext ω
        simp [Reach]
      have hpart_k1 : NoDefUpTo (k + 1) hk =
          ⋃ p ∈ (𝒜           : Finset (Fin k → Fin (C.m + 1))), (Reach p ∩ NonDefAt p) := by
        ext ω
        simp only [𝓮             , 𝒢              , exists_true_left, 𝓆                ,
          Reach, NonDefAt, NoDefUpTo, 𝒪                ]
        constructor
        · intro hall
          refine ⟨routePrefix ω x k (by omega), ⟨fun j hj => hall j (by omega), rfl⟩,
            hall k (𝒴                k)⟩
        · rintro ⟨p, ⟨hprev, rfl⟩, hcur⟩ j hj
          by_cases hjk : j < k
          · exact hprev j hjk
          · have heq : j = k := by omega
            subst heq
            exact hcur
      have hdisj_k : ((𝒜           : Finset (Fin k → Fin (C.m + 1))) :
          Set (Fin k → Fin (C.m + 1))).PairwiseDisjoint Reach := by
        intro p₁ _ p₂ _ hne
        change Disjoint (Reach p₁) (Reach p₂)
        rw [𝓩                ]
        intro ω h1 h2
        exact hne (h1.2.symm.trans h2.2)
      have hdisj_k1 : ((𝒜           : Finset (Fin k → Fin (C.m + 1))) :
          Set (Fin k → Fin (C.m + 1))).PairwiseDisjoint (fun p => Reach p ∩ NonDefAt p) :=
        hdisj_k.mono fun _ _ h => h.1
      let S_lt : Finset (Coord C) :=
        𝒜.filter           fun a => match a with
          | Sum.inl ⟨e, _⟩ => e.1.1.1 < k
          | Sum.inr _ => False
      let S_eq (p : Fin k → Fin (C.m + 1)) : Finset (Coord C) :=
        𝒜.image           fun j : Fin C.m =>
          Sum.inl ⟨(⟨⟨k, by omega⟩, p⟩, j), edgeCell C (⟨⟨k, by omega⟩, p⟩, j) x⟩
      have hdisj_S : ∀ p, Disjoint S_lt (S_eq p) := by
        intro p
        rw [𝒷                   ]
        intro a ha1 ha2
        simp only [S_lt, 𝒥                , 𝒢              , true_and] at ha1
        simp only [S_eq, 𝓁               , 𝒢              , true_and] at ha2
        obtain ⟨j, rfl⟩ := ha2
        dsimp only at ha1
        omega
      have hpref_dep : ∀ {j : ℕ} (hj : j ≤ k) (ω ω' : Sample C),
          (∀ a ∈ S_lt, ω a = ω' a) →
          routePrefix ω x j (le_trans hj (by omega)) =
          routePrefix ω' x j (le_trans hj (by omega)) := by
        intro j
        induction j with
        | zero => intro _ _ _ _; rfl
        | succ j ihj =>
          intro hj ω ω' h
          simp only [routePrefix]
          rw [ihj (by omega) ω ω' h]
          congr 1
          apply routeStep_congr
          intro r
          exact h _ (by simp [S_lt]; omega)
      have hdep_reach : ∀ p, DependsOn S_lt (Reach p) := by
        intro p ω ω' h
        have hp : routePrefix ω x k (by omega) = routePrefix ω' x k (by omega) :=
          hpref_dep le_rfl ω ω' h
        have hstep : ∀ j (hj : j < k),
            routeStep ω x ⟨⟨j, lt_of_lt_of_le hj (by omega)⟩, routePrefix ω x j (by omega)⟩ =
            routeStep ω' x ⟨⟨j, lt_of_lt_of_le hj (by omega)⟩, routePrefix ω' x j (by omega)⟩ := by
          intro j hj
          rw [hpref_dep (le_of_lt hj) ω ω' h]
          apply routeStep_congr
          intro r
          exact h _ (by simp [S_lt]; exact hj)
        simp only [Reach, NoDefUpTo, 𝓆                , 𝒪                , hp]
        exact and_congr (forall₂_congr fun j hj => by rw [hstep j hj]) Iff.rfl
      have hdep_nondef : ∀ p, DependsOn (S_eq p) (NonDefAt p) := by
        intro p ω ω' h
        have hrs : routeStep ω x ⟨⟨k, by omega⟩, p⟩ = routeStep ω' x ⟨⟨k, by omega⟩, p⟩ :=
          routeStep_congr fun j => h _ (𝓁.mpr                ⟨j, 𝒢               j, rfl⟩)
        simp only [NonDefAt, 𝒪                , hrs]
      have hprob_nondef : ∀ p, finProb (NonDefAt p) = 1 - (1 / 2 : ℝ) ^ C.m := by
        intro p
        have hc : NonDefAt p = ({ω : Sample C | routeStep ω x ⟨⟨k, by omega⟩, p⟩ = Fin.last C.m})ᶜ := rfl
        rw [hc, finProb_compl, finProb_routeStep_eq_last]
      rw [hpart_k1, finProb_biUnion_disjoint _ _ hdisj_k1]
      have hterm : ∀ p ∈ (𝒜           : Finset (Fin k → Fin (C.m + 1))),
          finProb (Reach p ∩ NonDefAt p) = finProb (Reach p) * (1 - (1 / 2 : ℝ) ^ C.m) := by
        intro p _
        rw [finProb_inter_of_disjoint (hdisj_S p) (hdep_reach p) (hdep_nondef p), hprob_nondef p]
      rw [𝒽                rfl hterm, ← 𝔇             ,
        ← finProb_biUnion_disjoint _ _ hdisj_k, ← hpart_k, ih (by omega), pow_succ]
  simpa [NoDefUpTo, NoDefault] using hind C.d le_rfl

private lemma finProb_firstDefault_and_all_fail (C : Cfg) (x : ℝ) (U : InternalNode C.m C.d)
    {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    finProb ({ω : Sample C | FirstDefaultAt ω x U} ∩
      ⋂ p ∈ (𝒜.biUnion           fun i : Fin C.m =>
        (𝒯          (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i))).image
          (fun n => (i, n))),
      {ω : Sample C | ¬ localTestQ ω U p.1 (x + t * C.b p.2)}) =
    finProb {ω : Sample C | FirstDefaultAt ω x U} *
      (1 - 1 / (2 * (C.q : ℝ))) ^ (C.m * C.r (C.d - U.1.1)) := by
  classical
  let K : Finset (Fin C.m × ℕ) :=
    𝒜.biUnion           fun i : Fin C.m =>
      (𝒯          (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i))).image
        (fun n => (i, n))
  let S₀ : Finset (Coord C) :=
    𝒜.filter           fun a => match a with
      | Sum.inl ⟨e, c⟩ =>
        (e.1.1.1 < U.1.1) ∨ (e.1 = U ∧ c = edgeCell C e x)
      | Sum.inr _ => False
  let S (p : Fin C.m × ℕ) : Finset (Coord C) :=
    let z := x + t * C.b p.2
    𝒜.filter           fun a => match a with
      | Sum.inl ⟨e, c⟩ =>
        c = edgeCell C e z ∧
        (e = (U, p.1) ∨
          (∃ hgt : U.1.1 < e.1.1.1,
            (∀ a : Fin U.1.1, e.1.2 ⟨a.1, lt_trans a.2 hgt⟩ = U.2 a) ∧
            e.1.2 ⟨U.1.1, hgt⟩ = p.1.castSucc))
      | Sum.inr ⟨ℓ, c⟩ =>
        c = leafCell C ℓ z ∧
        (∀ a : Fin U.1.1, ℓ ⟨a.1, lt_trans a.2 U.1.2⟩ = U.2 a) ∧
        ℓ ⟨U.1.1, U.1.2⟩ = p.1.castSucc
  have hK_mem : ∀ p ∈ K, p.2 ∈ Icc (uStart C.m C.d C.g C.r (U, p.1))
      (vEnd C.m C.d C.g C.r (U, p.1)) := by
    intro p hp
    simp only [K, 𝓃                 , 𝒢              , true_and, 𝓁               ,
      𝓊             ] at hp
    obtain ⟨i, n, hn, rfl⟩ := hp
    exact hn
  have hdisj0 : ∀ p ∈ K, Disjoint S₀ (S p) := by
    intro p hp
    have hnp := hK_mem p hp
    rw [𝒷                   ]
    intro a ha0 hap
    cases a with
    | inr b => simp [S₀] at ha0
    | inl b =>
      rcases b with ⟨e, c⟩
      simp only [S₀, 𝒥                , 𝒢              , true_and] at ha0
      simp only [S, 𝒥                , 𝒢              , true_and] at hap
      rcases hap with ⟨rfl, rfl | ⟨hgt, _, _⟩⟩
      · rcases ha0 with hlt | ⟨_, hceq⟩
        · exact lt_irrefl _ hlt
        · exact (window_cells_distinct C.hb C.hpos C.hb0 C.hup le_rfl x ht).1 p.2 hnp hceq
      · rcases ha0 with hlt | ⟨heq, _⟩
        · omega
        · rw [heq] at hgt; exact lt_irrefl _ hgt
  have hdisj : (K : Set (Fin C.m × ℕ)).PairwiseDisjoint S := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hn₁ := hK_mem p₁ hp₁
    have hn₂ := hK_mem p₂ hp₂
    change Disjoint (S p₁) (S p₂)
    rw [𝒷                   ]
    intro a ha1 ha2
    cases a with
    | inl b =>
      rcases b with ⟨e, c⟩
      simp only [S, 𝒥                , 𝒢              , true_and] at ha1 ha2
      rcases ha1 with ⟨rfl, rfl | ⟨hgt1, hpr1, hst1⟩⟩
      · rcases ha2 with ⟨hceq, he2 | ⟨hgt2, _, _⟩⟩
        · have hi : p₁.1 = p₂.1 := (Prod.mk.inj he2).2
          have hn_ne : p₁.2 ≠ p₂.2 := fun h => hne (Prod.ext hi h)
          rw [← hi] at hn₂
          exact (window_cells_distinct C.hb C.hpos C.hb0 C.hup le_rfl x ht).2
            p₁.2 hn₁ p₂.2 hn₂ hn_ne hceq
        · exact lt_irrefl _ hgt2
      · rcases ha2 with ⟨hceq, rfl | ⟨hgt2, _, hst2⟩⟩
        · exact lt_irrefl _ hgt1
        · have hi : p₁.1 = p₂.1 := Fin.castSucc_inj.mp (hst1.symm.trans hst2)
          have hn_ne : p₁.2 ≠ p₂.2 := fun h => hne (Prod.ext hi h)
          rw [← hi] at hn₂
          have hbnd := C.edge_inSubtree_bounds U p₁.1 e hgt1 hpr1 hst1
          have hvle : vEnd C.m C.d C.g C.r (U, p₁.1) ≤ vEnd C.m C.d C.g C.r e := by
            have := C.uStart_le_vEnd e; omega
          exact (window_cells_distinct C.hb C.hpos C.hb0 C.hup hvle x ht).2
            p₁.2 hn₁ p₂.2 hn₂ hn_ne hceq
    | inr b =>
      rcases b with ⟨ℓ, c⟩
      simp only [S, 𝒥                , 𝒢              , true_and] at ha1 ha2
      rcases ha1 with ⟨rfl, hpr1, hst1⟩
      rcases ha2 with ⟨hceq, _, hst2⟩
      have hi : p₁.1 = p₂.1 := Fin.castSucc_inj.mp (hst1.symm.trans hst2)
      have hn_ne : p₁.2 ≠ p₂.2 := fun h => hne (Prod.ext hi h)
      rw [← hi] at hn₂
      have hvle := (C.leaf_inSubtree_bounds U p₁.1 ℓ hpr1 hst1).1
      exact (window_cells_distinct C.hb C.hpos C.hb0 C.hup hvle x ht).2
        p₁.2 hn₁ p₂.2 hn₂ hn_ne hceq
  have hdep0 : DependsOn S₀ {ω : Sample C | FirstDefaultAt ω x U} := by
    intro ω ω' h
    have hpref : ∀ (j : ℕ) (hj : j ≤ U.1.1),
        routePrefix ω x j (le_trans hj (le_of_lt U.1.2)) =
        routePrefix ω' x j (le_trans hj (le_of_lt U.1.2)) := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ihj =>
        intro hj
        simp only [routePrefix]
        rw [ihj (by omega)]
        congr 1
        apply routeStep_congr
        intro r
        exact h _ (by
          simp only [S₀, 𝒥                , 𝒢              , true_and]
          left
          exact Nat.lt_of_lt_of_le (𝒴                j) hj)
    have hstep_lt : ∀ j (hj : j < U.1.1),
        routeStep ω x ⟨⟨j, lt_trans hj U.1.2⟩, routePrefix ω x j (le_of_lt (lt_trans hj U.1.2))⟩ =
        routeStep ω' x ⟨⟨j, lt_trans hj U.1.2⟩, routePrefix ω' x j (le_of_lt (lt_trans hj U.1.2))⟩ := by
      intro j hj
      rw [hpref j (le_of_lt hj)]
      apply routeStep_congr
      intro r
      exact h _ (by
        simp only [S₀, 𝒥                , 𝒢              , true_and]
        left
        exact hj)
    have hstep_U : routeStep ω x U = routeStep ω' x U :=
      routeStep_congr fun r => h _ (by simp [S₀])
    simp only [𝒪                , FirstDefaultAt, hpref U.1.1 le_rfl, hstep_U]
    exact and_congr Iff.rfl (and_congr (forall₂_congr fun j hj => by rw [hstep_lt j hj]) Iff.rfl)
  have hdepS : ∀ p ∈ K, DependsOn (S p) {ω : Sample C | ¬ localTestQ ω U p.1 (x + t * C.b p.2)} := by
    intro p _ ω ω' h
    set z := x + t * C.b p.2
    have hrt : routeVal ω (U, p.1) z = routeVal ω' (U, p.1) z :=
      h _ (by simp [S, z])
    have hleaf : subtreeLeaf ω U p.1 z = subtreeLeaf ω' U p.1 z := by
      unfold subtreeLeaf
      refine routeFrom_congr_subtree U p.1 (C.d - (U.1.1 + 1)) (U.1.1 + 1) (by omega)
        (Fin.snoc U.2 p.1.castSucc) le_rfl ?_ ?_ ?_
      · intro a
        have h1 : (⟨a.1, by omega⟩ : Fin (U.1.1 + 1)) = a.castSucc := rfl
        rw [h1, Fin.snoc_castSucc]
      · have h1 : (⟨U.1.1, 𝒴                _⟩ : Fin (U.1.1 + 1)) = Fin.last U.1.1 := rfl
        rw [h1, Fin.snoc_last]
      · intro e' hgt hpr hst
        refine h _ ?_
        simp only [S, z, 𝒥                , 𝒢              , true_and]
        exact Or.inr ⟨hgt, hpr, hst⟩
    have hlv : leafVal ω (subtreeLeaf ω U p.1 z) z = leafVal ω' (subtreeLeaf ω' U p.1 z) z := by
      rw [hleaf]
      have hpr := subtreeLeaf_prefix ω' U p.1 z
      refine h _ ?_
      simp only [S, z, 𝒥                , 𝒢              , true_and]
      exact ⟨hpr.1, hpr.2⟩
    simp only [𝒪                , localTestQ, hrt, hlv]
  rw [finProb_inter_biInter_of_disjoint K S₀ S hdisj0 hdisj hdep0 hdepS]
  have hterm : ∀ p ∈ K,
      finProb {ω : Sample C | ¬ localTestQ ω U p.1 (x + t * C.b p.2)} =
      1 - 1 / (2 * (C.q : ℝ)) := by
    intro p _
    have hc : {ω : Sample C | ¬ localTestQ ω U p.1 (x + t * C.b p.2)} =
        ({ω : Sample C | localTestQ ω U p.1 (x + t * C.b p.2)})ᶜ := rfl
    rw [hc, finProb_compl, finProb_localTestQ]
  rw [𝓾                 rfl hterm, 𝓽                ]
  congr 1
  have hcardK : K.card = C.m * C.r (C.d - U.1.1) := by
    unfold K
    rw [𝓣                  ]
    · have hc : ∀ i : Fin C.m,
          ((𝒯          (uStart C.m C.d C.g C.r (U, i))
            (vEnd C.m C.d C.g C.r (U, i))).image (fun n => (i, n))).card =
          C.r (C.d - U.1.1) := by
        intro i
        rw [𝕒                              _ (fun _ _ h => (Prod.mk.inj h).2), 𝔙           ]
        have hv1 := C.vEnd_add_one (U, i)
        dsimp only at hv1
        omega
      simp [hc]
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [𝒷                   ]
      intro p hp1 hp2
      simp only [𝓁               ] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, h2⟩ := hp2
      exact hne (Prod.mk.inj h2).1.symm
  rw [hcardK]

/- Representative dilations and union bound at a fixed center `x` -/

private noncomputable def repDilations (C : Cfg) (x : ℝ) (U : InternalNode C.m C.d) : Finset ℝ := by
  classical
  exact insert (1 : ℝ) (𝒜.biUnion           fun i : Fin C.m =>
    (𝒯          (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i))).biUnion
      fun n => crossingFinset (gridSize C.b (vStar C.m C.d C.g C.r (U, i))) x (C.b n))

private lemma repDilations_subset_Icc (C : Cfg) (x : ℝ) (U : InternalNode C.m C.d) :
    ∀ t ∈ repDilations C x U, t ∈ Icc (1 : ℝ) 2 := by
  classical
  intro t ht
  unfold repDilations at ht
  rw [𝓓                ] at ht
  rcases ht with rfl | ht
  · exact ⟨le_rfl, by norm_num⟩
  · simp only [𝓃                 , 𝒢              , true_and] at ht
    obtain ⟨i, n, _, hmem⟩ := ht
    have hIoc := crossingFinset_subset_Ioc (gridSize_pos C.b _) x (C.hpos n) t hmem
    exact ⟨le_of_lt hIoc.1, hIoc.2⟩

private lemma card_repDilations_le (C : Cfg) (x : ℝ) (U : InternalNode C.m C.d) :
    ((repDilations C x U).card : ℝ) ≤
      1 + 3 * (C.m : ℝ) * (C.r (C.d - U.1.1) : ℝ) * (C.α⁻¹) ^ (2 * C.r (C.d - U.1.1)) := by
  classical
  unfold repDilations
  have h1 : (insert (1 : ℝ) (𝒜.biUnion           fun i : Fin C.m =>
      (𝒯          (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i))).biUnion
        fun n => crossingFinset (gridSize C.b (vStar C.m C.d C.g C.r (U, i))) x (C.b n))).card ≤
      1 + (𝒜.biUnion           fun i : Fin C.m =>
        (𝒯          (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i))).biUnion
          fun n => crossingFinset (gridSize C.b (vStar C.m C.d C.g C.r (U, i))) x (C.b n)).card := by
    have := 𝕐                     (1 : ℝ) (𝒜.biUnion           fun i : Fin C.m =>
      (𝒯          (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i))).biUnion
        fun n => crossingFinset (gridSize C.b (vStar C.m C.d C.g C.r (U, i))) x (C.b n))
    omega
  refine le_trans (𝓖.mpr           h1) ?_
  push_cast
  have hαinv_ge1 : 1 ≤ C.α⁻¹ := (one_le_inv₀ C.hα_pos).mpr C.hα_le1
  have hpow_ge1 : (1 : ℝ) ≤ (C.α⁻¹) ^ (2 * C.r (C.d - U.1.1)) := one_le_pow₀ hαinv_ge1
  have hterm : ∀ (i : Fin C.m) (n : ℕ),
      n ∈ 𝒯          (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i)) →
      ((crossingFinset (gridSize C.b (vStar C.m C.d C.g C.r (U, i))) x (C.b n)).card : ℝ) ≤
      3 * (C.α⁻¹) ^ (2 * C.r (C.d - U.1.1)) := by
    intro i n hn
    have hcc := card_crossingFinset_le (gridSize_pos C.b (vStar C.m C.d C.g C.r (U, i))) x (C.hpos n)
    have hgs := gridSize_lt_two_div C.hb C.hpos C.hb0 (vStar C.m C.d C.g C.r (U, i))
    have hbn : C.b n ≤ C.b (uStart C.m C.d C.g C.r (U, i)) := C.hb.antitone (𝓊.mp              hn).1
    have hdiv : C.b (uStart C.m C.d C.g C.r (U, i)) / C.b (vStar C.m C.d C.g C.r (U, i)) ≤
        (C.α⁻¹) ^ (2 * C.r (C.d - U.1.1)) := C.hwin (U, i)
    have hmul : (gridSize C.b (vStar C.m C.d C.g C.r (U, i)) : ℝ) * C.b n ≤
        2 * (C.α⁻¹) ^ (2 * C.r (C.d - U.1.1)) := by
      have h2div_nn : 0 ≤ 2 / C.b (vStar C.m C.d C.g C.r (U, i)) :=
        div_nonneg (by norm_num) (C.hpos _).le
      calc (gridSize C.b (vStar C.m C.d C.g C.r (U, i)) : ℝ) * C.b n
          ≤ (2 / C.b (vStar C.m C.d C.g C.r (U, i))) * C.b (uStart C.m C.d C.g C.r (U, i)) := by
            exact mul_le_mul hgs.le hbn (C.hpos n).le h2div_nn
        _ = 2 * (C.b (uStart C.m C.d C.g C.r (U, i)) / C.b (vStar C.m C.d C.g C.r (U, i))) := by ring
        _ ≤ 2 * (C.α⁻¹) ^ (2 * C.r (C.d - U.1.1)) := by linarith
    linarith
  have hbi1 : ((𝒜.biUnion           fun i : Fin C.m =>
      (𝒯          (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i))).biUnion
        fun n => crossingFinset (gridSize C.b (vStar C.m C.d C.g C.r (U, i))) x (C.b n)).card : ℝ) ≤
      ∑ i : Fin C.m, ∑ n ∈ 𝒯          (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i)),
        ((crossingFinset (gridSize C.b (vStar C.m C.d C.g C.r (U, i))) x (C.b n)).card : ℝ) := by
    have hnat : (𝒜.biUnion           fun i : Fin C.m =>
        (𝒯          (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i))).biUnion
          fun n => crossingFinset (gridSize C.b (vStar C.m C.d C.g C.r (U, i))) x (C.b n)).card ≤
        ∑ i : Fin C.m, ∑ n ∈ 𝒯          (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i)),
          (crossingFinset (gridSize C.b (vStar C.m C.d C.g C.r (U, i))) x (C.b n)).card := by
      refine le_trans 𝓯                      ?_
      exact 𝒿                 fun i _ => 𝓯                     
    exact_mod_cast hnat
  have hsum_le : (∑ i : Fin C.m,
      ∑ n ∈ 𝒯          (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i)),
        ((crossingFinset (gridSize C.b (vStar C.m C.d C.g C.r (U, i))) x (C.b n)).card : ℝ)) ≤
      3 * (C.m : ℝ) * (C.r (C.d - U.1.1) : ℝ) * (C.α⁻¹) ^ (2 * C.r (C.d - U.1.1)) := by
    have hinner : ∀ i : Fin C.m,
        (∑ n ∈ 𝒯          (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i)),
          ((crossingFinset (gridSize C.b (vStar C.m C.d C.g C.r (U, i))) x (C.b n)).card : ℝ)) ≤
        (C.r (C.d - U.1.1) : ℝ) * (3 * (C.α⁻¹) ^ (2 * C.r (C.d - U.1.1))) := by
      intro i
      refine le_trans (𝒿                 fun n hn => hterm i n hn) ?_
      rw [𝒱               , nsmul_eq_mul, 𝔙           ]
      have hv1 := C.vEnd_add_one (U, i)
      dsimp only at hv1
      have hcard : vEnd C.m C.d C.g C.r (U, i) + 1 - uStart C.m C.d C.g C.r (U, i) =
          C.r (C.d - U.1.1) := by omega
      rw [hcard]
    refine le_trans (𝒿                 fun i _ => hinner i) ?_
    rw [𝒱               , 𝒵               , 𝒹               , nsmul_eq_mul]
    linarith
  linarith


private lemma exists_repDilation_localTestQ_eq (C : Cfg) (ω : Sample C) (x : ℝ)
    (U : InternalNode C.m C.d) {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    ∃ t₀ ∈ repDilations C x U, ∀ (i : Fin C.m) (n : ℕ),
      n ∈ Icc (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i)) →
      (localTestQ ω U i (x + t * C.b n) ↔ localTestQ ω U i (x + t₀ * C.b n)) := by
  classical
  let Rle : Finset ℝ := (repDilations C x U).filter (· ≤ t)
  have h1mem : (1 : ℝ) ∈ Rle := by
    simp only [Rle, 𝒥                , repDilations, 𝓓                , true_or, true_and]
    exact ht.1
  have hne : Rle.Nonempty := ⟨1, h1mem⟩
  set t₀ := Rle.max' hne
  have ht₀_mem : t₀ ∈ Rle := 𝕀               Rle hne
  have ht₀_rep : t₀ ∈ repDilations C x U := (𝒥.mp                 ht₀_mem).1
  have ht₀_le : t₀ ≤ t := (𝒥.mp                 ht₀_mem).2
  have ht₀_ge1 : 1 ≤ t₀ := (repDilations_subset_Icc C x U t₀ ht₀_rep).1
  refine ⟨t₀, ht₀_rep, fun i n hn => ?_⟩
  have hno : ∀ s ∈ crossingFinset (gridSize C.b (vStar C.m C.d C.g C.r (U, i))) x (C.b n),
      ¬ (t₀ < s ∧ s ≤ t) := by
    intro s hs ⟨hlt, hle⟩
    have hs_rep : s ∈ repDilations C x U := by
      unfold repDilations
      rw [𝓓                ]
      right
      simp only [𝓃                 , 𝒢              , true_and, 𝓊             ]
      exact ⟨i, n, hn, hs⟩
    have hs_Rle : s ∈ Rle := 𝒥.mpr                 ⟨hs_rep, hle⟩
    exact not_le_of_gt hlt (𝕁              Rle s hs_Rle)
  have hfl := floor_eq_of_no_crossing (gridSize_pos C.b (vStar C.m C.d C.g C.r (U, i)))
    x (C.hpos n) ht₀_ge1 ht₀_le ht.2 hno
  have hcell_star := cellIdx_eq_of_floor_eq (gridSize_pos C.b (vStar C.m C.d C.g C.r (U, i))) hfl
  have hcell_le : ∀ {j : ℕ}, j ≤ vStar C.m C.d C.g C.r (U, i) →
      cellIdx (gridSize C.b j) (gridSize_pos C.b j) (x + t * C.b n) =
      cellIdx (gridSize C.b j) (gridSize_pos C.b j) (x + t₀ * C.b n) := by
    intro j hj
    exact cellIdx_eq_of_dvd (gridSize_pos C.b j) (gridSize_pos C.b _)
      (gridSize_dvd C.hb C.hpos hj) hcell_star
  have hrt : routeVal ω (U, i) (x + t * C.b n) = routeVal ω (U, i) (x + t₀ * C.b n) := by
    unfold routeVal edgeCell
    rw [hcell_le (C.vEnd_le_vStar (U, i))]
  have hleaf : subtreeLeaf ω U i (x + t * C.b n) = subtreeLeaf ω U i (x + t₀ * C.b n) := by
    have hrec : ∀ (s k : ℕ) (hk : k + s = C.d) (p : Fin k → Fin (C.m + 1))
        (hge : U.1.1 + 1 ≤ k)
        (hpref : ∀ a : Fin U.1.1, p ⟨a.1, lt_of_lt_of_le (lt_trans a.2 (𝒴                _)) hge⟩ = U.2 a)
        (hstep : p ⟨U.1.1, lt_of_lt_of_le (𝒴                _) hge⟩ = i.castSucc),
        routeFrom ω (x + t * C.b n) s k hk p = routeFrom ω (x + t₀ * C.b n) s k hk p := by
      intro s
      induction s with
      | zero => intro _ _ _ _ _ _; rfl
      | succ s ih =>
        intro k hk p hge hpref hstep
        simp only [routeFrom]
        have hgt : U.1.1 < k := by omega
        have hrs : routeStep ω (x + t * C.b n) ⟨⟨k, by omega⟩, p⟩ =
            routeStep ω (x + t₀ * C.b n) ⟨⟨k, by omega⟩, p⟩ := by
          have hrv : ∀ j : Fin C.m,
              routeVal ω (⟨⟨k, by omega⟩, p⟩, j) (x + t * C.b n) =
              routeVal ω (⟨⟨k, by omega⟩, p⟩, j) (x + t₀ * C.b n) := by
            intro j
            have hbnd := (C.edge_inSubtree_bounds U i (⟨⟨k, by omega⟩, p⟩, j) hgt hpref hstep).2
            unfold routeVal edgeCell
            rw [hcell_le hbnd]
          unfold routeStep
          simp_rw [hrv]
        rw [hrs]
        refine ih (k + 1) (by omega) _ (by omega) ?_ ?_
        · intro a
          have h1 : (⟨a.1, by omega⟩ : Fin (k + 1)) = (⟨a.1, by omega⟩ : Fin k).castSucc := rfl
          rw [h1, Fin.snoc_castSucc]; exact hpref a
        · have h1 : (⟨U.1.1, by omega⟩ : Fin (k + 1)) = (⟨U.1.1, by omega⟩ : Fin k).castSucc := rfl
          rw [h1, Fin.snoc_castSucc]; exact hstep
    unfold subtreeLeaf
    refine hrec (C.d - (U.1.1 + 1)) (U.1.1 + 1) (by omega) (Fin.snoc U.2 i.castSucc) le_rfl ?_ ?_
    · intro a
      have h1 : (⟨a.1, by omega⟩ : Fin (U.1.1 + 1)) = a.castSucc := rfl
      rw [h1, Fin.snoc_castSucc]
    · have h1 : (⟨U.1.1, 𝒴                _⟩ : Fin (U.1.1 + 1)) = Fin.last U.1.1 := rfl
      rw [h1, Fin.snoc_last]
  have hlv : leafVal ω (subtreeLeaf ω U i (x + t * C.b n)) (x + t * C.b n) =
      leafVal ω (subtreeLeaf ω U i (x + t₀ * C.b n)) (x + t₀ * C.b n) := by
    rw [hleaf]
    have hpr := subtreeLeaf_prefix ω U i (x + t₀ * C.b n)
    have hbnd := (C.leaf_inSubtree_bounds U i (subtreeLeaf ω U i (x + t₀ * C.b n)) hpr.1 hpr.2).2
    unfold leafVal leafCell
    rw [hcell_le hbnd]
  simp only [localTestQ, hrt, hlv]

private lemma finProb_bad_at_stable_center (C : Cfg) {x : ℝ} (hstab : IsStable C x)
    {δ₁ δ₂ : ℝ} (hδ₁ : (1 - (1 / 2 : ℝ) ^ C.m) ^ C.d ≤ δ₁)
    (hδ₂ : ∀ h : ℕ, 1 ≤ h → h ≤ C.d →
      (1 + 3 * (C.m : ℝ) * (C.r h : ℝ) * (C.α⁻¹) ^ (2 * C.r h)) *
        (1 - 1 / (2 * (C.q : ℝ))) ^ (C.m * C.r h) ≤ δ₂) :
    finProb {ω : Sample C | ∃ t ∈ Icc (1 : ℝ) 2, ∀ n < treeSpan C.m C.g C.r C.d,
      ¬ inB ω (x + t * C.b n)} ≤ δ₁ + δ₂ := by
  classical
  let Bad := {ω : Sample C | ∃ t ∈ Icc (1 : ℝ) 2, ∀ n < treeSpan C.m C.g C.r C.d,
    ¬ inB ω (x + t * C.b n)}
  let FailU (U : InternalNode C.m C.d) : Set (Sample C) :=
    ⋃ t₀ ∈ repDilations C x U,
      ({ω : Sample C | FirstDefaultAt ω x U} ∩
        ⋂ p ∈ (𝒜.biUnion           fun i : Fin C.m =>
          (𝒯          (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i))).image
            (fun n => (i, n))),
        {ω : Sample C | ¬ localTestQ ω U p.1 (x + t₀ * C.b p.2)})
  have hsub : Bad ⊆ {ω : Sample C | NoDefault ω x} ∪
      ⋃ U ∈ (𝒜           : Finset (InternalNode C.m C.d)), FailU U := by
    intro ω hω
    rcases noDefault_or_exists_firstDefault ω x with hnd | ⟨U, hdef⟩
    · exact Or.inl hnd
    · right
      simp only [𝓮             , 𝒢              , exists_true_left]
      refine ⟨U, ?_⟩
      obtain ⟨t, ht, hno⟩ := hω
      obtain ⟨t₀, ht₀, hiff⟩ := exists_repDilation_localTestQ_eq C ω x U ht
      simp only [FailU, 𝓮             , exists_prop]
      refine ⟨t₀, ht₀, hdef, ?_⟩
      simp only [𝓒             , 𝓃                 , 𝒢              , true_and,
        𝓁               , 𝓊             , 𝒪                ]
      rintro p ⟨i, n, hn, rfl⟩ hQ0
      have hQ : localTestQ ω U i (x + t * C.b n) := (hiff i n hn).mpr hQ0
      have hin := localTestQ_imp_inB ω hstab hdef hn ht hQ
      have hn_lt : n < treeSpan C.m C.g C.r C.d :=
        lt_of_le_of_lt hn.2 (C.vEnd_lt_treeSpan (U, i))
      exact hno n hn_lt hin
  have hFailU : ∀ U : InternalNode C.m C.d,
      finProb (FailU U) ≤ finProb {ω : Sample C | FirstDefaultAt ω x U} * δ₂ := by
    intro U
    refine le_trans (finProb_biUnion_le (repDilations C x U) _) ?_
    have hterm : ∀ t₀ ∈ repDilations C x U,
        finProb ({ω : Sample C | FirstDefaultAt ω x U} ∩
          ⋂ p ∈ (𝒜.biUnion           fun i : Fin C.m =>
            (𝒯          (uStart C.m C.d C.g C.r (U, i)) (vEnd C.m C.d C.g C.r (U, i))).image
              (fun n => (i, n))),
          {ω : Sample C | ¬ localTestQ ω U p.1 (x + t₀ * C.b p.2)}) =
        finProb {ω : Sample C | FirstDefaultAt ω x U} *
          (1 - 1 / (2 * (C.q : ℝ))) ^ (C.m * C.r (C.d - U.1.1)) :=
      fun t₀ ht₀ => finProb_firstDefault_and_all_fail C x U (repDilations_subset_Icc C x U t₀ ht₀)
    rw [𝒽                rfl hterm, 𝒱               , nsmul_eq_mul]
    have hcard := card_repDilations_le C x U
    have hbase : 0 ≤ (1 - 1 / (2 * (C.q : ℝ))) ^ (C.m * C.r (C.d - U.1.1)) := by
      apply pow_nonneg
      have hq1 : (1 : ℝ) ≤ (C.q : ℝ) := by exact_mod_cast C.hq
      have : 1 / (2 * (C.q : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    have hprod : ((repDilations C x U).card : ℝ) *
        (1 - 1 / (2 * (C.q : ℝ))) ^ (C.m * C.r (C.d - U.1.1)) ≤ δ₂ :=
      le_trans (mul_le_mul_of_nonneg_right hcard hbase)
        (hδ₂ (C.d - U.1.1) (by have := U.1.2; omega) (by omega))
    have hnn := finProb_nonneg {ω : Sample C | FirstDefaultAt ω x U}
    calc ((repDilations C x U).card : ℝ) *
          (finProb {ω : Sample C | FirstDefaultAt ω x U} *
            (1 - 1 / (2 * (C.q : ℝ))) ^ (C.m * C.r (C.d - U.1.1)))
        = finProb {ω : Sample C | FirstDefaultAt ω x U} *
          (((repDilations C x U).card : ℝ) *
            (1 - 1 / (2 * (C.q : ℝ))) ^ (C.m * C.r (C.d - U.1.1))) := by ring
      _ ≤ finProb {ω : Sample C | FirstDefaultAt ω x U} * δ₂ :=
          mul_le_mul_of_nonneg_left hprod hnn
  have hsum_U : ∑ U : InternalNode C.m C.d, finProb {ω : Sample C | FirstDefaultAt ω x U} ≤ 1 := by
    rw [← finProb_biUnion_disjoint 𝒜           _
      ((firstDefaultAt_pairwiseDisjoint C x).subset (Set.subset_univ _))]
    exact finProb_le_one _
  have hδ₂_nn : 0 ≤ δ₂ := by
    have h0 := hδ₂ 1 le_rfl C.hd
    have hq1 : (1 : ℝ) ≤ (C.q : ℝ) := by exact_mod_cast C.hq
    have h1 : 0 ≤ 1 - 1 / (2 * (C.q : ℝ)) := by
      have : 1 / (2 * (C.q : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have h2 : 0 ≤ (1 + 3 * (C.m : ℝ) * (C.r 1 : ℝ) * (C.α⁻¹) ^ (2 * C.r 1)) *
        (1 - 1 / (2 * (C.q : ℝ))) ^ (C.m * C.r 1) := by
      have hαp := C.hα_pos
      positivity
    exact le_trans h2 h0
  calc finProb Bad
      ≤ finProb ({ω : Sample C | NoDefault ω x} ∪
          ⋃ U ∈ (𝒜           : Finset (InternalNode C.m C.d)), FailU U) := finProb_mono hsub
    _ ≤ finProb {ω : Sample C | NoDefault ω x} +
          finProb (⋃ U ∈ (𝒜           : Finset (InternalNode C.m C.d)), FailU U) :=
        finProb_union_le _ _
    _ ≤ δ₁ + ∑ U : InternalNode C.m C.d, finProb (FailU U) := by
        have h1 : finProb {ω : Sample C | NoDefault ω x} ≤ δ₁ := by
          rw [finProb_noDefault]; exact hδ₁
        exact add_le_add h1 (finProb_biUnion_le 𝒜           FailU)
    _ ≤ δ₁ + ∑ U : InternalNode C.m C.d, finProb {ω : Sample C | FirstDefaultAt ω x U} * δ₂ :=
        add_le_add_right (𝒿                 fun U _ => hFailU U) δ₁
    _ = δ₁ + (∑ U : InternalNode C.m C.d, finProb {ω : Sample C | FirstDefaultAt ω x U}) * δ₂ := by
        rw [𝔇             ]
    _ ≤ δ₁ + 1 * δ₂ := add_le_add_right (mul_le_mul_of_nonneg_right hsum_U hδ₂_nn) δ₁
    _ = δ₁ + δ₂ := by ring

/- ### Section 5: Single-scale open hitting set via finite-sample averaging -/

private noncomputable def Nstar (C : Cfg) : ℕ :=
  gridSize C.b (treeSpan C.m C.g C.r C.d)

private lemma Nstar_pos (C : Cfg) : 0 < Nstar C :=
  gridSize_pos C.b _

private lemma inB_iff_of_Nstar_cell_eq (C : Cfg) (ω : Sample C) {z₁ z₂ : ℝ}
    (h : cellIdx (Nstar C) (Nstar_pos C) z₁ = cellIdx (Nstar C) (Nstar_pos C) z₂) :
    inB ω z₁ ↔ inB ω z₂ := by
  have hedge : ∀ e : Edge C.m C.d, edgeCell C e z₁ = edgeCell C e z₂ := by
    intro e
    exact cellIdx_eq_of_dvd (gridSize_pos C.b _) (Nstar_pos C)
      (gridSize_dvd C.hb C.hpos (le_of_lt (C.vEnd_lt_treeSpan e))) h
  have hleaf_cell : ∀ ℓ : Leaf C.m C.d, leafCell C ℓ z₁ = leafCell C ℓ z₂ := by
    intro ℓ
    exact cellIdx_eq_of_dvd (gridSize_pos C.b _) (Nstar_pos C)
      (gridSize_dvd C.hb C.hpos (le_of_lt (C.leafIdx_lt_treeSpan ℓ))) h
  have hstep : ∀ P : InternalNode C.m C.d, routeStep ω z₁ P = routeStep ω z₂ P := by
    intro P
    have hrv : ∀ j : Fin C.m, routeVal ω (P, j) z₁ = routeVal ω (P, j) z₂ := by
      intro j; unfold routeVal; rw [hedge (P, j)]
    unfold routeStep
    simp_rw [hrv]
  have hpref : ∀ (k : ℕ) (hk : k ≤ C.d), routePrefix ω z₁ k hk = routePrefix ω z₂ k hk := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [routePrefix]
      rw [ih (by omega), hstep]
  have hrl : routeLeaf ω z₁ = routeLeaf ω z₂ := hpref C.d le_rfl
  unfold inB leafVal
  rw [hrl, hleaf_cell]

private noncomputable def cellCenter (C : Cfg) (k : Fin (Nstar C)) : ℝ :=
  (k.1 : ℝ) / (Nstar C : ℝ) + 1 / (2 * (Nstar C : ℝ))

private lemma cellIdx_cellCenter (C : Cfg) (k : Fin (Nstar C)) :
    cellIdx (Nstar C) (Nstar_pos C) (cellCenter C k) = k := by
  have hNpos : (0 : ℝ) < (Nstar C : ℝ) := by exact_mod_cast Nstar_pos C
  have hmul : (Nstar C : ℝ) * cellCenter C k = (k.1 : ℝ) + 1 / 2 := by
    unfold cellCenter
    field_simp [ne_of_gt hNpos]
  have hfl : 𝒩         ((Nstar C : ℝ) * cellCenter C k) = (k.1 : ℤ) := by
    rw [hmul]
    exact 𝓛.mpr                ⟨by push_cast; linarith, by push_cast; linarith⟩
  ext
  simp only [cellIdx, hfl]
  have hmod : (k.1 : ℤ) % (Nstar C : ℤ) = (k.1 : ℤ) :=
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast k.2)
  rw [hmod]
  exact Int.toNat_natCast k.1

private def cellSelected (C : Cfg) (ω : Sample C) (k : Fin (Nstar C)) : Prop :=
  inB ω (cellCenter C k)

private noncomputable def gridLinesOpen (C : Cfg) (δ : ℝ) : Set ℝ :=
  ⋃ k : Fin (2 * Nstar C + 2),
    Ioo ((k.1 : ℝ) / (Nstar C : ℝ) - δ) ((k.1 : ℝ) / (Nstar C : ℝ) + δ)

private noncomputable def B_open (C : Cfg) (ω : Sample C) : Set ℝ :=
  ⋃ k : Fin (2 * Nstar C + 1),
    ⋃ (_ : cellSelected C ω ⟨k.1 % Nstar C, 𝔂          _ (Nstar_pos C)⟩),
      Ioo ((k.1 : ℝ) / (Nstar C : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / (Nstar C : ℝ))

private noncomputable def B_open_plus (C : Cfg) (δ : ℝ) (ω : Sample C) : Set ℝ :=
  B_open C ω ∪ gridLinesOpen C δ

private lemma isOpen_B_open_plus (C : Cfg) (δ : ℝ) (ω : Sample C) :
    IsOpen (B_open_plus C δ ω) :=
  (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo).union
    (isOpen_iUnion fun _ => isOpen_Ioo)

private lemma inB_imp_mem_B_open_plus (C : Cfg) {δ : ℝ} (hδ : 0 < δ) (ω : Sample C)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 2) (hin : inB ω z) :
    z ∈ B_open_plus C δ ω := by
  have hNpos : (0 : ℝ) < (Nstar C : ℝ) := by exact_mod_cast Nstar_pos C
  set mZ : ℤ := 𝒩         ((Nstar C : ℝ) * z)
  have hm_nn : 0 ≤ mZ := 𝔐.mpr                (mul_nonneg hNpos.le hz.1)
  have hm_le : mZ ≤ (2 * Nstar C : ℕ) := by
    have h1 : (Nstar C : ℝ) * z ≤ ((2 * Nstar C : ℕ) : ℝ) := by push_cast; nlinarith [hz.2]
    exact Int.floor_le_iff.mpr (by exact_mod_cast (by linarith : (Nstar C : ℝ) * z < ((2 * Nstar C : ℕ) : ℝ) + 1))
  set m : ℕ := mZ.toNat
  have hm_eq : (m : ℤ) = mZ := 𝔁                   hm_nn
  have hm_lt : m < 2 * Nstar C + 1 := by omega
  have hlo : (m : ℝ) / (Nstar C : ℝ) ≤ z := by
    rw [div_le_iff₀ hNpos]
    have hfl := 𝓈            ((Nstar C : ℝ) * z)
    have hmr : (m : ℝ) = (mZ : ℝ) := by exact_mod_cast hm_eq
    linarith
  have hhi : z < ((m + 1 : ℕ) : ℝ) / (Nstar C : ℝ) := by
    rw [lt_div_iff₀ hNpos]
    have hfl := 𝒸                    ((Nstar C : ℝ) * z)
    have hmr : ((m + 1 : ℕ) : ℝ) = (mZ : ℝ) + 1 := by
      have : ((m + 1 : ℕ) : ℤ) = mZ + 1 := by omega
      exact_mod_cast this
    linarith
  by_cases heq : z = (m : ℝ) / (Nstar C : ℝ)
  · right
    rw [gridLinesOpen, mem_iUnion]
    refine ⟨⟨m, by omega⟩, ?_⟩
    exact ⟨by dsimp only; linarith [heq], by dsimp only; linarith [heq]⟩
  · left
    have hlt : (m : ℝ) / (Nstar C : ℝ) < z := lt_of_le_of_ne hlo (Ne.symm heq)
    let kmod : Fin (Nstar C) := ⟨m % Nstar C, 𝔂          _ (Nstar_pos C)⟩
    have hcell_eq : cellIdx (Nstar C) (Nstar_pos C) z =
        cellIdx (Nstar C) (Nstar_pos C) (cellCenter C kmod) := by
      rw [cellIdx_cellCenter]
      ext
      simp only [cellIdx, kmod]
      change (mZ % (Nstar C : ℤ)).toNat = m % Nstar C
      rw [← hm_eq]
      norm_cast
    have hsel : cellSelected C ω kmod :=
      (inB_iff_of_Nstar_cell_eq C ω hcell_eq).mp hin
    rw [B_open, mem_iUnion]
    refine ⟨⟨m, hm_lt⟩, ?_⟩
    rw [mem_iUnion]
    exact ⟨hsel, hlt, hhi⟩

private lemma volume_gridLinesOpen_le (C : Cfg) (δ : ℝ) :
    volume (gridLinesOpen C δ) ≤ 𝒦              ((2 * (Nstar C : ℝ) + 2) * (2 * δ)) := by
  have h1 : volume (gridLinesOpen C δ) ≤
      ∑ k : Fin (2 * Nstar C + 2),
        volume (Ioo ((k.1 : ℝ) / (Nstar C : ℝ) - δ) ((k.1 : ℝ) / (Nstar C : ℝ) + δ)) :=
    measure_iUnion_fintype_le volume _
  have hterm : ∀ k : Fin (2 * Nstar C + 2),
      volume (Ioo ((k.1 : ℝ) / (Nstar C : ℝ) - δ) ((k.1 : ℝ) / (Nstar C : ℝ) + δ)) =
      𝒦              (2 * δ) := by
    intro k
    rw [𝔍              ]
    congr 1
    ring
  rw [𝒽                rfl fun k _ => hterm k, 𝒱               , 𝒵               ,
    𝒹               , nsmul_eq_mul, ← 𝓗                     ,
    ← 𝓦                  (by positivity)] at h1
  convert h1 using 2
  push_cast
  ring

private lemma volume_B_open_inter_Icc_le (C : Cfg) (ω : Sample C) :
    volume (B_open C ω ∩ Icc (0 : ℝ) 1) ≤
      𝒦             
        ((∑ k : Fin (Nstar C), by classical exact if cellSelected C ω k then (1 : ℝ) else 0) /
          (Nstar C : ℝ)) := by
  classical
  have hNpos : (0 : ℝ) < (Nstar C : ℝ) := by exact_mod_cast Nstar_pos C
  have hsub : B_open C ω ∩ Icc (0 : ℝ) 1 ⊆
      ⋃ k : Fin (Nstar C),
        if cellSelected C ω k then
          Ioo ((k.1 : ℝ) / (Nstar C : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / (Nstar C : ℝ))
        else ∅ := by
    intro z ⟨hzB, hzI⟩
    rw [B_open, mem_iUnion] at hzB
    obtain ⟨k, hk⟩ := hzB
    rw [mem_iUnion] at hk
    obtain ⟨hsel, hlo, hhi⟩ := hk
    have hk_lt : k.1 < Nstar C := by
      by_contra hge
      push Not at hge
      have h1 : (1 : ℝ) ≤ (k.1 : ℝ) / (Nstar C : ℝ) := by
        rw [one_le_div hNpos]
        exact_mod_cast hge
      linarith [hzI.2]
    rw [mem_iUnion]
    refine ⟨⟨k.1, hk_lt⟩, ?_⟩
    have hmod : (⟨k.1 % Nstar C, 𝔂          _ (Nstar_pos C)⟩ : Fin (Nstar C)) = ⟨k.1, hk_lt⟩ := by
      ext; exact Nat.mod_eq_of_lt hk_lt
    rw [hmod] at hsel
    rw [if_pos hsel]
    exact ⟨hlo, hhi⟩
  refine le_trans (measure_mono hsub) (le_trans (measure_iUnion_fintype_le volume _) ?_)
  have hterm : ∀ k : Fin (Nstar C),
      volume (if cellSelected C ω k then
        Ioo ((k.1 : ℝ) / (Nstar C : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / (Nstar C : ℝ)) else ∅) =
      𝒦              ((if cellSelected C ω k then (1 : ℝ) else 0) / (Nstar C : ℝ)) := by
    intro k
    split_ifs with h
    · rw [𝔍              ]
      congr 1
      push_cast
      field_simp [ne_of_gt hNpos]
      ring
    · simp
  rw [𝒽                rfl fun k _ => hterm k,
    ← 𝔦                            (fun k _ => by split_ifs <;> positivity),
    ← 𝓬             ]

private def K_bad (C : Cfg) (δ : ℝ) (ω : Sample C) : Set ℝ :=
  {x ∈ Icc (0 : ℝ) 1 | ∃ t ∈ Icc (1 : ℝ) 2, ∀ n < treeSpan C.m C.g C.r C.d,
    x + t * C.b n ∉ B_open_plus C δ ω}

private lemma isCompact_K_bad (C : Cfg) (δ : ℝ) (ω : Sample C) :
    IsCompact (K_bad C δ ω) := by
  let F : Set (ℝ × ℝ) :=
    (Icc (0 : ℝ) 1 ×ˢ Icc (1 : ℝ) 2) ∩
      ⋂ n ∈ 𝔑            (treeSpan C.m C.g C.r C.d),
        {p : ℝ × ℝ | p.1 + p.2 * C.b n ∉ B_open_plus C δ ω}
  have hclosed : IsClosed (⋂ n ∈ 𝔑            (treeSpan C.m C.g C.r C.d),
      {p : ℝ × ℝ | p.1 + p.2 * C.b n ∉ B_open_plus C δ ω}) := by
    refine isClosed_biInter fun n _ => ?_
    have hcont : Continuous (fun p : ℝ × ℝ => p.1 + p.2 * C.b n) := by fun_prop
    exact (isOpen_B_open_plus C δ ω).isClosed_compl.preimage hcont
  have hcompF : IsCompact F := (isCompact_Icc.prod isCompact_Icc).inter_right hclosed
  have hproj : Prod.fst '' F = K_bad C δ ω := by
    ext x
    simp only [𝓨            , Prod.exists, F, K_bad, 𝓆                , Set.mem_prod,
      𝓒             , 𝔹               , 𝒪                ]
    constructor
    · rintro ⟨a, t, ⟨⟨ha, ht⟩, hall⟩, rfl⟩
      exact ⟨ha, t, ht, hall⟩
    · rintro ⟨hx, t, ht, hall⟩
      exact ⟨x, t, ⟨⟨hx, ht⟩, hall⟩, rfl⟩
  rw [← hproj]
  exact hcompF.image continuous_fst

private lemma K_bad_subset_Icc (C : Cfg) (δ : ℝ) (ω : Sample C) :
    K_bad C δ ω ⊆ Icc (0 : ℝ) 1 :=
  fun _ hx => hx.1

private lemma K_bad_subset_not_inB (C : Cfg) {δ : ℝ} (hδ : 0 < δ) (ω : Sample C) {x : ℝ}
    (hx : x ∈ K_bad C δ ω) :
    ∃ t ∈ Icc (1 : ℝ) 2, ∀ n < treeSpan C.m C.g C.r C.d, ¬ inB ω (x + t * C.b n) := by
  obtain ⟨hxI, t, ht, hno⟩ := hx
  refine ⟨t, ht, fun n hn hin => hno n hn ?_⟩
  apply inB_imp_mem_B_open_plus C hδ ω _ hin
  have hbn_le : C.b n ≤ C.b 0 := C.hb.antitone (𝓍           n)
  exact ⟨by nlinarith [hxI.1, ht.1, C.hpos n], by nlinarith [hxI.2, ht.1, ht.2, C.hb0, hbn_le]⟩

private noncomputable def badEdge (C : Cfg) (e : Edge C.m C.d) : Set ℝ :=
  let N := gridSize C.b (vEnd C.m C.d C.g C.r e)
  let ρ := 2 * C.b (vEnd C.m C.d C.g C.r e + C.g + 1)
  ⋃ k : Fin (N + 1), Icc ((k.1 : ℝ) / (N : ℝ) - ρ) ((k.1 : ℝ) / (N : ℝ))

private noncomputable def X_unstab (C : Cfg) : Set ℝ :=
  ⋃ e : Edge C.m C.d, badEdge C e

private lemma measurableSet_X_unstab (C : Cfg) : MeasurableSet (X_unstab C) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Icc

private lemma isStable_of_not_mem_X_unstab (C : Cfg) {x : ℝ} (hxI : x ∈ Icc (0 : ℝ) 1)
    (hx : x ∉ X_unstab C) : IsStable C x := by
  intro e n hn t ht
  set N := gridSize C.b (vEnd C.m C.d C.g C.r e)
  have hNpos : 0 < N := gridSize_pos C.b _
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  set ρ := 2 * C.b (vEnd C.m C.d C.g C.r e + C.g + 1)
  have hρpos : 0 < ρ := by linarith [C.hpos (vEnd C.m C.d C.g C.r e + C.g + 1)]
  have hx_ne : x ∉ badEdge C e := fun h => hx (mem_iUnion.mpr ⟨e, h⟩)
  have hx_lt1 : x < 1 := by
    apply lt_of_le_of_ne hxI.2
    intro h1
    apply hx_ne
    rw [badEdge, mem_iUnion]
    refine ⟨⟨N, 𝒴                N⟩, ?_⟩
    rw [h1, div_self (ne_of_gt hNposR)]
    exact ⟨by linarith, le_rfl⟩
  set mZ : ℤ := 𝒩         ((N : ℝ) * x)
  have hm_nn : 0 ≤ mZ := 𝔐.mpr                (mul_nonneg hNposR.le hxI.1)
  have hm_ltN : mZ < (N : ℤ) := by
    have : (N : ℝ) * x < (N : ℝ) := by nlinarith
    exact Int.floor_lt.mpr (by exact_mod_cast this)
  set k : ℕ := (mZ + 1).toNat
  have hk_eq : (k : ℤ) = mZ + 1 := 𝔁                   (by omega)
  have hk_lt : k < N + 1 := by omega
  have hx_lt_k : x < (k : ℝ) / (N : ℝ) := by
    rw [lt_div_iff₀ hNposR]
    have hfl := 𝒸                    ((N : ℝ) * x)
    have hkr : (k : ℝ) = (mZ : ℝ) + 1 := by exact_mod_cast hk_eq
    linarith
  have hx_lt_kρ : x < (k : ℝ) / (N : ℝ) - ρ := by
    by_contra hge
    push Not at hge
    apply hx_ne
    rw [badEdge, mem_iUnion]
    exact ⟨⟨k, hk_lt⟩, hge, le_of_lt hx_lt_k⟩
  have hfl_eq : 𝒩         ((N : ℝ) * (x + t * C.b n)) = mZ := by
    apply 𝓛.mpr               
    constructor
    · have hfl := 𝓈            ((N : ℝ) * x)
      have htb : 0 ≤ t * C.b n := mul_nonneg (by linarith [ht.1]) (C.hpos n).le
      nlinarith
    · have hbn : C.b n ≤ C.b (vEnd C.m C.d C.g C.r e + C.g + 1) := C.hb.antitone hn
      have htb : t * C.b n ≤ ρ := by nlinarith [ht.2, C.hpos n]
      have hsum : x + t * C.b n < (k : ℝ) / (N : ℝ) := by linarith
      have hmul : (N : ℝ) * (x + t * C.b n) < (k : ℝ) := by
        have := (lt_div_iff₀ hNposR).mp hsum
        linarith
      have hkr : (k : ℝ) = (mZ : ℝ) + 1 := by exact_mod_cast hk_eq
      linarith
  unfold edgeCell
  exact cellIdx_eq_of_floor_eq hNpos hfl_eq

private lemma b_ratio_upper_pow (C : Cfg) :
    ∀ u k : ℕ, C.b (u + k) ≤ (1 / 2 : ℝ) ^ k * C.b u := by
  intro u k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    have h1 := C.hup (u + k)
    have h2 : (1 / 2 : ℝ) * C.b (u + k) ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * C.b u) :=
      mul_le_mul_of_nonneg_left ih (by norm_num)
    exact le_trans (by simpa [Nat.add_assoc] using h1) h2

private lemma volume_X_unstab_le (C : Cfg) :
    volume (X_unstab C) ≤
      𝒦              ((𝒞            (Edge C.m C.d) : ℝ) * 4 * (1 / 2 : ℝ) ^ C.g) := by
  have hedge : ∀ e : Edge C.m C.d,
      volume (badEdge C e) ≤ 𝒦              (4 * (1 / 2 : ℝ) ^ C.g) := by
    intro e
    set N := gridSize C.b (vEnd C.m C.d C.g C.r e)
    set ρ := 2 * C.b (vEnd C.m C.d C.g C.r e + C.g + 1)
    have hN1 : 1 ≤ N := gridSize_pos C.b _
    have h1 : volume (badEdge C e) ≤
        ∑ k : Fin (N + 1), volume (Icc ((k.1 : ℝ) / (N : ℝ) - ρ) ((k.1 : ℝ) / (N : ℝ))) :=
      measure_iUnion_fintype_le volume _
    have hterm : ∀ k : Fin (N + 1),
        volume (Icc ((k.1 : ℝ) / (N : ℝ) - ρ) ((k.1 : ℝ) / (N : ℝ))) = 𝒦              ρ := by
      intro k
      rw [𝓎              ]
      congr 1
      ring
    rw [𝒽                rfl fun k _ => hterm k, 𝒱               , 𝒵               ,
      𝒹               , nsmul_eq_mul, ← 𝓗                     ,
      ← 𝓦                  (by positivity)] at h1
    refine le_trans h1 (𝓀                        ?_)
    have hN_le : ((N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have h1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      push_cast; linarith
    have hgs := gridSize_lt_two_div C.hb C.hpos C.hb0 (vEnd C.m C.d C.g C.r e)
    have hbu := b_ratio_upper_pow C (vEnd C.m C.d C.g C.r e) (C.g + 1)
    have hρ_le : ρ ≤ (1 / 2 : ℝ) ^ C.g * C.b (vEnd C.m C.d C.g C.r e) := by
      have hpow : (1 / 2 : ℝ) ^ (C.g + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ C.g := by
        rw [pow_succ']
      have hadd : vEnd C.m C.d C.g C.r e + (C.g + 1) = vEnd C.m C.d C.g C.r e + C.g + 1 := by omega
      rw [hadd, hpow] at hbu
      unfold ρ
      linarith
    have hρ_nn : 0 ≤ ρ := by linarith [C.hpos (vEnd C.m C.d C.g C.r e + C.g + 1)]
    have hN_nn : 0 ≤ (N : ℝ) := by positivity
    have hbv_pos : 0 < C.b (vEnd C.m C.d C.g C.r e) := C.hpos _
    calc ((N + 1 : ℕ) : ℝ) * ρ
        ≤ (2 * (N : ℝ)) * ρ := mul_le_mul_of_nonneg_right hN_le hρ_nn
      _ ≤ (2 * (2 / C.b (vEnd C.m C.d C.g C.r e))) *
          ((1 / 2 : ℝ) ^ C.g * C.b (vEnd C.m C.d C.g C.r e)) := by
          apply mul_le_mul (by linarith) hρ_le hρ_nn (by positivity)
      _ = 4 * (1 / 2 : ℝ) ^ C.g := by
          field_simp [ne_of_gt hbv_pos]
          ring
  refine le_trans (measure_iUnion_fintype_le volume _) ?_
  refine le_trans (𝒿                 fun e _ => hedge e) ?_
  rw [𝒱               , 𝒵               , nsmul_eq_mul, ← 𝓗                     ,
    ← 𝓦                  (by positivity)]
  apply 𝓀                       
  ring_nf
  exact le_rfl

private lemma exists_good_sample (C : Cfg) {ε : ℝ} (hε : 0 < ε)
    (hq_bound : 1 / (C.q : ℝ) ≤ ε / 4)
    (hd_bound : (1 - (1 / 2 : ℝ) ^ C.m) ^ C.d ≤ ε / 16)
    (hg_bound : (𝒞            (Edge C.m C.d) : ℝ) * 4 * (1 / 2 : ℝ) ^ C.g ≤ ε / 16)
    (hr_bound : ∀ h, 1 ≤ h → h ≤ C.d →
      (1 + 3 * (C.m : ℝ) * (C.r h : ℝ) * (C.α⁻¹) ^ (2 * C.r h)) *
        (1 - 1 / (2 * (C.q : ℝ))) ^ (C.m * C.r h) ≤ ε / 16) :
    let δ := ε / (64 * (2 * (Nstar C : ℝ) + 2))
    ∃ ω : Sample C,
      (volume (B_open C ω ∩ Icc (0 : ℝ) 1)).toReal + (volume (K_bad C δ ω)).toReal ≤
        7 * ε / 16 := by
  classical
  intro δ
  have hδ_pos : 0 < δ := by
    have hN : (0 : ℝ) < (Nstar C : ℝ) := by exact_mod_cast Nstar_pos C
    positivity
  have hcardΩ_pos : (0 : ℝ) < (𝒞            (Sample C) : ℝ) := by
    exact_mod_cast 𝔣                (α := Sample C)
  have hNstar_posR : (0 : ℝ) < (Nstar C : ℝ) := by exact_mod_cast Nstar_pos C
  have hsumB : (∑ ω : Sample C, (volume (B_open C ω ∩ Icc (0 : ℝ) 1)).toReal) ≤
      (𝒞            (Sample C) : ℝ) * (ε / 4) := by
    have h1 : ∀ ω : Sample C,
        (volume (B_open C ω ∩ Icc (0 : ℝ) 1)).toReal ≤
        (∑ k : Fin (Nstar C), if cellSelected C ω k then (1 : ℝ) else 0) / (Nstar C : ℝ) := by
      intro ω
      have hle := volume_B_open_inter_Icc_le C ω
      have hnn : 0 ≤ (∑ k : Fin (Nstar C), if cellSelected C ω k then (1 : ℝ) else 0) / (Nstar C : ℝ) := by
        apply div_nonneg (𝔬                 fun _ _ => by split_ifs <;> norm_num) hNstar_posR.le
      have hfin : volume (B_open C ω ∩ Icc (0 : ℝ) 1) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt hle 𝓴                    )
      rw [← 𝓰                     hnn]
      exact 𝓶                   𝓳                     hle
    refine le_trans (𝒿                 fun ω _ => h1 ω) ?_
    rw [← 𝓬             , 𝔯              ]
    have hinner : ∀ k : Fin (Nstar C),
        (∑ ω : Sample C, if cellSelected C ω k then (1 : ℝ) else 0) =
        (𝒞            (Sample C) : ℝ) * (1 / (C.q : ℝ)) := by
      intro k
      have hite : (∑ ω : Sample C, if cellSelected C ω k then (1 : ℝ) else 0) =
          ((𝒜.filter           (fun ω : Sample C => cellSelected C ω k)).card : ℝ) := by
        rw [𝓫             , 𝓠                    , add_zero, 𝒱               , nsmul_eq_mul,
          mul_one]
      rw [hite]
      have hp := finProb_inB C (cellCenter C k)
      unfold finProb at hp
      rw [finCard_eq_card_filter] at hp
      have heq_f : 𝒜.filter           (fun ω : Sample C => cellSelected C ω k) =
          𝒜.filter           (· ∈ {ω : Sample C | inB ω (cellCenter C k)}) := by
        ext ω; rfl
      rw [heq_f, ← hp, mul_div_cancel₀ _ (ne_of_gt hcardΩ_pos)]
    rw [𝒽                rfl fun k _ => hinner k, 𝒱               , 𝒵               ,
      𝒹               , nsmul_eq_mul, mul_div_cancel_left₀ _ (ne_of_gt hNstar_posR)]
    exact mul_le_mul_of_nonneg_left hq_bound hcardΩ_pos.le
  have hsumK : (∑ ω : Sample C, (volume (K_bad C δ ω)).toReal) ≤
      (𝒞            (Sample C) : ℝ) * (3 * ε / 16) := by
    let μI : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    have hμI_univ : μI 𝓚        = 1 := by
      simp [μI, 𝓎              ]
    have hK_eq_int : ∀ ω : Sample C,
        (volume (K_bad C δ ω)).toReal =
        ∫ x, (K_bad C δ ω).indicator (1 : ℝ → ℝ) x ∂μI := by
      intro ω
      have hmeas : MeasurableSet (K_bad C δ ω) := (isCompact_K_bad C δ ω).measurableSet
      rw [integral_indicator_one hmeas]
      have hres : μI (K_bad C δ ω) = volume (K_bad C δ ω) := by
        rw [Measure.restrict_apply hmeas, Set.inter_eq_left.mpr (K_bad_subset_Icc C δ ω)]
      rw [Measure.real, hres]
    have hint_K : ∀ ω : Sample C,
        Integrable (fun x => (K_bad C δ ω).indicator (1 : ℝ → ℝ) x) μI := by
      intro ω
      have hmeas : MeasurableSet (K_bad C δ ω) := (isCompact_K_bad C δ ω).measurableSet
      exact (integrable_const (1 : ℝ)).indicator hmeas
    rw [𝒽                rfl fun ω _ => hK_eq_int ω,
      ← integral_finsetSum 𝒜           (fun ω _ => hint_K ω)]
    let gdom : ℝ → ℝ := fun x =>
      (𝒞            (Sample C) : ℝ) * (ε / 8) +
      (𝒞            (Sample C) : ℝ) * (X_unstab C).indicator (1 : ℝ → ℝ) x
    have hint_g : Integrable gdom μI := by
      have h1 : Integrable (fun _ : ℝ => (𝒞            (Sample C) : ℝ) * (ε / 8)) μI :=
        integrable_const _
      have h2 : Integrable (fun x => (X_unstab C).indicator (1 : ℝ → ℝ) x) μI :=
        (integrable_const (1 : ℝ)).indicator (measurableSet_X_unstab C)
      exact h1.add (h2.const_mul _)
    have hpw : ∀ᵐ x ∂μI,
        (∑ ω : Sample C, (K_bad C δ ω).indicator (1 : ℝ → ℝ) x) ≤ gdom x := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hxI
      have hsum_eq : (∑ ω : Sample C, (K_bad C δ ω).indicator (1 : ℝ → ℝ) x) =
          (𝒞            (Sample C) : ℝ) * finProb {ω : Sample C | x ∈ K_bad C δ ω} := by
        have h1 : ∀ ω : Sample C,
            (K_bad C δ ω).indicator (1 : ℝ → ℝ) x =
            if x ∈ K_bad C δ ω then (1 : ℝ) else 0 := by
          intro ω; simp [Set.indicator]
        rw [𝒽                rfl fun ω _ => h1 ω, 𝓫             , 𝓠                    ,
          add_zero, 𝒱               , nsmul_eq_mul, mul_one]
        unfold finProb
        rw [finCard_eq_card_filter, mul_div_cancel₀ _ (ne_of_gt hcardΩ_pos)]
        congr 2
      rw [hsum_eq]
      dsimp only [gdom]
      by_cases hxU : x ∈ X_unstab C
      · rw [Set.indicator_of_mem hxU, Pi.one_apply, mul_one]
        have hle1 := finProb_le_one {ω : Sample C | x ∈ K_bad C δ ω}
        nlinarith [hcardΩ_pos, hε]
      · rw [Set.indicator_of_notMem hxU, mul_zero, add_zero]
        have hstab : IsStable C x := isStable_of_not_mem_X_unstab C hxI hxU
        have hsub_ev : {ω : Sample C | x ∈ K_bad C δ ω} ⊆
            {ω : Sample C | ∃ t ∈ Icc (1 : ℝ) 2, ∀ n < treeSpan C.m C.g C.r C.d,
              ¬ inB ω (x + t * C.b n)} := fun ω hω => K_bad_subset_not_inB C hδ_pos ω hω
        have hpb := le_trans (finProb_mono hsub_ev)
          (finProb_bad_at_stable_center C hstab hd_bound hr_bound)
        have hpb2 : finProb {ω : Sample C | x ∈ K_bad C δ ω} ≤ ε / 8 := by linarith
        exact mul_le_mul_of_nonneg_left hpb2 hcardΩ_pos.le
    refine le_trans (integral_mono_ae (integrable_finsetSum 𝒜           fun ω _ => hint_K ω)
      hint_g hpw) ?_
    have hint1 : Integrable (fun _ : ℝ => (𝒞            (Sample C) : ℝ) * (ε / 8)) μI :=
      integrable_const _
    have hint2 : Integrable (fun x => (𝒞            (Sample C) : ℝ) *
        (X_unstab C).indicator (1 : ℝ → ℝ) x) μI :=
      ((integrable_const (1 : ℝ)).indicator (measurableSet_X_unstab C)).const_mul _
    rw [integral_add hint1 hint2, integral_const, integral_const_mul,
      integral_indicator_one (measurableSet_X_unstab C), smul_eq_mul]
    have hμ_univ_real : μI.real 𝓚        = 1 := by
      simp [Measure.real, hμI_univ]
    have hμ_unstab : μI.real (X_unstab C) ≤ ε / 16 := by
      have h1 : μI (X_unstab C) ≤ volume (X_unstab C) := Measure.restrict_le_self _
      have h2 := le_trans h1 (le_trans (volume_X_unstab_le C) (𝓀                        hg_bound))
      rw [Measure.real, ← 𝓰                     (by linarith : 0 ≤ ε / 16)]
      exact 𝓶                   𝓳                     h2
    rw [hμ_univ_real, one_mul]
    nlinarith [hcardΩ_pos]
  have htot : (∑ ω : Sample C,
      ((volume (B_open C ω ∩ Icc (0 : ℝ) 1)).toReal + (volume (K_bad C δ ω)).toReal)) ≤
      (𝒞            (Sample C) : ℝ) * (7 * ε / 16) := by
    rw [𝔰                     ]
    linarith
  by_contra hno
  push Not at hno
  have hgt : (𝒞            (Sample C) : ℝ) * (7 * ε / 16) <
      ∑ ω : Sample C,
        ((volume (B_open C ω ∩ Icc (0 : ℝ) 1)).toReal + (volume (K_bad C δ ω)).toReal) := by
    calc (𝒞            (Sample C) : ℝ) * (7 * ε / 16)
        = ∑ _ω : Sample C, (7 * ε / 16) := by
          rw [𝒱               , 𝒵               , nsmul_eq_mul]
      _ < ∑ ω : Sample C,
            ((volume (B_open C ω ∩ Icc (0 : ℝ) 1)).toReal + (volume (K_bad C δ ω)).toReal) :=
          𝔭                             𝔫                    (fun ω _ => hno ω)
  linarith

/- Parameter construction and single-scale hitting set theorem -/

private def mkRS (m g r₀ : ℕ) : ℕ → ℕ × ℕ
  | 0 => (r₀, 0)
  | h + 1 =>
    let s := (mkRS m g r₀ h).2
    let rh := max r₀ (g + s)
    (rh, m * (rh + g + s + g) + s)

private lemma treeSpan_mkRS (m g r₀ : ℕ) :
    ∀ h : ℕ, treeSpan m g (fun k => (mkRS m g r₀ k).1) h = (mkRS m g r₀ h).2 := by
  intro h
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [treeSpan, mkRS]
    rw [ih]

private lemma sq_le_two_pow : ∀ k : ℕ, 4 ≤ k → k * k ≤ 2 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk4 : k < 4
    · have hk3 : k = 3 := by omega
      subst hk3
      norm_num
    · have hih := ih (by omega)
      have h2k : 2 * k + 1 ≤ k * k := by nlinarith
      have hmul : (k + 1) * (k + 1) ≤ 2 * (k * k) := by nlinarith
      rw [pow_succ']
      omega


/- ### Section 5.5: Explicit finite-prefix tree bounds for sub-polylogarithmic superlacunary blocks -/

private lemma two_mul_sq_le_two_pow : ∀ m : ℕ, 7 ≤ m → 2 * m * m ≤ 2 ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk7 : k < 7
    · have hk6 : k = 6 := by omega
      subst hk6
      norm_num
    · have hih := ih (by omega)
      have hstep : 2 * (k + 1) * (k + 1) ≤ 2 * (2 * k * k) := by nlinarith
      rw [pow_succ']
      omega

private lemma two_mul_add_three_le_two_pow : ∀ m : ℕ, 2 * m + 3 ≤ 2 ^ (m + 2) := by
  intro m
  induction m with
  | zero => norm_num
  | succ k ih =>
    have hpow : 2 ^ (k + 1 + 2) = 2 * 2 ^ (k + 2) := by
      have : k + 1 + 2 = (k + 2) + 1 := by omega
      rw [this, pow_succ']
    omega

private lemma mkRS_snd_mono (m g r₀ : ℕ) :
    ∀ {h₁ h₂ : ℕ}, h₁ ≤ h₂ → (mkRS m g r₀ h₁).2 ≤ (mkRS m g r₀ h₂).2 := by
  intro h₁ h₂ hle
  induction h₂ with
  | zero =>
    have h0 : h₁ = 0 := by omega
    subst h0; exact le_rfl
  | succ k ih =>
    by_cases heq : h₁ = k + 1
    · subst heq; exact le_rfl
    · have hprev := ih (by omega)
      simp only [mkRS]
      omega

private lemma mkRS_snd_bound (m g r₀ : ℕ) :
    ∀ h : ℕ, (mkRS m g r₀ h).2 + (r₀ + 3 * g) ≤ (2 * m + 3) ^ h * (r₀ + 3 * g) := by
  intro h
  induction h with
  | zero => simp [mkRS]
  | succ k ih =>
    set s := (mkRS m g r₀ k).2
    set B := r₀ + 3 * g
    set rh := max r₀ (g + s)
    have hrh : rh ≤ r₀ + g + s := max_le (by omega) (by omega)
    have hs' : (mkRS m g r₀ (k + 1)).2 = m * (rh + g + s + g) + s := rfl
    have hstep1 : m * (rh + g + s + g) + s ≤ m * (B + 2 * s) + s := by
      have h1 : rh + g + s + g ≤ B + 2 * s := by omega
      have h2 := 𝒲                   m h1
      omega
    have hstep2 : (m * (B + 2 * s) + s) + B ≤ (2 * m + 3) * (s + B) := by
      have hmul : m * (B + 2 * s) + s + B = (2 * m + 1) * s + (m + 1) * B := by ring
      have hrhs : (2 * m + 3) * (s + B) = (2 * m + 3) * s + (2 * m + 3) * B := by ring
      rw [hmul, hrhs]
      have h1 : (2 * m + 1) * s ≤ (2 * m + 3) * s := 𝒰                    s (by omega)
      have h2 : (m + 1) * B ≤ (2 * m + 3) * B := 𝒰                    B (by omega)
      omega
    calc (mkRS m g r₀ (k + 1)).2 + B
        ≤ (2 * m + 3) * (s + B) := by omega
      _ ≤ (2 * m + 3) * ((2 * m + 3) ^ k * B) := 𝒲                   _ ih
      _ = (2 * m + 3) ^ (k + 1) * B := by rw [pow_succ', mul_assoc]

private lemma card_edge_le_two_pow (m d : ℕ) :
    𝒞            (Edge m d) ≤ 2 ^ ((m + 2) * (d + 1)) := by
  have hcard : 𝒞            (Edge m d) = (∑ k : Fin d, (m + 1) ^ k.1) * m := by
    simp [Edge, InternalNode, 𝓑                , 𝔢                 , 𝒹               ]
  rw [hcard]
  have hsum : (∑ k : Fin d, (m + 1) ^ k.1) ≤ d * (m + 1) ^ d := by
    calc (∑ k : Fin d, (m + 1) ^ k.1)
        ≤ ∑ _k : Fin d, (m + 1) ^ d :=
          𝒿                 fun k _ => 𝓇                    (by omega) (le_of_lt k.2)
      _ = d * (m + 1) ^ d := by simp
  have hd_le : d ≤ 2 ^ d := le_of_lt 𝒻                  
  have hm_le : m ≤ 2 ^ m := le_of_lt 𝒻                  
  have hm1_le : m + 1 ≤ 2 ^ (m + 1) := le_of_lt 𝒻                  
  have hpow : (m + 1) ^ d ≤ 2 ^ ((m + 1) * d) := by
    rw [pow_mul]
    exact 𝔀                   hm1_le d
  have hprod : d * (m + 1) ^ d * m ≤ 2 ^ d * 2 ^ ((m + 1) * d) * 2 ^ m :=
    𝓌              (𝓌              hd_le hpow) hm_le
  have hexp : 2 ^ d * 2 ^ ((m + 1) * d) * 2 ^ m = 2 ^ (d + (m + 1) * d + m) := by
    rw [← pow_add, ← pow_add]
  have hle_exp : d + (m + 1) * d + m ≤ (m + 2) * (d + 1) := by
    have : (m + 2) * (d + 1) = d + (m + 1) * d + (m + 2) := by ring
    omega
  calc (∑ k : Fin d, (m + 1) ^ k.1) * m
      ≤ d * (m + 1) ^ d * m := 𝒰                    m hsum
    _ ≤ 2 ^ (d + (m + 1) * d + m) := by rw [← hexp]; exact hprod
    _ ≤ 2 ^ ((m + 2) * (d + 1)) := 𝓇                    (by norm_num) hle_exp

private lemma one_sub_inv_two_pow_le_exp (m : ℕ) :
    ((1 : ℝ) - (1 / 2 : ℝ) ^ m) ^ (2 ^ m) ≤ 𝒬        (-1) := by
  have h1 : (1 : ℝ) - (1 / 2 : ℝ) ^ m ≤ 𝒬        (-((1 / 2 : ℝ) ^ m)) := by
    have := 𝓧                   (-((1 / 2 : ℝ) ^ m))
    linarith
  have hnn : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ m := by
    have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  calc ((1 : ℝ) - (1 / 2 : ℝ) ^ m) ^ (2 ^ m)
      ≤ (𝒬        (-((1 / 2 : ℝ) ^ m))) ^ (2 ^ m) := pow_le_pow_left₀ hnn h1 _
    _ = 𝒬        (((2 ^ m : ℕ) : ℝ) * (-((1 / 2 : ℝ) ^ m))) := (𝓘                _ _).symm
    _ = 𝒬        (-1) := by
        congr 1
        push_cast
        rw [one_div_pow]
        have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp [hpos]

private lemma vStar_le_N_tree (m d g r₀ : ℕ) (e : Edge m d) :
    let r : ℕ → ℕ := fun h => (mkRS m g r₀ h).1
    vStar m d g r e ≤ 2 * (2 * m + 3) ^ d * (r₀ + 3 * g) := by
  intro r
  have hk : e.1.1.1 < d := e.1.1.2
  have hvStar_le : vStar m d g r e ≤
      startPath m d g r e.1.1.1 e.1.2 + treeSpan m g r (d - e.1.1.1) + r (d - e.1.1.1) := by
    have hd_eq : d - e.1.1.1 = (d - e.1.1.1 - 1) + 1 := by omega
    set h := d - e.1.1.1 - 1
    set blk := r (h + 1) + g + treeSpan m g r h + g
    have h1 : (e.2.1 + 1) * blk ≤ m * blk := 𝒰                    blk e.2.2
    have h2 : e.2.1 * blk + r (h + 1) ≤ (e.2.1 + 1) * blk := by
      rw [𝓥          , one_mul]; omega
    have hu : uStart m d g r e = startPath m d g r e.1.1.1 e.1.2 + e.2.1 * blk := by
      unfold uStart; dsimp only [blk, h]; rw [hd_eq, 𝔃                 ]
    have hts : treeSpan m g r (d - e.1.1.1) = m * blk + treeSpan m g r h := by
      rw [hd_eq, treeSpan]
    unfold vStar
    rw [hu, hts, hd_eq]
    change startPath m d g r e.1.1.1 e.1.2 + e.2.1 * blk + 2 * r (h + 1) - 1 ≤
      startPath m d g r e.1.1.1 e.1.2 + (m * blk + treeSpan m g r h) + r (h + 1)
    omega
  have hpref := (startPath_prefix_bounds m d g r (le_of_lt hk) (𝓍           e.1.1.1) e.1.2).2
  simp only [startPath, 𝔘           , zero_add] at hpref
  have hr_le : r (d - e.1.1.1) ≤ r₀ + g + (mkRS m g r₀ d).2 := by
    obtain ⟨h', hh'⟩ := 𝓅                             (by omega : d - e.1.1.1 ≠ 0)
    have hle : h' ≤ d := by omega
    have hmnd := mkRS_snd_mono m g r₀ hle
    have hreq : r (d - e.1.1.1) = max r₀ (g + (mkRS m g r₀ h').2) := by
      dsimp only [r]; rw [hh']; rfl
    rw [hreq]
    exact max_le (by omega) (by omega)
  have hts_eq : treeSpan m g r d = (mkRS m g r₀ d).2 := treeSpan_mkRS m g r₀ d
  have hbnd := mkRS_snd_bound m g r₀ d
  have htot : vStar m d g r e ≤ 2 * ((mkRS m g r₀ d).2 + (r₀ + 3 * g)) := by
    omega
  calc vStar m d g r e
      ≤ 2 * ((mkRS m g r₀ d).2 + (r₀ + 3 * g)) := htot
    _ ≤ 2 * ((2 * m + 3) ^ d * (r₀ + 3 * g)) := 𝒲                   2 hbnd
    _ = 2 * (2 * m + 3) ^ d * (r₀ + 3 * g) := by ring

private lemma build_cfg_of_params {b : ℕ → ℝ} (hb : StrictAnti b) (hpos : ∀ n, 0 < b n)
    (hup : ∀ n, b (n + 1) ≤ (1 / 2) * b n)
    {s₀ ε α η : ℝ} (hs₀ : 0 < s₀) (hε : 0 < ε) (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    {m d g r₀ q R k₀ N : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) (hq : 1 ≤ q)
    (hr0_ge4 : 4 ≤ r₀) (hr0_geR : R ≤ r₀)
    (hr0_ge : 16 * (1 + 3 * (m : ℝ)) / ε ≤ (r₀ : ℝ))
    (hb_k0 : 2 * (s₀ * b k₀) < 1 / 2)
    (hN_tree : 2 * (2 * m + 3) ^ d * (r₀ + 3 * g) ≤ N)
    (hα_eq : (𝒳        (N : ℝ)) ^ η = α⁻¹)
    (hN_win : ∀ u v : ℕ, k₀ ≤ u → u + R ≤ v → v ≤ k₀ + N →
      b u / b v ≤ ((𝒳        (N : ℝ)) ^ η) ^ (v - u))
    (hm_bound : (1 - 1 / (2 * (q : ℝ))) ^ m ≤ α ^ 2 / 2)
    (hq_bound : 1 / (q : ℝ) ≤ ε / 4)
    (hd_bound : (1 - (1 / 2 : ℝ) ^ m) ^ d ≤ ε / 16)
    (hg_bound : (𝒞            (Edge m d) : ℝ) * 4 * (1 / 2 : ℝ) ^ g ≤ ε / 16) :
    ∃ C : Cfg, C.b = (fun n => s₀ * b (n + k₀)) ∧
      1 / (C.q : ℝ) ≤ ε / 4 ∧
      (1 - (1 / 2 : ℝ) ^ C.m) ^ C.d ≤ ε / 16 ∧
      (𝒞            (Edge C.m C.d) : ℝ) * 4 * (1 / 2 : ℝ) ^ C.g ≤ ε / 16 ∧
      (∀ h, 1 ≤ h → h ≤ C.d →
        (1 + 3 * (C.m : ℝ) * (C.r h : ℝ) * (C.α⁻¹) ^ (2 * C.r h)) *
          (1 - 1 / (2 * (C.q : ℝ))) ^ (C.m * C.r h) ≤ ε / 16) := by
  let r : ℕ → ℕ := fun h => (mkRS m g r₀ h).1
  have hr_spec : ∀ h, 1 ≤ h → 1 ≤ r h ∧ g + treeSpan m g r (h - 1) ≤ r h := by
    intro h hh
    obtain ⟨h', rfl⟩ := 𝓅                             (by omega : h ≠ 0)
    have hts := treeSpan_mkRS m g r₀ h'
    dsimp only [r, mkRS] at hts ⊢
    rw [Nat.succ_sub_one, hts]
    exact ⟨le_trans (by omega : 1 ≤ r₀) (le_max_left _ _), le_max_right _ _⟩
  have hr_ge_r0 : ∀ h, 1 ≤ h → r₀ ≤ r h := by
    intro h hh
    obtain ⟨h', rfl⟩ := 𝓅                             (by omega : h ≠ 0)
    exact le_max_left _ _
  let b' : ℕ → ℝ := fun n => s₀ * b (n + k₀)
  have hb' : StrictAnti b' := fun i j hij =>
    mul_lt_mul_of_pos_left (hb (by omega)) hs₀
  have hb'_pos : ∀ n, 0 < b' n := fun n => mul_pos hs₀ (hpos (n + k₀))
  have hb'0 : 2 * b' 0 < 1 / 2 := by
    dsimp only [b']; rw [zero_add]; exact hb_k0
  have hb'_up : ∀ n, b' (n + 1) ≤ (1 / 2) * b' n := by
    intro n
    dsimp only [b']
    have h1 := hup (n + k₀)
    have heq : n + 1 + k₀ = n + k₀ + 1 := by omega
    rw [heq]
    have hmul := mul_le_mul_of_nonneg_left h1 hs₀.le
    linarith only [hmul]
  have hwin : ∀ e : Edge m d,
      b' (uStart m d g r e) / b' (vStar m d g r e) ≤ (α⁻¹) ^ (2 * r (d - e.1.1.1)) := by
    intro e
    have hh1 : 1 ≤ d - e.1.1.1 := by have := e.1.1.2; omega
    have hrh_ge : r₀ ≤ r (d - e.1.1.1) := hr_ge_r0 (d - e.1.1.1) hh1
    have hv_def : vStar m d g r e = uStart m d g r e + 2 * r (d - e.1.1.1) - 1 := rfl
    have hv_le_N : vStar m d g r e ≤ N := le_trans (vStar_le_N_tree m d g r₀ e) hN_tree
    have huv_R : (k₀ + uStart m d g r e) + R ≤ k₀ + vStar m d g r e := by omega
    have hv_le_kN : k₀ + vStar m d g r e ≤ k₀ + N := Nat.add_le_add_left hv_le_N k₀
    have hrat_eq : b' (uStart m d g r e) / b' (vStar m d g r e) =
        b (k₀ + uStart m d g r e) / b (k₀ + vStar m d g r e) := by
      dsimp only [b']
      rw [𝔚            (uStart m d g r e) k₀, 𝔚            (vStar m d g r e) k₀,
        mul_div_mul_left _ _ (ne_of_gt hs₀)]
    rw [hrat_eq]
    have hbound := hN_win (k₀ + uStart m d g r e) (k₀ + vStar m d g r e)
      (Nat.le_add_right k₀ _) huv_R hv_le_kN
    have hdiff : (k₀ + vStar m d g r e) - (k₀ + uStart m d g r e) ≤ 2 * r (d - e.1.1.1) := by omega
    rw [hα_eq] at hbound
    exact le_trans hbound (pow_le_pow_right₀ ((one_le_inv₀ hα_pos).mpr hα_le1) hdiff)
  let C : Cfg :=
    { b := b', hb := hb', hpos := hb'_pos, hb0 := hb'0, hup := hb'_up,
      α := α, hα_pos := hα_pos, hα_le1 := hα_le1,
      m := m, hm := hm, d := d, hd := hd, g := g, q := q, hq := hq,
      r := r, hr := hr_spec, hwin := hwin }
  refine ⟨C, rfl, hq_bound, hd_bound, hg_bound, fun h hh _ => ?_⟩
  set k := C.r h
  have hk_ge_r0 : r₀ ≤ k := hr_ge_r0 h hh
  have hk4 : 4 ≤ k := le_trans hr0_ge4 hk_ge_r0
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsq : (k : ℝ) * (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast sq_le_two_pow k hk4
  have hk_pow : (k : ℝ) * (1 / 2 : ℝ) ^ k ≤ 1 / (k : ℝ) := by
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) hk_pos]
    linarith
  have h1_pow : (1 / 2 : ℝ) ^ k ≤ 1 / (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have : (1 / 2 : ℝ) ^ k ≤ (k : ℝ) * (1 / 2 : ℝ) ^ k := by
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
    exact le_trans this hk_pow
  have hbase : (1 - 1 / (2 * (q : ℝ))) ^ (m * k) ≤ (α ^ 2 / 2) ^ k := by
    rw [pow_mul]
    have hnn : 0 ≤ 1 - 1 / (2 * (q : ℝ)) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have : 1 / (2 * (q : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    exact pow_le_pow_left₀ (pow_nonneg hnn m) hm_bound k
  have hα2_le : α ^ 2 / 2 ≤ 1 / 2 := by nlinarith only [hα_pos, hα_le1]
  have hα2_pow : (α ^ 2 / 2) ^ k ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) hα2_le k
  have hcancel : (α⁻¹) ^ (2 * k) * (α ^ 2 / 2) ^ k = (1 / 2 : ℝ) ^ k := by
    rw [pow_mul, ← mul_pow]
    congr 1
    field_simp [ne_of_gt hα_pos]
  have hleft_nn : 0 ≤ 1 + 3 * (m : ℝ) * (k : ℝ) * (α⁻¹) ^ (2 * k) := by positivity
  have hstep1 : (1 + 3 * (m : ℝ) * (k : ℝ) * (α⁻¹) ^ (2 * k)) *
      (1 - 1 / (2 * (q : ℝ))) ^ (m * k) ≤
      (1 + 3 * (m : ℝ) * (k : ℝ) * (α⁻¹) ^ (2 * k)) * (α ^ 2 / 2) ^ k :=
    mul_le_mul_of_nonneg_left hbase hleft_nn
  have hstep2 : (1 + 3 * (m : ℝ) * (k : ℝ) * (α⁻¹) ^ (2 * k)) * (α ^ 2 / 2) ^ k =
      (α ^ 2 / 2) ^ k + 3 * (m : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ k) := by
    calc (1 + 3 * (m : ℝ) * (k : ℝ) * (α⁻¹) ^ (2 * k)) * (α ^ 2 / 2) ^ k
        = (α ^ 2 / 2) ^ k + 3 * (m : ℝ) * (k : ℝ) * ((α⁻¹) ^ (2 * k) * (α ^ 2 / 2) ^ k) := by ring
      _ = (α ^ 2 / 2) ^ k + 3 * (m : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ k) := by rw [hcancel]; ring
  have hstep3 : (α ^ 2 / 2) ^ k + 3 * (m : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ k) ≤
      (1 + 3 * (m : ℝ)) / (k : ℝ) := by
    have h1 : (α ^ 2 / 2) ^ k ≤ 1 / (k : ℝ) := le_trans hα2_pow h1_pow
    have h2 : 3 * (m : ℝ) * ((k : ℝ) * (1 / 2 : ℝ) ^ k) ≤ 3 * (m : ℝ) * (1 / (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hk_pow (by positivity)
    have h3 : 1 / (k : ℝ) + 3 * (m : ℝ) * (1 / (k : ℝ)) = (1 + 3 * (m : ℝ)) / (k : ℝ) := by ring
    linarith
  have hstep4 : (1 + 3 * (m : ℝ)) / (k : ℝ) ≤ ε / 16 := by
    have hk_ge : 16 * (1 + 3 * (m : ℝ)) / ε ≤ (k : ℝ) :=
      le_trans hr0_ge (𝓖.mpr           hk_ge_r0)
    rw [div_le_iff₀ hk_pos]
    have h1 := (div_le_iff₀ hε).mp hk_ge
    linarith
  exact le_trans hstep1 (by rw [hstep2]; exact le_trans hstep3 hstep4)

private lemma exists_cfg_superlacunary {b : ℕ → ℝ} (hb : StrictAnti b) (hpos : ∀ n, 0 < b n)
    (hlim : Tendsto b atTop (𝓝 0)) (hup : ∀ n, b (n + 1) ≤ (1 / 2) * b n)
    (hblock : ∀ η : ℝ, 0 < η → ∀ K₀ : ℕ, ∃ R : ℕ, 1 ≤ R ∧ ∀ N₀ : ℕ, 16 ≤ N₀ →
      ∃ k₀ : ℕ, K₀ ≤ k₀ ∧ ∃ N : ℕ, N₀ ≤ N ∧
        ∀ u v : ℕ, k₀ ≤ u → u + R ≤ v → v ≤ k₀ + N →
          b u / b v ≤ ((𝒳        (N : ℝ)) ^ η) ^ (v - u))
    {s₀ ε : ℝ} (hs₀ : 0 < s₀) (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∃ C : Cfg, C.b = (fun n => s₀ * b (n + k₀)) ∧
      1 / (C.q : ℝ) ≤ ε / 4 ∧
      (1 - (1 / 2 : ℝ) ^ C.m) ^ C.d ≤ ε / 16 ∧
      (𝒞            (Edge C.m C.d) : ℝ) * 4 * (1 / 2 : ℝ) ^ C.g ≤ ε / 16 ∧
      (∀ h, 1 ≤ h → h ≤ C.d →
        (1 + 3 * (C.m : ℝ) * (C.r h : ℝ) * (C.α⁻¹) ^ (2 * C.r h)) *
          (1 - 1 / (2 * (C.q : ℝ))) ^ (C.m * C.r h) ≤ ε / 16) := by
  set q : ℕ := max 1 (𝓭        (4 / ε))
  have hq : 1 ≤ q := le_max_left _ _
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_bound : 1 / (q : ℝ) ≤ ε / 4 := by
    have hceil : 4 / ε ≤ (q : ℝ) := le_trans (𝓼           _) (𝓖.mpr           (le_max_right _ _))
    rw [div_le_iff₀ hq_pos]
    have h1 := (div_le_iff₀ hε).mp hceil
    linarith
  have hev_s : ∀ᶠ n in atTop, b n < 1 / (4 * s₀) :=
    hlim.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨K_scale, hK_scale⟩ := hev_s.exists
  set η : ℝ := 1 / (32 * (q : ℝ))
  have hη : 0 < η := by positivity
  obtain ⟨R, hR1, hRspec⟩ := hblock η hη K_scale
  set D₀ : ℕ := max 1 (𝓭        (𝒳        (16 / ε)) + 1)
  have hD0_ge1 : 1 ≤ D₀ := le_max_left _ _
  obtain ⟨G₀, hG0⟩ := exists_two_pow_ge (64 / ε)
  set R₀ : ℕ := max 4 (max R (𝓭        (64 / ε) + 1))
  have hR0_ge4 : 4 ≤ R₀ := le_max_left _ _
  have hR0_geR : R ≤ R₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR0_ge_eps : 64 / ε ≤ (R₀ : ℝ) := by
    have h1 : 𝓭        (64 / ε) ≤ R₀ :=
      le_trans (𝔞           _) (le_trans (le_max_right _ _) (le_max_right _ _))
    exact le_trans (𝓼           _) (𝓖.mpr           h1)
  let d_of : ℕ → ℕ := fun m => D₀ * 2 ^ m
  let g_of : ℕ → ℕ := fun m => (m + 2) * (d_of m + 1) + G₀
  let r0_of : ℕ → ℕ := fun m => R₀ * (m + 1)
  let C₀ : ℕ := 2 * (R₀ + 3 * G₀ + 6 * D₀ + 6)
  set m₁ : ℕ := max 7 (D₀ + C₀)
  set m₀ : ℕ := max 4 (max (3 * q) m₁)
  set N₀ : ℕ := max 16 (2 ^ (2 ^ (2 * m₀)))
  obtain ⟨k₀, hk₀_ge, N, hN_ge, hN_win⟩ := hRspec N₀ (le_max_left _ _)
  have hN_ge16 : 16 ≤ N := le_trans (le_max_left _ _) hN_ge
  have hN_ge_m0 : 2 ^ (2 ^ (2 * m₀)) ≤ N := le_trans (le_max_right _ _) hN_ge
  have hex_gt : ∃ m : ℕ, N < 2 ^ (2 ^ (2 * m)) := by
    refine ⟨N + 1, ?_⟩
    have h1 : N < 2 ^ N := 𝒻                  
    have h2 : N < 2 ^ (2 * (N + 1)) := lt_trans h1 (Nat.pow_lt_pow_right (by norm_num) (by omega))
    exact lt_trans h2 𝒻                  
  classical
  set m_hi := 𝓋        hex_gt
  have hm_hi_gt : N < 2 ^ (2 ^ (2 * m_hi)) := 𝒾             hex_gt
  have hm0_lt : m₀ < m_hi := by
    by_contra hle
    have hm_le : m_hi ≤ m₀ := by omega
    have hpow1 : 2 ^ (2 * m_hi) ≤ 2 ^ (2 * m₀) :=
      𝓇                    (by norm_num) (by omega)
    have hpow2 : 2 ^ (2 ^ (2 * m_hi)) ≤ 2 ^ (2 ^ (2 * m₀)) :=
      𝓇                    (by norm_num) hpow1
    omega
  set m : ℕ := m_hi - 1
  have hm_ge_m0 : m₀ ≤ m := by omega
  have hm_ge4 : 4 ≤ m := le_trans (le_max_left _ _) hm_ge_m0
  have hm_ge3q : 3 * q ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_ge_m0
  have hm_ge_m1 : m₁ ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm_ge_m0
  have hm_succ : m + 1 = m_hi := by omega
  have hN_lo : 2 ^ (2 ^ (2 * m)) ≤ N := by
    have hnot := 𝓢            hex_gt (show m < m_hi by omega)
    omega
  have hN_hi : N < 2 ^ (2 ^ (2 * m + 2)) := by
    have heq : 2 * m + 2 = 2 * m_hi := by omega
    rw [heq]
    exact hm_hi_gt
  have hN_tree_le : 2 * (2 * m + 3) ^ (d_of m) * (r0_of m + 3 * g_of m) ≤ 2 ^ (2 ^ (2 * m)) := by
    have hpow_base : (2 * m + 3) ^ (d_of m) ≤ 2 ^ ((m + 2) * D₀ * 2 ^ m) := by
      have h1 : (2 * m + 3) ^ (d_of m) ≤ (2 ^ (m + 2)) ^ (D₀ * 2 ^ m) :=
        𝔀                   (two_mul_add_three_le_two_pow m) (d_of m)
      rw [← pow_mul] at h1
      have heq : (m + 2) * (D₀ * 2 ^ m) = (m + 2) * D₀ * 2 ^ m := by ring
      rw [heq] at h1
      exact h1
    have hlin : 2 * (r0_of m + 3 * g_of m) ≤ C₀ * (m + 2) * 2 ^ m := by
      have h2m : 1 ≤ 2 ^ m := 𝔒              m 2 (by norm_num)
      have hm1_le : m + 1 ≤ m + 2 := by omega
      have hdm1 : d_of m + 1 ≤ 2 * D₀ * 2 ^ m := by
        dsimp only [d_of]
        have hpos_d : 1 ≤ D₀ * 2 ^ m := 𝓻           hD0_ge1 h2m
        have h2eq : 2 * D₀ * 2 ^ m = D₀ * 2 ^ m + D₀ * 2 ^ m := by ring
        omega
      have hterm1 : R₀ * (m + 1) ≤ R₀ * (m + 2) * 2 ^ m := by
        calc R₀ * (m + 1) ≤ R₀ * (m + 2) := 𝒲                   R₀ hm1_le
          _ = R₀ * (m + 2) * 1 := (mul_one _).symm
          _ ≤ R₀ * (m + 2) * 2 ^ m := 𝒲                   _ h2m
      have hterm2 : 3 * ((m + 2) * (d_of m + 1)) ≤ 6 * D₀ * (m + 2) * 2 ^ m := by
        calc 3 * ((m + 2) * (d_of m + 1))
            ≤ 3 * ((m + 2) * (2 * D₀ * 2 ^ m)) :=
              𝒲                   3 (𝒲                   (m + 2) hdm1)
          _ = 6 * D₀ * (m + 2) * 2 ^ m := by ring
      have hterm3 : 3 * G₀ ≤ 3 * G₀ * (m + 2) * 2 ^ m := by
        have hmul : 1 ≤ (m + 2) * 2 ^ m := 𝓻           (by omega) h2m
        calc 3 * G₀ = 3 * G₀ * 1 := (mul_one _).symm
          _ ≤ 3 * G₀ * ((m + 2) * 2 ^ m) := 𝒲                   _ hmul
          _ = 3 * G₀ * (m + 2) * 2 ^ m := by ring
      have hsum : r0_of m + 3 * g_of m ≤ (R₀ + 3 * G₀ + 6 * D₀ + 6) * (m + 2) * 2 ^ m := by
        dsimp only [r0_of, g_of]
        have hrhs : (R₀ + 3 * G₀ + 6 * D₀ + 6) * (m + 2) * 2 ^ m =
            R₀ * (m + 2) * 2 ^ m + 3 * G₀ * (m + 2) * 2 ^ m +
            6 * D₀ * (m + 2) * 2 ^ m + 6 * (m + 2) * 2 ^ m := by ring
        rw [hrhs]
        omega
      dsimp only [C₀]
      calc 2 * (r0_of m + 3 * g_of m)
          ≤ 2 * ((R₀ + 3 * G₀ + 6 * D₀ + 6) * (m + 2) * 2 ^ m) := 𝒲                   2 hsum
        _ = 2 * (R₀ + 3 * G₀ + 6 * D₀ + 6) * (m + 2) * 2 ^ m := by ring
    have hlin_pow : 2 * (r0_of m + 3 * g_of m) ≤ 2 ^ (C₀ * (m + 2) * 2 ^ m) :=
      le_trans hlin (le_of_lt 𝒻                  )
    have hprod_le : 2 * (2 * m + 3) ^ (d_of m) * (r0_of m + 3 * g_of m) ≤
        2 ^ ((D₀ + C₀) * (m + 2) * 2 ^ m) := by
      have hre : 2 * (2 * m + 3) ^ (d_of m) * (r0_of m + 3 * g_of m) =
          (2 * m + 3) ^ (d_of m) * (2 * (r0_of m + 3 * g_of m)) := by ring
      rw [hre]
      have h1 := 𝓌              hpow_base hlin_pow
      rw [← pow_add] at h1
      have heq : (m + 2) * D₀ * 2 ^ m + C₀ * (m + 2) * 2 ^ m = (D₀ + C₀) * (m + 2) * 2 ^ m := by ring
      rw [heq] at h1
      exact h1
    have h7 : 7 ≤ m := le_trans (le_max_left _ _) hm_ge_m1
    have hDC : D₀ + C₀ ≤ m := le_trans (le_max_right _ _) hm_ge_m1
    have hexp_le : (D₀ + C₀) * (m + 2) * 2 ^ m ≤ 2 ^ (2 * m) := by
      have h1 : (D₀ + C₀) * (m + 2) ≤ 2 * m * m := by
        have hm2 : m + 2 ≤ 2 * m := by omega
        calc (D₀ + C₀) * (m + 2) ≤ m * (2 * m) := 𝓌              hDC hm2
          _ = 2 * m * m := by ring
      have h2 : (D₀ + C₀) * (m + 2) ≤ 2 ^ m := le_trans h1 (two_mul_sq_le_two_pow m h7)
      have h3 : 2 ^ m * 2 ^ m = 2 ^ (2 * m) := by rw [← pow_add, two_mul]
      rw [← h3]
      exact 𝒰                    (2 ^ m) h2
    exact le_trans hprod_le (𝓇                    (by norm_num) hexp_le)
  set d := d_of m
  set g := g_of m
  set r₀ := r0_of m
  have hm : 1 ≤ m := by omega
  have hd : 1 ≤ d := 𝓻           hD0_ge1 (𝔒              m 2 (by norm_num))
  have hr0_ge4 : 4 ≤ r₀ := by
    dsimp only [r₀, r0_of]
    have : 4 * 1 ≤ R₀ * (m + 1) := 𝓌              hR0_ge4 (by omega)
    omega
  have hr0_geR : R ≤ r₀ := by
    dsimp only [r₀, r0_of]
    have : R * 1 ≤ R₀ * (m + 1) := 𝓌              hR0_geR (by omega)
    omega
  have hr0_ge : 16 * (1 + 3 * (m : ℝ)) / ε ≤ (r₀ : ℝ) := by
    have h1 : 1 + 3 * (m : ℝ) ≤ 4 * ((m : ℝ) + 1) := by linarith
    have h2 : 16 * (1 + 3 * (m : ℝ)) / ε ≤ (64 / ε) * ((m : ℝ) + 1) := by
      rw [div_le_iff₀ hε]
      have h3 : (64 / ε) * ((m : ℝ) + 1) * ε = 64 * ((m : ℝ) + 1) := by
        field_simp [ne_of_gt hε]
      rw [h3]
      linarith
    have h3 : (64 / ε) * ((m : ℝ) + 1) ≤ (R₀ : ℝ) * ((m : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hR0_ge_eps (by positivity)
    have h4 : (r₀ : ℝ) = (R₀ : ℝ) * ((m : ℝ) + 1) := by
      dsimp only [r₀, r0_of]; push_cast; ring
    linarith
  -- Bound log N and define α
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN_gt1 : (1 : ℝ) < 𝒳        (N : ℝ) := by
    have hexp1 : 𝒬        1 < (N : ℝ) := by
      have h1 := 𝕛                 
      have h2 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge16
      linarith
    have hlog := 𝔎               (𝔔            1) hexp1
    rwa [𝕚           ] at hlog
  have hlogN_pos : 0 < 𝒳        (N : ℝ) := by linarith
  have hlogN_lt : 𝒳        (N : ℝ) < (2 : ℝ) ^ (2 * m + 2) := by
    have hN_ltR : (N : ℝ) < (2 : ℝ) ^ (2 ^ (2 * m + 2)) := by
      exact_mod_cast hN_hi
    have hlog := 𝔎               hN_pos hN_ltR
    rw [𝔓           ] at hlog
    have hlog2 : 𝒳        2 < 1 := by linarith [𝓿                 ]
    have hpow_pos : (0 : ℝ) < ((2 ^ (2 * m + 2) : ℕ) : ℝ) := by positivity
    have hmul : ((2 ^ (2 * m + 2) : ℕ) : ℝ) * 𝒳        2 < ((2 ^ (2 * m + 2) : ℕ) : ℝ) * 1 :=
      mul_lt_mul_of_pos_left hlog2 hpow_pos
    have hcast : ((2 ^ (2 * m + 2) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * m + 2) := by push_cast; rfl
    linarith
  set α : ℝ := ((𝒳        (N : ℝ)) ^ η)⁻¹
  have hrpow_gt1 : (1 : ℝ) < (𝒳        (N : ℝ)) ^ η := 𝕙                hlogN_gt1 hη
  have hα_pos : 0 < α := inv_pos.mpr (by linarith)
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]
    rw [inv_le_one₀ (by linarith)]
    exact le_of_lt hrpow_gt1
  have hm_bound : (1 - 1 / (2 * (q : ℝ))) ^ m ≤ α ^ 2 / 2 := by
    have h1 : (1 - 1 / (2 * (q : ℝ))) ^ m ≤ 𝒬        (-(m : ℝ) / (2 * (q : ℝ))) := by
      have hbase : 1 - 1 / (2 * (q : ℝ)) ≤ 𝒬        (-(1 / (2 * (q : ℝ)))) := by
        have := 𝓧                   (-(1 / (2 * (q : ℝ))))
        linarith
      have hnn : 0 ≤ 1 - 1 / (2 * (q : ℝ)) := by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        have : 1 / (2 * (q : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      calc (1 - 1 / (2 * (q : ℝ))) ^ m
          ≤ (𝒬        (-(1 / (2 * (q : ℝ))))) ^ m := pow_le_pow_left₀ hnn hbase m
        _ = 𝒬        ((m : ℝ) * (-(1 / (2 * (q : ℝ))))) := (𝓘                _ m).symm
        _ = 𝒬        (-(m : ℝ) / (2 * (q : ℝ))) := by congr 1; ring
    have hαinv_lt : α⁻¹ < 𝒬        ((2 * (m : ℝ) + 2) * η) := by
      have heq : α⁻¹ = (𝒳        (N : ℝ)) ^ η := inv_inv _
      rw [heq]
      have hr1 : (𝒳        (N : ℝ)) ^ η < ((2 : ℝ) ^ (2 * m + 2)) ^ η :=
        𝕗                 hlogN_pos.le hlogN_lt hη
      have hr2 : ((2 : ℝ) ^ (2 * m + 2)) ^ η = 𝒬        (((2 * m + 2 : ℕ) : ℝ) * 𝒳        2 * η) := by
        rw [𝕘                    (by positivity), 𝔓           ]
      have hlog2 : 𝒳        2 < 1 := by linarith [𝓿                 ]
      have hmul : ((2 * m + 2 : ℕ) : ℝ) * 𝒳        2 * η < (2 * (m : ℝ) + 2) * η := by
        have hcast : ((2 * m + 2 : ℕ) : ℝ) = 2 * (m : ℝ) + 2 := by push_cast; ring
        rw [hcast]
        have hpos1 : 0 < (2 * (m : ℝ) + 2) * η := by positivity
        nlinarith
      exact lt_trans hr1 (by rw [hr2]; exact 𝕜.mpr               hmul)
    have hsq_le : 2 * (α⁻¹) ^ 2 ≤ 𝒬        ((m : ℝ) / (2 * (q : ℝ))) := by
      have hαinv_nn : 0 ≤ α⁻¹ := inv_nonneg.mpr hα_pos.le
      have hsq : (α⁻¹) ^ 2 ≤ (𝒬        ((2 * (m : ℝ) + 2) * η)) ^ 2 :=
        pow_le_pow_left₀ hαinv_nn hαinv_lt.le 2
      have h2_le : (2 : ℝ) ≤ 𝒬        1 := by
        have := 𝓧                   (1 : ℝ)
        linarith
      have hexp_sq : (𝒬        ((2 * (m : ℝ) + 2) * η)) ^ 2 =
          𝒬        ((4 * (m : ℝ) + 4) * η) := by
        rw [← 𝓘               ]; congr 1; push_cast; ring
      have hcomb : 2 * (α⁻¹) ^ 2 ≤ 𝒬        (1 + (4 * (m : ℝ) + 4) * η) := by
        calc 2 * (α⁻¹) ^ 2
            ≤ 𝒬        1 * 𝒬        ((4 * (m : ℝ) + 4) * η) := by
              rw [← hexp_sq]
              exact mul_le_mul h2_le hsq (sq_nonneg _) (𝔔            1).le
          _ = 𝒬        (1 + (4 * (m : ℝ) + 4) * η) := (𝕞            _ _).symm
      refine le_trans hcomb (𝔏.mpr               ?_)
      have hm4R : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
      have hm3qR : 3 * (q : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge3q
      have h4m : 4 * (m : ℝ) + 4 ≤ 5 * (m : ℝ) := by linarith
      have h1_le : (1 : ℝ) ≤ (m : ℝ) / (3 * (q : ℝ)) := by
        rw [one_le_div (by positivity)]; exact hm3qR
      have hterm2 : (4 * (m : ℝ) + 4) * η ≤ 5 * (m : ℝ) / (32 * (q : ℝ)) := by
        dsimp only [η]
        rw [mul_one_div, div_le_div_iff_of_pos_right (by positivity)]
        exact h4m
      have hfrac : (m : ℝ) / (3 * (q : ℝ)) + 5 * (m : ℝ) / (32 * (q : ℝ)) ≤
          (m : ℝ) / (2 * (q : ℝ)) := by
        have heq : (m : ℝ) / (3 * (q : ℝ)) + 5 * (m : ℝ) / (32 * (q : ℝ)) =
            47 * (m : ℝ) / (96 * (q : ℝ)) := by field_simp [ne_of_gt hq_pos]; ring
        have heq2 : (m : ℝ) / (2 * (q : ℝ)) = 48 * (m : ℝ) / (96 * (q : ℝ)) := by
          field_simp [ne_of_gt hq_pos]; ring
        rw [heq, heq2, div_le_div_iff_of_pos_right (by positivity)]
        nlinarith
      linarith
    have hinv_le : 𝒬        (-(m : ℝ) / (2 * (q : ℝ))) ≤ α ^ 2 / 2 := by
      have hneg : -(m : ℝ) / (2 * (q : ℝ)) = -((m : ℝ) / (2 * (q : ℝ))) := by ring
      rw [hneg, 𝔖           ]
      have hpos2 : 0 < 2 * (α⁻¹) ^ 2 := by positivity
      have h1' := inv_anti₀ hpos2 hsq_le
      have heq : (2 * (α⁻¹) ^ 2)⁻¹ = α ^ 2 / 2 := by
        field_simp [ne_of_gt hα_pos]
      rwa [heq] at h1'
    exact le_trans h1 hinv_le
  -- Check hd_bound and hg_bound
  have hd_bound : (1 - (1 / 2 : ℝ) ^ m) ^ d ≤ ε / 16 := by
    dsimp only [d, d_of]
    rw [mul_comm D₀ (2 ^ m), pow_mul]
    have hbase := one_sub_inv_two_pow_le_exp m
    have hnn : 0 ≤ ((1 : ℝ) - (1 / 2 : ℝ) ^ m) ^ (2 ^ m) := by
      apply pow_nonneg
      have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    calc (((1 : ℝ) - (1 / 2 : ℝ) ^ m) ^ (2 ^ m)) ^ D₀
        ≤ (𝒬        (-1)) ^ D₀ := pow_le_pow_left₀ hnn hbase D₀
      _ = 𝒬        (-(D₀ : ℝ)) := by rw [← 𝓘               ]; congr 1; ring
      _ ≤ ε / 16 := by
          have hlog_le : 𝒳        (16 / ε) ≤ (D₀ : ℝ) := by
            have h1 : 𝓭        (𝒳        (16 / ε)) ≤ D₀ :=
              le_trans (𝔞           _) (le_max_right _ _)
            exact le_trans (𝓼           _) (𝓖.mpr           h1)
          have hexp_ge : 16 / ε ≤ 𝒬        (D₀ : ℝ) := by
            rw [← 𝕝            (by positivity : 0 < 16 / ε)]
            exact 𝔏.mpr               hlog_le
          rw [𝔖           ]
          have h1' := inv_anti₀ (by positivity : 0 < 16 / ε) hexp_ge
          rwa [inv_div] at h1'
  have hg_bound : (𝒞            (Edge m d) : ℝ) * 4 * (1 / 2 : ℝ) ^ g ≤ ε / 16 := by
    have hce : (𝒞            (Edge m d) : ℝ) ≤ (2 : ℝ) ^ ((m + 2) * (d + 1)) := by
      exact_mod_cast card_edge_le_two_pow m d
    have hpow_g : (1 / 2 : ℝ) ^ g = ((2 : ℝ) ^ ((m + 2) * (d + 1)))⁻¹ * ((2 : ℝ) ^ G₀)⁻¹ := by
      dsimp only [g, g_of]
      rw [pow_add, one_div_pow, one_div_pow]
      simp only [one_div, d]
    calc (𝒞            (Edge m d) : ℝ) * 4 * (1 / 2 : ℝ) ^ g
        ≤ (2 : ℝ) ^ ((m + 2) * (d + 1)) * 4 * (1 / 2 : ℝ) ^ g := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
      _ = 4 * ((2 : ℝ) ^ G₀)⁻¹ := by
          rw [hpow_g]
          have hpos2 : (2 : ℝ) ^ ((m + 2) * (d + 1)) ≠ 0 := by positivity
          field_simp [hpos2]
      _ ≤ 4 * (64 / ε)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hG0) (by norm_num)
      _ = ε / 16 := by field_simp [ne_of_gt hε]; ring
  have hb_k0 : 2 * (s₀ * b k₀) < 1 / 2 := by
    have hle : b k₀ ≤ b K_scale := hb.antitone hk₀_ge
    have hlt : b k₀ < 1 / (4 * s₀) := lt_of_le_of_lt hle hK_scale
    have h1 := (lt_div_iff₀ (by positivity : 0 < 4 * s₀)).mp hlt
    linarith
  have hN_tree_N : 2 * (2 * m + 3) ^ d * (r₀ + 3 * g) ≤ N := le_trans hN_tree_le hN_lo
  have hα_eq : (𝒳        (N : ℝ)) ^ η = α⁻¹ := (inv_inv _).symm
  exact ⟨k₀, build_cfg_of_params hb hpos hup hs₀ hε hα_pos hα_le1 hm hd hq hr0_ge4 hr0_geR
    hr0_ge hb_k0 hN_tree_N hα_eq hN_win hm_bound hq_bound hd_bound hg_bound⟩

private lemma exists_open_hitting_scale_superlacunary {b : ℕ → ℝ} (hb : StrictAnti b)
    (hpos : ∀ n, 0 < b n) (hlim : Tendsto b atTop (𝓝 0))
    (hup : ∀ n, b (n + 1) ≤ (1 / 2) * b n)
    (hblock : ∀ η : ℝ, 0 < η → ∀ K₀ : ℕ, ∃ R : ℕ, 1 ≤ R ∧ ∀ N₀ : ℕ, 16 ≤ N₀ →
      ∃ k₀ : ℕ, K₀ ≤ k₀ ∧ ∃ N : ℕ, N₀ ≤ N ∧
        ∀ u v : ℕ, k₀ ≤ u → u + R ≤ v → v ≤ k₀ + N →
          b u / b v ≤ ((𝒳        (N : ℝ)) ^ η) ^ (v - u))
    {s₀ ε : ℝ} (hs₀ : 0 < s₀) (hε : 0 < ε) :
    ∃ U : Set ℝ, IsOpen U ∧ volume (U ∩ Icc (0 : ℝ) 1) < 𝒦              ε ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc s₀ (2 * s₀), ∃ n : ℕ, x + s * b n ∈ U := by
  obtain ⟨k0, C, hCb, hq_b, hd_b, hg_b, hr_b⟩ :=
    exists_cfg_superlacunary hb hpos hlim hup hblock hs₀ hε
  set δ := ε / (64 * (2 * (Nstar C : ℝ) + 2))
  have hδ_pos : 0 < δ := by
    have : (0 : ℝ) < (Nstar C : ℝ) := by exact_mod_cast Nstar_pos C
    positivity
  obtain ⟨ω, hω⟩ := exists_good_sample C hε hq_b hd_b hg_b hr_b
  have hK_fin : volume (K_bad C δ ω) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (K_bad_subset_Icc C δ ω)) (by simp [𝓎              ]))
  obtain ⟨V, hKV, hVopen, hVlt⟩ :=
    (K_bad C δ ω).exists_isOpen_lt_add (μ := volume) hK_fin (ε := 𝒦              (ε / 16))
      (by simp only [ne_eq, 𝔨                     , not_le]; linarith)
  refine ⟨B_open_plus C δ ω ∪ V, (isOpen_B_open_plus C δ ω).union hVopen, ?_, ?_⟩
  · have hsubU : (B_open_plus C δ ω ∪ V) ∩ Icc (0 : ℝ) 1 ⊆
        (B_open C ω ∩ Icc (0 : ℝ) 1) ∪ gridLinesOpen C δ ∪ V := by
      intro y ⟨hy, hyI⟩
      rcases hy with (hB | hG) | hV
      · exact Or.inl (Or.inl ⟨hB, hyI⟩)
      · exact Or.inl (Or.inr hG)
      · exact Or.inr hV
    have hgrid : volume (gridLinesOpen C δ) ≤ 𝒦              (ε / 16) := by
      refine le_trans (volume_gridLinesOpen_le C δ) (𝓀                        ?_)
      have hpos_d : (0 : ℝ) < 2 * (Nstar C : ℝ) + 2 := by
        have : (0 : ℝ) < (Nstar C : ℝ) := by exact_mod_cast Nstar_pos C
        positivity
      unfold δ
      field_simp [ne_of_gt hpos_d]
      linarith
    have hB_fin : volume (B_open C ω ∩ Icc (0 : ℝ) 1) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by simp [𝓎              ]))
    have hBK_eq : volume (B_open C ω ∩ Icc (0 : ℝ) 1) + volume (K_bad C δ ω) =
        𝒦              ((volume (B_open C ω ∩ Icc (0 : ℝ) 1)).toReal + (volume (K_bad C δ ω)).toReal) := by
      rw [𝓐                  𝓱                     𝓱                    ,
        𝓲                     hB_fin, 𝓲                     hK_fin]
    have hmeas_lt : volume ((B_open_plus C δ ω ∪ V) ∩ Icc (0 : ℝ) 1) <
        𝒦              (9 * ε / 16) := by
      calc volume ((B_open_plus C δ ω ∪ V) ∩ Icc (0 : ℝ) 1)
          ≤ volume ((B_open C ω ∩ Icc (0 : ℝ) 1) ∪ gridLinesOpen C δ ∪ V) := measure_mono hsubU
        _ ≤ volume (B_open C ω ∩ Icc (0 : ℝ) 1) + volume (gridLinesOpen C δ) + volume V :=
            le_trans (measure_union_le _ _) (add_le_add_left (measure_union_le _ _) _)
        _ < volume (B_open C ω ∩ Icc (0 : ℝ) 1) + volume (gridLinesOpen C δ) +
              (volume (K_bad C δ ω) + 𝒦              (ε / 16)) := by
            have hfin1 : volume (B_open C ω ∩ Icc (0 : ℝ) 1) + volume (gridLinesOpen C δ) ≠ ⊤ :=
              𝔩.mpr                  ⟨hB_fin, ne_of_lt (lt_of_le_of_lt hgrid 𝓴                    )⟩
            exact 𝔪                       hfin1 hVlt
        _ = (volume (B_open C ω ∩ Icc (0 : ℝ) 1) + volume (K_bad C δ ω)) +
              (volume (gridLinesOpen C δ) + 𝒦              (ε / 16)) := by ac_rfl
        _ ≤ 𝒦              (7 * ε / 16) + (𝒦              (ε / 16) + 𝒦              (ε / 16)) := by
            rw [hBK_eq]
            exact add_le_add (𝓀                        hω) (add_le_add_left hgrid _)
        _ = 𝒦              (9 * ε / 16) := by
            rw [← 𝓐                  (by linarith) (by linarith),
              ← 𝓐                  (by linarith) (by linarith)]
            congr 1
            ring
    exact lt_trans hmeas_lt ((𝓪                            hε).mpr (by linarith))
  · intro x hxI s hs
    by_cases hxK : x ∈ K_bad C δ ω
    · have hxV : x ∈ V := hKV hxK
      have hlim_s : Tendsto (fun n => x + s * b n) atTop (𝓝 x) := by
        have h1 : Tendsto (fun n => s * b n) atTop (𝓝 (s * 0)) := hlim.const_mul s
        simpa using h1.const_add x
      obtain ⟨n, hn⟩ := (hlim_s.eventually (hVopen.mem_nhds hxV)).exists
      exact ⟨n, Or.inr hn⟩
    · set t := s / s₀
      have ht : t ∈ Icc (1 : ℝ) 2 := by
        constructor
        · rw [le_div_iff₀ hs₀]; linarith [hs.1]
        · rw [div_le_iff₀ hs₀]; linarith [hs.2]
      have hex : ∃ n < treeSpan C.m C.g C.r C.d, x + t * C.b n ∈ B_open_plus C δ ω := by
        by_contra hno
        push Not at hno
        exact hxK ⟨hxI, t, ht, hno⟩
      obtain ⟨n, _, hn⟩ := hex
      refine ⟨n + k0, Or.inl ?_⟩
      have heq : x + s * b (n + k0) = x + t * C.b n := by
        rw [hCb]
        dsimp only [t]
        field_simp [ne_of_gt hs₀]
      rw [heq]
      exact hn

private lemma tsum_half_shift4 :
    (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 4)) = 1 / 8 := by
  have h1 : (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 4)) = fun j : ℕ => (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ j := by
    funext j
    rw [pow_add]
    ring
  rw [h1, tsum_mul_left, tsum_geometric_two]
  norm_num

private lemma summable_half_shift4 : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 4)) := by
  have h1 : (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 4)) = fun j : ℕ => (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ j := by
    funext j
    rw [pow_add]
    ring
  rw [h1]
  exact summable_geometric_two.mul_left (1 / 16 : ℝ)

private lemma volume_one_sub_image (S : Set ℝ) :
    volume ((fun y : ℝ => 1 - y) '' S) = volume S := by
  have himg : (fun y : ℝ => 1 - y) '' S = (fun y : ℝ => 1 - y) ⁻¹' S := by
    ext y
    simp only [𝓨            , 𝔊               ]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨1 - y, hy, by ring⟩
  rw [himg]
  have heq : (fun y : ℝ => 1 - y) = (fun y : ℝ => (-1 : ℝ) * y + 1) := by
    funext y; ring
  rw [heq]
  have h1 : (fun y : ℝ => (-1 : ℝ) * y + 1) ⁻¹' S =
      (fun y : ℝ => (-1 : ℝ) * y) ⁻¹' ((fun y : ℝ => y + 1) ⁻¹' S) := rfl
  rw [h1, 𝕖                             (by norm_num : (-1 : ℝ) ≠ 0)]
  simp [measure_preimage_add_right]


private lemma erdos120For_superlacunary {b : ℕ → ℝ} (hb : StrictAnti b) (hpos : ∀ n, 0 < b n)
    (hlim : Tendsto b atTop (𝓝 0)) (hup : ∀ n, b (n + 1) ≤ (1 / 2) * b n)
    (hblock : ∀ η : ℝ, 0 < η → ∀ K₀ : ℕ, ∃ R : ℕ, 1 ≤ R ∧ ∀ N₀ : ℕ, 16 ≤ N₀ →
      ∃ k₀ : ℕ, K₀ ≤ k₀ ∧ ∃ N : ℕ, N₀ ≤ N ∧
        ∀ u v : ℕ, k₀ ≤ u → u + R ≤ v → v ≤ k₀ + N →
          b u / b v ≤ ((𝒳        (N : ℝ)) ^ η) ^ (v - u)) :
    Erdos120For (𝔡         b) := by
  have hex : ∀ j : ℕ, ∃ U : Set ℝ, IsOpen U ∧
      volume (U ∩ Icc (0 : ℝ) 1) < 𝒦              ((1 / 2 : ℝ) ^ (j + 4)) ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        ∀ s ∈ Icc ((1 / b 0) * (1 / 2 : ℝ) ^ (j + 1)) (2 * ((1 / b 0) * (1 / 2 : ℝ) ^ (j + 1))),
          ∃ n : ℕ, x + s * b n ∈ U := by
    intro j
    exact exists_open_hitting_scale_superlacunary hb hpos hlim hup hblock
      (by have := hpos 0; positivity) (by positivity)
  choose U hUopen hUvol hUhit using hex
  let Uall : Set ℝ := ⋃ j : ℕ, U j
  let Usym : Set ℝ := (fun y : ℝ => 1 - y) '' Uall
  let W : Set ℝ := Uall ∪ Usym
  let E : Set ℝ := Icc (0 : ℝ) 1 \ W
  have hUall_open : IsOpen Uall := isOpen_iUnion hUopen
  have hUsym_open : IsOpen Usym := by
    have himg : Usym = (fun y : ℝ => 1 - y) ⁻¹' Uall := by
      ext y
      simp only [Usym, 𝓨            , 𝔊               ]
      constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hy; exact ⟨1 - y, hy, by ring⟩
    rw [himg]
    exact hUall_open.preimage (by fun_prop)
  have hW_meas : MeasurableSet W := (hUall_open.union hUsym_open).measurableSet
  refine ⟨E, measurableSet_Icc.diff hW_meas, ?_, ?_⟩
  · have hUall_vol : volume (Uall ∩ Icc (0 : ℝ) 1) ≤ 𝒦              (1 / 8) := by
      have heq : Uall ∩ Icc (0 : ℝ) 1 = ⋃ j : ℕ, (U j ∩ Icc (0 : ℝ) 1) := by
        ext y; simp [Uall]
      rw [heq]
      calc volume (⋃ j : ℕ, (U j ∩ Icc (0 : ℝ) 1))
          ≤ ∑' j : ℕ, volume (U j ∩ Icc (0 : ℝ) 1) := measure_iUnion_le _
        _ ≤ ∑' j : ℕ, 𝒦              ((1 / 2 : ℝ) ^ (j + 4)) :=
            𝔤                    fun j => le_of_lt (hUvol j)
        _ = 𝒦              (∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 4)) :=
            (𝔥                             (fun _ => by positivity) summable_half_shift4).symm
        _ = 𝒦              (1 / 8) := by rw [tsum_half_shift4]
    have hUsym_vol : volume (Usym ∩ Icc (0 : ℝ) 1) ≤ 𝒦              (1 / 8) := by
      have heq : Usym ∩ Icc (0 : ℝ) 1 = (fun y : ℝ => 1 - y) '' (Uall ∩ Icc (0 : ℝ) 1) := by
        ext y
        simp only [Usym, 𝓆                , 𝓨            , Set.mem_Icc]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, h0, h1⟩
          exact ⟨x, ⟨hx, by linarith, by linarith⟩, rfl⟩
        · rintro ⟨x, ⟨hx, h0, h1⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, by linarith, by linarith⟩
      rw [heq, volume_one_sub_image]
      exact hUall_vol
    have hW_vol : volume (W ∩ Icc (0 : ℝ) 1) ≤ 𝒦              (1 / 4) := by
      have heq : W ∩ Icc (0 : ℝ) 1 = (Uall ∩ Icc (0 : ℝ) 1) ∪ (Usym ∩ Icc (0 : ℝ) 1) :=
        Set.union_inter_distrib_right Uall Usym (Icc (0 : ℝ) 1)
      rw [heq]
      calc volume ((Uall ∩ Icc (0 : ℝ) 1) ∪ (Usym ∩ Icc (0 : ℝ) 1))
          ≤ volume (Uall ∩ Icc (0 : ℝ) 1) + volume (Usym ∩ Icc (0 : ℝ) 1) := measure_union_le _ _
        _ ≤ 𝒦              (1 / 8) + 𝒦              (1 / 8) := add_le_add hUall_vol hUsym_vol
        _ = 𝒦              (1 / 4) := by
            rw [← 𝓐                  (by norm_num) (by norm_num)]
            norm_num
    have hcov : Icc (0 : ℝ) 1 ⊆ E ∪ (W ∩ Icc (0 : ℝ) 1) := by
      intro y hy
      by_cases hyW : y ∈ W
      · exact Or.inr ⟨hyW, hy⟩
      · exact Or.inl ⟨hy, hyW⟩
    have hone : (1 : ENNReal) ≤ volume E + 𝒦              (1 / 4) := by
      calc (1 : ENNReal)
          = volume (Icc (0 : ℝ) 1) := by simp [𝓎              ]
        _ ≤ volume (E ∪ (W ∩ Icc (0 : ℝ) 1)) := measure_mono hcov
        _ ≤ volume E + volume (W ∩ Icc (0 : ℝ) 1) := measure_union_le _ _
        _ ≤ volume E + 𝒦              (1 / 4) := add_le_add_right hW_vol _
    by_contra hE0
    have hEeq : volume E = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hE0)
    rw [hEeq, zero_add] at hone
    have hlt : 𝒦              (1 / 4) < 𝒦              1 :=
      (𝓪                            (by norm_num)).mpr (by norm_num)
    rw [𝔧                 ] at hlt
    exact not_le_of_gt hlt hone
  · have hno_pos : ∀ {s d : ℝ}, 0 < s → (∀ n : ℕ, s * b n + d ∈ E) → False := by
      intro s d hs hmem
      have hlim_seq : Tendsto (fun n => s * b n + d) atTop (𝓝 d) := by
        have h1 : Tendsto (fun n => s * b n) atTop (𝓝 (s * 0)) := hlim.const_mul s
        simpa using h1.add_const d
      have hd0 : 0 ≤ d := ge_of_tendsto hlim_seq (Eventually.of_forall fun n => (hmem n).1.1)
      have hd1 : d ≤ 1 := le_of_tendsto hlim_seq (Eventually.of_forall fun n => (hmem n).1.2)
      have hsb0_le : s * b 0 ≤ 1 := by linarith [(hmem 0).1.2]
      have hsb0_pos : 0 < s * b 0 := mul_pos hs (hpos 0)
      have hex_j : ∃ j : ℕ, (1 / 2 : ℝ) ^ (j + 1) ≤ s * b 0 := by
        have h1 : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (tendsto_add_atTop_nat 1)
        obtain ⟨j, hj⟩ := (h1.eventually (Iio_mem_nhds hsb0_pos)).exists
        exact ⟨j, le_of_lt hj⟩
      classical
      set j := 𝓋        hex_j
      have hj_lo : (1 / 2 : ℝ) ^ (j + 1) ≤ s * b 0 := 𝒾             hex_j
      have hj_hi : s * b 0 ≤ 2 * (1 / 2 : ℝ) ^ (j + 1) := by
        cases hj_eq : j with
        | zero => norm_num; exact hsb0_le
        | succ k =>
          have hnot : ¬ (1 / 2 : ℝ) ^ (k + 1) ≤ s * b 0 :=
            𝓢            hex_j (show k < j by rw [hj_eq]; exact 𝒴                k)
          have hlt : s * b 0 < (1 / 2 : ℝ) ^ (k + 1) := not_le.mp hnot
          have heq : 2 * (1 / 2 : ℝ) ^ (k + 1 + 1) = (1 / 2 : ℝ) ^ (k + 1) := by
            rw [pow_succ]; ring
          linarith
      have hs_mem : s ∈ Icc ((1 / b 0) * (1 / 2 : ℝ) ^ (j + 1))
          (2 * ((1 / b 0) * (1 / 2 : ℝ) ^ (j + 1))) := by
        constructor
        · rw [one_div_mul_eq_div, div_le_iff₀ (hpos 0)]; linarith
        · have heq : 2 * ((1 / b 0) * (1 / 2 : ℝ) ^ (j + 1)) =
              (2 * (1 / 2 : ℝ) ^ (j + 1)) / b 0 := by ring
          rw [heq, le_div_iff₀ (hpos 0)]; linarith
      obtain ⟨n, hn⟩ := hUhit j d ⟨hd0, hd1⟩ s hs_mem
      have hW : s * b n + d ∈ W := by
        left
        rw [add_comm]
        exact mem_iUnion.mpr ⟨j, hn⟩
      exact (hmem n).2 hW
    intro s d hs hsub
    have hmem : ∀ n : ℕ, s * b n + d ∈ E := fun n => hsub ⟨b n, ⟨n, rfl⟩, rfl⟩
    rcases lt_or_gt_of_ne hs with hsneg | hspos
    · refine hno_pos (neg_pos.mpr hsneg) (d := 1 - d) fun n => ?_
      have hn := hmem n
      have heq : -s * b n + (1 - d) = 1 - (s * b n + d) := by ring
      rw [heq]
      refine ⟨⟨by linarith [hn.1.2], by linarith [hn.1.1]⟩, ?_⟩
      rintro (hU | ⟨y, hy, heqy⟩)
      · exact hn.2 (Or.inr ⟨1 - (s * b n + d), hU, by ring⟩)
      · have hyeq : y = s * b n + d := by linarith
        rw [hyeq] at hy
        exact hn.2 (Or.inl hy)
    · exact hno_pos hspos hmem

theorem h1_proof : OMA.R_Erdos120_erdos_120_R2_H2_R1.H1 := by
  intro a ha hpos hlim hratio hblock
  have hhalf_ev : ∀ᶠ n in atTop, a (n + 1) / a n < (1 / 2 : ℝ) :=
    hratio.eventually (Iio_mem_nhds (by norm_num))
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp hhalf_ev
  let b : ℕ → ℝ := fun n => a (n + K₁)
  have hb : StrictAnti b := fun i j hij => ha (Nat.add_lt_add_right hij K₁)
  have hb_pos : ∀ n, 0 < b n := fun n => hpos (n + K₁)
  have hb_lim : Tendsto b atTop (𝓝 0) := hlim.comp (tendsto_add_atTop_nat K₁)
  have hb_up : ∀ n, b (n + 1) ≤ (1 / 2) * b n := by
    intro n
    have hdiv : a (n + K₁ + 1) / a (n + K₁) < 1 / 2 := hK₁ (n + K₁) (by omega)
    have hmul : a (n + K₁ + 1) < (1 / 2) * a (n + K₁) :=
      (div_lt_iff₀ (hpos (n + K₁))).mp hdiv
    dsimp only [b]
    have heq : n + 1 + K₁ = n + K₁ + 1 := by omega
    rw [heq]
    exact le_of_lt hmul
  have hb_block : ∀ η : ℝ, 0 < η → ∀ K₀ : ℕ, ∃ R : ℕ, 1 ≤ R ∧ ∀ N₀ : ℕ, 16 ≤ N₀ →
      ∃ k₀ : ℕ, K₀ ≤ k₀ ∧ ∃ N : ℕ, N₀ ≤ N ∧
        ∀ u v : ℕ, k₀ ≤ u → u + R ≤ v → v ≤ k₀ + N →
          b u / b v ≤ ((𝒳        (N : ℝ)) ^ η) ^ (v - u) := by
    intro η hη K₀
    obtain ⟨R, hR1, hRspec⟩ := hblock η hη (K₀ + K₁)
    refine ⟨R, hR1, fun N₀ hN₀ => ?_⟩
    obtain ⟨k₀', hk₀', N, hN, hwin⟩ := hRspec N₀ hN₀
    refine ⟨k₀' - K₁, by omega, N, hN, fun u v hu huv hv => ?_⟩
    have h1 : k₀' ≤ u + K₁ := by omega
    have h2 : (u + K₁) + R ≤ v + K₁ := by omega
    have h3 : v + K₁ ≤ k₀' + N := by omega
    have hsub : (v + K₁) - (u + K₁) = v - u := by omega
    have hbnd := hwin (u + K₁) (v + K₁) h1 h2 h3
    rwa [hsub] at hbnd
  have hb_good : Erdos120For (𝔡         b) :=
    erdos120For_superlacunary hb hb_pos hb_lim hb_up hb_block
  exact OMA.R_Erdos120_erdos_120_R2.good_mono
    (by rintro _ ⟨n, rfl⟩; exact ⟨n + K₁, rfl⟩) hb_good

end OMA.P_Erdos120_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R2_H2_R1.H1 :=
  OMA.P_Erdos120_R2_H2_R1_H1.h1_proof
