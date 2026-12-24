import OMAStatements.S_mo_488540
open Finset renaming mem_filter → 𝒜,mem_univ → 𝒞,univ → 𝒢,sum_le_sum_of_subset_of_nonneg → 𝒥,sum_congr → 𝒦,single_le_sum → 𝒩,sum_apply → 𝒪,subset_univ → 𝒰,mem_powerset → 𝒱,sum_eq_zero → 𝒲,sum_pair → 𝒳,sum_sub_distrib → 𝒴,sum_add_distrib → 𝒵,mem_singleton → 𝒶,mem_coe → 𝒷,mul_sum → 𝒸,sum_eq_zero_iff_of_nonneg → 𝒻,mem_union_left → 𝒾,mem_union → 𝒿,sum_eq_single → 𝓁,mem_sdiff → 𝓂,sum_comm → 𝓅,disjoint_left → 𝓆,mem_image → 𝓈,mem_erase → 𝓉,Nonempty → 𝓊,sum_le_sum → 𝓋,mem_insert → 𝓌,mem_Ico → 𝓍,range → 𝓎,mem_singleton_self → 𝓏,sum_nonneg → 𝓑,sum_insert → 𝓒,sum_singleton → 𝓔,card_le_card → 𝓖,sdiff_sdiff_eq_self → 𝓗,sum_ite_eq → 𝓚,mem_range → 𝓛,mem_of_mem_erase → 𝓜,mem_union_right → 𝓠,sum_nbij → 𝓣,sum_const_zero → 𝓥,sum_ite → 𝓧,mem_biUnion → 𝓩,sum_subset → 𝓪,sum_filter → 𝓫,sum_powerset_apply_card → 𝓮,card_image_of_injective → 𝓯,card_pos → 𝓲,nonempty_iff_ne_empty → 𝓳,sum_eq_zero_iff → 𝓶,inter_eq_left → 𝓺,sdiff_subset → 𝓻,Ico → 𝓼,sum_biUnion → 𝓾,card_attach → 𝓿,mem_attach → 𝔀,card_sdiff → 𝔁,sum_union → 𝔃,sum_const → 𝔄,card_univ → 𝔅,sum_nonpos → 𝔘,sum_neg_distrib → 𝔙,sum_le_univ_sum_of_nonneg → 𝔚,sum_ite_eq' → 𝔛,sum_div → 𝔜,subset_union_left → 𝔞,powerset_univ → 𝔟,not_nonempty_iff_eq_empty → 𝔡,notMem_erase → 𝔢,notMem_empty → 𝔣,mem_compl → 𝔤,filter_true → 𝔥,filter_subset → 𝔦,filter_mem_eq_inter → 𝔧,card_union_of_disjoint → 𝔨,card_range → 𝔩,card_le_univ → 𝔪,card_erase_of_mem → 𝔫,card_empty → 𝔬,card_bij → 𝔭,add_sum_erase → 𝔮
open Fintype renaming card_coe → 𝓓,card_fin → 𝓬,linearIndependent_iff → 𝔖,card → 𝔗
open Function renaming Surjective → 𝓨,onFun → 𝔂,Injective → 𝔔
open Nat renaming zero_le → 𝒬,cast_one → 𝒯,cast_zero → 𝒽,cast_sub → 𝓃,cast_nonneg → 𝓇,mul_le_mul_left → 𝓐,cast_sum → 𝓘,cast_eq_zero → 𝓢,cast_add → 𝓦,mul_comm → 𝓰,cast_mul → 𝓱,le_mul_of_pos_right → 𝓹,add_sub_cancel → 𝔇,lt_succ_self → 𝔉,lt_succ_iff → 𝔊,cast_ofNat → 𝔍
open Polynomial renaming finsetSum_coeff → 𝓭,coeff_one → 𝓴,coeff_add → 𝓵,coeff_mul_X_pow' → 𝔒,coeff_X_pow → 𝔓
open Set renaming range → 𝓙,sInter_subset_of_mem → 𝓷,InjOn → 𝓸,inter_subset_left → 𝓽,empty_subset → 𝔈,mem_image → 𝔎
open Set.Finite renaming mem_toFinset → 𝓀,pi → 𝔏,of_finite_image → 𝔐,coe_toFinset → 𝔑
open Set.Subset renaming antisymm → 𝒹


-- Problem: The h-vector and toric h-vector of the polytope of partitions
-- Upstream: formal-conjectures statements/mo-488540.lean:0 (declaration OMA.S_mo_488540.main)
-- Credit: @Brean0 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO488540Proof

open scoped BigOperators Classical
open Set Polynomial
open OMA.S_mo_488540

/-! ### Section 1: Small cases n = 1 and n = 2 -/

private lemma hPoly_one_coeff : ∀ j : ℕ, j ≤ 1 / 2 → (hPoly 1).coeff j = 1 := by
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  simp [hPoly]

private lemma partitionPoints_two :
    partitionPoints 2 = {![(2 : ℝ), 0], ![(1 : ℝ), 1]} := by
  ext v
  simp only [partitionPoints, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨l, hant, hsum, rfl⟩
    rw [Fin.sum_univ_two] at hsum
    have hle : l 1 ≤ l 0 := hant (by decide : (0 : Fin 2) ≤ 1)
    have hcase : (l 0 = 2 ∧ l 1 = 0) ∨ (l 0 = 1 ∧ l 1 = 1) := by omega
    rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; ext i; fin_cases i <;> simp [h0, h1]
  · rintro (rfl | rfl)
    · refine ⟨![2, 0], ?_, ?_, ?_⟩
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
      · simp [Fin.sum_univ_two]
      · ext i; fin_cases i <;> simp
    · refine ⟨![1, 1], ?_, ?_, ?_⟩
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
      · simp [Fin.sum_univ_two]
      · ext i; fin_cases i <;> simp

private lemma polytope_two_eq :
    polytope 2 = {v : Fin 2 → ℝ | v 0 + v 1 = 2 ∧ 1 ≤ v 0 ∧ v 0 ≤ 2} := by
  have hp0 : (![(2 : ℝ), 0] : Fin 2 → ℝ) ∈ {v : Fin 2 → ℝ | v 0 + v 1 = 2 ∧ 1 ≤ v 0 ∧ v 0 ≤ 2} := by
    simp
  have hp1 : (![(1 : ℝ), 1] : Fin 2 → ℝ) ∈ {v : Fin 2 → ℝ | v 0 + v 1 = 2 ∧ 1 ≤ v 0 ∧ v 0 ≤ 2} := by
    simp; norm_num
  apply Subset.antisymm
  · rw [polytope, partitionPoints_two]
    refine convexHull_min ?_ ?_
    · intro x hx
      rcases hx with rfl | rfl
      · exact hp0
      · exact hp1
    · intro x hx y hy a b ha hb hab
      refine ⟨?_, ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [hx.1, hy.1]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [hx.2.1, hy.2.1]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [hx.2.2, hy.2.2]
  · intro v hv
    rw [polytope, partitionPoints_two]
    have hcomb : v = (v 0 - 1) • ![(2 : ℝ), 0] + (2 - v 0) • ![(1 : ℝ), 1] := by
      ext i; fin_cases i <;> simp <;> linarith [hv.1]
    rw [hcomb]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (by linarith [hv.2.1]) (by linarith [hv.2.2]) (by linarith)

private lemma f_two_zero : f 2 0 = 2 := by
  set p0 : Fin 2 → ℝ := ![(2 : ℝ), 0]
  set p1 : Fin 2 → ℝ := ![(1 : ℝ), 1]
  have hp0_mem : p0 ∈ polytope 2 := by rw [polytope_two_eq]; simp [p0]
  have hp1_mem : p1 ∈ polytope 2 := by rw [polytope_two_eq]; simp [p1]; norm_num
  have hpne : p0 ≠ p1 := by
    intro h; have := congr_fun h 0; simp [p0, p1] at this
  have hset : {F : Set (Fin 2 → ℝ) | IsExposed ℝ (polytope 2) F ∧ F.Nonempty ∧
      Module.finrank ℝ (vectorSpan ℝ F) = 0} = {{p0}, {p1}} := by
    ext F
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hexp, hne, hdim⟩
      have hbot : vectorSpan ℝ F = ⊥ := Submodule.finrank_eq_zero.mp hdim
      obtain ⟨x, hxF⟩ := hne
      have hsub : F = {x} := by
        apply Subset.antisymm
        · intro y hyF
          have hv : y - x ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hyF hxF
          rw [hbot, Submodule.mem_bot] at hv
          exact sub_eq_zero.mp hv
        · exact singleton_subset_iff.mpr hxF
      subst hsub
      obtain ⟨l, hl⟩ := hexp ⟨x, rfl⟩
      have hxP : x ∈ polytope 2 := by
        have : x ∈ ({x} : Set (Fin 2 → ℝ)) := rfl
        rw [hl] at this; exact this.1
      rw [polytope_two_eq] at hxP
      have hle0 : l p0 ≤ l x := by
        have : x ∈ ({x} : Set (Fin 2 → ℝ)) := rfl
        rw [hl] at this; exact this.2 p0 hp0_mem
      have hle1 : l p1 ≤ l x := by
        have : x ∈ ({x} : Set (Fin 2 → ℝ)) := rfl
        rw [hl] at this; exact this.2 p1 hp1_mem
      have hx_comb : x = (x 0 - 1) • p0 + (2 - x 0) • p1 := by
        ext i; fin_cases i <;> simp [p0, p1] <;> linarith [hxP.1]
      have hlx : l x = (x 0 - 1) * l p0 + (2 - x 0) * l p1 := by
        conv_lhs => rw [hx_comb]
        simp [map_add, map_smul, smul_eq_mul]
      by_cases hx0 : x 0 = 2
      · left
        have : x = p0 := by ext i; fin_cases i <;> simp [p0] <;> linarith [hxP.1, hx0]
        rw [this]
      · by_cases hx1 : x 0 = 1
        · right
          have : x = p1 := by ext i; fin_cases i <;> simp [p1] <;> linarith [hxP.1, hx1]
          rw [this]
        · exfalso
          have hpos0 : 0 < x 0 - 1 := by
            have := hxP.2.1; exact lt_of_le_of_ne (by linarith) (fun h => hx1 (by linarith))
          have hpos1 : 0 < 2 - x 0 := by
            have := hxP.2.2; exact lt_of_le_of_ne (by linarith) (fun h => hx0 (by linarith))
          have heq0 : l p0 = l x := by nlinarith
          have hp0F : p0 ∈ ({x} : Set (Fin 2 → ℝ)) := by
            rw [hl]; refine ⟨hp0_mem, fun y hy => ?_⟩
            rw [heq0]
            have : x ∈ ({x} : Set (Fin 2 → ℝ)) := rfl
            rw [hl] at this; exact this.2 y hy
          have : p0 = x := hp0F
          have := congr_fun this 0
          simp [p0] at this; exact hx0 this.symm
    · rintro (rfl | rfl)
      · refine ⟨?_, singleton_nonempty p0, by simp⟩
        intro _
        refine ⟨ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2), ?_⟩
        ext y
        simp only [mem_singleton_iff, mem_ofPred_eq, ContinuousLinearMap.proj_apply]
        constructor
        · rintro rfl
          refine ⟨hp0_mem, fun z hz => ?_⟩
          rw [polytope_two_eq] at hz; simp [p0]; exact hz.2.2
        · rintro ⟨hyP, hmax⟩
          have hge := hmax p0 hp0_mem
          rw [polytope_two_eq] at hyP
          ext i; fin_cases i <;> simp [p0] at hge ⊢ <;> linarith [hyP.1, hyP.2.2]
      · refine ⟨?_, singleton_nonempty p1, by simp⟩
        intro _
        refine ⟨-(ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)), ?_⟩
        ext y
        simp only [mem_singleton_iff, mem_ofPred_eq, neg_apply,
          ContinuousLinearMap.proj_apply, neg_le_neg_iff]
        constructor
        · rintro rfl
          refine ⟨hp1_mem, fun z hz => ?_⟩
          rw [polytope_two_eq] at hz; simp [p1]; exact hz.2.1
        · rintro ⟨hyP, hmax⟩
          have hle := hmax p1 hp1_mem
          rw [polytope_two_eq] at hyP
          ext i; fin_cases i <;> simp [p1] at hle ⊢ <;> linarith [hyP.1, hyP.2.1]
  rw [f, hset]
  have hne_s : ({p0} : Set (Fin 2 → ℝ)) ≠ {p1} := fun h => hpne (by
    have : p0 ∈ ({p1} : Set (Fin 2 → ℝ)) := h ▸ rfl
    exact this)
  rw [Set.ncard_pair hne_s]

private lemma hPoly_two_coeff : ∀ j : ℕ, j ≤ 2 / 2 → (hPoly 2).coeff j = 1 := by
  have h2 : hPoly 2 = X + 1 := by
    have hIco : 𝓼          1 2 = {1} := by decide
    rw [hPoly, hIco, 𝓔                   ]
    simp [f_two_zero]
    ring
  intro j hj
  rw [h2]
  have hcases : j = 0 ∨ j = 1 := by omega
  rcases hcases with rfl | rfl <;> simp [𝓴                   ]

/-! ### Section 2: Affine equivalence with the integer knapsack polytope K d (n = d + 1, d ≥ 2) -/

private def wt {d : ℕ} (v : Fin d → ℕ) : ℕ :=
  ∑ j : Fin d, (j.val + 2) * v j

private def Vnat (d : ℕ) : Set (Fin d → ℕ) :=
  {v | wt v ≤ d + 1}

private def toR {d : ℕ} (v : Fin d → ℕ) : Fin d → ℝ :=
  fun j => (v j : ℝ)

private def Vset (d : ℕ) : Set (Fin d → ℝ) :=
  toR '' Vnat d

private def K (d : ℕ) : Set (Fin d → ℝ) :=
  convexHull ℝ (Vset d)

private def dot {d : ℕ} (l x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, l j * x j

private noncomputable def dotLM {d : ℕ} (l : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] ℝ where
  toFun x := dot l x
  map_add' x y := by simp [dot, mul_add, 𝒵                     ]
  map_smul' c x := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, 𝒸             ]
    refine 𝒦                rfl fun j _ => ?_
    ring

private noncomputable def dotCLM {d : ℕ} (l : Fin d → ℝ) : StrongDual ℝ (Fin d → ℝ) :=
  (dotLM l).toContinuousLinearMap

private lemma dotCLM_apply {d : ℕ} (l x : Fin d → ℝ) : dotCLM l x = dot l x := rfl

private lemma strongDual_eq_dot {d : ℕ} (L : StrongDual ℝ (Fin d → ℝ)) :
    ∃ l : Fin d → ℝ, ∀ x, L x = dot l x := by
  refine ⟨fun j => L (Pi.single j 1), fun x => ?_⟩
  have hx : x = ∑ j : Fin d, x j • Pi.single j (1 : ℝ) := by
    ext k; simp [𝒪               , Pi.single_apply]
  conv_lhs => rw [hx]
  simp only [map_sum, map_smul, smul_eq_mul, dot]
  refine 𝒦                rfl fun j _ => mul_comm _ _

private lemma toR_injective {d : ℕ} : 𝔔                  (@toR d) := by
  intro u v h
  ext j
  exact Nat.cast_injective (congr_fun h j)

private lemma toR_zero {d : ℕ} : toR (0 : Fin d → ℕ) = 0 := by
  ext j; simp [toR]

private lemma toR_add {d : ℕ} (u v : Fin d → ℕ) : toR (u + v) = toR u + toR v := by
  ext j; simp [toR]

private lemma toR_single {d : ℕ} (j : Fin d) (c : ℕ) :
    toR (Pi.single j c) = Pi.single j (c : ℝ) := by
  ext k; by_cases h : k = j <;> simp [toR, h]

private lemma dot_add {d : ℕ} (l x y : Fin d → ℝ) : dot l (x + y) = dot l x + dot l y :=
  (dotLM l).map_add x y

private lemma dot_smul {d : ℕ} (l : Fin d → ℝ) (c : ℝ) (x : Fin d → ℝ) :
    dot l (c • x) = c * dot l x :=
  (dotLM l).map_smul c x

private lemma dot_zero {d : ℕ} (l : Fin d → ℝ) : dot l 0 = 0 := by simp [dot]

private lemma dot_single {d : ℕ} (l : Fin d → ℝ) (j : Fin d) (c : ℝ) :
    dot l (Pi.single j c) = l j * c := by
  simp [dot, Pi.single_apply]

private lemma dot_single_one {d : ℕ} (l : Fin d → ℝ) (j : Fin d) :
    dot l (Pi.single j 1) = l j := by
  simp [dot_single]

private lemma wt_zero {d : ℕ} : wt (0 : Fin d → ℕ) = 0 := by simp [wt]

private lemma wt_add {d : ℕ} (u v : Fin d → ℕ) : wt (u + v) = wt u + wt v := by
  simp [wt, mul_add, 𝒵                     ]

private lemma wt_smul {d : ℕ} (c : ℕ) (u : Fin d → ℕ) : wt (c • u) = c * wt u := by
  simp only [wt, Pi.smul_apply, smul_eq_mul, 𝒸             ]
  refine 𝒦                rfl fun j _ => by ring

private lemma wt_single {d : ℕ} (j : Fin d) (c : ℕ) :
    wt (Pi.single j c) = (j.val + 2) * c := by
  simp [wt, Pi.single_apply]

private lemma wt_mono {d : ℕ} {u v : Fin d → ℕ} (h : ∀ j, u j ≤ v j) : wt u ≤ wt v :=
  𝓋                 fun j _ => 𝓐                   _ (h j)

private lemma pair_wt_le {d : ℕ} (v : Fin d → ℕ) {i j : Fin d} (hij : i ≠ j) :
    (i.val + 2) * v i + (j.val + 2) * v j ≤ wt v := by
  have hsub : ({i, j} : Finset (Fin d)) ⊆ 𝒢           := 𝒰                  _
  have hsum := 𝒥                                     (f := fun k : Fin d => (k.val + 2) * v k)
    hsub (fun _ _ _ => 𝒬           _)
  rwa [𝒳               hij] at hsum

private lemma pair_sum_le {d : ℕ} (v : Fin d → ℕ) {i j : Fin d} (hij : i ≠ j) :
    v i + v j ≤ ∑ k : Fin d, v k := by
  have hsub : ({i, j} : Finset (Fin d)) ⊆ 𝒢           := 𝒰                  _
  have hsum := 𝒥                                     (f := v) hsub (fun _ _ _ => 𝒬           _)
  rwa [𝒳               hij] at hsum

private lemma triple_wt_le {d : ℕ} (v : Fin d → ℕ) {k a b : Fin d}
    (hab : a ≠ b) (hka : k ≠ a) (hkb : k ≠ b) :
    (a.val + 2) * v a + (b.val + 2) * v b + (k.val + 2) * v k ≤ wt v := by
  have hsub : ({k, a, b} : Finset (Fin d)) ⊆ 𝒢           := 𝒰                  _
  have hsum := 𝒥                                     (f := fun m : Fin d => (m.val + 2) * v m)
    hsub (fun _ _ _ => 𝒬           _)
  have hk_not : k ∉ ({a, b} : Finset (Fin d)) := by simp [hka, hkb]
  rw [𝓒                 hk_not, 𝒳               hab] at hsum
  change (a.val + 2) * v a + (b.val + 2) * v b + (k.val + 2) * v k ≤ ∑ m_ : Fin d, (m_.val + 2) * v m_
  omega

private lemma Vnat_finite (d : ℕ) : (Vnat d).Finite := by
  have hsub : Vnat d ⊆ Set.pi Set.univ (fun _ : Fin d => Set.Iic (d + 1)) := by
    intro v hv j _
    have h1 : (j.val + 2) * v j ≤ wt v :=
      𝒩                    (f := fun k : Fin d => (k.val + 2) * v k)
        (fun _ _ => 𝒬           _) (𝒞               j)
    have h2 : v j ≤ (j.val + 2) * v j := Nat.le_mul_of_pos_left _ (by omega)
    exact le_trans h2 (le_trans h1 hv)
  exact (𝔏             fun _ => Set.finite_Iic (d + 1)).subset hsub

private lemma Vset_finite (d : ℕ) : (Vset d).Finite :=
  (Vnat_finite d).image toR

private lemma zero_mem_Vnat (d : ℕ) : (0 : Fin d → ℕ) ∈ Vnat d := by
  simp [Vnat, wt_zero]

private lemma single_mem_Vnat {d : ℕ} (j : Fin d) : Pi.single j 1 ∈ Vnat d := by
  change wt (Pi.single j 1) ≤ d + 1
  rw [wt_single]; omega

private lemma zero_mem_K (d : ℕ) : (0 : Fin d → ℝ) ∈ K d :=
  subset_convexHull ℝ _ ⟨0, zero_mem_Vnat d, toR_zero⟩

private lemma single_mem_K {d : ℕ} (j : Fin d) : Pi.single j (1 : ℝ) ∈ K d :=
  subset_convexHull ℝ _ ⟨Pi.single j 1, single_mem_Vnat j, by simpa using toR_single j 1⟩

private lemma K_nonneg {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ K d) (j : Fin d) : 0 ≤ x j := by
  have hsub : K d ⊆ {y : Fin d → ℝ | ∀ k, 0 ≤ y k} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨v, _, rfl⟩ k; exact 𝓇               _
    · intro u hu v hv a b ha hb _ k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hu k)) (mul_nonneg hb (hv k))
  exact hsub hx j

/-! #### Linear map T_lin and affine inverse S_aff between P_{d+1} and K d -/

private def T_lin (d : ℕ) : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x j :=
    if h : j.val + 1 < d then x j.succ - x ⟨j.val + 2, by omega⟩
    else x ⟨d, by omega⟩
  map_add' x y := by
    ext j; by_cases h : j.val + 1 < d <;> (simp [h]; try ring)
  map_smul' c x := by
    ext j; by_cases h : j.val + 1 < d <;> (simp [h]; try ring)

private def S_lin (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) where
  toFun u i :=
    if i = 0 then
      - ∑ j : Fin d, ((j.val + 1 : ℕ) : ℝ) * u j
    else
      ∑ j ∈ 𝒢.filter           (fun j : Fin d => i.val - 1 ≤ j.val), u j
  map_add' u v := by
    ext i; by_cases hi : i = 0
    · simp only [hi, ↓reduceIte, Pi.add_apply, mul_add, 𝒵                     ]; ring
    · simp only [hi, ↓reduceIte, Pi.add_apply, 𝒵                     ]
  map_smul' c u := by
    ext i; by_cases hi : i = 0
    · simp only [hi, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        𝒸             , mul_neg, neg_inj]
      refine 𝒦                rfl fun j _ => by ring
    · simp only [hi, ↓reduceIte, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, 𝒸             ]

private def c0_vec (d : ℕ) : Fin (d + 1) → ℝ :=
  fun i => if i = 0 then ((d + 1 : ℕ) : ℝ) else 0

private def S_aff (d : ℕ) (u : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  S_lin d u + c0_vec d

private lemma T_lin_c0 (d : ℕ) : T_lin d (c0_vec d) = 0 := by
  ext j
  simp only [T_lin, LinearMap.coe_mk, AddHom.coe_mk, c0_vec, Pi.zero_apply]
  by_cases h : j.val + 1 < d
  · have h1 : j.succ ≠ (0 : Fin (d + 1)) := Fin.succ_ne_zero j
    have h2 : (⟨j.val + 2, by omega⟩ : Fin (d + 1)) ≠ 0 := by
      intro he; have := congr_arg Fin.val he; simp at this
    simp [h, h1, h2]
  · have h3 : (⟨d, by omega⟩ : Fin (d + 1)) ≠ 0 := by
      intro he; have := congr_arg Fin.val he; simp at this; omega
    simp [h, h3]

private lemma T_lin_S_lin (d : ℕ) (u : Fin d → ℝ) : T_lin d (S_lin d u) = u := by
  ext j
  simp only [T_lin, S_lin, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : j.val + 1 < d
  · have h1 : j.succ ≠ (0 : Fin (d + 1)) := Fin.succ_ne_zero j
    have h2 : (⟨j.val + 2, by omega⟩ : Fin (d + 1)) ≠ 0 := by
      intro he; have := congr_arg Fin.val he; simp at this
    simp only [h, ↓reduceDIte, h1, h2, ↓reduceIte, Fin.val_succ, 𝔇                 ,
      show j.val + 2 - 1 = j.val + 1 by omega]
    have hsplit : 𝒢.filter           (fun k : Fin d => j.val ≤ k.val) =
        insert j (𝒢.filter           (fun k : Fin d => j.val + 1 ≤ k.val)) := by
      ext k; simp only [𝒜                , 𝒞              , true_and, 𝓌                ]
      constructor
      · intro hk
        by_cases hkj : k = j
        · left; exact hkj
        · right; have : k.val ≠ j.val := fun he => hkj (Fin.ext he); omega
      · rintro (rfl | hk) <;> omega
    rw [hsplit, 𝓒                 (by simp)]
    ring
  · have hj : j.val = d - 1 := by omega
    have h3 : (⟨d, by omega⟩ : Fin (d + 1)) ≠ 0 := by
      intro he; have := congr_arg Fin.val he; simp at this; omega
    simp only [h, ↓reduceDIte, h3, ↓reduceIte]
    have hfilt : 𝒢.filter           (fun k : Fin d => d - 1 ≤ k.val) = {j} := by
      ext k; simp only [𝒜                , 𝒞              , true_and, 𝒶                   ]
      constructor
      · intro hk; exact Fin.ext (by omega)
      · rintro rfl; omega
    rw [hfilt, 𝓔                   ]

private lemma T_lin_S_aff (d : ℕ) (u : Fin d → ℝ) : T_lin d (S_aff d u) = u := by
  rw [S_aff, map_add, T_lin_S_lin, T_lin_c0, add_zero]

private lemma sum_S_lin (d : ℕ) (u : Fin d → ℝ) : ∑ i : Fin (d + 1), S_lin d u i = 0 := by
  rw [Fin.sum_univ_succ]
  have h0 : S_lin d u 0 = - ∑ j : Fin d, ((j.val + 1 : ℕ) : ℝ) * u j := by
    simp [S_lin]
  rw [h0]
  have htail : ∑ k : Fin d, S_lin d u k.succ =
      ∑ j : Fin d, ((j.val + 1 : ℕ) : ℝ) * u j := by
    have h1 : ∀ k : Fin d, S_lin d u k.succ =
        ∑ j : Fin d, if k.val ≤ j.val then u j else 0 := by
      intro k
      simp [S_lin, 𝓫                ]
    simp_rw [h1]
    rw [𝓅              ]
    refine 𝒦                rfl fun j _ => ?_
    rw [← 𝓫                , 𝔄               , nsmul_eq_mul]
    congr 1
    have hcard : (𝒢.filter           (fun k : Fin d => k.val ≤ j.val)).card = j.val + 1 := by
      have hbij : 𝒢.filter           (fun k : Fin d => k.val ≤ j.val) =
          (𝓎            (j.val + 1)).attach.image (fun x => ⟨x.1, by have := 𝓛.mp                x.2; omega⟩) := by
        ext k
        simp only [𝒜                , 𝒞              , true_and, 𝓈               ,
          𝔀                , true_and, Subtype.exists]
        constructor
        · intro hk; exact ⟨k.val, 𝓛.mpr                (by omega), Fin.ext rfl⟩
        · rintro ⟨m, hm, rfl⟩; exact 𝔊.mp               (𝓛.mp                hm)
      rw [hbij, 𝓯                              _ (fun a b h => Subtype.ext (congr_arg Fin.val h)),
        𝓿                 , 𝔩                ]
    rw [hcard]
  linarith

private lemma sum_S_aff (d : ℕ) (u : Fin d → ℝ) :
    ∑ i : Fin (d + 1), S_aff d u i = ((d + 1 : ℕ) : ℝ) := by
  simp only [S_aff, Pi.add_apply, 𝒵                     , sum_S_lin, zero_add]
  rw [Fin.sum_univ_succ]
  simp [c0_vec]

private lemma S_lin_T_lin_of_sum_zero {d : ℕ} {x : Fin (d + 1) → ℝ}
    (hsum : ∑ i : Fin (d + 1), x i = 0) : S_lin d (T_lin d x) = x := by
  have hsucc : ∀ k : Fin d, S_lin d (T_lin d x) k.succ = x k.succ := by
    intro k
    have haux : ∀ m : ℕ, ∀ (hm : m < d),
        S_lin d (T_lin d x) ⟨d - 1 - m + 1, by omega⟩ = x ⟨d - 1 - m + 1, by omega⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hne0 : (⟨d - 1 - 0 + 1, by omega⟩ : Fin (d + 1)) ≠ 0 := by
          intro he; have := congr_arg Fin.val he; simp at this
        simp only [S_lin, LinearMap.coe_mk, AddHom.coe_mk, hne0, ↓reduceIte,
          show d - 1 - 0 + 1 - 1 = d - 1 by omega]
        have hfilt : 𝒢.filter           (fun j : Fin d => d - 1 ≤ j.val) = {⟨d - 1, by omega⟩} := by
          ext j; simp only [𝒜                , 𝒞              , true_and, 𝒶                   ]
          exact ⟨fun hj => Fin.ext (by dsimp; omega), fun hj => by rw [hj]⟩
        rw [hfilt, 𝓔                   ]
        simp only [T_lin, LinearMap.coe_mk, AddHom.coe_mk,
          show ¬ (d - 1 + 1 < d) by omega, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      | succ m ih =>
        intro hm
        set idx : Fin d := ⟨d - 1 - (m + 1), by omega⟩
        have hidx_val : idx.val = d - 1 - (m + 1) := rfl
        have hidx_lt : idx.val + 1 < d := by omega
        have hfilt : 𝒢.filter           (fun j : Fin d => idx.val ≤ j.val) =
            insert idx (𝒢.filter           (fun j : Fin d => idx.val + 1 ≤ j.val)) := by
          ext j; simp only [𝒜                , 𝒞              , true_and, 𝓌                ]
          constructor
          · intro hj
            by_cases hji : j = idx
            · left; exact hji
            · right; have : j.val ≠ idx.val := fun h => hji (Fin.ext h); omega
          · rintro (rfl | hj) <;> omega
        have hprev := ih (by omega)
        have heq1 : (⟨d - 1 - m + 1, by omega⟩ : Fin (d + 1)) = ⟨idx.val + 2, by omega⟩ := by
          exact Fin.ext (by dsimp; omega)
        rw [heq1] at hprev
        have hne1 : (⟨d - 1 - (m + 1) + 1, by omega⟩ : Fin (d + 1)) ≠ 0 := by
          intro he; have := congr_arg Fin.val he; simp at this
        have hne2 : (⟨idx.val + 2, by omega⟩ : Fin (d + 1)) ≠ 0 := by
          intro he; have := congr_arg Fin.val he; simp at this
        simp only [S_lin, LinearMap.coe_mk, AddHom.coe_mk, hne1, ↓reduceIte,
          show d - 1 - (m + 1) + 1 - 1 = idx.val by omega]
        rw [hfilt, 𝓒                 (by simp)]
        have hprev' : ∑ j ∈ 𝒢.filter           (fun j : Fin d => idx.val + 1 ≤ j.val),
            T_lin d x j = x ⟨idx.val + 2, by omega⟩ := by
          simpa only [S_lin, LinearMap.coe_mk, AddHom.coe_mk, hne2, ↓reduceIte,
            show idx.val + 2 - 1 = idx.val + 1 by omega] using hprev
        rw [hprev']
        simp only [T_lin, LinearMap.coe_mk, AddHom.coe_mk, hidx_lt, ↓reduceDIte]
        have heq2 : idx.succ = ⟨d - 1 - (m + 1) + 1, by omega⟩ := Fin.ext (by simp [idx])
        rw [heq2]; ring
    have huse := haux (d - 1 - k.val) (by omega)
    have hidx : (⟨d - 1 - (d - 1 - k.val) + 1, by omega⟩ : Fin (d + 1)) = k.succ := by
      ext; simp; omega
    rwa [hidx] at huse
  ext i
  refine Fin.cases ?_ hsucc i
  have h1 := sum_S_lin d (T_lin d x)
  rw [Fin.sum_univ_succ] at h1 hsum
  have htail : ∑ k : Fin d, S_lin d (T_lin d x) k.succ = ∑ k : Fin d, x k.succ :=
    𝒦                rfl fun k _ => hsucc k
  linarith

private lemma S_aff_T_lin_of_sum {d : ℕ} {x : Fin (d + 1) → ℝ}
    (hsum : ∑ i : Fin (d + 1), x i = ((d + 1 : ℕ) : ℝ)) : S_aff d (T_lin d x) = x := by
  have hz : ∑ i : Fin (d + 1), (x - c0_vec d) i = 0 := by
    simp only [Pi.sub_apply, 𝒴                     , hsum]
    have hc : ∑ i : Fin (d + 1), c0_vec d i = ((d + 1 : ℕ) : ℝ) := by
      rw [Fin.sum_univ_succ]; simp [c0_vec]
    linarith
  have h1 := S_lin_T_lin_of_sum_zero hz
  rw [map_sub, T_lin_c0, sub_zero] at h1
  rw [S_aff, h1, sub_add_cancel]

private lemma partitionPoints_sum {d : ℕ} {x : Fin (d + 1) → ℝ}
    (hx : x ∈ partitionPoints (d + 1)) : ∑ i : Fin (d + 1), x i = ((d + 1 : ℕ) : ℝ) := by
  rcases hx with ⟨l, _, hsum, rfl⟩
  simpa [𝓘           ] using congr_arg (Nat.cast (R := ℝ)) hsum

private lemma polytope_sum {d : ℕ} {x : Fin (d + 1) → ℝ}
    (hx : x ∈ polytope (d + 1)) : ∑ i : Fin (d + 1), x i = ((d + 1 : ℕ) : ℝ) := by
  have hsub : polytope (d + 1) ⊆ {y : Fin (d + 1) → ℝ | ∑ i, y i = ((d + 1 : ℕ) : ℝ)} := by
    refine convexHull_min (fun y hy => partitionPoints_sum hy) ?_
    intro u hu v hv a b _ _ hab
    change ∑ i, u i = ((d + 1 : ℕ) : ℝ) at hu
    change ∑ i, v i = ((d + 1 : ℕ) : ℝ) at hv
    change ∑ i, (a • u + b • v) i = ((d + 1 : ℕ) : ℝ)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      𝒵                     , ← 𝒸             ]
    rw [hu, hv]; nlinarith
  exact hsub hx

private lemma T_lin_image_partitionPoints (d : ℕ) :
    T_lin d '' partitionPoints (d + 1) = Vset d := by
  apply Subset.antisymm
  · rintro _ ⟨x, ⟨l, hant, hsum, rfl⟩, rfl⟩
    let v : Fin d → ℕ := fun j =>
      if h : j.val + 1 < d then l j.succ - l ⟨j.val + 2, by omega⟩ else l ⟨d, by omega⟩
    have hv_eq : toR v = T_lin d (fun i => (l i : ℝ)) := by
      ext j
      simp only [toR, v, T_lin, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs with h
      · have hle : l ⟨j.val + 2, by omega⟩ ≤ l j.succ :=
          hant (show j.succ ≤ ⟨j.val + 2, by omega⟩ by simp [Fin.le_def])
        exact 𝓃            hle
      · rfl
    have hsumR : ∑ i : Fin (d + 1), (l i : ℝ) = ((d + 1 : ℕ) : ℝ) := by exact_mod_cast hsum
    have hS : S_aff d (toR v) = fun i => (l i : ℝ) := by
      rw [hv_eq]; exact S_aff_T_lin_of_sum hsumR
    have hwt : wt v ≤ d + 1 := by
      have h0 := congr_fun hS 0
      by_cases hd0 : d = 0
      · subst hd0; simp [wt]
      · have h0' : ((d + 1 : ℕ) : ℝ) - ∑ j : Fin d, ((j.val + 1 : ℕ) : ℝ) * (v j : ℝ) = (l 0 : ℝ) := by
          simp only [S_aff, S_lin, c0_vec, toR, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
            ↓reduceIte] at h0
          linarith
        have h1' : ∑ j : Fin d, (v j : ℝ) = (l ⟨1, by omega⟩ : ℝ) := by
          have h1eq := congr_fun hS ⟨1, by omega⟩
          have h1ne : (⟨1, by omega⟩ : Fin (d + 1)) ≠ 0 := by
            intro he; have := congr_arg Fin.val he; simp at this
          simp only [S_aff, S_lin, c0_vec, toR, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
            h1ne, ↓reduceIte, add_zero, Nat.sub_self, 𝒬          , 𝔥                 ] at h1eq
          exact h1eq
        have hle01 : (l ⟨1, by omega⟩ : ℝ) ≤ (l 0 : ℝ) := by
          exact_mod_cast hant (show (0 : Fin (d + 1)) ≤ (⟨1, by omega⟩ : Fin (d + 1)) by simp)
        have hwtR : (wt v : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
          have hwt_eq : (wt v : ℝ) =
              ∑ j : Fin d, ((j.val + 1 : ℕ) : ℝ) * (v j : ℝ) + ∑ j : Fin d, (v j : ℝ) := by
            simp only [wt, 𝓘           , 𝓱           , 𝓦           , 𝔍             ,
              ← 𝒵                     ]
            refine 𝒦                rfl fun j _ => by push_cast; ring
          linarith
        exact_mod_cast hwtR
    exact ⟨v, hwt, hv_eq⟩
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨S_aff d (toR v), ?_, T_lin_S_aff d (toR v)⟩
    let l : Fin (d + 1) → ℕ := fun i =>
      if i = 0 then
        (d + 1) - ∑ j : Fin d, (j.val + 1) * v j
      else
        ∑ j ∈ 𝒢.filter           (fun j : Fin d => i.val - 1 ≤ j.val), v j
    have hsum_part : ∑ j : Fin d, (j.val + 1) * v j + ∑ j : Fin d, v j = wt v := by
      simp only [wt, ← 𝒵                     ]
      refine 𝒦                rfl fun j _ => by ring
    have hsum_le : ∑ j : Fin d, (j.val + 1) * v j ≤ d + 1 := by
      have : wt v ≤ d + 1 := hv; omega
    have hl_eq : S_aff d (toR v) = fun i => (l i : ℝ) := by
      ext i
      by_cases hi : i = 0
      · simp only [S_aff, S_lin, c0_vec, toR, l, hi, ↓reduceIte, Pi.add_apply,
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [𝓃            hsum_le]
        push_cast; ring
      · simp only [S_aff, S_lin, c0_vec, toR, l, hi, ↓reduceIte, Pi.add_apply,
          LinearMap.coe_mk, AddHom.coe_mk, add_zero, 𝓘           ]
    refine ⟨l, ?_, ?_, hl_eq⟩
    · intro i j hij
      by_cases hi : i = 0
      · by_cases hj : j = 0
        · subst hi; subst hj; exact le_rfl
        · simp only [l, hi, hj, ↓reduceIte]
          have hsub_sum : ∑ k ∈ 𝒢.filter           (fun k : Fin d => j.val - 1 ≤ k.val), v k ≤
              ∑ k : Fin d, v k :=
            𝔚                                (fun _ => 𝒬           _)
          have : wt v ≤ d + 1 := hv
          omega
      · have hj : j ≠ 0 := by
          intro hj0; subst hj0; exact hi (Fin.ext (Nat.eq_zero_of_le_zero hij))
        simp only [l, hi, hj, ↓reduceIte]
        refine 𝒥                                     ?_ (fun _ _ _ => 𝒬           _)
        intro k hk
        simp only [𝒜                , 𝒞              , true_and] at hk ⊢
        have : i.val ≤ j.val := hij; omega
    · have hsumR : ∑ i : Fin (d + 1), (l i : ℝ) = ((d + 1 : ℕ) : ℝ) := by
        simpa [← hl_eq] using sum_S_aff d (toR v)
      exact_mod_cast hsumR

private lemma T_lin_image_polytope (d : ℕ) : T_lin d '' polytope (d + 1) = K d := by
  rw [polytope, K, ← T_lin_image_partitionPoints d]
  exact (T_lin d).image_convexHull (partitionPoints (d + 1))

private lemma S_aff_image_K (d : ℕ) : S_aff d '' K d = polytope (d + 1) := by
  rw [← T_lin_image_polytope d]
  ext x
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rwa [S_aff_T_lin_of_sum (polytope_sum hy)]
  · intro hx
    exact ⟨T_lin d x, ⟨x, hx, rfl⟩, S_aff_T_lin_of_sum (polytope_sum hx)⟩

private lemma vectorSpan_image_T_lin {d : ℕ} (F : Set (Fin (d + 1) → ℝ)) :
    vectorSpan ℝ (T_lin d '' F) = Submodule.map (T_lin d) (vectorSpan ℝ F) := by
  rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]
  congr 1
  ext w
  simp only [mem_image, mem_vsub, vsub_eq_sub]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, map_sub (T_lin d) a b⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨T_lin d a, ⟨a, ha, rfl⟩, T_lin d b, ⟨b, hb, rfl⟩, (map_sub (T_lin d) a b).symm⟩

private lemma finrank_vectorSpan_T_lin {d : ℕ} {F : Set (Fin (d + 1) → ℝ)}
    (hF : F ⊆ polytope (d + 1)) :
    Module.finrank ℝ (vectorSpan ℝ (T_lin d '' F)) = Module.finrank ℝ (vectorSpan ℝ F) := by
  rw [vectorSpan_image_T_lin]
  have hinj : 𝓸         (T_lin d) (vectorSpan ℝ F : Set (Fin (d + 1) → ℝ)) := by
    have hsum0 : ∀ w ∈ vectorSpan ℝ F, ∑ i : Fin (d + 1), w i = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨a, ha, b, hb, rfl⟩
        simp only [vsub_eq_sub, Pi.sub_apply, 𝒴                     ,
          polytope_sum (hF ha), polytope_sum (hF hb), sub_self]
      · simp
      · intro x y _ _ hx hy; simp [𝒵                     , hx, hy]
      · intro c x _ hx; simp [← 𝒸             , hx]
    intro x hx y hy hxy
    have hsub : T_lin d (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hsum_sub : ∑ i, (x - y) i = 0 := by
      simp [𝒴                     , hsum0 x hx, hsum0 y hy]
    have := S_lin_T_lin_of_sum_zero hsum_sub
    rw [hsub, map_zero] at this
    exact sub_eq_zero.mp this.symm
  let e : (vectorSpan ℝ F) ≃ₗ[ℝ] Submodule.map (T_lin d) (vectorSpan ℝ F) :=
    LinearEquiv.ofBijective
      ((T_lin d).restrict (p := vectorSpan ℝ F) (q := Submodule.map (T_lin d) (vectorSpan ℝ F))
        (fun x hx => Submodule.mem_map_of_mem hx))
      ⟨fun a b hab => Subtype.ext (hinj a.2 b.2 (congr_arg Subtype.val hab)),
       fun ⟨y, x, hx, hxy⟩ => ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  exact e.finrank_eq.symm

private lemma isExposed_T_lin_iff {d : ℕ} {F : Set (Fin (d + 1) → ℝ)}
    (hF : F ⊆ polytope (d + 1)) :
    IsExposed ℝ (polytope (d + 1)) F ↔ IsExposed ℝ (K d) (T_lin d '' F) := by
  let Tclm : (Fin (d + 1) → ℝ) →L[ℝ] (Fin d → ℝ) := (T_lin d).toContinuousLinearMap
  let Sclm : (Fin d → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) := (S_lin d).toContinuousLinearMap
  constructor
  · intro hexp hne
    obtain ⟨_, x, hxF, rfl⟩ := hne
    obtain ⟨L, hL⟩ := hexp ⟨x, hxF⟩
    refine ⟨L.comp Sclm, ?_⟩
    ext u
    simp only [mem_image, mem_ofPred_eq, ContinuousLinearMap.comp_apply]
    constructor
    · rintro ⟨a, haF, rfl⟩
      rw [hL] at haF
      refine ⟨by rw [← T_lin_image_polytope]; exact ⟨a, haF.1, rfl⟩, fun v hv => ?_⟩
      rw [← T_lin_image_polytope] at hv
      rcases hv with ⟨b, hbP, rfl⟩
      have h1 : S_aff d (T_lin d b) = b := S_aff_T_lin_of_sum (polytope_sum hbP)
      have h2 : S_aff d (T_lin d a) = a := S_aff_T_lin_of_sum (polytope_sum haF.1)
      have hle := haF.2 b hbP
      rw [← h1, ← h2, S_aff, S_aff, map_add, map_add] at hle
      exact le_of_add_le_add_right hle
    · rintro ⟨huK, hmax⟩
      refine ⟨S_aff d u, ?_, T_lin_S_aff d u⟩
      rw [hL]
      have huP : S_aff d u ∈ polytope (d + 1) := by
        rw [← S_aff_image_K]; exact ⟨u, huK, rfl⟩
      refine ⟨huP, fun b hbP => ?_⟩
      have h1 : S_aff d (T_lin d b) = b := S_aff_T_lin_of_sum (polytope_sum hbP)
      have hle := hmax (T_lin d b) (by rw [← T_lin_image_polytope]; exact ⟨b, hbP, rfl⟩)
      rw [← h1, S_aff, S_aff, map_add, map_add]
      exact add_le_add_left hle _
  · intro hexp hne
    obtain ⟨L, hL⟩ := hexp (hne.image (T_lin d))
    refine ⟨L.comp Tclm, ?_⟩
    ext a
    simp only [mem_ofPred_eq, ContinuousLinearMap.comp_apply]
    constructor
    · intro haF
      have haP := hF haF
      have hmem : T_lin d a ∈ T_lin d '' F := ⟨a, haF, rfl⟩
      rw [hL] at hmem
      refine ⟨haP, fun b hbP => hmem.2 (T_lin d b) ?_⟩
      rw [← T_lin_image_polytope]; exact ⟨b, hbP, rfl⟩
    · rintro ⟨haP, hmax⟩
      have hmem : T_lin d a ∈ T_lin d '' F := by
        rw [hL]
        refine ⟨by rw [← T_lin_image_polytope]; exact ⟨a, haP, rfl⟩, fun v hv => ?_⟩
        rw [← T_lin_image_polytope] at hv
        rcases hv with ⟨b, hbP, rfl⟩
        exact hmax b hbP
      rcases hmem with ⟨b, hbF, hba⟩
      have heq : b = a := by
        have h1 := S_aff_T_lin_of_sum (polytope_sum (hF hbF))
        have h2 := S_aff_T_lin_of_sum (polytope_sum haP)
        rw [← h1, hba, h2]
      rwa [← heq]

private lemma f_eq_K_ncard (d i : ℕ) :
    f (d + 1) i = {G : Set (Fin d → ℝ) | IsExposed ℝ (K d) G ∧ G.Nonempty ∧
      Module.finrank ℝ (vectorSpan ℝ G) = i}.ncard := by
  rw [f]
  symm
  refine Set.ncard_congr (fun G _ => S_aff d '' G) ?_ ?_ ?_
  · rintro G ⟨hexp, hne, hdim⟩
    have hsubG : G ⊆ K d := hexp.subset
    have hsubS : S_aff d '' G ⊆ polytope (d + 1) := by
      rw [← S_aff_image_K]; exact image_mono hsubG
    have hcomp : (T_lin d : (Fin (d + 1) → ℝ) → (Fin d → ℝ)) ∘ S_aff d = id :=
      funext (T_lin_S_aff d)
    have hTS : T_lin d '' (S_aff d '' G) = G := by
      rw [← image_comp, hcomp, image_id]
    refine ⟨(isExposed_T_lin_iff hsubS).mpr (by rwa [hTS]), hne.image _, ?_⟩
    rw [← finrank_vectorSpan_T_lin hsubS, hTS, hdim]
  · rintro G1 G2 _ _ hEq
    have hcomp : (T_lin d : (Fin (d + 1) → ℝ) → (Fin d → ℝ)) ∘ S_aff d = id :=
      funext (T_lin_S_aff d)
    have h1 : T_lin d '' (S_aff d '' G1) = G1 := by rw [← image_comp, hcomp, image_id]
    have h2 : T_lin d '' (S_aff d '' G2) = G2 := by rw [← image_comp, hcomp, image_id]
    rw [← h1, hEq, h2]
  · rintro F ⟨hexp, hne, hdim⟩
    have hsubF := hexp.subset
    refine ⟨T_lin d '' F, ⟨(isExposed_T_lin_iff hsubF).mp hexp, hne.image _,
      by rw [finrank_vectorSpan_T_lin hsubF, hdim]⟩, ?_⟩
    ext x
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨a, haF, rfl⟩, rfl⟩
      rwa [S_aff_T_lin_of_sum (polytope_sum (hsubF haF))]
    · intro hxF
      exact ⟨T_lin d x, ⟨x, hxF, rfl⟩, S_aff_T_lin_of_sum (polytope_sum (hsubF hxF))⟩

/-! ### Section 3: Polytope geometry of K d and Finset rewrite of hPoly (d + 1) -/

private lemma K_le_of_Vnat_le {d : ℕ} {l : Fin d → ℝ} {C : ℝ}
    (h : ∀ v ∈ Vnat d, dot l (toR v) ≤ C) : ∀ x ∈ K d, dot l x ≤ C := by
  have hsub : K d ⊆ {x : Fin d → ℝ | dot l x ≤ C} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩; exact h v hv
    · intro x hx y hy a b ha hb hab
      change dot l x ≤ C at hx
      change dot l y ≤ C at hy
      change dot l (a • x + b • y) ≤ C
      rw [dot_add, dot_smul, dot_smul]
      calc a * dot l x + b * dot l y ≤ a * C + b * C :=
            add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
        _ = C := by linear_combination C * hab
  exact fun x hx => hsub hx

private lemma K_eq_of_Vnat_eq {d : ℕ} {S : Set (Fin d → ℝ)} {l : Fin d → ℝ} {C : ℝ}
    (h : ∀ x ∈ S, dot l x = C) : ∀ x ∈ convexHull ℝ S, dot l x = C := by
  have hsub : convexHull ℝ S ⊆ {x : Fin d → ℝ | dot l x = C} := by
    refine convexHull_min h ?_
    intro x hx y hy a b _ _ hab
    change dot l x = C at hx
    change dot l y = C at hy
    change dot l (a • x + b • y) = C
    rw [dot_add, dot_smul, dot_smul, hx, hy]
    linear_combination C * hab
  exact fun x hx => hsub hx

private lemma dot_eq_exposed_isExposed {d : ℕ} (l : Fin d → ℝ) (C : ℝ)
    (hle : ∀ v ∈ Vnat d, dot l (toR v) ≤ C) :
    IsExposed ℝ (K d) {x ∈ K d | dot l x = C} := by
  intro ⟨x0, hx0K, hx0eq⟩
  refine ⟨dotCLM l, ?_⟩
  ext x
  simp only [mem_ofPred_eq, dotCLM_apply]
  constructor
  · rintro ⟨hxK, hxeq⟩
    exact ⟨hxK, fun y hyK => hxeq.symm ▸ K_le_of_Vnat_le hle y hyK⟩
  · rintro ⟨hxK, hmax⟩
    refine ⟨hxK, le_antisymm (K_le_of_Vnat_le hle x hxK) ?_⟩
    rw [← hx0eq]; exact hmax x0 hx0K

private lemma exposed_exists_dot {d : ℕ} {F : Set (Fin d → ℝ)}
    (hexp : IsExposed ℝ (K d) F) (hne : F.Nonempty) :
    ∃ (l : Fin d → ℝ) (C : ℝ), (∀ v ∈ Vnat d, dot l (toR v) ≤ C) ∧
      F = {x ∈ K d | dot l x = C} := by
  obtain ⟨L, hL⟩ := hexp hne
  obtain ⟨l, hl⟩ := strongDual_eq_dot L
  obtain ⟨x0, hx0⟩ := hne
  have hx0' : x0 ∈ K d ∧ ∀ y ∈ K d, dot l y ≤ dot l x0 := by
    rw [hL] at hx0; exact ⟨hx0.1, fun y hy => by simpa [hl] using hx0.2 y hy⟩
  refine ⟨l, dot l x0, fun v hv => hx0'.2 (toR v) (subset_convexHull ℝ _ ⟨v, hv, rfl⟩), ?_⟩
  rw [hL]
  ext x
  simp only [mem_ofPred_eq, hl]
  constructor
  · rintro ⟨hxK, hmax⟩
    exact ⟨hxK, le_antisymm (hx0'.2 x hxK) (hmax x0 hx0'.1)⟩
  · rintro ⟨hxK, hxeq⟩
    exact ⟨hxK, fun y hyK => hxeq.symm ▸ hx0'.2 y hyK⟩

private lemma exposed_eq_convexHull_inter_Vset {d : ℕ} {F : Set (Fin d → ℝ)}
    (hexp : IsExposed ℝ (K d) F) (hne : F.Nonempty) :
    F = convexHull ℝ (Vset d ∩ F) := by
  obtain ⟨l, C, hle, rfl⟩ := exposed_exists_dot hexp hne
  apply Subset.antisymm
  · set A : Set (Fin d → ℝ) :=
      {x : Fin d → ℝ | dot l x < C} ∪ convexHull ℝ (Vset d ∩ {x ∈ K d | dot l x = C})
    have hA_le : ∀ x ∈ A, dot l x ≤ C := by
      rintro x (hx | hx)
      · exact le_of_lt hx
      · exact le_of_eq (K_eq_of_Vnat_eq (fun y hy => hy.2.2) x hx)
    have hA_conv : Convex ℝ A := by
      intro x hx y hy a b ha hb hab
      by_cases ha0 : a = 0
      · subst ha0; have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy
      · by_cases hb0 : b = 0
        · subst hb0; have ha1 : a = 1 := by linarith
          subst ha1; simpa using hx
        · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
          by_cases hxlt : dot l x < C
          · left
            change dot l (a • x + b • y) < C
            rw [dot_add, dot_smul, dot_smul]
            have hyle := hA_le y hy
            calc a * dot l x + b * dot l y < a * C + b * C :=
                  add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxlt hap)
                    (mul_le_mul_of_nonneg_left hyle hb)
              _ = C := by linear_combination C * hab
          · by_cases hylt : dot l y < C
            · left
              change dot l (a • x + b • y) < C
              rw [dot_add, dot_smul, dot_smul]
              have hxle := hA_le x hx
              calc a * dot l x + b * dot l y < a * C + b * C :=
                    add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hxle ha)
                      (mul_lt_mul_of_pos_left hylt hbp)
                _ = C := by linear_combination C * hab
            · right
              have hx' : x ∈ convexHull ℝ (Vset d ∩ {x ∈ K d | dot l x = C}) :=
                hx.resolve_left hxlt
              have hy' : y ∈ convexHull ℝ (Vset d ∩ {x ∈ K d | dot l x = C}) :=
                hy.resolve_left hylt
              exact convex_convexHull ℝ _ hx' hy' ha hb hab
    have hK_sub : K d ⊆ A := by
      refine convexHull_min ?_ hA_conv
      rintro _ ⟨v, hv, rfl⟩
      rcases lt_or_eq_of_le (hle v hv) with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr (subset_convexHull ℝ _ ⟨⟨v, hv, rfl⟩,
          subset_convexHull ℝ _ ⟨v, hv, rfl⟩, heq⟩)
    intro x ⟨hxK, hxeq⟩
    exact (hK_sub hxK).resolve_left (show ¬ dot l x < C by linarith)
  · refine convexHull_min inter_subset_right ?_
    intro x ⟨hxK, hxeq⟩ y ⟨hyK, hyeq⟩ a b ha hb hab
    refine ⟨convex_convexHull ℝ _ hxK hyK ha hb hab, ?_⟩
    rw [dot_add, dot_smul, dot_smul, hxeq, hyeq]
    linear_combination C * hab

private def Vface {d : ℕ} (F : Set (Fin d → ℝ)) : Set (Fin d → ℕ) :=
  {v ∈ Vnat d | toR v ∈ F}

private lemma toR_image_Vface {d : ℕ} (F : Set (Fin d → ℝ)) :
    toR '' Vface F = Vset d ∩ F := by
  ext x
  simp only [mem_image, Vface, mem_ofPred_eq, mem_inter_iff, Vset]
  constructor
  · rintro ⟨v, ⟨hv, hvF⟩, rfl⟩; exact ⟨⟨v, hv, rfl⟩, hvF⟩
  · rintro ⟨⟨v, hv, rfl⟩, hvF⟩; exact ⟨v, ⟨hv, hvF⟩, rfl⟩

private lemma exposed_eq_convexHull_Vface {d : ℕ} {F : Set (Fin d → ℝ)}
    (hexp : IsExposed ℝ (K d) F) (hne : F.Nonempty) :
    F = convexHull ℝ (toR '' Vface F) := by
  rw [toR_image_Vface]; exact exposed_eq_convexHull_inter_Vset hexp hne

private lemma Vface_nonempty {d : ℕ} {F : Set (Fin d → ℝ)}
    (hexp : IsExposed ℝ (K d) F) (hne : F.Nonempty) : (Vface F).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hF := exposed_eq_convexHull_Vface hexp hne
  rw [hemp, image_empty, convexHull_empty] at hF
  exact hne.ne_empty hF

private lemma exposed_eq_of_Vface_eq {d : ℕ} {F1 F2 : Set (Fin d → ℝ)}
    (h1 : IsExposed ℝ (K d) F1) (h1ne : F1.Nonempty)
    (h2 : IsExposed ℝ (K d) F2) (h2ne : F2.Nonempty)
    (heq : Vface F1 = Vface F2) : F1 = F2 := by
  rw [exposed_eq_convexHull_Vface h1 h1ne, exposed_eq_convexHull_Vface h2 h2ne, heq]

private lemma vectorSpan_convexHull_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Set E) : vectorSpan ℝ (convexHull ℝ s) = vectorSpan ℝ s := by
  apply le_antisymm
  · rcases s.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
    · simp
    · have hsub : convexHull ℝ s ⊆ {x | x - p0 ∈ vectorSpan ℝ s} := by
        refine convexHull_min (fun x hx => vsub_mem_vectorSpan ℝ hx hp0) ?_
        intro x hx y hy a b _ _ hab
        change (a • x + b • y) - p0 ∈ vectorSpan ℝ s
        have heq : (a • x + b • y) - p0 = a • (x - p0) + b • (y - p0) := by
          calc (a • x + b • y) - p0
              = (a • x + b • y) - (a + b) • p0 := by rw [hab, one_smul]
            _ = a • (x - p0) + b • (y - p0) := by rw [add_smul, smul_sub, smul_sub]; abel
        rw [heq]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hy)
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      change x - y ∈ vectorSpan ℝ s
      have heq : x - y = (x - p0) - (y - p0) := by abel
      rw [heq]
      exact Submodule.sub_mem _ (hsub hx) (hsub hy)
  · exact vectorSpan_mono ℝ (subset_convexHull ℝ s)

private lemma vectorSpan_exposed_eq_Vface {d : ℕ} {F : Set (Fin d → ℝ)}
    (hexp : IsExposed ℝ (K d) F) (hne : F.Nonempty) :
    vectorSpan ℝ F = vectorSpan ℝ (toR '' Vface F) := by
  conv_lhs => rw [exposed_eq_convexHull_Vface hexp hne]
  exact vectorSpan_convexHull_eq _

private lemma finrank_K (d : ℕ) : Module.finrank ℝ (vectorSpan ℝ (K d)) = d := by
  have htop : vectorSpan ℝ (K d) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ j : Fin d, x j • (Pi.single j (1 : ℝ) - 0) := by
      ext k; simp [𝒪               , Pi.single_apply]
    rw [hx]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact vsub_mem_vectorSpan ℝ (single_mem_K j) (zero_mem_K d)
  rw [htop, finrank_top, Module.finrank_fin_fun]

private lemma finrank_lt_of_ne_K {d : ℕ} {F : Set (Fin d → ℝ)}
    (hexp : IsExposed ℝ (K d) F) (hne : F.Nonempty) (hneq : F ≠ K d) :
    Module.finrank ℝ (vectorSpan ℝ F) < d := by
  obtain ⟨l, C, hle, rfl⟩ := exposed_exists_dot hexp hne
  have hker : vectorSpan ℝ {x ∈ K d | dot l x = C} ≤ LinearMap.ker (dotLM l) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    change dot l (x - y) = 0
    have : dot l (x - y) = dot l x - dot l y := (dotLM l).map_sub x y
    rw [this, hx.2, hy.2, sub_self]
  have hlne : dotLM l ≠ 0 := by
    intro hl0
    apply hneq
    ext x
    simp only [mem_ofPred_eq, and_iff_left_iff_imp]
    intro hxK
    obtain ⟨x0, _, hx0eq⟩ := hne
    have h1 : dot l x = 0 := congr_fun (congr_arg DFunLike.coe hl0) x
    have h2 : dot l x0 = 0 := congr_fun (congr_arg DFunLike.coe hl0) x0
    linarith
  have hker_lt : LinearMap.ker (dotLM l) ≠ ⊤ := by
    intro htop
    apply hlne
    apply LinearMap.ext
    intro x
    have : x ∈ LinearMap.ker (dotLM l) := htop.symm ▸ trivial
    exact this
  have hdim_lt : Module.finrank ℝ (LinearMap.ker (dotLM l)) < d := by
    have := Submodule.finrank_lt hker_lt
    rwa [Module.finrank_fin_fun] at this
  exact lt_of_le_of_lt (Submodule.finrank_mono hker) hdim_lt

private def Kexp (d : ℕ) : Set (Set (Fin d → ℝ)) :=
  {F | IsExposed ℝ (K d) F ∧ F.Nonempty ∧ F ≠ K d}

private lemma Kexp_finite (d : ℕ) : (Kexp d).Finite := by
  have hfin : (Set.powerset (Vnat d)).Finite := (Vnat_finite d).powerset
  refine 𝔐                          (f := Vface) ?_ ?_
  · exact hfin.subset (fun _ ⟨F, _, hF⟩ => by rw [← hF]; exact fun v hv => hv.1)
  · intro F1 h1 F2 h2 hEq
    exact exposed_eq_of_Vface_eq h1.1 h1.2.1 h2.1 h2.2.1 hEq

private lemma hPoly_eq_sum_Kexp (d : ℕ) :
    hPoly (d + 1) = (X - 1) ^ d +
      ∑ F ∈ (Kexp_finite d).toFinset,
        (X - 1) ^ (d - 1 - Module.finrank ℝ (vectorSpan ℝ F)) := by
  rw [hPoly]
  simp only [𝔇                 ]
  congr 1
  have hterm : ∀ i ∈ 𝓼          1 (d + 1),
      (f (d + 1) (i - 1) : ℤ[X]) * (X - 1) ^ (d - i) =
      ∑ F ∈ (Kexp_finite d).toFinset.filter
          (fun F => Module.finrank ℝ (vectorSpan ℝ F) = i - 1),
        (X - 1) ^ (d - 1 - Module.finrank ℝ (vectorSpan ℝ F)) := by
    intro i hi
    have hi1 : 1 ≤ i := (𝓍.mp              hi).1
    have hid : i ≤ d := 𝔊.mp               (𝓍.mp              hi).2
    have hset : {G : Set (Fin d → ℝ) | IsExposed ℝ (K d) G ∧ G.Nonempty ∧
        Module.finrank ℝ (vectorSpan ℝ G) = i - 1} =
        (((Kexp_finite d).toFinset.filter
          (fun F => Module.finrank ℝ (vectorSpan ℝ F) = i - 1) : Finset _) : Set _) := by
      ext G
      simp only [mem_ofPred_eq, 𝒷             , 𝒜                , 𝓀                      , Kexp]
      constructor
      · rintro ⟨hexp, hne, hdim⟩
        refine ⟨⟨hexp, hne, ?_⟩, hdim⟩
        intro hGK; subst hGK; rw [finrank_K] at hdim; omega
      · rintro ⟨⟨hexp, hne, _⟩, hdim⟩
        exact ⟨hexp, hne, hdim⟩
    rw [f_eq_K_ncard, hset, Set.ncard_coe_finset]
    have hcongr : ∑ F ∈ (Kexp_finite d).toFinset.filter
          (fun F => Module.finrank ℝ (vectorSpan ℝ F) = i - 1),
        (X - 1 : ℤ[X]) ^ (d - 1 - Module.finrank ℝ (vectorSpan ℝ F)) =
        ∑ _F ∈ (Kexp_finite d).toFinset.filter
          (fun F => Module.finrank ℝ (vectorSpan ℝ F) = i - 1),
        (X - 1 : ℤ[X]) ^ (d - i) := by
      refine 𝒦                rfl fun F hF => ?_
      rw [(𝒜.mp                 hF).2]
      congr 1; omega
    rw [hcongr, 𝔄               , nsmul_eq_mul]
  rw [𝒦                rfl hterm]
  rw [← 𝓾                 ]
  · congr 1
    ext F
    simp only [𝓩                 , 𝓍             , 𝒜                , 𝓀                      ]
    constructor
    · rintro ⟨i, _, hF, _⟩; exact hF
    · intro hF
      have hlt := finrank_lt_of_ne_K hF.1 hF.2.1 hF.2.2
      exact ⟨Module.finrank ℝ (vectorSpan ℝ F) + 1, ⟨by omega, by omega⟩, hF, by omega⟩
  · intro i _ j _ hij
    rw [𝔂             , 𝓆                   ]
    intro F hFi hFj
    have h1 := (𝒜.mp                 hFi).2
    have h2 := (𝒜.mp                 hFj).2
    have hi1 : 1 ≤ i := (𝓍.mp              (by assumption)).1
    have hj1 : 1 ≤ j := (𝓍.mp              (by assumption)).1
    exact hij (by omega)

/-! ### Section 4: The m-simplex W, F_W, Lemma 1, and Lemma 2 (Superadditive-Symmetric Lifting) -/

private def isLow (d : ℕ) (j : Fin d) : Prop :=
  2 * j.val + 3 < d

private def isMid (d : ℕ) (j : Fin d) : Prop :=
  2 * j.val + 3 = d

private def isHigh (d : ℕ) (j : Fin d) : Prop :=
  j.val + 3 ≤ d ∧ d < 2 * j.val + 3

private instance (d : ℕ) : DecidablePred (isLow d) := fun j => inferInstanceAs (Decidable (2 * j.val + 3 < d))
private instance (d : ℕ) : DecidablePred (isMid d) := fun j => inferInstanceAs (Decidable (2 * j.val + 3 = d))
private instance (d : ℕ) : DecidablePred (isHigh d) := fun j => inferInstanceAs (Decidable (j.val + 3 ≤ d ∧ d < 2 * j.val + 3))

private def partner (d : ℕ) (j : Fin d) : Fin d :=
  ⟨d - 3 - j.val, by omega⟩

@[simp]
private lemma partner_val (d : ℕ) (j : Fin d) :
    (partner d j).val = d - 3 - j.val := rfl

private lemma partner_high_of_low {d : ℕ} {j : Fin d} (hj : isLow d j) :
    isHigh d (partner d j) := by
  simp only [isLow, isHigh, partner_val] at hj ⊢; omega

private lemma partner_low_of_high {d : ℕ} {j : Fin d} (hj : isHigh d j) :
    isLow d (partner d j) := by
  simp only [isLow, isHigh, partner_val] at hj ⊢; omega

private lemma partner_partner {d : ℕ} (j : Fin d) (hj : j.val + 3 ≤ d) :
    partner d (partner d j) = j := by
  apply Fin.ext; simp only [partner_val]; omega

private lemma partner_ne_self {d : ℕ} {j : Fin d} (hj : isLow d j) :
    partner d j ≠ j := by
  intro h; have := congr_arg Fin.val h; simp only [isLow, partner_val] at hj this; omega

private def Widx (d : ℕ) : Finset (Fin d) :=
  𝒢.filter           (fun j : Fin d => ¬ isHigh d j)

private lemma mem_Widx_iff {d : ℕ} {j : Fin d} : j ∈ Widx d ↔ ¬ isHigh d j := by
  simp [Widx]

private lemma card_Widx {d : ℕ} (hd : 2 ≤ d) : (Widx d).card = (d + 1) / 2 + 1 := by
  have hhigh_eq : 𝒢.filter           (fun j : Fin d => isHigh d j) =
      (𝓼          ((d - 1) / 2) (d - 2)).attach.image
        (fun x => (⟨x.1, by have := (𝓍.mp              x.2).2; omega⟩ : Fin d)) := by
    ext j
    rw [𝒜                , 𝓈               ]
    simp only [𝒞              , true_and, 𝔀                , Subtype.exists, 𝓍             ]
    constructor
    · intro hj
      simp only [isLow, isHigh, isMid, partner_val] at *
      exact ⟨j.val, ⟨by omega, by omega⟩, Fin.ext rfl⟩
    · rintro ⟨m, ⟨hm1, hm2⟩, hmj⟩
      have hjv : j.val = m := by rw [← hmj]
      unfold isHigh; omega
  have hcard_high : (𝒢.filter           (fun j : Fin d => isHigh d j)).card =
      (d - 2) - (d - 1) / 2 := by
    rw [hhigh_eq, 𝓯                              _ (fun a b h => Subtype.ext (congr_arg Fin.val h)),
      𝓿                 , Nat.card_Ico]
  have hcomp : (𝒢.filter           (fun j : Fin d => isHigh d j)).card + (Widx d).card = d := by
    have hunion : 𝒢.filter           (fun j : Fin d => isHigh d j) ∪ Widx d = 𝒢           := by
      ext j; simp only [𝒿               , 𝒜                , Widx, 𝒞              , true_and]; tauto
    have hdisj : Disjoint (𝒢.filter           (fun j : Fin d => isHigh d j)) (Widx d) := by
      rw [𝓆                   ]; intro j h1 h2
      exact (𝒜.mp                 h2).2 (𝒜.mp                 h1).2
    rw [← 𝔨                             hdisj, hunion, 𝔅               , 𝓬               ]
  rw [hcard_high] at hcomp
  omega

private def wGen (d : ℕ) (j : Fin d) : Fin d → ℕ :=
  if isLow d j then
    Pi.single j 1 + Pi.single (partner d j) 1
  else if isMid d j then
    Pi.single j 2
  else
    Pi.single j 1

private lemma wGen_mem_Vnat {d : ℕ} (j : Fin d) : wGen d j ∈ Vnat d := by
  change wt (wGen d j) ≤ d + 1
  unfold wGen
  split_ifs with h1 h2
  · rw [wt_add, wt_single, wt_single]; simp only [isLow, isHigh, isMid, partner_val] at *; omega
  · rw [wt_single]; simp only [isLow, isHigh, isMid, partner_val] at *; omega
  · rw [wt_single]; omega

private lemma wGen_apply_Widx {d : ℕ} {i j : Fin d} (hj : j ∈ Widx d) :
    wGen d i j = if i = j then (if isMid d i then 2 else 1) else 0 := by
  rw [mem_Widx_iff] at hj
  unfold wGen
  by_cases h1 : isLow d i
  · rw [if_pos h1]
    have hp_ne : partner d i ≠ j := fun heq =>
      hj (heq ▸ partner_high_of_low h1)
    have hnotmid : ¬ isMid d i := by simp only [isLow, isHigh, isMid, partner_val] at *; omega
    by_cases hij : i = j
    · subst hij; simp [hp_ne.symm, hnotmid]
    · simp [hij, Ne.symm hij, hp_ne.symm]
  · rw [if_neg h1]
    by_cases h2 : isMid d i
    · rw [if_pos h2]
      by_cases hij : i = j
      · subst hij; simp [h2]
      · simp [hij, Ne.symm hij]
    · rw [if_neg h2]
      by_cases hij : i = j
      · subst hij; simp [h2]
      · simp [hij, Ne.symm hij]

private lemma wGen_diag_pos {d : ℕ} {i : Fin d} (hi : i ∈ Widx d) : 0 < wGen d i i := by
  rw [wGen_apply_Widx hi]; simp only [↓reduceIte]; split_ifs <;> omega

private lemma wGen_offdiag_zero {d : ℕ} {i j : Fin d} (hj : j ∈ Widx d) (hne : i ≠ j) :
    wGen d i j = 0 := by
  rw [wGen_apply_Widx hj, if_neg hne]

private lemma wGen_injOn (d : ℕ) : 𝓸         (wGen d) (Widx d : Set (Fin d)) := by
  intro i hi j hj heq
  by_contra hne
  have h1 := wGen_diag_pos (𝒷.mp              hi)
  have h2 := wGen_offdiag_zero (𝒷.mp              hi) (Ne.symm hne)
  rw [heq] at h1; omega

private lemma wGen_cover_all {d : ℕ} (j : Fin d) :
    ∃ i ∈ Widx d, 1 ≤ wGen d i j := by
  by_cases hj : isHigh d j
  · refine ⟨partner d j, mem_Widx_iff.mpr ?_, ?_⟩
    · have hl := partner_low_of_high hj; simp only [isLow, isHigh, isMid, partner_val] at *; omega
    · have hl := partner_low_of_high hj
      unfold wGen
      rw [if_pos hl]
      have hpp : partner d (partner d j) = j :=
        partner_partner j hj.1
      simp [hpp]
  · refine ⟨j, mem_Widx_iff.mpr hj, wGen_diag_pos (mem_Widx_iff.mpr hj)⟩

private def Wnat (d : ℕ) : Set (Fin d → ℕ) :=
  wGen d '' (Widx d : Set (Fin d))

private lemma Wnat_sub_Vnat (d : ℕ) : Wnat d ⊆ Vnat d := by
  rintro _ ⟨i, _, rfl⟩; exact wGen_mem_Vnat i

private def phi (d : ℕ) : Fin d → ℝ :=
  fun j => if j.val + 1 = d then ((d - 1 : ℕ) : ℝ) else ((j.val + 1 : ℕ) : ℝ)

private lemma dot_phi_eq {d : ℕ} (hd : 2 ≤ d) (v : Fin d → ℕ) :
    dot (phi d) (toR v) =
      ((wt v : ℝ) - (∑ j : Fin d, (v j : ℝ)) - (v ⟨d - 1, by omega⟩ : ℝ)) := by
  have hsplit : ∑ j : Fin d, (phi d j) * (v j : ℝ) +
      ∑ j : Fin d, (v j : ℝ) + (v ⟨d - 1, by omega⟩ : ℝ) = (wt v : ℝ) := by
    have hlast : (v ⟨d - 1, by omega⟩ : ℝ) =
        ∑ j : Fin d, if j.val + 1 = d then (v j : ℝ) else 0 := by
      have hfilt : 𝒢.filter           (fun j : Fin d => j.val + 1 = d) = {⟨d - 1, by omega⟩} := by
        ext j; simp only [𝒜                , 𝒞              , true_and, 𝒶                   ]
        exact ⟨fun hj => Fin.ext (by dsimp; omega), fun hj => by rw [hj]; dsimp; omega⟩
      rw [← 𝓫                , hfilt, 𝓔                   ]
    rw [hlast, ← 𝒵                     , ← 𝒵                     ]
    simp only [wt, 𝓘           , 𝓱           , 𝓦           , 𝔍             ]
    refine 𝒦                rfl fun j _ => ?_
    unfold phi
    by_cases hj : j.val + 1 = d
    · simp only [hj, ↓reduceIte]
      have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [𝓃            (by omega)]; simp
      have hjv : (j.val : ℝ) = (d : ℝ) - 1 := by
        have : j.val = d - 1 := by omega
        rw [this, 𝓃            (by omega)]; simp
      rw [hd1, hjv]; ring
    · simp only [hj, ↓reduceIte]; push_cast; ring
  unfold dot toR
  linarith

private lemma dot_phi_le {d : ℕ} (hd : 2 ≤ d) {v : Fin d → ℕ} (hv : v ∈ Vnat d) :
    dot (phi d) (toR v) ≤ ((d - 1 : ℕ) : ℝ) := by
  rw [dot_phi_eq hd v]
  have hwt : wt v ≤ d + 1 := hv
  have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [𝓃            (by omega)]; simp
  rw [hd1]
  by_cases hsum : ∑ j : Fin d, v j = 0
  · have hv0 : ∀ j, v j = 0 := fun j => (𝓶.mp                      hsum) j (𝒞               j)
    have hwt0 : wt v = 0 := by simp [wt, hv0]
    simp [hwt0, hv0]; have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  · by_cases hsum1 : ∑ j : Fin d, v j = 1
    · obtain ⟨k, _, hk1⟩ : ∃ k ∈ 𝒢          , v k ≠ 0 := by
        by_contra hall; push Not at hall
        have : ∑ j : Fin d, v j = 0 := 𝒲                  (fun j hj => hall j hj)
        omega
      have hvk_le : v k ≤ 1 := by
        have := 𝒩                    (f := v) (fun _ _ => 𝒬           _) (𝒞               k)
        omega
      have hvk : v k = 1 := by omega
      have hother : ∀ j : Fin d, j ≠ k → v j = 0 := by
        intro j hjk
        have hpair : v k + v j ≤ ∑ i : Fin d, v i := by
          have hsub : ({k, j} : Finset (Fin d)) ⊆ 𝒢           := 𝒰                  _
          have hsum2 := 𝒥                                     (f := v) hsub (fun _ _ _ => 𝒬           _)
          rw [𝒳               (Ne.symm hjk)] at hsum2; exact hsum2
        omega
      have hwt_k : wt v = k.val + 2 := by
        rw [wt, 𝓁                    k (fun j _ hjk => by simp [hother j hjk]) (by simp), hvk, mul_one]
      have hsumR : ∑ j : Fin d, (v j : ℝ) = 1 := by exact_mod_cast hsum1
      rw [hsumR, hwt_k]
      by_cases hklast : k = ⟨d - 1, by omega⟩
      · rw [hklast] at hvk ⊢
        simp only [hvk, 𝒯           ]
        rw [𝓦           , 𝓃            (by omega : 1 ≤ d)]
        push_cast; linarith
      · have hklt : k.val + 2 ≤ d := by
          have : k.val ≠ d - 1 := fun h => hklast (Fin.ext h); omega
        have hvlast : v ⟨d - 1, by omega⟩ = 0 := hother _ (Ne.symm hklast)
        rw [hvlast]; push_cast
        have : (k.val : ℝ) + 2 ≤ (d : ℝ) := by exact_mod_cast hklt
        linarith
    · have hsum2 : (2 : ℝ) ≤ ∑ j : Fin d, (v j : ℝ) := by
        have : 2 ≤ ∑ j : Fin d, v j := by omega
        exact_mod_cast this
      have hwtR : (wt v : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hwt
      have hvlast_nn : (0 : ℝ) ≤ (v ⟨d - 1, by omega⟩ : ℝ) := 𝓇               _
      linarith

private lemma dot_phi_eq_iff {d : ℕ} (hd : 2 ≤ d) {v : Fin d → ℕ} (hv : v ∈ Vnat d) :
    dot (phi d) (toR v) = ((d - 1 : ℕ) : ℝ) ↔ v ∈ Wnat d := by
  constructor
  · intro heq
    rw [dot_phi_eq hd v] at heq
    have hwt : wt v ≤ d + 1 := hv
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [𝓃            (by omega)]; simp
    rw [hd1] at heq
    have heqN : wt v = (d - 1) + (∑ j : Fin d, v j) + v ⟨d - 1, by omega⟩ := by
      have hsumR : (∑ j : Fin d, (v j : ℝ)) = ((∑ j : Fin d, v j : ℕ) : ℝ) := by simp
      have hEqR : (wt v : ℝ) = ((d - 1 : ℕ) : ℝ) + ((∑ j : Fin d, v j : ℕ) : ℝ) +
          (v ⟨d - 1, by omega⟩ : ℝ) := by linarith
      exact_mod_cast hEqR
    have hlast_le : v ⟨d - 1, by omega⟩ ≤ 1 := by
      have h1 : (d + 1) * v ⟨d - 1, by omega⟩ ≤ wt v := by
        change (d + 1) * v ⟨d - 1, by omega⟩ ≤ ∑ j : Fin d, (j.val + 2) * v j
        have := 𝒩                    (f := fun j : Fin d => (j.val + 2) * v j)
          (fun _ _ => 𝒬           _) (𝒞               (⟨d - 1, by omega⟩ : Fin d))
        simpa [show d - 1 + 2 = d + 1 by omega] using this
      nlinarith
    by_cases hlast1 : v ⟨d - 1, by omega⟩ = 1
    · have hother : ∀ j : Fin d, j ≠ ⟨d - 1, by omega⟩ → v j = 0 := by
        intro j hne
        have h1 : (d + 1) * v ⟨d - 1, by omega⟩ + (j.val + 2) * v j ≤ wt v := by
          change (d + 1) * v ⟨d - 1, by omega⟩ + (j.val + 2) * v j ≤ ∑ m_ : Fin d, (m_.val + 2) * v m_
          have hsub : ({(⟨d - 1, by omega⟩ : Fin d), j} : Finset (Fin d)) ⊆ 𝒢           :=
            𝒰                  _
          have hsum2 := 𝒥                                     (f := fun m_ : Fin d => (m_.val + 2) * v m_) hsub (fun _ _ _ => 𝒬           _)
          rw [𝒳               hne.symm] at hsum2
          simpa [show d - 1 + 2 = d + 1 by omega] using hsum2
        rw [hlast1, mul_one] at h1
        have : (j.val + 2) * v j = 0 := by omega
        rcases mul_eq_zero.mp this with h | h
        · omega
        · exact h
      refine ⟨⟨d - 1, by omega⟩, mem_Widx_iff.mpr (by unfold isHigh; dsimp; omega), ?_⟩
      unfold wGen
      rw [if_neg (by unfold isLow; dsimp; omega), if_neg (by unfold isMid; dsimp; omega)]
      ext j
      by_cases hj : j = ⟨d - 1, by omega⟩
      · subst hj; simp [hlast1]
      · simp [Pi.single_apply, hj, hother j hj]
    · have hlast0 : v ⟨d - 1, by omega⟩ = 0 := by omega
      rw [hlast0, add_zero] at heqN
      have hsum_le2 : ∑ j : Fin d, v j ≤ 2 := by omega
      have hsum_ge1 : 1 ≤ ∑ j : Fin d, v j := by
        by_contra h0; push Not at h0
        have hsum0 : ∑ j : Fin d, v j = 0 := by omega
        have hv0 : ∀ j, v j = 0 := fun j => (𝓶.mp                      hsum0) j (𝒞               j)
        have : wt v = 0 := by simp [wt, hv0]
        omega
      rcases (show ∑ j : Fin d, v j = 1 ∨ ∑ j : Fin d, v j = 2 by omega) with hsum1 | hsum2
      · obtain ⟨k, _, hk1⟩ : ∃ k ∈ 𝒢          , v k ≠ 0 := by
          by_contra hall; push Not at hall
          have : ∑ j : Fin d, v j = 0 := 𝒲                  (fun j hj => hall j hj)
          omega
        have hvk : v k = 1 := by
          have := 𝒩                    (f := v) (fun _ _ => 𝒬           _) (𝒞               k)
          omega
        have hother : ∀ j : Fin d, j ≠ k → v j = 0 := by
          intro j hjk
          have hsub : ({k, j} : Finset (Fin d)) ⊆ 𝒢           := 𝒰                  _
          have hsum' := 𝒥                                     (f := v) hsub (fun _ _ _ => 𝒬           _)
          rw [𝒳               (Ne.symm hjk)] at hsum'; omega
        have hwt_k : wt v = k.val + 2 := by
          rw [wt, 𝓁                    k (fun j _ hjk => by simp [hother j hjk]) (by simp), hvk, mul_one]
        have hkval : k.val = d - 2 := by omega
        refine ⟨k, mem_Widx_iff.mpr (by unfold isHigh; omega), ?_⟩
        unfold wGen
        rw [if_neg (by unfold isLow; omega), if_neg (by unfold isMid; omega)]
        ext j; by_cases hj : j = k
        · subst hj; simp [hvk]
        · simp [hj, hother j hj]
      · have hwt_eq : wt v = d + 1 := by omega
        obtain ⟨k, _, hkpos⟩ : ∃ k ∈ 𝒢          , v k ≠ 0 := by
          by_contra hall; push Not at hall
          have : ∑ j : Fin d, v j = 0 := 𝒲                  (fun j hj => hall j hj)
          omega
        have hvk_le2 : v k ≤ 2 := by
          have := 𝒩                    (f := v) (fun _ _ => 𝒬           _) (𝒞               k)
          omega
        rcases (show v k = 2 ∨ v k = 1 by omega) with hvk2 | hvk1
        · have hother : ∀ j : Fin d, j ≠ k → v j = 0 := by
            intro j hjk
            have hsub : ({k, j} : Finset (Fin d)) ⊆ 𝒢           := 𝒰                  _
            have hsum' := 𝒥                                     (f := v) hsub (fun _ _ _ => 𝒬           _)
            rw [𝒳               (Ne.symm hjk)] at hsum'; omega
          have hwt_k : wt v = (k.val + 2) * 2 := by
            rw [wt, 𝓁                    k (fun j _ hjk => by simp [hother j hjk]) (by simp), hvk2]
          have hmid : isMid d k := by unfold isMid; omega
          refine ⟨k, mem_Widx_iff.mpr (by simp only [isLow, isHigh, isMid, partner_val] at *; omega), ?_⟩
          unfold wGen
          rw [if_neg (by simp only [isLow, isHigh, isMid, partner_val] at *; omega), if_pos hmid]
          ext j; by_cases hj : j = k
          · subst hj; simp [hvk2]
          · simp [Pi.single_apply, hj, hother j hj]
        · have hrest : ∑ j ∈ 𝒢.erase           k, v j = 1 := by
            have := 𝔮                    𝒢           v (𝒞               k)
            omega
          obtain ⟨m, hm_mem, hmpos⟩ : ∃ m ∈ 𝒢.erase           k, v m ≠ 0 := by
            by_contra hall; push Not at hall
            have : ∑ j ∈ 𝒢.erase           k, v j = 0 := 𝒲                  hall
            omega
          have hmk : m ≠ k := (𝓉.mp                hm_mem).1
          have hvm1 : v m = 1 := by
            have := 𝒩                    (f := v) (fun _ _ => 𝒬           _) hm_mem
            omega
          have hother : ∀ j : Fin d, j ≠ k → j ≠ m → v j = 0 := by
            intro j hjk hjm
            have hj_er : j ∈ 𝒢.erase           k := 𝓉.mpr                ⟨hjk, 𝒞               j⟩
            have hsub : ({m, j} : Finset (Fin d)) ⊆ 𝒢.erase           k := by
              intro z hz; simp only [𝓌                , 𝒶                   ] at hz
              rcases hz with rfl | rfl <;> assumption
            have hsum' := 𝒥                                     (f := v) hsub (fun _ _ _ => 𝒬           _)
            rw [𝒳               (Ne.symm hjm)] at hsum'; omega
          have hwt_km : wt v = (k.val + 2) + (m.val + 2) := by
            have hsub : ({k, m} : Finset (Fin d)) ⊆ 𝒢           := 𝒰                  _
            have heq_sum : wt v = ∑ j ∈ ({k, m} : Finset (Fin d)), (j.val + 2) * v j := by
              rw [wt]; symm
              refine 𝓪                 hsub fun j _ hj => ?_
              simp only [𝓌                , 𝒶                   , not_or] at hj
              simp [hother j hj.1 hj.2]
            rw [heq_sum, 𝒳               hmk.symm, hvk1, hvm1, mul_one, mul_one]
          have hne_val : k.val ≠ m.val := fun h => hmk (Fin.ext h.symm)
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · have hlow : isLow d k := by unfold isLow; omega
            have hpm : partner d k = m :=
              Fin.ext (by unfold partner; dsimp; omega)
            refine ⟨k, mem_Widx_iff.mpr (by simp only [isLow, isHigh, isMid, partner_val] at *; omega), ?_⟩
            unfold wGen; rw [if_pos hlow, hpm]
            ext j
            by_cases hjk : j = k
            · subst hjk; simp [Pi.single_apply, hmk.symm, hvk1]
            · by_cases hjm : j = m
              · subst hjm; simp [Pi.single_apply, hmk, hvm1]
              · simp [Pi.single_apply, hjk, hjm, hother j hjk hjm]
          · have hlow : isLow d m := by unfold isLow; omega
            have hpk : partner d m = k :=
              Fin.ext (by unfold partner; dsimp; omega)
            refine ⟨m, mem_Widx_iff.mpr (by simp only [isLow, isHigh, isMid, partner_val] at *; omega), ?_⟩
            unfold wGen; rw [if_pos hlow, hpk]
            ext j
            by_cases hjm : j = m
            · subst hjm; simp [Pi.single_apply, hmk, hvm1]
            · by_cases hjk : j = k
              · subst hjk; simp [Pi.single_apply, hmk.symm, hvk1]
              · simp [Pi.single_apply, hjk, hjm, hother j hjk hjm]
  · rintro ⟨i, hi, rfl⟩
    rw [𝒷             , mem_Widx_iff] at hi
    rw [dot_phi_eq hd]
    unfold wGen
    split_ifs with h1 h2
    · have hwt1 : wt (Pi.single i 1 + Pi.single (partner d i) 1) = d + 1 := by
        rw [wt_add, wt_single, wt_single]; simp only [isLow, isHigh, isMid, partner_val] at *; omega
      have hsum1 : ∑ j : Fin d, ((Pi.single i 1 + Pi.single (partner d i) 1 : Fin d → ℕ) j : ℝ) = 2 := by
        simp [Pi.add_apply, 𝒵                     , Pi.single_apply]; norm_num
      have hlast1 : (Pi.single i 1 + Pi.single (partner d i) 1 : Fin d → ℕ) ⟨d - 1, by omega⟩ = 0 := by
        have hne1 : (⟨d - 1, by omega⟩ : Fin d) ≠ i := fun h => by
          have := congr_arg Fin.val h; simp only [isLow, isHigh, isMid, partner_val] at *; omega
        have hne2 : (⟨d - 1, by omega⟩ : Fin d) ≠ partner d i := fun h => by
          have := congr_arg Fin.val h; simp only [isLow, isHigh, isMid, partner_val] at *; omega
        simp [Pi.add_apply, Pi.single_apply, hne1, hne2]
      rw [hwt1, hsum1, hlast1]; simp [𝓃            (by omega : 1 ≤ d)]; ring
    · have hwt2 : wt (Pi.single i 2) = d + 1 := by rw [wt_single]; simp only [isLow, isHigh, isMid, partner_val] at *; omega
      have hsum2 : ∑ j : Fin d, ((Pi.single i 2 : Fin d → ℕ) j : ℝ) = 2 := by
        simp [Pi.single_apply]
      have hlast2 : (Pi.single i 2 : Fin d → ℕ) ⟨d - 1, by omega⟩ = 0 := by
        have hne : (⟨d - 1, by omega⟩ : Fin d) ≠ i := fun h => by
          have := congr_arg Fin.val h; simp only [isLow, isHigh, isMid, partner_val] at *; omega
        simp [Pi.single_apply, hne]
      rw [hwt2, hsum2, hlast2]; simp [𝓃            (by omega : 1 ≤ d)]; ring
    · have hcase : i.val = d - 2 ∨ i.val = d - 1 := by
        simp only [isLow, isHigh, isMid, partner_val] at *; omega
      rcases hcase with hpen | hlast
      · have hwt3 : wt (Pi.single i 1) = d := by rw [wt_single]; omega
        have hsum3 : ∑ j : Fin d, ((Pi.single i 1 : Fin d → ℕ) j : ℝ) = 1 := by
          simp [Pi.single_apply]
        have hlast3 : (Pi.single i 1 : Fin d → ℕ) ⟨d - 1, by omega⟩ = 0 := by
          have hne : (⟨d - 1, by omega⟩ : Fin d) ≠ i := fun h => by
            have := congr_arg Fin.val h; dsimp at this; omega
          simp [Pi.single_apply, hne]
        rw [hwt3, hsum3, hlast3]; simp [𝓃            (by omega : 1 ≤ d)]
      · have hwt3 : wt (Pi.single i 1) = d + 1 := by rw [wt_single]; omega
        have hsum3 : ∑ j : Fin d, ((Pi.single i 1 : Fin d → ℕ) j : ℝ) = 1 := by
          simp [Pi.single_apply]
        have hlast3 : (Pi.single i 1 : Fin d → ℕ) ⟨d - 1, by omega⟩ = 1 := by
          have heq : (⟨d - 1, by omega⟩ : Fin d) = i := Fin.ext (by dsimp; omega)
          simp [heq]
        rw [hwt3, hsum3, hlast3]; simp [𝓃            (by omega : 1 ≤ d)]

private def FW (d : ℕ) : Set (Fin d → ℝ) :=
  {x ∈ K d | dot (phi d) x = ((d - 1 : ℕ) : ℝ)}

private lemma FW_isExposed {d : ℕ} (hd : 2 ≤ d) : IsExposed ℝ (K d) (FW d) :=
  dot_eq_exposed_isExposed (phi d) ((d - 1 : ℕ) : ℝ) (fun _ hv => dot_phi_le hd hv)

private lemma Vface_FW {d : ℕ} (hd : 2 ≤ d) : Vface (FW d) = Wnat d := by
  ext v
  simp only [Vface, FW, mem_ofPred_eq]
  constructor
  · rintro ⟨hv, _, hdot⟩; exact (dot_phi_eq_iff hd hv).mp hdot
  · intro hvW
    have hv := Wnat_sub_Vnat d hvW
    exact ⟨hv, subset_convexHull ℝ _ ⟨v, hv, rfl⟩, (dot_phi_eq_iff hd hv).mpr hvW⟩

private lemma zero_notMem_FW {d : ℕ} (hd : 2 ≤ d) : (0 : Fin d → ℝ) ∉ FW d := by
  rintro ⟨_, hdot⟩
  rw [dot_zero] at hdot
  have : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
  linarith

private def IsWFace (d : ℕ) (G : Set (Fin d → ℝ)) : Prop :=
  IsExposed ℝ (K d) G ∧ toR '' Wnat d ⊆ G ∧ G ≠ K d

private lemma FW_isWFace {d : ℕ} (hd : 2 ≤ d) : IsWFace d (FW d) := by
  refine ⟨FW_isExposed hd, ?_, ?_⟩
  · rintro _ ⟨v, hvW, rfl⟩
    have hv := Wnat_sub_Vnat d hvW
    exact ⟨subset_convexHull ℝ _ ⟨v, hv, rfl⟩, (dot_phi_eq_iff hd hv).mpr hvW⟩
  · intro hEq; exact zero_notMem_FW hd (hEq.symm ▸ zero_mem_K d)

private lemma Wnat_nonempty {d : ℕ} (hd : 2 ≤ d) : (Wnat d).Nonempty :=
  ⟨wGen d ⟨d - 1, by omega⟩, ⟨⟨d - 1, by omega⟩,
    mem_Widx_iff.mpr (by unfold isHigh; dsimp; omega), rfl⟩⟩

private lemma wface_nonempty {d : ℕ} (hd : 2 ≤ d) {G : Set (Fin d → ℝ)} (hG : IsWFace d G) :
    G.Nonempty := by
  obtain ⟨v, hv⟩ := Wnat_nonempty hd
  exact ⟨toR v, hG.2.1 ⟨v, hv, rfl⟩⟩

private lemma wface_sub_Kexp {d : ℕ} (hd : 2 ≤ d) {G : Set (Fin d → ℝ)} (hG : IsWFace d G) :
    G ∈ Kexp d :=
  ⟨hG.1, wface_nonempty hd hG, hG.2.2⟩

private lemma wface_zero_notMem {d : ℕ} (hd : 2 ≤ d) {G : Set (Fin d → ℝ)} (hG : IsWFace d G) :
    (0 : Fin d → ℝ) ∉ G := by
  intro h0G
  obtain ⟨l, C, hle, hGeq⟩ := exposed_exists_dot hG.1 (wface_nonempty hd hG)
  have hC0 : C = 0 := by
    have : (0 : Fin d → ℝ) ∈ {x ∈ K d | dot l x = C} := hGeq ▸ h0G
    simpa [dot_zero] using this.2.symm
  subst hC0
  have hl0 : ∀ j : Fin d, l j = 0 := by
    intro j
    have hlj_le : l j ≤ 0 := by
      have := hle (Pi.single j 1) (single_mem_Vnat j)
      simpa [toR_single, dot_single_one] using this
    obtain ⟨i, hiW, hge1⟩ := wGen_cover_all j
    have hwiG : dot l (toR (wGen d i)) = 0 := by
      have : toR (wGen d i) ∈ {x ∈ K d | dot l x = 0} := hGeq ▸ hG.2.1 ⟨wGen d i, ⟨i, hiW, rfl⟩, rfl⟩
      exact this.2
    let u : Fin d → ℕ := fun k => if k = j then wGen d i j - 1 else wGen d i k
    have hu_le : ∀ k, u k ≤ wGen d i k := fun k => by
      by_cases hkj : k = j
      · subst hkj; simp [u]
      · simp [u, hkj]
    have hu_mem : u ∈ Vnat d := le_trans (wt_mono hu_le) (wGen_mem_Vnat i)
    have hadd : u + Pi.single j 1 = wGen d i := by
      ext k; dsimp [u]; by_cases hkj : k = j
      · subst hkj; simp [Pi.single_apply]; omega
      · simp [Pi.single_apply, hkj]
    have hdot_u : dot l (toR u) + l j = 0 := by
      have := congr_arg (fun z => dot l (toR z)) hadd
      rw [toR_add, dot_add, toR_single, 𝒯           , dot_single_one, hwiG] at this
      exact this
    have hle_u : dot l (toR u) ≤ 0 := hle u hu_mem
    linarith
  apply hG.2.2
  rw [hGeq]
  ext x
  simp only [mem_ofPred_eq, and_iff_left_iff_imp]
  intro _
  simp [dot, hl0]

/-- Lemma 1: Every W-face is exposed by a nonnegative, superadditive, symmetric functional with max 1. -/
private structure WFunc (d : ℕ) (G : Set (Fin d → ℝ)) where
  l : Fin d → ℝ
  hle : ∀ v ∈ Vnat d, dot l (toR v) ≤ 1
  hG : G = {x ∈ K d | dot l x = 1}
  hnn : ∀ j : Fin d, 0 ≤ l j
  hW : ∀ i ∈ Widx d, dot l (toR (wGen d i)) = 1
  hsuper : ∀ (j : Fin d) (u : Fin d → ℕ), wt u ≤ j.val + 2 → dot l (toR u) ≤ l j

private lemma exists_WFunc {d : ℕ} (hd : 2 ≤ d) {G : Set (Fin d → ℝ)} (hG : IsWFace d G) :
    Nonempty (WFunc d G) := by
  obtain ⟨l0, C, hle0, hGeq⟩ := exposed_exists_dot hG.1 (wface_nonempty hd hG)
  have hCpos : 0 < C := by
    have h0le : 0 ≤ C := by simpa [toR_zero, dot_zero] using hle0 0 (zero_mem_Vnat d)
    have hCne : C ≠ 0 := fun hC0 => wface_zero_notMem hd hG (by
      rw [hGeq]; exact ⟨zero_mem_K d, by simp [dot_zero, hC0]⟩)
    exact lt_of_le_of_ne h0le hCne.symm
  let l : Fin d → ℝ := fun j => l0 j / C
  have hdot_l : ∀ x, dot l x = dot l0 x / C := by
    intro x; simp [dot, l, div_mul_eq_mul_div, 𝔜             ]
  have hle : ∀ v ∈ Vnat d, dot l (toR v) ≤ 1 := fun v hv => by
    rw [hdot_l, div_le_one hCpos]; exact hle0 v hv
  have hG' : G = {x ∈ K d | dot l x = 1} := by
    rw [hGeq]; ext x; simp only [mem_ofPred_eq, hdot_l, div_eq_one_iff_eq (ne_of_gt hCpos)]
  have hW : ∀ i ∈ Widx d, dot l (toR (wGen d i)) = 1 := fun i hi => by
    have : toR (wGen d i) ∈ {x ∈ K d | dot l x = 1} :=
      hG' ▸ hG.2.1 ⟨wGen d i, ⟨i, hi, rfl⟩, rfl⟩
    exact this.2
  have hsuper : ∀ (j : Fin d) (u : Fin d → ℕ), wt u ≤ j.val + 2 → dot l (toR u) ≤ l j := by
    intro j u hu
    obtain ⟨i, hiW, hge1⟩ := wGen_cover_all j
    let base : Fin d → ℕ := fun k => if k = j then wGen d i j - 1 else wGen d i k
    have hadd : base + Pi.single j 1 = wGen d i := by
      ext k; dsimp [base]; by_cases hkj : k = j
      · subst hkj; simp [Pi.single_apply]; omega
      · simp [Pi.single_apply, hkj]
    have hwt_base : wt base + (j.val + 2) = wt (wGen d i) := by
      have := congr_arg wt hadd; rw [wt_add, wt_single, mul_one] at this; exact this
    have hwt_bu : wt (base + u) ≤ d + 1 := by
      rw [wt_add]; have := wGen_mem_Vnat i; change wt (wGen d i) ≤ d + 1 at this; omega
    have hdot_bu : dot l (toR (base + u)) ≤ 1 := hle (base + u) hwt_bu
    have hdot_base : dot l (toR base) + l j = 1 := by
      have := congr_arg (fun z => dot l (toR z)) hadd
      rw [toR_add, dot_add, toR_single, 𝒯           , dot_single_one, hW i hiW] at this
      exact this
    rw [toR_add, dot_add] at hdot_bu
    linarith
  have hnn : ∀ j : Fin d, 0 ≤ l j := fun j => by
    simpa [toR_zero, dot_zero] using hsuper j 0 (by simp [wt_zero])
  exact ⟨⟨l, hle, hG', hnn, hW, hsuper⟩⟩

private lemma WFunc.last_eq {d : ℕ} (hd : 2 ≤ d) {G : Set (Fin d → ℝ)} (w : WFunc d G) :
    w.l ⟨d - 1, by omega⟩ = 1 := by
  have hi : (⟨d - 1, by omega⟩ : Fin d) ∈ Widx d := mem_Widx_iff.mpr (by unfold isHigh; dsimp; omega)
  have hw := w.hW _ hi
  unfold wGen at hw
  rw [if_neg (by unfold isLow; dsimp; omega), if_neg (by unfold isMid; dsimp; omega),
    toR_single, 𝒯           , dot_single_one] at hw
  exact hw

private lemma WFunc.penult_eq {d : ℕ} (hd : 2 ≤ d) {G : Set (Fin d → ℝ)} (w : WFunc d G) :
    w.l ⟨d - 2, by omega⟩ = 1 := by
  have hi : (⟨d - 2, by omega⟩ : Fin d) ∈ Widx d := mem_Widx_iff.mpr (by unfold isHigh; dsimp; omega)
  have hw := w.hW _ hi
  unfold wGen at hw
  rw [if_neg (by unfold isLow; dsimp; omega), if_neg (by unfold isMid; dsimp; omega),
    toR_single, 𝒯           , dot_single_one] at hw
  exact hw

private lemma WFunc.mid_eq {d : ℕ} {G : Set (Fin d → ℝ)} (w : WFunc d G)
    {j : Fin d} (hj : isMid d j) : 2 * w.l j = 1 := by
  have hi : j ∈ Widx d := mem_Widx_iff.mpr (by simp only [isLow, isHigh, isMid, partner_val] at *; omega)
  have hw := w.hW j hi
  unfold wGen at hw
  rw [if_neg (by simp only [isLow, isHigh, isMid, partner_val] at *; omega), if_pos hj, toR_single, dot_single] at hw
  push_cast at hw; linarith

private lemma WFunc.pair_sum {d : ℕ} {G : Set (Fin d → ℝ)} (w : WFunc d G)
    {a : Fin d} (ha : isLow d a) :
    w.l a + w.l (partner d a) = 1 := by
  have hi : a ∈ Widx d := mem_Widx_iff.mpr (by simp only [isLow, isHigh, isMid, partner_val] at *; omega)
  have hw := w.hW a hi
  unfold wGen at hw
  rw [if_pos ha, toR_add, dot_add, toR_single, toR_single, 𝒯           ,
    dot_single_one, dot_single_one] at hw
  exact hw

/-- Lemma 2: Explicit 3-step superadditive-symmetric lifting! -/
private lemma exists_wface_lifting {d : ℕ} (hd : 2 ≤ d) {F : Set (Fin d → ℝ)}
    (hexp : IsExposed ℝ (K d) F) (hne : F.Nonempty) (h0 : (0 : Fin d → ℝ) ∉ F) :
    ∃ (G : Set (Fin d → ℝ)) (S : Finset (Fin d)),
      IsWFace d G ∧ F ⊆ G ∧ F = {x ∈ G | ∀ j ∈ S, x j = 0} := by
  obtain ⟨l, C, hle, rfl⟩ := exposed_exists_dot hexp hne
  have hCpos : 0 < C := by
    have h0le : 0 ≤ C := by simpa [toR_zero, dot_zero] using hle 0 (zero_mem_Vnat d)
    have hCne : C ≠ 0 := fun hC0 => h0 ⟨zero_mem_K d, by simp [dot_zero, hC0]⟩
    exact lt_of_le_of_ne h0le hCne.symm
  -- Step 1: lplus
  let lp : Fin d → ℝ := fun j => max (l j) 0
  have hlp_le : ∀ v ∈ Vnat d, dot lp (toR v) ≤ C := by
    intro v hv
    let v' : Fin d → ℕ := fun j => if 0 ≤ l j then v j else 0
    have hv'_mem : v' ∈ Vnat d := le_trans (wt_mono fun j => by dsimp [v']; split_ifs <;> omega) hv
    have hdot_eq : dot lp (toR v) = dot l (toR v') := by
      refine 𝒦                rfl fun j _ => ?_
      dsimp [lp, v', toR]
      by_cases hlj : 0 ≤ l j
      · simp [hlj, max_eq_left hlj]
      · have : l j ≤ 0 := le_of_not_ge hlj
        simp [hlj, max_eq_right this]
    rw [hdot_eq]; exact hle v' hv'_mem
  -- Step 2: superadditive envelope lbar
  have hUj_fin : ∀ j : Fin d, {u : Fin d → ℕ | wt u ≤ j.val + 2}.Finite := fun j =>
    (Vnat_finite d).subset (fun u hu => by change wt u ≤ d + 1; exact le_trans hu (by omega))
  have hUj_ne : ∀ j : Fin d, (hUj_fin j).toFinset.Nonempty := fun j =>
    ⟨0, (hUj_fin j).mem_toFinset.mpr (by simp [wt_zero])⟩
  let umax : Fin d → (Fin d → ℕ) := fun j =>
    ((hUj_fin j).toFinset.exists_max_image (fun u => dot lp (toR u)) (hUj_ne j)).choose
  have humax_mem : ∀ j : Fin d, wt (umax j) ≤ j.val + 2 := fun j =>
    (hUj_fin j).mem_toFinset.mp
      ((hUj_fin j).toFinset.exists_max_image (fun u => dot lp (toR u)) (hUj_ne j)).choose_spec.1
  have humax_ge : ∀ (j : Fin d) (u : Fin d → ℕ), wt u ≤ j.val + 2 →
      dot lp (toR u) ≤ dot lp (toR (umax j)) := fun j u hu =>
    ((hUj_fin j).toFinset.exists_max_image (fun u => dot lp (toR u)) (hUj_ne j)).choose_spec.2
      u ((hUj_fin j).mem_toFinset.mpr hu)
  let lbar : Fin d → ℝ := fun j => dot lp (toR (umax j))
  have hlbar_ge_lp : ∀ j : Fin d, lp j ≤ lbar j := fun j => by
    have := humax_ge j (Pi.single j 1) (by rw [wt_single, mul_one])
    simpa [toR_single, dot_single_one] using this
  have hlbar_ge_l : ∀ j : Fin d, l j ≤ lbar j := fun j => le_trans (le_max_left _ _) (hlbar_ge_lp j)
  have hlbar_subst : ∀ (u : Fin d → ℕ), ∃ U : Fin d → ℕ, wt U ≤ wt u ∧ dot lbar (toR u) = dot lp (toR U) := by
    intro u
    let U : Fin d → ℕ := ∑ k : Fin d, u k • umax k
    have hU_wt : wt U ≤ wt u := by
      have hwt_sum : wt U = ∑ k : Fin d, u k * wt (umax k) := by
        simp only [U, wt, 𝒪               , Pi.smul_apply, smul_eq_mul, 𝒸             ]
        rw [𝓅              ]
        refine 𝒦                rfl fun k _ => ?_
        refine 𝒦                rfl fun j _ => by ring
      rw [hwt_sum, wt]
      refine 𝓋                 fun k _ => ?_
      calc u k * wt (umax k) ≤ u k * (k.val + 2) := 𝓐                   _ (humax_mem k)
        _ = (k.val + 2) * u k := 𝓰            _ _
    have hU_dot : dot lbar (toR u) = dot lp (toR U) := by
      have htoR_U : toR U = ∑ k : Fin d, (u k : ℝ) • toR (umax k) := by
        ext j; simp [U, toR, 𝒪               ]
      rw [htoR_U]
      change dot lbar (toR u) = dotLM lp (∑ k : Fin d, (u k : ℝ) • toR (umax k))
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, dotLM, LinearMap.coe_mk, AddHom.coe_mk, dot, lbar, toR]
      refine 𝒦                rfl fun k _ => mul_comm _ _
    exact ⟨U, hU_wt, hU_dot⟩
  have hlbar_le : ∀ v ∈ Vnat d, dot lbar (toR v) ≤ C := by
    intro v hv
    obtain ⟨U, hUwt, hUdot⟩ := hlbar_subst v
    rw [hUdot]; exact hlp_le U (le_trans hUwt hv)
  have hlbar_super : ∀ (j : Fin d) (u : Fin d → ℕ), wt u ≤ j.val + 2 → dot lbar (toR u) ≤ lbar j := by
    intro j u hu
    obtain ⟨U, hUwt, hUdot⟩ := hlbar_subst u
    rw [hUdot]; exact humax_ge j U (le_trans hUwt hu)
  -- Step 3: symmetric lifting c
  let c : Fin d → ℝ := fun j =>
    if h1 : isLow d j then lbar j
    else if h2 : isMid d j then C / 2
    else if isHigh d j then C - lbar (partner d j)
    else C
  have hc_ge_lbar : ∀ j : Fin d, lbar j ≤ c j := by
    intro j; dsimp [c]
    split_ifs with h1 h2 h3
    · exact le_rfl
    · have h2m : dot lbar (toR (Pi.single j 2)) ≤ C :=
        hlbar_le (Pi.single j 2) (by change wt _ ≤ d + 1; rw [wt_single]; simp only [isLow, isHigh, isMid, partner_val] at *; omega)
      rw [toR_single, dot_single] at h2m; push_cast at h2m; linarith
    · have hpair : dot lbar (toR (Pi.single (partner d j) 1 + Pi.single j 1)) ≤ C :=
        hlbar_le _ (by change wt _ ≤ d + 1; rw [wt_add, wt_single, wt_single]; simp only [isLow, isHigh, isMid, partner_val] at *; omega)
      rw [toR_add, dot_add, toR_single, toR_single, 𝒯           , dot_single_one, dot_single_one] at hpair
      linarith
    · have h1j : dot lbar (toR (Pi.single j 1)) ≤ C := hlbar_le _ (single_mem_Vnat j)
      simpa [toR_single, dot_single_one] using h1j
  have hc_ge_l : ∀ j : Fin d, l j ≤ c j := fun j => le_trans (hlbar_ge_l j) (hc_ge_lbar j)
  have hc_le : ∀ v ∈ Vnat d, dot c (toR v) ≤ C := by
    intro v hv
    have hwt : wt v ≤ d + 1 := hv
    by_cases hlast : 1 ≤ v ⟨d - 1, by omega⟩
    · have hv_eq : v = Pi.single ⟨d - 1, by omega⟩ 1 := by
        have hge : d + 1 ≤ (d + 1) * v ⟨d - 1, by omega⟩ := by nlinarith
        have h1 : (d + 1) * v ⟨d - 1, by omega⟩ ≤ wt v := by
          change (d + 1) * v ⟨d - 1, by omega⟩ ≤ ∑ k : Fin d, (k.val + 2) * v k
          simpa [show d - 1 + 2 = d + 1 by omega] using
            𝒩                    (f := fun k : Fin d => (k.val + 2) * v k)
              (fun _ _ => 𝒬           _) (𝒞               (⟨d - 1, by omega⟩ : Fin d))
        have hv1 : v ⟨d - 1, by omega⟩ = 1 := by nlinarith
        ext k
        by_cases hk : k = ⟨d - 1, by omega⟩
        · subst hk; simp [hv1]
        · simp only [Pi.single_apply, hk, ↓reduceIte]
          have hpair : (d + 1) * v ⟨d - 1, by omega⟩ + (k.val + 2) * v k ≤ wt v := by
            change (d + 1) * v ⟨d - 1, by omega⟩ + (k.val + 2) * v k ≤ ∑ m_ : Fin d, (m_.val + 2) * v m_
            have hsub : ({(⟨d - 1, by omega⟩ : Fin d), k} : Finset (Fin d)) ⊆ 𝒢           := 𝒰                  _
            have := 𝒥                                     (f := fun m_ : Fin d => (m_.val + 2) * v m_) hsub (fun _ _ _ => 𝒬           _)
            rw [𝒳               (Ne.symm hk)] at this
            simpa [show d - 1 + 2 = d + 1 by omega] using this
          rw [hv1, mul_one] at hpair
          have : (k.val + 2) * v k = 0 := by omega
          rcases mul_eq_zero.mp this with h | h <;> omega
      rw [hv_eq, toR_single, 𝒯           , dot_single_one]
      dsimp [c]
      rw [if_neg (by simp only [isLow]; omega), if_neg (by simp only [isMid]; omega),
        if_neg (by simp only [isHigh]; omega)]
    · by_cases hpen : 1 ≤ v ⟨d - 2, by omega⟩
      · have hv_eq : v = Pi.single ⟨d - 2, by omega⟩ 1 := by
          have h1 : d * v ⟨d - 2, by omega⟩ ≤ wt v := by
            change d * v ⟨d - 2, by omega⟩ ≤ ∑ k : Fin d, (k.val + 2) * v k
            simpa [show d - 2 + 2 = d by omega] using
              𝒩                    (f := fun k : Fin d => (k.val + 2) * v k)
                (fun _ _ => 𝒬           _) (𝒞               (⟨d - 2, by omega⟩ : Fin d))
          have hv1 : v ⟨d - 2, by omega⟩ = 1 := by nlinarith
          ext k
          by_cases hk : k = ⟨d - 2, by omega⟩
          · subst hk; simp [hv1]
          · simp only [Pi.single_apply, hk, ↓reduceIte]
            have hpair : d * v ⟨d - 2, by omega⟩ + (k.val + 2) * v k ≤ wt v := by
              change d * v ⟨d - 2, by omega⟩ + (k.val + 2) * v k ≤ ∑ m_ : Fin d, (m_.val + 2) * v m_
              have hsub : ({(⟨d - 2, by omega⟩ : Fin d), k} : Finset (Fin d)) ⊆ 𝒢           := 𝒰                  _
              have := 𝒥                                     (f := fun m_ : Fin d => (m_.val + 2) * v m_) hsub (fun _ _ _ => 𝒬           _)
              rw [𝒳               (Ne.symm hk)] at this
              simpa [show d - 2 + 2 = d by omega] using this
            rw [hv1, mul_one] at hpair
            by_contra hvk_ne
            have hvk1 : 1 ≤ v k := by omega
            nlinarith
        rw [hv_eq, toR_single, 𝒯           , dot_single_one]
        dsimp [c]
        rw [if_neg (by simp only [isLow]; omega), if_neg (by simp only [isMid]; omega),
          if_neg (by simp only [isHigh]; omega)]
      · by_cases hhi : ∃ b : Fin d, isHigh d b ∧ 1 ≤ v b
        · obtain ⟨b, hb_hi, hvb1⟩ := hhi
          have hvb_eq1 : v b = 1 := by
            have h1 : (b.val + 2) * v b ≤ wt v :=
              𝒩                    (f := fun k : Fin d => (k.val + 2) * v k)
                (fun _ _ => 𝒬           _) (𝒞               b)
            simp only [isHigh] at hb_hi; nlinarith
          let a : Fin d := partner d b
          have ha_low : isLow d a := partner_low_of_high hb_hi
          let v' : Fin d → ℕ := fun k => if k = b then 0 else v k
          have hv_split : v = Pi.single b 1 + v' := by
            ext k; dsimp [v']; by_cases hkb : k = b
            · subst hkb; simp [hvb_eq1]
            · simp [Pi.single_apply, hkb]
          have hwt_v' : wt v' ≤ a.val + 2 := by
            have := congr_arg wt hv_split
            rw [wt_add, wt_single, mul_one] at this
            have ha_val : a.val = d - 3 - b.val := rfl
            simp only [isHigh] at hb_hi; omega
          have hdot_v' : dot c (toR v') = dot lbar (toR v') := by
            refine 𝒦                rfl fun k _ => ?_
            by_cases hvk0 : v' k = 0
            · simp [toR, hvk0]
            · have hk_low : isLow d k := by
                have h1 : (k.val + 2) * v' k ≤ wt v' :=
                  𝒩                    (f := fun j : Fin d => (j.val + 2) * v' j)
                    (fun _ _ => 𝒬           _) (𝒞               k)
                have hv'k1 : 1 ≤ v' k := by omega
                have h2 : k.val + 2 ≤ a.val + 2 := by nlinarith
                simp only [isLow] at ha_low ⊢; omega
              dsimp [c]; rw [if_pos hk_low]
          have hcb : c b = C - lbar a := by
            dsimp [c]
            rw [if_neg (by simp only [isLow, isHigh] at hb_hi ⊢; omega),
              if_neg (by simp only [isMid, isHigh] at hb_hi ⊢; omega), if_pos hb_hi]
          rw [hv_split, toR_add, dot_add, toR_single, 𝒯           , dot_single_one, hcb, hdot_v']
          have := hlbar_super a v' hwt_v'
          linarith
        · push Not at hhi
          by_cases hmid : ∃ r : Fin d, isMid d r ∧ 1 ≤ v r
          · obtain ⟨r, hr_mid, hvr1⟩ := hmid
            have hvr_le2 : v r ≤ 2 := by
              have h1 : (r.val + 2) * v r ≤ wt v :=
                𝒩                    (f := fun k : Fin d => (k.val + 2) * v k)
                  (fun _ _ => 𝒬           _) (𝒞               r)
              simp only [isMid] at hr_mid; nlinarith
            have hcr : c r = C / 2 := by
              dsimp [c]
              rw [if_neg (by simp only [isLow, isMid] at hr_mid ⊢; omega), if_pos hr_mid]
            rcases (show v r = 2 ∨ v r = 1 by omega) with hvr2 | hvr1'
            · have hv_eq : v = Pi.single r 2 := by
                ext k
                by_cases hkr : k = r
                · subst hkr; simp [hvr2]
                · simp only [Pi.single_apply, hkr, ↓reduceIte]
                  have hpair : (r.val + 2) * v r + (k.val + 2) * v k ≤ wt v :=
                    pair_wt_le v (Ne.symm hkr)
                  simp only [isMid] at hr_mid
                  rw [hvr2] at hpair
                  by_contra hvk_ne
                  have hvk1 : 1 ≤ v k := by omega
                  nlinarith
              rw [hv_eq, toR_single, dot_single, hcr]; push_cast; linarith
            · let v' : Fin d → ℕ := fun k => if k = r then 0 else v k
              have hv_split : v = Pi.single r 1 + v' := by
                ext k; dsimp [v']; by_cases hkr : k = r
                · subst hkr; simp [hvr1']
                · simp [Pi.single_apply, hkr]
              have hwt_v' : 2 * wt v' ≤ d + 1 := by
                have := congr_arg wt hv_split
                rw [wt_add, wt_single, mul_one] at this
                simp only [isMid] at hr_mid; omega
              have h2v'_mem : 2 • v' ∈ Vnat d := by
                change wt (2 • v') ≤ d + 1; rw [wt_smul]; exact hwt_v'
              have hdot_v' : dot c (toR v') = dot lbar (toR v') := by
                refine 𝒦                rfl fun k _ => ?_
                by_cases hvk0 : v' k = 0
                · simp [toR, hvk0]
                · have hk_low : isLow d k := by
                    have hkr : k ≠ r := fun he => by subst he; simp [v'] at hvk0
                    have h1 : (k.val + 2) * v' k ≤ wt v' :=
                      𝒩                    (f := fun j : Fin d => (j.val + 2) * v' j)
                        (fun _ _ => 𝒬           _) (𝒞               k)
                    have hne_val : k.val ≠ r.val := fun he => hkr (Fin.ext he)
                    have hv'k1 : 1 ≤ v' k := by omega
                    have hk_le : k.val + 2 ≤ wt v' := by nlinarith
                    simp only [isLow, isMid] at hr_mid ⊢; omega
                  dsimp [c]; rw [if_pos hk_low]
              have h2lbar : 2 * dot lbar (toR v') ≤ C := by
                have h := hlbar_le (2 • v') h2v'_mem
                have htoR2 : toR (2 • v') = (2 : ℝ) • toR v' := by ext k; simp [toR]
                rw [htoR2, dot_smul] at h; exact h
              rw [hv_split, toR_add, dot_add, toR_single, 𝒯           , dot_single_one, hcr, hdot_v']
              linarith
          · push Not at hmid
            have hdot_eq : dot c (toR v) = dot lbar (toR v) := by
              refine 𝒦                rfl fun k _ => ?_
              by_cases hvk0 : v k = 0
              · simp [toR, hvk0]
              · have hk_low : isLow d k := by
                  have hne1 : k ≠ ⟨d - 1, by omega⟩ := fun he => by subst he; omega
                  have hne2 : k ≠ ⟨d - 2, by omega⟩ := fun he => by subst he; omega
                  have hnhi : ¬ isHigh d k := fun hh => by have := hhi k hh; omega
                  have hnmid : ¬ isMid d k := fun hm => by have := hmid k hm; omega
                  have hv1 : k.val ≠ d - 1 := fun he => hne1 (Fin.ext he)
                  have hv2 : k.val ≠ d - 2 := fun he => hne2 (Fin.ext he)
                  simp only [isLow, isMid, isHigh] at hnhi hnmid ⊢; omega
                dsimp [c]; rw [if_pos hk_low]
            rw [hdot_eq]; exact hlbar_le v hv
  have hc_W : ∀ i ∈ Widx d, dot c (toR (wGen d i)) = C := by
    intro i hi
    rw [mem_Widx_iff] at hi
    unfold wGen
    split_ifs with h1 h2
    · rw [toR_add, dot_add, toR_single, toR_single, 𝒯           , dot_single_one, dot_single_one]
      have hp_hi := partner_high_of_low h1
      have hpp := partner_partner i (by simp only [isLow] at h1; omega)
      have hci : c i = lbar i := by dsimp [c]; rw [if_pos h1]
      have hcp : c (partner d i) = C - lbar i := by
        dsimp [c]
        rw [if_neg (by simp only [isLow, isHigh] at hp_hi ⊢; omega),
          if_neg (by simp only [isMid, isHigh] at hp_hi ⊢; omega), if_pos hp_hi, hpp]
      linarith
    · rw [toR_single, dot_single]
      have hci : c i = C / 2 := by
        dsimp [c]; rw [if_neg h1, if_pos h2]
      rw [hci]; push_cast; ring
    · rw [toR_single, 𝒯           , dot_single_one]
      dsimp [c]; rw [if_neg h1, if_neg h2, if_neg hi]
  -- Define G and S
  let G : Set (Fin d → ℝ) := {x ∈ K d | dot c x = C}
  let S : Finset (Fin d) := 𝒢.filter           (fun j : Fin d => l j < c j)
  have hGW : IsWFace d G := by
    refine ⟨dot_eq_exposed_isExposed c C hc_le, ?_, ?_⟩
    · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨subset_convexHull ℝ _ ⟨wGen d i, wGen_mem_Vnat i, rfl⟩, hc_W i hi⟩
    · intro hEq
      have h0G : (0 : Fin d → ℝ) ∈ G := hEq.symm ▸ zero_mem_K d
      have : (0 : ℝ) = C := by simpa [G, dot_zero] using h0G.2
      linarith
  have hFG : {x ∈ K d | dot l x = C} ⊆ G := by
    intro x ⟨hxK, hxl⟩
    refine ⟨hxK, le_antisymm (K_le_of_Vnat_le hc_le x hxK) ?_⟩
    rw [← hxl]
    refine 𝓋                 fun j _ => mul_le_mul_of_nonneg_right (hc_ge_l j) (K_nonneg hxK j)
  refine ⟨G, S, hGW, hFG, ?_⟩
  ext x
  simp only [mem_ofPred_eq, G, S, 𝒜                , 𝒞              , true_and]
  constructor
  · rintro ⟨hxK, hxl⟩
    have hxc : dot c x = C := (hFG ⟨hxK, hxl⟩).2
    refine ⟨⟨hxK, hxc⟩, fun j hjlt => ?_⟩
    have hsum0 : ∑ k : Fin d, (c k - l k) * x k = 0 := by
      have : ∑ k : Fin d, (c k - l k) * x k = dot c x - dot l x := by
        simp [dot, sub_mul, 𝒴                     ]
      linarith
    have hnn_term : ∀ k ∈ (𝒢           : Finset (Fin d)), 0 ≤ (c k - l k) * x k :=
      fun k _ => mul_nonneg (sub_nonneg.mpr (hc_ge_l k)) (K_nonneg hxK k)
    have hzero := (𝒻                                hnn_term).mp hsum0 j (𝒞               j)
    rcases mul_eq_zero.mp hzero with hcl | hxj
    · linarith
    · exact hxj
  · rintro ⟨⟨hxK, hxc⟩, hxS⟩
    refine ⟨hxK, ?_⟩
    have hdiff : dot c x - dot l x = 0 := by
      have : dot c x - dot l x = ∑ k : Fin d, (c k - l k) * x k := by
        simp [dot, sub_mul, 𝒴                     ]
      rw [this]
      refine 𝒲                  fun k _ => ?_
      rcases lt_or_eq_of_le (hc_ge_l k) with hlt | heq
      · rw [hxS k hlt, mul_zero]
      · rw [heq, sub_self, zero_mul]
    linarith

private noncomputable def minWFace (d : ℕ) (F : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  ⋂₀ {G : Set (Fin d → ℝ) | IsWFace d G ∧ F ⊆ G}

private lemma minWFace_props {d : ℕ} (hd : 2 ≤ d) {F : Set (Fin d → ℝ)}
    (hexp : IsExposed ℝ (K d) F) (hne : F.Nonempty) (h0 : (0 : Fin d → ℝ) ∉ F) :
    IsWFace d (minWFace d F) ∧ F ⊆ minWFace d F ∧
    (∀ G, IsWFace d G → F ⊆ G → minWFace d F ⊆ G) ∧
    ∃ S : Finset (Fin d), F = {x ∈ minWFace d F | ∀ j ∈ S, x j = 0} := by
  obtain ⟨G0, S0, hG0W, hFG0, hF_eq⟩ := exists_wface_lifting hd hexp hne h0
  set cal : Set (Set (Fin d → ℝ)) := {G | IsWFace d G ∧ F ⊆ G}
  have hcal_fin : cal.Finite := (Kexp_finite d).subset (fun G hG => wface_sub_Kexp hd hG.1)
  have hcal_ne : hcal_fin.toFinset.Nonempty := ⟨G0, hcal_fin.mem_toFinset.mpr ⟨hG0W, hFG0⟩⟩
  have hmin_eq : minWFace d F = ⋂₀ (hcal_fin.toFinset : Set (Set (Fin d → ℝ))) := by
    rw [minWFace, 𝔑                      ]
  have hmin_exp : IsExposed ℝ (K d) (minWFace d F) := by
    rw [hmin_eq]
    exact IsExposed.sInter hcal_ne (fun G hG => (hcal_fin.mem_toFinset.mp hG).1.1)
  have hmin_W : toR '' Wnat d ⊆ minWFace d F := by
    intro x hx G hG; exact hG.1.2.1 hx
  have hmin_sub_G0 : minWFace d F ⊆ G0 := 𝓷                        ⟨hG0W, hFG0⟩
  have hmin_ne_K : minWFace d F ≠ K d := fun hEq =>
    hG0W.2.2 (𝒹                   hG0W.1.subset (hEq ▸ hmin_sub_G0))
  have hmin_isW : IsWFace d (minWFace d F) := ⟨hmin_exp, hmin_W, hmin_ne_K⟩
  have hF_sub : F ⊆ minWFace d F := Set.subset_sInter (fun _ hG => hG.2)
  refine ⟨hmin_isW, hF_sub, fun G hGW hFG => 𝓷                        ⟨hGW, hFG⟩, S0, ?_⟩
  ext x
  simp only [mem_ofPred_eq]
  constructor
  · intro hxF
    have hxG0 : x ∈ {y ∈ G0 | ∀ j ∈ S0, y j = 0} := hF_eq ▸ hxF
    exact ⟨hF_sub hxF, hxG0.2⟩
  · rintro ⟨hxm, hxS⟩
    rw [hF_eq]; exact ⟨hmin_sub_G0 hxm, hxS⟩

private lemma minWFace_eq_FW_iff {d : ℕ} (hd : 2 ≤ d) {F : Set (Fin d → ℝ)}
    (hexp : IsExposed ℝ (K d) F) (hne : F.Nonempty) (h0 : (0 : Fin d → ℝ) ∉ F) :
    minWFace d F = FW d ↔ F ⊆ FW d := by
  obtain ⟨hW, hFsub, hmin, _⟩ := minWFace_props hd hexp hne h0
  constructor
  · intro hEq; rwa [← hEq]
  · intro hsub
    apply 𝒹                   (hmin (FW d) (FW_isWFace hd) hsub)
    rw [exposed_eq_convexHull_Vface (FW_isExposed hd) (wface_nonempty hd (FW_isWFace hd)), Vface_FW hd]
    refine convexHull_min hW.2.1 ?_
    obtain ⟨w⟩ := exists_WFunc hd hW
    rw [w.hG]
    intro x ⟨hxK, hxl⟩ y ⟨hyK, hyl⟩ a b ha hb hab
    refine ⟨convex_convexHull ℝ _ hxK hyK ha hb hab, ?_⟩
    rw [dot_add, dot_smul, dot_smul, hxl, hyl]; linear_combination hab

/-! ### Section 5: Bucket 0 (0 ∈ F) and Bucket 1 (F ⊆ F_W) polynomial sums -/

private def coordZeroSubmodule (d : ℕ) (S : Finset (Fin d)) : Submodule ℝ (Fin d → ℝ) where
  carrier := {v : Fin d → ℝ | ∀ j ∈ S, v j = 0}
  add_mem' := fun ha hb j hj => by simp [ha j hj, hb j hj]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ hx j hj => by simp [hx j hj]

private lemma finrank_coordZeroSubmodule (d : ℕ) (S : Finset (Fin d)) :
    Module.finrank ℝ (coordZeroSubmodule d S) = d - S.card := by
  let φ : (Fin d → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun v j => v j.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker φ = coordZeroSubmodule d S := by
    ext v; simp [LinearMap.mem_ker, φ, coordZeroSubmodule, funext_iff]
  have hsurj : 𝓨                   φ := by
    intro y
    refine ⟨fun k => if hk : k ∈ S then y ⟨k, hk⟩ else 0, ?_⟩
    ext ⟨j, hj⟩; simp [φ, hj]
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fintype_fun_eq_card, 𝓓               , hker] at hrn
  omega

private lemma bucket0_sum (d : ℕ) :
    ∑ F ∈ (Kexp_finite d).toFinset.filter (fun F => (0 : Fin d → ℝ) ∈ F),
      (X - 1 : ℤ[X]) ^ (d - 1 - Module.finrank ℝ (vectorSpan ℝ F)) =
    ∑ k ∈ 𝓎            d, (X : ℤ[X]) ^ k := by
  let slice0 : Finset (Fin d) → Set (Fin d → ℝ) := fun S => {x ∈ K d | ∀ j ∈ S, x j = 0}
  have hslice0_mem : ∀ S : Finset (Fin d), S.Nonempty → slice0 S ∈ Kexp d ∧ (0 : Fin d → ℝ) ∈ slice0 S := by
    intro S hSne
    let lS : Fin d → ℝ := fun j => if j ∈ S then -1 else 0
    have hlS_le : ∀ v ∈ Vnat d, dot lS (toR v) ≤ 0 := fun v _ => by
      refine 𝔘                 fun j _ => ?_
      dsimp [lS, toR]; split_ifs
      · linarith [𝓇               (α := ℝ) (v j)]
      · simp
    have hEq : slice0 S = {x ∈ K d | dot lS x = 0} := by
      ext x; simp only [slice0, mem_ofPred_eq, and_congr_right_iff]
      intro hxK
      have hdot_eq : dot lS x = - ∑ j ∈ S, x j := by
        simp [dot, lS, 𝓧             , 𝔧                         ]
      rw [hdot_eq, neg_eq_zero]
      exact (𝒻                                (fun j _ => K_nonneg hxK j)).symm
    have h0mem : (0 : Fin d → ℝ) ∈ slice0 S := ⟨zero_mem_K d, fun _ _ => rfl⟩
    have hneK : slice0 S ≠ K d := by
      intro hEqK
      obtain ⟨j, hj⟩ := hSne
      have : Pi.single j (1 : ℝ) ∈ slice0 S := hEqK.symm ▸ single_mem_K j
      have := this.2 j hj; simp at this
    exact ⟨⟨hEq ▸ dot_eq_exposed_isExposed lS 0 hlS_le, ⟨0, h0mem⟩, hneK⟩, h0mem⟩
  have hslice0_dim : ∀ S : Finset (Fin d),
      Module.finrank ℝ (vectorSpan ℝ (slice0 S)) = d - S.card := by
    intro S
    have hvsp : vectorSpan ℝ (slice0 S) = coordZeroSubmodule d S := by
      apply le_antisymm
      · rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨x, hx, y, hy, rfl⟩ j hj
        change x j - y j = 0; rw [hx.2 j hj, hy.2 j hj, sub_self]
      · intro v hv
        have hv_eq : v = ∑ j ∈ Sᶜ, v j • (Pi.single j (1 : ℝ) - 0) := by
          ext k
          simp only [𝒪               , Pi.smul_apply, sub_zero, smul_eq_mul, Pi.single_apply,
            mul_ite, mul_one, mul_zero]
          by_cases hk : k ∈ S
          · simp [hk, hv k hk]
          · simp [hk]
        rw [hv_eq]
        refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
        have hjnot : j ∉ S := 𝔤.mp                hj
        have hmem_ej : Pi.single j (1 : ℝ) ∈ slice0 S :=
          ⟨single_mem_K j, fun k hk => by simp [show k ≠ j from fun he => hjnot (he ▸ hk)]⟩
        exact vsub_mem_vectorSpan ℝ hmem_ej ⟨zero_mem_K d, fun _ _ => rfl⟩
    rw [hvsp]
    exact finrank_coordZeroSubmodule d S
  have hbij : ∑ F ∈ (Kexp_finite d).toFinset.filter (fun F => (0 : Fin d → ℝ) ∈ F),
      (X - 1 : ℤ[X]) ^ (d - 1 - Module.finrank ℝ (vectorSpan ℝ F)) =
      ∑ S ∈ (𝒢           : Finset (Finset (Fin d))).filter 𝓊              ,
        (X - 1 : ℤ[X]) ^ (S.card - 1) := by
    symm
    refine 𝓣               slice0 ?_ ?_ ?_ ?_
    · intro S hS
      rw [𝒜                ] at hS ⊢
      have hm := hslice0_mem S hS.2
      exact ⟨(Kexp_finite d).mem_toFinset.mpr hm.1, hm.2⟩
    · intro S1 _ S2 _ hEq
      ext j
      constructor
      · intro hj1
        by_contra hj2
        have hmem : Pi.single j (1 : ℝ) ∈ slice0 S2 :=
          ⟨single_mem_K j, fun k hk => by simp [Pi.single_apply, show k ≠ j from fun he => hj2 (he ▸ hk)]⟩
        rw [← hEq] at hmem
        have := hmem.2 j hj1; simp at this
      · intro hj2
        by_contra hj1
        have hmem : Pi.single j (1 : ℝ) ∈ slice0 S1 :=
          ⟨single_mem_K j, fun k hk => by simp [Pi.single_apply, show k ≠ j from fun he => hj1 (he ▸ hk)]⟩
        rw [hEq] at hmem
        have := hmem.2 j hj2; simp at this
    · intro F hF
      rw [𝒷             , 𝒜                , 𝓀                      ] at hF
      obtain ⟨l, C, hle, hFeq⟩ := exposed_exists_dot hF.1.1 hF.1.2.1
      have hC0 : C = 0 := by
        have : (0 : Fin d → ℝ) ∈ {x ∈ K d | dot l x = C} := hFeq ▸ hF.2
        simpa [dot_zero] using this.2.symm
      subst hC0
      have hlj_le : ∀ j : Fin d, l j ≤ 0 := fun j => by
        simpa [toR_single, dot_single_one] using hle (Pi.single j 1) (single_mem_Vnat j)
      let S : Finset (Fin d) := 𝒢.filter           (fun j : Fin d => l j < 0)
      have hSne : S.Nonempty := by
        by_contra hemp
        rw [𝔡                               ] at hemp
        have hl0 : ∀ j, l j = 0 := fun j => by
          have : j ∉ S := hemp.symm ▸ 𝔣                   j
          simp only [S, 𝒜                , 𝒞              , true_and, not_lt] at this
          linarith [hlj_le j]
        apply hF.1.2.2
        rw [hFeq]; ext x; simp [dot, hl0]
      refine ⟨S, by simp [hSne], ?_⟩
      symm
      rw [hFeq]; ext x; simp only [slice0, mem_ofPred_eq, and_congr_right_iff]
      intro hxK
      have hnn : ∀ j ∈ (𝒢           : Finset (Fin d)), 0 ≤ (- l j) * x j :=
        fun j _ => mul_nonneg (neg_nonneg.mpr (hlj_le j)) (K_nonneg hxK j)
      have hneg : dot l x = 0 ↔ ∑ j : Fin d, (- l j) * x j = 0 := by
        have : ∑ j : Fin d, (- l j) * x j = - dot l x := by simp [dot, 𝔙                     ]
        rw [this, neg_eq_zero]
      rw [hneg, 𝒻                                hnn]
      constructor
      · intro h j hj
        have hlt : l j < 0 := (𝒜.mp                 hj).2
        rcases mul_eq_zero.mp (h j (𝒞               j)) with hl | hx
        · linarith
        · exact hx
      · intro h j _
        rcases lt_or_eq_of_le (hlj_le j) with hlt | heq
        · rw [h j (𝒜.mpr                 ⟨𝒞               j, hlt⟩), mul_zero]
        · rw [heq, neg_zero, zero_mul]
    · intro S hS
      rw [hslice0_dim S]
      have h1 : 1 ≤ S.card := 𝓲.mpr               (𝒜.mp                 hS).2
      have hle : S.card ≤ d := by
        calc S.card ≤ (𝒢           : Finset (Fin d)).card := 𝔪                   S
          _ = d := 𝓬                d
      congr 1; omega
  rw [hbij]
  -- Multiply both sides by (X - 1) in ℤ[X]
  have hne0 : (X - 1 : ℤ[X]) ≠ 0 := by
    intro h; have := congr_arg (fun p : ℤ[X] => p.coeff 1) h; simp [𝓴                   ] at this
  apply mul_left_cancel₀ hne0
  rw [𝒸             ]
  have hL : ∑ S ∈ (𝒢           : Finset (Finset (Fin d))).filter 𝓊              ,
      (X - 1 : ℤ[X]) * (X - 1 : ℤ[X]) ^ (S.card - 1) =
      ((X - 1 : ℤ[X]) + 1) ^ d - 1 := by
    have hpow : ∀ S ∈ (𝒢           : Finset (Finset (Fin d))).filter 𝓊              ,
        (X - 1 : ℤ[X]) * (X - 1 : ℤ[X]) ^ (S.card - 1) = (X - 1 : ℤ[X]) ^ S.card := by
      intro S hS
      have h1 : 1 ≤ S.card := 𝓲.mpr               (𝒜.mp                 hS).2
      rw [← pow_succ', Nat.sub_add_cancel h1]
    rw [𝒦                rfl hpow]
    have hfull : ∑ S : Finset (Fin d), (X - 1 : ℤ[X]) ^ S.card = ((X - 1 : ℤ[X]) + 1) ^ d := by
      have h1 : ∑ S ∈ (𝒢           : Finset (Fin d)).powerset, (X - 1 : ℤ[X]) ^ S.card =
          ∑ k ∈ 𝓎            ((𝒢           : Finset (Fin d)).card + 1),
            ((𝒢           : Finset (Fin d)).card.choose k) • (X - 1 : ℤ[X]) ^ k :=
        𝓮                              (f := fun k => (X - 1 : ℤ[X]) ^ k)
      rw [𝔟                   , 𝔅               , 𝓬               ] at h1
      rw [h1, add_pow]
      refine 𝒦                rfl fun k _ => by simp [mul_comm]
    have hsplit : (𝒢           : Finset (Finset (Fin d))) =
        insert ∅ ((𝒢           : Finset (Finset (Fin d))).filter 𝓊              ) := by
      ext S; by_cases hS : S = ∅ <;> simp [hS, 𝓳                           ]
    rw [hsplit, 𝓒                 (by simp)] at hfull
    simp only [𝔬                , pow_zero] at hfull
    linear_combination hfull
  rw [hL, sub_add_cancel]
  have hR : (X - 1 : ℤ[X]) * ∑ k ∈ 𝓎            d, (X : ℤ[X]) ^ k = X ^ d - 1 := by
    rw [mul_comm]; exact geom_sum_mul (X : ℤ[X]) d
  exact hR.symm

private lemma powerset_poly_identity {α : Type*} (s : Finset α) (a : ℕ) :
    ∑ S ∈ s.powerset, (X - 1 : ℤ[X]) ^ (a + S.card) =
      (X - 1 : ℤ[X]) ^ a * (X : ℤ[X]) ^ s.card := by
  have h1 : ∑ S ∈ s.powerset, (X - 1 : ℤ[X]) ^ (a + S.card) =
      ∑ k ∈ 𝓎            (s.card + 1), (s.card.choose k) • (X - 1 : ℤ[X]) ^ (a + k) :=
    𝓮                              (f := fun k => (X - 1 : ℤ[X]) ^ (a + k))
  rw [h1]
  have h2 : ∑ k ∈ 𝓎            (s.card + 1), (s.card.choose k : ℤ[X]) * (X - 1 : ℤ[X]) ^ (a + k) =
      (X - 1 : ℤ[X]) ^ a * ∑ k ∈ 𝓎            (s.card + 1), (s.card.choose k : ℤ[X]) * (X - 1 : ℤ[X]) ^ k := by
    rw [𝒸             ]
    refine 𝒦                rfl fun k _ => by rw [pow_add]; ring
  simp only [nsmul_eq_mul]
  rw [h2]
  congr 1
  have hbin := add_pow (X - 1 : ℤ[X]) 1 s.card
  rw [sub_add_cancel] at hbin
  rw [hbin]
  refine 𝒦                rfl fun k _ => by simp [mul_comm]

private lemma bucket1_sum {d : ℕ} (hd : 2 ≤ d) :
    (X - 1 : ℤ[X]) ^ d +
      ∑ F ∈ (Kexp_finite d).toFinset.filter (fun F => (0 : Fin d → ℝ) ∉ F ∧ minWFace d F = FW d),
        (X - 1 : ℤ[X]) ^ (d - 1 - Module.finrank ℝ (vectorSpan ℝ F)) =
    (X - 1 : ℤ[X]) ^ (d - ((d + 1) / 2 + 1)) * (X : ℤ[X]) ^ ((d + 1) / 2 + 1) := by
  let faceW : Finset (Fin d) → Set (Fin d → ℝ) :=
    fun T => {x ∈ FW d | ∀ j ∈ Widx d \ T, x j = 0}
  have hfaceW_exp : ∀ T : Finset (Fin d), IsExposed ℝ (K d) (faceW T) := by
    intro T
    let lT : Fin d → ℝ := fun j => phi d j - if j ∈ Widx d \ T then 1 else 0
    have hlT_le : ∀ v ∈ Vnat d, dot lT (toR v) ≤ ((d - 1 : ℕ) : ℝ) := fun v hv => by
      have h1 := dot_phi_le hd hv
      have h2 : dot lT (toR v) = dot (phi d) (toR v) - ∑ j ∈ Widx d \ T, (v j : ℝ) := by
        simp only [dot, lT, sub_mul, 𝒴                     , ite_mul, one_mul, zero_mul,
          𝓧             , 𝓥                    , add_zero, toR]
        congr 1; refine 𝒦                ?_ (fun _ _ => rfl)
        ext j; simp
      have hnn : 0 ≤ ∑ j ∈ Widx d \ T, (v j : ℝ) := 𝓑                 (fun _ _ => 𝓇               _)
      linarith
    have hEq : faceW T = {x ∈ K d | dot lT x = ((d - 1 : ℕ) : ℝ)} := by
      ext x; simp only [faceW, FW, mem_ofPred_eq]
      have h2 : dot lT x = dot (phi d) x - ∑ j ∈ Widx d \ T, x j := by
        simp only [dot, lT, sub_mul, 𝒴                     , ite_mul, one_mul, zero_mul,
          𝓧             , 𝓥                    , add_zero]
        congr 1; refine 𝒦                ?_ (fun _ _ => rfl)
        ext j; simp
      constructor
      · rintro ⟨⟨hxK, hphi⟩, hx0⟩
        refine ⟨hxK, ?_⟩
        rw [h2, hphi, 𝒲                  (fun j hj => hx0 j hj), sub_zero]
      · rintro ⟨hxK, hlTeq⟩
        have hphi_le := K_le_of_Vnat_le (fun _ hv => dot_phi_le hd hv) x hxK
        have hsum_nn : 0 ≤ ∑ j ∈ Widx d \ T, x j := 𝓑                 (fun j _ => K_nonneg hxK j)
        have hphi_eq : dot (phi d) x = ((d - 1 : ℕ) : ℝ) := by linarith
        have hsum0 : ∑ j ∈ Widx d \ T, x j = 0 := by linarith
        exact ⟨⟨hxK, hphi_eq⟩, (𝒻                                (fun j _ => K_nonneg hxK j)).mp hsum0⟩
    rw [hEq]; exact dot_eq_exposed_isExposed lT ((d - 1 : ℕ) : ℝ) hlT_le
  have hfaceW_Vface : ∀ T : Finset (Fin d), T ⊆ Widx d →
      Vface (faceW T) = wGen d '' (T : Set (Fin d)) := by
    intro T hTW
    ext v
    simp only [Vface, faceW, mem_ofPred_eq, 𝔎            , 𝒷             ]
    constructor
    · rintro ⟨hv, hvFW, hv0⟩
      have hvW : v ∈ Wnat d := (Vface_FW hd) ▸ ⟨hv, hvFW⟩
      rcases hvW with ⟨i, hi, rfl⟩
      refine ⟨i, ?_, rfl⟩
      by_contra hiT
      have hi_diff : i ∈ Widx d \ T := 𝓂.mpr                ⟨𝒷.mp              hi, hiT⟩
      have hpos : 0 < wGen d i i := wGen_diag_pos (𝒷.mp              hi)
      have hzero : (wGen d i i : ℝ) = 0 := hv0 i hi_diff
      have : wGen d i i = 0 := 𝓢.mp                hzero
      omega
    · rintro ⟨i, hiT, rfl⟩
      have hiW : i ∈ Widx d := hTW hiT
      have hv := wGen_mem_Vnat i
      have hvFW : toR (wGen d i) ∈ FW d :=
        ⟨subset_convexHull ℝ _ ⟨wGen d i, hv, rfl⟩, (dot_phi_eq_iff hd hv).mpr ⟨i, hiW, rfl⟩⟩
      refine ⟨hv, hvFW, fun j hj => ?_⟩
      have hjW : j ∈ Widx d := (𝓂.mp                hj).1
      have hne : i ≠ j := fun he => (𝓂.mp                hj).2 (he ▸ hiT)
      simp [toR, wGen_offdiag_zero hjW hne]
  have hfaceW_dim : ∀ T : Finset (Fin d), T ⊆ Widx d → T.Nonempty →
      Module.finrank ℝ (vectorSpan ℝ (faceW T)) = T.card - 1 := by
    intro T hTW ⟨i0, hi0⟩
    have hne : (faceW T).Nonempty := by
      have hmem : wGen d i0 ∈ Vface (faceW T) := by rw [hfaceW_Vface T hTW]; exact ⟨i0, hi0, rfl⟩
      exact ⟨toR (wGen d i0), hmem.2⟩
    rw [vectorSpan_exposed_eq_Vface (hfaceW_exp T) hne, hfaceW_Vface T hTW]
    -- Show linear independence of {toR (wGen d i) - toR (wGen d i0) | i ∈ T.erase i0}
    let b : (T.erase i0) → (Fin d → ℝ) := fun i => toR (wGen d i.1) - toR (wGen d i0)
    have hspan : vectorSpan ℝ (toR '' (wGen d '' (T : Set (Fin d)))) = Submodule.span ℝ (𝓙         b) := by
      apply le_antisymm
      · rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨_, ⟨_, ⟨i, hiT, rfl⟩, rfl⟩, _, ⟨_, ⟨j, hjT, rfl⟩, rfl⟩, rfl⟩
        change toR (wGen d i) - toR (wGen d j) ∈ Submodule.span ℝ (𝓙         b)
        have hmem_one : ∀ k ∈ T, toR (wGen d k) - toR (wGen d i0) ∈ Submodule.span ℝ (𝓙         b) := by
          intro k hk
          by_cases hki0 : k = i0
          · subst hki0; simp
          · exact Submodule.subset_span ⟨⟨k, 𝓉.mpr                ⟨hki0, hk⟩⟩, rfl⟩
        have heq : toR (wGen d i) - toR (wGen d j) =
            (toR (wGen d i) - toR (wGen d i0)) - (toR (wGen d j) - toR (wGen d i0)) := by abel
        rw [heq]
        exact Submodule.sub_mem _ (hmem_one i hiT) (hmem_one j hjT)
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact vsub_mem_vectorSpan ℝ
          ⟨wGen d i.1, ⟨i.1, (𝓉.mp                i.2).2, rfl⟩, rfl⟩
          ⟨wGen d i0, ⟨i0, hi0, rfl⟩, rfl⟩
    have hli : LinearIndependent ℝ b := by
      rw [𝔖                            ]
      intro g hg k
      have hcoord := congr_fun hg k.1
      simp only [𝒪               , Pi.smul_apply, smul_eq_mul, Pi.zero_apply, b, Pi.sub_apply] at hcoord
      have hkW : k.1 ∈ Widx d := hTW (𝓉.mp                k.2).2
      have hkne0 : k.1 ≠ i0 := (𝓉.mp                k.2).1
      have hsum_eq : ∑ i : T.erase i0, g i * (toR (wGen d i.1) k.1 - toR (wGen d i0) k.1) =
          g k * (wGen d k.1 k.1 : ℝ) := by
        rw [𝓁                    k]
        · simp [toR, wGen_offdiag_zero hkW hkne0.symm]
        · intro i _ hik
          have hine : i.1 ≠ k.1 := fun h => hik (Subtype.ext h)
          simp [toR, wGen_offdiag_zero hkW hine, wGen_offdiag_zero hkW hkne0.symm]
        · intro h; exact absurd (𝒞               k) h
      rw [hsum_eq] at hcoord
      have hpos : (0 : ℝ) < (wGen d k.1 k.1 : ℝ) := by exact_mod_cast wGen_diag_pos hkW
      rcases mul_eq_zero.mp hcoord with hg0 | hw0
      · exact hg0
      · linarith
    rw [hspan, finrank_span_eq_card hli, 𝓓               , 𝔫                        hi0]
  -- Now reindex Bucket 1 by nonempty T ⊆ Widx d
  have hbij : ∑ F ∈ (Kexp_finite d).toFinset.filter (fun F => (0 : Fin d → ℝ) ∉ F ∧ minWFace d F = FW d),
      (X - 1 : ℤ[X]) ^ (d - 1 - Module.finrank ℝ (vectorSpan ℝ F)) =
      ∑ T ∈ (Widx d).powerset.filter 𝓊              , (X - 1 : ℤ[X]) ^ (d - T.card) := by
    symm
    refine 𝓣               faceW ?_ ?_ ?_ ?_
    · intro T hT
      obtain ⟨hTW, hTne⟩ := 𝒜.mp                 hT
      rw [𝒱                  ] at hTW
      obtain ⟨i0, hi0⟩ := hTne
      have hne : (faceW T).Nonempty := by
        have hm : wGen d i0 ∈ Vface (faceW T) := by rw [hfaceW_Vface T hTW]; exact ⟨i0, hi0, rfl⟩
        exact ⟨toR (wGen d i0), hm.2⟩
      have hsubFW : faceW T ⊆ FW d := fun _ hx => hx.1
      have h0not : (0 : Fin d → ℝ) ∉ faceW T := fun h => zero_notMem_FW hd (hsubFW h)
      have hneK : faceW T ≠ K d := fun hEq => h0not (hEq.symm ▸ zero_mem_K d)
      rw [𝒜                , 𝓀                      ]
      exact ⟨⟨hfaceW_exp T, hne, hneK⟩, h0not,
        (minWFace_eq_FW_iff hd (hfaceW_exp T) hne h0not).mpr hsubFW⟩
    · intro T1 hT1 T2 hT2 hEq
      have h1W : T1 ⊆ Widx d := 𝒱.mp                   (𝒜.mp                 hT1).1
      have h2W : T2 ⊆ Widx d := 𝒱.mp                   (𝒜.mp                 hT2).1
      have hV : wGen d '' (T1 : Set (Fin d)) = wGen d '' (T2 : Set (Fin d)) := by
        rw [← hfaceW_Vface T1 h1W, ← hfaceW_Vface T2 h2W, hEq]
      ext i
      constructor
      · intro hi1
        have : wGen d i ∈ wGen d '' (T2 : Set (Fin d)) := hV ▸ ⟨i, hi1, rfl⟩
        rcases this with ⟨j, hj2, hji⟩
        have := wGen_injOn d (h2W hj2) (h1W hi1) hji
        rwa [← this]
      · intro hi2
        have : wGen d i ∈ wGen d '' (T1 : Set (Fin d)) := hV.symm ▸ ⟨i, hi2, rfl⟩
        rcases this with ⟨j, hj1, hji⟩
        have := wGen_injOn d (h1W hj1) (h2W hi2) hji
        rwa [← this]
    · intro F hF
      rw [𝒷             , 𝒜                , 𝓀                      ] at hF
      have hsubFW : F ⊆ FW d := (minWFace_eq_FW_iff hd hF.1.1 hF.1.2.1 hF.2.1).mp hF.2.2
      have hVF_sub : Vface F ⊆ Wnat d := fun v hv => (Vface_FW hd) ▸ ⟨hv.1, hsubFW hv.2⟩
      let T : Finset (Fin d) := (Widx d).filter (fun i => wGen d i ∈ Vface F)
      have hTW : T ⊆ Widx d := 𝔦                    _ _
      have hVF_eq : Vface F = wGen d '' (T : Set (Fin d)) := by
        ext v; simp only [𝔎            , 𝒷             , T, 𝒜                ]
        constructor
        · intro hvF
          rcases hVF_sub hvF with ⟨i, hiW, rfl⟩
          exact ⟨i, ⟨𝒷.mp              hiW, hvF⟩, rfl⟩
        · rintro ⟨i, ⟨_, hvF⟩, rfl⟩; exact hvF
      have hTne : T.Nonempty := by
        obtain ⟨v, hv⟩ := Vface_nonempty hF.1.1 hF.1.2.1
        rw [hVF_eq] at hv; rcases hv with ⟨i, hiT, _⟩; exact ⟨i, hiT⟩
      refine ⟨T, 𝒜.mpr                 ⟨𝒱.mpr                   hTW, hTne⟩, ?_⟩
      have hfaceT_ne : (faceW T).Nonempty := by
        obtain ⟨i, hiT⟩ := hTne
        have hm : wGen d i ∈ Vface (faceW T) := by rw [hfaceW_Vface T hTW]; exact ⟨i, hiT, rfl⟩
        exact ⟨toR (wGen d i), hm.2⟩
      exact exposed_eq_of_Vface_eq (hfaceW_exp T) hfaceT_ne hF.1.1 hF.1.2.1
        (by rw [hfaceW_Vface T hTW, hVF_eq])
    · intro T hT
      obtain ⟨hTW, hTne⟩ := 𝒜.mp                 hT
      rw [𝒱                  ] at hTW
      rw [hfaceW_dim T hTW hTne]
      have h1 : 1 ≤ T.card := 𝓲.mpr               hTne
      have hle : T.card ≤ d := le_trans (𝓖                   hTW) (by rw [card_Widx hd]; omega)
      congr 1; omega
  rw [hbij]
  have hfull : (X - 1 : ℤ[X]) ^ d +
      ∑ T ∈ (Widx d).powerset.filter 𝓊              , (X - 1 : ℤ[X]) ^ (d - T.card) =
      ∑ T ∈ (Widx d).powerset, (X - 1 : ℤ[X]) ^ (d - T.card) := by
    have hsplit : (Widx d).powerset = insert ∅ ((Widx d).powerset.filter 𝓊              ) := by
      ext T; by_cases hT : T = ∅ <;> simp [hT, 𝓳                           ]
    conv_rhs => rw [hsplit, 𝓒                 (by simp)]
    simp
  rw [hfull]
  set m := (d + 1) / 2 + 1
  have hm_eq : (Widx d).card = m := card_Widx hd
  have hm_le : m ≤ d := by omega
  have hcomp : ∑ T ∈ (Widx d).powerset, (X - 1 : ℤ[X]) ^ (d - T.card) =
      ∑ S ∈ (Widx d).powerset, (X - 1 : ℤ[X]) ^ ((d - m) + S.card) := by
    refine 𝓣               (fun T => Widx d \ T) ?_ ?_ ?_ ?_
    · intro T _; exact 𝒱.mpr                   𝓻                  
    · intro T1 hT1 T2 hT2 hEq
      have h1 := 𝒱.mp                   hT1
      have h2 := 𝒱.mp                   hT2
      have := congr_arg (fun U => Widx d \ U) hEq
      rwa [𝓗                          h1, 𝓗                          h2] at this
    · intro S hS
      have hSW := 𝒱.mp                   hS
      exact ⟨Widx d \ S, 𝒱.mpr                   𝓻                  , 𝓗                          hSW⟩
    · intro T hT
      have hTW := 𝒱.mp                   hT
      have hcard : (Widx d \ T).card = (Widx d).card - T.card := by
        rw [𝔁                , 𝓺.mpr                    hTW]
      have hle : T.card ≤ m := hm_eq ▸ 𝓖                   hTW
      congr 1; omega
  rw [hcomp, powerset_poly_identity (Widx d) (d - m), hm_eq]

/-! ### Section 6: Bucket 2 (W-face G > F_W) Boolean bijection S(G) ≅ 2^{J*(G)} -/

private def sliceG {d : ℕ} (G : Set (Fin d → ℝ)) (S : Finset (Fin d)) : Set (Fin d → ℝ) :=
  {x ∈ G | ∀ j ∈ S, x j = 0}

private lemma sliceG_isExposed {d : ℕ} (hd : 2 ≤ d) {G : Set (Fin d → ℝ)} (hG : IsWFace d G)
    (S : Finset (Fin d)) : IsExposed ℝ (K d) (sliceG G S) := by
  obtain ⟨wf⟩ := exists_WFunc hd hG
  let lS : Fin d → ℝ := fun j => wf.l j - if j ∈ S then 1 else 0
  have hdot : ∀ x, dot lS x = dot wf.l x - ∑ j ∈ S, x j := fun x => by
    simp only [dot, lS, sub_mul, 𝒴                     , ite_mul, one_mul, zero_mul,
      𝓧             , 𝓥                    , add_zero]
    congr 1; refine 𝒦                ?_ (fun _ _ => rfl); ext j; simp
  have hle : ∀ v ∈ Vnat d, dot lS (toR v) ≤ 1 := fun v hv => by
    rw [hdot]
    have h1 := wf.hle v hv
    have hnn : 0 ≤ ∑ j ∈ S, (toR v) j := 𝓑                 (fun _ _ => 𝓇               _)
    linarith
  have hEq : sliceG G S = {x ∈ K d | dot lS x = 1} := by
    ext x; simp only [sliceG, wf.hG, mem_ofPred_eq, hdot]
    constructor
    · rintro ⟨⟨hxK, hxl⟩, hxS⟩
      exact ⟨hxK, by rw [hxl, 𝒲                  hxS, sub_zero]⟩
    · rintro ⟨hxK, hxeq⟩
      have h1 := K_le_of_Vnat_le wf.hle x hxK
      have hnn : 0 ≤ ∑ j ∈ S, x j := 𝓑                 (fun j _ => K_nonneg hxK j)
      have hxl : dot wf.l x = 1 := by linarith
      have hsum0 : ∑ j ∈ S, x j = 0 := by linarith
      exact ⟨⟨hxK, hxl⟩, (𝒻                                (fun j _ => K_nonneg hxK j)).mp hsum0⟩
  rw [hEq]; exact dot_eq_exposed_isExposed lS 1 hle

private lemma Vface_sliceG {d : ℕ} (G : Set (Fin d → ℝ)) (S : Finset (Fin d)) :
    Vface (sliceG G S) = {v ∈ Vface G | ∀ j ∈ S, v j = 0} := by
  ext v
  simp only [Vface, sliceG, mem_ofPred_eq, toR, 𝓢               ]
  tauto

/-! #### Elementary weight arithmetic helpers for Vnat d -/

private lemma v_high_le_one {d : ℕ} {v : Fin d → ℕ} (hv : v ∈ Vnat d)
    {b : Fin d} (hb : isHigh d b) : v b ≤ 1 := by
  have h1 : (b.val + 2) * v b ≤ wt v :=
    𝒩                    (f := fun k : Fin d => (k.val + 2) * v k)
      (fun _ _ => 𝒬           _) (𝒞               b)
  have hwt : wt v ≤ d + 1 := hv
  simp only [isLow, isHigh, isMid, partner_val] at *; nlinarith

private lemma v_eq_wGen_of_pair {d : ℕ} {v : Fin d → ℕ} (hv : v ∈ Vnat d)
    {a : Fin d} (ha : isLow d a) (hva : 1 ≤ v a)
    (hvb : 1 ≤ v (partner d a)) :
    v = wGen d a := by
  set b := partner d a
  have hab : a ≠ b := (partner_ne_self ha).symm
  have hwt : wt v ≤ d + 1 := hv
  have hpair_wt : (a.val + 2) * v a + (b.val + 2) * v b ≤ wt v := by
    have hsub : ({a, b} : Finset (Fin d)) ⊆ 𝒢           := 𝒰                  _
    have := 𝒥                                     (f := fun m_ : Fin d => (m_.val + 2) * v m_) hsub (fun _ _ _ => 𝒬           _)
    rw [𝒳               hab] at this; exact this
  have hsum_ab : (a.val + 2) + (b.val + 2) = d + 1 := by
    dsimp only [b]; simp only [isLow, partner_val] at ha ⊢; omega
  have hva1 : v a = 1 := by nlinarith
  have hvb1 : v b = 1 := by nlinarith
  unfold wGen; rw [if_pos ha]
  ext k
  change v k = (Pi.single a 1 + Pi.single b 1 : Fin d → ℕ) k
  by_cases hka : k = a
  · subst hka; simp [hab, hva1]
  · by_cases hkb : k = b
    · subst hkb; simp [hab.symm, hvb1]
    · simp only [Pi.add_apply, Pi.single_apply, hka, hkb, ↓reduceIte, add_zero]
      have htri : (a.val + 2) * v a + (b.val + 2) * v b + (k.val + 2) * v k ≤ wt v :=
        triple_wt_le v hab hka hkb
      rw [hva1, hvb1, mul_one, mul_one] at htri
      have : (k.val + 2) * v k = 0 := by omega
      rcases mul_eq_zero.mp this with h | h <;> omega

private lemma v_eq_wGen_of_last {d : ℕ} (hd : 2 ≤ d) {v : Fin d → ℕ} (hv : v ∈ Vnat d)
    (h1 : 1 ≤ v ⟨d - 1, by omega⟩) : v = wGen d ⟨d - 1, by omega⟩ := by
  have hwt : wt v ≤ d + 1 := hv
  have hle : (d + 1) * v ⟨d - 1, by omega⟩ ≤ wt v := by
    change (d + 1) * v ⟨d - 1, by omega⟩ ≤ ∑ k : Fin d, (k.val + 2) * v k
    simpa [show d - 1 + 2 = d + 1 by omega] using
      𝒩                    (f := fun k : Fin d => (k.val + 2) * v k)
        (fun _ _ => 𝒬           _) (𝒞               (⟨d - 1, by omega⟩ : Fin d))
  have hv1 : v ⟨d - 1, by omega⟩ = 1 := by nlinarith
  unfold wGen
  rw [if_neg (by simp only [isLow]; omega), if_neg (by simp only [isMid]; omega)]
  ext k
  by_cases hk : k = ⟨d - 1, by omega⟩
  · subst hk; simp [hv1]
  · simp only [Pi.single_apply, hk, ↓reduceIte]
    have hpair : (d + 1) * v ⟨d - 1, by omega⟩ + (k.val + 2) * v k ≤ wt v := by
      simpa [show d - 1 + 2 = d + 1 by omega] using pair_wt_le v (Ne.symm hk)
    rw [hv1, mul_one] at hpair
    have : (k.val + 2) * v k = 0 := by omega
    rcases mul_eq_zero.mp this with h | h <;> omega

private lemma v_eq_wGen_of_penult {d : ℕ} (hd : 2 ≤ d) {v : Fin d → ℕ} (hv : v ∈ Vnat d)
    (h1 : 1 ≤ v ⟨d - 2, by omega⟩) : v = wGen d ⟨d - 2, by omega⟩ := by
  have hwt : wt v ≤ d + 1 := hv
  have hle : d * v ⟨d - 2, by omega⟩ ≤ wt v := by
    change d * v ⟨d - 2, by omega⟩ ≤ ∑ k : Fin d, (k.val + 2) * v k
    simpa [show d - 2 + 2 = d by omega] using
      𝒩                    (f := fun k : Fin d => (k.val + 2) * v k)
        (fun _ _ => 𝒬           _) (𝒞               (⟨d - 2, by omega⟩ : Fin d))
  have hv1 : v ⟨d - 2, by omega⟩ = 1 := by nlinarith
  unfold wGen
  rw [if_neg (by simp only [isLow]; omega), if_neg (by simp only [isMid]; omega)]
  ext k
  by_cases hk : k = ⟨d - 2, by omega⟩
  · subst hk; simp [hv1]
  · simp only [Pi.single_apply, hk, ↓reduceIte]
    have hpair : d * v ⟨d - 2, by omega⟩ + (k.val + 2) * v k ≤ wt v := by
      simpa [show d - 2 + 2 = d by omega] using pair_wt_le v (Ne.symm hk)
    rw [hv1, mul_one] at hpair
    by_contra hvk_ne
    have hvk1 : 1 ≤ v k := by omega
    nlinarith

private lemma v_eq_wGen_of_mid_ge2 {d : ℕ} {v : Fin d → ℕ} (hv : v ∈ Vnat d)
    {r : Fin d} (hr : isMid d r) (h2 : 2 ≤ v r) : v = wGen d r := by
  have hwt : wt v ≤ d + 1 := hv
  have hle : (r.val + 2) * v r ≤ wt v :=
    𝒩                    (f := fun k : Fin d => (k.val + 2) * v k)
      (fun _ _ => 𝒬           _) (𝒞               r)
  have hvr2 : v r = 2 := by simp only [isMid] at hr; nlinarith
  unfold wGen
  rw [if_neg (by simp only [isLow, isMid] at hr ⊢; omega), if_pos hr]
  ext k
  by_cases hk : k = r
  · subst hk; simp [hvr2]
  · simp only [Pi.single_apply, hk, ↓reduceIte]
    have hpair : (r.val + 2) * v r + (k.val + 2) * v k ≤ wt v := pair_wt_le v (Ne.symm hk)
    simp only [isMid] at hr
    rw [hvr2] at hpair
    by_contra hvk_ne
    have hvk1 : 1 ≤ v k := by omega
    nlinarith

private lemma v_other_ge_half_zero {d : ℕ} {v : Fin d → ℕ} (hv : v ∈ Vnat d)
    {b j : Fin d} (hb : isHigh d b) (hvb : 1 ≤ v b) (hj : ¬ isLow d j) (hne : j ≠ b) :
    v j = 0 := by
  have hwt : wt v ≤ d + 1 := hv
  have hpair : (b.val + 2) * v b + (j.val + 2) * v j ≤ wt v := by
    have hsub : ({b, j} : Finset (Fin d)) ⊆ 𝒢           := 𝒰                  _
    have := 𝒥                                     (f := fun m_ : Fin d => (m_.val + 2) * v m_) hsub (fun _ _ _ => 𝒬           _)
    rw [𝒳               (Ne.symm hne)] at this; exact this
  simp only [isLow, isHigh, isMid, partner_val] at *
  by_contra hpos
  have hvj1 : 1 ≤ v j := by omega
  nlinarith

/-! #### Pair classification and J0, Ared, Jstar -/

private def hasLowOnly (d : ℕ) (G : Set (Fin d → ℝ)) (a : Fin d) : Prop :=
  ∃ ha : isLow d a, ∃ u ∈ Vface G, 1 ≤ u a ∧ u (partner d a) = 0

private def hasHighOnly (d : ℕ) (G : Set (Fin d → ℝ)) (a : Fin d) : Prop :=
  ∃ ha : isLow d a, ∃ v ∈ Vface G, v (partner d a) = 1 ∧ v a = 0

private lemma case2_unique_point {d : ℕ} {G : Set (Fin d → ℝ)}
    {a : Fin d} (ha : isLow d a) (hc2 : ¬ hasLowOnly d G a)
    {v : Fin d → ℕ} (hv : v ∈ Vface G) (hva : 1 ≤ v a) : v = wGen d a := by
  have hvb : 1 ≤ v (partner d a) := by
    by_contra h0
    exact hc2 ⟨ha, v, hv, hva, by omega⟩
  exact v_eq_wGen_of_pair hv.1 ha hva hvb

private noncomputable def J0 (d : ℕ) (G : Set (Fin d → ℝ)) : Finset (Fin d) :=
  𝒢.filter           fun j : Fin d =>
    (¬ isLow d j ∧ ¬ isHigh d j) ∨
    (isLow d j ∧ ¬ hasLowOnly d G j) ∨
    (∃ hj : isHigh d j, hasLowOnly d G (partner d j))

private noncomputable def Ared (d : ℕ) (G : Set (Fin d → ℝ)) : Finset (Fin d) :=
  𝒢.filter           fun a : Fin d => hasLowOnly d G a ∧ hasHighOnly d G a

private noncomputable def Jstar (d : ℕ) (G : Set (Fin d → ℝ)) : Finset (Fin d) :=
  J0 d G ∪ Ared d G

private lemma card_J0 {d : ℕ} (hd : 2 ≤ d) (G : Set (Fin d → ℝ)) :
    (J0 d G).card = (d + 1) / 2 + 1 := by
  rw [← card_Widx hd]
  let f : Fin d → Fin d := fun j =>
    if isLow d j ∧ hasLowOnly d G j then
      partner d j
    else j
  symm
  refine 𝔭               (fun j _ => f j) ?_ ?_ ?_
  · intro j hj
    rw [mem_Widx_iff] at hj
    simp only [J0, 𝒜                , 𝒞              , true_and, f]
    by_cases h1 : isLow d j ∧ hasLowOnly d G j
    · rw [if_pos h1]
      right; right
      refine ⟨partner_high_of_low h1.1, ?_⟩
      simpa [partner_partner j (by simp only [isLow] at h1; omega)] using h1.2
    · rw [if_neg h1]
      by_cases hlow : isLow d j
      · right; left; exact ⟨hlow, fun h => h1 ⟨hlow, h⟩⟩
      · left; exact ⟨hlow, hj⟩
  · intro j1 hj1 j2 hj2 hEq
    rw [mem_Widx_iff] at hj1 hj2
    dsimp [f] at hEq
    by_cases h1 : isLow d j1 ∧ hasLowOnly d G j1 <;>
    by_cases h2 : isLow d j2 ∧ hasLowOnly d G j2
    · rw [if_pos h1, if_pos h2] at hEq
      have := congr_arg Fin.val hEq
      simp only [isLow, isHigh, isMid, partner_val] at *; exact Fin.ext (by omega)
    · rw [if_pos h1, if_neg h2] at hEq
      exact absurd (hEq ▸ partner_high_of_low h1.1) hj2
    · rw [if_neg h1, if_pos h2] at hEq
      exact absurd (hEq.symm ▸ partner_high_of_low h2.1) hj1
    · rwa [if_neg h1, if_neg h2] at hEq
  · intro k hk
    simp only [J0, 𝒜                , 𝒞              , true_and] at hk
    rcases hk with ⟨hnl, hnh⟩ | ⟨hl, hnc1⟩ | ⟨hh, hc1⟩
    · refine ⟨k, mem_Widx_iff.mpr hnh, ?_⟩
      dsimp [f]; rw [if_neg (fun h => hnl h.1)]
    · refine ⟨k, mem_Widx_iff.mpr (by simp only [isLow, isHigh, isMid, partner_val] at *; omega), ?_⟩
      dsimp [f]; rw [if_neg (fun h => hnc1 h.2)]
    · let a := partner d k
      have hal : isLow d a := partner_low_of_high hh
      refine ⟨a, mem_Widx_iff.mpr (by simp only [isLow, isHigh, isMid, partner_val] at *; omega), ?_⟩
      dsimp [f]; rw [if_pos ⟨hal, hc1⟩]
      exact partner_partner k hh.1

private lemma card_Jstar_ge {d : ℕ} (hd : 2 ≤ d) (G : Set (Fin d → ℝ)) :
    (d + 1) / 2 + 1 ≤ (Jstar d G).card := by
  rw [← card_J0 hd G]
  exact 𝓖                   𝔞                       

private lemma J0_disjoint_Ared (d : ℕ) (G : Set (Fin d → ℝ)) :
    Disjoint (J0 d G) (Ared d G) := by
  rw [𝓆                   ]
  intro j hj0 hjA
  simp only [J0, Ared, 𝒜                , 𝒞              , true_and] at hj0 hjA
  have hlow : isLow d j := hjA.1.1
  rcases hj0 with ⟨hnl, _⟩ | ⟨_, hnc1⟩ | ⟨hh, _⟩
  · exact hnl hlow
  · exact hnc1 hjA.1
  · simp only [isLow, isHigh, isMid, partner_val] at *; omega

/-! #### Sub-lemma 4.1: Exclusion of non-J* coordinates via ε-perturbation -/

private lemma exclude_type1a {d : ℕ} (hd : 2 ≤ d) {G : Set (Fin d → ℝ)} (hG : IsWFace d G)
    {a : Fin d} (ha : isLow d a) (hc1 : hasLowOnly d G a) (hnoH : ¬ hasHighOnly d G a) :
    ∃ G' : Set (Fin d → ℝ), IsWFace d G' ∧ G' ⊆ G ∧ G' ≠ G ∧ sliceG G {a} ⊆ G' := by
  obtain ⟨wf⟩ := exists_WFunc hd hG
  set b := partner d a
  have hab : a ≠ b := (partner_ne_self ha).symm
  have hb_hi : isHigh d b := partner_high_of_low ha
  -- Q_a = {q | q a = 0 ∧ wt q ≤ a.val + 2}
  have hQa_fin : {q : Fin d → ℕ | q a = 0 ∧ wt q ≤ a.val + 2}.Finite :=
    (Vnat_finite d).subset (fun q hq => by change wt q ≤ d + 1; exact le_trans hq.2 (by omega))
  have hQa_ne : hQa_fin.toFinset.Nonempty := ⟨0, hQa_fin.mem_toFinset.mpr ⟨rfl, by simp [wt_zero]⟩⟩
  have hQa_pos : ∀ q ∈ hQa_fin.toFinset, 0 < wf.l a - dot wf.l (toR q) := by
    intro q hq
    obtain ⟨hqa0, hqwt⟩ := hQa_fin.mem_toFinset.mp hq
    have hqb0 : q b = 0 := by
      by_contra hpos
      have h1 : (b.val + 2) * q b ≤ wt q :=
        𝒩                    (f := fun k : Fin d => (k.val + 2) * q k)
          (fun _ _ => 𝒬           _) (𝒞               b)
      have hqb1 : 1 ≤ q b := by omega
      simp only [isLow, isHigh, isMid, partner_val] at *; dsimp only [b] at *; nlinarith
    have hle := wf.hsuper a q hqwt
    have hne : dot wf.l (toR q) ≠ wf.l a := by
      intro heq
      let v := Pi.single b 1 + q
      have hv_Vnat : v ∈ Vnat d := by
        change wt v ≤ d + 1; rw [wt_add, wt_single, mul_one]
        dsimp only [b]; simp only [isLow, partner_val] at ha ⊢; omega
      have hv_dot : dot wf.l (toR v) = 1 := by
        rw [toR_add, dot_add, toR_single, 𝒯           , dot_single_one, heq]
        have := wf.pair_sum ha; linarith
      have hv_G : v ∈ Vface G := ⟨hv_Vnat, by rw [wf.hG]; exact ⟨subset_convexHull ℝ _ ⟨v, hv_Vnat, rfl⟩, hv_dot⟩⟩
      have hvb1 : v b = 1 := by simp [v, hqb0]
      have hva0 : v a = 0 := by simp [v, hab, hqa0]
      exact hnoH ⟨ha, v, hv_G, hvb1, hva0⟩
    exact lt_of_le_of_ne (sub_nonneg.mpr hle) (Ne.symm (sub_ne_zero.mpr hne.symm))
  obtain ⟨q0, hq0_mem, hq0_min⟩ := hQa_fin.toFinset.exists_min_image (fun q => wf.l a - dot wf.l (toR q)) hQa_ne
  set eps : ℝ := wf.l a - dot wf.l (toR q0)
  have heps_pos : 0 < eps := hQa_pos q0 hq0_mem
  have heps_le : ∀ q : Fin d → ℕ, q a = 0 → wt q ≤ a.val + 2 → dot wf.l (toR q) + eps ≤ wf.l a := by
    intro q hqa0 hqwt
    have := hq0_min q (hQa_fin.mem_toFinset.mpr ⟨hqa0, hqwt⟩)
    linarith
  let lt : Fin d → ℝ := fun j => if j = a then wf.l a - eps else if j = b then wf.l b + eps else wf.l j
  have hdot_lt : ∀ v : Fin d → ℕ, dot lt (toR v) = dot wf.l (toR v) - eps * (v a : ℝ) + eps * (v b : ℝ) := by
    intro v
    have hdiff : dot lt (toR v) - dot wf.l (toR v) = - eps * (v a : ℝ) + eps * (v b : ℝ) := by
      have : dot lt (toR v) - dot wf.l (toR v) = ∑ j : Fin d, (lt j - wf.l j) * (v j : ℝ) := by
        simp [dot, toR, sub_mul, 𝒴                     ]
      rw [this]
      have hsub : ({a, b} : Finset (Fin d)) ⊆ 𝒢           := 𝒰                  _
      rw [← 𝓪                 hsub]
      · rw [𝒳               hab]; simp [lt, hab.symm]; try ring
      · intro j _ hj; simp only [𝓌                , 𝒶                   , not_or] at hj
        simp [lt, hj.1, hj.2]
    linarith
  have hlt_le : ∀ v ∈ Vnat d, dot lt (toR v) ≤ 1 := by
    intro v hv
    rw [hdot_lt]
    have hvb_le1 := v_high_le_one hv hb_hi
    by_cases hvb0 : v b = 0
    · rw [hvb0]; simp only [𝒽            , mul_zero, add_zero]
      have h1 := wf.hle v hv
      have hnn : 0 ≤ eps * (v a : ℝ) := mul_nonneg (le_of_lt heps_pos) (𝓇               _)
      linarith
    · have hvb1 : v b = 1 := by omega
      by_cases hva0 : v a = 0
      · let q : Fin d → ℕ := fun k => if k = b then 0 else v k
        have hv_eq : v = Pi.single b 1 + q := by
          ext k; dsimp [q]; by_cases hkb : k = b
          · subst hkb; simp [hvb1]
          · simp [Pi.single_apply, hkb]
        have hqwt : wt q ≤ a.val + 2 := by
          have := congr_arg wt hv_eq
          rw [wt_add, wt_single, mul_one] at this
          have hwt : wt v ≤ d + 1 := hv
          dsimp only [b] at this; simp only [isLow, partner_val] at ha this; omega
        have hqa0 : q a = 0 := by dsimp [q]; rw [if_neg hab]; exact hva0
        have hqle := heps_le q hqa0 hqwt
        have hdotv : dot wf.l (toR v) = wf.l b + dot wf.l (toR q) := by
          rw [hv_eq, toR_add, dot_add, toR_single, 𝒯           , dot_single_one]
        rw [hdotv, hva0, hvb1]; simp only [𝒽            , mul_zero, sub_zero, 𝒯           , mul_one]
        have := wf.pair_sum ha; linarith
      · have hva_ge1 : 1 ≤ v a := by omega
        have hvb_ge1 : 1 ≤ v (partner d a) := by
          change 1 ≤ v b; omega
        have hveq := v_eq_wGen_of_pair hv ha hva_ge1 hvb_ge1
        have hva1 : v a = 1 := by
          rw [hveq]; unfold wGen; rw [if_pos ha]
          change (Pi.single a 1 + Pi.single b 1 : Fin d → ℕ) a = 1; simp [hab]
        have h1 := wf.hle v hv
        rw [hva1, hvb1]; simp only [𝒯           , mul_one]; linarith
  let G' : Set (Fin d → ℝ) := G ∩ {x ∈ K d | dot lt x = 1}
  have hG'_exp : IsExposed ℝ (K d) G' := hG.1.inter (dot_eq_exposed_isExposed lt 1 hlt_le)
  have hG'_W : toR '' Wnat d ⊆ G' := by
    rintro _ ⟨_, ⟨i, hiW, rfl⟩, rfl⟩
    refine ⟨hG.2.1 ⟨wGen d i, ⟨i, hiW, rfl⟩, rfl⟩, subset_convexHull ℝ _ ⟨wGen d i, wGen_mem_Vnat i, rfl⟩, ?_⟩
    rw [hdot_lt, wf.hW i hiW]
    by_cases hia : i = a
    · rw [hia]
      have hw_a : wGen d a a = 1 := by unfold wGen; rw [if_pos ha]; change (Pi.single a 1 + Pi.single b 1 : Fin d → ℕ) a = 1; simp [hab]
      have hw_b : wGen d a b = 1 := by unfold wGen; rw [if_pos ha]; change (Pi.single a 1 + Pi.single b 1 : Fin d → ℕ) b = 1; simp [hab.symm]
      simp [hw_a, hw_b]
    · have hwia : wGen d i a = 0 := wGen_offdiag_zero (mem_Widx_iff.mpr (by simp only [isLow, isHigh] at ha ⊢; omega)) hia
      have hwib : wGen d i b = 0 := by
        unfold wGen
        by_cases h1 : isLow d i
        · rw [if_pos h1]
          have hne1 : b ≠ i := fun h => by subst h; simp only [isLow, isHigh] at h1 hb_hi; omega
          have hne2 : b ≠ partner d i := fun h => by
            apply hia
            have := congr_arg Fin.val h; dsimp only [b] at this; simp only [isLow, partner_val] at ha h1 this; exact Fin.ext (by omega)
          simp [hne1, hne2]
        · rw [if_neg h1]
          have hne1 : b ≠ i := fun h => by subst h; exact (mem_Widx_iff.mp hiW) hb_hi
          split_ifs <;> simp [hne1]
      simp [hwia, hwib]
  have hG'_sub : G' ⊆ G := 𝓽                    
  have hG'_neK : G' ≠ K d := fun hEq => hG.2.2 (𝒹                   hG.1.subset (hEq ▸ hG'_sub))
  have hG'_neG : G' ≠ G := by
    intro hEq
    obtain ⟨_, u, huG, hua, hub⟩ := hc1
    have huG' : toR u ∈ G' := hEq.symm ▸ huG.2
    have hdot_u : dot lt (toR u) = 1 := huG'.2.2
    rw [hdot_lt] at hdot_u
    have hdot_wfu : dot wf.l (toR u) = 1 := by
      have : toR u ∈ {x ∈ K d | dot wf.l x = 1} := wf.hG ▸ huG.2; exact this.2
    rw [hdot_wfu, hub] at hdot_u
    simp only [𝒽            , mul_zero, add_zero] at hdot_u
    have hu_pos : (1 : ℝ) ≤ (u a : ℝ) := by exact_mod_cast hua
    nlinarith
  have hslice_sub : sliceG G {a} ⊆ G' := by
    rcases (sliceG G {a}).eq_empty_or_nonempty with hemp | hne
    · rw [hemp]; exact 𝔈                _
    · rw [exposed_eq_convexHull_Vface (sliceG_isExposed hd hG {a}) hne]
      refine convexHull_min ?_ ?_
      · rintro _ ⟨v, hvS, rfl⟩
        rw [Vface_sliceG] at hvS
        have hva0 : v a = 0 := hvS.2 a (𝓏                         a)
        have hvb0 : v b = 0 := by
          have hle1 := v_high_le_one hvS.1.1 hb_hi
          by_contra hne0
          exact hnoH ⟨ha, v, hvS.1, by change v b = 1; omega, hva0⟩
        have hdot_v : dot wf.l (toR v) = 1 := by
          have : toR v ∈ {x ∈ K d | dot wf.l x = 1} := wf.hG ▸ hvS.1.2; exact this.2
        refine ⟨hvS.1.2, subset_convexHull ℝ _ ⟨v, hvS.1.1, rfl⟩, ?_⟩
        rw [hdot_lt, hdot_v, hva0, hvb0]; simp
      · intro x hx y hy c1 c2 hc1' hc2' h12
        have hGconv : Convex ℝ G := by
          rw [wf.hG]; intro p hp q hq t1 t2 ht1 ht2 ht12
          refine ⟨convex_convexHull ℝ _ hp.1 hq.1 ht1 ht2 ht12, ?_⟩
          rw [dot_add, dot_smul, dot_smul, hp.2, hq.2]; linear_combination ht12
        refine ⟨hGconv hx.1 hy.1 hc1' hc2' h12,
          convex_convexHull ℝ _ hx.2.1 hy.2.1 hc1' hc2' h12, ?_⟩
        rw [dot_add, dot_smul, dot_smul, hx.2.2, hy.2.2]; linear_combination h12
  exact ⟨G', ⟨hG'_exp, hG'_W, hG'_neK⟩, hG'_sub, hG'_neG, hslice_sub⟩

private lemma exclude_type2a {d : ℕ} (hd : 2 ≤ d) {G : Set (Fin d → ℝ)} (hG : IsWFace d G)
    {a : Fin d} (ha : isLow d a) (hc2 : ¬ hasLowOnly d G a) (hhasH : hasHighOnly d G a) :
    ∃ G' : Set (Fin d → ℝ), IsWFace d G' ∧ G' ⊆ G ∧ G' ≠ G ∧
      sliceG G {partner d a} ⊆ G' := by
  obtain ⟨wf⟩ := exists_WFunc hd hG
  set b := partner d a
  have hab : a ≠ b := (partner_ne_self ha).symm
  have hb_hi : isHigh d b := partner_high_of_low ha
  -- First note wf.l b > 0 (if wf.l b = 0 then wf.l a = 1, so e_a ∈ Vface G contradicting hc2!)
  have hlb_pos : 0 < wf.l b := by
    have hnn := wf.hnn b
    have hne : wf.l b ≠ 0 := by
      intro h0
      have hla1 : wf.l a = 1 := by have := wf.pair_sum ha; linarith
      have hea_G : Pi.single a 1 ∈ Vface G :=
        ⟨single_mem_Vnat a, by
          rw [wf.hG]
          refine ⟨by rw [toR_single, 𝒯           ]; exact single_mem_K a, ?_⟩
          simpa [toR_single, dot_single_one] using hla1⟩
      exact hc2 ⟨ha, Pi.single a 1, hea_G, by simp, by change (Pi.single a 1 : Fin d → ℕ) b = 0; simp [hab.symm]⟩
    exact lt_of_le_of_ne hnn hne.symm
  -- U_a = {u ∈ Vnat d | 1 ≤ u a ∧ u b = 0}
  have hUa_fin : {u ∈ Vnat d | 1 ≤ u a ∧ u b = 0}.Finite := (Vnat_finite d).subset (fun _ hu => hu.1)
  have hUa_ne : hUa_fin.toFinset.Nonempty :=
    ⟨Pi.single a 1, hUa_fin.mem_toFinset.mpr ⟨single_mem_Vnat a, by simp, by simp [hab.symm]⟩⟩
  have hUa_pos : ∀ u ∈ hUa_fin.toFinset, 0 < (1 - dot wf.l (toR u)) / (u a : ℝ) := by
    intro u hu
    obtain ⟨huV, hua, hub⟩ := hUa_fin.mem_toFinset.mp hu
    have hle := wf.hle u huV
    have hne : dot wf.l (toR u) ≠ 1 := by
      intro heq
      have huG : u ∈ Vface G := ⟨huV, by rw [wf.hG]; exact ⟨subset_convexHull ℝ _ ⟨u, huV, rfl⟩, heq⟩⟩
      exact hc2 ⟨ha, u, huG, hua, hub⟩
    have hnum : 0 < 1 - dot wf.l (toR u) := by
      have : dot wf.l (toR u) < 1 := lt_of_le_of_ne hle hne; linarith
    have hden : (0 : ℝ) < (u a : ℝ) := by exact_mod_cast (show 0 < u a by omega)
    exact div_pos hnum hden
  obtain ⟨u0, hu0_mem, hu0_min⟩ := hUa_fin.toFinset.exists_min_image
    (fun u => (1 - dot wf.l (toR u)) / (u a : ℝ)) hUa_ne
  set eps : ℝ := min (wf.l b) ((1 - dot wf.l (toR u0)) / (u0 a : ℝ))
  have heps_pos : 0 < eps := lt_min hlb_pos (hUa_pos u0 hu0_mem)
  let lt : Fin d → ℝ := fun j => if j = a then wf.l a + eps else if j = b then wf.l b - eps else wf.l j
  have hdot_lt : ∀ v : Fin d → ℕ, dot lt (toR v) = dot wf.l (toR v) + eps * (v a : ℝ) - eps * (v b : ℝ) := by
    intro v
    have hdiff : dot lt (toR v) - dot wf.l (toR v) = eps * (v a : ℝ) - eps * (v b : ℝ) := by
      have : dot lt (toR v) - dot wf.l (toR v) = ∑ j : Fin d, (lt j - wf.l j) * (v j : ℝ) := by
        simp [dot, toR, sub_mul, 𝒴                     ]
      rw [this]
      have hsub : ({a, b} : Finset (Fin d)) ⊆ 𝒢           := 𝒰                  _
      rw [← 𝓪                 hsub]
      · rw [𝒳               hab]; simp [lt, hab.symm]; try ring
      · intro j _ hj; simp only [𝓌                , 𝒶                   , not_or] at hj
        simp [lt, hj.1, hj.2]
    linarith
  have hlt_le : ∀ v ∈ Vnat d, dot lt (toR v) ≤ 1 := by
    intro v hv
    rw [hdot_lt]
    by_cases hva0 : v a = 0
    · rw [hva0]; simp only [𝒽            , mul_zero, add_zero]
      have h1 := wf.hle v hv
      have hnn : 0 ≤ eps * (v b : ℝ) := mul_nonneg (le_of_lt heps_pos) (𝓇               _)
      linarith
    · have hva1 : 1 ≤ v a := by omega
      by_cases hvb0 : v b = 0
      · rw [hvb0]; simp only [𝒽            , mul_zero, sub_zero]
        have hle_min : eps ≤ (1 - dot wf.l (toR v)) / (v a : ℝ) :=
          le_trans (min_le_right _ _) (hu0_min v (hUa_fin.mem_toFinset.mpr ⟨hv, hva1, hvb0⟩))
        have hden : (0 : ℝ) < (v a : ℝ) := by exact_mod_cast (show 0 < v a by omega)
        have hmul := (le_div_iff₀ hden).mp hle_min
        linarith
      · have hvb_ge1 : 1 ≤ v (partner d a) := by
          change 1 ≤ v b; omega
        have hveq := v_eq_wGen_of_pair hv ha hva1 hvb_ge1
        have hva_eq : v a = 1 := by
          rw [hveq]; unfold wGen; rw [if_pos ha]
          change (Pi.single a 1 + Pi.single b 1 : Fin d → ℕ) a = 1; simp [hab]
        have hvb_eq : v b = 1 := by
          rw [hveq]; unfold wGen; rw [if_pos ha]
          change (Pi.single a 1 + Pi.single b 1 : Fin d → ℕ) b = 1; simp [hab.symm]
        have h1 := wf.hle v hv
        rw [hva_eq, hvb_eq]; simp only [𝒯           , mul_one]; linarith
  let G' : Set (Fin d → ℝ) := G ∩ {x ∈ K d | dot lt x = 1}
  have hG'_exp : IsExposed ℝ (K d) G' := hG.1.inter (dot_eq_exposed_isExposed lt 1 hlt_le)
  have hG'_W : toR '' Wnat d ⊆ G' := by
    rintro _ ⟨_, ⟨i, hiW, rfl⟩, rfl⟩
    refine ⟨hG.2.1 ⟨wGen d i, ⟨i, hiW, rfl⟩, rfl⟩, subset_convexHull ℝ _ ⟨wGen d i, wGen_mem_Vnat i, rfl⟩, ?_⟩
    rw [hdot_lt, wf.hW i hiW]
    by_cases hia : i = a
    · rw [hia]
      have hw_a : wGen d a a = 1 := by unfold wGen; rw [if_pos ha]; change (Pi.single a 1 + Pi.single b 1 : Fin d → ℕ) a = 1; simp [hab]
      have hw_b : wGen d a b = 1 := by unfold wGen; rw [if_pos ha]; change (Pi.single a 1 + Pi.single b 1 : Fin d → ℕ) b = 1; simp [hab.symm]
      simp [hw_a, hw_b]
    · have hwia : wGen d i a = 0 := wGen_offdiag_zero (mem_Widx_iff.mpr (by simp only [isLow, isHigh] at ha ⊢; omega)) hia
      have hwib : wGen d i b = 0 := by
        unfold wGen
        by_cases h1 : isLow d i
        · rw [if_pos h1]
          have hne1 : b ≠ i := fun h => by subst h; simp only [isLow, isHigh] at h1 hb_hi; omega
          have hne2 : b ≠ partner d i := fun h => by
            apply hia
            have := congr_arg Fin.val h; dsimp only [b] at this; simp only [isLow, partner_val] at ha h1 this; exact Fin.ext (by omega)
          simp [hne1, hne2]
        · rw [if_neg h1]
          have hne1 : b ≠ i := fun h => by subst h; exact (mem_Widx_iff.mp hiW) hb_hi
          split_ifs <;> simp [hne1]
      simp [hwia, hwib]
  have hG'_sub : G' ⊆ G := 𝓽                    
  have hG'_neK : G' ≠ K d := fun hEq => hG.2.2 (𝒹                   hG.1.subset (hEq ▸ hG'_sub))
  have hG'_neG : G' ≠ G := by
    intro hEq
    obtain ⟨_, v0, hv0G, hv0b, hv0a⟩ := hhasH
    have hv0G' : toR v0 ∈ G' := hEq.symm ▸ hv0G.2
    have hdot_v0 : dot lt (toR v0) = 1 := hv0G'.2.2
    rw [hdot_lt] at hdot_v0
    have hdot_wf : dot wf.l (toR v0) = 1 := by
      have : toR v0 ∈ {x ∈ K d | dot wf.l x = 1} := wf.hG ▸ hv0G.2; exact this.2
    rw [hdot_wf, hv0a, hv0b] at hdot_v0
    simp only [𝒽            , mul_zero, add_zero, 𝒯           , mul_one] at hdot_v0
    linarith
  have hslice_sub : sliceG G {b} ⊆ G' := by
    rcases (sliceG G {b}).eq_empty_or_nonempty with hemp | hne
    · rw [hemp]; exact 𝔈                _
    · rw [exposed_eq_convexHull_Vface (sliceG_isExposed hd hG {b}) hne]
      refine convexHull_min ?_ ?_
      · rintro _ ⟨v, hvS, rfl⟩
        rw [Vface_sliceG] at hvS
        have hvb0 : v b = 0 := hvS.2 b (𝓏                         b)
        have hva0 : v a = 0 := by
          by_contra hne0
          exact hc2 ⟨ha, v, hvS.1, by omega, hvb0⟩
        have hdot_v : dot wf.l (toR v) = 1 := by
          have : toR v ∈ {x ∈ K d | dot wf.l x = 1} := wf.hG ▸ hvS.1.2; exact this.2
        refine ⟨hvS.1.2, subset_convexHull ℝ _ ⟨v, hvS.1.1, rfl⟩, ?_⟩
        rw [hdot_lt, hdot_v, hva0, hvb0]; simp
      · intro x hx y hy c1 c2 hc1' hc2' h12
        have hGconv : Convex ℝ G := by
          rw [wf.hG]; intro p hp q hq t1 t2 ht1 ht2 ht12
          refine ⟨convex_convexHull ℝ _ hp.1 hq.1 ht1 ht2 ht12, ?_⟩
          rw [dot_add, dot_smul, dot_smul, hp.2, hq.2]; linear_combination ht12
        refine ⟨hGconv hx.1 hy.1 hc1' hc2' h12,
          convex_convexHull ℝ _ hx.2.1 hy.2.1 hc1' hc2' h12, ?_⟩
        rw [dot_add, dot_smul, dot_smul, hx.2.2, hy.2.2]; linear_combination h12
  exact ⟨G', ⟨hG'_exp, hG'_W, hG'_neK⟩, hG'_sub, hG'_neG, hslice_sub⟩

private lemma type2b_slice_eq {d : ℕ} (hd : 2 ≤ d) {G : Set (Fin d → ℝ)} (hG : IsWFace d G)
    {a : Fin d} (ha : isLow d a) (hc2 : ¬ hasLowOnly d G a) (hnoH : ¬ hasHighOnly d G a) :
    sliceG G {partner d a} = sliceG G {a} := by
  set b := partner d a
  have hb_hi : isHigh d b := partner_high_of_low ha
  have hVeq : Vface (sliceG G {b}) = Vface (sliceG G {a}) := by
    rw [Vface_sliceG, Vface_sliceG]
    ext v; simp only [mem_ofPred_eq, 𝒶                   , forall_eq, and_congr_right_iff]
    intro hvG
    constructor
    · intro hvb0; by_contra hva0; exact hc2 ⟨ha, v, hvG, by omega, hvb0⟩
    · intro hva0
      have hle1 := v_high_le_one hvG.1 hb_hi
      by_contra hvb0; exact hnoH ⟨ha, v, hvG, by change v b = 1; omega, hva0⟩
  have h1ne : (sliceG G {b}).Nonempty := by
    have hmem : wGen d ⟨d - 1, by omega⟩ ∈ Vface (sliceG G {b}) := by
      rw [Vface_sliceG]; refine ⟨⟨wGen_mem_Vnat _, hG.2.1 ⟨_, ⟨⟨d - 1, by omega⟩,
        mem_Widx_iff.mpr (by unfold isHigh; dsimp; omega), rfl⟩, rfl⟩⟩, ?_⟩
      intro j hj; rw [𝒶.mp                    hj]
      unfold wGen
      rw [if_neg (by unfold isLow; dsimp; omega), if_neg (by unfold isMid; dsimp; omega)]
      have hne : b ≠ ⟨d - 1, by omega⟩ := fun h => by
        have := congr_arg Fin.val h; simp only [isLow, isHigh, isMid, partner_val] at *; omega
      simp [hne]
    exact ⟨toR _, hmem.2⟩
  have h2ne : (sliceG G {a}).Nonempty := by
    obtain ⟨v, hv⟩ := Vface_nonempty (sliceG_isExposed hd hG {b}) h1ne
    rw [hVeq] at hv; exact ⟨toR v, hv.2⟩
  exact exposed_eq_of_Vface_eq (sliceG_isExposed hd hG {b}) h1ne (sliceG_isExposed hd hG {a}) h2ne hVeq

private lemma mem_SG_eq_slice_Jstar {d : ℕ} (hd : 2 ≤ d) {G F : Set (Fin d → ℝ)}
    (hG : IsWFace d G) (hF : F ∈ Kexp d) (h0 : (0 : Fin d → ℝ) ∉ F) (hmin : minWFace d F = G) :
    ∃ S ⊆ Jstar d G, F = sliceG G S := by
  obtain ⟨_, hFsub, hmin_le, S0, hFeq⟩ := minWFace_props hd hF.1 hF.2.1 h0
  rw [hmin] at hFsub hmin_le hFeq
  -- Replace each j ∈ S0 not in Jstar d G:
  -- Type-1a a and Type-2a b cannot be in S0 (else minWFace F ≤ G' < G);
  -- Type-2b b is equivalent to a ∈ J0 ⊆ Jstar!
  let S : Finset (Fin d) :=
    S0.image fun j =>
      if isHigh d j then
        if ¬ hasLowOnly d G (partner d j) ∧ ¬ hasHighOnly d G (partner d j) then
          partner d j
        else j
      else j
  have hS_sub : S ⊆ Jstar d G := by
    intro k hk
    rcases 𝓈.mp                hk with ⟨j, hjS0, rfl⟩
    have hF_sub_j : F ⊆ sliceG G {j} := by
      intro x hx
      have hx' : x ∈ {y ∈ G | ∀ i ∈ S0, y i = 0} := hFeq ▸ hx
      exact ⟨hx'.1, fun i hi => hx'.2 i (𝒶.mp                    hi ▸ hjS0)⟩
    by_cases hj_hi : isHigh d j
    · rw [if_pos hj_hi]
      set a := partner d j
      have ha_low : isLow d a := partner_low_of_high hj_hi
      have hpp : partner d a = j := partner_partner j hj_hi.1
      by_cases h2b : ¬ hasLowOnly d G a ∧ ¬ hasHighOnly d G a
      · rw [if_pos h2b]
        exact 𝒾                     _ (by simp [J0, ha_low, h2b.1])
      · rw [if_neg h2b]
        by_cases hc1 : hasLowOnly d G a
        · exact 𝒾                     _ (by simp only [J0, 𝒜                , 𝒞              , true_and]; exact Or.inr (Or.inr ⟨hj_hi, hc1⟩))
        · exfalso
          have hhasH : hasHighOnly d G a := by tauto
          obtain ⟨G', hG'W, hG'sub, hG'ne, hsubG'⟩ := exclude_type2a hd hG ha_low hc1 hhasH
          rw [hpp] at hsubG'
          have hle : G ⊆ G' := hmin_le G' hG'W (hF_sub_j.trans hsubG')
          exact hG'ne (𝒹                   hG'sub hle)
    · rw [if_neg hj_hi]
      by_cases hj_low : isLow d j
      · by_cases hc1 : hasLowOnly d G j
        · by_cases hH : hasHighOnly d G j
          · exact 𝓠                      _ (by simp [Ared, hc1, hH])
          · exfalso
            obtain ⟨G', hG'W, hG'sub, hG'ne, hsubG'⟩ := exclude_type1a hd hG hj_low hc1 hH
            have hle : G ⊆ G' := hmin_le G' hG'W (hF_sub_j.trans hsubG')
            exact hG'ne (𝒹                   hG'sub hle)
        · exact 𝒾                     _ (by simp [J0, hj_low, hc1])
      · exact 𝒾                     _ (by simp [J0, hj_low, hj_hi])
  refine ⟨S, hS_sub, ?_⟩
  rw [hFeq]
  ext x
  simp only [sliceG, mem_ofPred_eq, and_congr_right_iff]
  intro hxG
  constructor
  · intro hxS0 k hkS
    rcases 𝓈.mp                hkS with ⟨j, hjS0, rfl⟩
    by_cases hj_hi : isHigh d j
    · rw [if_pos hj_hi]
      set a := partner d j
      have ha_low : isLow d a := partner_low_of_high hj_hi
      have hpp : partner d a = j := partner_partner j hj_hi.1
      by_cases h2b : ¬ hasLowOnly d G a ∧ ¬ hasHighOnly d G a
      · rw [if_pos h2b]
        have hEq2b := type2b_slice_eq hd hG ha_low h2b.1 h2b.2
        rw [hpp] at hEq2b
        have hxj : x ∈ sliceG G {j} := ⟨hxG, fun i hi => 𝒶.mp                    hi ▸ hxS0 j hjS0⟩
        rw [hEq2b] at hxj
        exact hxj.2 a (𝓏                         a)
      · rw [if_neg h2b]; exact hxS0 j hjS0
    · rw [if_neg hj_hi]; exact hxS0 j hjS0
  · intro hxS j hjS0
    by_cases hj_hi : isHigh d j
    · set a := partner d j
      have ha_low : isLow d a := partner_low_of_high hj_hi
      have hpp : partner d a = j := partner_partner j hj_hi.1
      by_cases h2b : ¬ hasLowOnly d G a ∧ ¬ hasHighOnly d G a
      · have haS : a ∈ S := 𝓈.mpr                ⟨j, hjS0, by simp [hj_hi, h2b, a]⟩
        have hEq2b := type2b_slice_eq hd hG ha_low h2b.1 h2b.2
        rw [hpp] at hEq2b
        have hxa : x ∈ sliceG G {a} := ⟨hxG, fun i hi => 𝒶.mp                    hi ▸ hxS a haS⟩
        rw [← hEq2b] at hxa
        exact hxa.2 j (𝓏                         j)
      · exact hxS j (𝓈.mpr                ⟨j, hjS0, by simp [hj_hi, h2b, a]⟩)
    · exact hxS j (𝓈.mpr                ⟨j, hjS0, by simp [hj_hi]⟩)

/-! #### Sub-lemma 4.2: Clean q^(a) for a ∈ Ared (strong upward induction) -/

private lemma exists_clean_q {d : ℕ} (hd : 2 ≤ d) {G : Set (Fin d → ℝ)} (hG : IsWFace d G)
    (wf : WFunc d G) :
    ∀ a ∈ Ared d G, ∃ q : Fin d → ℕ,
      wt q ≤ a.val + 2 ∧ dot wf.l (toR q) = wf.l a ∧ ∀ j ∈ Jstar d G, q j = 0 := by
  have hind : ∀ N : ℕ, ∀ a ∈ Ared d G, a.val < N →
      ∃ q : Fin d → ℕ, wt q ≤ a.val + 2 ∧ dot wf.l (toR q) = wf.l a ∧ ∀ j ∈ Jstar d G, q j = 0 := by
    intro N
    induction N with
    | zero => intro a _ hlt; omega
    | succ N ih =>
      intro a haA hlt
      have ha_props := (𝒜.mp                 haA).2
      obtain ⟨ha_low, v0, hv0G, hv0b, hv0a⟩ := ha_props.2
      set b := partner d a
      have hab : a ≠ b := (partner_ne_self ha_low).symm
      let qraw : Fin d → ℕ := fun k => if k = b then 0 else v0 k
      have hv0_eq : v0 = Pi.single b 1 + qraw := by
        ext k; dsimp [qraw]; by_cases hkb : k = b
        · subst hkb; simp [hv0b]
        · simp [Pi.single_apply, hkb]
      have hqraw_wt : wt qraw ≤ a.val + 2 := by
        have := congr_arg wt hv0_eq
        rw [wt_add, wt_single, mul_one] at this
        have hwt : wt v0 ≤ d + 1 := hv0G.1
        dsimp only [b] at this; simp only [isLow, partner_val] at ha_low this; omega
      have hqraw_dot : dot wf.l (toR qraw) = wf.l a := by
        have hv0_dot : dot wf.l (toR v0) = 1 := by
          have : toR v0 ∈ {x ∈ K d | dot wf.l x = 1} := wf.hG ▸ hv0G.2; exact this.2
        rw [hv0_eq, toR_add, dot_add, toR_single, 𝒯           , dot_single_one] at hv0_dot
        have := wf.pair_sum ha_low; linarith
      have hqraw_lt : ∀ k : Fin d, qraw k ≠ 0 → k.val < a.val := by
        intro k hkpos
        have hka : k ≠ a := fun h => by subst h; dsimp [qraw] at hkpos; rw [if_neg hab] at hkpos; exact hkpos hv0a
        have h1 : (k.val + 2) * qraw k ≤ wt qraw :=
          𝒩                    (f := fun j : Fin d => (j.val + 2) * qraw j)
            (fun _ _ => 𝒬           _) (𝒞               k)
        have hne : k.val ≠ a.val := fun h => hka (Fin.ext h)
        have hqk1 : 1 ≤ qraw k := by omega
        have h2 : k.val + 2 ≤ (k.val + 2) * qraw k := 𝓹                       _ (by omega)
        omega
      have hqraw_J0 : ∀ j ∈ J0 d G, qraw j = 0 := by
        intro j hj0
        by_contra hpos
        have hlt_ja := hqraw_lt j hpos
        have hj_low : isLow d j := by simp only [isLow, isHigh, isMid, partner_val] at *; omega
        have hj_not_hi : ¬ isHigh d j := by simp only [isLow, isHigh, isMid, partner_val] at *; omega
        simp only [J0, 𝒜                , 𝒞              , true_and] at hj0
        rcases hj0 with ⟨hnl, _⟩ | ⟨_, hnc1⟩ | ⟨hh, _⟩
        · exact hnl hj_low
        · -- Case 2 pair (j, partner j): v0 j = qraw j ≥ 1 forces v0 = wGen d j!
          have hv0j : 1 ≤ v0 j := by
            have hjb : j ≠ b := fun h => by subst h; dsimp [qraw] at hpos; simp at hpos
            have : qraw j = v0 j := by dsimp [qraw]; rw [if_neg hjb]
            omega
          have hv0_eq_wj := case2_unique_point hj_low hnc1 hv0G hv0j
          have hvb_eq := hv0b
          rw [hv0_eq_wj] at hvb_eq
          unfold wGen at hvb_eq; rw [if_pos hj_low] at hvb_eq
          have hne_bj : b ≠ j := fun h => by
            have hb_hi := partner_high_of_low ha_low
            change isHigh d b at hb_hi
            rw [h] at hb_hi
            simp only [isLow, isHigh] at hj_low hb_hi; omega
          have hbp : b = partner d j := by
            by_contra hne2
            simp [Pi.single_apply, hne_bj, hne2] at hvb_eq
          have hja : j = a := by
            have := congr_arg Fin.val hbp
            dsimp only [b] at this
            simp only [isLow, partner_val] at ha_low hj_low this
            exact Fin.ext (by omega)
          subst hja; omega
        · exact hj_not_hi hh
      -- Choose clean q'(a') for every a' ∈ Ared with a'.val < a.val
      let prevA : Finset (Fin d) := (Ared d G).filter (fun a' => a'.val < a.val)
      have hex_prev : ∀ a' ∈ prevA, ∃ q' : Fin d → ℕ,
          wt q' ≤ a'.val + 2 ∧ dot wf.l (toR q') = wf.l a' ∧ ∀ j ∈ Jstar d G, q' j = 0 := by
        intro a' ha'
        exact ih a' (𝒜.mp                 ha').1 (by have := (𝒜.mp                 ha').2; omega)
      let qprev : Fin d → (Fin d → ℕ) := fun a' =>
        if h : a' ∈ prevA then (hex_prev a' h).choose else 0
      have hqprev_wt : ∀ a' ∈ prevA, wt (qprev a') ≤ a'.val + 2 := fun a' h => by
        dsimp [qprev]; rw [dif_pos h]; exact (hex_prev a' h).choose_spec.1
      have hqprev_dot : ∀ a' ∈ prevA, dot wf.l (toR (qprev a')) = wf.l a' := fun a' h => by
        dsimp [qprev]; rw [dif_pos h]; exact (hex_prev a' h).choose_spec.2.1
      have hqprev_zero : ∀ a' ∈ prevA, ∀ j ∈ Jstar d G, qprev a' j = 0 := fun a' h => by
        dsimp [qprev]; rw [dif_pos h]; exact (hex_prev a' h).choose_spec.2.2
      let qbase : Fin d → ℕ := fun k => if k ∈ prevA then 0 else qraw k
      let q : Fin d → ℕ := qbase + ∑ a' ∈ prevA, qraw a' • qprev a'
      have hqraw_split : qraw = qbase + ∑ a' ∈ prevA, Pi.single a' (qraw a') := by
        ext k
        simp only [Pi.add_apply, qbase, 𝒪               , Pi.single_apply, 𝔛                 ]
        by_cases hk : k ∈ prevA <;> simp [hk]
      have hq_wt : wt q ≤ a.val + 2 := by
        have hwt_sum : wt (∑ a' ∈ prevA, qraw a' • qprev a') = ∑ a' ∈ prevA, qraw a' * wt (qprev a') := by
          simp only [wt, 𝒪               , Pi.smul_apply, smul_eq_mul, 𝒸             ]
          rw [𝓅              ]
          refine 𝒦                rfl fun a' _ => ?_
          refine 𝒦                rfl fun j _ => by ring
        have hwt_raw : wt qraw = wt qbase + ∑ a' ∈ prevA, (a'.val + 2) * qraw a' := by
          conv_lhs => rw [hqraw_split]
          rw [wt_add]
          congr 1
          simp only [wt, 𝒪               , Pi.single_apply, 𝒸             ]
          rw [𝓅              ]
          refine 𝒦                rfl fun a' _ => by simp
        rw [wt_add, hwt_sum]
        have hle_part : ∑ a' ∈ prevA, qraw a' * wt (qprev a') ≤ ∑ a' ∈ prevA, (a'.val + 2) * qraw a' := by
          refine 𝓋                 fun a' ha' => ?_
          calc qraw a' * wt (qprev a') ≤ qraw a' * (a'.val + 2) := 𝓐                   _ (hqprev_wt a' ha')
            _ = (a'.val + 2) * qraw a' := 𝓰            _ _
        omega
      have hq_dot : dot wf.l (toR q) = wf.l a := by
        have htoR_sum : toR (∑ a' ∈ prevA, qraw a' • qprev a') =
            ∑ a' ∈ prevA, (qraw a' : ℝ) • toR (qprev a') := by
          ext j; simp [toR, 𝒪               ]
        have hdot_sum : dot wf.l (toR (∑ a' ∈ prevA, qraw a' • qprev a')) =
            ∑ a' ∈ prevA, (qraw a' : ℝ) * wf.l a' := by
          rw [htoR_sum]
          change dotLM wf.l (∑ a' ∈ prevA, (qraw a' : ℝ) • toR (qprev a')) = _
          rw [map_sum]
          refine 𝒦                rfl fun a' ha' => by
            rw [map_smul, smul_eq_mul]; exact congr_arg _ (hqprev_dot a' ha')
        have hdot_raw : dot wf.l (toR qraw) = dot wf.l (toR qbase) + ∑ a' ∈ prevA, (qraw a' : ℝ) * wf.l a' := by
          conv_lhs => rw [hqraw_split]
          rw [toR_add, dot_add]; congr 1
          have htoR_s2 : toR (∑ a' ∈ prevA, Pi.single a' (qraw a')) =
              ∑ a' ∈ prevA, (qraw a' : ℝ) • Pi.single a' (1 : ℝ) := by
            ext j; simp [toR, 𝒪               , Pi.single_apply]
          rw [htoR_s2]
          change dotLM wf.l (∑ a' ∈ prevA, (qraw a' : ℝ) • Pi.single a' (1 : ℝ)) = _
          rw [map_sum]
          refine 𝒦                rfl fun a' _ => by
            rw [map_smul, smul_eq_mul]; exact congr_arg _ (dot_single_one wf.l a')
        rw [toR_add, dot_add, hdot_sum]; linarith
      have hq_zero : ∀ j ∈ Jstar d G, q j = 0 := by
        intro j hj
        simp only [q, Pi.add_apply, 𝒪               , Pi.smul_apply, smul_eq_mul]
        have hsum0 : ∑ a' ∈ prevA, qraw a' * qprev a' j = 0 :=
          𝒲                  fun a' ha' => by rw [hqprev_zero a' ha' j hj, mul_zero]
        rw [hsum0, add_zero]
        dsimp [qbase]
        split_ifs with hjp
        · rfl
        · rcases 𝒿.mp                hj with hj0 | hjA
          · exact hqraw_J0 j hj0
          · by_contra hne0
            have hlt_ja := hqraw_lt j hne0
            exact hjp (𝒜.mpr                 ⟨hjA, hlt_ja⟩)
      exact ⟨q, hq_wt, hq_dot, hq_zero⟩
  intro a haA
  exact hind (a.val + 1) a haA (𝔉                _)

/-! #### Sub-lemma 4.3: Clean u^(a) for Case-1 pairs (strong downward induction) -/

private lemma exists_clean_u {d : ℕ} (hd : 2 ≤ d) {G : Set (Fin d → ℝ)} (hG : IsWFace d G)
    (wf : WFunc d G) :
    ∀ a : Fin d, hasLowOnly d G a → ∃ u ∈ Vface G, 1 ≤ u a ∧ ∀ j ∈ J0 d G, u j = 0 := by
  have hind : ∀ N : ℕ, ∀ a : Fin d, hasLowOnly d G a → d - a.val < N →
      ∃ u ∈ Vface G, 1 ≤ u a ∧ ∀ j ∈ J0 d G, u j = 0 := by
    intro N
    induction N with
    | zero => intro a _ hlt; omega
    | succ N ih =>
      intro a hc1 hlt
      obtain ⟨ha_low, u0, hu0G, hu0a, hu0b⟩ := hc1
      have hc1_saved : hasLowOnly d G a := ⟨ha_low, u0, hu0G, hu0a, hu0b⟩
      set b := partner d a
      -- First eliminate last, penult, and Case-2 a''
      have hu0_last : u0 ⟨d - 1, by omega⟩ = 0 := by
        by_contra hne0
        have heq := v_eq_wGen_of_last hd hu0G.1 (by omega)
        have ha_ne : a ≠ ⟨d - 1, by omega⟩ := fun h => by
          have := congr_arg Fin.val h; simp only [isLow, isHigh, isMid, partner_val] at *; omega
        rw [heq] at hu0a; unfold wGen at hu0a
        rw [if_neg (by unfold isLow; dsimp; omega), if_neg (by unfold isMid; dsimp; omega)] at hu0a
        simp [Pi.single_apply, ha_ne] at hu0a
      have hu0_pen : u0 ⟨d - 2, by omega⟩ = 0 := by
        by_contra hne0
        have heq := v_eq_wGen_of_penult hd hu0G.1 (by omega)
        have ha_ne : a ≠ ⟨d - 2, by omega⟩ := fun h => by
          have := congr_arg Fin.val h; simp only [isLow, isHigh, isMid, partner_val] at *; omega
        rw [heq] at hu0a; unfold wGen at hu0a
        rw [if_neg (by unfold isLow; dsimp; omega), if_neg (by unfold isMid; dsimp; omega)] at hu0a
        simp [Pi.single_apply, ha_ne] at hu0a
      have hu0_c2 : ∀ a'' : Fin d, isLow d a'' → ¬ hasLowOnly d G a'' → u0 a'' = 0 := by
        intro a'' ha'' hnc2
        by_contra hne0
        have heq := case2_unique_point ha'' hnc2 hu0G (by omega)
        rw [heq] at hu0a
        have hne_aa'' : a ≠ a'' := fun h => by subst h; exact hnc2 hc1_saved
        have hne_ap : a ≠ partner d a'' := fun h => by
          have hhi := partner_high_of_low ha''
          rw [← h] at hhi
          simp only [isLow, isHigh] at ha_low hhi; omega
        unfold wGen at hu0a; rw [if_pos ha''] at hu0a
        simp [Pi.single_apply, hne_aa'', hne_ap] at hu0a
      -- Check if some mid r has u0 r ≥ 1
      by_cases hmid : ∃ r : Fin d, isMid d r ∧ 1 ≤ u0 r
      · obtain ⟨r, hr_mid, hu0r⟩ := hmid
        have hu0r1 : u0 r = 1 := by
          by_contra hne1
          have hge2 : 2 ≤ u0 r := by
            have : u0 r ≠ 0 := by omega
            omega
          have heq := v_eq_wGen_of_mid_ge2 hu0G.1 hr_mid hge2
          have hne_ar : a ≠ r := fun h => by subst h; simp only [isLow, isHigh, isMid, partner_val] at *; omega
          rw [heq] at hu0a; unfold wGen at hu0a
          rw [if_neg (by simp only [isLow, isHigh, isMid, partner_val] at *; omega), if_pos hr_mid] at hu0a
          simp [Pi.single_apply, hne_ar] at hu0a
        let u' : Fin d → ℕ := 2 • (fun k => if k = r then 0 else u0 k)
        have hu0_split : u0 = Pi.single r 1 + (fun k => if k = r then 0 else u0 k) := by
          ext k; by_cases hkr : k = r
          · subst hkr; simp [hu0r1]
          · simp [Pi.single_apply, hkr]
        have hu'_Vnat : u' ∈ Vnat d := by
          change wt u' ≤ d + 1
          rw [wt_smul]
          have h1 := congr_arg wt hu0_split
          rw [wt_add, wt_single, mul_one] at h1
          have hwt : wt u0 ≤ d + 1 := hu0G.1
          simp only [isLow, isHigh, isMid, partner_val] at *; omega
        have hu'_dot : dot wf.l (toR u') = 1 := by
          have hu0_dot : dot wf.l (toR u0) = 1 := by
            have : toR u0 ∈ {x ∈ K d | dot wf.l x = 1} := wf.hG ▸ hu0G.2; exact this.2
          rw [hu0_split, toR_add, dot_add, toR_single, 𝒯           , dot_single_one] at hu0_dot
          have htoR2 : toR u' = (2 : ℝ) • toR (fun k => if k = r then 0 else u0 k) := by
            ext k; simp [u', toR]
          rw [htoR2, dot_smul]
          have hrm := wf.mid_eq hr_mid
          linarith
        have hu'_G : u' ∈ Vface G := ⟨hu'_Vnat, by rw [wf.hG]; exact ⟨subset_convexHull ℝ _ ⟨u', hu'_Vnat, rfl⟩, hu'_dot⟩⟩
        have ha_ne_r : a ≠ r := fun h => by subst h; simp only [isLow, isHigh, isMid, partner_val] at *; omega
        refine ⟨u', hu'_G, by dsimp [u']; simp [ha_ne_r]; omega, fun j hj0 => ?_⟩
        simp only [J0, 𝒜                , 𝒞              , true_and] at hj0
        simp only [u', Pi.smul_apply, smul_eq_mul]
        rcases hj0 with ⟨hnl, hnh⟩ | ⟨hjl, hjnc⟩ | ⟨hj_hi, _⟩
        · by_cases hjr : j = r
          · simp [hjr]
          · have hcase : j = ⟨d - 1, by omega⟩ ∨ j = ⟨d - 2, by omega⟩ := by
              have hne_val : j.val ≠ r.val := fun h => hjr (Fin.ext h)
              simp only [isLow, isHigh, isMid, partner_val] at *
              rcases (show j.val = d - 1 ∨ j.val = d - 2 by omega) with h | h
              · left; exact Fin.ext h
              · right; exact Fin.ext h
            rcases hcase with rfl | rfl <;> simp [hjr, hu0_last, hu0_pen]
        · have hjr : j ≠ r := fun h => by subst h; simp only [isLow, isHigh, isMid, partner_val] at *; omega
          simp [hjr, hu0_c2 j hjl hjnc]
        · have hjr : j ≠ r := fun h => by subst h; simp only [isLow, isHigh, isMid, partner_val] at *; omega
          have hu0j : u0 j = 0 := by
            by_contra hne0
            have hpair : (r.val + 2) * u0 r + (j.val + 2) * u0 j ≤ wt u0 := by
              have hsub : ({r, j} : Finset (Fin d)) ⊆ 𝒢           := 𝒰                  _
              have := 𝒥                                     (f := fun m_ : Fin d => (m_.val + 2) * u0 m_) hsub (fun _ _ _ => 𝒬           _)
              rw [𝒳               (Ne.symm hjr)] at this; exact this
            have hwt : wt u0 ≤ d + 1 := hu0G.1
            have hu0j1 : 1 ≤ u0 j := by omega
            simp only [isMid, isHigh] at hr_mid hj_hi; nlinarith
          simp [hjr, hu0j]
      · push Not at hmid
        -- Check if some Case-1 b' has u0 b' ≥ 1
        by_cases hhi : ∃ b' : Fin d, ∃ hb' : isHigh d b', hasLowOnly d G (partner d b') ∧ 1 ≤ u0 b'
        · obtain ⟨b', hb'_hi, hc1', hu0b'⟩ := hhi
          have hu0b'1 : u0 b' = 1 := le_antisymm (v_high_le_one hu0G.1 hb'_hi) hu0b'
          set a' := partner d b'
          have ha'_low : isLow d a' := partner_low_of_high hb'_hi
          have hpp' : partner d a' = b' := partner_partner b' hb'_hi.1
          let d' : Fin d → ℕ := fun k => if k = b' then 0 else u0 k
          have hu0_split : u0 = Pi.single b' 1 + d' := by
            ext k; dsimp [d']; by_cases hkb : k = b'
            · subst hkb; simp [hu0b'1]
            · simp [Pi.single_apply, hkb]
          have hd'_wt : wt d' ≤ a'.val + 2 := by
            have := congr_arg wt hu0_split
            rw [wt_add, wt_single, mul_one] at this
            have hwt : wt u0 ≤ d + 1 := hu0G.1
            dsimp only [a']; simp only [isHigh, partner_val] at hb'_hi ⊢; omega
          have ha_lt_a' : a.val < a'.val := by
            have hab' : a ≠ b' := fun h => by subst h; simp only [isLow, isHigh] at ha_low hb'_hi; omega
            have hda : 1 ≤ d' a := by dsimp [d']; rw [if_neg hab']; exact hu0a
            have h1 : (a.val + 2) * d' a ≤ wt d' :=
              𝒩                    (f := fun k : Fin d => (k.val + 2) * d' k)
                (fun _ _ => 𝒬           _) (𝒞               a)
            have hne_aa' : a ≠ a' := fun h => by
              have hbb' : b = b' := by
                apply Fin.ext
                have hval : a.val = a'.val := congr_arg Fin.val h
                dsimp only [b, a'] at hval ⊢
                simp only [isLow, isHigh, partner_val] at ha_low hb'_hi hval ⊢; omega
              rw [hbb'] at hu0b; omega
            have hne_val : a.val ≠ a'.val := fun h => hne_aa' (Fin.ext h)
            have h2 : a.val + 2 ≤ (a.val + 2) * d' a := 𝓹                       _ (by omega)
            omega
          obtain ⟨ua', hua'G, hua'a', hua'J0⟩ := ih a' hc1' (by omega)
          let base : Fin d → ℕ := fun k => if k = a' then ua' a' - 1 else ua' k
          have hua'_add : base + Pi.single a' 1 = ua' := by
            ext k; dsimp [base]; by_cases hka' : k = a'
            · subst hka'; simp; omega
            · simp [hka']
          let utilde : Fin d → ℕ := base + d'
          have hutilde_Vnat : utilde ∈ Vnat d := by
            change wt utilde ≤ d + 1
            have h1 := congr_arg wt hua'_add
            rw [wt_add, wt_single, mul_one] at h1
            have hwt_a' : wt ua' ≤ d + 1 := hua'G.1
            rw [wt_add]; omega
          have hutilde_dot : dot wf.l (toR utilde) = 1 := by
            have hdot_u0 : dot wf.l (toR u0) = 1 := by
              have : toR u0 ∈ {x ∈ K d | dot wf.l x = 1} := wf.hG ▸ hu0G.2; exact this.2
            have hdot_ua' : dot wf.l (toR ua') = 1 := by
              have : toR ua' ∈ {x ∈ K d | dot wf.l x = 1} := wf.hG ▸ hua'G.2; exact this.2
            rw [hu0_split, toR_add, dot_add, toR_single, 𝒯           , dot_single_one] at hdot_u0
            have hdot_base := congr_arg (fun z => dot wf.l (toR z)) hua'_add
            rw [toR_add, dot_add, toR_single, 𝒯           , dot_single_one, hdot_ua'] at hdot_base
            rw [toR_add, dot_add]
            have hps := wf.pair_sum ha'_low; rw [hpp'] at hps
            linarith
          have hutilde_G : utilde ∈ Vface G :=
            ⟨hutilde_Vnat, by rw [wf.hG]; exact ⟨subset_convexHull ℝ _ ⟨utilde, hutilde_Vnat, rfl⟩, hutilde_dot⟩⟩
          have hab' : a ≠ b' := fun h => by subst h; simp only [isLow, isHigh, isMid, partner_val] at *; omega
          refine ⟨utilde, hutilde_G, ?_, fun j hj0 => ?_⟩
          · dsimp [utilde, d']; rw [if_neg hab']; omega
          · have hbase_j : base j = 0 := by
              have h0 := hua'J0 j hj0
              by_cases hja' : j = a'
              · subst hja'; simp [base, h0]
              · simp [base, hja', h0]
            have hd'_j : d' j = 0 := by
              dsimp [d']
              split_ifs with hjb'
              · rfl
              · simp only [J0, 𝒜                , 𝒞              , true_and] at hj0
                rcases hj0 with ⟨hnl, hnh⟩ | ⟨hjl, hjnc⟩ | ⟨hj_hi, _⟩
                · exact v_other_ge_half_zero hu0G.1 hb'_hi hu0b' hnl hjb'
                · exact hu0_c2 j hjl hjnc
                · exact v_other_ge_half_zero hu0G.1 hb'_hi hu0b' (by simp only [isLow, isHigh, isMid, partner_val] at *; omega) hjb'
            simp [utilde, hbase_j, hd'_j]
        · push Not at hhi
          refine ⟨u0, hu0G, hu0a, fun j hj0 => ?_⟩
          simp only [J0, 𝒜                , 𝒞              , true_and] at hj0
          rcases hj0 with ⟨hnl, hnh⟩ | ⟨hjl, hjnc⟩ | ⟨hj_hi, hc1j⟩
          · by_cases hjm : isMid d j
            · have := hmid j hjm; omega
            · have hcase : j = ⟨d - 1, by omega⟩ ∨ j = ⟨d - 2, by omega⟩ := by
                simp only [isLow, isHigh, isMid, partner_val] at *
                rcases (show j.val = d - 1 ∨ j.val = d - 2 by omega) with h | h
                · left; exact Fin.ext h
                · right; exact Fin.ext h
              rcases hcase with rfl | rfl <;> assumption
          · exact hu0_c2 j hjl hjnc
          · have := hhi j hj_hi hc1j; omega
  intro a hc1
  exact hind (d - a.val + 1) a hc1 (𝔉                _)

/-! #### Sub-lemma 4.4: Nonemptiness, minimality, diagonal witnesses, and exact dimension -/

private lemma exists_v_VJ0 {d : ℕ} (hd : 2 ≤ d) {G : Set (Fin d → ℝ)}
    (hG : IsWFace d G) (hGne : G ≠ FW d) (wf : WFunc d G) :
    ∃ v ∈ Vface G, ∀ j ∈ J0 d G, v j = 0 := by
  -- Pick v ∈ Vface G \ Wnat d
  have hex : ∃ v ∈ Vface G, v ∉ Wnat d := by
    by_contra hall; push Not at hall
    apply hGne
    refine exposed_eq_of_Vface_eq hG.1 (wface_nonempty hd hG) (FW_isExposed hd)
      (wface_nonempty hd (FW_isWFace hd)) ?_
    rw [Vface_FW hd]
    exact 𝒹                   hall (fun v hvW => ⟨Wnat_sub_Vnat d hvW, hG.2.1 ⟨v, hvW, rfl⟩⟩)
  obtain ⟨v, hvG, hvnotW⟩ := hex
  by_cases hlow : ∃ a : Fin d, isLow d a ∧ 1 ≤ v a
  · obtain ⟨a, ha_low, hva⟩ := hlow
    have hc1 : hasLowOnly d G a := by
      by_contra hc2
      have heq := case2_unique_point ha_low hc2 hvG hva
      exact hvnotW (heq ▸ ⟨a, mem_Widx_iff.mpr (by simp only [isLow, isHigh, isMid, partner_val] at *; omega), rfl⟩)
    obtain ⟨u, huG, _, huJ0⟩ := exists_clean_u hd hG wf a hc1
    exact ⟨u, huG, huJ0⟩
  · push Not at hlow
    have hv_last : v ⟨d - 1, by omega⟩ = 0 := by
      by_contra hne0
      exact hvnotW (v_eq_wGen_of_last hd hvG.1 (by omega) ▸
        ⟨⟨d - 1, by omega⟩, mem_Widx_iff.mpr (by unfold isHigh; dsimp; omega), rfl⟩)
    have hv_pen : v ⟨d - 2, by omega⟩ = 0 := by
      by_contra hne0
      exact hvnotW (v_eq_wGen_of_penult hd hvG.1 (by omega) ▸
        ⟨⟨d - 2, by omega⟩, mem_Widx_iff.mpr (by unfold isHigh; dsimp; omega), rfl⟩)
    -- Cannot have v = 0 (since 0 ∉ G)
    have hv_ne0 : v ≠ 0 := fun h0 => wface_zero_notMem hd hG (by simpa [h0, toR_zero] using hvG.2)
    -- Cannot have v r ≥ 1 for isMid d r (if ≥ 2 then v ∈ Wnat; if = 1 then v = e_r has dot wf.l = 1/2 ≠ 1!)
    have hv_mid : ∀ r : Fin d, isMid d r → v r = 0 := by
      intro r hr
      by_contra hne0
      by_cases hge2 : 2 ≤ v r
      · exact hvnotW (v_eq_wGen_of_mid_ge2 hvG.1 hr hge2 ▸
          ⟨r, mem_Widx_iff.mpr (by simp only [isLow, isHigh, isMid, partner_val] at *; omega), rfl⟩)
      · have hvr1 : v r = 1 := by omega
        have hv_eq : v = Pi.single r 1 := by
          ext k; by_cases hkr : k = r
          · subst hkr; simp [hvr1]
          · simp only [Pi.single_apply, hkr, ↓reduceIte]
            by_cases hkl : isLow d k
            · have := hlow k hkl; omega
            · by_cases hk_hi : isHigh d k
              · by_contra hpos
                have hpair : (r.val + 2) * v r + (k.val + 2) * v k ≤ wt v := by
                  have hsub : ({r, k} : Finset (Fin d)) ⊆ 𝒢           := 𝒰                  _
                  have := 𝒥                                     (f := fun m_ : Fin d => (m_.val + 2) * v m_) hsub (fun _ _ _ => 𝒬           _)
                  rw [𝒳               (Ne.symm hkr)] at this; exact this
                have hwt : wt v ≤ d + 1 := hvG.1
                have hvk1 : 1 ≤ v k := by omega
                simp only [isMid, isHigh] at hr hk_hi; nlinarith
              · have hcase : k = ⟨d - 1, by omega⟩ ∨ k = ⟨d - 2, by omega⟩ := by
                  have hne_val : k.val ≠ r.val := fun h => hkr (Fin.ext h)
                  simp only [isLow, isHigh, isMid, partner_val] at *
                  rcases (show k.val = d - 1 ∨ k.val = d - 2 by omega) with h | h
                  · left; exact Fin.ext h
                  · right; exact Fin.ext h
                rcases hcase with rfl | rfl <;> assumption
        have hdot_v : dot wf.l (toR v) = 1 := by
          have : toR v ∈ {x ∈ K d | dot wf.l x = 1} := wf.hG ▸ hvG.2; exact this.2
        rw [hv_eq, toR_single, 𝒯           , dot_single_one] at hdot_v
        have := wf.mid_eq hr; linarith
    -- Therefore ∃ b high with v b = 1
    obtain ⟨b, hvb_ne0⟩ : ∃ b : Fin d, v b ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne0 (funext hall)
    have hb_hi : isHigh d b := by
      by_contra hnh
      by_cases hbl : isLow d b
      · have := hlow b hbl; omega
      · by_cases hbm : isMid d b
        · exact hvb_ne0 (hv_mid b hbm)
        · have hcase : b = ⟨d - 1, by omega⟩ ∨ b = ⟨d - 2, by omega⟩ := by
            simp only [isLow, isHigh, isMid, partner_val] at *
            rcases (show b.val = d - 1 ∨ b.val = d - 2 by omega) with h | h
            · left; exact Fin.ext h
            · right; exact Fin.ext h
          rcases hcase with rfl | rfl <;> exact hvb_ne0 (by assumption)
    set a := partner d b
    by_cases hc1 : hasLowOnly d G a
    · obtain ⟨u, huG, _, huJ0⟩ := exists_clean_u hd hG wf a hc1
      exact ⟨u, huG, huJ0⟩
    · refine ⟨v, hvG, fun j hj0 => ?_⟩
      simp only [J0, 𝒜                , 𝒞              , true_and] at hj0
      rcases hj0 with ⟨hnl, hnh⟩ | ⟨hjl, _⟩ | ⟨hj_hi, hc1j⟩
      · by_cases hjm : isMid d j
        · exact hv_mid j hjm
        · have hcase : j = ⟨d - 1, by omega⟩ ∨ j = ⟨d - 2, by omega⟩ := by
            simp only [isLow, isHigh, isMid, partner_val] at *
            rcases (show j.val = d - 1 ∨ j.val = d - 2 by omega) with h | h
            · left; exact Fin.ext h
            · right; exact Fin.ext h
          rcases hcase with rfl | rfl <;> assumption
      · have := hlow j hjl; omega
      · have hjb : j ≠ b := fun h => by subst h; exact hc1 hc1j
        exact v_other_ge_half_zero hvG.1 hb_hi (by omega) (by simp only [isLow, isHigh, isMid, partner_val] at *; omega) hjb

private lemma bucket2_G_core {d : ℕ} (hd : 2 ≤ d) {G : Set (Fin d → ℝ)}
    (hG : IsWFace d G) (hGne : G ≠ FW d) :
    (∀ S ⊆ Jstar d G, sliceG G S ∈ Kexp d ∧ (0 : Fin d → ℝ) ∉ sliceG G S ∧
      minWFace d (sliceG G S) = G) ∧
    𝓸         (sliceG G) ((Jstar d G).powerset : Set (Finset (Fin d))) ∧
    (∀ S ⊆ Jstar d G,
      Module.finrank ℝ (vectorSpan ℝ (sliceG G S)) + S.card =
        Module.finrank ℝ (vectorSpan ℝ G)) := by
  obtain ⟨wf⟩ := exists_WFunc hd hG
  -- Extract qClean and uClean via Classical.choose
  have hq_ex := exists_clean_q hd hG wf
  let qC : Fin d → (Fin d → ℕ) := fun a => if h : a ∈ Ared d G then (hq_ex a h).choose else 0
  have hqC_wt : ∀ a ∈ Ared d G, wt (qC a) ≤ a.val + 2 := fun a h => by
    dsimp [qC]; rw [dif_pos h]; exact (hq_ex a h).choose_spec.1
  have hqC_dot : ∀ a ∈ Ared d G, dot wf.l (toR (qC a)) = wf.l a := fun a h => by
    dsimp [qC]; rw [dif_pos h]; exact (hq_ex a h).choose_spec.2.1
  have hqC_zero : ∀ a ∈ Ared d G, ∀ j ∈ Jstar d G, qC a j = 0 := fun a h => by
    dsimp [qC]; rw [dif_pos h]; exact (hq_ex a h).choose_spec.2.2
  have hu_ex := exists_clean_u hd hG wf
  let uC : Fin d → (Fin d → ℕ) := fun a => if h : hasLowOnly d G a then (hu_ex a h).choose else 0
  have huC_G : ∀ a, hasLowOnly d G a → uC a ∈ Vface G := fun a h => by
    dsimp [uC]; rw [dif_pos h]; exact (hu_ex a h).choose_spec.1
  have huC_pos : ∀ a, hasLowOnly d G a → 1 ≤ uC a a := fun a h => by
    dsimp [uC]; rw [dif_pos h]; exact (hu_ex a h).choose_spec.2.1
  have huC_J0 : ∀ a, hasLowOnly d G a → ∀ j ∈ J0 d G, uC a j = 0 := fun a h => by
    dsimp [uC]; rw [dif_pos h]; exact (hu_ex a h).choose_spec.2.2
  -- Reduction map red : V_{J0}(G) → V_{J*}(G)
  let red : (Fin d → ℕ) → (Fin d → ℕ) := fun v =>
    (fun k => if k ∈ Ared d G then 0 else v k) + ∑ a ∈ Ared d G, v a • qC a
  have hred_sub_eq : ∀ v : Fin d → ℕ,
      toR v - toR (red v) = ∑ a ∈ Ared d G, (v a : ℝ) • (Pi.single a (1 : ℝ) - toR (qC a)) := by
    intro v
    ext k
    simp only [Pi.sub_apply, red, toR, Pi.add_apply, 𝒪               , Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, 𝓦           , 𝓘           , 𝓱           , mul_sub, 𝒴                     ]
    by_cases hk : k ∈ Ared d G
    · simp only [hk, ↓reduceIte, 𝒽            , zero_add]
      have h1 : ∑ a ∈ Ared d G, (v a : ℝ) * (if k = a then (1 : ℝ) else 0) = (v k : ℝ) := by
        rw [𝓁                    k]
        · simp
        · intro a _ hak; simp [Ne.symm hak]
        · intro h; exact absurd hk h
      rw [h1]
    · simp only [hk, ↓reduceIte]
      have h1 : ∑ a ∈ Ared d G, (v a : ℝ) * (if k = a then (1 : ℝ) else 0) = 0 :=
        𝒲                  fun a ha => by simp [show k ≠ a from fun he => hk (he ▸ ha)]
      rw [h1]; ring
  have hred_mem : ∀ v ∈ Vface G, (∀ j ∈ J0 d G, v j = 0) →
      red v ∈ Vface (sliceG G (Jstar d G)) := by
    intro v hvG hvJ0
    have hv_split : v = (fun k => if k ∈ Ared d G then 0 else v k) + ∑ a ∈ Ared d G, Pi.single a (v a) := by
      ext k; simp only [Pi.add_apply, 𝒪               , Pi.single_apply, 𝓚                ]
      split_ifs <;> omega
    have hred_wt : wt (red v) ≤ d + 1 := by
      have hwt_s : wt (∑ a ∈ Ared d G, v a • qC a) = ∑ a ∈ Ared d G, v a * wt (qC a) := by
        simp only [wt, 𝒪               , Pi.smul_apply, smul_eq_mul, 𝒸             ]
        rw [𝓅              ]
        refine 𝒦                rfl fun a _ => 𝒦                rfl fun j _ => by ring
      have hwt_v : wt v = wt (fun k => if k ∈ Ared d G then 0 else v k) + ∑ a ∈ Ared d G, (a.val + 2) * v a := by
        conv_lhs => rw [hv_split]
        rw [wt_add]; congr 1
        simp only [wt, 𝒪               , Pi.single_apply, 𝒸             ]
        rw [𝓅              ]; refine 𝒦                rfl fun a _ => by simp
      rw [wt_add, hwt_s]
      have hle_part : ∑ a ∈ Ared d G, v a * wt (qC a) ≤ ∑ a ∈ Ared d G, (a.val + 2) * v a :=
        𝓋                 fun a ha => by
          calc v a * wt (qC a) ≤ v a * (a.val + 2) := 𝓐                   _ (hqC_wt a ha)
            _ = (a.val + 2) * v a := 𝓰            _ _
      have hwt : wt v ≤ d + 1 := hvG.1
      omega
    have hred_dot : dot wf.l (toR (red v)) = 1 := by
      have hv_dot : dot wf.l (toR v) = 1 := by
        have : toR v ∈ {x ∈ K d | dot wf.l x = 1} := wf.hG ▸ hvG.2; exact this.2
      have hdiff : dot wf.l (toR v) - dot wf.l (toR (red v)) = 0 := by
        change dotLM wf.l (toR v) - dotLM wf.l (toR (red v)) = 0
        rw [← map_sub]
        rw [hred_sub_eq v, map_sum]
        refine 𝒲                  fun a ha => ?_
        rw [map_smul, smul_eq_mul, map_sub]
        change (v a : ℝ) * (dot wf.l (Pi.single a 1) - dot wf.l (toR (qC a))) = 0
        rw [dot_single_one, hqC_dot a ha, sub_self, mul_zero]
      linarith
    rw [Vface_sliceG]
    refine ⟨⟨hred_wt, by rw [wf.hG]; exact ⟨subset_convexHull ℝ _ ⟨red v, hred_wt, rfl⟩, hred_dot⟩⟩, fun j hj => ?_⟩
    simp only [red, Pi.add_apply, 𝒪               , Pi.smul_apply, smul_eq_mul]
    have hsum0 : ∑ a ∈ Ared d G, v a * qC a j = 0 :=
      𝒲                  fun a ha => by rw [hqC_zero a ha j hj, mul_zero]
    rw [hsum0, add_zero]
    split_ifs with hjA
    · rfl
    · exact hvJ0 j ((𝒿.mp                hj).resolve_right hjA)
  -- Nonemptiness of Vmin = Vface (sliceG G (Jstar d G))
  obtain ⟨v0, hv0G, hv0J0⟩ := exists_v_VJ0 hd hG hGne wf
  set p0 : Fin d → ℕ := red v0
  have hp0_mem : p0 ∈ Vface (sliceG G (Jstar d G)) := hred_mem v0 hv0G hv0J0
  have hp0_G : p0 ∈ Vface G := (Vface_sliceG G (Jstar d G) ▸ hp0_mem).1
  have hp0_zero : ∀ j ∈ Jstar d G, p0 j = 0 := (Vface_sliceG G (Jstar d G) ▸ hp0_mem).2
  -- Helper: any v ∈ Vface G has a clean representation in terms of Wnat and V_{J0}(G)
  have hrep_v : ∀ v ∈ Vface G,
      (v ∈ Wnat d) ∨
      (∀ j ∈ J0 d G, v j = 0) ∨
      (∃ r : Fin d, isMid d r ∧ ∃ v2 ∈ Vface G, (∀ j ∈ J0 d G, v2 j = 0) ∧
        (2 : ℝ) • toR v = toR (wGen d r) + toR v2) ∨
      (∃ a : Fin d, ∃ ha : isLow d a, hasLowOnly d G a ∧ ∃ ut ∈ Vface G, (∀ j ∈ J0 d G, ut j = 0) ∧
        toR v + toR (uC a) = toR (wGen d a) + toR ut) := by
    intro v hvG
    by_cases hvW : v ∈ Wnat d
    · exact Or.inl hvW
    · have hv_last : v ⟨d - 1, by omega⟩ = 0 := by
        by_contra hne0
        exact hvW (v_eq_wGen_of_last hd hvG.1 (by omega) ▸
          ⟨⟨d - 1, by omega⟩, mem_Widx_iff.mpr (by unfold isHigh; dsimp; omega), rfl⟩)
      have hv_pen : v ⟨d - 2, by omega⟩ = 0 := by
        by_contra hne0
        exact hvW (v_eq_wGen_of_penult hd hvG.1 (by omega) ▸
          ⟨⟨d - 2, by omega⟩, mem_Widx_iff.mpr (by unfold isHigh; dsimp; omega), rfl⟩)
      have hv_c2 : ∀ a'' : Fin d, isLow d a'' → ¬ hasLowOnly d G a'' → v a'' = 0 := by
        intro a'' ha'' hnc2
        by_contra hne0
        exact hvW (case2_unique_point ha'' hnc2 hvG (by omega) ▸
          ⟨a'', mem_Widx_iff.mpr (by simp only [isLow, isHigh, isMid, partner_val] at *; omega), rfl⟩)
      by_cases hmid : ∃ r : Fin d, isMid d r ∧ 1 ≤ v r
      · obtain ⟨r, hr, hvr⟩ := hmid
        have hvr1 : v r = 1 := by
          by_contra hne1
          exact hvW (v_eq_wGen_of_mid_ge2 hvG.1 hr (by omega) ▸
            ⟨r, mem_Widx_iff.mpr (by simp only [isLow, isHigh, isMid, partner_val] at *; omega), rfl⟩)
        let v2 : Fin d → ℕ := 2 • (fun k => if k = r then 0 else v k)
        have hv_split : v = Pi.single r 1 + (fun k => if k = r then 0 else v k) := by
          ext k; by_cases hkr : k = r
          · subst hkr; simp [hvr1]
          · simp [Pi.single_apply, hkr]
        have hv2_Vnat : v2 ∈ Vnat d := by
          change wt v2 ≤ d + 1; rw [wt_smul]
          have h1 := congr_arg wt hv_split
          rw [wt_add, wt_single, mul_one] at h1
          have hwt : wt v ≤ d + 1 := hvG.1
          simp only [isLow, isHigh, isMid, partner_val] at *; omega
        have hv2_dot : dot wf.l (toR v2) = 1 := by
          have hv_dot : dot wf.l (toR v) = 1 := by
            have : toR v ∈ {x ∈ K d | dot wf.l x = 1} := wf.hG ▸ hvG.2; exact this.2
          rw [hv_split, toR_add, dot_add, toR_single, 𝒯           , dot_single_one] at hv_dot
          have htoR2 : toR v2 = (2 : ℝ) • toR (fun k => if k = r then 0 else v k) := by ext k; simp [v2, toR]
          rw [htoR2, dot_smul]; have := wf.mid_eq hr; linarith
        have hv2_G : v2 ∈ Vface G := ⟨hv2_Vnat, by rw [wf.hG]; exact ⟨subset_convexHull ℝ _ ⟨v2, hv2_Vnat, rfl⟩, hv2_dot⟩⟩
        have hv2_J0 : ∀ j ∈ J0 d G, v2 j = 0 := by
          intro j hj0
          simp only [J0, 𝒜                , 𝒞              , true_and] at hj0
          simp only [v2, Pi.smul_apply, smul_eq_mul]
          rcases hj0 with ⟨hnl, hnh⟩ | ⟨hjl, hjnc⟩ | ⟨hj_hi, _⟩
          · by_cases hjr : j = r
            · simp [hjr]
            · have hcase : j = ⟨d - 1, by omega⟩ ∨ j = ⟨d - 2, by omega⟩ := by
                have hne_val : j.val ≠ r.val := fun h => hjr (Fin.ext h)
                simp only [isLow, isHigh, isMid, partner_val] at *
                rcases (show j.val = d - 1 ∨ j.val = d - 2 by omega) with h | h
                · left; exact Fin.ext h
                · right; exact Fin.ext h
              rcases hcase with rfl | rfl <;> simp [hjr, hv_last, hv_pen]
          · have hjr : j ≠ r := fun h => by subst h; simp only [isLow, isHigh, isMid, partner_val] at *; omega
            simp [hjr, hv_c2 j hjl hjnc]
          · have hjr : j ≠ r := fun h => by subst h; simp only [isLow, isHigh, isMid, partner_val] at *; omega
            have hvj : v j = 0 := by
              by_contra hne0
              have hpair : (r.val + 2) * v r + (j.val + 2) * v j ≤ wt v := by
                have hsub : ({r, j} : Finset (Fin d)) ⊆ 𝒢           := 𝒰                  _
                have := 𝒥                                     (f := fun m_ : Fin d => (m_.val + 2) * v m_) hsub (fun _ _ _ => 𝒬           _)
                rw [𝒳               (Ne.symm hjr)] at this; exact this
              have hwt : wt v ≤ d + 1 := hvG.1
              have hvj1 : 1 ≤ v j := by omega
              simp only [isMid, isHigh] at hr hj_hi; nlinarith
            simp [hjr, hvj]
        have heq_vec : (2 : ℝ) • toR v = toR (wGen d r) + toR v2 := by
          ext k; unfold wGen; rw [if_neg (by simp only [isLow, isHigh, isMid, partner_val] at *; omega), if_pos hr]
          by_cases hkr : k = r
          · subst hkr; simp [toR, v2, hvr1]
          · simp [toR, v2, Pi.single_apply, hkr]
        exact Or.inr (Or.inr (Or.inl ⟨r, hr, v2, hv2_G, hv2_J0, heq_vec⟩))
      · push Not at hmid
        by_cases hhi : ∃ b : Fin d, ∃ hb : isHigh d b, hasLowOnly d G (partner d b) ∧ 1 ≤ v b
        · obtain ⟨b, hb_hi, hc1, hvb⟩ := hhi
          have hvb1 : v b = 1 := le_antisymm (v_high_le_one hvG.1 hb_hi) hvb
          set a := partner d b
          have ha_low : isLow d a := partner_low_of_high hb_hi
          have hpp : partner d a = b := partner_partner b hb_hi.1
          let d' : Fin d → ℕ := fun k => if k = b then 0 else v k
          have hv_split : v = Pi.single b 1 + d' := by
            ext k; dsimp [d']; by_cases hkb : k = b
            · subst hkb; simp [hvb1]
            · simp [Pi.single_apply, hkb]
          have hd'_wt : wt d' ≤ a.val + 2 := by
            have := congr_arg wt hv_split
            rw [wt_add, wt_single, mul_one] at this
            have hwt : wt v ≤ d + 1 := hvG.1
            have ha_val : a.val = d - 3 - b.val := rfl
            simp only [isHigh] at hb_hi; omega
          let base : Fin d → ℕ := fun k => if k = a then uC a a - 1 else uC a k
          have hu_add : base + Pi.single a 1 = uC a := by
            ext k; dsimp [base]; by_cases hka : k = a
            · subst hka; simp; have := huC_pos a hc1; omega
            · simp [hka]
          let ut : Fin d → ℕ := base + d'
          have hut_Vnat : ut ∈ Vnat d := by
            change wt ut ≤ d + 1
            have h1 := congr_arg wt hu_add
            rw [wt_add, wt_single, mul_one] at h1
            have hwt_u : wt (uC a) ≤ d + 1 := (huC_G a hc1).1
            rw [wt_add]; omega
          have hut_dot : dot wf.l (toR ut) = 1 := by
            have hdot_v : dot wf.l (toR v) = 1 := by
              have : toR v ∈ {x ∈ K d | dot wf.l x = 1} := wf.hG ▸ hvG.2; exact this.2
            have hdot_u : dot wf.l (toR (uC a)) = 1 := by
              have : toR (uC a) ∈ {x ∈ K d | dot wf.l x = 1} := wf.hG ▸ (huC_G a hc1).2; exact this.2
            rw [hv_split, toR_add, dot_add, toR_single, 𝒯           , dot_single_one] at hdot_v
            have hdot_base := congr_arg (fun z => dot wf.l (toR z)) hu_add
            rw [toR_add, dot_add, toR_single, 𝒯           , dot_single_one, hdot_u] at hdot_base
            rw [toR_add, dot_add]
            have hps := wf.pair_sum ha_low; rw [hpp] at hps
            linarith
          have hut_G : ut ∈ Vface G := ⟨hut_Vnat, by rw [wf.hG]; exact ⟨subset_convexHull ℝ _ ⟨ut, hut_Vnat, rfl⟩, hut_dot⟩⟩
          have hut_J0 : ∀ j ∈ J0 d G, ut j = 0 := by
            intro j hj0
            have hbase_j : base j = 0 := by
              have h0 := huC_J0 a hc1 j hj0
              by_cases hja : j = a
              · subst hja; simp [base, h0]
              · simp [base, hja, h0]
            have hd'_j : d' j = 0 := by
              dsimp [d']
              split_ifs with hjb
              · rfl
              · simp only [J0, 𝒜                , 𝒞              , true_and] at hj0
                rcases hj0 with ⟨hnl, _⟩ | ⟨hjl, hjnc⟩ | ⟨hj_hi, _⟩
                · exact v_other_ge_half_zero hvG.1 hb_hi hvb hnl hjb
                · exact hv_c2 j hjl hjnc
                · exact v_other_ge_half_zero hvG.1 hb_hi hvb (by simp only [isLow, isHigh] at hj_hi ⊢; omega) hjb
            simp [ut, hbase_j, hd'_j]
          have heq_vec : toR v + toR (uC a) = toR (wGen d a) + toR ut := by
            have hnat : v + uC a = wGen d a + ut := by
              ext k
              have hw_eq : wGen d a k = (Pi.single a 1 : Fin d → ℕ) k + (Pi.single b 1 : Fin d → ℕ) k := by
                unfold wGen; rw [if_pos ha_low, hpp]; rfl
              have h1 := congr_fun hv_split k
              have h2 := congr_fun hu_add k
              simp only [Pi.add_apply, ut] at h1 h2 ⊢
              omega
            rw [← toR_add, ← toR_add, hnat]
          exact Or.inr (Or.inr (Or.inr ⟨a, ha_low, hc1, ut, hut_G, hut_J0, heq_vec⟩))
        · push Not at hhi
          refine Or.inr (Or.inl fun j hj0 => ?_)
          simp only [J0, 𝒜                , 𝒞              , true_and] at hj0
          rcases hj0 with ⟨hnl, hnh⟩ | ⟨hjl, hjnc⟩ | ⟨hj_hi, hc1j⟩
          · by_cases hjm : isMid d j
            · have := hmid j hjm; omega
            · have hcase : j = ⟨d - 1, by omega⟩ ∨ j = ⟨d - 2, by omega⟩ := by
                simp only [isLow, isHigh, isMid, partner_val] at *
                rcases (show j.val = d - 1 ∨ j.val = d - 2 by omega) with h | h
                · left; exact Fin.ext h
                · right; exact Fin.ext h
              rcases hcase with rfl | rfl <;> assumption
          · exact hv_c2 j hjl hjnc
          · have := hhi j hj_hi hc1j; omega
  -- Part 1: minWFace d (sliceG G (Jstar d G)) = G
  have hmin_Fmin : minWFace d (sliceG G (Jstar d G)) = G := by
    have hFmin_exp := sliceG_isExposed hd hG (Jstar d G)
    have hFmin_ne : (sliceG G (Jstar d G)).Nonempty := ⟨toR p0, hp0_mem.2⟩
    have hFmin_0 : (0 : Fin d → ℝ) ∉ sliceG G (Jstar d G) := fun h => wface_zero_notMem hd hG h.1
    obtain ⟨hminW, hFmin_sub, hmin_le, _⟩ := minWFace_props hd hFmin_exp hFmin_ne hFmin_0
    apply 𝒹                   (hmin_le G hG (fun _ hx => hx.1))
    -- Show G ⊆ G' for G' := minWFace d (sliceG G (Jstar d G))
    obtain ⟨wf'⟩ := exists_WFunc hd hminW
    have hvJ0_wf' : ∀ v ∈ Vface G, (∀ j ∈ J0 d G, v j = 0) → dot wf'.l (toR v) = 1 := by
      intro v hvG hvJ0
      have hrv : red v ∈ Vface (sliceG G (Jstar d G)) := hred_mem v hvG hvJ0
      have hrv_G' : toR (red v) ∈ minWFace d (sliceG G (Jstar d G)) := hFmin_sub hrv.2
      have hdot_rv : dot wf'.l (toR (red v)) = 1 := by
        have : toR (red v) ∈ {x ∈ K d | dot wf'.l x = 1} := wf'.hG ▸ hrv_G'; exact this.2
      have hdiff_ge : 0 ≤ dot wf'.l (toR v) - dot wf'.l (toR (red v)) := by
        change 0 ≤ dotLM wf'.l (toR v) - dotLM wf'.l (toR (red v))
        rw [← map_sub]
        rw [hred_sub_eq v, map_sum]
        refine 𝓑                 fun a ha => ?_
        rw [map_smul, smul_eq_mul, map_sub]
        change 0 ≤ (v a : ℝ) * (dot wf'.l (Pi.single a 1) - dot wf'.l (toR (qC a)))
        rw [dot_single_one]
        exact mul_nonneg (𝓇               _) (sub_nonneg.mpr (wf'.hsuper a (qC a) (hqC_wt a ha)))
      have hle1 := wf'.hle v hvG.1
      linarith
    have hvG_wf' : ∀ v ∈ Vface G, toR v ∈ minWFace d (sliceG G (Jstar d G)) := by
      intro v hvG
      rw [wf'.hG]
      refine ⟨subset_convexHull ℝ _ ⟨v, hvG.1, rfl⟩, ?_⟩
      rcases hrep_v v hvG with hvW | hvJ0 | ⟨r, hr, v2, hv2G, hv2J0, heq⟩ | ⟨a, ha, hc1, ut, hutG, hutJ0, heq⟩
      · rcases hvW with ⟨i, hiW, rfl⟩; exact wf'.hW i (𝒷.mp              hiW)
      · exact hvJ0_wf' v hvG hvJ0
      · have h1 := congr_arg (dot wf'.l) heq
        rw [dot_smul, dot_add, hvJ0_wf' v2 hv2G hv2J0] at h1
        have hw1 : dot wf'.l (toR (wGen d r)) = 1 :=
          wf'.hW r (mem_Widx_iff.mpr (by simp only [isLow, isHigh, isMid, partner_val] at *; omega))
        linarith
      · have h1 := congr_arg (dot wf'.l) heq
        rw [dot_add, dot_add, hvJ0_wf' (uC a) (huC_G a hc1) (huC_J0 a hc1),
          hvJ0_wf' ut hutG hutJ0] at h1
        have hw1 : dot wf'.l (toR (wGen d a)) = 1 :=
          wf'.hW a (mem_Widx_iff.mpr (by simp only [isLow, isHigh, isMid, partner_val] at *; omega))
        linarith
    conv_lhs => rw [exposed_eq_convexHull_Vface hG.1 (wface_nonempty hd hG)]
    refine convexHull_min (by rintro _ ⟨v, hvG, rfl⟩; exact hvG_wf' v hvG) ?_
    rw [wf'.hG]
    intro x hx y hy c1 c2 hc1' hc2' h12
    refine ⟨convex_convexHull ℝ _ hx.1 hy.1 hc1' hc2' h12, ?_⟩
    rw [dot_add, dot_smul, dot_smul, hx.2, hy.2]; linear_combination h12
  have hpart1 : ∀ S ⊆ Jstar d G, sliceG G S ∈ Kexp d ∧ (0 : Fin d → ℝ) ∉ sliceG G S ∧
      minWFace d (sliceG G S) = G := by
    intro S hSJ
    have hsub_min : sliceG G (Jstar d G) ⊆ sliceG G S := fun x hx => ⟨hx.1, fun j hj => hx.2 j (hSJ hj)⟩
    have hne : (sliceG G S).Nonempty := ⟨toR p0, hsub_min hp0_mem.2⟩
    have h0 : (0 : Fin d → ℝ) ∉ sliceG G S := fun h => wface_zero_notMem hd hG h.1
    have hneK : sliceG G S ≠ K d := fun hEq => h0 (hEq.symm ▸ zero_mem_K d)
    have hexp := sliceG_isExposed hd hG S
    obtain ⟨hSW, hSsub, hSmin, _⟩ := minWFace_props hd hexp hne h0
    have hmin_eq : minWFace d (sliceG G S) = G := by
      apply 𝒹                   (hSmin G hG (fun _ hx => hx.1))
      conv_lhs => rw [← hmin_Fmin]
      have hFmin_exp := sliceG_isExposed hd hG (Jstar d G)
      have hFmin_ne : (sliceG G (Jstar d G)).Nonempty := ⟨toR p0, hp0_mem.2⟩
      have hFmin_0 : (0 : Fin d → ℝ) ∉ sliceG G (Jstar d G) := fun h => wface_zero_notMem hd hG h.1
      exact (minWFace_props hd hFmin_exp hFmin_ne hFmin_0).2.2.1 _ hSW (hsub_min.trans hSsub)
    exact ⟨⟨hexp, hne, hneK⟩, h0, hmin_eq⟩
  -- Part 2: Diagonal positive witnesses wDiag j for every j ∈ Jstar d G
  have hex_diag : ∀ j ∈ Jstar d G, ∃ w ∈ Vface G, 0 < w j ∧ ∀ i ∈ Jstar d G, i ≠ j → w i = 0 := by
    intro j hj
    rcases 𝒿.mp                hj with hj0 | hjA
    · simp only [J0, 𝒜                , 𝒞              , true_and] at hj0
      rcases hj0 with ⟨hnl, hnh⟩ | ⟨hjl, hjnc⟩ | ⟨hj_hi, hc1j⟩
      · -- last, penult, or mid: wGen d j
        have hjW : j ∈ Widx d := mem_Widx_iff.mpr hnh
        refine ⟨wGen d j, ⟨wGen_mem_Vnat j, hG.2.1 ⟨_, ⟨j, hjW, rfl⟩, rfl⟩⟩, wGen_diag_pos hjW, ?_⟩
        intro i _ hij
        unfold wGen; rw [if_neg hnl]
        split_ifs <;> simp [Pi.single_apply, hij]
      · -- Case-2 low a = j: wGen d j = e_j + e_{partner j}
        have hjW : j ∈ Widx d := mem_Widx_iff.mpr (by simp only [isLow, isHigh, isMid, partner_val] at *; omega)
        refine ⟨wGen d j, ⟨wGen_mem_Vnat j, hG.2.1 ⟨_, ⟨j, hjW, rfl⟩, rfl⟩⟩, wGen_diag_pos hjW, ?_⟩
        intro i hi hij
        unfold wGen; rw [if_pos hjl]
        have hip : i ≠ partner d j := by
          intro hEq; subst hEq
          rcases 𝒿.mp                hi with hi0 | hiA
          · simp only [J0, 𝒜                , 𝒞              , true_and] at hi0
            have hph := partner_high_of_low hjl
            rcases hi0 with ⟨_, hnh⟩ | ⟨hpl, _⟩ | ⟨_, hc1p⟩
            · exact hnh hph
            · simp only [isLow, isHigh, isMid, partner_val] at *; omega
            · rw [partner_partner j (by simp only [isLow, isHigh, isMid, partner_val] at *; omega)] at hc1p; exact hjnc hc1p
          · have hpl := (𝒜.mp                 hiA).2.1.1
            have hph := partner_high_of_low hjl
            simp only [isLow, isHigh, isMid, partner_val] at *; omega
        simp [Pi.single_apply, hij, hip]
      · -- Case-1 high b = j: split on whether a = partner j is in Ared (Type 1b) or Type 1a!
        set a := partner d j
        have ha_low : isLow d a := partner_low_of_high hj_hi
        have hpp : partner d a = j := partner_partner j hj_hi.1
        by_cases haA : a ∈ Ared d G
        · -- Type 1b: w = e_j + qC a
          let w := Pi.single j 1 + qC a
          have hw_Vnat : w ∈ Vnat d := by
            change wt w ≤ d + 1; rw [wt_add, wt_single, mul_one]
            have hqwt := hqC_wt a haA
            have ha_val : a.val = d - 3 - j.val := rfl
            simp only [isHigh] at hj_hi; omega
          have hw_dot : dot wf.l (toR w) = 1 := by
            rw [toR_add, dot_add, toR_single, 𝒯           , dot_single_one, hqC_dot a haA]
            have := wf.pair_sum ha_low; rw [hpp] at this; linarith
          have hw_G : w ∈ Vface G := ⟨hw_Vnat, by rw [wf.hG]; exact ⟨subset_convexHull ℝ _ ⟨w, hw_Vnat, rfl⟩, hw_dot⟩⟩
          refine ⟨w, hw_G, by simp [w], fun i hi hij => ?_⟩
          simp [w, Pi.single_apply, hij, hqC_zero a haA i hi]
        · -- Type 1a: w = wGen d a = e_a + e_j (note a ∉ Jstar d G!)
          have haW : a ∈ Widx d := mem_Widx_iff.mpr (by simp only [isLow, isHigh, isMid, partner_val] at *; omega)
          have ha_notJ : a ∉ Jstar d G := by
            intro haJ
            rcases 𝒿.mp                haJ with ha0 | haA'
            · simp only [J0, 𝒜                , 𝒞              , true_and] at ha0
              rcases ha0 with ⟨hnl, _⟩ | ⟨_, hnc1⟩ | ⟨hh, _⟩
              · exact hnl ha_low
              · exact hnc1 hc1j
              · simp only [isLow, isHigh, isMid, partner_val] at *; omega
            · exact haA haA'
          refine ⟨wGen d a, ⟨wGen_mem_Vnat a, hG.2.1 ⟨_, ⟨a, haW, rfl⟩, rfl⟩⟩, ?_, ?_⟩
          · unfold wGen; rw [if_pos ha_low, hpp]; simp
          · intro i hi hij
            have hia : i ≠ a := fun h => ha_notJ (h ▸ hi)
            unfold wGen; rw [if_pos ha_low, hpp]; simp [Pi.single_apply, hia, hij]
    · -- j ∈ Ared d G: reduce uC j on Ared \ {j}!
      have hj_c1 : hasLowOnly d G j := (𝒜.mp                 hjA).2.1
      let Aother : Finset (Fin d) := (Ared d G).erase j
      let w : Fin d → ℕ :=
        (fun k => if k ∈ Aother then 0 else uC j k) + ∑ a' ∈ Aother, uC j a' • qC a'
      have hu_split : uC j = (fun k => if k ∈ Aother then 0 else uC j k) + ∑ a' ∈ Aother, Pi.single a' (uC j a') := by
        ext k; simp only [Pi.add_apply, 𝒪               , Pi.single_apply, 𝓚                ]
        split_ifs <;> omega
      have hw_Vnat : w ∈ Vnat d := by
        change wt w ≤ d + 1
        have hwt_s : wt (∑ a' ∈ Aother, uC j a' • qC a') = ∑ a' ∈ Aother, uC j a' * wt (qC a') := by
          simp only [wt, 𝒪               , Pi.smul_apply, smul_eq_mul, 𝒸             ]
          rw [𝓅              ]
          refine 𝒦                rfl fun a' _ => 𝒦                rfl fun k _ => by ring
        have hwt_u : wt (uC j) = wt (fun k => if k ∈ Aother then 0 else uC j k) + ∑ a' ∈ Aother, (a'.val + 2) * uC j a' := by
          conv_lhs => rw [hu_split]
          rw [wt_add]
          congr 1
          simp only [wt, 𝒪               , Pi.single_apply, 𝒸             ]
          rw [𝓅              ]; refine 𝒦                rfl fun a' _ => by simp
        rw [wt_add, hwt_s]
        have hle_part : ∑ a' ∈ Aother, uC j a' * wt (qC a') ≤ ∑ a' ∈ Aother, (a'.val + 2) * uC j a' :=
          𝓋                 fun a' ha' => by
            calc uC j a' * wt (qC a') ≤ uC j a' * (a'.val + 2) :=
                  𝓐                   _ (hqC_wt a' (𝓜                       ha'))
              _ = (a'.val + 2) * uC j a' := 𝓰            _ _
        have hwt_uj : wt (uC j) ≤ d + 1 := (huC_G j hj_c1).1
        omega
      have hw_dot : dot wf.l (toR w) = 1 := by
        have hdot_u : dot wf.l (toR (uC j)) = 1 := by
          have : toR (uC j) ∈ {x ∈ K d | dot wf.l x = 1} := wf.hG ▸ (huC_G j hj_c1).2; exact this.2
        have hsub_eq : toR (uC j) - toR w =
            ∑ a' ∈ Aother, (uC j a' : ℝ) • (Pi.single a' (1 : ℝ) - toR (qC a')) := by
          ext k
          simp only [Pi.sub_apply, w, toR, Pi.add_apply, 𝒪               , Pi.smul_apply, smul_eq_mul,
            Pi.single_apply, 𝓦           , 𝓘           , 𝓱           , mul_sub, 𝒴                     ]
          by_cases hk : k ∈ Aother
          · simp only [hk, ↓reduceIte, 𝒽            , zero_add]
            have h1 : ∑ a' ∈ Aother, (uC j a' : ℝ) * (if k = a' then (1 : ℝ) else 0) = (uC j k : ℝ) := by
              rw [𝓁                    k]
              · simp
              · intro a' _ hak; simp [Ne.symm hak]
              · intro h; exact absurd hk h
            rw [h1]
          · simp only [hk, ↓reduceIte]
            have h1 : ∑ a' ∈ Aother, (uC j a' : ℝ) * (if k = a' then (1 : ℝ) else 0) = 0 :=
              𝒲                  fun a' ha' => by simp [show k ≠ a' from fun he => hk (he ▸ ha')]
            rw [h1]; ring
        have hdiff : dot wf.l (toR (uC j)) - dot wf.l (toR w) = 0 := by
          change dotLM wf.l (toR (uC j)) - dotLM wf.l (toR w) = 0
          rw [← map_sub]
          rw [hsub_eq, map_sum]
          refine 𝒲                  fun a' ha' => ?_
          rw [map_smul, smul_eq_mul, map_sub]
          change (uC j a' : ℝ) * (dot wf.l (Pi.single a' 1) - dot wf.l (toR (qC a'))) = 0
          rw [dot_single_one, hqC_dot a' (𝓜                       ha'), sub_self, mul_zero]
        linarith
      have hw_G : w ∈ Vface G := ⟨hw_Vnat, by rw [wf.hG]; exact ⟨subset_convexHull ℝ _ ⟨w, hw_Vnat, rfl⟩, hw_dot⟩⟩
      refine ⟨w, hw_G, ?_, fun i hi hij => ?_⟩
      · have hjnot : j ∉ Aother := 𝔢                   j _
        dsimp [w]; simp only [Pi.add_apply, hjnot, ↓reduceIte]; have := huC_pos j hj_c1; omega
      · simp only [w, Pi.add_apply, 𝒪               , Pi.smul_apply, smul_eq_mul]
        have hsum0 : ∑ a' ∈ Aother, uC j a' * qC a' i = 0 :=
          𝒲                  fun a' ha' => by rw [hqC_zero a' (𝓜                       ha') i hi, mul_zero]
        rw [hsum0, add_zero]
        split_ifs with hiO
        · rfl
        · rcases 𝒿.mp                hi with hi0 | hiA
          · exact huC_J0 j hj_c1 i hi0
          · exact absurd (𝓉.mpr                ⟨hij, hiA⟩) hiO
  -- Injectivity of S ↦ sliceG G S on powerset of Jstar d G
  have hpart2 : 𝓸         (sliceG G) ((Jstar d G).powerset : Set (Finset (Fin d))) := by
    intro S1 hS1 S2 hS2 hEq
    have h1J : S1 ⊆ Jstar d G := 𝒱.mp                   (𝒷.mp              hS1)
    have h2J : S2 ⊆ Jstar d G := 𝒱.mp                   (𝒷.mp              hS2)
    ext j
    constructor
    · intro hj1
      by_contra hj2
      obtain ⟨w, hwG, hwpos, hwoff⟩ := hex_diag j (h1J hj1)
      have hwS2 : toR w ∈ sliceG G S2 :=
        ⟨hwG.2, fun i hi => by simp [toR, hwoff i (h2J hi) (fun he => hj2 (he ▸ hi))]⟩
      rw [← hEq] at hwS2
      have := hwS2.2 j hj1
      simp only [toR, 𝓢               ] at this; omega
    · intro hj2
      by_contra hj1
      obtain ⟨w, hwG, hwpos, hwoff⟩ := hex_diag j (h2J hj2)
      have hwS1 : toR w ∈ sliceG G S1 :=
        ⟨hwG.2, fun i hi => by simp [toR, hwoff i (h1J hi) (fun he => hj1 (he ▸ hi))]⟩
      rw [hEq] at hwS1
      have := hwS1.2 j hj2
      simp only [toR, 𝓢               ] at this; omega
  -- Part 3: Exact dimensions via the sandwich inequality!
  -- Step 3a: dim(U_G) ≤ dim(U_min) + |Jstar d G|
  let Umin : Submodule ℝ (Fin d → ℝ) := vectorSpan ℝ (sliceG G (Jstar d G))
  let UG : Submodule ℝ (Fin d → ℝ) := vectorSpan ℝ G
  let zVec : Jstar d G → (Fin d → ℝ) := fun j =>
    if j.1 ∈ Ared d G then
      Pi.single j.1 (1 : ℝ) - toR (qC j.1)
    else if isHigh d j.1 then
      let a := partner d j.1
      if a ∈ Ared d G then
        (Pi.single j.1 (1 : ℝ) + toR (qC a)) - toR p0
      else
        toR (wGen d a) - toR p0
    else
      toR (wGen d j.1) - toR p0
  let M : Submodule ℝ (Fin d → ℝ) := Umin ⊔ Submodule.span ℝ (𝓙         zVec)
  have hM_vj0 : ∀ v ∈ Vface G, (∀ j ∈ J0 d G, v j = 0) → toR v - toR p0 ∈ M := by
    intro v hvG hvJ0
    have h1 : toR v - toR (red v) ∈ Submodule.span ℝ (𝓙         zVec) := by
      rw [hred_sub_eq v]
      refine Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ ?_
      refine Submodule.subset_span ⟨⟨a, 𝓠                      _ ha⟩, ?_⟩
      dsimp [zVec]; rw [if_pos ha]
    have h2 : toR (red v) - toR p0 ∈ Umin :=
      vsub_mem_vectorSpan ℝ (hred_mem v hvG hvJ0).2 hp0_mem.2
    have heq : toR v - toR p0 = (toR (red v) - toR p0) + (toR v - toR (red v)) := by abel
    rw [heq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left h2) (Submodule.mem_sup_right h1)
  have hM_W : ∀ i ∈ Widx d, toR (wGen d i) - toR p0 ∈ M := by
    intro i hiW
    by_cases hi_low : isLow d i
    · by_cases hi_c1 : hasLowOnly d G i
      · set b := partner d i
        have hb_hi : isHigh d b := partner_high_of_low hi_low
        have hb_J0 : b ∈ J0 d G := by
          simp only [J0, 𝒜                , 𝒞              , true_and]
          exact Or.inr (Or.inr ⟨hb_hi, by rwa [partner_partner i (by simp only [isLow, isHigh, isMid, partner_val] at *; omega)]⟩)
        have hb_Jstar : b ∈ Jstar d G := 𝒾                     _ hb_J0
        have hb_notA : b ∉ Ared d G := fun h => by
          have := (𝒜.mp                 h).2.1.1; simp only [isLow, isHigh, isMid, partner_val] at *; omega
        have hpp : partner d b = i := partner_partner i (by simp only [isLow, isHigh, isMid, partner_val] at *; omega)
        by_cases hiA : i ∈ Ared d G
        · have hz1 : Pi.single i (1 : ℝ) - toR (qC i) ∈ M :=
            Submodule.mem_sup_right (Submodule.subset_span ⟨⟨i, 𝓠                      _ hiA⟩, by dsimp [zVec]; rw [if_pos hiA]⟩)
          have hz2 : (Pi.single b (1 : ℝ) + toR (qC i)) - toR p0 ∈ M :=
            Submodule.mem_sup_right (Submodule.subset_span ⟨⟨b, hb_Jstar⟩, by
              dsimp [zVec]; rw [if_neg hb_notA, if_pos hb_hi, hpp, if_pos hiA]⟩)
          have heq : toR (wGen d i) - toR p0 =
              (Pi.single i (1 : ℝ) - toR (qC i)) + ((Pi.single b (1 : ℝ) + toR (qC i)) - toR p0) := by
            unfold wGen; rw [if_pos hi_low, toR_add, toR_single, toR_single, 𝒯           ]
            change (Pi.single i (1 : ℝ) + Pi.single b (1 : ℝ)) - toR p0 = _
            abel
          rw [heq]; exact Submodule.add_mem _ hz1 hz2
        · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨b, hb_Jstar⟩, by
            dsimp [zVec]; rw [if_neg hb_notA, if_pos hb_hi, hpp, if_neg hiA]⟩)
      · have hi_Jstar : i ∈ Jstar d G := 𝒾                     _ (by simp [J0, hi_low, hi_c1])
        have hi_notA : i ∉ Ared d G := fun h => hi_c1 (𝒜.mp                 h).2.1
        have hi_notHi : ¬ isHigh d i := by simp only [isLow, isHigh, isMid, partner_val] at *; omega
        exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨i, hi_Jstar⟩, by
          dsimp [zVec]; rw [if_neg hi_notA, if_neg hi_notHi]⟩)
    · have hi_notHi : ¬ isHigh d i := mem_Widx_iff.mp hiW
      have hi_Jstar : i ∈ Jstar d G := 𝒾                     _ (by simp [J0, hi_low, hi_notHi])
      have hi_notA : i ∉ Ared d G := fun h => hi_low (𝒜.mp                 h).2.1.1
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨i, hi_Jstar⟩, by
        dsimp [zVec]; rw [if_neg hi_notA, if_neg hi_notHi]⟩)
  have hUG_le_M : UG ≤ M := by
    change vectorSpan ℝ G ≤ M
    rw [vectorSpan_exposed_eq_Vface hG.1 (wface_nonempty hd hG), vectorSpan_def, Submodule.span_le]
    have hM_v : ∀ v ∈ Vface G, toR v - toR p0 ∈ M := by
      intro v hvG
      rcases hrep_v v hvG with hvW | hvJ0 | ⟨r, hr, v2, hv2G, hv2J0, heq⟩ | ⟨a, ha, hc1, ut, hutG, hutJ0, heq⟩
      · rcases hvW with ⟨i, hiW, rfl⟩; exact hM_W i (𝒷.mp              hiW)
      · exact hM_vj0 v hvG hvJ0
      · have h1 := hM_W r (mem_Widx_iff.mpr (by simp only [isLow, isHigh, isMid, partner_val] at *; omega))
        have h2 := hM_vj0 v2 hv2G hv2J0
        have hcomb : toR v - toR p0 = ((1 : ℝ) / 2) • ((toR (wGen d r) - toR p0) + (toR v2 - toR p0)) := by
          ext k; have hk := congr_fun heq k
          simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at hk ⊢
          linarith
        rw [hcomb]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ h1 h2)
      · have h1 := hM_W a (mem_Widx_iff.mpr (by simp only [isLow, isHigh, isMid, partner_val] at *; omega))
        have h2 := hM_vj0 ut hutG hutJ0
        have h3 := hM_vj0 (uC a) (huC_G a hc1) (huC_J0 a hc1)
        have hcomb : toR v - toR p0 =
            (toR (wGen d a) - toR p0) + (toR ut - toR p0) - (toR (uC a) - toR p0) := by
          ext k; have hk := congr_fun heq k
          simp only [Pi.add_apply, Pi.sub_apply] at hk ⊢; linarith
        rw [hcomb]; exact Submodule.sub_mem _ (Submodule.add_mem _ h1 h2) h3
    rintro _ ⟨_, ⟨v1, hv1, rfl⟩, _, ⟨v2, hv2, rfl⟩, rfl⟩
    change toR v1 - toR v2 ∈ M
    have heq : toR v1 - toR v2 = (toR v1 - toR p0) - (toR v2 - toR p0) := by abel
    rw [heq]; exact Submodule.sub_mem _ (hM_v v1 hv1) (hM_v v2 hv2)
  have hdim_G_le : Module.finrank ℝ UG ≤ Module.finrank ℝ Umin + (Jstar d G).card := by
    have hsup_le : Module.finrank ℝ M ≤
        Module.finrank ℝ Umin + Module.finrank ℝ (Submodule.span ℝ (𝓙         zVec)) :=
      le_trans (Nat.le_add_right _ _)
        (le_of_eq (Submodule.finrank_sup_add_finrank_inf_eq Umin (Submodule.span ℝ (𝓙         zVec))))
    calc Module.finrank ℝ UG
        ≤ Module.finrank ℝ M := Submodule.finrank_mono hUG_le_M
      _ ≤ Module.finrank ℝ Umin + Module.finrank ℝ (Submodule.span ℝ (𝓙         zVec)) := hsup_le
      _ ≤ Module.finrank ℝ Umin + 𝔗            (Jstar d G) :=
          Nat.add_le_add_left (finrank_range_le_card zVec) _
      _ = Module.finrank ℝ Umin + (Jstar d G).card := by rw [𝓓               ]
  -- Step 3b: Sandwich inequalities for every S ⊆ Jstar d G!
  have hpart3 : ∀ S ⊆ Jstar d G,
      Module.finrank ℝ (vectorSpan ℝ (sliceG G S)) + S.card =
        Module.finrank ℝ (vectorSpan ℝ G) := by
    intro S hSJ
    let US : Submodule ℝ (Fin d → ℝ) := vectorSpan ℝ (sliceG G S)
    -- Lower bound: π_{Jstar \ S} : US →ₗ (Jstar \ S → ℝ) is surjective and Umin ≤ ker
    let T := Jstar d G \ S
    let πT : US →ₗ[ℝ] (T → ℝ) :=
      { toFun := fun v j => v.1 j.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hπT_surj : 𝓨                   πT := by
      intro y
      have hbasis : ∀ j : T, ∃ v : US, πT v = Pi.single j (1 : ℝ) := by
        intro ⟨j, hjT⟩
        have hjJ : j ∈ Jstar d G := (𝓂.mp                hjT).1
        have hjnotS : j ∉ S := (𝓂.mp                hjT).2
        obtain ⟨w, hwG, hwpos, hwoff⟩ := hex_diag j hjJ
        have hwS : toR w ∈ sliceG G S :=
          ⟨hwG.2, fun i hi => by simp [toR, hwoff i (hSJ hi) (fun he => hjnotS (he ▸ hi))]⟩
        have hp0S : toR p0 ∈ sliceG G S := ⟨hp0_G.2, fun i hi => by simp [toR, hp0_zero i (hSJ hi)]⟩
        have hv_mem : toR w - toR p0 ∈ US := vsub_mem_vectorSpan ℝ hwS hp0S
        have hposR : (0 : ℝ) < (w j : ℝ) := by exact_mod_cast hwpos
        refine ⟨((w j : ℝ)⁻¹) • ⟨toR w - toR p0, hv_mem⟩, ?_⟩
        ext ⟨i, hiT⟩
        simp only [πT, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul_of_tower,
          Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply]
        by_cases hij : i = j
        · subst hij
          simp only [toR, hp0_zero i hjJ, 𝒽            , sub_zero, inv_mul_cancel₀ (ne_of_gt hposR), ↓reduceIte]
        · have hne_sub : (⟨i, hiT⟩ : T) ≠ ⟨j, hjT⟩ := fun h => hij (congr_arg Subtype.val h)
          simp only [toR, hwoff i (𝓂.mp                hiT).1 hij, hp0_zero i (𝓂.mp                hiT).1,
            𝒽            , sub_self, mul_zero, hne_sub, ↓reduceIte]
      choose bs hbs using hbasis
      refine ⟨∑ j : T, y j • bs j, ?_⟩
      rw [map_sum]
      ext k
      simp only [𝒪               , map_smul, Pi.smul_apply, smul_eq_mul, hbs, Pi.single_apply,
        mul_ite, mul_one, mul_zero, 𝓚                , 𝒞              , ↓reduceIte]
    have hUmin_le_ker : Umin.comap US.subtype ≤ LinearMap.ker πT := by
      intro ⟨v, hvS⟩ hvUmin
      rw [LinearMap.mem_ker]; ext ⟨j, hjT⟩
      have hjJ : j ∈ Jstar d G := (𝓂.mp                hjT).1
      have hcoord0 : ∀ x ∈ Umin, x j = 0 := by
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨a, ha, b, hb, rfl⟩
          change a j - b j = 0; rw [ha.2 j hjJ, hb.2 j hjJ, sub_self]
        · rfl
        · intro a b _ _ ha hb; simp [ha, hb]
        · intro c a _ ha; simp [ha]
      exact hcoord0 v hvUmin
    have hUmin_le_US : Umin ≤ US := vectorSpan_mono ℝ (fun x hx => ⟨hx.1, fun j hj => hx.2 j (hSJ hj)⟩)
    have hdim_Umin_eq : Module.finrank ℝ (Umin.comap US.subtype) = Module.finrank ℝ Umin := by
      have hmap : Submodule.map US.subtype (Umin.comap US.subtype) = Umin :=
        Submodule.map_comap_eq_of_le (by simpa using hUmin_le_US)
      have hrng : LinearMap.range (US.subtype.comp (Umin.comap US.subtype).subtype) = Umin := by
        rw [LinearMap.range_comp, Submodule.range_subtype, hmap]
      conv_rhs => rw [← hrng]
      exact (LinearEquiv.ofInjective (US.subtype.comp (Umin.comap US.subtype).subtype)
        (US.subtype_injective.comp (Umin.comap US.subtype).subtype_injective)).finrank_eq
    have hrnT := LinearMap.finrank_range_add_finrank_ker πT
    rw [LinearMap.range_eq_top.mpr hπT_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
      𝓓               ] at hrnT
    have hlow_bound : Module.finrank ℝ Umin + T.card ≤ Module.finrank ℝ US := by
      have h1 := Submodule.finrank_mono hUmin_le_ker
      rw [hdim_Umin_eq] at h1
      omega
    -- Upper bound: π_S : UG →ₗ (S → ℝ) is surjective and US ≤ ker
    let πS : UG →ₗ[ℝ] (S → ℝ) :=
      { toFun := fun v j => v.1 j.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hπS_surj : 𝓨                   πS := by
      intro y
      have hbasis : ∀ j : S, ∃ v : UG, πS v = Pi.single j (1 : ℝ) := by
        intro ⟨j, hjS⟩
        obtain ⟨w, hwG, hwpos, hwoff⟩ := hex_diag j (hSJ hjS)
        have hv_mem : toR w - toR p0 ∈ UG := vsub_mem_vectorSpan ℝ hwG.2 hp0_G.2
        have hposR : (0 : ℝ) < (w j : ℝ) := by exact_mod_cast hwpos
        refine ⟨((w j : ℝ)⁻¹) • ⟨toR w - toR p0, hv_mem⟩, ?_⟩
        ext ⟨i, hiS⟩
        simp only [πS, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul_of_tower,
          Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply]
        by_cases hij : i = j
        · subst hij
          simp only [toR, hp0_zero i (hSJ hiS), 𝒽            , sub_zero, inv_mul_cancel₀ (ne_of_gt hposR), ↓reduceIte]
        · have hne_sub : (⟨i, hiS⟩ : S) ≠ ⟨j, hjS⟩ := fun h => hij (congr_arg Subtype.val h)
          simp only [toR, hwoff i (hSJ hiS) hij, hp0_zero i (hSJ hiS),
            𝒽            , sub_self, mul_zero, hne_sub, ↓reduceIte]
      choose bs hbs using hbasis
      refine ⟨∑ j : S, y j • bs j, ?_⟩
      rw [map_sum]; ext k
      simp only [𝒪               , map_smul, Pi.smul_apply, smul_eq_mul, hbs, Pi.single_apply,
        mul_ite, mul_one, mul_zero, 𝓚                , 𝒞              , ↓reduceIte]
    have hUS_le_ker : US.comap UG.subtype ≤ LinearMap.ker πS := by
      intro ⟨v, _⟩ hvUS
      rw [LinearMap.mem_ker]; ext ⟨j, hjS⟩
      have hcoord0 : ∀ x ∈ US, x j = 0 := by
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨a, ha, b, hb, rfl⟩
          change a j - b j = 0; rw [ha.2 j hjS, hb.2 j hjS, sub_self]
        · rfl
        · intro a b _ _ ha hb; simp [ha, hb]
        · intro c a _ ha; simp [ha]
      exact hcoord0 v hvUS
    have hUS_le_UG : US ≤ UG := vectorSpan_mono ℝ (fun _ hx => hx.1)
    have hdim_US_eq : Module.finrank ℝ (US.comap UG.subtype) = Module.finrank ℝ US := by
      have hmap : Submodule.map UG.subtype (US.comap UG.subtype) = US :=
        Submodule.map_comap_eq_of_le (by simpa using hUS_le_UG)
      have hrng : LinearMap.range (UG.subtype.comp (US.comap UG.subtype).subtype) = US := by
        rw [LinearMap.range_comp, Submodule.range_subtype, hmap]
      conv_rhs => rw [← hrng]
      exact (LinearEquiv.ofInjective (UG.subtype.comp (US.comap UG.subtype).subtype)
        (UG.subtype_injective.comp (US.comap UG.subtype).subtype_injective)).finrank_eq
    have hrnS := LinearMap.finrank_range_add_finrank_ker πS
    rw [LinearMap.range_eq_top.mpr hπS_surj, finrank_top, Module.finrank_fintype_fun_eq_card,
      𝓓               ] at hrnS
    have hup_bound : Module.finrank ℝ US + S.card ≤ Module.finrank ℝ UG := by
      have h1 := Submodule.finrank_mono hUS_le_ker
      rw [hdim_US_eq] at h1
      omega
    have hcard_T : T.card = (Jstar d G).card - S.card := by
      dsimp [T]; rw [𝔁                , 𝓺.mpr                    hSJ]
    have hS_le_J : S.card ≤ (Jstar d G).card := 𝓖                   hSJ
    change Module.finrank ℝ US + S.card = Module.finrank ℝ UG
    omega
  exact ⟨hpart1, hpart2, hpart3⟩

private lemma bucket2_sum_G {d : ℕ} (hd : 2 ≤ d) {G : Set (Fin d → ℝ)}
    (hG : IsWFace d G) (hGne : G ≠ FW d) :
    ∑ F ∈ (Kexp_finite d).toFinset.filter (fun F => (0 : Fin d → ℝ) ∉ F ∧ minWFace d F = G),
      (X - 1 : ℤ[X]) ^ (d - 1 - Module.finrank ℝ (vectorSpan ℝ F)) =
    (X - 1 : ℤ[X]) ^ (d - 1 - Module.finrank ℝ (vectorSpan ℝ G)) *
      (X : ℤ[X]) ^ (Jstar d G).card := by
  obtain ⟨hpart1, hpart2, hpart3⟩ := bucket2_G_core hd hG hGne
  have hbij : ∑ F ∈ (Kexp_finite d).toFinset.filter (fun F => (0 : Fin d → ℝ) ∉ F ∧ minWFace d F = G),
      (X - 1 : ℤ[X]) ^ (d - 1 - Module.finrank ℝ (vectorSpan ℝ F)) =
      ∑ S ∈ (Jstar d G).powerset,
        (X - 1 : ℤ[X]) ^ ((d - 1 - Module.finrank ℝ (vectorSpan ℝ G)) + S.card) := by
    symm
    refine 𝓣               (sliceG G) ?_ ?_ ?_ ?_
    · intro S hS
      have hSJ := 𝒱.mp                   hS
      obtain ⟨hK, h0, hmin⟩ := hpart1 S hSJ
      exact 𝒜.mpr                 ⟨(Kexp_finite d).mem_toFinset.mpr hK, h0, hmin⟩
    · exact hpart2
    · intro F hF
      rw [𝒷             , 𝒜                , 𝓀                      ] at hF
      obtain ⟨S, hSJ, hFeq⟩ := mem_SG_eq_slice_Jstar hd hG hF.1 hF.2.1 hF.2.2
      exact ⟨S, 𝒱.mpr                   hSJ, hFeq.symm⟩
    · intro S hS
      have hSJ := 𝒱.mp                   hS
      have hdim_eq := hpart3 S hSJ
      have hdimG_lt : Module.finrank ℝ (vectorSpan ℝ G) < d :=
        finrank_lt_of_ne_K hG.1 (wface_nonempty hd hG) hG.2.2
      congr 1; omega
  rw [hbij, powerset_poly_identity]

/-! ### Section 7: Final assembly for all n ≥ 1 -/

private lemma coeff_mul_X_pow_zero {p : ℤ[X]} {r j : ℕ} (hj : j < r) :
    (p * (X : ℤ[X]) ^ r).coeff j = 0 := by
  rw [𝔒                          , if_neg (not_le_of_gt hj)]

private lemma hPoly_ge_three_coeff {d : ℕ} (hd : 2 ≤ d) :
    ∀ j : ℕ, j ≤ (d + 1) / 2 → (hPoly (d + 1)).coeff j = 1 := by
  rw [hPoly_eq_sum_Kexp d]
  set E := (Kexp_finite d).toFinset
  set B0 := E.filter (fun F => (0 : Fin d → ℝ) ∈ F)
  set Bnz := E.filter (fun F => (0 : Fin d → ℝ) ∉ F)
  set B1 := E.filter (fun F => (0 : Fin d → ℝ) ∉ F ∧ minWFace d F = FW d)
  set Wgt := E.filter (fun G => IsWFace d G ∧ G ≠ FW d)
  have hsplit1 : E = B0 ∪ Bnz := by
    ext F; simp only [B0, Bnz, 𝒿               , 𝒜                ]; tauto
  have hdisj1 : Disjoint B0 Bnz := by
    rw [𝓆                   ]; intro F h1 h2
    exact (𝒜.mp                 h2).2 (𝒜.mp                 h1).2
  have hBnz_eq : Bnz = B1 ∪ Wgt.biUnion (fun G => E.filter (fun F => (0 : Fin d → ℝ) ∉ F ∧ minWFace d F = G)) := by
    ext F
    simp only [Bnz, B1, Wgt, 𝒿               , 𝓩                 , 𝒜                ]
    constructor
    · rintro ⟨hFE, h0⟩
      have hFK : F ∈ Kexp d := (Kexp_finite d).mem_toFinset.mp hFE
      by_cases hFW : minWFace d F = FW d
      · exact Or.inl ⟨hFE, h0, hFW⟩
      · right
        have hminW := (minWFace_props hd hFK.1 hFK.2.1 h0).1
        exact ⟨minWFace d F, ⟨(Kexp_finite d).mem_toFinset.mpr (wface_sub_Kexp hd hminW), hminW, hFW⟩, hFE, h0, rfl⟩
    · rintro (⟨hFE, h0, _⟩ | ⟨G, _, hFE, h0, _⟩) <;> exact ⟨hFE, h0⟩
  have hdisj2 : Disjoint B1 (Wgt.biUnion (fun G => E.filter (fun F => (0 : Fin d → ℝ) ∉ F ∧ minWFace d F = G))) := by
    rw [𝓆                   ]; intro F h1 h2
    have hFW := (𝒜.mp                 h1).2.2
    rcases 𝓩.mp                  h2 with ⟨G, hGW, hFG⟩
    have hGne := (𝒜.mp                 hGW).2.2
    have hFGeq := (𝒜.mp                 hFG).2.2
    exact hGne (hFGeq.symm.trans hFW)
  have hpw_disj : Set.PairwiseDisjoint (Wgt : Set (Set (Fin d → ℝ)))
      (fun G => E.filter (fun F => (0 : Fin d → ℝ) ∉ F ∧ minWFace d F = G)) := by
    intro G1 _ G2 _ hne
    rw [𝔂             , 𝓆                   ]
    intro F h1 h2
    exact hne ((𝒜.mp                 h1).2.2.symm.trans (𝒜.mp                 h2).2.2)
  have hdecomp : (X - 1 : ℤ[X]) ^ d + ∑ F ∈ E, (X - 1 : ℤ[X]) ^ (d - 1 - Module.finrank ℝ (vectorSpan ℝ F)) =
      (∑ F ∈ B0, (X - 1 : ℤ[X]) ^ (d - 1 - Module.finrank ℝ (vectorSpan ℝ F))) +
      ((X - 1 : ℤ[X]) ^ d + ∑ F ∈ B1, (X - 1 : ℤ[X]) ^ (d - 1 - Module.finrank ℝ (vectorSpan ℝ F))) +
      ∑ G ∈ Wgt, ∑ F ∈ E.filter (fun F => (0 : Fin d → ℝ) ∉ F ∧ minWFace d F = G),
        (X - 1 : ℤ[X]) ^ (d - 1 - Module.finrank ℝ (vectorSpan ℝ F)) := by
    conv_lhs => rw [hsplit1, 𝔃                hdisj1, hBnz_eq, 𝔃                hdisj2, 𝓾                  hpw_disj]
    ring
  rw [hdecomp, bucket0_sum d, bucket1_sum hd]
  intro j hj
  have hj_lt_m : j < (d + 1) / 2 + 1 := by omega
  have hj_lt_d : j < d := by omega
  have hB0_coeff : (∑ k ∈ 𝓎            d, (X : ℤ[X]) ^ k).coeff j = 1 := by
    rw [𝓭                         , 𝓁                    j]
    · simp
    · intro k _ hkj; simp [𝔓                     , Ne.symm hkj]
    · intro h; exact absurd (𝓛.mpr                hj_lt_d) h
  have hB1_coeff : ((X - 1 : ℤ[X]) ^ (d - ((d + 1) / 2 + 1)) * (X : ℤ[X]) ^ ((d + 1) / 2 + 1)).coeff j = 0 :=
    coeff_mul_X_pow_zero hj_lt_m
  have hB2_coeff : ∑ G ∈ Wgt,
      (∑ F ∈ E.filter (fun F => (0 : Fin d → ℝ) ∉ F ∧ minWFace d F = G),
        (X - 1 : ℤ[X]) ^ (d - 1 - Module.finrank ℝ (vectorSpan ℝ F))).coeff j = 0 := by
    refine 𝒲                  fun G hG => ?_
    obtain ⟨hGW, hGne⟩ := (𝒜.mp                 hG).2
    rw [bucket2_sum_G hd hGW hGne]
    exact coeff_mul_X_pow_zero (lt_of_lt_of_le hj_lt_m (card_Jstar_ge hd G))
  rw [𝓵                   , 𝓵                   , hB0_coeff, hB1_coeff,
    𝓭                         , hB2_coeff]
  ring

theorem main_proof :
    ∀ n : ℕ, 1 ≤ n → ∀ j : ℕ, j ≤ n / 2 → (hPoly n).coeff j = 1 := by
  intro n hn
  by_cases h1 : n = 1
  · subst h1; exact hPoly_one_coeff
  · by_cases h2 : n = 2
    · subst h2; exact hPoly_two_coeff
    · have hge3 : 3 ≤ n := by omega
      obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
      exact hPoly_ge_three_coeff (by omega)

end MO488540Proof

theorem OMA.solution : type_of% @OMA.S_mo_488540.main :=
  MO488540Proof.main_proof
