import OMAStatements.S_mo_451832
open Complex renaming arg → 𝒬,norm_mul_exp_arg_mul_I → 𝓂,exp → 𝓐,ofReal_re → 𝓙,ofReal_im → 𝓚,mul_re → 𝓩,mul_im → 𝓪,ofReal_sin → 𝓯,ofReal_cos → 𝓰,norm_mul_cos_add_sin_mul_I → 𝓱,conj_re → 𝓷,conj_im → 𝓸,normSq → 𝓽,I_re → 𝓿,I_im → 𝔀,neg_pi_lt_arg → 𝔁,arg_exp_mul_I → 𝔂,arg_real_mul → 𝔄,ofReal_one → 𝔎,arg_le_pi → 𝔐,inv_def → 𝔔,exp_add → 𝔖,add_re → 𝔚,add_im → 𝔛,re → 𝔥,im → 𝔦,sq_norm → 𝔱,normSq_pos → 𝔲,normSq_eq_norm_sq → 𝔳,normSq_apply → 𝔴,ext → 𝔵,exp_two_pi_mul_I → 𝔶,exp_sub → 𝔷,abs_arg_lt_pi_div_two_iff → 𝔸
open ENNReal renaming ofReal → 𝒶,ofReal_lt_ofReal_iff → 𝓅,ofReal_sum_of_nonneg → 𝓹,ofReal_one → 𝔊,ofReal_mul → 𝔍,mul_right_inj → 𝔰
open Finset renaming mem_univ → 𝒦,univ → 𝒩,mem_filter → 𝒪,sum_congr → 𝒲,sum_add_distrib → 𝒴,centerMass_eq_of_sum_1 → 𝒵,sum_sub_distrib → 𝒷,sum_filter_add_sum_filter_not → 𝒻,card_univ → 𝓇,mem_insert → 𝓌,sum_const → 𝓏,mem_singleton → 𝓒,lt_inf'_iff → 𝓗,sum_insert → 𝓠,mem_union → 𝓥,sum_neg_distrib → 𝓦,sum_pos' → 𝓧,mul_sum → 𝓫,mem_coe → 𝓬,inf'_le → 𝓭,sum_nonneg → 𝓴,sum_lt_sum → 𝓵,sum_smul → 𝓺,smul_sum → 𝓻,add_sum_erase → 𝔉,sum_subset → 𝔑,sum_union → 𝔒,sum_empty → 𝔓,sum_pair → 𝔘,sum_nbij → 𝔙,sum_pos → 𝔟,sum_singleton → 𝔹,sum_neg → 𝔾,sum_mul → 𝕀,sum_le_sum_of_subset_of_nonneg → 𝕁,sum_le_sum → 𝕂,sum_eq_zero → 𝕃,sum_div → 𝕄,ne_of_mem_erase → 𝕆,mem_erase → 𝕊,induction_on → 𝕌,filter_subset → 𝕍,exists_min_image → 𝕎,exists_mem_notMem_of_card_lt_card → 𝕏,exists_max_image → 𝕐,disjoint_left → 𝕒,centerMass → 𝕓,card_le_two → 𝕔,card_erase_of_mem → 𝕕
open Fintype renaming card_fin → 𝓆
open Function renaming iterate_succ_apply' → 𝒱,comp_apply → 𝓈,iterate_zero → 𝔭,iterate_one → 𝔮,Injective → 𝔯
open Matrix renaming det_fin_two → 𝔏
open MeasureTheory renaming hausdorffMeasure_segment → 𝓢,volume_preserving_finTwoArrow → 𝔫,measure_preimage_add → 𝔬
open Nat renaming mod_eq_of_lt → 𝒢,add_mod_right → 𝒯,add_mod → 𝒸,mod_self → 𝓀,mod_mod → 𝓓,cast_ne_zero → 𝓼,mod_lt → 𝔗,ofNat_le_cast → 𝔞,succ_ne_zero → 𝔤,sub_zero → 𝔩,cast_pos → 𝔪
open Real renaming sin → 𝒜,cos → 𝒞,sin_pos_of_pos_of_lt_pi → 𝒥,sin_nonneg_of_nonneg_of_le_pi → 𝒰,pi_pos → 𝒹,sin_sq_add_cos_sq → 𝒽,strictAntiOn_cos → 𝒾,sin_two_pi_sub → 𝓃,norm_eq_abs → 𝓉,cos_zero → 𝓋,sin_neg → 𝓍,sin_add_two_pi → 𝓔,dist_eq → 𝓖,sin_zero → 𝓣,cos_neg → 𝓨,cos_add_two_pi → 𝓲,sin_add → 𝓶,sqrt → 𝔃,sin_sub → 𝔅,cos_add → 𝔇,cos_sq_add_sin_sq → 𝔈,sin_pi_sub → 𝔢,cos_pi_sub → 𝔣,cos_sub → 𝔧,volume_Icc → 𝕖,sq_sqrt → 𝕗,sin_pi → 𝕘,sin_le → 𝕙,cos_two_pi_sub → 𝕚,cos_pi_div_three → 𝕛
open Set renaming mem_iInter → 𝒳,mem_insert_of_mem → 𝒿,mem_ofPred_eq → 𝓁,mem_insert → 𝓎,range → 𝓘,mem_range_self → 𝓛,mem_insert_iff → 𝓜,mem_singleton_iff → 𝓮,mem_image → 𝓳,mem_iUnion → 𝓾,disjoint_left → 𝔜,mem_preimage → 𝔡,Pairwise → 𝔨
open Set.Subset renaming antisymm → 𝓑


open MeasureTheory Set Finset
open scoped BigOperators RealInnerProductSpace ENNReal

namespace OMA_mo_451832

open OMA.S_mo_451832

/-! ### Section 1: Cyclic indices and the pure algebraic theory of 2D convex m-gons -/

private def cnext {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.1 + 1) % m, 𝔗          _ hm⟩

private def cprev {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.1 + m - 1) % m, 𝔗          _ hm⟩

private lemma cnext_cprev {m : ℕ} (hm : 0 < m) (i : Fin m) :
    cnext hm (cprev hm i) = i := by
  ext
  simp only [cnext, cprev]
  by_cases hi : i.1 = 0
  · rw [hi]
    have h1 : (0 + m - 1) % m = m - 1 := by rw [zero_add, 𝒢                (by omega)]
    rw [h1]
    have h2 : m - 1 + 1 = m := by omega
    rw [h2, 𝓀           ]
  · have h1 : (i.1 + m - 1) % m = i.1 - 1 := by
      have : i.1 + m - 1 = (i.1 - 1) + m := by omega
      rw [this, 𝒯                , 𝒢                (by omega)]
    rw [h1]
    have h2 : i.1 - 1 + 1 = i.1 := by omega
    rw [h2, 𝒢                i.2]

private lemma cprev_cnext {m : ℕ} (hm : 0 < m) (i : Fin m) :
    cprev hm (cnext hm i) = i := by
  ext
  simp only [cnext, cprev]
  by_cases hi : i.1 + 1 = m
  · rw [hi, 𝓀           ]
    have h1 : (0 + m - 1) % m = m - 1 := by rw [zero_add, 𝒢                (by omega)]
    rw [h1]; omega
  · have hlt : i.1 + 1 < m := by omega
    rw [𝒢                hlt]
    have h1 : i.1 + 1 + m - 1 = i.1 + m := by omega
    rw [h1, 𝒯                , 𝒢                i.2]

private def cnextEquiv {m : ℕ} (hm : 0 < m) : Fin m ≃ Fin m where
  toFun := cnext hm
  invFun := cprev hm
  left_inv := cprev_cnext hm
  right_inv := cnext_cprev hm

private lemma sum_cnext {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) :
    ∑ i : Fin m, f (cnext hm i) = ∑ i : Fin m, f i :=
  Equiv.sum_comp (cnextEquiv hm) f

private lemma sum_cprev {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) :
    ∑ i : Fin m, f (cprev hm i) = ∑ i : Fin m, f i :=
  Equiv.sum_comp (cnextEquiv hm).symm f

private lemma cnext_ne {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    cnext (by omega) i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cnext] at hv
  by_cases hi : i.1 + 1 = m
  · rw [hi, 𝓀           ] at hv; omega
  · rw [𝒢                (by omega)] at hv; omega

private lemma cprev_ne {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    cprev (by omega) i ≠ i := by
  intro h
  have := congrArg (cnext (by omega)) h
  rw [cnext_cprev] at this
  exact cnext_ne hm i this.symm

private lemma cnext_ne_cprev {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    cnext (by omega) i ≠ cprev (by omega) i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [cnext, cprev] at hv
  by_cases h0 : i.1 = 0
  · rw [h0] at hv
    rw [𝒢                (by omega), 𝒢                (by omega)] at hv
    omega
  · by_cases h1 : i.1 + 1 = m
    · rw [h1, 𝓀           ] at hv
      have : (i.1 + m - 1) % m = i.1 - 1 := by
        have : i.1 + m - 1 = (i.1 - 1) + m := by omega
        rw [this, 𝒯                , 𝒢                (by omega)]
      rw [this] at hv; omega
    · rw [𝒢                (by omega)] at hv
      have : (i.1 + m - 1) % m = i.1 - 1 := by
        have : i.1 + m - 1 = (i.1 - 1) + m := by omega
        rw [this, 𝒯                , 𝒢                (by omega)]
      rw [this] at hv; omega

private def ValidAngles {m : ℕ} (α : Fin m → ℝ) : Prop :=
  (∀ i, 0 < α i ∧ α i < Real.pi) ∧ ∑ i, α i = 2 * Real.pi

private noncomputable def edgeLen {m : ℕ} (hm : 0 < m) (α u : Fin m → ℝ) (i : Fin m) : ℝ :=
  (u (cnext hm i) - u i * 𝒞        (α (cnext hm i))) / 𝒜        (α (cnext hm i)) +
    (u (cprev hm i) - u i * 𝒞        (α i)) / 𝒜        (α i)

private noncomputable def polyPerim {m : ℕ} (hm : 0 < m) (α u : Fin m → ℝ) : ℝ :=
  ∑ i, edgeLen hm α u i

private noncomputable def polyArea {m : ℕ} (hm : 0 < m) (α u : Fin m → ℝ) : ℝ :=
  (1 / 2) * ∑ i, u i * edgeLen hm α u i

private noncomputable def polyMixed {m : ℕ} (hm : 0 < m) (α u w : Fin m → ℝ) : ℝ :=
  (1 / 2) * ∑ i, u i * edgeLen hm α w i

private lemma edgeLen_add {m : ℕ} (hm : 0 < m) (α u w : Fin m → ℝ) (i : Fin m) :
    edgeLen hm α (fun j => u j + w j) i = edgeLen hm α u i + edgeLen hm α w i := by
  simp only [edgeLen]
  ring

private lemma edgeLen_smul {m : ℕ} (hm : 0 < m) (α u : Fin m → ℝ) (c : ℝ) (i : Fin m) :
    edgeLen hm α (fun j => c * u j) i = c * edgeLen hm α u i := by
  simp only [edgeLen]
  ring

private lemma polyPerim_add {m : ℕ} (hm : 0 < m) (α u w : Fin m → ℝ) :
    polyPerim hm α (fun j => u j + w j) = polyPerim hm α u + polyPerim hm α w := by
  simp only [polyPerim, edgeLen_add, 𝒴                     ]

private lemma polyPerim_smul {m : ℕ} (hm : 0 < m) (α u : Fin m → ℝ) (c : ℝ) :
    polyPerim hm α (fun j => c * u j) = c * polyPerim hm α u := by
  simp only [polyPerim, edgeLen_smul, ← 𝓫             ]

private lemma polyPerim_eq_weighted_sum {m : ℕ} (hm : 0 < m) (α u : Fin m → ℝ) :
    polyPerim hm α u =
      ∑ i, (((1 - 𝒞        (α i)) / 𝒜        (α i)) +
        ((1 - 𝒞        (α (cnext hm i))) / 𝒜        (α (cnext hm i)))) * u i := by
  unfold polyPerim edgeLen
  have hsplit : ∀ i : Fin m,
      (u (cnext hm i) - u i * 𝒞        (α (cnext hm i))) / 𝒜        (α (cnext hm i)) +
        (u (cprev hm i) - u i * 𝒞        (α i)) / 𝒜        (α i) =
      (u (cnext hm i) / 𝒜        (α (cnext hm i)) + u (cprev hm i) / 𝒜        (α i)) -
        (𝒞        (α (cnext hm i)) / 𝒜        (α (cnext hm i)) +
          𝒞        (α i) / 𝒜        (α i)) * u i := by
    intro i; ring
  simp_rw [hsplit, 𝒷                     , 𝒴                     ]
  have hs1 : ∑ i : Fin m, u (cnext hm i) / 𝒜        (α (cnext hm i)) =
      ∑ i : Fin m, u i / 𝒜        (α i) :=
    sum_cnext hm (fun j => u j / 𝒜        (α j))
  have hs2 : ∑ i : Fin m, u (cprev hm i) / 𝒜        (α i) =
      ∑ i : Fin m, u i / 𝒜        (α (cnext hm i)) := by
    have := sum_cprev hm (fun j => u j / 𝒜        (α (cnext hm j)))
    simpa only [cnext_cprev] using this
  rw [hs1, hs2, ← 𝒴                     , ← 𝒷                     ]
  refine 𝒲                rfl fun i _ => ?_
  ring

private lemma polyMixed_symm {m : ℕ} (hm : 0 < m) (α u w : Fin m → ℝ) :
    polyMixed hm α u w = polyMixed hm α w u := by
  unfold polyMixed edgeLen
  congr 1
  have h1 : ∀ i : Fin m,
      u i * ((w (cnext hm i) - w i * 𝒞        (α (cnext hm i))) / 𝒜        (α (cnext hm i)) +
        (w (cprev hm i) - w i * 𝒞        (α i)) / 𝒜        (α i)) =
      (u i * w (cnext hm i) / 𝒜        (α (cnext hm i)) +
        u i * w (cprev hm i) / 𝒜        (α i)) -
      u i * w i * (𝒞        (α (cnext hm i)) / 𝒜        (α (cnext hm i)) +
        𝒞        (α i) / 𝒜        (α i)) := by intro i; ring
  have h2 : ∀ i : Fin m,
      w i * ((u (cnext hm i) - u i * 𝒞        (α (cnext hm i))) / 𝒜        (α (cnext hm i)) +
        (u (cprev hm i) - u i * 𝒞        (α i)) / 𝒜        (α i)) =
      (w i * u (cnext hm i) / 𝒜        (α (cnext hm i)) +
        w i * u (cprev hm i) / 𝒜        (α i)) -
      u i * w i * (𝒞        (α (cnext hm i)) / 𝒜        (α (cnext hm i)) +
        𝒞        (α i) / 𝒜        (α i)) := by intro i; ring
  simp_rw [h1, h2, 𝒷                     , 𝒴                     ]
  have hshift1 : ∑ i : Fin m, u i * w (cprev hm i) / 𝒜        (α i) =
      ∑ i : Fin m, w i * u (cnext hm i) / 𝒜        (α (cnext hm i)) := by
    have := Equiv.sum_comp (cnextEquiv hm) (fun j => u j * w (cprev hm j) / 𝒜        (α j))
    rw [← this]
    refine 𝒲                rfl fun i _ => ?_
    simp only [cnextEquiv, Equiv.coe_fn_mk, cprev_cnext]
    ring
  have hshift2 : ∑ i : Fin m, w i * u (cprev hm i) / 𝒜        (α i) =
      ∑ i : Fin m, u i * w (cnext hm i) / 𝒜        (α (cnext hm i)) := by
    have := Equiv.sum_comp (cnextEquiv hm) (fun j => w j * u (cprev hm j) / 𝒜        (α j))
    rw [← this]
    refine 𝒲                rfl fun i _ => ?_
    simp only [cnextEquiv, Equiv.coe_fn_mk, cprev_cnext]
    ring
  rw [hshift1, hshift2]
  ring

private lemma polyArea_linear_comb {m : ℕ} (hm : 0 < m) (α u w : Fin m → ℝ) (a b : ℝ) :
    polyArea hm α (fun i => a * u i + b * w i) =
      a ^ 2 * polyArea hm α u + 2 * a * b * polyMixed hm α u w + b ^ 2 * polyArea hm α w := by
  have h1 : ∀ i, edgeLen hm α (fun j => a * u j + b * w j) i =
      a * edgeLen hm α u i + b * edgeLen hm α w i := by
    intro i
    rw [edgeLen_add, edgeLen_smul, edgeLen_smul]
  have hsym := polyMixed_symm hm α u w
  unfold polyArea polyMixed at *
  have hexp : ∀ i, (a * u i + b * w i) * edgeLen hm α (fun j => a * u j + b * w j) i =
      a ^ 2 * (u i * edgeLen hm α u i) + a * b * (u i * edgeLen hm α w i) +
        a * b * (w i * edgeLen hm α u i) + b ^ 2 * (w i * edgeLen hm α w i) := by
    intro i; rw [h1]; ring
  simp_rw [hexp, 𝒴                     , ← 𝓫             ]
  have hsym' : ∑ i : Fin m, w i * edgeLen hm α u i = ∑ i : Fin m, u i * edgeLen hm α w i := by
    linarith
  rw [hsym']
  ring

private lemma polyArea_cyclic_shift {m : ℕ} (hm : 0 < m) (α u : Fin m → ℝ) :
    polyArea hm (α ∘ cnext hm) (u ∘ cnext hm) = polyArea hm α u := by
  unfold polyArea edgeLen
  congr 1
  have hcomm : ∀ i : Fin m,
      (u ∘ cnext hm) i *
        (((u ∘ cnext hm) (cnext hm i) - (u ∘ cnext hm) i * 𝒞        ((α ∘ cnext hm) (cnext hm i))) /
            𝒜        ((α ∘ cnext hm) (cnext hm i)) +
          ((u ∘ cnext hm) (cprev hm i) - (u ∘ cnext hm) i * 𝒞        ((α ∘ cnext hm) i)) /
            𝒜        ((α ∘ cnext hm) i)) =
      (fun j => u j *
        ((u (cnext hm j) - u j * 𝒞        (α (cnext hm j))) / 𝒜        (α (cnext hm j)) +
          (u (cprev hm j) - u j * 𝒞        (α j)) / 𝒜        (α j))) (cnext hm i) := by
    intro i
    simp only [𝓈                  , cnext_cprev, cprev_cnext]
  simp_rw [hcomm]
  exact sum_cnext hm (fun j => u j *
    ((u (cnext hm j) - u j * 𝒞        (α (cnext hm j))) / 𝒜        (α (cnext hm j)) +
      (u (cprev hm j) - u j * 𝒞        (α j)) / 𝒜        (α j)))

private lemma polyMixed_cyclic_shift {m : ℕ} (hm : 0 < m) (α u w : Fin m → ℝ) :
    polyMixed hm (α ∘ cnext hm) (u ∘ cnext hm) (w ∘ cnext hm) = polyMixed hm α u w := by
  unfold polyMixed edgeLen
  congr 1
  have hcomm : ∀ i : Fin m,
      (u ∘ cnext hm) i *
        (((w ∘ cnext hm) (cnext hm i) - (w ∘ cnext hm) i * 𝒞        ((α ∘ cnext hm) (cnext hm i))) /
            𝒜        ((α ∘ cnext hm) (cnext hm i)) +
          ((w ∘ cnext hm) (cprev hm i) - (w ∘ cnext hm) i * 𝒞        ((α ∘ cnext hm) i)) /
            𝒜        ((α ∘ cnext hm) i)) =
      (fun j => u j *
        ((w (cnext hm j) - w j * 𝒞        (α (cnext hm j))) / 𝒜        (α (cnext hm j)) +
          (w (cprev hm j) - w j * 𝒞        (α j)) / 𝒜        (α j))) (cnext hm i) := by
    intro i
    simp only [𝓈                  , cnext_cprev, cprev_cnext]
  simp_rw [hcomm]
  exact sum_cnext hm (fun j => u j *
    ((w (cnext hm j) - w j * 𝒞        (α (cnext hm j))) / 𝒜        (α (cnext hm j)) +
      (w (cprev hm j) - w j * 𝒞        (α j)) / 𝒜        (α j)))

private lemma validAngles_cyclic_shift {m : ℕ} (hm : 0 < m) {α : Fin m → ℝ}
    (hα : ValidAngles α) : ValidAngles (α ∘ cnext hm) := by
  refine ⟨fun i => hα.1 (cnext hm i), ?_⟩
  exact (sum_cnext hm α).trans hα.2

private lemma polyArea_three {α u : Fin 3 → ℝ} (hα : ValidAngles α) :
    polyArea (by omega) α u =
      (u 0 * 𝒜        (α 2) + u 1 * 𝒜        (α 0) + u 2 * 𝒜        (α 1)) ^ 2 /
        (2 * 𝒜        (α 0) * 𝒜        (α 1) * 𝒜        (α 2)) := by
  have hs0 : 0 < 𝒜        (α 0) := 𝒥                            (hα.1 0).1 (hα.1 0).2
  have hs1 : 0 < 𝒜        (α 1) := 𝒥                            (hα.1 1).1 (hα.1 1).2
  have hs2 : 0 < 𝒜        (α 2) := 𝒥                            (hα.1 2).1 (hα.1 2).2
  have hsum : α 0 + α 1 + α 2 = 2 * Real.pi := by
    have := hα.2
    rw [Fin.sum_univ_three] at this
    exact this
  have h01 : 𝒜        (α 0 + α 1) = -𝒜        (α 2) := by
    have : α 0 + α 1 = 2 * Real.pi - α 2 := by linarith
    rw [this, 𝓃                  ]
  have h12 : 𝒜        (α 1 + α 2) = -𝒜        (α 0) := by
    have : α 1 + α 2 = 2 * Real.pi - α 0 := by linarith
    rw [this, 𝓃                  ]
  have h20 : 𝒜        (α 2 + α 0) = -𝒜        (α 1) := by
    have : α 2 + α 0 = 2 * Real.pi - α 1 := by linarith
    rw [this, 𝓃                  ]
  rw [𝓶           ] at h01 h12 h20
  unfold polyArea edgeLen
  rw [Fin.sum_univ_three]
  have hc : cnext (by omega : 0 < 3) 0 = 1 ∧ cprev (by omega : 0 < 3) 0 = 2 ∧
      cnext (by omega : 0 < 3) 1 = 2 ∧ cprev (by omega : 0 < 3) 1 = 0 ∧
      cnext (by omega : 0 < 3) 2 = 0 ∧ cprev (by omega : 0 < 3) 2 = 1 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2]
  field_simp [hs0.ne', hs1.ne', hs2.ne']
  linear_combination
    -(u 0 ^ 2 * 𝒜        (α 2)) * h01 - (u 1 ^ 2 * 𝒜        (α 0)) * h12 -
      (u 2 ^ 2 * 𝒜        (α 1)) * h20

private lemma polyArea_four_parallelogram {α u : Fin 4 → ℝ} (hα : ValidAngles α)
    (h01 : α 0 + α 1 = Real.pi) (h12 : α 1 + α 2 = Real.pi) (h23 : α 2 + α 3 = Real.pi) :
    polyArea (by omega) α u = (u 0 + u 2) * (u 1 + u 3) / 𝒜        (α 1) := by
  have hs1 : 0 < 𝒜        (α 1) := 𝒥                            (hα.1 1).1 (hα.1 1).2
  have ha0 : α 0 = Real.pi - α 1 := by linarith
  have ha2 : α 2 = Real.pi - α 1 := by linarith
  have ha3 : α 3 = α 1 := by linarith
  have hs0 : 𝒜        (α 0) = 𝒜        (α 1) := by rw [ha0, 𝔢              ]
  have hc0 : 𝒞        (α 0) = -𝒞        (α 1) := by rw [ha0, 𝔣              ]
  have hs2 : 𝒜        (α 2) = 𝒜        (α 1) := by rw [ha2, 𝔢              ]
  have hc2 : 𝒞        (α 2) = -𝒞        (α 1) := by rw [ha2, 𝔣              ]
  have hs3 : 𝒜        (α 3) = 𝒜        (α 1) := by rw [ha3]
  have hc3 : 𝒞        (α 3) = 𝒞        (α 1) := by rw [ha3]
  unfold polyArea edgeLen
  rw [Fin.sum_univ_four]
  have hc : cnext (by omega : 0 < 4) 0 = 1 ∧ cprev (by omega : 0 < 4) 0 = 3 ∧
      cnext (by omega : 0 < 4) 1 = 2 ∧ cprev (by omega : 0 < 4) 1 = 0 ∧
      cnext (by omega : 0 < 4) 2 = 3 ∧ cprev (by omega : 0 < 4) 2 = 1 ∧
      cnext (by omega : 0 < 4) 3 = 0 ∧ cprev (by omega : 0 < 4) 3 = 2 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2, hs0, hc0, hs2, hc2, hs3, hc3]
  field_simp [hs1.ne']
  ring

private lemma sum_fin_split2 {m : ℕ} (hm : 3 ≤ m) (f : Fin m → ℝ) :
    ∑ i : Fin m, f i =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + ∑ k : Fin (m - 2), f ⟨k.1 + 2, by omega⟩ := by
  have hpart := (𝒻                                    (𝒩           : Finset (Fin m)) (fun i => i.1 < 2) f).symm
  rw [hpart]
  have hhead : 𝒩.filter           (fun i : Fin m => i.1 < 2) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext i; simp only [𝒪                , 𝒦              , true_and, 𝓌                ,
      𝓒                   , Fin.ext_iff]; omega
  rw [hhead, 𝔘               (by intro h; have := congrArg Fin.val h; simp at this)]
  congr 1
  symm
  refine 𝔙               (fun k : Fin (m - 2) => (⟨k.1 + 2, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_
  · intro k _; simp; omega
  · intro a _ b _ h; ext; have := congrArg Fin.val h; simp at this; omega
  · intro i hi
    simp only [𝓬             , 𝒪                , 𝒦              , true_and, not_lt] at hi
    exact ⟨⟨i.1 - 2, by omega⟩, 𝓬.mpr              (𝒦               _), by ext; dsimp; omega⟩
  · intro k _; rfl

private lemma sum_fin_split3 {m : ℕ} (hm : 3 ≤ m) (f : Fin (m + 1) → ℝ) :
    ∑ i : Fin (m + 1), f i =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
        ∑ k : Fin (m - 2), f ⟨k.1 + 3, by omega⟩ := by
  have hpart := (𝒻                                    (𝒩           : Finset (Fin (m + 1))) (fun i => i.1 < 3) f).symm
  rw [hpart]
  have hhead : 𝒩.filter           (fun i : Fin (m + 1) => i.1 < 3) =
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
    ext i; simp only [𝒪                , 𝒦              , true_and, 𝓌                ,
      𝓒                   , Fin.ext_iff]; omega
  rw [hhead, 𝓠                 (by simp [Fin.ext_iff]),
    𝔘               (by intro h; have := congrArg Fin.val h; simp at this), ← add_assoc]
  congr 1
  symm
  refine 𝔙               (fun k : Fin (m - 2) => (⟨k.1 + 3, by omega⟩ : Fin (m + 1))) ?_ ?_ ?_ ?_
  · intro k _; simp
  · intro a _ b _ h; ext; have := congrArg Fin.val h; simp at this; omega
  · intro i hi
    simp only [𝓬             , 𝒪                , 𝒦              , true_and, not_lt] at hi
    exact ⟨⟨i.1 - 3, by omega⟩, 𝓬.mpr              (𝒦               _), by ext; dsimp; omega⟩
  · intro k _; rfl

private lemma polyArea_cutoff_one {m : ℕ} (hm : 3 ≤ m) {α : Fin (m + 1) → ℝ}
    (hα : ValidAngles α)
    (hsum12 : α ⟨1, by omega⟩ + α ⟨2, by omega⟩ < Real.pi) :
    let α' : Fin m → ℝ := fun i =>
      if i.1 = 0 then α ⟨0, by omega⟩
      else if i.1 = 1 then α ⟨1, by omega⟩ + α ⟨2, by omega⟩
      else α ⟨i.1 + 1, by omega⟩
    let c : ℝ := 𝒜        (α ⟨1, by omega⟩ + α ⟨2, by omega⟩) /
      (𝒜        (α ⟨1, by omega⟩) * 𝒜        (α ⟨2, by omega⟩))
    ValidAngles α' ∧ 0 < c ∧
    ∀ u : Fin (m + 1) → ℝ,
      let u' : Fin m → ℝ := fun i =>
        if i.1 = 0 then u ⟨0, by omega⟩ else u ⟨i.1 + 1, by omega⟩
      let u1star : ℝ := (u ⟨0, by omega⟩ * 𝒜        (α ⟨2, by omega⟩) +
          u ⟨2, by omega⟩ * 𝒜        (α ⟨1, by omega⟩)) /
        𝒜        (α ⟨1, by omega⟩ + α ⟨2, by omega⟩)
      polyArea (by omega) α u = polyArea (by omega) α' u' - (1 / 2) * c * (u1star - u ⟨1, by omega⟩) ^ 2 := by
  intro α' c
  have hs1 : 0 < 𝒜        (α ⟨1, by omega⟩) :=
    𝒥                            (hα.1 _).1 (hα.1 _).2
  have hs2 : 0 < 𝒜        (α ⟨2, by omega⟩) :=
    𝒥                            (hα.1 _).1 (hα.1 _).2
  have hs12 : 0 < 𝒜        (α ⟨1, by omega⟩ + α ⟨2, by omega⟩) :=
    𝒥                            (by linarith [(hα.1 ⟨1, by omega⟩).1, (hα.1 ⟨2, by omega⟩).1]) hsum12
  have hvalid' : ValidAngles α' := by
    refine ⟨fun i => ?_, ?_⟩
    · simp only [α']
      split_ifs with h0 h1
      · exact hα.1 _
      · exact ⟨by linarith [(hα.1 ⟨1, by omega⟩).1, (hα.1 ⟨2, by omega⟩).1], hsum12⟩
      · exact hα.1 _
    · rw [sum_fin_split2 hm α']
      have hbig := sum_fin_split3 hm α
      have ha0 : α' ⟨0, by omega⟩ = α ⟨0, by omega⟩ := by simp [α']
      have ha1 : α' ⟨1, by omega⟩ = α ⟨1, by omega⟩ + α ⟨2, by omega⟩ := by simp [α']
      have hat : ∀ k : Fin (m - 2), α' ⟨k.1 + 2, by omega⟩ = α ⟨k.1 + 3, by omega⟩ := by
        intro k; simp [α']
      rw [ha0, ha1]
      simp_rw [hat]
      linarith [hα.2]
  have hc_pos : 0 < c := div_pos hs12 (mul_pos hs1 hs2)
  refine ⟨hvalid', hc_pos, ?_⟩
  intro u u' u1star
  have hm0 : 0 < m := by omega
  have hm1 : 0 < m + 1 := by omega
  have htail_eq : ∀ k : Fin (m - 2),
      u ⟨k.1 + 3, by omega⟩ * edgeLen hm1 α u ⟨k.1 + 3, by omega⟩ =
        u' ⟨k.1 + 2, by omega⟩ * edgeLen hm0 α' u' ⟨k.1 + 2, by omega⟩ := by
    intro k
    have hu_eq : u' ⟨k.1 + 2, by omega⟩ = u ⟨k.1 + 3, by omega⟩ := by simp [u']
    have ha_eq : α' ⟨k.1 + 2, by omega⟩ = α ⟨k.1 + 3, by omega⟩ := by simp [α']
    have hprev_eq : u' (cprev hm0 ⟨k.1 + 2, by omega⟩) = u (cprev hm1 ⟨k.1 + 3, by omega⟩) := by
      have hp0 : (cprev hm0 ⟨k.1 + 2, by omega⟩).1 = k.1 + 1 := by
        simp only [cprev]
        have : k.1 + 2 + m - 1 = (k.1 + 1) + m := by omega
        rw [this, 𝒯                , 𝒢                (by omega)]
      have hp1 : (cprev hm1 ⟨k.1 + 3, by omega⟩).1 = k.1 + 2 := by
        simp only [cprev]
        have : k.1 + 3 + (m + 1) - 1 = (k.1 + 2) + (m + 1) := by omega
        rw [this, 𝒯                , 𝒢                (by omega)]
      have hfin0 : cprev hm0 ⟨k.1 + 2, by omega⟩ = ⟨k.1 + 1, by omega⟩ := Fin.ext hp0
      have hfin1 : cprev hm1 ⟨k.1 + 3, by omega⟩ = ⟨k.1 + 2, by omega⟩ := Fin.ext hp1
      rw [hfin0, hfin1]
      simp [u']
    have hnext_u : u' (cnext hm0 ⟨k.1 + 2, by omega⟩) = u (cnext hm1 ⟨k.1 + 3, by omega⟩) := by
      by_cases hlast : k.1 + 3 = m
      · have hn0 : cnext hm0 ⟨k.1 + 2, by omega⟩ = ⟨0, by omega⟩ := by
          ext; simp only [cnext]; have : k.1 + 2 + 1 = m := by omega
          rw [this, 𝓀           ]
        have hn1 : cnext hm1 ⟨k.1 + 3, by omega⟩ = ⟨0, by omega⟩ := by
          ext; simp only [cnext]; have : k.1 + 3 + 1 = m + 1 := by omega
          rw [this, 𝓀           ]
        rw [hn0, hn1]; simp [u']
      · have hn0 : cnext hm0 ⟨k.1 + 2, by omega⟩ = ⟨k.1 + 3, by omega⟩ := by
          ext; simp only [cnext]; exact 𝒢                (by omega)
        have hn1 : cnext hm1 ⟨k.1 + 3, by omega⟩ = ⟨k.1 + 4, by omega⟩ := by
          ext; simp only [cnext]; exact 𝒢                (by omega)
        rw [hn0, hn1]; simp [u']
    have hnext_a : α' (cnext hm0 ⟨k.1 + 2, by omega⟩) = α (cnext hm1 ⟨k.1 + 3, by omega⟩) := by
      by_cases hlast : k.1 + 3 = m
      · have hn0 : cnext hm0 ⟨k.1 + 2, by omega⟩ = ⟨0, by omega⟩ := by
          ext; simp only [cnext]; have : k.1 + 2 + 1 = m := by omega
          rw [this, 𝓀           ]
        have hn1 : cnext hm1 ⟨k.1 + 3, by omega⟩ = ⟨0, by omega⟩ := by
          ext; simp only [cnext]; have : k.1 + 3 + 1 = m + 1 := by omega
          rw [this, 𝓀           ]
        rw [hn0, hn1]; simp [α']
      · have hn0 : cnext hm0 ⟨k.1 + 2, by omega⟩ = ⟨k.1 + 3, by omega⟩ := by
          ext; simp only [cnext]; exact 𝒢                (by omega)
        have hn1 : cnext hm1 ⟨k.1 + 3, by omega⟩ = ⟨k.1 + 4, by omega⟩ := by
          ext; simp only [cnext]; exact 𝒢                (by omega)
        rw [hn0, hn1]; simp [α']
    unfold edgeLen
    rw [hu_eq, ha_eq, hprev_eq, hnext_u, hnext_a]
  unfold polyArea
  rw [sum_fin_split3 hm, sum_fin_split2 hm]
  simp_rw [htail_eq]
  have hn1_0 : cnext hm1 ⟨0, by omega⟩ = ⟨1, by omega⟩ := by ext; simp [cnext, 𝒢                (by omega : 1 < m + 1)]
  have hn1_1 : cnext hm1 ⟨1, by omega⟩ = ⟨2, by omega⟩ := by ext; simp [cnext, 𝒢                (by omega : 2 < m + 1)]
  have hp1_1 : cprev hm1 ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
    ext; simp only [cprev]; have : 1 + (m + 1) - 1 = m + 1 := by omega
    rw [this, 𝓀           ]
  have hp1_2 : cprev hm1 ⟨2, by omega⟩ = ⟨1, by omega⟩ := by
    ext; simp only [cprev]; have : 2 + (m + 1) - 1 = 1 + (m + 1) := by omega
    rw [this, 𝒯                , 𝒢                (by omega)]
  have hp1_0 : cprev hm1 ⟨0, by omega⟩ = ⟨m, by omega⟩ := by
    ext; simp only [cprev]; rw [zero_add, Nat.add_sub_cancel, 𝒢                (by omega)]
  have hn0_0 : cnext hm0 ⟨0, by omega⟩ = ⟨1, by omega⟩ := by ext; simp [cnext, 𝒢                (by omega : 1 < m)]
  have hp0_1 : cprev hm0 ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
    ext; simp only [cprev]; have : 1 + m - 1 = m := by omega
    rw [this, 𝓀           ]
  have hp0_0 : cprev hm0 ⟨0, by omega⟩ = ⟨m - 1, by omega⟩ := by
    ext; simp only [cprev]; rw [zero_add, 𝒢                (by omega)]
  have hu_prev0 : u' ⟨m - 1, by omega⟩ = u ⟨m, by omega⟩ := by
    simp only [u', show m - 1 ≠ 0 by omega, ↓reduceIte]
    have hidx : (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := by ext; simp; omega
    rw [hidx]
  have hu_next2 : u' (cnext hm0 ⟨1, by omega⟩) = u (cnext hm1 ⟨2, by omega⟩) := by
    by_cases hm3 : m = 3
    · subst hm3
      have h0 : cnext (by omega : 0 < 3) ⟨1, by omega⟩ = ⟨2, by omega⟩ := rfl
      have h1 : cnext (by omega : 0 < 4) ⟨2, by omega⟩ = ⟨3, by omega⟩ := rfl
      rw [h0, h1]; simp [u']
    · have h0 : cnext hm0 ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
        ext; simp only [cnext]; exact 𝒢                (by omega)
      have h1 : cnext hm1 ⟨2, by omega⟩ = ⟨3, by omega⟩ := by
        ext; simp only [cnext]; exact 𝒢                (by omega)
      rw [h0, h1]; simp [u']
  have ha_next2 : α' (cnext hm0 ⟨1, by omega⟩) = α (cnext hm1 ⟨2, by omega⟩) := by
    by_cases hm3 : m = 3
    · subst hm3
      have h0 : cnext (by omega : 0 < 3) ⟨1, by omega⟩ = ⟨2, by omega⟩ := rfl
      have h1 : cnext (by omega : 0 < 4) ⟨2, by omega⟩ = ⟨3, by omega⟩ := rfl
      rw [h0, h1]; simp [α']
    · have h0 : cnext hm0 ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
        ext; simp only [cnext]; exact 𝒢                (by omega)
      have h1 : cnext hm1 ⟨2, by omega⟩ = ⟨3, by omega⟩ := by
        ext; simp only [cnext]; exact 𝒢                (by omega)
      rw [h0, h1]; simp [α']
  have hu'0 : u' ⟨0, by omega⟩ = u ⟨0, by omega⟩ := by simp [u']
  have hu'1 : u' ⟨1, by omega⟩ = u ⟨2, by omega⟩ := by simp [u']
  have ha'0 : α' ⟨0, by omega⟩ = α ⟨0, by omega⟩ := by simp [α']
  have ha'1 : α' ⟨1, by omega⟩ = α ⟨1, by omega⟩ + α ⟨2, by omega⟩ := by simp [α']
  unfold edgeLen
  rw [hn1_0, hp1_0, hn1_1, hp1_1, hp1_2, hn0_0, hp0_0, hp0_1, hu_prev0, hu_next2, ha_next2,
    hu'0, hu'1, ha'0, ha'1]
  suffices htrig :
      u ⟨0, by omega⟩ * ((u ⟨1, by omega⟩ - u ⟨0, by omega⟩ * 𝒞        (α ⟨1, by omega⟩)) / 𝒜        (α ⟨1, by omega⟩)) +
      u ⟨1, by omega⟩ * ((u ⟨2, by omega⟩ - u ⟨1, by omega⟩ * 𝒞        (α ⟨2, by omega⟩)) / 𝒜        (α ⟨2, by omega⟩) +
        (u ⟨0, by omega⟩ - u ⟨1, by omega⟩ * 𝒞        (α ⟨1, by omega⟩)) / 𝒜        (α ⟨1, by omega⟩)) +
      u ⟨2, by omega⟩ * ((u ⟨1, by omega⟩ - u ⟨2, by omega⟩ * 𝒞        (α ⟨2, by omega⟩)) / 𝒜        (α ⟨2, by omega⟩)) =
      u ⟨0, by omega⟩ * ((u ⟨2, by omega⟩ - u ⟨0, by omega⟩ * 𝒞        (α ⟨1, by omega⟩ + α ⟨2, by omega⟩)) /
        𝒜        (α ⟨1, by omega⟩ + α ⟨2, by omega⟩)) +
      u ⟨2, by omega⟩ * ((u ⟨0, by omega⟩ - u ⟨2, by omega⟩ * 𝒞        (α ⟨1, by omega⟩ + α ⟨2, by omega⟩)) /
        𝒜        (α ⟨1, by omega⟩ + α ⟨2, by omega⟩)) -
      c * (u1star - u ⟨1, by omega⟩) ^ 2 by
    linarith
  simp only [c, u1star]
  have hsc1 : 𝒜        (α ⟨1, by omega⟩) ^ 2 + 𝒞        (α ⟨1, by omega⟩) ^ 2 = 1 :=
    𝒽                      _
  have hsc2 : 𝒜        (α ⟨2, by omega⟩) ^ 2 + 𝒞        (α ⟨2, by omega⟩) ^ 2 = 1 :=
    𝒽                      _
  field_simp [hs1.ne', hs2.ne', hs12.ne']
  rw [𝓶           , 𝔇           ]
  have hpoly : ∀ (u0 u1 u2 s1 c1 s2 c2 : ℝ), s1 ^ 2 + c1 ^ 2 = 1 → s2 ^ 2 + c2 ^ 2 = 1 →
      (u0 * (u1 - u0 * c1) * s2 + u1 * ((u2 - u1 * c2) * s1 + (u0 - u1 * c1) * s2) +
        u2 * (u1 - u2 * c2) * s1) * (s1 * c2 + c1 * s2) =
      (u0 * (u2 - u0 * (c1 * c2 - s1 * s2)) + u2 * (u0 - u2 * (c1 * c2 - s1 * s2))) * (s1 * s2) -
        (u0 * s2 + u2 * s1 - u1 * (s1 * c2 + c1 * s2)) ^ 2 := by
    intro u0 u1 u2 s1 c1 s2 c2 hc1 hc2
    linear_combination -(s2 ^ 2 * u0 ^ 2) * hc1 - (s1 ^ 2 * u2 ^ 2) * hc2
  have := hpoly (u ⟨0, by omega⟩) (u ⟨1, by omega⟩) (u ⟨2, by omega⟩)
    (𝒜        (α ⟨1, by omega⟩)) (𝒞        (α ⟨1, by omega⟩))
    (𝒜        (α ⟨2, by omega⟩)) (𝒞        (α ⟨2, by omega⟩)) hsc1 hsc2
  linear_combination this

private lemma lorentzian_sub_sq {Ph Pk PM a b : ℝ} (hPh : 0 < Ph) (hQh : 0 < Ph - a ^ 2)
    (hIH : Ph * Pk ≤ PM ^ 2) :
    (Ph - a ^ 2) * (Pk - b ^ 2) ≤ (PM - a * b) ^ 2 := by
  have hId : Ph * ((PM - a * b) ^ 2 - (Ph - a ^ 2) * (Pk - b ^ 2)) =
      (Ph - a ^ 2) * (PM ^ 2 - Ph * Pk) + (Ph * b - PM * a) ^ 2 := by ring
  have hnonneg : 0 ≤ Ph * ((PM - a * b) ^ 2 - (Ph - a ^ 2) * (Pk - b ^ 2)) := by
    rw [hId]
    have h1 : 0 ≤ (Ph - a ^ 2) * (PM ^ 2 - Ph * Pk) := mul_nonneg hQh.le (by linarith)
    nlinarith [sq_nonneg (Ph * b - PM * a)]
  nlinarith

private lemma exists_adj_sum_lt_pi_or_parallelogram {m : ℕ} (hm : 4 ≤ m) {α : Fin m → ℝ}
    (hα : ValidAngles α) :
    (∃ j : Fin m, α j + α (cnext (by omega) j) < Real.pi) ∨
      (m = 4 ∧ ∀ j : Fin m, α j + α (cnext (by omega) j) = Real.pi) := by
  by_cases hex : ∃ j : Fin m, α j + α (cnext (by omega) j) < Real.pi
  · exact Or.inl hex
  · push Not at hex
    have hsum2 : ∑ j : Fin m, (α j + α (cnext (by omega) j)) = 4 * Real.pi := by
      rw [𝒴                     , sum_cnext (by omega) α, hα.2]
      ring
    have hlb : (m : ℝ) * Real.pi ≤ ∑ j : Fin m, (α j + α (cnext (by omega) j)) := by
      calc (m : ℝ) * Real.pi = ∑ _j : Fin m, Real.pi := by simp
        _ ≤ ∑ j : Fin m, (α j + α (cnext (by omega) j)) := 𝕂                 fun j _ => hex j
    have hm_le4 : m ≤ 4 := by
      have : (m : ℝ) ≤ 4 := by nlinarith [𝒹          ]
      exact_mod_cast this
    have hm4 : m = 4 := by omega
    subst hm4
    right
    refine ⟨rfl, ?_⟩
    intro j
    by_contra hne
    have hgt : Real.pi < α j + α (cnext (by omega) j) := lt_of_le_of_ne (hex j) (Ne.symm hne)
    have hstrict : ((4 : ℕ) : ℝ) * Real.pi < ∑ i : Fin 4, (α i + α (cnext (by omega) i)) := by
      calc ((4 : ℕ) : ℝ) * Real.pi = ∑ _i : Fin 4, Real.pi := by simp
        _ < ∑ i : Fin 4, (α i + α (cnext (by omega) i)) :=
          𝓵                 (fun i _ => hex i) ⟨j, 𝒦               j, hgt⟩
    norm_num at hstrict
    linarith

private lemma polyArea_lorentzian :
    ∀ (m : ℕ) (hm : 3 ≤ m) (α h k : Fin m → ℝ), ValidAngles α →
      0 < polyArea (by omega) α h →
      polyArea (by omega) α h * polyArea (by omega) α k ≤ (polyMixed (by omega) α h k) ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm α h k hα hAh
    by_cases hm3 : m = 3
    · subst hm3
      have hA : ∀ u : Fin 3 → ℝ, polyArea (by omega) α u =
          (u 0 * 𝒜        (α 2) + u 1 * 𝒜        (α 0) + u 2 * 𝒜        (α 1)) ^ 2 /
            (2 * 𝒜        (α 0) * 𝒜        (α 1) * 𝒜        (α 2)) :=
        fun u => polyArea_three hα
      set D := 2 * 𝒜        (α 0) * 𝒜        (α 1) * 𝒜        (α 2)
      set lh := h 0 * 𝒜        (α 2) + h 1 * 𝒜        (α 0) + h 2 * 𝒜        (α 1)
      set lk := k 0 * 𝒜        (α 2) + k 1 * 𝒜        (α 0) + k 2 * 𝒜        (α 1)
      have hM : polyMixed (by omega) α h k = lh * lk / D := by
        have hcomb := polyArea_linear_comb (by omega : 0 < 3) α h k 1 1
        have h11 : polyArea (by omega) α (fun i => 1 * h i + 1 * k i) = (lh + lk) ^ 2 / D := by
          rw [hA]; congr 1; ring
        rw [h11, hA h, hA k] at hcomb
        have hD : D ≠ 0 := by
          have hs0 := 𝒥                            (hα.1 0).1 (hα.1 0).2
          have hs1 := 𝒥                            (hα.1 1).1 (hα.1 1).2
          have hs2 := 𝒥                            (hα.1 2).1 (hα.1 2).2
          positivity
        field_simp [hD] at hcomb ⊢
        linarith
      rw [hA h, hA k, hM]
      have hEq : lh ^ 2 / D * (lk ^ 2 / D) = (lh * lk / D) ^ 2 := by ring
      linarith
    · have hm4 : 4 ≤ m := by omega
      rcases exists_adj_sum_lt_pi_or_parallelogram hm4 hα with ⟨j, hj⟩ | ⟨hm_eq4, hall⟩
      · -- Cyclically shift so that index j moves to ⟨1, _⟩
        have hshift_iter : ∀ r : ℕ, ∀ (α₀ h₀ k₀ : Fin m → ℝ),
            ValidAngles α₀ →
            ValidAngles (α₀ ∘ (cnext (by omega))^[r]) ∧
            polyArea (by omega) (α₀ ∘ (cnext (by omega))^[r]) (h₀ ∘ (cnext (by omega))^[r]) =
              polyArea (by omega) α₀ h₀ ∧
            polyArea (by omega) (α₀ ∘ (cnext (by omega))^[r]) (k₀ ∘ (cnext (by omega))^[r]) =
              polyArea (by omega) α₀ k₀ ∧
            polyMixed (by omega) (α₀ ∘ (cnext (by omega))^[r]) (h₀ ∘ (cnext (by omega))^[r])
              (k₀ ∘ (cnext (by omega))^[r]) = polyMixed (by omega) α₀ h₀ k₀ := by
          intro r
          induction r with
          | zero => intro α₀ h₀ k₀ hα₀; exact ⟨hα₀, rfl, rfl, rfl⟩
          | succ r ihr =>
            intro α₀ h₀ k₀ hα₀
            have h1 := ihr α₀ h₀ k₀ hα₀
            have hcomp : ∀ (f : Fin m → ℝ), f ∘ (cnext (by omega))^[r + 1] =
                (f ∘ (cnext (by omega))^[r]) ∘ cnext (by omega) := by
              intro f; ext x; simp
            rw [hcomp α₀, hcomp h₀, hcomp k₀]
            exact ⟨validAngles_cyclic_shift (by omega) h1.1,
              (polyArea_cyclic_shift (by omega) _ _).trans h1.2.1,
              (polyArea_cyclic_shift (by omega) _ _).trans h1.2.2.1,
              (polyMixed_cyclic_shift (by omega) _ _ _).trans h1.2.2.2⟩
        -- Choose r so that (cnext^[r]) ⟨1, _⟩ = j
        let r : ℕ := (j.1 + m - 1) % m
        have hr_eval : ∀ x : Fin m, ((cnext (by omega))^[r] x).1 = (x.1 + r) % m := by
          intro x
          have hiter : ∀ t : ℕ, ∀ y : Fin m, ((cnext (by omega))^[t] y).1 = (y.1 + t) % m := by
            intro t
            induction t with
            | zero => intro y; simp [𝒢                y.2]
            | succ t iht =>
              intro y
              rw [𝒱                           , cnext]
              simp only
              rw [iht y, 𝒸          , 𝓓          , ← 𝒸          , add_assoc]
          exact hiter r x
        have hr1 : (cnext (by omega))^[r] ⟨1, by omega⟩ = j := by
          ext
          rw [hr_eval]
          simp only [r]
          rw [𝒸          , 𝓓          , ← 𝒸          ]
          have : 1 + (j.1 + m - 1) = j.1 + m := by omega
          rw [this, 𝒯                , 𝒢                j.2]
        have hr2 : (cnext (by omega))^[r] ⟨2, by omega⟩ = cnext (by omega) j := by
          ext
          rw [hr_eval]
          simp only [r, cnext]
          rw [𝒸          , 𝓓          , ← 𝒸          ]
          have : 2 + (j.1 + m - 1) = (j.1 + 1) + m := by omega
          rw [this, 𝒯                ]
        obtain ⟨hαs, hAhs, hAks, hMks⟩ := hshift_iter r α h k hα
        set αs := α ∘ (cnext (by omega))^[r]
        set hs := h ∘ (cnext (by omega))^[r]
        set ks := k ∘ (cnext (by omega))^[r]
        rw [← hAhs, ← hAks, ← hMks]
        have hAh' : 0 < polyArea (by omega) αs hs := by rwa [hAhs]
        have h12 : αs ⟨1, by omega⟩ + αs ⟨2, by omega⟩ < Real.pi := by
          simp only [αs, 𝓈                  , hr1, hr2]; exact hj
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have hm'3 : 3 ≤ m' := by omega
        obtain ⟨hvalid', hc_pos, hcut⟩ := polyArea_cutoff_one hm'3 hαs h12
        set α' : Fin m' → ℝ := fun i =>
          if i.1 = 0 then αs ⟨0, by omega⟩
          else if i.1 = 1 then αs ⟨1, by omega⟩ + αs ⟨2, by omega⟩
          else αs ⟨i.1 + 1, by omega⟩
        set c : ℝ := 𝒜        (αs ⟨1, by omega⟩ + αs ⟨2, by omega⟩) /
          (𝒜        (αs ⟨1, by omega⟩) * 𝒜        (αs ⟨2, by omega⟩))
        set h' : Fin m' → ℝ := fun i => if i.1 = 0 then hs ⟨0, by omega⟩ else hs ⟨i.1 + 1, by omega⟩
        set k' : Fin m' → ℝ := fun i => if i.1 = 0 then ks ⟨0, by omega⟩ else ks ⟨i.1 + 1, by omega⟩
        set lh : ℝ := 𝔃         (c / 2) *
          ((hs ⟨0, by omega⟩ * 𝒜        (αs ⟨2, by omega⟩) +
            hs ⟨2, by omega⟩ * 𝒜        (αs ⟨1, by omega⟩)) /
            𝒜        (αs ⟨1, by omega⟩ + αs ⟨2, by omega⟩) - hs ⟨1, by omega⟩)
        set lk : ℝ := 𝔃         (c / 2) *
          ((ks ⟨0, by omega⟩ * 𝒜        (αs ⟨2, by omega⟩) +
            ks ⟨2, by omega⟩ * 𝒜        (αs ⟨1, by omega⟩)) /
            𝒜        (αs ⟨1, by omega⟩ + αs ⟨2, by omega⟩) - ks ⟨1, by omega⟩)
        have hsqc : 𝔃         (c / 2) ^ 2 = c / 2 := 𝕗            (by positivity)
        have hAh_eq : polyArea (by omega) αs hs = polyArea (by omega) α' h' - lh ^ 2 := by
          have := hcut hs
          dsimp only at this
          rw [this]
          simp only [lh]
          rw [mul_pow, hsqc]
          ring
        have hAk_eq : polyArea (by omega) αs ks = polyArea (by omega) α' k' - lk ^ 2 := by
          have := hcut ks
          dsimp only at this
          rw [this]
          simp only [lk]
          rw [mul_pow, hsqc]
          ring
        have hM_eq : polyMixed (by omega) αs hs ks = polyMixed (by omega) α' h' k' - lh * lk := by
          have hcomb1 := polyArea_linear_comb (by omega : 0 < m' + 1) αs hs ks 1 1
          have hcomb2 := polyArea_linear_comb (by omega : 0 < m') α' h' k' 1 1
          have hcut11 := hcut (fun i => 1 * hs i + 1 * ks i)
          dsimp only at hcut11
          have hu'11 : (fun i : Fin m' => if i.1 = 0 then 1 * hs ⟨0, by omega⟩ + 1 * ks ⟨0, by omega⟩
              else 1 * hs ⟨i.1 + 1, by omega⟩ + 1 * ks ⟨i.1 + 1, by omega⟩) =
              (fun i : Fin m' => 1 * h' i + 1 * k' i) := by
            ext i; simp only [h', k']; split_ifs <;> ring
          rw [hu'11] at hcut11
          have hl11 : (1 / 2) * c *
              (((1 * hs ⟨0, by omega⟩ + 1 * ks ⟨0, by omega⟩) * 𝒜        (αs ⟨2, by omega⟩) +
                (1 * hs ⟨2, by omega⟩ + 1 * ks ⟨2, by omega⟩) * 𝒜        (αs ⟨1, by omega⟩)) /
                𝒜        (αs ⟨1, by omega⟩ + αs ⟨2, by omega⟩) -
                (1 * hs ⟨1, by omega⟩ + 1 * ks ⟨1, by omega⟩)) ^ 2 = (lh + lk) ^ 2 := by
            simp only [lh, lk]
            have hfac : (lh + lk) ^ 2 = 𝔃         (c / 2) ^ 2 *
                (((hs ⟨0, by omega⟩ * 𝒜        (αs ⟨2, by omega⟩) +
                  hs ⟨2, by omega⟩ * 𝒜        (αs ⟨1, by omega⟩)) /
                  𝒜        (αs ⟨1, by omega⟩ + αs ⟨2, by omega⟩) - hs ⟨1, by omega⟩) +
                ((ks ⟨0, by omega⟩ * 𝒜        (αs ⟨2, by omega⟩) +
                  ks ⟨2, by omega⟩ * 𝒜        (αs ⟨1, by omega⟩)) /
                  𝒜        (αs ⟨1, by omega⟩ + αs ⟨2, by omega⟩) - ks ⟨1, by omega⟩)) ^ 2 := by
              simp only [lh, lk]; ring
            rw [hfac, hsqc]; ring
          rw [hl11] at hcut11
          linarith [hcomb1, hcomb2, hcut11, hAh_eq, hAk_eq]
        have hPh : 0 < polyArea (by omega) α' h' := by
          nlinarith [sq_nonneg lh, hAh_eq, hAh']
        have hIH := ih m' (by omega) hm'3 α' h' k' hvalid' hPh
        rw [hAh_eq, hAk_eq, hM_eq]
        exact lorentzian_sub_sq hPh (by linarith) hIH
      · subst hm_eq4
        have h01 : α 0 + α 1 = Real.pi := hall 0
        have h12 : α 1 + α 2 = Real.pi := hall 1
        have h23 : α 2 + α 3 = Real.pi := hall 2
        have hs1 : 0 < 𝒜        (α 1) := 𝒥                            (hα.1 1).1 (hα.1 1).2
        have hAp : ∀ u : Fin 4 → ℝ, polyArea (by omega) α u =
            (u 0 + u 2) * (u 1 + u 3) / 𝒜        (α 1) :=
          fun u => polyArea_four_parallelogram hα h01 h12 h23
        have hMp : polyMixed (by omega) α h k =
            ((h 0 + h 2) * (k 1 + k 3) + (h 1 + h 3) * (k 0 + k 2)) / (2 * 𝒜        (α 1)) := by
          have hcomb := polyArea_linear_comb (by omega : 0 < 4) α h k 1 1
          rw [hAp, hAp, hAp] at hcomb
          field_simp [hs1.ne'] at hcomb ⊢
          linarith
        rw [hAp h, hAp k, hMp]
        have hdiff : (((h 0 + h 2) * (k 1 + k 3) + (h 1 + h 3) * (k 0 + k 2)) / (2 * 𝒜        (α 1))) ^ 2 -
            (h 0 + h 2) * (h 1 + h 3) / 𝒜        (α 1) * ((k 0 + k 2) * (k 1 + k 3) / 𝒜        (α 1)) =
            (((h 0 + h 2) * (k 1 + k 3) - (h 1 + h 3) * (k 0 + k 2)) / (2 * 𝒜        (α 1))) ^ 2 := by
          field_simp [hs1.ne']; ring
        nlinarith [sq_nonneg (((h 0 + h 2) * (k 1 + k 3) - (h 1 + h 3) * (k 0 + k 2)) / (2 * 𝒜        (α 1)))]

private lemma exists_rot_perim_lt {m : ℕ} (hm : 0 < m) (α h k : Fin m → ℝ)
    (hP : 0 < polyPerim hm α h) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, |t| < ε ∧ polyPerim hm α (fun i => 𝒞        t * h i + 𝒜        t * k i) < polyPerim hm α h := by
  let t := min (ε / 2) (Real.pi / 4)
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_lt_eps : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht_le_pi4 : t ≤ Real.pi / 4 := min_le_right _ _
  have hcos_lt : 𝒞        t < 1 := by
    have h1 := 𝒾                     (show (0 : ℝ) ∈ Set.Icc 0 Real.pi by constructor <;> linarith [𝒹          ])
      (show t ∈ Set.Icc 0 Real.pi by constructor <;> linarith [𝒹          ]) ht_pos
    simpa using h1
  have hf : ∀ s : ℝ, polyPerim hm α (fun i => 𝒞        s * h i + 𝒜        s * k i) =
      𝒞        s * polyPerim hm α h + 𝒜        s * polyPerim hm α k := by
    intro s
    rw [polyPerim_add, polyPerim_smul, polyPerim_smul]
  have hsum : polyPerim hm α (fun i => 𝒞        t * h i + 𝒜        t * k i) +
      polyPerim hm α (fun i => 𝒞        (-t) * h i + 𝒜        (-t) * k i) <
      2 * polyPerim hm α h := by
    rw [hf t, hf (-t), 𝓨           , 𝓍           ]
    nlinarith
  by_cases h1 : polyPerim hm α (fun i => 𝒞        t * h i + 𝒜        t * k i) < polyPerim hm α h
  · exact ⟨t, by rw [abs_of_pos ht_pos]; exact ht_lt_eps, h1⟩
  · exact ⟨-t, by rw [abs_neg, abs_of_pos ht_pos]; exact ht_lt_eps, by linarith⟩

private lemma exists_rot_area_lt {m : ℕ} (hm : 3 ≤ m) (α h k : Fin m → ℝ)
    (hα : ValidAngles α) (hA : 0 < polyArea (by omega) α h) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, |t| < ε ∧
      polyArea (by omega) α (fun i => 𝒞        t * h i + 𝒜        t * k i) < polyArea (by omega) α h := by
  have hlor := polyArea_lorentzian m hm α h k hα hA
  set Ah := polyArea (by omega) α h
  set Ak := polyArea (by omega) α k
  set M := polyMixed (by omega) α h k
  have hf : ∀ s : ℝ, polyArea (by omega) α (fun i => 𝒞        s * h i + 𝒜        s * k i) - Ah =
      𝒜        s * (2 * M * 𝒞        s + (Ak - Ah) * 𝒜        s) := by
    intro s
    dsimp only [Ah, Ak, M]
    rw [polyArea_linear_comb]
    have hsc := 𝒽                      s
    linear_combination (polyArea (by omega) α h) * hsc
  by_cases hM : M = 0
  · have hAk_le : Ak ≤ 0 := by
      have : Ah * Ak ≤ 0 := by simpa [hM] using hlor
      nlinarith
    let t := min (ε / 2) (Real.pi / 4)
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have hsin_pos : 0 < 𝒜        t :=
      𝒥                            ht_pos (lt_of_le_of_lt (min_le_right _ _) (by linarith [𝒹          ]))
    refine ⟨t, by rw [abs_of_pos ht_pos]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
    have := hf t
    rw [hM] at this
    nlinarith [sq_pos_of_pos hsin_pos]
  · -- Pick small t with sign opposite to M
    let δ := min (ε / 2) (min (Real.pi / 4) (|M| / (|Ak - Ah| + 1)))
    have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (div_pos (abs_pos.mpr hM) (by positivity)))
    have hδ_lt_eps : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_le_pi4 : δ ≤ Real.pi / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_le_rat : δ ≤ |M| / (|Ak - Ah| + 1) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hsin_pos : 0 < 𝒜        δ :=
      𝒥                            hδ_pos (lt_of_le_of_lt hδ_le_pi4 (by linarith [𝒹          ]))
    have hsin_le : 𝒜        δ ≤ δ := 𝕙           hδ_pos.le
    have hcos_ge : (1 / 2 : ℝ) ≤ 𝒞        δ := by
      have h1 := 𝒾.antitoneOn                    
        (show δ ∈ Set.Icc 0 Real.pi by constructor <;> linarith [𝒹          ])
        (show Real.pi / 3 ∈ Set.Icc 0 Real.pi by constructor <;> linarith [𝒹          ])
        (by linarith [𝒹          ])
      simpa [𝕛                    ] using h1
    have hbound : |Ak - Ah| * 𝒜        δ < |M| := by
      have h1 : δ * (|Ak - Ah| + 1) ≤ |M| := (le_div_iff₀ (by positivity)).mp hδ_le_rat
      nlinarith [abs_nonneg (Ak - Ah)]
    by_cases hMpos : 0 < M
    · refine ⟨-δ, by rw [abs_neg, abs_of_pos hδ_pos]; exact hδ_lt_eps, ?_⟩
      have hsub := hf (-δ)
      rw [𝓍           , 𝓨           ] at hsub
      rw [abs_of_pos hMpos] at hbound
      have h2 : 0 < 2 * M * 𝒞        δ - (Ak - Ah) * 𝒜        δ := by
        have : M ≤ 2 * M * 𝒞        δ := by nlinarith
        have h3 : (Ak - Ah) * 𝒜        δ ≤ |Ak - Ah| * 𝒜        δ := by
          have := le_abs_self (Ak - Ah); nlinarith
        linarith
      have hprod : 0 < 𝒜        δ * (2 * M * 𝒞        δ - (Ak - Ah) * 𝒜        δ) :=
        mul_pos hsin_pos h2
      simp only [𝓨           , 𝓍           ]
      linarith
    · have hMneg : M < 0 := lt_of_le_of_ne (not_lt.mp hMpos) hM
      refine ⟨δ, by rw [abs_of_pos hδ_pos]; exact hδ_lt_eps, ?_⟩
      have hsub := hf δ
      rw [abs_of_neg hMneg] at hbound
      have h1 : (Ak - Ah) * 𝒜        δ ≤ |Ak - Ah| * 𝒜        δ := by
        have := le_abs_self (Ak - Ah); nlinarith
      have h2 : 2 * M * 𝒞        δ + (Ak - Ah) * 𝒜        δ < 0 := by
        have : 2 * M * 𝒞        δ ≤ M := by nlinarith
        linarith
      nlinarith

/-! ### Section 2: 2D Euclidean vector algebra on `Plane` -/

private def det2 (u v : Plane) : ℝ :=
  u 0 * v 1 - u 1 * v 0

private lemma det2_self (u : Plane) : det2 u u = 0 := by
  simp [det2]; ring

private lemma det2_antisymm (u v : Plane) : det2 u v = -det2 v u := by
  simp [det2]; ring

private lemma det2_add_left (u₁ u₂ v : Plane) : det2 (u₁ + u₂) v = det2 u₁ v + det2 u₂ v := by
  simp [det2]; ring

private lemma det2_add_right (u v₁ v₂ : Plane) : det2 u (v₁ + v₂) = det2 u v₁ + det2 u v₂ := by
  simp [det2]; ring

private lemma det2_sub_left (u₁ u₂ v : Plane) : det2 (u₁ - u₂) v = det2 u₁ v - det2 u₂ v := by
  simp [det2]; ring

private lemma det2_sub_right (u v₁ v₂ : Plane) : det2 u (v₁ - v₂) = det2 u v₁ - det2 u v₂ := by
  simp [det2]; ring

private lemma det2_smul_left (c : ℝ) (u v : Plane) : det2 (c • u) v = c * det2 u v := by
  simp [det2]; ring

private lemma det2_smul_right (c : ℝ) (u v : Plane) : det2 u (c • v) = c * det2 u v := by
  simp [det2]; ring

private lemma det2_sum_right {ι : Type*} (s : Finset ι) (u : Plane) (f : ι → Plane) :
    det2 u (∑ i ∈ s, f i) = ∑ i ∈ s, det2 u (f i) := by
  classical
  induction s using 𝕌                   with
  | empty => simp [det2]
  | insert a s ha ih => simp [𝓠                 ha, det2_add_right, ih]

private lemma inner_plane (u v : Plane) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_plane (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [𝓉               , sq_abs]

private lemma plane_ext {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private noncomputable def mkPlane (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

private lemma mkPlane_zero (x y : ℝ) : mkPlane x y 0 = x := rfl
private lemma mkPlane_one (x y : ℝ) : mkPlane x y 1 = y := rfl

private noncomputable def unitVec (θ : ℝ) : Plane :=
  mkPlane (𝒞        θ) (𝒜        θ)

private noncomputable def tangVec (θ : ℝ) : Plane :=
  mkPlane (-𝒜        θ) (𝒞        θ)

private lemma norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  have hsq : ‖unitVec θ‖ ^ 2 = 1 := by
    rw [norm_sq_plane]
    simp only [unitVec, mkPlane_zero, mkPlane_one]
    exact 𝔈                      θ
  nlinarith [norm_nonneg (unitVec θ)]

private lemma norm_tangVec (θ : ℝ) : ‖tangVec θ‖ = 1 := by
  have hsq : ‖tangVec θ‖ ^ 2 = 1 := by
    rw [norm_sq_plane]
    simp only [tangVec, mkPlane_zero, mkPlane_one, neg_sq]
    exact 𝒽                      θ
  nlinarith [norm_nonneg (tangVec θ)]

private lemma inner_unitVec_unitVec (a b : ℝ) :
    ⟪unitVec a, unitVec b⟫ = 𝒞        (b - a) := by
  rw [inner_plane]; simp only [unitVec, mkPlane_zero, mkPlane_one, 𝔧           ]; ring

private lemma inner_unitVec_tangVec (a b : ℝ) :
    ⟪unitVec a, tangVec b⟫ = -𝒜        (b - a) := by
  rw [inner_plane]; simp only [unitVec, tangVec, mkPlane_zero, mkPlane_one, 𝔅           ]; ring

private lemma inner_tangVec_tangVec (a b : ℝ) :
    ⟪tangVec a, tangVec b⟫ = 𝒞        (b - a) := by
  rw [inner_plane]; simp only [tangVec, mkPlane_zero, mkPlane_one, 𝔧           ]; ring

private lemma det2_unitVec_unitVec (a b : ℝ) :
    det2 (unitVec a) (unitVec b) = 𝒜        (b - a) := by
  simp only [det2, unitVec, mkPlane_zero, mkPlane_one, 𝔅           ]; ring

private lemma det2_tangVec_tangVec (a b : ℝ) :
    det2 (tangVec a) (tangVec b) = 𝒜        (b - a) := by
  simp only [det2, tangVec, mkPlane_zero, mkPlane_one, 𝔅           ]; ring

private lemma det2_unitVec_tangVec (a : ℝ) :
    det2 (unitVec a) (tangVec a) = 1 := by
  simp only [det2, unitVec, tangVec, mkPlane_zero, mkPlane_one]
  linarith [𝔈                      a]

private lemma unitVec_add (θ t : ℝ) :
    unitVec (θ + t) = 𝒞        t • unitVec θ + 𝒜        t • tangVec θ := by
  apply plane_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec, tangVec, mkPlane_zero,
      𝔇           ]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec, tangVec, mkPlane_one,
      𝓶           ]; ring

private lemma unitVec_add_two_pi (θ : ℝ) : unitVec (θ + 2 * Real.pi) = unitVec θ := by
  apply plane_ext <;> simp [unitVec, 𝓲                  , 𝓔                  ]

private lemma tangVec_add_two_pi (θ : ℝ) : tangVec (θ + 2 * Real.pi) = tangVec θ := by
  apply plane_ext <;> simp [tangVec, 𝓲                  , 𝓔                  ]

private def toComplex (u : Plane) : ℂ := ⟨u 0, u 1⟩

private lemma toComplex_norm (u : Plane) : ‖toComplex u‖ = ‖u‖ := by
  have h1 : ‖toComplex u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [𝔱              , 𝔴                   ]
    simp [toComplex, sq]
  have h2 := norm_sq_plane u
  nlinarith [norm_nonneg (toComplex u), norm_nonneg u]

private lemma plane_eq_norm_smul_unitVec (u : Plane) :
    u = ‖u‖ • unitVec (𝒬           (toComplex u)) := by
  have hz := 𝓱                                  (toComplex u)
  rw [toComplex_norm, ← 𝓰                 , ← 𝓯                 ] at hz
  have hre := congrArg 𝔥          hz
  have him := congrArg 𝔦          hz
  simp only [𝓩             , 𝓪             , 𝔚             , 𝔛             ,
    𝓙                , 𝓚                , 𝓿           , 𝔀           , mul_zero, sub_zero,
    mul_one, zero_mul, add_zero, zero_add] at hre him
  apply plane_ext
  · simp only [PiLp.smul_apply, smul_eq_mul, unitVec, mkPlane_zero]
    exact hre.symm
  · simp only [PiLp.smul_apply, smul_eq_mul, unitVec, mkPlane_one]
    exact him.symm

private lemma det2_eq_norm_mul_sin_arg (u v : Plane) :
    det2 u v = ‖u‖ * ‖v‖ * 𝒜        (𝒬           (toComplex v) - 𝒬           (toComplex u)) := by
  conv_lhs => rw [plane_eq_norm_smul_unitVec u, plane_eq_norm_smul_unitVec v]
  rw [det2_smul_left, det2_smul_right, det2_unitVec_unitVec]
  ring

private lemma inner_eq_norm_mul_cos_arg (u v : Plane) :
    ⟪u, v⟫ = ‖u‖ * ‖v‖ * 𝒞        (𝒬           (toComplex v) - 𝒬           (toComplex u)) := by
  conv_lhs => rw [plane_eq_norm_smul_unitVec u, plane_eq_norm_smul_unitVec v]
  rw [inner_smul_left, inner_smul_right]
  simp only [conj_trivial, inner_unitVec_unitVec]
  ring

private lemma det2_cramer (u v x : Plane) :
    det2 u v • x = det2 x v • u + det2 u x • v := by
  apply plane_ext <;> simp [det2] <;> ring

private lemma plane_linear_decomp {a b : Plane} (x : Plane) :
    det2 a b • x = det2 x b • a + det2 a x • b :=
  det2_cramer a b x

private lemma convexHull_exclude_of_sep {ι : Type*} (v : ι → Plane) (i : ι) (n : Plane)
    (hsep : ∀ j, j ≠ i → ⟪n, v j⟫ < ⟪n, v i⟫) :
    v i ∉ convexHull ℝ (v '' {j | j ≠ i}) := by
  intro hmem
  have hsub : v '' {j | j ≠ i} ⊆ {x : Plane | ⟪n, x⟫ < ⟪n, v i⟫} := by
    rintro _ ⟨j, hj, rfl⟩
    exact hsep j hj
  have hconv : Convex ℝ {x : Plane | ⟪n, x⟫ < ⟪n, v i⟫} := by
    intro x hx y hy a b ha hb hab
    change ⟪n, x⟫ < ⟪n, v i⟫ at hx
    change ⟪n, y⟫ < ⟪n, v i⟫ at hy
    change ⟪n, a • x + b • y⟫ < ⟪n, v i⟫
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]; linarith
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 := mul_lt_mul_of_pos_left hx hapos
      have h2 := mul_le_mul_of_nonneg_left hy.le hb
      have h3 : a * ⟪n, v i⟫ + b * ⟪n, v i⟫ = ⟪n, v i⟫ := by rw [← add_mul, hab, one_mul]
      linarith
  have hle : ⟪n, v i⟫ < ⟪n, v i⟫ := convexHull_min hsub hconv hmem
  exact lt_irrefl _ hle

private lemma convex_halfplane (u : Plane) (c : ℝ) :
    Convex ℝ {x : Plane | ⟪u, x⟫ ≤ c} := by
  intro x hx y hy a b ha hb hab
  change ⟪u, x⟫ ≤ c at hx
  change ⟪u, y⟫ ≤ c at hy
  change ⟪u, a • x + b • y⟫ ≤ c
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  linarith


/-! ### Section 3: H-representation ⇒ convex polygon, exact Lebesgue area, exact Hausdorff perimeter -/

private noncomputable def turnAngles {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ) (i : Fin m) : ℝ :=
  if i.1 = 0 then θ ⟨0, by omega⟩ + 2 * Real.pi - θ ⟨m - 1, by omega⟩
  else θ i - θ (cprev (by omega) i)

private def ValidTheta {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ) : Prop :=
  ∀ i : Fin m, 0 < turnAngles hm θ i ∧ turnAngles hm θ i < Real.pi

private lemma cprev_val_pos {m : ℕ} (hm : 0 < m) {i : Fin m} (hi : i.1 ≠ 0) :
    (cprev hm i).1 = i.1 - 1 := by
  simp only [cprev]
  have : i.1 + m - 1 = (i.1 - 1) + m := by omega
  rw [this, 𝒯                , 𝒢                (by omega)]

private lemma cprev_zero {m : ℕ} (hm : 0 < m) :
    cprev hm ⟨0, hm⟩ = ⟨m - 1, by omega⟩ := by
  ext; simp only [cprev]; rw [zero_add, 𝒢                (by omega)]

private lemma turnAngles_sum {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ) :
    ∑ i : Fin m, turnAngles hm θ i = 2 * Real.pi := by
  have htel : ∀ k : ℕ, (hk : k < m) →
      ∑ i ∈ 𝒩.filter           (fun j : Fin m => j.1 ≤ k), turnAngles hm θ i =
        θ ⟨k, hk⟩ + 2 * Real.pi - θ ⟨m - 1, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hfilt : 𝒩.filter           (fun j : Fin m => j.1 ≤ 0) = {⟨0, by omega⟩} := by
        ext j; simp only [𝒪                , 𝒦              , true_and, 𝓒                   , Fin.ext_iff]
        omega
      rw [hfilt, 𝔹                   ]
      simp [turnAngles]
    | succ k ih =>
      intro hk
      have hfilt : 𝒩.filter           (fun j : Fin m => j.1 ≤ k + 1) =
          insert ⟨k + 1, hk⟩ (𝒩.filter           (fun j : Fin m => j.1 ≤ k)) := by
        ext j; simp only [𝒪                , 𝒦              , true_and, 𝓌                , Fin.ext_iff]
        omega
      have hnotmem : (⟨k + 1, hk⟩ : Fin m) ∉ 𝒩.filter           (fun j : Fin m => j.1 ≤ k) := by
        simp
      rw [hfilt, 𝓠                 hnotmem, ih (by omega)]
      have hta : turnAngles hm θ ⟨k + 1, hk⟩ = θ ⟨k + 1, hk⟩ - θ ⟨k, by omega⟩ := by
        simp only [turnAngles, 𝔤               , ↓reduceIte]
        congr 2; ext
        rw [cprev_val_pos (by omega) (by simp)]
        simp
      rw [hta]
      ring
  have hall : 𝒩.filter           (fun j : Fin m => j.1 ≤ m - 1) = 𝒩           := by
    ext j; simp; omega
  have := htel (m - 1) (by omega)
  rw [hall] at this
  rw [this]
  ring

private lemma validAngles_of_validTheta {m : ℕ} (hm : 3 ≤ m) {θ : Fin m → ℝ}
    (hθ : ValidTheta hm θ) : ValidAngles (turnAngles hm θ) :=
  ⟨hθ, turnAngles_sum hm θ⟩

private lemma turnAngles_add_const {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ) (t : ℝ) :
    turnAngles hm (fun i => θ i + t) = turnAngles hm θ := by
  ext i
  simp only [turnAngles]
  split_ifs <;> ring

private lemma cos_turnAngles {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ) (i : Fin m) :
    𝒞        (turnAngles hm θ i) = 𝒞        (θ i - θ (cprev (by omega) i)) := by
  simp only [turnAngles]
  split_ifs with h0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
    rw [hi, cprev_zero]
    have hrew : θ ⟨0, by omega⟩ + 2 * Real.pi - θ ⟨m - 1, by omega⟩ =
        (θ ⟨0, by omega⟩ - θ ⟨m - 1, by omega⟩) + 2 * Real.pi := by ring
    rw [hrew, 𝓲                  ]
  · rfl

private lemma sin_turnAngles {m : ℕ} (hm : 3 ≤ m) (θ : Fin m → ℝ) (i : Fin m) :
    𝒜        (turnAngles hm θ i) = 𝒜        (θ i - θ (cprev (by omega) i)) := by
  simp only [turnAngles]
  split_ifs with h0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
    rw [hi, cprev_zero]
    have hrew : θ ⟨0, by omega⟩ + 2 * Real.pi - θ ⟨m - 1, by omega⟩ =
        (θ ⟨0, by omega⟩ - θ ⟨m - 1, by omega⟩) + 2 * Real.pi := by ring
    rw [hrew, 𝓔                  ]
  · rfl

private lemma strictMono_of_validTheta {m : ℕ} (hm : 3 ≤ m) {θ : Fin m → ℝ}
    (hθ : ValidTheta hm θ) : StrictMono θ := by
  have hstep : ∀ k : ℕ, (hk : k + 1 < m) → θ ⟨k, by omega⟩ < θ ⟨k + 1, hk⟩ := by
    intro k hk
    have hpos := (hθ ⟨k + 1, hk⟩).1
    simp only [turnAngles, 𝔤               , ↓reduceIte] at hpos
    have hp : cprev (by omega : 0 < m) ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by
      ext; rw [cprev_val_pos (by omega) (by simp)]; simp
    rw [hp] at hpos
    linarith
  intro a b hab
  have hlt : a.1 < b.1 := hab
  obtain ⟨d, hd⟩ : ∃ d, b.1 = a.1 + d + 1 := ⟨b.1 - a.1 - 1, by omega⟩
  have hind : ∀ d : ℕ, (hbd : a.1 + d + 1 < m) → θ a < θ ⟨a.1 + d + 1, hbd⟩ := by
    intro d
    induction d with
    | zero =>
      intro hbd
      simpa using hstep a.1 hbd
    | succ d ih =>
      intro hbd
      exact lt_trans (ih (by omega)) (hstep (a.1 + d + 1) hbd)
  have hfin := hind d (by omega)
  have hb_eq : (⟨a.1 + d + 1, by omega⟩ : Fin m) = b := Fin.ext hd.symm
  rwa [hb_eq] at hfin

private lemma theta_span_lt_two_pi {m : ℕ} (hm : 3 ≤ m) {θ : Fin m → ℝ}
    (hθ : ValidTheta hm θ) :
    θ ⟨m - 1, by omega⟩ - θ ⟨0, by omega⟩ < 2 * Real.pi := by
  have h0 := (hθ ⟨0, by omega⟩).1
  simp only [turnAngles, ↓reduceIte] at h0
  linarith

private noncomputable def HPoly {m : ℕ} (θ h : Fin m → ℝ) : Set Plane :=
  ⋂ i : Fin m, {x : Plane | ⟪unitVec (θ i), x⟫ ≤ h i}

private noncomputable def cramerVert {m : ℕ} (hm : 3 ≤ m) (θ h : Fin m → ℝ) (i : Fin m) : Plane :=
  (1 / 𝒜        (turnAngles hm θ (cnext (by omega) i))) •
    ((-h i) • tangVec (θ (cnext (by omega) i)) + h (cnext (by omega) i) • tangVec (θ i))

private lemma inner_cramerVert_self {m : ℕ} (hm : 3 ≤ m) {θ : Fin m → ℝ} (hθ : ValidTheta hm θ)
    (h : Fin m → ℝ) (i : Fin m) :
    ⟪unitVec (θ i), cramerVert hm θ h i⟫ = h i := by
  have hs : 𝒜        (turnAngles hm θ (cnext (by omega) i)) ≠ 0 :=
    (𝒥                            (hθ _).1 (hθ _).2).ne'
  simp only [cramerVert, inner_smul_right, inner_add_right, inner_unitVec_tangVec, sub_self,
    𝓣            , neg_zero, mul_zero, add_zero]
  have hsin := sin_turnAngles hm θ (cnext (by omega) i)
  rw [cprev_cnext] at hsin
  rw [← hsin]
  field_simp [hs]

private lemma inner_cramerVert_next {m : ℕ} (hm : 3 ≤ m) {θ : Fin m → ℝ} (hθ : ValidTheta hm θ)
    (h : Fin m → ℝ) (i : Fin m) :
    ⟪unitVec (θ (cnext (by omega) i)), cramerVert hm θ h i⟫ = h (cnext (by omega) i) := by
  have hs : 𝒜        (turnAngles hm θ (cnext (by omega) i)) ≠ 0 :=
    (𝒥                            (hθ _).1 (hθ _).2).ne'
  simp only [cramerVert, inner_smul_right, inner_add_right, inner_unitVec_tangVec, sub_self,
    𝓣            , neg_zero, mul_zero, zero_add]
  have hsin := sin_turnAngles hm θ (cnext (by omega) i)
  rw [cprev_cnext] at hsin
  have hneg : -𝒜        (θ i - θ (cnext (by omega) i)) =
      𝒜        (θ (cnext (by omega) i) - θ i) := by
    rw [← 𝓍           ]; congr 1; ring
  rw [hneg, ← hsin]
  field_simp [hs]

private lemma inner_cramerVert_prev {m : ℕ} (hm : 3 ≤ m) {θ : Fin m → ℝ} (hθ : ValidTheta hm θ)
    (h : Fin m → ℝ) (i : Fin m) :
    ⟪unitVec (θ i), cramerVert hm θ h (cprev (by omega) i)⟫ = h i := by
  have := inner_cramerVert_next hm hθ h (cprev (by omega) i)
  rwa [cnext_cprev] at this

private lemma plane_eq_of_ortho {θ : ℝ} {u v : Plane}
    (h1 : ⟪unitVec θ, u⟫ = ⟪unitVec θ, v⟫) (h2 : ⟪tangVec θ, u⟫ = ⟪tangVec θ, v⟫) : u = v := by
  have h1' : ⟪unitVec θ, u - v⟫ = 0 := by rw [inner_sub_right, h1, sub_self]
  have h2' : ⟪tangVec θ, u - v⟫ = 0 := by rw [inner_sub_right, h2, sub_self]
  rw [inner_plane] at h1' h2'
  simp only [unitVec, tangVec, mkPlane_zero, mkPlane_one, PiLp.sub_apply] at h1' h2'
  have hsc := 𝒽                      θ
  apply plane_ext
  · have : (u 0 - v 0) * (𝒞        θ ^ 2 + 𝒜        θ ^ 2) = 0 := by
      linear_combination 𝒞        θ * h1' - 𝒜        θ * h2'
    nlinarith
  · have : (u 1 - v 1) * (𝒞        θ ^ 2 + 𝒜        θ ^ 2) = 0 := by
      linear_combination 𝒜        θ * h1' + 𝒞        θ * h2'
    nlinarith

private lemma cramerVert_sub_prev {m : ℕ} (hm : 3 ≤ m) {θ : Fin m → ℝ} (hθ : ValidTheta hm θ)
    (h : Fin m → ℝ) (i : Fin m) :
    cramerVert hm θ h i - cramerVert hm θ h (cprev (by omega) i) =
      edgeLen (by omega) (turnAngles hm θ) h i • tangVec (θ i) := by
  apply plane_eq_of_ortho (θ := θ i)
  · simp only [inner_sub_right, inner_cramerVert_self hm hθ h i, inner_cramerVert_prev hm hθ h i,
      sub_self, inner_smul_right, inner_unitVec_tangVec, 𝓣            , neg_zero, mul_zero]
  · rw [inner_smul_right, inner_tangVec_tangVec, sub_self, 𝓋            , mul_one]
    rw [inner_sub_right]
    have hi1 : ⟪tangVec (θ i), cramerVert hm θ h i⟫ =
        (h (cnext (by omega) i) - h i * 𝒞        (turnAngles hm θ (cnext (by omega) i))) /
          𝒜        (turnAngles hm θ (cnext (by omega) i)) := by
      simp only [cramerVert, inner_smul_right, inner_add_right, inner_tangVec_tangVec, sub_self,
        𝓋            , mul_one]
      have hcos := cos_turnAngles hm θ (cnext (by omega) i)
      rw [cprev_cnext] at hcos
      rw [← hcos]
      ring
    have hi2 : ⟪tangVec (θ i), cramerVert hm θ h (cprev (by omega) i)⟫ =
        -(h (cprev (by omega) i) - h i * 𝒞        (turnAngles hm θ i)) /
          𝒜        (turnAngles hm θ i) := by
      simp only [cramerVert, cnext_cprev, inner_smul_right, inner_add_right, inner_tangVec_tangVec,
        sub_self, 𝓋            , mul_one]
      have hcos := cos_turnAngles hm θ i
      have hceq : 𝒞        (θ (cprev (by omega) i) - θ i) = 𝒞        (θ i - θ (cprev (by omega) i)) := by
        rw [← 𝓨           ]; congr 1; ring
      rw [hceq, ← hcos]
      ring
    rw [hi1, hi2]
    unfold edgeLen
    ring

private lemma cramerVert_strict_inner {m : ℕ} (hm : 3 ≤ m) {θ h : Fin m → ℝ}
    (hθ : ValidTheta hm θ) (hL : ∀ j, 0 < edgeLen (by omega) (turnAngles hm θ) h j)
    (i k : Fin m) (hki : k ≠ i) (hkp : k ≠ cprev (by omega) i) :
    ⟪unitVec (θ i), cramerVert hm θ h k⟫ < h i := by
  let arcDiff : Fin m → ℝ := fun j =>
    if i.1 ≤ j.1 then θ j - θ i else θ j + 2 * Real.pi - θ i
  have hmono := strictMono_of_validTheta hm hθ
  have hspan := theta_span_lt_two_pi hm hθ
  have harc_bounds : ∀ j : Fin m, j ≠ i → 0 < arcDiff j ∧ arcDiff j < 2 * Real.pi := by
    intro j hji
    simp only [arcDiff]
    split_ifs with hle
    · have hlt : i < j := lt_of_le_of_ne hle (Ne.symm hji)
      have h1 : θ i < θ j := hmono hlt
      have h2 : θ ⟨0, by omega⟩ ≤ θ i := hmono.monotone (show (⟨0, by omega⟩ : Fin m) ≤ i by change 0 ≤ i.1; omega)
      have h3 : θ j ≤ θ ⟨m - 1, by omega⟩ := hmono.monotone (show j ≤ ⟨m - 1, by omega⟩ by
        change j.1 ≤ m - 1; omega)
      constructor <;> linarith
    · have hlt : j < i := not_le.mp hle
      have h1 : θ j < θ i := hmono hlt
      have h2 : θ ⟨0, by omega⟩ ≤ θ j := hmono.monotone (show (⟨0, by omega⟩ : Fin m) ≤ j by change 0 ≤ j.1; omega)
      have h3 : θ i ≤ θ ⟨m - 1, by omega⟩ := hmono.monotone (show i ≤ ⟨m - 1, by omega⟩ by
        change i.1 ≤ m - 1; omega)
      constructor <;> linarith
  have harc_step : ∀ j : Fin m, j ≠ i →
      arcDiff j = arcDiff (cprev (by omega) j) + turnAngles hm θ j := by
    intro j hji
    by_cases hj0 : j.1 = 0
    · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [hj]
      have hi0 : i.1 ≠ 0 := fun h => hji (Fin.ext (hj0.trans h.symm))
      have hnotle : ¬ i.1 ≤ (⟨0, by omega⟩ : Fin m).1 := by simp; omega
      have hprev : cprev (by omega : 0 < m) ⟨0, by omega⟩ = ⟨m - 1, by omega⟩ := cprev_zero _
      have hle_last : i.1 ≤ m - 1 := by omega
      simp only [arcDiff, hprev, turnAngles, ↓reduceIte, hnotle, hle_last]
      ring
    · have hp_val : (cprev (by omega) j).1 = j.1 - 1 := cprev_val_pos (by omega) hj0
      have hta : turnAngles hm θ j = θ j - θ (cprev (by omega) j) := by
        simp [turnAngles, hj0]
      simp only [arcDiff, hta]
      by_cases hle : i.1 ≤ j.1
      · have hle' : i.1 ≤ (cprev (by omega) j).1 := by
          have : i.1 ≠ j.1 := fun h => hji (Fin.ext h.symm)
          omega
        simp only [hle, hle', ↓reduceIte]; ring
      · have hle' : ¬ i.1 ≤ (cprev (by omega) j).1 := by omega
        simp only [hle, hle', ↓reduceIte]; ring
  have hsin_arc : ∀ j : Fin m, 𝒜        (θ j - θ i) = 𝒜        (arcDiff j) := by
    intro j
    simp only [arcDiff]
    split_ifs
    · rfl
    · have : θ j + 2 * Real.pi - θ i = (θ j - θ i) + 2 * Real.pi := by ring
      rw [this, 𝓔                  ]
  have hstep_inner : ∀ j : Fin m,
      ⟪unitVec (θ i), cramerVert hm θ h j⟫ - ⟪unitVec (θ i), cramerVert hm θ h (cprev (by omega) j)⟫ =
        -edgeLen (by omega) (turnAngles hm θ) h j * 𝒜        (arcDiff j) := by
    intro j
    rw [← inner_sub_right, cramerVert_sub_prev hm hθ h j, inner_smul_right, inner_unitVec_tangVec,
      hsin_arc j]
    ring
  -- Forward step count from i to k (1 ≤ d ≤ m - 2)
  let d : ℕ := (k.1 + m - i.1) % m
  have hiter : ∀ t : ℕ, ((cnext (by omega))^[t] i).1 = (i.1 + t) % m := by
    intro t
    induction t with
    | zero => simp [𝒢                i.2]
    | succ t iht =>
      rw [𝒱                           , cnext]
      simp only
      rw [iht, 𝒸          , 𝓓          , ← 𝒸          , add_assoc]
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    have hkeq : k.1 = i.1 := by
      simp only [d] at hd0
      by_cases hle : i.1 ≤ k.1
      · have : k.1 + m - i.1 = (k.1 - i.1) + m := by omega
        rw [this, 𝒯                , 𝒢                (by omega)] at hd0; omega
      · rw [𝒢                (by omega)] at hd0; omega
    exact hki (Fin.ext hkeq)
  have hd_lt : d < m - 1 := by
    have hd_m : d < m := 𝔗          _ (by omega)
    by_contra hge
    have hdm : d = m - 1 := by omega
    have hkeq : k = cprev (by omega) i := by
      ext
      simp only [cprev]
      simp only [d] at hdm
      by_cases hi0 : i.1 = 0
      · rw [hi0] at hdm ⊢
        have : (k.1 + m - 0) % m = k.1 := by
          rw [𝔩           , 𝒯                , 𝒢                k.2]
        rw [this] at hdm
        rw [hdm, zero_add, 𝒢                (by omega)]
      · have hp : (i.1 + m - 1) % m = i.1 - 1 := by
          have : i.1 + m - 1 = (i.1 - 1) + m := by omega
          rw [this, 𝒯                , 𝒢                (by omega)]
        rw [hp]
        by_cases hle : i.1 ≤ k.1
        · have : (k.1 + m - i.1) % m = k.1 - i.1 := by
            have : k.1 + m - i.1 = (k.1 - i.1) + m := by omega
            rw [this, 𝒯                , 𝒢                (by omega)]
          rw [this] at hdm; omega
        · rw [𝒢                (by omega)] at hdm; omega
    exact hkp hkeq
  have hiter_d : (cnext (by omega))^[d] i = k := by
    ext
    rw [hiter]
    simp only [d]
    rw [𝒸          , 𝓓          , ← 𝒸          ]
    have : i.1 + (k.1 + m - i.1) = k.1 + m := by omega
    rw [this, 𝒯                , 𝒢                k.2]
  have hiter_ne_i : ∀ t : ℕ, 0 < t → t < m → (cnext (by omega))^[t] i ≠ i := by
    intro t ht1 ht2 heq
    have hv := congrArg Fin.val heq
    rw [hiter] at hv
    by_cases hsum : i.1 + t < m
    · rw [𝒢                hsum] at hv; omega
    · have : i.1 + t = (i.1 + t - m) + m := by omega
      rw [this, 𝒯                , 𝒢                (by omega)] at hv; omega
  have harc_mono : ∀ t : ℕ, 1 ≤ t → t + 1 < m →
      arcDiff ((cnext (by omega))^[t] i) < arcDiff ((cnext (by omega))^[t + 1] i) := by
    intro t ht1 ht2
    have hne : (cnext (by omega))^[t + 1] i ≠ i := hiter_ne_i (t + 1) (by omega) ht2
    have hst := harc_step ((cnext (by omega))^[t + 1] i) hne
    have hp : cprev (by omega) ((cnext (by omega))^[t + 1] i) = (cnext (by omega))^[t] i := by
      rw [𝒱                           , cprev_cnext]
    rw [hp] at hst
    linarith [(hθ ((cnext (by omega))^[t + 1] i)).1]
  have harc_le_mono : ∀ s t : ℕ, 1 ≤ s → s ≤ t → t < m →
      arcDiff ((cnext (by omega))^[s] i) ≤ arcDiff ((cnext (by omega))^[t] i) := by
    intro s t hs hst
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hst
    clear hst
    induction e with
    | zero => intro _; exact le_rfl
    | succ e ihe =>
      intro ht
      exact le_trans (ihe (by omega)) (harc_mono (s + e) (by omega) (by omega)).le
  by_cases hle_pi : arcDiff k ≤ Real.pi
  · -- Walk forward from t = 0 to t = d
    have hwalk : ∀ t : ℕ, 1 ≤ t → t ≤ d →
        ⟪unitVec (θ i), cramerVert hm θ h ((cnext (by omega))^[t] i)⟫ < h i := by
      intro t ht1 htd
      induction t with
      | zero => omega
      | succ t iht =>
        have hcur_ne : (cnext (by omega))^[t + 1] i ≠ i := hiter_ne_i (t + 1) (by omega) (by omega)
        have hst := hstep_inner ((cnext (by omega))^[t + 1] i)
        have hp : cprev (by omega) ((cnext (by omega))^[t + 1] i) = (cnext (by omega))^[t] i := by
          rw [𝒱                           , cprev_cnext]
        rw [hp] at hst
        have hpos_arc : 0 < arcDiff ((cnext (by omega))^[t + 1] i) := (harc_bounds _ hcur_ne).1
        have hle_k : arcDiff ((cnext (by omega))^[t + 1] i) ≤ Real.pi := by
          calc arcDiff ((cnext (by omega))^[t + 1] i)
              ≤ arcDiff ((cnext (by omega))^[d] i) := harc_le_mono (t + 1) d (by omega) htd (by omega)
            _ = arcDiff k := by rw [hiter_d]
            _ ≤ Real.pi := hle_pi
        by_cases ht0 : t = 0
        · subst ht0
          simp only [𝔭                    , id_eq] at hst
          rw [inner_cramerVert_self hm hθ h i] at hst
          have harc1 : arcDiff (cnext (by omega) i) = turnAngles hm θ (cnext (by omega) i) := by
            have := harc_step (cnext (by omega) i) (cnext_ne (by omega) i)
            rw [cprev_cnext] at this
            have hi0 : arcDiff i = 0 := by simp [arcDiff]
            linarith
          have hsin_pos : 0 < 𝒜        (arcDiff ((cnext (by omega))^[1] i)) := by
            simp only [𝔮                   , harc1]
            exact 𝒥                            (hθ _).1 (hθ _).2
          have hLpos := hL ((cnext (by omega))^[1] i)
          nlinarith
        · have hsin_nonneg : 0 ≤ 𝒜        (arcDiff ((cnext (by omega))^[t + 1] i)) :=
            𝒰                                  hpos_arc.le hle_k
          have hLpos := hL ((cnext (by omega))^[t + 1] i)
          have hprev_lt := iht (by omega) (by omega)
          nlinarith
    have := hwalk d hd_pos le_rfl
    rwa [hiter_d] at this
  · -- Walk backward from t = m - 1 down to t = d
    have hgt_pi : Real.pi < arcDiff k := not_le.mp hle_pi
    have hwalk_back : ∀ r : ℕ, r ≤ m - 1 - d →
        ⟪unitVec (θ i), cramerVert hm θ h ((cnext (by omega))^[m - 1 - r] i)⟫ ≤ h i ∧
        (1 ≤ r → ⟪unitVec (θ i), cramerVert hm θ h ((cnext (by omega))^[m - 1 - r] i)⟫ < h i) := by
      intro r
      induction r with
      | zero =>
        intro _
        have hlast : (cnext (by omega))^[m - 1] i = cprev (by omega) i := by
          ext
          rw [hiter]
          simp only [cprev]
          congr 1; omega
        rw [𝔩           , hlast, inner_cramerVert_prev hm hθ h i]
        exact ⟨le_rfl, fun h => by omega⟩
      | succ r ihr =>
        intro hr
        have hprev_res := ihr (by omega)
        set idx := m - 1 - r
        have hidx_pos : 0 < idx := by omega
        have hidx_lt : idx < m := by omega
        have hne : (cnext (by omega))^[idx] i ≠ i := hiter_ne_i idx hidx_pos hidx_lt
        have hst := hstep_inner ((cnext (by omega))^[idx] i)
        have hrew : m - 1 - (r + 1) = idx - 1 := by omega
        have hp : cprev (by omega) ((cnext (by omega))^[idx] i) = (cnext (by omega))^[idx - 1] i := by
          have : idx = (idx - 1) + 1 := by omega
          conv_lhs => rw [this, 𝒱                           , cprev_cnext]
        rw [hp] at hst
        have harc_gt : Real.pi < arcDiff ((cnext (by omega))^[idx] i) := by
          calc Real.pi < arcDiff k := hgt_pi
            _ = arcDiff ((cnext (by omega))^[d] i) := by rw [hiter_d]
            _ ≤ arcDiff ((cnext (by omega))^[idx] i) := harc_le_mono d idx hd_pos (by omega) hidx_lt
        have harc_lt : arcDiff ((cnext (by omega))^[idx] i) < 2 * Real.pi := (harc_bounds _ hne).2
        have hsin_neg : 𝒜        (arcDiff ((cnext (by omega))^[idx] i)) < 0 := by
          have := 𝒥                           
            (show 0 < 2 * Real.pi - arcDiff ((cnext (by omega))^[idx] i) by linarith) (by linarith)
          rw [𝓃                  ] at this; linarith
        have hLpos := hL ((cnext (by omega))^[idx] i)
        rw [hrew]
        have hstrict : ⟪unitVec (θ i), cramerVert hm θ h ((cnext (by omega))^[idx - 1] i)⟫ < h i := by
          nlinarith [hprev_res.1]
        exact ⟨hstrict.le, fun _ => hstrict⟩
    have hfinal := (hwalk_back (m - 1 - d) le_rfl).2 (by omega)
    have hsub : m - 1 - (m - 1 - d) = d := by omega
    rw [hsub, hiter_d] at hfinal
    exact hfinal

private lemma cramerVert_le_h {m : ℕ} (hm : 3 ≤ m) {θ h : Fin m → ℝ}
    (hθ : ValidTheta hm θ) (hL : ∀ j, 0 < edgeLen (by omega) (turnAngles hm θ) h j)
    (i k : Fin m) :
    ⟪unitVec (θ i), cramerVert hm θ h k⟫ ≤ h i := by
  by_cases h1 : k = i
  · subst h1; exact (inner_cramerVert_self hm hθ h k).le
  · by_cases h2 : k = cprev (by omega) i
    · subst h2; exact (inner_cramerVert_prev hm hθ h i).le
    · exact (cramerVert_strict_inner hm hθ hL i k h1 h2).le

private lemma cramerVert_convex_pos {m : ℕ} (hm : 3 ≤ m) {θ h : Fin m → ℝ}
    (hθ : ValidTheta hm θ) (hL : ∀ j, 0 < edgeLen (by omega) (turnAngles hm θ) h j)
    (i : Fin m) :
    cramerVert hm θ h i ∉ convexHull ℝ (cramerVert hm θ h '' {k | k ≠ i}) := by
  apply convexHull_exclude_of_sep (cramerVert hm θ h) i
    (unitVec (θ i) + unitVec (θ (cnext (by omega) i)))
  intro k hki
  rw [inner_add_left, inner_add_left,
    inner_cramerVert_self hm hθ h i, inner_cramerVert_next hm hθ h i]
  by_cases hkp : k = cprev (by omega) i
  · have h1 : ⟪unitVec (θ i), cramerVert hm θ h k⟫ ≤ h i := cramerVert_le_h hm hθ hL i k
    have hk_ne_next : k ≠ cnext (by omega) i := by
      rw [hkp]; exact (cnext_ne_cprev hm i).symm
    have hk_ne_prev_next : k ≠ cprev (by omega) (cnext (by omega) i) := by
      rw [cprev_cnext]; exact hki
    have h2 := cramerVert_strict_inner hm hθ hL (cnext (by omega) i) k hk_ne_next hk_ne_prev_next
    linarith
  · have h1 := cramerVert_strict_inner hm hθ hL i k hki hkp
    have h2 : ⟪unitVec (θ (cnext (by omega) i)), cramerVert hm θ h k⟫ ≤ h (cnext (by omega) i) :=
      cramerVert_le_h hm hθ hL _ k
    linarith

private lemma det2_eq_inner_unitVec (u : Plane) (θ : ℝ) :
    det2 u (tangVec θ) = ⟪unitVec θ, u⟫ := by
  rw [inner_plane]
  simp only [det2, unitVec, tangVec, mkPlane_zero, mkPlane_one]
  ring

private lemma cyclic_sign_change {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ)
    (hpos : ∃ i, 0 ≤ f i) (hneg : ∃ j, f j < 0) :
    ∃ i : Fin m, 0 ≤ f (cprev hm i) ∧ f i < 0 := by
  by_contra hall
  push Not at hall
  -- hall : ∀ i, 0 ≤ f (cprev i) → 0 ≤ f i
  obtain ⟨i₀, hi₀⟩ := hpos
  have hiter_nonneg : ∀ t : ℕ, 0 ≤ f ((cnext hm)^[t] i₀) := by
    intro t
    induction t with
    | zero => simpa using hi₀
    | succ t iht =>
      apply hall
      rwa [𝒱                           , cprev_cnext]
  obtain ⟨j, hj⟩ := hneg
  let d : ℕ := (j.1 + m - i₀.1) % m
  have hiter : ∀ t : ℕ, ((cnext hm)^[t] i₀).1 = (i₀.1 + t) % m := by
    intro t
    induction t with
    | zero => simp [𝒢                i₀.2]
    | succ t iht =>
      rw [𝒱                           , cnext]
      simp only
      rw [iht, 𝒸          , 𝓓          , ← 𝒸          , add_assoc]
  have hd : (cnext hm)^[d] i₀ = j := by
    ext; rw [hiter]; simp only [d]
    rw [𝒸          , 𝓓          , ← 𝒸          ]
    have : i₀.1 + (j.1 + m - i₀.1) = j.1 + m := by omega
    rw [this, 𝒯                , 𝒢                j.2]
  have := hiter_nonneg d
  rw [hd] at this
  linarith

private noncomputable def polyCentroid {m : ℕ} (v : Fin m → Plane) : Plane :=
  ((m : ℝ)⁻¹) • ∑ k : Fin m, v k

private lemma sum_sub_polyCentroid {m : ℕ} (hm : 0 < m) (v : Fin m → Plane) :
    ∑ k : Fin m, (v k - polyCentroid v) = 0 := by
  rw [𝒷                     , 𝓏               , 𝓇               , 𝓆               ,
    ← Nat.cast_smul_eq_nsmul ℝ]
  simp only [polyCentroid, smul_smul]
  have hmne : (m : ℝ) ≠ 0 := 𝓼.mpr                (by omega)
  rw [mul_inv_cancel₀ hmne, one_smul, sub_self]

private lemma centroid_strict_inner {m : ℕ} (hm : 3 ≤ m) {θ h : Fin m → ℝ}
    (hθ : ValidTheta hm θ) (hL : ∀ j, 0 < edgeLen (by omega) (turnAngles hm θ) h j)
    (i : Fin m) :
    ⟪unitVec (θ i), polyCentroid (cramerVert hm θ h)⟫ < h i := by
  set v := cramerVert hm θ h
  have hle : ∀ k : Fin m, ⟪unitVec (θ i), v k⟫ ≤ h i := cramerVert_le_h hm hθ hL i
  have hstrict_k : ⟪unitVec (θ i), v (cnext (by omega) i)⟫ < h i :=
    cramerVert_strict_inner hm hθ hL i (cnext (by omega) i) (cnext_ne (by omega) i) (cnext_ne_cprev hm i)
  have hsum_lt : ∑ k : Fin m, ⟪unitVec (θ i), v k⟫ < ∑ _k : Fin m, h i :=
    𝓵                 (fun k _ => hle k) ⟨cnext (by omega) i, 𝒦               _, hstrict_k⟩
  simp only [𝓏               , 𝓇               , 𝓆               , nsmul_eq_mul] at hsum_lt
  have hmpos : (0 : ℝ) < (m : ℝ) := 𝔪.mpr            (by omega)
  rw [polyCentroid, inner_smul_right, inner_sum]
  exact (inv_mul_lt_iff₀ hmpos).mpr hsum_lt

private lemma HPoly_eq_iUnion_triangles_and_convexHull {m : ℕ} (hm : 3 ≤ m) {θ h : Fin m → ℝ}
    (hθ : ValidTheta hm θ) (hL : ∀ j, 0 < edgeLen (by omega) (turnAngles hm θ) h j) :
    let v := cramerVert hm θ h
    let c := polyCentroid v
    HPoly θ h = convexHull ℝ (𝓘         v) ∧
    HPoly θ h = ⋃ i : Fin m, convexHull ℝ ({c, v (cprev (by omega) i), v i} : Set Plane) := by
  intro v c
  have hc_in : c ∈ convexHull ℝ (𝓘         v) := by
    rw [_root_.convexHull_eq]
    have hmne : (m : ℝ) ≠ 0 := 𝓼.mpr                (by omega)
    have hsum1 : ∑ _i : Fin m, (m : ℝ)⁻¹ = 1 := by
      rw [𝓏               , 𝓇               , 𝓆               , nsmul_eq_mul, mul_inv_cancel₀ hmne]
    refine ⟨Fin m, 𝒩          , fun _ => (m : ℝ)⁻¹, v, fun _ _ => by positivity, hsum1,
      fun i _ => 𝓛                  i, ?_⟩
    rw [𝒵                             _ _ hsum1]
    simp only [c, polyCentroid, 𝓻              ]
  have hsub1 : convexHull ℝ (𝓘         v) ⊆ HPoly θ h := by
    have hconv : Convex ℝ (HPoly θ h) := convex_iInter fun i => convex_halfplane (unitVec (θ i)) (h i)
    refine convexHull_min ?_ hconv
    rintro _ ⟨k, rfl⟩
    exact 𝒳.mpr              fun i => cramerVert_le_h hm hθ hL i k
  have hsub2 : (⋃ i : Fin m, convexHull ℝ ({c, v (cprev (by omega) i), v i} : Set Plane)) ⊆
      convexHull ℝ (𝓘         v) := by
    refine Set.iUnion_subset fun i => convexHull_min ?_ (convex_convexHull ℝ _)
    intro x hx
    simp only [𝓜                 , 𝓮                    ] at hx
    rcases hx with rfl | rfl | rfl
    · exact hc_in
    · exact subset_convexHull ℝ _ (𝓛                  _)
    · exact subset_convexHull ℝ _ (𝓛                  _)
  have hsub3 : HPoly θ h ⊆ ⋃ i : Fin m, convexHull ℝ ({c, v (cprev (by omega) i), v i} : Set Plane) := by
    intro x hx
    have hx_le : ∀ i : Fin m, ⟪unitVec (θ i), x⟫ ≤ h i := 𝒳.mp              hx
    have hdet_pos : ∀ i : Fin m, 0 < det2 (v (cprev (by omega) i) - c) (v i - c) := by
      intro i
      have h1 : det2 (v (cprev (by omega) i) - c) (v i - c) =
          det2 (v (cprev (by omega) i) - c) (v i - v (cprev (by omega) i)) := by
        have : v i - c = (v (cprev (by omega) i) - c) + (v i - v (cprev (by omega) i)) := by abel
        rw [this, det2_add_right, det2_self, zero_add]
      rw [h1, cramerVert_sub_prev hm hθ h i, det2_smul_right, det2_eq_inner_unitVec,
        inner_sub_right, inner_cramerVert_prev hm hθ h i]
      exact mul_pos (hL i) (sub_pos.mpr (centroid_strict_inner hm hθ hL i))
    let f : Fin m → ℝ := fun i => det2 (v i - c) (x - c)
    have hsum_f : ∑ i : Fin m, f i = 0 := by
      calc ∑ i : Fin m, f i = ∑ i : Fin m, -det2 (x - c) (v i - c) :=
            𝒲                rfl fun i _ => det2_antisymm _ _
        _ = -∑ i : Fin m, det2 (x - c) (v i - c) := by rw [𝓦                     ]
        _ = -det2 (x - c) (∑ i : Fin m, (v i - c)) := by rw [det2_sum_right]
        _ = -det2 (x - c) 0 := by rw [show (∑ i : Fin m, (v i - c)) = 0 from sum_sub_polyCentroid (by omega) v]
        _ = 0 := by simp [det2]
    have hmem_tri : ∀ i : Fin m, 0 ≤ det2 (v (cprev (by omega) i) - c) (x - c) →
        det2 (v i - c) (x - c) ≤ 0 →
        x ∈ convexHull ℝ ({c, v (cprev (by omega) i), v i} : Set Plane) := by
      intro i h1 h2
      set d := det2 (v (cprev (by omega) i) - c) (v i - c)
      have hd : 0 < d := hdet_pos i
      set lam := det2 (x - c) (v i - c) / d
      set mu := det2 (v (cprev (by omega) i) - c) (x - c) / d
      have hlam : 0 ≤ lam := by
        refine div_nonneg ?_ hd.le
        rw [det2_antisymm]; linarith
      have hmu : 0 ≤ mu := div_nonneg h1 hd.le
      have hdecomp : x - c = lam • (v (cprev (by omega) i) - c) + mu • (v i - c) := by
        have hcr := det2_cramer (v (cprev (by omega) i) - c) (v i - c) (x - c)
        have hdne : d ≠ 0 := hd.ne'
        calc x - c = d⁻¹ • (d • (x - c)) := by rw [inv_smul_smul₀ hdne]
          _ = d⁻¹ • (det2 (x - c) (v i - c) • (v (cprev (by omega) i) - c) +
              det2 (v (cprev (by omega) i) - c) (x - c) • (v i - c)) := by rw [hcr]
          _ = lam • (v (cprev (by omega) i) - c) + mu • (v i - c) := by
              rw [smul_add, smul_smul, smul_smul]; simp [lam, mu, div_eq_inv_mul]
      have hsum_le1 : lam + mu ≤ 1 := by
        have hin := congrArg (fun u => ⟪unitVec (θ i), u⟫) hdecomp
        simp only [v, inner_sub_right, inner_add_right, inner_smul_right,
          inner_cramerVert_prev hm hθ h i, inner_cramerVert_self hm hθ h i] at hin
        have hcpos : 0 < h i - ⟪unitVec (θ i), c⟫ := sub_pos.mpr (centroid_strict_inner hm hθ hL i)
        have hle := hx_le i
        nlinarith
      have hx_eq : x = (1 - lam - mu) • c + lam • v (cprev (by omega) i) + mu • v i := by
        calc x = c + (x - c) := by abel
          _ = c + (lam • (v (cprev (by omega) i) - c) + mu • (v i - c)) := by rw [hdecomp]
          _ = (1 - lam - mu) • c + lam • v (cprev (by omega) i) + mu • v i := by
              rw [smul_sub, smul_sub]; module
      rw [hx_eq]
      have h1_nonneg : 0 ≤ 1 - lam - mu := by linarith
      have hconv_tri := convex_convexHull ℝ ({c, v (cprev (by omega) i), v i} : Set Plane)
      have hc_t : c ∈ convexHull ℝ ({c, v (cprev (by omega) i), v i} : Set Plane) :=
        subset_convexHull ℝ _ (by simp)
      have hp_t : v (cprev (by omega) i) ∈ convexHull ℝ ({c, v (cprev (by omega) i), v i} : Set Plane) :=
        subset_convexHull ℝ _ (by simp)
      have hi_t : v i ∈ convexHull ℝ ({c, v (cprev (by omega) i), v i} : Set Plane) :=
        subset_convexHull ℝ _ (by simp)
      by_cases hlm : lam + mu = 0
      · have hlam0 : lam = 0 := by linarith
        have hmu0 : mu = 0 := by linarith
        simpa [hlam0, hmu0] using hc_t
      · have hlm_pos : 0 < lam + mu := lt_of_le_of_ne (by linarith) (Ne.symm hlm)
        have hseg : (lam / (lam + mu)) • v (cprev (by omega) i) + (mu / (lam + mu)) • v i ∈
            convexHull ℝ ({c, v (cprev (by omega) i), v i} : Set Plane) :=
          hconv_tri hp_t hi_t (div_nonneg hlam hlm_pos.le) (div_nonneg hmu hlm_pos.le)
            (by field_simp [hlm_pos.ne'])
        have hcomb := hconv_tri hc_t hseg h1_nonneg hlm_pos.le (by ring)
        convert hcomb using 1
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hlm_pos.ne',
          mul_div_cancel₀ _ hlm_pos.ne']
        abel
    by_cases hneg : ∃ j : Fin m, f j < 0
    · have hpos : ∃ i : Fin m, 0 ≤ f i := by
        by_contra hall_neg
        push Not at hall_neg
        have : ∑ i : Fin m, f i < 0 :=
          𝔾              (fun i _ => hall_neg i) ⟨⟨0, by omega⟩, 𝒦               _⟩
        linarith
      obtain ⟨i, hi1, hi2⟩ := cyclic_sign_change (by omega) f hpos hneg
      exact 𝓾.mpr              ⟨i, hmem_tri i hi1 hi2.le⟩
    · push Not at hneg
      have hall0 : ∀ i : Fin m, f i = 0 := by
        intro i
        by_contra hne
        have hpos_i : 0 < f i := lt_of_le_of_ne (hneg i) (Ne.symm hne)
        have : 0 < ∑ j : Fin m, f j :=
          𝓧               (fun j _ => hneg j) ⟨i, 𝒦               i, hpos_i⟩
        linarith
      exact 𝓾.mpr              ⟨⟨0, by omega⟩, hmem_tri ⟨0, by omega⟩ (hall0 _).ge (hall0 _).le⟩
  exact ⟨𝓑                   (hsub3.trans hsub2) hsub1,
    𝓑                   hsub3 (hsub2.trans hsub1)⟩

private lemma isConvexPolygon_HPoly {m : ℕ} (hm : 3 ≤ m) {θ h : Fin m → ℝ}
    (hθ : ValidTheta hm θ) (hL : ∀ j, 0 < edgeLen (by omega) (turnAngles hm θ) h j) :
    IsConvexPolygon m (HPoly θ h) :=
  ⟨cramerVert hm θ h, cramerVert_convex_pos hm hθ hL,
    (HPoly_eq_iUnion_triangles_and_convexHull hm hθ hL).1⟩

/-! #### Exact 2D Lebesgue area of `HPoly θ h` -/

private def stdTriangle : Set Plane :=
  {p : Plane | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}

private lemma measurableSet_stdTriangle : MeasurableSet stdTriangle := by
  have hc0 : Continuous (fun p : Plane => p 0) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
  have hc1 : Continuous (fun p : Plane => p 1) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
  exact (measurableSet_le measurable_const hc0.measurable).inter
    ((measurableSet_le measurable_const hc1.measurable).inter
      (measurableSet_le (hc0.add hc1).measurable measurable_const))

private lemma volume_image_add_left (a : Plane) (s : Set Plane) :
    volume ((fun y => a + y) '' s) = volume s := by
  have hpre : (fun y => a + y) '' s = (fun y => -a + y) ⁻¹' s := by
    ext x
    simp only [𝓳            , 𝔡               ]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa [add_comm] using hy
    · intro hx; exact ⟨-a + x, hx, by abel⟩
  rw [hpre, 𝔬                                 ]

private lemma volume_affine_line_zero (a d : Plane) :
    volume {x : Plane | ∃ t : ℝ, x = a + t • d} = 0 := by
  have hsub : {x : Plane | ∃ t : ℝ, x = a + t • d} = (fun y => a + y) '' (Submodule.span ℝ ({d} : Set Plane) : Set Plane) := by
    ext x
    simp only [𝓁                , 𝓳            , SetLike.mem_coe, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨t • d, ⟨t, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
  rw [hsub, volume_image_add_left]
  refine Measure.addHaar_submodule volume _ ?_
  intro htop
  have hdim : Module.finrank ℝ (Submodule.span ℝ ({d} : Set Plane)) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℝ) ({d} : Set Plane)
  rw [htop, finrank_top] at hdim
  have h2 : Module.finrank ℝ Plane = 2 := by simp [Plane]
  omega

private lemma volume_stdTriangle : volume stdTriangle = 𝒶              (1 / 2) := by
  let S : Set Plane := {p : Plane | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1}
  let T1 : Set Plane := {p : Plane | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1 ∧ 1 ≤ p 0 + p 1}
  have hS_vol : volume S = 1 := by
    let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      (𝔫                                           ℝ).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
    have hpre : e ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) = S := by
      ext p
      simp only [𝔡               , Set.mem_prod, Set.mem_Icc, S, 𝓁                , e,
        MeasurableEquiv.coe_trans, 𝓈                  , MeasurableEquiv.finTwoArrow_apply,
        MeasurableEquiv.toLp_symm_apply]
      tauto
    rw [← hpre, hmp.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
      Measure.prod_prod, 𝕖              , sub_zero, 𝔊                 , one_mul]
  have hS_eq : S = stdTriangle ∪ T1 := by
    ext p
    simp only [S, stdTriangle, T1, Set.mem_union, 𝓁                ]
    constructor
    · intro ⟨h0, h1, h2, h3⟩
      rcases le_total (p 0 + p 1) 1 with h | h
      · exact Or.inl ⟨h0, h2, h⟩
      · exact Or.inr ⟨h0, h1, h2, h3, h⟩
    · rintro (⟨h0, h2, hle⟩ | ⟨h0, h1, h2, h3, _⟩)
      · exact ⟨h0, by linarith, h2, by linarith⟩
      · exact ⟨h0, h1, h2, h3⟩
  have hT1_eq : T1 = (fun x => mkPlane 1 1 + x) '' ((fun x : Plane => -x) '' stdTriangle) := by
    ext p
    simp only [T1, stdTriangle, 𝓳            , 𝓁                ]
    constructor
    · intro ⟨h0, h1, h2, h3, hge⟩
      refine ⟨-mkPlane (1 - p 0) (1 - p 1), ⟨mkPlane (1 - p 0) (1 - p 1),
        ⟨by simp [mkPlane_zero]; linarith, by simp [mkPlane_one]; linarith,
         by simp [mkPlane_zero, mkPlane_one]; linarith⟩, rfl⟩, ?_⟩
      apply plane_ext <;> simp [mkPlane_zero, mkPlane_one]
    · rintro ⟨_, ⟨q, ⟨h0, h1, hle⟩, rfl⟩, rfl⟩
      simp only [PiLp.add_apply, PiLp.neg_apply, mkPlane_zero, mkPlane_one]
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hT1_vol : volume T1 = volume stdTriangle := by
    rw [hT1_eq, volume_image_add_left]
    have hneg : (fun x : Plane => -x) = ((-LinearMap.id : Plane →ₗ[ℝ] Plane)) := rfl
    rw [hneg, Measure.addHaar_image_linearMap]
    have hdet : LinearMap.det (-LinearMap.id : Plane →ₗ[ℝ] Plane) = 1 := by
      let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      rw [← LinearMap.det_toMatrix b2, 𝔏                 ]
      simp [b2, LinearMap.toMatrix_apply]
    rw [hdet, abs_one, 𝔊                 , one_mul]
  have hinter_zero : volume (stdTriangle ∩ T1) = 0 := by
    refine measure_mono_null ?_ (volume_affine_line_zero (mkPlane 1 0) (mkPlane (-1) 1))
    intro p ⟨⟨_, _, hle⟩, ⟨_, _, _, _, hge⟩⟩
    refine ⟨p 1, ?_⟩
    apply plane_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPlane_zero]; linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPlane_one]; ring
  have hT1_meas : MeasurableSet T1 := by
    have hc0 : Continuous (fun p : Plane => p 0) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
    have hc1 : Continuous (fun p : Plane => p 1) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
    exact (measurableSet_le measurable_const hc0.measurable).inter
      ((measurableSet_le hc0.measurable measurable_const).inter
        ((measurableSet_le measurable_const hc1.measurable).inter
          ((measurableSet_le hc1.measurable measurable_const).inter
            (measurableSet_le measurable_const (hc0.add hc1).measurable))))
  have hadd : volume (stdTriangle ∪ T1) = volume stdTriangle + volume T1 :=
    measure_union₀ hT1_meas.nullMeasurableSet hinter_zero
  rw [← hS_eq, hS_vol, hT1_vol] at hadd
  have h2 : (2 : ℝ≥0∞) * volume stdTriangle = 1 := by
    rw [two_mul]; exact hadd.symm
  have hhalf : (2 : ℝ≥0∞) * 𝒶              (1 / 2) = 1 := by
    rw [show (2 : ℝ≥0∞) = 𝒶              2 by norm_num, ← 𝔍                  (by norm_num)]
    norm_num
  have hne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hnetop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  exact (𝔰                     hne0 hnetop).mp (h2.trans hhalf.symm)

private lemma volume_triangle_plane (c a b : Plane) :
    volume (convexHull ℝ ({c, a, b} : Set Plane)) =
      𝒶              ((1 / 2) * |det2 (a - c) (b - c)|) := by
  let L : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p => p 0 • (a - c) + p 1 • (b - c)
      map_add' := fun p q => by
        simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun r p => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, smul_add] }
  have himg : convexHull ℝ ({c, a, b} : Set Plane) = (fun x => c + x) '' (L '' stdTriangle) := by
    ext x
    constructor
    · intro hx
      have hconv : Convex ℝ ((fun y => c + y) '' (L '' stdTriangle)) := by
        have hst : Convex ℝ stdTriangle := by
          intro p hp q hq r s hr hs hrs
          simp only [stdTriangle, 𝓁                , PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
          refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
        exact (hst.linear_image L).translate c
      refine convexHull_min ?_ hconv hx
      intro y hy
      simp only [𝓜                 , 𝓮                    ] at hy
      rcases hy with hy | hy | hy
      · rw [hy]; refine ⟨0, ⟨0, ⟨by simp, by simp, by simp⟩, by simp [L]⟩, by simp⟩
      · rw [hy]; refine ⟨a - c, ⟨mkPlane 1 0, ⟨by simp [mkPlane_zero], by simp [mkPlane_one],
          by simp [mkPlane_zero, mkPlane_one]⟩, by simp [L, mkPlane_zero, mkPlane_one]⟩, by abel⟩
      · rw [hy]; refine ⟨b - c, ⟨mkPlane 0 1, ⟨by simp [mkPlane_zero], by simp [mkPlane_one],
          by simp [mkPlane_zero, mkPlane_one]⟩, by simp [L, mkPlane_zero, mkPlane_one]⟩, by abel⟩
    · rintro ⟨_, ⟨p, ⟨hp0, hp1, hple⟩, rfl⟩, rfl⟩
      have hconv := convex_convexHull ℝ ({c, a, b} : Set Plane)
      have hc_m : c ∈ convexHull ℝ ({c, a, b} : Set Plane) := subset_convexHull ℝ _ (by simp)
      have ha_m : a ∈ convexHull ℝ ({c, a, b} : Set Plane) := subset_convexHull ℝ _ (by simp)
      have hb_m : b ∈ convexHull ℝ ({c, a, b} : Set Plane) := subset_convexHull ℝ _ (by simp)
      have hrew : (fun x => c + x) (L p) = (1 - p 0 - p 1) • c + p 0 • a + p 1 • b := by
        simp only [L, LinearMap.coe_mk, AddHom.coe_mk, smul_sub]; module
      rw [hrew]
      by_cases hp01 : p 0 + p 1 = 0
      · have h0 : p 0 = 0 := by linarith
        have h1 : p 1 = 0 := by linarith
        simpa [h0, h1] using hc_m
      · have hpos : 0 < p 0 + p 1 := lt_of_le_of_ne (by linarith) (Ne.symm hp01)
        have hseg := hconv ha_m hb_m (div_nonneg hp0 hpos.le) (div_nonneg hp1 hpos.le)
          (by field_simp [hpos.ne'])
        have hcomb := hconv hc_m hseg (a := 1 - (p 0 + p 1)) (b := p 0 + p 1) (by linarith) hpos.le (by ring)
        convert hcomb using 1
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
          mul_div_cancel₀ _ hpos.ne', ← add_assoc, sub_sub]
  have hdet : LinearMap.det L = det2 (a - c) (b - c) := by
    let b2 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b2, 𝔏                 ]
    have h00 : LinearMap.toMatrix b2 b2 L 0 0 = (a - c) 0 := by
      simp [b2, LinearMap.toMatrix_apply, L]
    have h10 : LinearMap.toMatrix b2 b2 L 1 0 = (a - c) 1 := by
      simp [b2, LinearMap.toMatrix_apply, L]
    have h01 : LinearMap.toMatrix b2 b2 L 0 1 = (b - c) 0 := by
      simp [b2, LinearMap.toMatrix_apply, L]
    have h11 : LinearMap.toMatrix b2 b2 L 1 1 = (b - c) 1 := by
      simp [b2, LinearMap.toMatrix_apply, L]
    rw [h00, h10, h01, h11, det2]
    ring
  rw [himg, volume_image_add_left, Measure.addHaar_image_linearMap, hdet, volume_stdTriangle,
    ← 𝔍                  (abs_nonneg _), mul_comm]

private lemma sum_edgeLen_unitVec_eq_zero {m : ℕ} (hm : 3 ≤ m) {θ h : Fin m → ℝ}
    (hθ : ValidTheta hm θ) :
    ∑ i : Fin m, edgeLen (by omega) (turnAngles hm θ) h i • unitVec (θ i) = 0 := by
  have hsum_tang : ∑ i : Fin m, edgeLen (by omega) (turnAngles hm θ) h i • tangVec (θ i) = 0 := by
    have h1 : ∀ i : Fin m, edgeLen (by omega) (turnAngles hm θ) h i • tangVec (θ i) =
        cramerVert hm θ h i - cramerVert hm θ h (cprev (by omega) i) :=
      fun i => (cramerVert_sub_prev hm hθ h i).symm
    simp_rw [h1, 𝒷                     ]
    have hshift : ∑ i : Fin m, cramerVert hm θ h (cprev (by omega) i) =
        ∑ i : Fin m, cramerVert hm θ h i :=
      Equiv.sum_comp (cnextEquiv (by omega)).symm (cramerVert hm θ h)
    rw [hshift, sub_self]
  have h0 := congrArg (fun u : Plane => u 0) hsum_tang
  have h1 := congrArg (fun u : Plane => u 1) hsum_tang
  simp only [PiLp.zero_apply] at h0 h1
  have h0' : ∑ i : Fin m, edgeLen (by omega) (turnAngles hm θ) h i * (-𝒜        (θ i)) = 0 := by
    simpa [tangVec, mkPlane_zero] using h0
  have h1' : ∑ i : Fin m, edgeLen (by omega) (turnAngles hm θ) h i * 𝒞        (θ i) = 0 := by
    simpa [tangVec, mkPlane_one] using h1
  apply plane_ext
  · simpa [unitVec, mkPlane_zero] using h1'
  · have : ∑ i : Fin m, edgeLen (by omega) (turnAngles hm θ) h i * 𝒜        (θ i) = 0 := by
      have : -(∑ i : Fin m, edgeLen (by omega) (turnAngles hm θ) h i * 𝒜        (θ i)) = 0 := by
        rw [← 𝓦                     ]
        simpa [mul_neg] using h0'
      linarith
    simpa [unitVec, mkPlane_one] using this

private lemma volume_HPoly {m : ℕ} (hm : 3 ≤ m) {θ h : Fin m → ℝ}
    (hθ : ValidTheta hm θ) (hL : ∀ j, 0 < edgeLen (by omega) (turnAngles hm θ) h j) :
    volume (HPoly θ h) = 𝒶              (polyArea (by omega) (turnAngles hm θ) h) := by
  set v := cramerVert hm θ h
  set c := polyCentroid v
  set T : Fin m → Set Plane := fun i => convexHull ℝ ({c, v (cprev (by omega) i), v i} : Set Plane)
  have hU : HPoly θ h = ⋃ i ∈ (𝒩           : Finset (Fin m)), T i := by
    simpa using (HPoly_eq_iUnion_triangles_and_convexHull hm hθ hL).2
  have hT_meas : ∀ i : Fin m, NullMeasurableSet (T i) volume := by
    intro i
    have hfin : ({c, v (cprev (by omega) i), v i} : Set Plane).Finite :=
      ((Set.finite_singleton _).insert _).insert _
    have hcomp : IsCompact (T i) := hfin.isCompact_convexHull ℝ
    exact hcomp.isClosed.measurableSet.nullMeasurableSet
  -- Define strict interior sector T_open i and show T i \ T_open i has volume 0 and T_open i are pairwise disjoint
  let Topen : Fin m → Set Plane := fun i =>
    {x : Plane | ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b < 1 ∧
      x = c + a • (v (cprev (by omega) i) - c) + b • (v i - c)}
  have hdiff_null : ∀ i : Fin m, volume (T i \ Topen i) = 0 := by
    intro i
    have hsub : T i \ Topen i ⊆
        {x : Plane | ∃ t : ℝ, x = c + t • (v (cprev (by omega) i) - c)} ∪
        {x : Plane | ∃ t : ℝ, x = c + t • (v i - c)} ∪
        {x : Plane | ∃ t : ℝ, x = v (cprev (by omega) i) + t • (v i - v (cprev (by omega) i))} := by
      intro x ⟨hxT, hxnot⟩
      -- Write x in terms of c, v(cprev i), v i using det2_cramer
      have hdet : 0 < det2 (v (cprev (by omega) i) - c) (v i - c) := by
        have h1 : det2 (v (cprev (by omega) i) - c) (v i - c) =
            det2 (v (cprev (by omega) i) - c) (v i - v (cprev (by omega) i)) := by
          have : v i - c = (v (cprev (by omega) i) - c) + (v i - v (cprev (by omega) i)) := by abel
          rw [this, det2_add_right, det2_self, zero_add]
        rw [h1, cramerVert_sub_prev hm hθ h i, det2_smul_right, det2_eq_inner_unitVec,
          inner_sub_right, inner_cramerVert_prev hm hθ h i]
        exact mul_pos (hL i) (sub_pos.mpr (centroid_strict_inner hm hθ hL i))
      -- Every x ∈ T i has a, b ≥ 0, a + b ≤ 1
      have hab : ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧
          x = c + a • (v (cprev (by omega) i) - c) + b • (v i - c) := by
        let S' : Set Plane := {y | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧
          y = c + a • (v (cprev (by omega) i) - c) + b • (v i - c)}
        have hconvS' : Convex ℝ S' := by
          rintro y₁ ⟨a₁, b₁, ha₁, hb₁, hab₁, rfl⟩ y₂ ⟨a₂, b₂, ha₂, hb₂, hab₂, rfl⟩ r s hr hs hrs
          refine ⟨r * a₁ + s * a₂, r * b₁ + s * b₂, by nlinarith, by nlinarith, by nlinarith, ?_⟩
          have hc1 : c = (r + s) • c := by rw [hrs, one_smul]
          calc r • (c + a₁ • (v (cprev (by omega) i) - c) + b₁ • (v i - c)) +
                s • (c + a₂ • (v (cprev (by omega) i) - c) + b₂ • (v i - c))
              = (r + s) • c + (r * a₁ + s * a₂) • (v (cprev (by omega) i) - c) +
                (r * b₁ + s * b₂) • (v i - c) := by module
            _ = c + (r * a₁ + s * a₂) • (v (cprev (by omega) i) - c) +
                (r * b₁ + s * b₂) • (v i - c) := by rw [← hc1]
        refine convexHull_min ?_ hconvS' hxT
        intro y hy
        simp only [𝓜                 , 𝓮                    ] at hy
        rcases hy with rfl | rfl | rfl
        · exact ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩
        · exact ⟨1, 0, by norm_num, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 1, le_rfl, by norm_num, by norm_num, by simp⟩
      obtain ⟨a, b, ha, hb, hle, hxeq⟩ := hab
      by_cases ha0 : a = 0
      · exact Or.inl (Or.inr ⟨b, by rw [hxeq, ha0, zero_smul, add_zero]⟩)
      · by_cases hb0 : b = 0
        · exact Or.inl (Or.inl ⟨a, by rw [hxeq, hb0, zero_smul, add_zero]⟩)
        · by_cases hsum1 : a + b = 1
          · refine Or.inr ⟨b, ?_⟩
            rw [hxeq]
            have : a = 1 - b := by linarith
            rw [this]; module
          · exfalso
            exact hxnot ⟨a, b, lt_of_le_of_ne ha (Ne.symm ha0), lt_of_le_of_ne hb (Ne.symm hb0),
              lt_of_le_of_ne hle hsum1, hxeq⟩
    refine measure_mono_null hsub ?_
    exact measure_union_null (measure_union_null (volume_affine_line_zero _ _)
      (volume_affine_line_zero _ _)) (volume_affine_line_zero _ _)
  have hdisj_open : ∀ i j : Fin m, i ≠ j → Disjoint (Topen i) (Topen j) := by
    intro i j hij
    rw [𝔜                ]
    rintro x ⟨a, b, ha, hb, _, hxi⟩ ⟨a', b', ha', hb', _, hxj⟩
    have hray : ∀ (idx : Fin m) (u w : ℝ), 0 < u → 0 < w →
        x = c + u • (v (cprev (by omega) idx) - c) + w • (v idx - c) →
        let y := c + (u + w)⁻¹ • (x - c)
        ⟪unitVec (θ idx), y⟫ = h idx ∧ ∀ k : Fin m, k ≠ idx → ⟪unitVec (θ k), y⟫ < h k := by
      intro idx u w hu hw hxe y
      have hy_eq : y = (u / (u + w)) • v (cprev (by omega) idx) + (w / (u + w)) • v idx := by
        have hpos : 0 < u + w := by linarith
        have hxc : x - c = u • (v (cprev (by omega) idx) - c) + w • (v idx - c) := by rw [hxe]; abel
        have hsum1 : u / (u + w) + w / (u + w) = 1 := by field_simp [hpos.ne']
        have hc_cancel : c = (u / (u + w) + w / (u + w)) • c := by rw [hsum1, one_smul]
        calc y = c + (u + w)⁻¹ • (u • (v (cprev (by omega) idx) - c) + w • (v idx - c)) := by
                simp only [y, hxc]
          _ = (u / (u + w) + w / (u + w)) • c + (u / (u + w)) • (v (cprev (by omega) idx) - c) +
              (w / (u + w)) • (v idx - c) := by
                conv_lhs => arg 1; rw [hc_cancel]
                rw [smul_add, smul_smul, smul_smul, ← add_assoc]
                simp only [div_eq_inv_mul]
          _ = (u / (u + w)) • v (cprev (by omega) idx) + (w / (u + w)) • v idx := by module
      constructor
      · rw [hy_eq, inner_add_right, inner_smul_right, inner_smul_right,
          inner_cramerVert_prev hm hθ h idx, inner_cramerVert_self hm hθ h idx]
        have hpos : 0 < u + w := by linarith
        field_simp [hpos.ne']
      · intro k hkidx
        rw [hy_eq, inner_add_right, inner_smul_right, inner_smul_right]
        have hpos : 0 < u + w := by linarith
        have hle1 : ⟪unitVec (θ k), v (cprev (by omega) idx)⟫ ≤ h k := cramerVert_le_h hm hθ hL k _
        have hle2 : ⟪unitVec (θ k), v idx⟫ ≤ h k := cramerVert_le_h hm hθ hL k _
        have hstrict : ⟪unitVec (θ k), v (cprev (by omega) idx)⟫ < h k ∨
            ⟪unitVec (θ k), v idx⟫ < h k := by
          by_cases h1 : idx = k
          · exact absurd h1.symm hkidx
          · by_cases h2 : idx = cprev (by omega) k
            · left
              apply cramerVert_strict_inner hm hθ hL k (cprev (by omega) idx)
              · intro heq
                have := congrArg (cnext (by omega)) heq
                rw [cnext_cprev] at this
                rw [h2] at this
                exact cnext_ne_cprev hm k this.symm
              · intro heq
                have := congrArg (cnext (by omega)) heq
                rw [cnext_cprev, cnext_cprev] at this
                exact hkidx this.symm
            · right
              exact cramerVert_strict_inner hm hθ hL k idx h1 h2
        have hwu : u / (u + w) > 0 := div_pos hu hpos
        have hww : w / (u + w) > 0 := div_pos hw hpos
        have hsum1 : u / (u + w) + w / (u + w) = 1 := by field_simp [hpos.ne']
        have hhk : u / (u + w) * h k + w / (u + w) * h k = h k := by
          rw [← add_mul, hsum1, one_mul]
        rcases hstrict with hs | hs
        · have h1 := mul_lt_mul_of_pos_left hs hwu
          have h2 := mul_le_mul_of_nonneg_left hle2 hww.le
          linarith
        · have h1 := mul_le_mul_of_nonneg_left hle1 hwu.le
          have h2 := mul_lt_mul_of_pos_left hs hww
          linarith
    obtain ⟨hyi_eq, hyi_lt⟩ := hray i a b ha hb hxi
    obtain ⟨hyj_eq, hyj_lt⟩ := hray j a' b' ha' hb' hxj
    have hci : 0 < h i - ⟪unitVec (θ i), c⟫ := sub_pos.mpr (centroid_strict_inner hm hθ hL i)
    have hcj : 0 < h j - ⟪unitVec (θ j), c⟫ := sub_pos.mpr (centroid_strict_inner hm hθ hL j)
    have h1 : (a + b)⁻¹ * ⟪unitVec (θ i), x - c⟫ = h i - ⟪unitVec (θ i), c⟫ := by
      have := hyi_eq; rw [inner_add_right, inner_smul_right] at this; linarith
    have h2 : (a' + b')⁻¹ * ⟪unitVec (θ i), x - c⟫ < h i - ⟪unitVec (θ i), c⟫ := by
      have := hyj_lt i hij; rw [inner_add_right, inner_smul_right] at this; linarith
    have h3 : (a' + b')⁻¹ * ⟪unitVec (θ j), x - c⟫ = h j - ⟪unitVec (θ j), c⟫ := by
      have := hyj_eq; rw [inner_add_right, inner_smul_right] at this; linarith
    have h4 : (a + b)⁻¹ * ⟪unitVec (θ j), x - c⟫ < h j - ⟪unitVec (θ j), c⟫ := by
      have := hyi_lt j hij.symm; rw [inner_add_right, inner_smul_right] at this; linarith
    have hab_pos : 0 < (a + b)⁻¹ := inv_pos.mpr (by linarith)
    have hab'_pos : 0 < (a' + b')⁻¹ := inv_pos.mpr (by linarith)
    have hxi_pos : 0 < ⟪unitVec (θ i), x - c⟫ := by nlinarith
    have hxj_pos : 0 < ⟪unitVec (θ j), x - c⟫ := by nlinarith
    have hlt1 : (a' + b')⁻¹ < (a + b)⁻¹ := by nlinarith
    have hlt2 : (a + b)⁻¹ < (a' + b')⁻¹ := by nlinarith
    linarith
  have haedisj : 𝔨            (𝒩           : Finset (Fin m)) (fun i j => AEDisjoint volume (T i) (T j)) := by
    intro i _ j _ hij
    rw [AEDisjoint]
    refine measure_mono_null ?_ (measure_union_null (hdiff_null i) (hdiff_null j))
    intro x ⟨hxi, hxj⟩
    by_cases hoi : x ∈ Topen i
    · by_cases hoj : x ∈ Topen j
      · exact False.elim ((𝔜.mp                 (hdisj_open i j hij)) hoi hoj)
      · exact Or.inr ⟨hxj, hoj⟩
    · exact Or.inl ⟨hxi, hoi⟩
  rw [hU, measure_biUnion_finset₀ haedisj (fun i _ => hT_meas i)]
  have hvol_i : ∀ i : Fin m,
      volume (T i) = 𝒶              ((1 / 2) * (h i - ⟪unitVec (θ i), c⟫) *
        edgeLen (by omega) (turnAngles hm θ) h i) := by
    intro i
    rw [volume_triangle_plane]
    have hdet : det2 (v (cprev (by omega) i) - c) (v i - c) =
        (h i - ⟪unitVec (θ i), c⟫) * edgeLen (by omega) (turnAngles hm θ) h i := by
      have h1 : det2 (v (cprev (by omega) i) - c) (v i - c) =
          det2 (v (cprev (by omega) i) - c) (v i - v (cprev (by omega) i)) := by
        have : v i - c = (v (cprev (by omega) i) - c) + (v i - v (cprev (by omega) i)) := by abel
        rw [this, det2_add_right, det2_self, zero_add]
      rw [h1, cramerVert_sub_prev hm hθ h i, det2_smul_right, det2_eq_inner_unitVec,
        inner_sub_right, inner_cramerVert_prev hm hθ h i]
      ring
    rw [hdet, abs_of_pos (mul_pos (sub_pos.mpr (centroid_strict_inner hm hθ hL i)) (hL i))]
    congr 1; ring
  simp_rw [hvol_i]
  rw [← 𝓹                            (fun i _ => by
    have h1 := sub_pos.mpr (centroid_strict_inner hm hθ hL i)
    have h2 := hL i
    positivity)]
  congr 1
  have hsum_zero : ∑ i : Fin m, ⟪unitVec (θ i), c⟫ * edgeLen (by omega) (turnAngles hm θ) h i = 0 := by
    have h1 : ∑ i : Fin m, ⟪unitVec (θ i), c⟫ * edgeLen (by omega) (turnAngles hm θ) h i =
        ⟪∑ i : Fin m, edgeLen (by omega) (turnAngles hm θ) h i • unitVec (θ i), c⟫ := by
      rw [sum_inner]
      refine 𝒲                rfl fun i _ => ?_
      rw [inner_smul_left, conj_trivial, mul_comm]
    rw [h1, sum_edgeLen_unitVec_eq_zero hm hθ, inner_zero_left]
  unfold polyArea
  have hrew : ∀ i : Fin m, (1 / 2) * (h i - ⟪unitVec (θ i), c⟫) * edgeLen (by omega) (turnAngles hm θ) h i =
      (1 / 2) * (h i * edgeLen (by omega) (turnAngles hm θ) h i) -
        (1 / 2) * (⟪unitVec (θ i), c⟫ * edgeLen (by omega) (turnAngles hm θ) h i) := by
    intro i; ring
  simp_rw [hrew, 𝒷                     , ← 𝓫             , hsum_zero]
  ring

private lemma polyArea_pos_of_valid {m : ℕ} (hm : 3 ≤ m) {θ h : Fin m → ℝ}
    (hθ : ValidTheta hm θ) (hL : ∀ j, 0 < edgeLen (by omega) (turnAngles hm θ) h j) :
    0 < polyArea (by omega) (turnAngles hm θ) h := by
  set c := polyCentroid (cramerVert hm θ h)
  have hsum_zero : ∑ i : Fin m, ⟪unitVec (θ i), c⟫ * edgeLen (by omega) (turnAngles hm θ) h i = 0 := by
    have h1 : ∑ i : Fin m, ⟪unitVec (θ i), c⟫ * edgeLen (by omega) (turnAngles hm θ) h i =
        ⟪∑ i : Fin m, edgeLen (by omega) (turnAngles hm θ) h i • unitVec (θ i), c⟫ := by
      rw [sum_inner]
      refine 𝒲                rfl fun i _ => ?_
      rw [inner_smul_left, conj_trivial, mul_comm]
    rw [h1, sum_edgeLen_unitVec_eq_zero hm hθ, inner_zero_left]
  have heq : polyArea (by omega) (turnAngles hm θ) h =
      (1 / 2) * ∑ i : Fin m, (h i - ⟪unitVec (θ i), c⟫) * edgeLen (by omega) (turnAngles hm θ) h i := by
    unfold polyArea
    simp_rw [sub_mul, 𝒷                     , hsum_zero, sub_zero]
  rw [heq]
  have hpos : 0 < ∑ i : Fin m, (h i - ⟪unitVec (θ i), c⟫) * edgeLen (by omega) (turnAngles hm θ) h i :=
    𝔟              (fun i _ => mul_pos (sub_pos.mpr (centroid_strict_inner hm hθ hL i)) (hL i))
      ⟨⟨0, by omega⟩, 𝒦               _⟩
  linarith

/-! #### Exact 1D Hausdorff perimeter of `HPoly θ h` -/

private lemma hausdorffMeasure_one_subsingleton {s : Set Plane} (hs : s.Subsingleton) :
    Measure.hausdorffMeasure 1 s = 0 := by
  rcases hs.eq_empty_or_singleton with rfl | ⟨a, rfl⟩
  · simp
  · rw [← segment_same ℝ a, 𝓢                                     ]
    simp

private lemma frontier_HPoly {m : ℕ} (hm : 3 ≤ m) {θ h : Fin m → ℝ}
    (hθ : ValidTheta hm θ) (hL : ∀ j, 0 < edgeLen (by omega) (turnAngles hm θ) h j) :
    frontier (HPoly θ h) = ⋃ i : Fin m, segment ℝ (cramerVert hm θ h (cprev (by omega) i)) (cramerVert hm θ h i) := by
  set v := cramerVert hm θ h
  have hclosed : IsClosed (HPoly θ h) :=
    isClosed_iInter fun i => isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hint : interior (HPoly θ h) = ⋂ i : Fin m, {x : Plane | ⟪unitVec (θ i), x⟫ < h i} := by
    apply 𝓑                  
    · intro x hx
      refine 𝒳.mpr              fun i => ?_
      have hxQ : x ∈ HPoly θ h := interior_subset hx
      have hle : ⟪unitVec (θ i), x⟫ ≤ h i := (𝒳.mp              hxQ) i
      by_contra hnotlt
      have heq : ⟪unitVec (θ i), x⟫ = h i := le_antisymm hle (not_lt.mp hnotlt)
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      have hin : x + (r / 2) • unitVec (θ i) ∈ HPoly θ h := by
        apply interior_subset
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_unitVec, mul_one,
          𝓉               , abs_of_pos (by positivity)]
        linarith
      have hle' : ⟪unitVec (θ i), x + (r / 2) • unitVec (θ i)⟫ ≤ h i := (𝒳.mp              hin) i
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_unitVec] at hle'
      nlinarith
    · refine interior_maximal ?_ (isOpen_iInter_of_finite fun i =>
        isOpen_lt (continuous_const.inner continuous_id) continuous_const)
      intro x hx
      refine 𝒳.mpr              fun i => ?_
      have hlt : ⟪unitVec (θ i), x⟫ < h i := 𝒳.mp              hx i
      exact hlt.le
  have hfront : frontier (HPoly θ h) = ⋃ i : Fin m, (HPoly θ h ∩ {x : Plane | ⟪unitVec (θ i), x⟫ = h i}) := by
    rw [frontier, hclosed.closure_eq, hint]
    ext x
    simp only [Set.mem_sdiff, 𝒳             , 𝓾             , Set.mem_inter_iff, 𝓁                ]
    constructor
    · rintro ⟨hxQ, hnot⟩
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      have hxi : ⟪unitVec (θ i), x⟫ ≤ h i := (𝒳.mp              hxQ) i
      exact ⟨i, hxQ, le_antisymm hxi hi⟩
    · rintro ⟨i, hxQ, hi⟩
      exact ⟨hxQ, fun hall => (hall i).ne hi⟩
  rw [hfront]
  refine Set.iUnion_congr fun i => ?_
  apply 𝓑                  
  · intro x ⟨hxQ, hxeq⟩
    rw [(HPoly_eq_iUnion_triangles_and_convexHull hm hθ hL).1] at hxQ
    rw [_root_.convexHull_eq] at hxQ
    obtain ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩ := hxQ
    have hzw : ∀ j ∈ t, ∃ k : Fin m, z j = v k := fun j hj => by
      obtain ⟨k, hk⟩ := hz j hj
      exact ⟨k, hk.symm⟩
    have hinner_eq : ∑ j ∈ t, w j * ⟪unitVec (θ i), z j⟫ = h i := by
      have hthis : ⟪unitVec (θ i), 𝕓                 t w z⟫ = h i := hxeq
      rw [𝒵                             _ _ hw1, inner_sum] at hthis
      simpa [inner_smul_right] using hthis
    have hzero_other : ∀ j ∈ t, z j ≠ v (cprev (by omega) i) → z j ≠ v i → w j = 0 := by
      intro j hj h1 h2
      obtain ⟨k, hzk⟩ := hzw j hj
      have hk1 : k ≠ cprev (by omega) i := fun h => h1 (by rw [hzk, h])
      have hk2 : k ≠ i := fun h => h2 (by rw [hzk, h])
      have hlt : ⟪unitVec (θ i), z j⟫ < h i := by
        rw [hzk]; exact cramerVert_strict_inner hm hθ hL i k hk2 hk1
      by_contra hwnz
      have hwpos : 0 < w j := lt_of_le_of_ne (hw0 j hj) (Ne.symm hwnz)
      have hsum_lt : ∑ l ∈ t, w l * ⟪unitVec (θ i), z l⟫ < ∑ l ∈ t, w l * h i := by
        refine 𝓵                 (fun l hl => ?_) ⟨j, hj, mul_lt_mul_of_pos_left hlt hwpos⟩
        obtain ⟨k', hzk'⟩ := hzw l hl
        rw [hzk']
        exact mul_le_mul_of_nonneg_left (cramerVert_le_h hm hθ hL i k') (hw0 l hl)
      rw [← 𝕀             , hw1, one_mul] at hsum_lt
      linarith
    classical
    let a := ∑ j ∈ t.filter (fun j => z j = v (cprev (by omega) i)), w j
    let b := ∑ j ∈ t.filter (fun j => z j = v i), w j
    have hv_ne : v (cprev (by omega) i) ≠ v i := by
      intro heq
      have hsub : v i - v (cprev (by omega) i) = edgeLen (by omega) (turnAngles hm θ) h i • tangVec (θ i) :=
        cramerVert_sub_prev hm hθ h i
      rw [heq, sub_self] at hsub
      have hn := congrArg norm hsub.symm
      rw [norm_smul, norm_tangVec, mul_one, 𝓉               , abs_of_pos (hL i), norm_zero] at hn
      linarith [hL i]
    have hdisj_f : Disjoint (t.filter (fun j => z j = v (cprev (by omega) i)))
        (t.filter (fun j => z j = v i)) := by
      rw [𝕒                   ]
      intro j hj1 hj2
      simp only [𝒪                ] at hj1 hj2
      exact hv_ne (hj1.2.symm.trans hj2.2)
    have ha_nonneg : 0 ≤ a := 𝓴                 fun j hj => hw0 j (𝒪.mp                 hj).1
    have hb_nonneg : 0 ≤ b := 𝓴                 fun j hj => hw0 j (𝒪.mp                 hj).1
    have hab1 : a + b = 1 := by
      rw [← hw1, ← 𝔒                hdisj_f]
      refine 𝔑                 (by intro j hj; simp only [𝓥               , 𝒪                ] at hj; rcases hj with h | h <;> exact h.1) ?_
      intro j hj hnot
      simp only [𝓥               , 𝒪                , not_or, not_and] at hnot
      exact hzero_other j hj (hnot.1 hj) (hnot.2 hj)
    rw [𝒵                             _ _ hw1]
    refine ⟨a, b, ha_nonneg, hb_nonneg, hab1, ?_⟩
    have hsum_eq : ∑ j ∈ t, w j • z j =
        ∑ j ∈ t.filter (fun j => z j = v (cprev (by omega) i)) ∪
          t.filter (fun j => z j = v i), w j • z j := by
      symm
      refine 𝔑                 (by intro j hj; simp only [𝓥               , 𝒪                ] at hj; rcases hj with h | h <;> exact h.1) ?_
      intro j hj hnot
      simp only [𝓥               , 𝒪                , not_or, not_and] at hnot
      rw [hzero_other j hj (hnot.1 hj) (hnot.2 hj), zero_smul]
    rw [hsum_eq, 𝔒                hdisj_f]
    have hs1 : ∑ j ∈ t.filter (fun j => z j = v (cprev (by omega) i)), w j • z j =
        a • v (cprev (by omega) i) := by
      rw [𝓺              ]
      refine 𝒲                rfl fun j hj => ?_
      rw [(𝒪.mp                 hj).2]
    have hs2 : ∑ j ∈ t.filter (fun j => z j = v i), w j • z j = b • v i := by
      rw [𝓺              ]
      refine 𝒲                rfl fun j hj => ?_
      rw [(𝒪.mp                 hj).2]
    rw [hs1, hs2]
  · intro x hx
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
    refine ⟨𝒳.mpr              fun k => ?_, ?_⟩
    · change ⟪unitVec (θ k), a • v (cprev (by omega) i) + b • v i⟫ ≤ h k
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have h1 := mul_le_mul_of_nonneg_left (cramerVert_le_h hm hθ hL k (cprev (by omega) i)) ha
      have h2 := mul_le_mul_of_nonneg_left (cramerVert_le_h hm hθ hL k i) hb
      have h3 : a * h k + b * h k = h k := by rw [← add_mul, hab, one_mul]
      linarith
    · change ⟪unitVec (θ i), a • v (cprev (by omega) i) + b • v i⟫ = h i
      simp only [v, inner_add_right, inner_smul_right,
        inner_cramerVert_prev hm hθ h i, inner_cramerVert_self hm hθ h i]
      rw [← add_mul, hab, one_mul]

private lemma perimeter_HPoly {m : ℕ} (hm : 3 ≤ m) {θ h : Fin m → ℝ}
    (hθ : ValidTheta hm θ) (hL : ∀ j, 0 < edgeLen (by omega) (turnAngles hm θ) h j) :
    perimeter (HPoly θ h) = 𝒶              (polyPerim (by omega) (turnAngles hm θ) h) := by
  set v := cramerVert hm θ h
  set S : Fin m → Set Plane := fun i => segment ℝ (v (cprev (by omega) i)) (v i)
  unfold perimeter
  rw [frontier_HPoly hm hθ hL]
  have hU : (⋃ i : Fin m, S i) = ⋃ i ∈ (𝒩           : Finset (Fin m)), S i := by simp
  rw [hU]
  have hS_meas : ∀ i : Fin m, NullMeasurableSet (S i) (Measure.hausdorffMeasure 1) := by
    intro i
    have hcomp : IsCompact (S i) := by
      simp only [S]
      rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
    exact hcomp.isClosed.measurableSet.nullMeasurableSet
  have haedisj : 𝔨            (𝒩           : Finset (Fin m))
      (fun i j => AEDisjoint (Measure.hausdorffMeasure 1) (S i) (S j)) := by
    intro i _ j _ hij
    rw [AEDisjoint]
    apply hausdorffMeasure_one_subsingleton
    intro x ⟨hxi, hxj⟩ y ⟨hyi, hyj⟩
    have hline : ∀ (k : Fin m) (p : Plane), p ∈ S k → ⟪unitVec (θ k), p⟫ = h k := by
      rintro k p ⟨a, b, _, _, hab, rfl⟩
      simp only [v, inner_add_right, inner_smul_right,
        inner_cramerVert_prev hm hθ h k, inner_cramerVert_self hm hθ h k]
      rw [← add_mul, hab, one_mul]
    have hix : ⟪unitVec (θ i), x - y⟫ = 0 := by rw [inner_sub_right, hline i x hxi, hline i y hyi, sub_self]
    have hjx : ⟪unitVec (θ j), x - y⟫ = 0 := by rw [inner_sub_right, hline j x hxj, hline j y hyj, sub_self]
    have hsin_ne : 𝒜        (θ j - θ i) ≠ 0 := by
      intro hs0
      have hcos_sq : 𝒞        (θ j - θ i) ^ 2 = 1 := by
        have hsc := 𝒽                      (θ j - θ i)
        rw [hs0] at hsc; linarith
      have hcos_pm : 𝒞        (θ j - θ i) = 1 ∨ 𝒞        (θ j - θ i) = -1 := by
        rcases sq_eq_one_iff.mp hcos_sq with hc | hc <;> [exact Or.inl hc; exact Or.inr hc]
      have hmono := strictMono_of_validTheta hm hθ
      have hspan := theta_span_lt_two_pi hm hθ
      have hdiff_ne0 : θ j - θ i ≠ 0 := sub_ne_zero.mpr (fun h => hij (hmono.injective h.symm))
      have hdiff_abs : |θ j - θ i| < 2 * Real.pi := by
        have hi0 : θ ⟨0, by omega⟩ ≤ θ i := hmono.monotone (show (⟨0, by omega⟩ : Fin m) ≤ i by change 0 ≤ i.1; omega)
        have hj0 : θ ⟨0, by omega⟩ ≤ θ j := hmono.monotone (show (⟨0, by omega⟩ : Fin m) ≤ j by change 0 ≤ j.1; omega)
        have hi1 : θ i ≤ θ ⟨m - 1, by omega⟩ := hmono.monotone (show i ≤ ⟨m - 1, by omega⟩ by change i.1 ≤ m - 1; omega)
        have hj1 : θ j ≤ θ ⟨m - 1, by omega⟩ := hmono.monotone (show j ≤ ⟨m - 1, by omega⟩ by change j.1 ≤ m - 1; omega)
        rw [abs_lt]; constructor <;> linarith
      rcases hcos_pm with hc1 | hcm1
      · -- cos(θ j - θ i) = 1 with 0 < |θ j - θ i| < 2π is impossible
        have hpos_or_neg : 0 < |θ j - θ i| := abs_pos.mpr hdiff_ne0
        have hcos_abs : 𝒞        |θ j - θ i| = 1 := by
          rcases abs_choice (θ j - θ i) with h | h <;> rw [h]
          · exact hc1
          · rw [𝓨           ]; exact hc1
        by_cases hle : |θ j - θ i| ≤ Real.pi
        · have := 𝒾                     (show (0 : ℝ) ∈ Set.Icc 0 Real.pi by constructor <;> linarith [𝒹          ])
            (show |θ j - θ i| ∈ Set.Icc 0 Real.pi by exact ⟨hpos_or_neg.le, hle⟩) hpos_or_neg
          rw [𝓋            , hcos_abs] at this; exact lt_irrefl _ this
        · have hgt : Real.pi < |θ j - θ i| := not_le.mp hle
          have h2 : 0 < 2 * Real.pi - |θ j - θ i| := by linarith
          have hcos2 : 𝒞        (2 * Real.pi - |θ j - θ i|) = 1 := by
            rw [𝕚                  , hcos_abs]
          have := 𝒾                     (show (0 : ℝ) ∈ Set.Icc 0 Real.pi by constructor <;> linarith [𝒹          ])
            (show 2 * Real.pi - |θ j - θ i| ∈ Set.Icc 0 Real.pi by constructor <;> linarith) h2
          rw [𝓋            , hcos2] at this; exact lt_irrefl _ this
      · -- cos(θ j - θ i) = -1 ⇒ unitVec(θ j) = -unitVec(θ i), contradicting h i + h j > 0!
        have hneg : unitVec (θ j) = -unitVec (θ i) := by
          apply plane_ext
          · simp only [unitVec, mkPlane_zero, PiLp.neg_apply]
            have := 𝔇            (θ i) (θ j - θ i)
            rw [show θ i + (θ j - θ i) = θ j by ring, hcm1, hs0] at this
            linarith
          · simp only [unitVec, mkPlane_one, PiLp.neg_apply]
            have := 𝓶            (θ i) (θ j - θ i)
            rw [show θ i + (θ j - θ i) = θ j by ring, hcm1, hs0] at this
            linarith
        have hci := centroid_strict_inner hm hθ hL i
        have hcj := centroid_strict_inner hm hθ hL j
        rw [hneg, inner_neg_left] at hcj
        have hxi' := hline i x hxi
        have hxj' := hline j x hxj
        rw [hneg, inner_neg_left] at hxj'
        linarith
    have hdet_ne : det2 (unitVec (θ i)) (unitVec (θ j)) ≠ 0 := by
      rw [det2_unitVec_unitVec]; exact hsin_ne
    rw [inner_plane] at hix hjx
    simp only [unitVec, mkPlane_zero, mkPlane_one] at hix hjx
    have hdet_eq : 𝒞        (θ i) * 𝒜        (θ j) - 𝒜        (θ i) * 𝒞        (θ j) ≠ 0 := by
      simpa [det2, unitVec, mkPlane_zero, mkPlane_one] using hdet_ne
    have hxy0 : (x - y) 0 = 0 := by
      have : (𝒞        (θ i) * 𝒜        (θ j) - 𝒜        (θ i) * 𝒞        (θ j)) * (x - y) 0 = 0 := by
        linear_combination 𝒜        (θ j) * hix - 𝒜        (θ i) * hjx
      exact (mul_eq_zero.mp this).resolve_left hdet_eq
    have hxy1 : (x - y) 1 = 0 := by
      have : (𝒞        (θ i) * 𝒜        (θ j) - 𝒜        (θ i) * 𝒞        (θ j)) * (x - y) 1 = 0 := by
        linear_combination -𝒞        (θ j) * hix + 𝒞        (θ i) * hjx
      exact (mul_eq_zero.mp this).resolve_left hdet_eq
    have hsub0 : x - y = 0 := plane_ext hxy0 hxy1
    exact sub_eq_zero.mp hsub0
  rw [measure_biUnion_finset₀ haedisj (fun i _ => hS_meas i)]
  have hseg_len : ∀ i : Fin m, Measure.hausdorffMeasure 1 (S i) =
      𝒶              (edgeLen (by omega) (turnAngles hm θ) h i) := by
    intro i
    simp only [S, 𝓢                                     ]
    rw [edist_dist, dist_eq_norm, norm_sub_rev, cramerVert_sub_prev hm hθ h i,
      norm_smul, norm_tangVec, mul_one, 𝓉               , abs_of_pos (hL i)]
  simp_rw [hseg_len]
  rw [← 𝓹                            (fun i _ => (hL i).le)]
  rfl


/-! ### Section 4: V-representation (`IsConvexPolygon m Q`) ⇒ H-representation `(θ, h)` -/

private lemma not_mem_convexHull_insert_centroid {m : ℕ} (hm : 2 ≤ m) {v : Fin m → Plane}
    (hv : ∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) (i : Fin m) :
    v i ∉ convexHull ℝ (insert (polyCentroid v) (v '' {j | j ≠ i})) := by
  intro hmem
  set c := polyCentroid v
  set S := v '' {j : Fin m | j ≠ i}
  -- First show c = (1/m) • v i + ((m - 1)/m) • c' where c' ∈ convexHull ℝ S
  have hm1_pos : (0 : ℝ) < (m - 1 : ℝ) := by
    have : (2 : ℝ) ≤ (m : ℝ) := 𝔞.mpr                 hm
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := 𝔪.mpr            (by omega)
  let c' : Plane := ((m - 1 : ℝ)⁻¹) • ∑ j ∈ 𝒩.erase           i, v j
  have hc'_in : c' ∈ convexHull ℝ S := by
    rw [_root_.convexHull_eq]
    have hcard : (𝒩.erase           i : Finset (Fin m)).card = m - 1 := by
      rw [𝕕                        (𝒦               i), 𝓇               , 𝓆               ]
    have hsum1 : ∑ _j ∈ 𝒩.erase           i, (m - 1 : ℝ)⁻¹ = 1 := by
      rw [𝓏               , hcard, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      exact mul_inv_cancel₀ hm1_pos.ne'
    refine ⟨Fin m, 𝒩.erase           i, fun _ => (m - 1 : ℝ)⁻¹, v,
      fun _ _ => inv_nonneg.mpr hm1_pos.le, hsum1,
      fun j hj => ⟨j, 𝕆                      hj, rfl⟩, ?_⟩
    rw [𝒵                             _ _ hsum1]
    simp [c', 𝓻              ]
  have hc_decomp : c = (m : ℝ)⁻¹ • v i + ((m - 1 : ℝ) / (m : ℝ)) • c' := by
    have hsum_split : ∑ j : Fin m, v j = v i + ∑ j ∈ 𝒩.erase           i, v j :=
      (𝔉                    𝒩           v (𝒦               i)).symm
    simp only [c, polyCentroid, hsum_split, smul_add, c', smul_smul]
    congr 2
    field_simp [hm_pos.ne', hm1_pos.ne']
  -- Write v i as a convex combination of c and elements of S
  rw [_root_.convexHull_eq] at hmem
  obtain ⟨ι, t, w, z, hw0, hw1, hz, hcm⟩ := hmem
  classical
  let a := ∑ j ∈ t.filter (fun j => z j = c), w j
  have ha_nonneg : 0 ≤ a := 𝓴                 fun j hj => hw0 j (𝒪.mp                 hj).1
  have ha_le1 : a ≤ 1 := by
    rw [← hw1]
    exact 𝕁                                     (𝕍                    _ _) (fun j hj _ => hw0 j hj)
  have h1_sub_pos : 0 < 1 - a / (m : ℝ) := by
    have h1 : a / (m : ℝ) ≤ 1 / (m : ℝ) := div_le_div_of_nonneg_right ha_le1 hm_pos.le
    have h2 : (2 : ℝ) ≤ (m : ℝ) := 𝔞.mpr                 hm
    have h3 : 1 / (m : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
    linarith
  have hvi_eq : v i = a • c + ∑ j ∈ t.filter (fun j => z j ≠ c), w j • z j := by
    rw [← hcm, 𝒵                             _ _ hw1]
    have hpart := (𝒻                                    t (fun j => z j = c) (fun j => w j • z j)).symm
    rw [hpart]
    congr 1
    rw [𝓺              ]
    refine 𝒲                rfl fun j hj => ?_
    rw [(𝒪.mp                 hj).2]
  have hrest_sum : ∑ j ∈ t.filter (fun j => z j ≠ c), w j = 1 - a := by
    have hpart := 𝒻                                    t (fun j => z j = c) w
    linarith
  have hvi_in : v i ∈ convexHull ℝ S := by
    have hvi_eq' : v i = (a * (m : ℝ)⁻¹) • v i + (a * ((m - 1 : ℝ) / (m : ℝ))) • c' +
        ∑ j ∈ t.filter (fun j => z j ≠ c), w j • z j := by
      calc v i = a • c + ∑ j ∈ t.filter (fun j => z j ≠ c), w j • z j := hvi_eq
        _ = a • ((m : ℝ)⁻¹ • v i + ((m - 1 : ℝ) / (m : ℝ)) • c') +
            ∑ j ∈ t.filter (fun j => z j ≠ c), w j • z j := by rw [hc_decomp]
        _ = _ := by rw [smul_add, smul_smul, smul_smul]
    have hmove : (1 - a / (m : ℝ)) • v i =
        (a * ((m - 1 : ℝ) / (m : ℝ))) • c' + ∑ j ∈ t.filter (fun j => z j ≠ c), w j • z j := by
      have h1 : (1 - a / (m : ℝ)) • v i = v i - (a * (m : ℝ)⁻¹) • v i := by
        rw [sub_smul, one_smul, div_eq_mul_inv]
      rw [h1]
      conv_lhs => arg 1; rw [hvi_eq']
      abel
    have hvi_final : v i =
        ((a * ((m - 1 : ℝ) / (m : ℝ))) / (1 - a / (m : ℝ))) • c' +
        ((1 - a) / (1 - a / (m : ℝ))) •
          (if h1a : 1 - a = 0 then c' else (1 - a)⁻¹ • ∑ j ∈ t.filter (fun j => z j ≠ c), w j • z j) := by
      by_cases h1a : 1 - a = 0
      · have ha1 : a = 1 := by linarith
        have hrest0 : ∑ j ∈ t.filter (fun j => z j ≠ c), w j • z j = 0 := by
          refine 𝕃                  fun j hj => ?_
          have hwj0 : w j = 0 := by
            by_contra hne
            have hpos : 0 < w j := lt_of_le_of_ne (hw0 j (𝒪.mp                 hj).1) (Ne.symm hne)
            have hsum_pos : 0 < ∑ l ∈ t.filter (fun j => z j ≠ c), w l :=
              𝓧               (fun l hl => hw0 l (𝒪.mp                 hl).1) ⟨j, hj, hpos⟩
            linarith
          rw [hwj0, zero_smul]
        rw [hrest0, add_zero] at hmove
        simp only [h1a, ↓reduceDIte, zero_div, zero_smul, add_zero]
        have hdiv : (1 - a / (m : ℝ))⁻¹ • ((1 - a / (m : ℝ)) • v i) = v i :=
          inv_smul_smul₀ h1_sub_pos.ne' (v i)
        rw [← hdiv, hmove, smul_smul]
        congr 1; ring
      · simp only [h1a, ↓reduceDIte, smul_smul]
        have hcancel : (1 - a) / (1 - a / (m : ℝ)) * (1 - a)⁻¹ = (1 - a / (m : ℝ))⁻¹ := by
          field_simp [h1a, h1_sub_pos.ne']
        have hstep : (1 - a / (m : ℝ))⁻¹ • ((1 - a / (m : ℝ)) • v i) = v i :=
          inv_smul_smul₀ h1_sub_pos.ne' (v i)
        rw [hcancel, div_eq_inv_mul]
        calc v i = (1 - a / (m : ℝ))⁻¹ • ((1 - a / (m : ℝ)) • v i) := hstep.symm
          _ = (1 - a / (m : ℝ))⁻¹ • ((a * ((m - 1 : ℝ) / (m : ℝ))) • c' +
              ∑ j ∈ t.filter (fun j => z j ≠ c), w j • z j) := by rw [hmove]
          _ = ((1 - a / (m : ℝ))⁻¹ * (a * ((m - 1 : ℝ) / (m : ℝ)))) • c' +
              (1 - a / (m : ℝ))⁻¹ • ∑ j ∈ t.filter (fun j => z j ≠ c), w j • z j := by
                rw [smul_add, smul_smul]
    rw [hvi_final]
    have hrem_in : (if h1a : 1 - a = 0 then c'
        else (1 - a)⁻¹ • ∑ j ∈ t.filter (fun j => z j ≠ c), w j • z j) ∈ convexHull ℝ S := by
      split_ifs with h1a
      · exact hc'_in
      · have h1a_pos : 0 < 1 - a := lt_of_le_of_ne (by linarith) (Ne.symm h1a)
        rw [_root_.convexHull_eq]
        have hsum_w : ∑ j ∈ t.filter (fun j => z j ≠ c), (1 - a)⁻¹ * w j = 1 := by
          rw [← 𝓫             , hrest_sum, inv_mul_cancel₀ h1a]
        refine ⟨ι, t.filter (fun j => z j ≠ c), fun j => (1 - a)⁻¹ * w j, z,
          fun j hj => mul_nonneg (inv_nonneg.mpr h1a_pos.le) (hw0 j (𝒪.mp                 hj).1),
          hsum_w, fun j hj => ?_, ?_⟩
        · have hj' := 𝒪.mp                 hj
          rcases 𝓜.mp                  (hz j hj'.1) with heq | hS
          · exact absurd heq hj'.2
          · exact hS
        · rw [𝒵                             _ _ hsum_w, 𝓻              ]
          refine 𝒲                rfl fun j _ => by rw [mul_smul]
    refine convex_convexHull ℝ S hc'_in hrem_in ?_ ?_ ?_
    · positivity
    · exact div_nonneg (by linarith) h1_sub_pos.le
    · have hnum : a * ((m - 1 : ℝ) / (m : ℝ)) + (1 - a) = 1 - a / (m : ℝ) := by
        field_simp [hm_pos.ne']; ring
      rw [← add_div, hnum, div_self h1_sub_pos.ne']
  exact hv i hvi_in

private lemma not_collinear_of_convex_pos {m : ℕ} (hm : 3 ≤ m) {v : Fin m → Plane}
    (hv : ∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i})) (i₀ : Fin m) :
    ∃ j : Fin m, det2 (v i₀ - polyCentroid v) (v j - polyCentroid v) ≠ 0 := by
  set c := polyCentroid v
  have hne_c : ∀ i : Fin m, v i - c ≠ 0 := by
    intro i heq
    have hvi : v i = c := sub_eq_zero.mp heq
    exact not_mem_convexHull_insert_centroid (by omega) hv i
      (by rw [hvi]; exact subset_convexHull ℝ _ (𝓎              c _))
  by_contra hall
  push Not at hall
  set u := v i₀ - c
  have hu_ne : u ≠ 0 := hne_c i₀
  have hu_sq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  -- Every v j - c is a scalar multiple of u
  let t : Fin m → ℝ := fun j => ⟪u, v j - c⟫ / ‖u‖ ^ 2
  have hrepr : ∀ j : Fin m, v j - c = t j • u := by
    intro j
    have hd := hall j
    have hu_sq' : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
      rw [← norm_sq_plane]; exact hu_sq.ne'
    apply plane_ext
    · simp only [PiLp.smul_apply, smul_eq_mul, t]
      rw [inner_plane, norm_sq_plane]
      have hd' : u 0 * (v j - c) 1 - u 1 * (v j - c) 0 = 0 := hd
      field_simp [hu_sq']
      linear_combination -u 1 * hd'
    · simp only [PiLp.smul_apply, smul_eq_mul, t]
      rw [inner_plane, norm_sq_plane]
      have hd' : u 0 * (v j - c) 1 - u 1 * (v j - c) 0 = 0 := hd
      field_simp [hu_sq']
      linear_combination u 0 * hd'
  obtain ⟨jmin, _, hmin⟩ := 𝕎                       𝒩           t ⟨i₀, 𝒦               i₀⟩
  obtain ⟨jmax, _, hmax⟩ := 𝕐                       𝒩           t ⟨i₀, 𝒦               i₀⟩
  have hjne : jmin ≠ jmax := by
    intro heq
    have hconst : ∀ j : Fin m, t j = t jmin := fun j =>
      le_antisymm (by rw [← heq] at hmax; exact hmax j (𝒦               j)) (hmin j (𝒦               j))
    have hsum0 : ∑ j : Fin m, t j = 0 := by
      have hs := sum_sub_polyCentroid (by omega) v
      have hin := congrArg (fun x => ⟪u, x⟫ / ‖u‖ ^ 2) hs
      rw [inner_sum, 𝕄             , inner_zero_right, zero_div] at hin
      exact hin
    have hm_t : (m : ℝ) * t jmin = 0 := by
      simpa [hconst, 𝓏               , 𝓇               , 𝓆               ] using hsum0
    have ht0 : t jmin = 0 := (mul_eq_zero.mp hm_t).resolve_left (𝓼.mpr                (by omega))
    have := hrepr jmin
    rw [ht0, zero_smul] at this
    exact hne_c jmin this
  -- Since m ≥ 3, pick a third index k ∉ {jmin, jmax}
  have hex_k : ∃ k : Fin m, k ≠ jmin ∧ k ≠ jmax := by
    have hcard : ({jmin, jmax} : Finset (Fin m)).card ≤ 2 := 𝕔                 
    have hlt : ({jmin, jmax} : Finset (Fin m)).card < (𝒩           : Finset (Fin m)).card := by
      rw [𝓇               , 𝓆               ]; omega
    obtain ⟨k, _, hk⟩ := 𝕏                                        hlt
    simp only [𝓌                , 𝓒                   , not_or] at hk
    exact ⟨k, hk.1, hk.2⟩
  obtain ⟨k, hk1, hk2⟩ := hex_k
  have htle1 : t jmin ≤ t k := hmin k (𝒦               k)
  have htle2 : t k ≤ t jmax := hmax k (𝒦               k)
  have hspan_pos : 0 < t jmax - t jmin := by
    by_contra hle
    have heq : t jmax = t jmin := le_antisymm (by linarith) (le_trans htle1 htle2)
    have hveq : v jmax = v jmin := by
      have h1 := hrepr jmax; have h2 := hrepr jmin
      rw [heq] at h1
      have : v jmax - c = v jmin - c := h1.trans h2.symm
      exact sub_left_inj.mp this
    exact hv jmax (by rw [hveq]; exact subset_convexHull ℝ _ ⟨jmin, hjne, rfl⟩)
  let s := (t k - t jmin) / (t jmax - t jmin)
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hspan_pos.le
  have hs1 : s ≤ 1 := (div_le_one hspan_pos).mpr (by linarith)
  have hvk_eq : v k = (1 - s) • v jmin + s • v jmax := by
    have h1 : v k - c = (1 - s) • (v jmin - c) + s • (v jmax - c) := by
      rw [hrepr k, hrepr jmin, hrepr jmax, smul_smul, smul_smul, ← add_smul]
      congr 1
      simp only [s]; field_simp [hspan_pos.ne']; ring
    calc v k = c + (v k - c) := by abel
      _ = c + ((1 - s) • (v jmin - c) + s • (v jmax - c)) := by rw [h1]
      _ = (1 - s) • v jmin + s • v jmax := by rw [smul_sub, smul_sub]; module
  have hin : v k ∈ convexHull ℝ (v '' {j | j ≠ k}) := by
    rw [hvk_eq]
    have h1 : v jmin ∈ convexHull ℝ (v '' {j | j ≠ k}) :=
      subset_convexHull ℝ _ ⟨jmin, hk1.symm, rfl⟩
    have h2 : v jmax ∈ convexHull ℝ (v '' {j | j ≠ k}) :=
      subset_convexHull ℝ _ ⟨jmax, hk2.symm, rfl⟩
    exact convex_convexHull ℝ _ h1 h2 (by linarith) hs0 (by ring)
  exact hv k hin

private lemma arg_div_eq_of_pos_det2 (u w : Plane) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hdet : 0 < det2 u w) :
    let α := 𝒬           (toComplex w / toComplex u)
    0 < α ∧ α < Real.pi ∧
    ∀ θ : ℝ, u = unitVec θ → w = unitVec (θ + α) := by
  intro α
  have hzu : toComplex u ≠ 0 := by
    intro h0
    have := toComplex_norm u
    rw [h0, norm_zero, hu] at this
    norm_num at this
  have hdiv_eq : toComplex w / toComplex u = ⟨⟪u, w⟫, det2 u w⟩ := by
    have hnsq : 𝓽              (toComplex u) = 1 := by
      rw [𝔳                        , toComplex_norm, hu]; norm_num
    rw [div_eq_mul_inv, 𝔔              , hnsq]
    simp only [inv_one, 𝔎                 , mul_one]
    apply 𝔵          
    · simp only [𝓩             , 𝓷              , 𝓸              , toComplex, inner_plane]; ring
    · simp only [𝓪             , 𝓷              , 𝓸              , toComplex, det2]; ring
  have hnorm_div : ‖toComplex w / toComplex u‖ = 1 := by
    rw [norm_div, toComplex_norm, toComplex_norm, hu, hw, div_one]
  have hcs := 𝓱                                  (toComplex w / toComplex u)
  rw [hnorm_div, 𝔎                 , one_mul] at hcs
  have hre : 𝒞        α = ⟪u, w⟫ := by
    have h1 := congrArg 𝔥          hcs
    rw [← 𝓰                 , ← 𝓯                 ] at h1
    simp only [𝔚             , 𝓙                , 𝓩             , 𝓿           , 𝔀           ,
      𝓚                , mul_zero, mul_one, sub_zero, add_zero] at h1
    rw [h1, hdiv_eq]
  have him : 𝒜        α = det2 u w := by
    have h1 := congrArg 𝔦          hcs
    rw [← 𝓰                 , ← 𝓯                 ] at h1
    simp only [𝔛             , 𝓚                , 𝓪             , 𝓿           , 𝔀           ,
      𝓙                , mul_zero, add_zero, mul_one, zero_add] at h1
    rw [h1, hdiv_eq]
  have hα_pos : 0 < α := by
    by_contra hle
    have hα_le : α ≤ 0 := not_lt.mp hle
    have hα_gt : -Real.pi < α := 𝔁                     _
    have hsin_le : 𝒜        α ≤ 0 := by
      have := 𝒰                                  (show 0 ≤ -α by linarith) (by linarith)
      rw [𝓍           ] at this; linarith
    linarith
  have hα_lt : α < Real.pi := by
    refine lt_of_le_of_ne (𝔐                 _) ?_
    intro hpi
    rw [hpi, 𝕘          ] at him
    linarith
  refine ⟨hα_pos, hα_lt, ?_⟩
  intro θ huθ
  have hw_eq : w = ⟪u, w⟫ • u + det2 u w • tangVec θ := by
    apply plane_eq_of_ortho (θ := θ)
    · rw [inner_add_right, inner_smul_right, inner_smul_right, huθ,
        real_inner_self_eq_norm_sq, norm_unitVec, one_pow, mul_one,
        inner_unitVec_tangVec, sub_self, 𝓣            , neg_zero, mul_zero, add_zero]
    · rw [inner_add_right, inner_smul_right, inner_smul_right, huθ,
        real_inner_comm (unitVec θ) (tangVec θ), inner_unitVec_tangVec, sub_self, 𝓣            ,
        neg_zero, mul_zero, zero_add, real_inner_self_eq_norm_sq, norm_tangVec, one_pow, mul_one]
      rw [inner_plane]
      simp only [det2, unitVec, tangVec, mkPlane_zero, mkPlane_one]
      ring
  rw [hw_eq, ← hre, ← him, huθ, unitVec_add]

private lemma arg_mul_unit_in_open_pi {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (h1 : -Real.pi / 2 < 𝒬           z₁ ∧ 𝒬           z₁ < Real.pi / 2)
    (h2 : -Real.pi / 2 < 𝒬           z₂ ∧ 𝒬           z₂ < Real.pi / 2) :
    𝒬           (z₁ * z₂) = 𝒬           z₁ + 𝒬           z₂ := by
  have hsum_gt : -Real.pi < 𝒬           z₁ + 𝒬           z₂ := by linarith
  have hsum_le : 𝒬           z₁ + 𝒬           z₂ ≤ Real.pi := by linarith
  have h1' := 𝓂                              z₁
  have h2' := 𝓂                              z₂
  have hmul : z₁ * z₂ = ((‖z₁‖ * ‖z₂‖ : ℝ) : ℂ) * 𝓐           (((𝒬           z₁ + 𝒬           z₂ : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← h1', ← h2']
    push_cast
    rw [add_mul, 𝔖              ]
    ring
  rw [hmul, 𝔄                    _ (mul_pos (norm_pos_iff.mpr hz₁) (norm_pos_iff.mpr hz₂)),
    𝔂                    ]
  exact (toIocMod_eq_self (by positivity : 0 < 2 * Real.pi)).mpr ⟨hsum_gt, by linarith⟩

private lemma arg_div_re_pos (u w : Plane) (hu : u ≠ 0) (_hw : w ≠ 0) (hin : 0 < ⟪u, w⟫) :
    -Real.pi / 2 < 𝒬           (toComplex w / toComplex u) ∧
      𝒬           (toComplex w / toComplex u) < Real.pi / 2 := by
  have hzu : toComplex u ≠ 0 := by
    intro h0; have := toComplex_norm u; rw [h0, norm_zero] at this
    exact hu (norm_eq_zero.mp this.symm)
  have hre_pos : 0 < (toComplex w / toComplex u).re := by
    have hnsq_pos : 0 < 𝓽              (toComplex u) := 𝔲.mpr                  hzu
    have hre_eq : (toComplex w / toComplex u).re = ⟪u, w⟫ * (𝓽              (toComplex u))⁻¹ := by
      rw [div_eq_mul_inv, 𝔔              ]
      simp only [𝓩             , 𝓪             , 𝓷              , 𝓸              , 𝓙                ,
        𝓚                , mul_zero, sub_zero]
      rw [inner_plane]; simp only [toComplex]; ring
    rw [hre_eq]
    exact mul_pos hin (inv_pos.mpr hnsq_pos)
  have habs := abs_lt.mp (𝔸.mpr                                 (Or.inl hre_pos))
  exact ⟨by linarith [habs.1], habs.2⟩

private lemma isConvexPolygon_to_HPoly {m : ℕ} (hm : 3 ≤ m) {Q : Set Plane}
    (hQ : IsConvexPolygon m Q) :
    ∃ (θ h : Fin m → ℝ), ValidTheta hm θ ∧
      (∀ i : Fin m, 0 < edgeLen (by omega) (turnAngles hm θ) h i) ∧
      Q = HPoly θ h := by
  obtain ⟨v₀, hv₀_pos, hQ_eq⟩ := hQ
  set c := polyCentroid v₀
  have hne_c0 : ∀ i : Fin m, v₀ i - c ≠ 0 := by
    intro i heq
    have hvi : v₀ i = c := sub_eq_zero.mp heq
    exact not_mem_convexHull_insert_centroid (by omega) hv₀_pos i
      (by rw [hvi]; exact subset_convexHull ℝ _ (𝓎              c _))
  let φ₀ : Fin m → ℝ := fun i => 𝒬           (toComplex (v₀ i - c))
  have hφ₀_inj : 𝔯                  φ₀ := by
    intro i j hij
    by_contra hne
    have hi_eq := plane_eq_norm_smul_unitVec (v₀ i - c)
    have hj_eq := plane_eq_norm_smul_unitVec (v₀ j - c)
    have hri : 0 < ‖v₀ i - c‖ := norm_pos_iff.mpr (hne_c0 i)
    have hrj : 0 < ‖v₀ j - c‖ := norm_pos_iff.mpr (hne_c0 j)
    simp only [φ₀] at hij
    rcases le_total ‖v₀ i - c‖ ‖v₀ j - c‖ with hle | hle
    · let t := ‖v₀ i - c‖ / ‖v₀ j - c‖
      have ht0 : 0 ≤ t := div_nonneg hri.le hrj.le
      have ht1 : t ≤ 1 := (div_le_one hrj).mpr hle
      have hvi : v₀ i = (1 - t) • c + t • v₀ j := by
        have h1 : v₀ i - c = t • (v₀ j - c) := by
          rw [hi_eq, hj_eq, hij, smul_smul]; congr 1; simp only [t]; field_simp [hrj.ne']
        calc v₀ i = c + (v₀ i - c) := by abel
          _ = c + t • (v₀ j - c) := by rw [h1]
          _ = (1 - t) • c + t • v₀ j := by rw [smul_sub]; module
      exact not_mem_convexHull_insert_centroid (by omega) hv₀_pos i (by
        rw [hvi]
        have h1 : c ∈ convexHull ℝ (insert c (v₀ '' {k | k ≠ i})) :=
          subset_convexHull ℝ _ (𝓎              c _)
        have h2 : v₀ j ∈ convexHull ℝ (insert c (v₀ '' {k | k ≠ i})) :=
          subset_convexHull ℝ _ (𝒿                     c ⟨j, Ne.symm hne, rfl⟩)
        exact convex_convexHull ℝ _ h1 h2 (by linarith) ht0 (by ring))
    · let t := ‖v₀ j - c‖ / ‖v₀ i - c‖
      have ht0 : 0 ≤ t := div_nonneg hrj.le hri.le
      have ht1 : t ≤ 1 := (div_le_one hri).mpr hle
      have hvj : v₀ j = (1 - t) • c + t • v₀ i := by
        have h1 : v₀ j - c = t • (v₀ i - c) := by
          rw [hi_eq, hj_eq, hij, smul_smul]; congr 1; simp only [t]; field_simp [hri.ne']
        calc v₀ j = c + (v₀ j - c) := by abel
          _ = c + t • (v₀ i - c) := by rw [h1]
          _ = (1 - t) • c + t • v₀ i := by rw [smul_sub]; module
      exact not_mem_convexHull_insert_centroid (by omega) hv₀_pos j (by
        rw [hvj]
        have h1 : c ∈ convexHull ℝ (insert c (v₀ '' {k | k ≠ j})) :=
          subset_convexHull ℝ _ (𝓎              c _)
        have h2 : v₀ i ∈ convexHull ℝ (insert c (v₀ '' {k | k ≠ j})) :=
          subset_convexHull ℝ _ (𝒿                     c ⟨i, hne, rfl⟩)
        exact convex_convexHull ℝ _ h1 h2 (by linarith) ht0 (by ring))
  -- Sort vertices by polar angle around c
  let σ : Equiv.Perm (Fin m) := Tuple.sort φ₀
  let v : Fin m → Plane := v₀ ∘ σ
  let φ : Fin m → ℝ := φ₀ ∘ σ
  have hv_pos : ∀ i, v i ∉ convexHull ℝ (v '' {j | j ≠ i}) := by
    intro i hmem
    have himg : v '' {j | j ≠ i} = v₀ '' {k | k ≠ σ i} := by
      ext x; simp only [𝓳            , 𝓁                , v, 𝓈                  ]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨σ j, fun h => hj (σ.injective h), rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact ⟨σ.symm k, fun h => hk (by rw [← h, Equiv.apply_symm_apply]), by simp⟩
    rw [himg] at hmem
    exact hv₀_pos (σ i) hmem
  have hv_range : 𝓘         v = 𝓘         v₀ := σ.surjective.range_comp v₀
  have hc_eq : polyCentroid v = c := by
    simp only [polyCentroid, c, v]
    congr 1
    exact Equiv.sum_comp σ v₀
  have hφ_mono : StrictMono φ :=
    (Tuple.monotone_sort φ₀).strictMono_of_injective (hφ₀_inj.comp σ.injective)
  have hφ_bounds : ∀ i : Fin m, -Real.pi < φ i ∧ φ i ≤ Real.pi :=
    fun i => ⟨𝔁                     _, 𝔐                 _⟩
  have hne_c : ∀ i : Fin m, v i - c ≠ 0 := fun i => hne_c0 (σ i)
  have hnot_coll : ∀ i : Fin m, ∃ j : Fin m, det2 (v i - c) (v j - c) ≠ 0 := by
    intro i; rw [← hc_eq]; exact not_collinear_of_convex_pos hm hv_pos i
  -- Step 1: Consecutive radial angle gaps β i are strictly in (0, π)
  let β : Fin m → ℝ := turnAngles hm φ
  have hβ_valid : ValidTheta hm φ := by
    intro i
    by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi]
      have hpos : 0 < turnAngles hm φ ⟨0, by omega⟩ := by
        simp only [turnAngles, ↓reduceIte]
        linarith [(hφ_bounds ⟨0, by omega⟩).1, (hφ_bounds ⟨m - 1, by omega⟩).2]
      refine ⟨hpos, ?_⟩
      by_contra hge
      have hle_pi : φ ⟨m - 1, by omega⟩ - φ ⟨0, by omega⟩ ≤ Real.pi := by
        simp only [turnAngles, ↓reduceIte] at hge; linarith
      have hdet_nonneg : ∀ j : Fin m, 0 ≤ det2 (v ⟨0, by omega⟩ - c) (v j - c) := by
        intro j
        rw [det2_eq_norm_mul_sin_arg]
        have h1 : 0 ≤ φ j - φ ⟨0, by omega⟩ := sub_nonneg.mpr (hφ_mono.monotone (show (⟨0, by omega⟩ : Fin m) ≤ j by change 0 ≤ j.1; omega))
        have h2 : φ j - φ ⟨0, by omega⟩ ≤ Real.pi :=
          le_trans (sub_le_sub_right (hφ_mono.monotone (show j ≤ ⟨m - 1, by omega⟩ by change j.1 ≤ m - 1; omega)) _) hle_pi
        have hsin : 0 ≤ 𝒜        (φ j - φ ⟨0, by omega⟩) :=
          𝒰                                  h1 h2
        exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hsin
      have hsum0 : ∑ j : Fin m, det2 (v ⟨0, by omega⟩ - c) (v j - c) = 0 := by
        rw [← det2_sum_right, ← hc_eq, sum_sub_polyCentroid (by omega) v]; simp [det2]
      obtain ⟨j, hjne⟩ := hnot_coll ⟨0, by omega⟩
      have hjpos : 0 < det2 (v ⟨0, by omega⟩ - c) (v j - c) := lt_of_le_of_ne (hdet_nonneg j) (Ne.symm hjne)
      have hsum_pos : 0 < ∑ l : Fin m, det2 (v ⟨0, by omega⟩ - c) (v l - c) :=
        𝓧               (fun l _ => hdet_nonneg l) ⟨j, 𝒦               j, hjpos⟩
      linarith
    · have hp_lt : cprev (by omega) i < i := by
        change (cprev (by omega) i).1 < i.1
        rw [cprev_val_pos (by omega) hi0]; omega
      have hpos : 0 < turnAngles hm φ i := by
        simp only [turnAngles, hi0, ↓reduceIte]
        exact sub_pos.mpr (hφ_mono hp_lt)
      refine ⟨hpos, ?_⟩
      by_contra hge
      have hge_pi : Real.pi ≤ φ i - φ (cprev (by omega) i) := by
        simp only [turnAngles, hi0, ↓reduceIte] at hge; linarith
      have hdet_nonpos : ∀ j : Fin m, det2 (v (cprev (by omega) i) - c) (v j - c) ≤ 0 := by
        intro j
        rw [det2_eq_norm_mul_sin_arg]
        have hsin : 𝒜        (φ j - φ (cprev (by omega) i)) ≤ 0 := by
          by_cases hj : j ≤ cprev (by omega) i
          · have hle0 : φ j - φ (cprev (by omega) i) ≤ 0 := sub_nonpos.mpr (hφ_mono.monotone hj)
            have hge_mpi : -Real.pi ≤ φ j - φ (cprev (by omega) i) := by
              linarith [(hφ_bounds j).1, (hφ_bounds i).2, hge_pi]
            have := 𝒰                                  (show 0 ≤ -(φ j - φ (cprev (by omega) i)) by linarith)
              (by linarith)
            rw [𝓍           ] at this; linarith
          · have hge_i : i ≤ j := by
              have h1 : (cprev (by omega) i).1 < j.1 := not_le.mp hj
              rw [cprev_val_pos (by omega) hi0] at h1
              change i.1 ≤ j.1; omega
            have hge' : Real.pi ≤ φ j - φ (cprev (by omega) i) :=
              le_trans hge_pi (sub_le_sub_right (hφ_mono.monotone hge_i) _)
            have hle' : φ j - φ (cprev (by omega) i) ≤ 2 * Real.pi := by
              linarith [(hφ_bounds j).2, (hφ_bounds (cprev (by omega) i)).1]
            have := 𝒰                                 
              (show 0 ≤ 2 * Real.pi - (φ j - φ (cprev (by omega) i)) by linarith) (by linarith)
            rw [𝓃                  ] at this; linarith
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hsin
      have hsum0 : ∑ j : Fin m, det2 (v (cprev (by omega) i) - c) (v j - c) = 0 := by
        rw [← det2_sum_right, ← hc_eq, sum_sub_polyCentroid (by omega) v]; simp [det2]
      obtain ⟨j, hjne⟩ := hnot_coll (cprev (by omega) i)
      have hjneg : det2 (v (cprev (by omega) i) - c) (v j - c) < 0 := lt_of_le_of_ne (hdet_nonpos j) hjne
      have hsum_neg : ∑ l : Fin m, det2 (v (cprev (by omega) i) - c) (v l - c) < 0 := by
        have := 𝓧               (fun l _ => neg_nonneg.mpr (hdet_nonpos l))
          ⟨j, 𝒦               j, neg_pos.mpr hjneg⟩
        rw [𝓦                     ] at this; linarith
      linarith
  have hdet_rad_pos : ∀ i : Fin m, 0 < det2 (v (cprev (by omega) i) - c) (v i - c) := by
    intro i
    rw [det2_eq_norm_mul_sin_arg]
    have hsin : 𝒜        (φ i - φ (cprev (by omega) i)) = 𝒜        (turnAngles hm φ i) :=
      (sin_turnAngles hm φ i).symm
    change 0 < ‖v (cprev (by omega) i) - c‖ * ‖v i - c‖ * 𝒜        (φ i - φ (cprev (by omega) i))
    rw [hsin]
    exact mul_pos (mul_pos (norm_pos_iff.mpr (hne_c _)) (norm_pos_iff.mpr (hne_c _)))
      (𝒥                            (hβ_valid i).1 (hβ_valid i).2)
  -- Step 2: Strict half-plane property for every edge v (cprev i) -> v i
  have hedge_pos : ∀ i k : Fin m, k ≠ cprev (by omega) i → k ≠ i →
      0 < det2 (v i - v (cprev (by omega) i)) (v k - v (cprev (by omega) i)) := by
    intro i k hkp hki
    set d := det2 (v (cprev (by omega) i) - c) (v i - c)
    have hd : 0 < d := hdet_rad_pos i
    set a := det2 (v (cprev (by omega) i) - c) (v k - c)
    set b := det2 (v k - c) (v i - c)
    have hrel : det2 (v i - v (cprev (by omega) i)) (v k - v (cprev (by omega) i)) = d - a - b := by
      simp only [det2, a, b, d, PiLp.sub_apply]; ring
    rw [hrel]
    by_contra hle
    have hab_ge : d ≤ a + b := by linarith
    -- Cannot have both a > 0 and b > 0 (polar angle ordering!)
    have hnot_both : ¬ (0 < a ∧ 0 < b) := by
      rintro ⟨ha, hb⟩
      have hsin1 : 0 < 𝒜        (φ k - φ (cprev (by omega) i)) := by
        have h : 0 < det2 (v (cprev (by omega) i) - c) (v k - c) := ha
        rw [det2_eq_norm_mul_sin_arg] at h
        have hnp : 0 < ‖v (cprev (by omega) i) - c‖ * ‖v k - c‖ :=
          mul_pos (norm_pos_iff.mpr (hne_c _)) (norm_pos_iff.mpr (hne_c _))
        exact (mul_pos_iff_of_pos_left hnp).mp h
      have hsin2 : 0 < 𝒜        (φ i - φ k) := by
        have h : 0 < det2 (v k - c) (v i - c) := hb
        rw [det2_eq_norm_mul_sin_arg] at h
        have hnp : 0 < ‖v k - c‖ * ‖v i - c‖ :=
          mul_pos (norm_pos_iff.mpr (hne_c _)) (norm_pos_iff.mpr (hne_c _))
        exact (mul_pos_iff_of_pos_left hnp).mp h
      have hsin_neg_range : ∀ x : ℝ, -Real.pi ≤ x → x ≤ 0 → 𝒜        x ≤ 0 := fun x hx1 hx2 => by
        have := 𝒰                                  (show 0 ≤ -x by linarith) (by linarith)
        rw [𝓍           ] at this; linarith
      have hsin_pi_2pi : ∀ x : ℝ, Real.pi ≤ x → x ≤ 2 * Real.pi → 𝒜        x ≤ 0 := fun x hx1 hx2 => by
        have := 𝒰                                  (show 0 ≤ 2 * Real.pi - x by linarith) (by linarith)
        rw [𝓃                  ] at this; linarith
      by_cases hi0 : i.1 = 0
      · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi] at hsin1 hsin2 hkp hki
        have hp : cprev (by omega : 0 < m) ⟨0, by omega⟩ = ⟨m - 1, by omega⟩ := cprev_zero _
        rw [hp] at hsin1 hkp
        have hk_gt0 : (⟨0, by omega⟩ : Fin m) < k := lt_of_le_of_ne (show (⟨0, by omega⟩ : Fin m) ≤ k by change 0 ≤ k.1; omega) (Ne.symm hki)
        have hk_ltm : k < ⟨m - 1, by omega⟩ := lt_of_le_of_ne (show k ≤ ⟨m - 1, by omega⟩ by change k.1 ≤ m - 1; omega) hkp
        have hlt1 : φ k - φ ⟨m - 1, by omega⟩ < 0 := sub_neg.mpr (hφ_mono hk_ltm)
        have hlt2 : φ ⟨0, by omega⟩ - φ k < 0 := sub_neg.mpr (hφ_mono hk_gt0)
        have h1 : φ k - φ ⟨m - 1, by omega⟩ < -Real.pi := by
          by_contra hge; linarith [hsin_neg_range _ (not_lt.mp hge) hlt1.le]
        have h2 : φ ⟨0, by omega⟩ - φ k < -Real.pi := by
          by_contra hge; linarith [hsin_neg_range _ (not_lt.mp hge) hlt2.le]
        linarith [(hφ_bounds ⟨0, by omega⟩).1, (hφ_bounds ⟨m - 1, by omega⟩).2]
      · have hp_lt_i : cprev (by omega) i < i := by
          change (cprev (by omega) i).1 < i.1; rw [cprev_val_pos (by omega) hi0]; omega
        have hgap : φ i - φ (cprev (by omega) i) < Real.pi := by
          have := (hβ_valid i).2; simp only [turnAngles, hi0, ↓reduceIte] at this; exact this
        have hgap_pos : 0 < φ i - φ (cprev (by omega) i) := sub_pos.mpr (hφ_mono hp_lt_i)
        by_cases hk_lt : k < cprev (by omega) i
        · have hneg1 : φ k - φ (cprev (by omega) i) < 0 := sub_neg.mpr (hφ_mono hk_lt)
          have h1 : φ k - φ (cprev (by omega) i) < -Real.pi := by
            by_contra hge; linarith [hsin_neg_range _ (not_lt.mp hge) hneg1.le]
          have h2_ge : Real.pi ≤ φ i - φ k := by linarith
          have h2_le : φ i - φ k ≤ 2 * Real.pi := by linarith [(hφ_bounds i).2, (hφ_bounds k).1]
          linarith [hsin_pi_2pi _ h2_ge h2_le]
        · have hk_gt_i : i < k := by
            have h1 : (cprev (by omega) i).1 < k.1 := lt_of_le_of_ne (not_lt.mp hk_lt) (fun h => hkp (Fin.ext h.symm))
            rw [cprev_val_pos (by omega) hi0] at h1
            have h2 : i.1 ≠ k.1 := fun h => hki (Fin.ext h.symm)
            change i.1 < k.1; omega
          have hneg2 : φ i - φ k < 0 := sub_neg.mpr (hφ_mono hk_gt_i)
          have h2 : φ i - φ k < -Real.pi := by
            by_contra hge; linarith [hsin_neg_range _ (not_lt.mp hge) hneg2.le]
          have h1_ge : Real.pi ≤ φ k - φ (cprev (by omega) i) := by linarith
          have h1_le : φ k - φ (cprev (by omega) i) ≤ 2 * Real.pi := by
            linarith [(hφ_bounds k).2, (hφ_bounds (cprev (by omega) i)).1]
          linarith [hsin_pi_2pi _ h1_ge h1_le]
    have hcr := det2_cramer (v (cprev (by omega) i) - c) (v i - c) (v k - c)
    by_cases ha : 0 < a
    · have hb : b ≤ 0 := not_lt.mp (fun h => hnot_both ⟨ha, h⟩)
      have hvi_eq : v i = (d / a) • v k + ((-b) / a) • v (cprev (by omega) i) + ((a + b - d) / a) • c := by
        have h1 : a • (v i - c) = d • (v k - c) + (-b) • (v (cprev (by omega) i) - c) := by
          have : d • (v k - c) = b • (v (cprev (by omega) i) - c) + a • (v i - c) := hcr
          rw [this, neg_smul]; abel
        have h2 : a • v i = d • v k + (-b) • v (cprev (by omega) i) + (a + b - d) • c := by
          rw [smul_sub, smul_sub, smul_sub] at h1
          have : a • v i = (d • v k - d • c) + ((-b) • v (cprev (by omega) i) - (-b) • c) + a • c := by
            rw [← h1]; abel
          rw [this]; module
        have h3 := congrArg (fun x => a⁻¹ • x) h2
        simp only [inv_smul_smul₀ ha.ne', smul_add, smul_smul] at h3
        simpa only [div_eq_inv_mul] using h3
      have hmem : v i ∈ convexHull ℝ (insert c (v '' {j | j ≠ i})) := by
        rw [hvi_eq]
        have hconv := convex_convexHull ℝ (insert c (v '' {j | j ≠ i}))
        have hvk_m : v k ∈ convexHull ℝ (insert c (v '' {j | j ≠ i})) :=
          subset_convexHull ℝ _ (𝒿                     c ⟨k, hki, rfl⟩)
        have hvp_m : v (cprev (by omega) i) ∈ convexHull ℝ (insert c (v '' {j | j ≠ i})) :=
          subset_convexHull ℝ _ (𝒿                     c ⟨cprev (by omega) i, cprev_ne (by omega) i, rfl⟩)
        have hc_m : c ∈ convexHull ℝ (insert c (v '' {j | j ≠ i})) :=
          subset_convexHull ℝ _ (𝓎              c _)
        have hdb_pos : 0 < d + (-b) := by linarith
        have hpos1 : 0 < (d + (-b)) / a := div_pos hdb_pos ha
        have hseg := hconv hvk_m hvp_m (div_nonneg hd.le hdb_pos.le)
          (div_nonneg (by linarith : 0 ≤ -b) hdb_pos.le) (by field_simp [hdb_pos.ne'])
        have hsum1 : (d + (-b)) / a + (a + b - d) / a = 1 := by
          rw [← add_div]; have : d + (-b) + (a + b - d) = a := by ring
          rw [this, div_self ha.ne']
        have hcomb := hconv hseg hc_m hpos1.le (div_nonneg (by linarith) ha.le) hsum1
        have hrew : ((d + (-b)) / a) • ((d / (d + (-b))) • v k + ((-b) / (d + (-b))) • v (cprev (by omega) i)) +
            ((a + b - d) / a) • c =
            (d / a) • v k + ((-b) / a) • v (cprev (by omega) i) + ((a + b - d) / a) • c := by
          rw [smul_add, smul_smul, smul_smul]
          have hc1 : (d + (-b)) / a * (d / (d + (-b))) = d / a := by field_simp [ha.ne', hdb_pos.ne']
          have hc2 : (d + (-b)) / a * ((-b) / (d + (-b))) = (-b) / a := by field_simp [ha.ne', hdb_pos.ne']
          rw [hc1, hc2]
        rwa [hrew] at hcomb
      rw [← hc_eq] at hmem
      exact not_mem_convexHull_insert_centroid (by omega) hv_pos i hmem
    · have ha' : a ≤ 0 := not_lt.mp ha
      have hb : 0 < b := by linarith
      have hvp_eq : v (cprev (by omega) i) =
          (d / b) • v k + ((-a) / b) • v i + ((a + b - d) / b) • c := by
        have h1 : b • (v (cprev (by omega) i) - c) = d • (v k - c) + (-a) • (v i - c) := by
          have : d • (v k - c) = b • (v (cprev (by omega) i) - c) + a • (v i - c) := hcr
          rw [this, neg_smul]; abel
        have h2 : b • v (cprev (by omega) i) = d • v k + (-a) • v i + (a + b - d) • c := by
          rw [smul_sub, smul_sub, smul_sub] at h1
          have : b • v (cprev (by omega) i) = (d • v k - d • c) + ((-a) • v i - (-a) • c) + b • c := by
            rw [← h1]; abel
          rw [this]; module
        have h3 := congrArg (fun x => b⁻¹ • x) h2
        simp only [inv_smul_smul₀ hb.ne', smul_add, smul_smul] at h3
        simpa only [div_eq_inv_mul] using h3
      have hmem : v (cprev (by omega) i) ∈ convexHull ℝ (insert c (v '' {j | j ≠ cprev (by omega) i})) := by
        rw [hvp_eq]
        have hconv := convex_convexHull ℝ (insert c (v '' {j | j ≠ cprev (by omega) i}))
        have hvk_m : v k ∈ convexHull ℝ (insert c (v '' {j | j ≠ cprev (by omega) i})) :=
          subset_convexHull ℝ _ (𝒿                     c ⟨k, hkp, rfl⟩)
        have hvi_m : v i ∈ convexHull ℝ (insert c (v '' {j | j ≠ cprev (by omega) i})) :=
          subset_convexHull ℝ _ (𝒿                     c ⟨i, (cprev_ne (by omega) i).symm, rfl⟩)
        have hc_m : c ∈ convexHull ℝ (insert c (v '' {j | j ≠ cprev (by omega) i})) :=
          subset_convexHull ℝ _ (𝓎              c _)
        have hda_pos : 0 < d + (-a) := by linarith
        have hpos1 : 0 < (d + (-a)) / b := div_pos hda_pos hb
        have hseg := hconv hvk_m hvi_m (div_nonneg hd.le hda_pos.le)
          (div_nonneg (by linarith : 0 ≤ -a) hda_pos.le) (by field_simp [hda_pos.ne'])
        have hsum1 : (d + (-a)) / b + (a + b - d) / b = 1 := by
          rw [← add_div]; have : d + (-a) + (a + b - d) = b := by ring
          rw [this, div_self hb.ne']
        have hcomb := hconv hseg hc_m hpos1.le (div_nonneg (by linarith) hb.le) hsum1
        have hrew : ((d + (-a)) / b) • ((d / (d + (-a))) • v k + ((-a) / (d + (-a))) • v i) +
            ((a + b - d) / b) • c =
            (d / b) • v k + ((-a) / b) • v i + ((a + b - d) / b) • c := by
          rw [smul_add, smul_smul, smul_smul]
          have hc1 : (d + (-a)) / b * (d / (d + (-a))) = d / b := by field_simp [hb.ne', hda_pos.ne']
          have hc2 : (d + (-a)) / b * ((-a) / (d + (-a))) = (-a) / b := by field_simp [hb.ne', hda_pos.ne']
          rw [hc1, hc2]
        rwa [hrew] at hcomb
      rw [← hc_eq] at hmem
      exact not_mem_convexHull_insert_centroid (by omega) hv_pos (cprev (by omega) i) hmem
  -- Step 3: Construct outward unit normals n i and turning angles α i with ∑ α i = 2π
  have hedge_ne : ∀ i : Fin m, v i - v (cprev (by omega) i) ≠ 0 := by
    intro i heq
    have := hdet_rad_pos i
    have h1 : v i - c = v (cprev (by omega) i) - c := by
      have : v i = v (cprev (by omega) i) := sub_eq_zero.mp heq
      rw [this]
    rw [h1, det2_self] at this
    exact lt_irrefl _ this
  let tvec : Fin m → Plane := fun i => (‖v i - v (cprev (by omega) i)‖⁻¹) • (v i - v (cprev (by omega) i))
  let nvec : Fin m → Plane := fun i => mkPlane (tvec i 1) (-tvec i 0)
  let h : Fin m → ℝ := fun i => ⟪nvec i, v i⟫
  have htvec_norm : ∀ i, ‖tvec i‖ = 1 := fun i => by
    simp only [tvec, norm_smul, 𝓉               , abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hedge_ne i)))]
    exact inv_mul_cancel₀ (norm_pos_iff.mpr (hedge_ne i)).ne'
  have hnvec_norm : ∀ i, ‖nvec i‖ = 1 := fun i => by
    have hsq : ‖nvec i‖ ^ 2 = 1 := by
      rw [norm_sq_plane]
      simp only [nvec, mkPlane_zero, mkPlane_one, neg_sq]
      have := norm_sq_plane (tvec i)
      rw [htvec_norm i, one_pow] at this
      linarith
    nlinarith [norm_nonneg (nvec i)]
  have hinner_nvec : ∀ i x, ⟪nvec i, x - v (cprev (by omega) i)⟫ =
      -‖v i - v (cprev (by omega) i)‖⁻¹ * det2 (v i - v (cprev (by omega) i)) (x - v (cprev (by omega) i)) := by
    intro i x
    rw [inner_plane]
    simp only [nvec, tvec, mkPlane_zero, mkPlane_one, PiLp.smul_apply, smul_eq_mul, det2]
    ring
  have hinner_prev : ∀ i, ⟪nvec i, v (cprev (by omega) i)⟫ = h i := by
    intro i
    have h1 := hinner_nvec i (v i)
    rw [det2_self, mul_zero, inner_sub_right] at h1
    simp only [h]; linarith
  have hinner_c_lt : ∀ i, ⟪nvec i, c⟫ < h i := by
    intro i
    have h1 := hinner_nvec i c
    rw [inner_sub_right, hinner_prev i] at h1
    have hdet_c : det2 (v i - v (cprev (by omega) i)) (c - v (cprev (by omega) i)) =
        det2 (v (cprev (by omega) i) - c) (v i - c) := by
      simp only [det2, PiLp.sub_apply]; ring
    rw [hdet_c] at h1
    have hpos := mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hedge_ne i))) (hdet_rad_pos i)
    linarith
  have hdet_nvec_pos : ∀ i : Fin m, 0 < det2 (nvec (cprev (by omega) i)) (nvec i) := by
    intro i
    have hdet_eq : det2 (nvec (cprev (by omega) i)) (nvec i) = det2 (tvec (cprev (by omega) i)) (tvec i) := by
      simp only [det2, nvec, mkPlane_zero, mkPlane_one]; ring
    rw [hdet_eq]
    simp only [tvec, det2_smul_left, det2_smul_right]
    have h1 : det2 (v (cprev (by omega) i) - v (cprev (by omega) (cprev (by omega) i)))
        (v i - v (cprev (by omega) i)) =
        det2 (v (cprev (by omega) i) - v (cprev (by omega) (cprev (by omega) i)))
          (v i - v (cprev (by omega) (cprev (by omega) i))) := by
      have : v i - v (cprev (by omega) i) =
          (v i - v (cprev (by omega) (cprev (by omega) i))) -
          (v (cprev (by omega) i) - v (cprev (by omega) (cprev (by omega) i))) := by abel
      rw [this, det2_sub_right, det2_self, sub_zero]
    rw [h1]
    have hne1 : i ≠ cprev (by omega) (cprev (by omega) i) := by
      intro heq
      have := congrArg (cnext (by omega)) heq
      rw [cnext_cprev] at this
      exact cnext_ne_cprev hm i this
    have hne2 : i ≠ cprev (by omega) i := (cprev_ne (by omega) i).symm
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hedge_ne _)))
      (mul_pos (inv_pos.mpr (norm_pos_iff.mpr (hedge_ne _)))
        (hedge_pos (cprev (by omega) i) i hne1 hne2))
  let α : Fin m → ℝ := fun i => 𝒬           (toComplex (nvec i) / toComplex (nvec (cprev (by omega) i)))
  have hα_props : ∀ i : Fin m, 0 < α i ∧ α i < Real.pi ∧
      ∀ θ₀ : ℝ, nvec (cprev (by omega) i) = unitVec θ₀ → nvec i = unitVec (θ₀ + α i) :=
    fun i => arg_div_eq_of_pos_det2 (nvec (cprev (by omega) i)) (nvec i)
      (hnvec_norm _) (hnvec_norm _) (hdet_nvec_pos i)
  -- Prove ∑ α i = 2π by telescoping with radial turning angles β i!
  have hα_sum : ∑ i : Fin m, α i = 2 * Real.pi := by
    let γL : Fin m → ℝ := fun i => 𝒬           (toComplex (nvec i) / toComplex (v (cprev (by omega) i) - c))
    let γR : Fin m → ℝ := fun i => 𝒬           (toComplex (v i - c) / toComplex (nvec i))
    have hz_n : ∀ i, toComplex (nvec i) ≠ 0 := fun i h0 => by
      have := toComplex_norm (nvec i); rw [h0, norm_zero, hnvec_norm i] at this; norm_num at this
    have hz_r : ∀ i, toComplex (v i - c) ≠ 0 := fun i h0 => by
      have := toComplex_norm (v i - c); rw [h0, norm_zero] at this
      exact hne_c i (norm_eq_zero.mp this.symm)
    have hγL_bd : ∀ i, -Real.pi / 2 < γL i ∧ γL i < Real.pi / 2 := fun i =>
      arg_div_re_pos (v (cprev (by omega) i) - c) (nvec i) (hne_c _)
        (fun h => by have := hnvec_norm i; rw [h, norm_zero] at this; norm_num at this)
        (by rw [real_inner_comm, inner_sub_right, hinner_prev i]; linarith [hinner_c_lt i])
    have hγR_bd : ∀ i, -Real.pi / 2 < γR i ∧ γR i < Real.pi / 2 := fun i =>
      arg_div_re_pos (nvec i) (v i - c)
        (fun h => by have := hnvec_norm i; rw [h, norm_zero] at this; norm_num at this)
        (hne_c _) (by rw [inner_sub_right]; linarith [hinner_c_lt i])
    have hα_eq : ∀ i : Fin m, α i = γR (cprev (by omega) i) + γL i := by
      intro i
      have hdiv_mul : toComplex (nvec i) / toComplex (nvec (cprev (by omega) i)) =
          (toComplex (v (cprev (by omega) i) - c) / toComplex (nvec (cprev (by omega) i))) *
          (toComplex (nvec i) / toComplex (v (cprev (by omega) i) - c)) := by
        field_simp [hz_n _, hz_r _]
      simp only [α, hdiv_mul]
      exact arg_mul_unit_in_open_pi
        (div_ne_zero (hz_r _) (hz_n _)) (div_ne_zero (hz_n _) (hz_r _))
        (hγR_bd (cprev (by omega) i)) (hγL_bd i)
    have hβ_eq : ∀ i : Fin m, turnAngles hm φ i = γL i + γR i := by
      intro i
      have hdiv_mul : toComplex (v i - c) / toComplex (v (cprev (by omega) i) - c) =
          (toComplex (nvec i) / toComplex (v (cprev (by omega) i) - c)) *
          (toComplex (v i - c) / toComplex (nvec i)) := by
        field_simp [hz_n _, hz_r _]
      have harg_div : 𝒬           (toComplex (v i - c) / toComplex (v (cprev (by omega) i) - c)) =
          turnAngles hm φ i := by
        have h1 := 𝓂                              (toComplex (v i - c))
        have h2 := 𝓂                              (toComplex (v (cprev (by omega) i) - c))
        have hquot : toComplex (v i - c) / toComplex (v (cprev (by omega) i) - c) =
            ((‖toComplex (v i - c)‖ / ‖toComplex (v (cprev (by omega) i) - c)‖ : ℝ) : ℂ) *
            𝓐           (((turnAngles hm φ i : ℝ) : ℂ) * Complex.I) := by
          conv_lhs => rw [← h1, ← h2]
          have hexp_eq : 𝓐           (↑(φ i) * Complex.I) / 𝓐           (↑(φ (cprev (by omega) i)) * Complex.I) =
              𝓐           (↑(turnAngles hm φ i) * Complex.I) := by
            rw [← 𝔷              , ← sub_mul]
            simp only [turnAngles]
            split_ifs with h0
            · have hi : i = ⟨0, by omega⟩ := Fin.ext h0
              rw [hi, cprev_zero]
              have hrew : ((φ ⟨0, by omega⟩ + 2 * Real.pi - φ ⟨m - 1, by omega⟩ : ℝ) : ℂ) * Complex.I =
                  (((φ ⟨0, by omega⟩ : ℂ) - (φ ⟨m - 1, by omega⟩ : ℂ)) * Complex.I) + 2 * Real.pi * Complex.I := by
                push_cast; ring
              rw [hrew, 𝔖              , 𝔶                       , mul_one]
            · push_cast; rfl
          have hdiv_r : ((‖toComplex (v i - c)‖ / ‖toComplex (v (cprev (by omega) i) - c)‖ : ℝ) : ℂ) =
              (‖toComplex (v i - c)‖ : ℂ) / (‖toComplex (v (cprev (by omega) i) - c)‖ : ℂ) := by push_cast; rfl
          rw [hdiv_r, ← hexp_eq]
          change (↑‖toComplex (v i - c)‖ * 𝓐           (↑(φ i) * Complex.I)) /
              (↑‖toComplex (v (cprev (by omega) i) - c)‖ * 𝓐           (↑(φ (cprev (by omega) i)) * Complex.I)) = _
          ring
        rw [hquot, 𝔄                    _ (div_pos (norm_pos_iff.mpr (hz_r _)) (norm_pos_iff.mpr (hz_r _))),
          𝔂                    ]
        exact (toIocMod_eq_self (by positivity : 0 < 2 * Real.pi)).mpr
          ⟨by linarith [(hβ_valid i).1, 𝒹          ], by linarith [(hβ_valid i).2]⟩
      rw [← harg_div, hdiv_mul]
      exact arg_mul_unit_in_open_pi
        (div_ne_zero (hz_n _) (hz_r _)) (div_ne_zero (hz_r _) (hz_n _))
        (hγL_bd i) (hγR_bd i)
    calc ∑ i : Fin m, α i
        = ∑ i : Fin m, (γR (cprev (by omega) i) + γL i) := 𝒲                rfl fun i _ => hα_eq i
      _ = (∑ i : Fin m, γR (cprev (by omega) i)) + ∑ i : Fin m, γL i := 𝒴                     
      _ = (∑ i : Fin m, γR i) + ∑ i : Fin m, γL i := by
          rw [sum_cprev (by omega) γR]
      _ = ∑ i : Fin m, (γL i + γR i) := by rw [add_comm, 𝒴                     ]
      _ = ∑ i : Fin m, turnAngles hm φ i := 𝒲                rfl fun i _ => (hβ_eq i).symm
      _ = 2 * Real.pi := turnAngles_sum hm φ
  -- Step 4: Build θ : Fin m → ℝ cumulatively from α
  let θ : Fin m → ℝ := fun i =>
    𝒬           (toComplex (nvec ⟨0, by omega⟩)) +
      ∑ k ∈ 𝒩.filter           (fun j : Fin m => 1 ≤ j.1 ∧ j.1 ≤ i.1), α k
  have hθ_step : ∀ i : Fin m, i.1 ≠ 0 → θ i - θ (cprev (by omega) i) = α i := by
    intro i hi0
    have hp : (cprev (by omega) i).1 = i.1 - 1 := cprev_val_pos (by omega) hi0
    have hfilt : 𝒩.filter           (fun j : Fin m => 1 ≤ j.1 ∧ j.1 ≤ i.1) =
        insert i (𝒩.filter           (fun j : Fin m => 1 ≤ j.1 ∧ j.1 ≤ (cprev (by omega) i).1)) := by
      ext j
      simp only [𝒪                , 𝒦              , true_and, 𝓌                , Fin.ext_iff, hp]
      omega
    have hnotmem : i ∉ 𝒩.filter           (fun j : Fin m => 1 ≤ j.1 ∧ j.1 ≤ (cprev (by omega) i).1) := by
      simp [hp]; omega
    simp only [θ, hfilt, 𝓠                 hnotmem]
    ring
  have hturn_eq : ∀ i : Fin m, turnAngles hm θ i = α i := by
    intro i
    by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi]
      simp only [turnAngles, ↓reduceIte]
      have h0_filt : 𝒩.filter           (fun j : Fin m => 1 ≤ j.1 ∧ j.1 ≤ 0) = ∅ := by
        ext j; simp; omega
      have hlast_filt : 𝒩.filter           (fun j : Fin m => 1 ≤ j.1 ∧ j.1 ≤ m - 1) =
          𝒩.erase           ⟨0, by omega⟩ := by
        ext j
        simp only [𝒪                , 𝒦              , true_and, 𝕊               , and_true, ne_eq, Fin.ext_iff]
        have hj := j.2
        omega
      simp only [θ, h0_filt, 𝔓               , add_zero, hlast_filt]
      have hsplit := 𝔉                    𝒩           α (𝒦               ⟨0, by omega⟩)
      linarith [hα_sum]
    · simp only [turnAngles, hi0, ↓reduceIte]
      exact hθ_step i hi0
  have hθ_valid : ValidTheta hm θ := fun i => by
    rw [hturn_eq i]; exact ⟨(hα_props i).1, (hα_props i).2.1⟩
  have hunit_eq : ∀ i : Fin m, unitVec (θ i) = nvec i := by
    have hind : ∀ k : ℕ, (hk : k < m) → unitVec (θ ⟨k, hk⟩) = nvec ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0_filt : 𝒩.filter           (fun j : Fin m => 1 ≤ j.1 ∧ j.1 ≤ 0) = ∅ := by
          ext j; simp; omega
        have hθ0 : θ ⟨0, hk⟩ = 𝒬           (toComplex (nvec ⟨0, by omega⟩)) := by
          simp only [θ, h0_filt, 𝔓               , add_zero]
        rw [hθ0]
        have := plane_eq_norm_smul_unitVec (nvec ⟨0, by omega⟩)
        rw [hnvec_norm, one_smul] at this
        exact this.symm
      | succ k ihk =>
        intro hk
        have hprev : cprev (by omega : 0 < m) ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by
          ext; rw [cprev_val_pos (by omega) (by simp)]; simp
        have hstep := hθ_step ⟨k + 1, hk⟩ (by simp)
        rw [hprev] at hstep
        have hθ_eq : θ ⟨k + 1, hk⟩ = θ ⟨k, by omega⟩ + α ⟨k + 1, hk⟩ := by linarith
        rw [hθ_eq]
        have hprop := (hα_props ⟨k + 1, hk⟩).2.2 (θ ⟨k, by omega⟩)
        rw [hprev] at hprop
        exact (hprop (ihk (by omega)).symm).symm
    intro i
    exact hind i.1 i.2
  have htang_eq : ∀ i : Fin m, tangVec (θ i) = tvec i := by
    intro i
    have hu := hunit_eq i
    have h0 := congrArg (fun x : Plane => x 0) hu
    have h1 := congrArg (fun x : Plane => x 1) hu
    simp only [unitVec, nvec, mkPlane_zero, mkPlane_one] at h0 h1
    apply plane_ext
    · simp only [tangVec, mkPlane_zero]; linarith
    · simp only [tangVec, mkPlane_one]; exact h0
  -- Step 5: Match cramerVert hm θ h with v and edgeLen with ‖v i - v (cprev i)‖ > 0!
  have hcramer_eq : ∀ i : Fin m, cramerVert hm θ h i = v i := by
    intro i
    have h1 : ⟪unitVec (θ i), cramerVert hm θ h i - v i⟫ = 0 := by
      rw [inner_sub_right, inner_cramerVert_self hm hθ_valid h i, hunit_eq i]; simp [h]
    have h2 : ⟪unitVec (θ (cnext (by omega) i)), cramerVert hm θ h i - v i⟫ = 0 := by
      rw [inner_sub_right, inner_cramerVert_next hm hθ_valid h i, hunit_eq _]
      have hp := hinner_prev (cnext (by omega) i)
      rw [cprev_cnext] at hp
      rw [hp, sub_self]
    have hdet_ne : det2 (unitVec (θ i)) (unitVec (θ (cnext (by omega) i))) ≠ 0 := by
      rw [det2_unitVec_unitVec]
      have hsin := sin_turnAngles hm θ (cnext (by omega) i)
      rw [cprev_cnext] at hsin
      rw [← hsin]
      exact (𝒥                            (hθ_valid _).1 (hθ_valid _).2).ne'
    rw [inner_plane] at h1 h2
    simp only [unitVec, mkPlane_zero, mkPlane_one] at h1 h2
    have hdet_eq : 𝒞        (θ i) * 𝒜        (θ (cnext (by omega) i)) -
        𝒜        (θ i) * 𝒞        (θ (cnext (by omega) i)) ≠ 0 := by
      simpa [det2, unitVec, mkPlane_zero, mkPlane_one] using hdet_ne
    have hx0 : (cramerVert hm θ h i - v i) 0 = 0 := by
      have : (𝒞        (θ i) * 𝒜        (θ (cnext (by omega) i)) -
          𝒜        (θ i) * 𝒞        (θ (cnext (by omega) i))) * (cramerVert hm θ h i - v i) 0 = 0 := by
        linear_combination 𝒜        (θ (cnext (by omega) i)) * h1 - 𝒜        (θ i) * h2
      exact (mul_eq_zero.mp this).resolve_left hdet_eq
    have hx1 : (cramerVert hm θ h i - v i) 1 = 0 := by
      have : (𝒞        (θ i) * 𝒜        (θ (cnext (by omega) i)) -
          𝒜        (θ i) * 𝒞        (θ (cnext (by omega) i))) * (cramerVert hm θ h i - v i) 1 = 0 := by
        linear_combination -𝒞        (θ (cnext (by omega) i)) * h1 + 𝒞        (θ i) * h2
      exact (mul_eq_zero.mp this).resolve_left hdet_eq
    exact sub_eq_zero.mp (plane_ext hx0 hx1)
  have hL_pos : ∀ i : Fin m, 0 < edgeLen (by omega) (turnAngles hm θ) h i := by
    intro i
    have hsub := cramerVert_sub_prev hm hθ_valid h i
    rw [hcramer_eq i, hcramer_eq (cprev (by omega) i), htang_eq i] at hsub
    have hin := congrArg (fun x => ⟪tvec i, x⟫) hsub
    rw [inner_smul_right, real_inner_self_eq_norm_sq, htvec_norm i, one_pow, mul_one] at hin
    have htv : v i - v (cprev (by omega) i) = ‖v i - v (cprev (by omega) i)‖ • tvec i := by
      simp only [tvec, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr (hedge_ne i)).ne', one_smul]
    rw [htv, inner_smul_right, real_inner_self_eq_norm_sq, htvec_norm i, one_pow, mul_one] at hin
    rw [← hin]
    exact norm_pos_iff.mpr (hedge_ne i)
  refine ⟨θ, h, hθ_valid, hL_pos, ?_⟩
  have hrange_eq : 𝓘         (cramerVert hm θ h) = 𝓘         v := by
    ext x; simp [hcramer_eq]
  rw [hQ_eq, ← hv_range, ← hrange_eq, (HPoly_eq_iUnion_triangles_and_convexHull hm hθ_valid hL_pos).1]

/-! ### Section 5: Main theorem (both area and perimeter conjuncts) -/

private lemma sharesEdge_of_two_contact_points {m : ℕ} {θ h : Fin m → ℝ} {P : Set Plane}
    (hP_conv : Convex ℝ P) (hP_closed : IsClosed P) (hPQ : P ⊆ HPoly θ h)
    {i : Fin m} {a b : Plane} (hab : a ≠ b)
    (haP : a ∈ P) (hbP : b ∈ P)
    (ha_eq : ⟪unitVec (θ i), a⟫ = h i) (hb_eq : ⟪unitVec (θ i), b⟫ = h i) :
    SharesEdge P (HPoly θ h) := by
  refine ⟨a, b, hab, ?_⟩
  intro x hx
  have hxP : x ∈ P := hP_conv.segment_subset haP hbP hx
  have hxQ : x ∈ HPoly θ h := hPQ hxP
  have hx_eq : ⟪unitVec (θ i), x⟫ = h i := by
    obtain ⟨r, s, _, _, hrs, rfl⟩ := hx
    rw [inner_add_right, inner_smul_right, inner_smul_right, ha_eq, hb_eq, ← add_mul, hrs, one_mul]
  have hQ_closed : IsClosed (HPoly θ h) :=
    isClosed_iInter fun k => isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hnot_intQ : x ∉ interior (HPoly θ h) := by
    intro hxint
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
    have hin : x + (r / 2) • unitVec (θ i) ∈ HPoly θ h := by
      apply interior_subset
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_unitVec, mul_one,
        𝓉               , abs_of_pos (by positivity)]
      linarith
    have hle : ⟪unitVec (θ i), x + (r / 2) • unitVec (θ i)⟫ ≤ h i := (𝒳.mp              hin) i
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_unitVec, hx_eq] at hle
    nlinarith
  have hnot_intP : x ∉ interior P := fun hxint => hnot_intQ (interior_mono hPQ hxint)
  exact ⟨⟨by rw [hP_closed.closure_eq]; exact hxP, hnot_intP⟩,
    ⟨by rw [hQ_closed.closure_eq]; exact hxQ, hnot_intQ⟩⟩

private lemma exists_better_both_of_not_sharesEdge {m n : ℕ} (hm : 3 ≤ m) (hmn : m < n)
    {P Q : Set Plane} (hP : IsConvexPolygon n P) (hQ : IsConvexPolygon m Q) (hPQ : P ⊆ Q)
    (hnot : ¬ SharesEdge P Q) :
    (∃ Q' : Set Plane, IsConvexPolygon m Q' ∧ P ⊆ Q' ∧ volume Q' < volume Q) ∧
    (∃ Q' : Set Plane, IsConvexPolygon m Q' ∧ P ⊆ Q' ∧ perimeter Q' < perimeter Q) := by
  obtain ⟨θ, h, hθ, hL, hQ_eq⟩ := isConvexPolygon_to_HPoly hm hQ
  rw [hQ_eq] at hPQ hnot ⊢
  obtain ⟨w, _, hP_eq⟩ := hP
  have hP_conv : Convex ℝ P := by rw [hP_eq]; exact convex_convexHull ℝ _
  have hP_closed : IsClosed P := by
    rw [hP_eq]; exact ((Set.finite_range w).isCompact_convexHull ℝ).isClosed
  have hw_in_P : ∀ j : Fin n, w j ∈ P := fun j => by
    rw [hP_eq]; exact subset_convexHull ℝ _ (𝓛                  j)
  have hw_le : ∀ (i : Fin m) (j : Fin n), ⟪unitVec (θ i), w j⟫ ≤ h i :=
    fun i j => (𝒳.mp              (hPQ (hw_in_P j))) i
  have hn_pos : 0 < n := by omega
  set α := turnAngles hm θ
  have hα : ValidAngles α := validAngles_of_validTheta hm hθ
  have hAh_pos : 0 < polyArea (by omega) α h := polyArea_pos_of_valid hm hθ hL
  have hPh_pos : 0 < polyPerim (by omega) α h :=
    𝔟              (fun i _ => hL i) ⟨⟨0, by omega⟩, 𝒦               _⟩
  have hvolQ : volume (HPoly θ h) = 𝒶              (polyArea (by omega) α h) := volume_HPoly hm hθ hL
  have hperQ : perimeter (HPoly θ h) = 𝒶              (polyPerim (by omega) α h) := perimeter_HPoly hm hθ hL
  by_cases hmiss : ∃ i₀ : Fin m, ∀ j : Fin n, ⟪unitVec (θ i₀), w j⟫ < h i₀
  · -- Case 1: Some side i₀ misses P completely → push side i₀ inward by tiny δ > 0!
    obtain ⟨i₀, hi₀⟩ := hmiss
    let e0 : Fin m → ℝ := fun k => if k = i₀ then 1 else 0
    let gap : ℝ := 𝒩.inf'           ⟨⟨0, hn_pos⟩, 𝒦               _⟩ (fun j : Fin n => h i₀ - ⟪unitVec (θ i₀), w j⟫)
    have hgap_pos : 0 < gap :=
      (𝓗                  _).mpr fun j _ => by linarith [hi₀ j]
    -- Find δ > 0 small enough for edgeLen > 0 AND polyArea decrease AND gap
    have hL_cont : ∀ k : Fin m, Continuous (fun δ : ℝ => edgeLen (by omega) α (fun j => h j - δ * e0 j) k) := by
      intro k
      have : (fun δ : ℝ => edgeLen (by omega) α (fun j => h j - δ * e0 j) k) =
          fun δ => edgeLen (by omega) α h k - δ * edgeLen (by omega) α e0 k := by
        ext δ
        have h1 : (fun j => h j - δ * e0 j) = fun j => h j + (-δ) * e0 j := by ext j; ring
        rw [h1, edgeLen_add, edgeLen_smul]; ring
      rw [this]; fun_prop
    have hex_δL : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₁ →
        ∀ k : Fin m, 0 < edgeLen (by omega) α (fun j => h j - δ * e0 j) k := by
      have heach : ∀ k : Fin m, ∃ d : ℝ, 0 < d ∧ ∀ δ : ℝ, |δ| < d →
          0 < edgeLen (by omega) α (fun j => h j - δ * e0 j) k := by
        intro k
        obtain ⟨d, hd, hball⟩ := Metric.continuousAt_iff.mp ((hL_cont k).continuousAt (x := (0 : ℝ)))
          (edgeLen (by omega) α h k / 2) (by linarith [hL k])
        refine ⟨d, hd, fun δ hδ => ?_⟩
        have hdist := hball (by simpa [𝓖           ] using hδ)
        rw [𝓖           ] at hdist
        have h0' : edgeLen (by omega) α (fun j => h j - 0 * e0 j) k = edgeLen (by omega) α h k := by simp
        rw [h0'] at hdist
        linarith [(abs_lt.mp hdist).1, hL k]
      choose d hd_pos hd_spec using heach
      let δ₁ := 𝒩.inf'           ⟨⟨0, by omega⟩, 𝒦               _⟩ d
      refine ⟨δ₁, (𝓗                  _).mpr (fun k _ => hd_pos k), fun δ hδ0 hδ1 k => ?_⟩
      exact hd_spec k δ (by rw [abs_of_pos hδ0]; exact lt_of_lt_of_le hδ1 (𝓭              d (𝒦               k)))
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hex_δL
    -- Compute area expansion for h - δ e0:
    have hmixed_e0 : 2 * polyMixed (by omega) α h e0 = edgeLen (by omega) α h i₀ := by
      rw [polyMixed_symm]
      unfold polyMixed
      have hsum : ∑ k : Fin m, e0 k * edgeLen (by omega) α h k = edgeLen (by omega) α h i₀ := by
        simp [e0]
      rw [hsum]; ring
    have harea_exp : ∀ δ : ℝ, polyArea (by omega) α (fun j => h j - δ * e0 j) =
        polyArea (by omega) α h - δ * edgeLen (by omega) α h i₀ + δ ^ 2 * polyArea (by omega) α e0 := by
      intro δ
      have h1 : (fun j => h j - δ * e0 j) = fun j => 1 * h j + (-δ) * e0 j := by ext j; ring
      rw [h1, polyArea_linear_comb]
      linear_combination -δ * hmixed_e0
    have hperim_exp : ∀ δ : ℝ, polyPerim (by omega) α (fun j => h j - δ * e0 j) =
        polyPerim (by omega) α h - δ * (((1 - 𝒞        (α i₀)) / 𝒜        (α i₀)) +
          ((1 - 𝒞        (α (cnext (by omega) i₀))) / 𝒜        (α (cnext (by omega) i₀)))) := by
      intro δ
      have h1 : (fun j => h j - δ * e0 j) = fun j => h j + (-δ) * e0 j := by ext j; ring
      rw [h1, polyPerim_add, polyPerim_smul, polyPerim_eq_weighted_sum _ α e0]
      have hsum : ∑ i : Fin m, (((1 - 𝒞        (α i)) / 𝒜        (α i)) +
          ((1 - 𝒞        (α (cnext (by omega) i))) / 𝒜        (α (cnext (by omega) i)))) * e0 i =
          ((1 - 𝒞        (α i₀)) / 𝒜        (α i₀)) +
            ((1 - 𝒞        (α (cnext (by omega) i₀))) / 𝒜        (α (cnext (by omega) i₀))) := by
        simp [e0]
      rw [hsum]; ring
    let δ := min (gap / 2) (min (δ₁ / 2) (edgeLen (by omega) α h i₀ / (2 * (|polyArea (by omega) α e0| + 1))))
    have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (div_pos (hL i₀) (by positivity)))
    have hδ_lt_gap : δ < gap := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hδ_lt_δ1 : δ < δ₁ := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
    have hδ_le_area : δ ≤ edgeLen (by omega) α h i₀ / (2 * (|polyArea (by omega) α e0| + 1)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    let h' : Fin m → ℝ := fun j => h j - δ * e0 j
    have hL' : ∀ k : Fin m, 0 < edgeLen (by omega) α h' k := hδ₁ δ hδ_pos hδ_lt_δ1
    have hQ'_poly : IsConvexPolygon m (HPoly θ h') := isConvexPolygon_HPoly hm hθ hL'
    have hPQ' : P ⊆ HPoly θ h' := by
      rw [hP_eq]
      have hconv : Convex ℝ (HPoly θ h') := convex_iInter fun k => convex_halfplane _ _
      refine convexHull_min ?_ hconv
      rintro _ ⟨j, rfl⟩
      refine 𝒳.mpr              fun k => ?_
      change ⟪unitVec (θ k), w j⟫ ≤ h' k
      simp only [h', e0]
      split_ifs with hki
      · subst hki
        have hgap_le : gap ≤ h k - ⟪unitVec (θ k), w j⟫ := 𝓭              _ (𝒦               j)
        linarith
      · simpa using hw_le k j
    have hA_lt : polyArea (by omega) α h' < polyArea (by omega) α h := by
      rw [harea_exp]
      have h1 : δ * (2 * (|polyArea (by omega) α e0| + 1)) ≤ edgeLen (by omega) α h i₀ :=
        (le_div_iff₀ (by positivity)).mp hδ_le_area
      have h1' : δ * (δ * (2 * (|polyArea (by omega) α e0| + 1))) ≤ δ * edgeLen (by omega) α h i₀ :=
        mul_le_mul_of_nonneg_left h1 hδ_pos.le
      have h2 : δ ^ 2 * polyArea (by omega) α e0 ≤ δ ^ 2 * |polyArea (by omega) α e0| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg δ)
      nlinarith [sq_pos_of_pos hδ_pos, abs_nonneg (polyArea (by omega) α e0)]
    have hP_lt : polyPerim (by omega) α h' < polyPerim (by omega) α h := by
      rw [hperim_exp]
      have hc1 : 0 < (1 - 𝒞        (α i₀)) / 𝒜        (α i₀) := by
        refine div_pos ?_ (𝒥                            (hα.1 i₀).1 (hα.1 i₀).2)
        have hcos := 𝒾                     (show (0 : ℝ) ∈ Set.Icc 0 Real.pi by constructor <;> linarith [𝒹          ])
          (show α i₀ ∈ Set.Icc 0 Real.pi by exact ⟨(hα.1 i₀).1.le, (hα.1 i₀).2.le⟩) (hα.1 i₀).1
        rw [𝓋            ] at hcos; linarith
      have hc2 : 0 < (1 - 𝒞        (α (cnext (by omega) i₀))) / 𝒜        (α (cnext (by omega) i₀)) := by
        refine div_pos ?_ (𝒥                            (hα.1 _).1 (hα.1 _).2)
        have hcos := 𝒾                     (show (0 : ℝ) ∈ Set.Icc 0 Real.pi by constructor <;> linarith [𝒹          ])
          (show α (cnext (by omega) i₀) ∈ Set.Icc 0 Real.pi by exact ⟨(hα.1 _).1.le, (hα.1 _).2.le⟩) (hα.1 _).1
        rw [𝓋            ] at hcos; linarith
      nlinarith
    have hvol_lt : volume (HPoly θ h') < volume (HPoly θ h) := by
      rw [volume_HPoly hm hθ hL', hvolQ]
      exact (𝓅                            hAh_pos).mpr hA_lt
    have hper_lt : perimeter (HPoly θ h') < perimeter (HPoly θ h) := by
      rw [perimeter_HPoly hm hθ hL', hperQ]
      exact (𝓅                            hPh_pos).mpr hP_lt
    exact ⟨⟨HPoly θ h', hQ'_poly, hPQ', hvol_lt⟩, ⟨HPoly θ h', hQ'_poly, hPQ', hper_lt⟩⟩
  · -- Case 2: Every side i touches P at a unique vertex p i = w (j i) → rigid rotation!
    push Not at hmiss
    have hex_v : ∀ i : Fin m, ∃ j : Fin n, ⟪unitVec (θ i), w j⟫ = h i := fun i => by
      obtain ⟨j, hj⟩ := hmiss i
      exact ⟨j, le_antisymm (hw_le i j) hj⟩
    choose idx hidx using hex_v
    let p : Fin m → Plane := fun i => w (idx i)
    have hp_eq : ∀ i : Fin m, ⟪unitVec (θ i), p i⟫ = h i := hidx
    have hstrict_other : ∀ (i : Fin m) (j : Fin n), w j ≠ p i → ⟪unitVec (θ i), w j⟫ < h i := by
      intro i j hne
      refine lt_of_le_of_ne (hw_le i j) ?_
      intro heq
      exact hnot (sharesEdge_of_two_contact_points hP_conv hP_closed hPQ hne
        (hw_in_P j) (hw_in_P (idx i)) heq (hp_eq i))
    let k : Fin m → ℝ := fun i => ⟪tangVec (θ i), p i⟫
    let hrot : ℝ → Fin m → ℝ := fun t i => 𝒞        t * h i + 𝒜        t * k i
    have hhrot_eq : ∀ (t : ℝ) (i : Fin m), hrot t i = ⟪unitVec (θ i + t), p i⟫ := by
      intro t i
      rw [unitVec_add, inner_add_left, inner_smul_left, inner_smul_left,
        conj_trivial, conj_trivial, hp_eq i]
    -- Find ε > 0 such that for all |t| < ε, all edgeLen > 0 and all w j lie in HPoly (θ + t) (hrot t)
    have hex_eps_L : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ t : ℝ, |t| < ε₁ →
        ∀ i : Fin m, 0 < edgeLen (by omega) α (hrot t) i := by
      have heach : ∀ i : Fin m, ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, |t| < d →
          0 < edgeLen (by omega) α (hrot t) i := by
        intro i
        have hcont : Continuous (fun t : ℝ => edgeLen (by omega) α (hrot t) i) := by
          have : (fun t : ℝ => edgeLen (by omega) α (hrot t) i) =
              fun t => 𝒞        t * edgeLen (by omega) α h i + 𝒜        t * edgeLen (by omega) α k i := by
            ext t; simp only [hrot, edgeLen_add, edgeLen_smul]
          rw [this]; fun_prop
        obtain ⟨d, hd, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (0 : ℝ)))
          (edgeLen (by omega) α h i / 2) (by linarith [hL i])
        refine ⟨d, hd, fun t ht => ?_⟩
        have hdist := hball (by simpa [𝓖           ] using ht)
        rw [𝓖           ] at hdist
        have h0 : edgeLen (by omega) α (hrot 0) i = edgeLen (by omega) α h i := by
          simp [hrot]
        rw [h0] at hdist
        linarith [(abs_lt.mp hdist).1, hL i]
      choose d hd_pos hd_spec using heach
      let ε₁ := 𝒩.inf'           ⟨⟨0, by omega⟩, 𝒦               _⟩ d
      refine ⟨ε₁, (𝓗                  _).mpr (fun i _ => hd_pos i), fun t ht i => ?_⟩
      exact hd_spec i t (lt_of_lt_of_le ht (𝓭              d (𝒦               i)))
    have hex_eps_P : ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ t : ℝ, |t| < ε₂ →
        ∀ (i : Fin m) (j : Fin n), ⟪unitVec (θ i + t), w j⟫ ≤ hrot t i := by
      have heach : ∀ pair : Fin m × Fin n, ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, |t| < d →
          ⟪unitVec (θ pair.1 + t), w pair.2⟫ ≤ hrot t pair.1 := by
        rintro ⟨i, j⟩
        by_cases hweq : w j = p i
        · refine ⟨1, zero_lt_one, fun t _ => ?_⟩
          rw [hweq, hhrot_eq t i]
        · have hlt0 : ⟪unitVec (θ i), w j - p i⟫ < 0 := by
            rw [inner_sub_right, hp_eq i]
            exact sub_neg.mpr (hstrict_other i j hweq)
          have hcont : Continuous (fun t : ℝ => ⟪unitVec (θ i + t), w j - p i⟫) := by
            have : (fun t : ℝ => ⟪unitVec (θ i + t), w j - p i⟫) =
                fun t => 𝒞        t * ⟪unitVec (θ i), w j - p i⟫ + 𝒜        t * ⟪tangVec (θ i), w j - p i⟫ := by
              ext t
              rw [unitVec_add, inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
            rw [this]; fun_prop
          obtain ⟨d, hd, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (0 : ℝ)))
            ((-⟪unitVec (θ i), w j - p i⟫) / 2) (by linarith)
          refine ⟨d, hd, fun t ht => ?_⟩
          have hdist := hball (by simpa [𝓖           ] using ht)
          rw [𝓖           , add_zero] at hdist
          have hneg : ⟪unitVec (θ i + t), w j - p i⟫ < 0 := by
            linarith [(abs_lt.mp hdist).2]
          rw [inner_sub_right, ← hhrot_eq t i] at hneg
          linarith
      choose d hd_pos hd_spec using heach
      let ε₂ := 𝒩.inf'           ⟨(⟨0, by omega⟩, ⟨0, hn_pos⟩), 𝒦               _⟩ d
      refine ⟨ε₂, (𝓗                  _).mpr (fun p _ => hd_pos p), fun t ht i j => ?_⟩
      exact hd_spec (i, j) t (lt_of_lt_of_le ht (𝓭              d (𝒦               (i, j))))
    obtain ⟨ε₁, hε₁_pos, hε₁⟩ := hex_eps_L
    obtain ⟨ε₂, hε₂_pos, hε₂⟩ := hex_eps_P
    let ε := min ε₁ ε₂
    have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
    have hrot_valid : ∀ t : ℝ, |t| < ε →
        let θt : Fin m → ℝ := fun i => θ i + t
        IsConvexPolygon m (HPoly θt (hrot t)) ∧ P ⊆ HPoly θt (hrot t) ∧
        volume (HPoly θt (hrot t)) = 𝒶              (polyArea (by omega) α (hrot t)) ∧
        perimeter (HPoly θt (hrot t)) = 𝒶              (polyPerim (by omega) α (hrot t)) := by
      intro t ht θt
      have hθt : ValidTheta hm θt := by
        intro i; rw [turnAngles_add_const]; exact hθ i
      have hLt : ∀ i : Fin m, 0 < edgeLen (by omega) (turnAngles hm θt) (hrot t) i := by
        intro i; rw [turnAngles_add_const]; exact hε₁ t (lt_of_lt_of_le ht (min_le_left _ _)) i
      have hPsub : P ⊆ HPoly θt (hrot t) := by
        rw [hP_eq]
        have hconv : Convex ℝ (HPoly θt (hrot t)) := convex_iInter fun k => convex_halfplane _ _
        refine convexHull_min ?_ hconv
        rintro _ ⟨j, rfl⟩
        exact 𝒳.mpr              fun i => hε₂ t (lt_of_lt_of_le ht (min_le_right _ _)) i j
      refine ⟨isConvexPolygon_HPoly hm hθt hLt, hPsub, ?_, ?_⟩
      · rw [volume_HPoly hm hθt hLt, turnAngles_add_const]
      · rw [perimeter_HPoly hm hθt hLt, turnAngles_add_const]
    constructor
    · -- Area improvement
      obtain ⟨t, ht_abs, hAt⟩ := exists_rot_area_lt hm α h k hα hAh_pos hε_pos
      obtain ⟨hpoly, hsub, hvol, _⟩ := hrot_valid t ht_abs
      refine ⟨HPoly (fun i => θ i + t) (hrot t), hpoly, hsub, ?_⟩
      rw [hvol, hvolQ]
      exact (𝓅                            hAh_pos).mpr hAt
    · -- Perimeter improvement
      obtain ⟨t, ht_abs, hPt⟩ := exists_rot_perim_lt (by omega) α h k hPh_pos hε_pos
      obtain ⟨hpoly, hsub, _, hper⟩ := hrot_valid t ht_abs
      refine ⟨HPoly (fun i => θ i + t) (hrot t), hpoly, hsub, ?_⟩
      rw [hper, hperQ]
      exact (𝓅                            hPh_pos).mpr hPt

private theorem mo_451832_main :
    (∀ m n : ℕ, 3 ≤ m → m < n → ∀ P Q : Set Plane, IsConvexPolygon n P →
      IsConvexPolygon m Q → P ⊆ Q →
      (∀ Q' : Set Plane, IsConvexPolygon m Q' → P ⊆ Q' → volume Q ≤ volume Q') →
      SharesEdge P Q) ∧
    (∀ m n : ℕ, 3 ≤ m → m < n → ∀ P Q : Set Plane, IsConvexPolygon n P →
      IsConvexPolygon m Q → P ⊆ Q →
      (∀ Q' : Set Plane, IsConvexPolygon m Q' → P ⊆ Q' → perimeter Q ≤ perimeter Q') →
      SharesEdge P Q) := by
  constructor
  · intro m n hm hmn P Q hP hQ hPQ hmin
    by_contra hnot
    obtain ⟨⟨Q', hQ', hPQ', hlt⟩, _⟩ := exists_better_both_of_not_sharesEdge hm hmn hP hQ hPQ hnot
    exact not_lt_of_ge (hmin Q' hQ' hPQ') hlt
  · intro m n hm hmn P Q hP hQ hPQ hmin
    by_contra hnot
    obtain ⟨_, ⟨Q', hQ', hPQ', hlt⟩⟩ := exists_better_both_of_not_sharesEdge hm hmn hP hQ hPQ hnot
    exact not_lt_of_ge (hmin Q' hQ' hPQ') hlt

end OMA_mo_451832

theorem OMA.solution : type_of% @OMA.S_mo_451832.main :=
  OMA_mo_451832.mo_451832_main
