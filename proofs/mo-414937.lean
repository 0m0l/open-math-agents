import OMAStatements.S_mo_414937
open Bool renaming false_eq_true → 𝔊
open Complex renaming ofReal_re → 𝒶,I_mul_I → 𝓀,normSq_eq_norm_sq → 𝓂,continuous_ofReal → 𝓃,conj_I → 𝓆,norm_real → 𝓋,real_smul → 𝓓,mul_conj → 𝓙,re → 𝓜,ofReal_pow → 𝓠,conj_mul' → 𝓥,ofReal_prod → 𝓪,ofReal_sum → 𝓬,ofReal_one → 𝓭,conj_ofReal → 𝔁,one_re → 𝔍,ofReal_injective → 𝔑,continuous_re → 𝔛,im → 𝔦,ofReal_im → 𝔯,ext → 𝕃,re_add_im → 𝕩,ofReal_zero → 𝕪,ofReal_mul → 𝕫,ofReal → 𝕬,neg_re → 𝕭,neg_im → 𝕮,mul_im → 𝕯,finrank_real_complex → 𝕰,exp_eq_exp_iff_exists_int → 𝕱,continuous_im → 𝕲,conj_im → 𝕳,abs_re_le_norm → 𝕴,abs_im_le_norm → 𝕵,I_re → 𝕶,I_im → 𝕸
open ENNReal renaming ofReal → 𝒢,ofReal_mul → 𝓈,measurable_ofReal → 𝓲,ofReal_le_ofReal → 𝓶,inv_mul_cancel → 𝓹,ofReal_pos → 𝔃,ofReal_inv_of_pos → 𝔏,ofReal_of_nonpos → 𝔐,ofReal_ne_top → 𝔚,ofReal_one → 𝔩,sum_lt_top → 𝕤,one_ne_top → 𝕥,ofReal_zero → 𝕦,ofReal_pow → 𝕧,continuous_ofReal → 𝕨
open Filter renaming eventually_ge_atTop → 𝓘,tendsto_atTop_atTop → Ą,eventually_all → ą
open Finset renaming sum_congr → 𝒾,mem_univ → 𝓊,single_le_sum → 𝓌,sum_eq_zero → 𝓢,sum_nonneg → 𝓦,sum_neg_distrib → 𝓧,sum_mul → 𝓿,sum_eq_single → 𝔀,prod_le_prod → 𝔂,sum_le_sum → 𝔉,univ → 𝔡,add_sum_erase → 𝔥,finite_toSet → 𝔨,prod_eq_one → 𝔮,card_univ → 𝔵,mul_sum → 𝔷,mem_coe → 𝔸,sum_subset → 𝖒,sum_smul → 𝖓,sum_pair → 𝖔,sum_const → 𝖕,sum_attach → 𝖖,subset_univ → 𝖗,prod_pos → 𝖘,prod_ne_zero_iff → 𝖙,prod_insert → 𝖚,prod_image → 𝖛,prod_const → 𝖜,prod_congr → 𝖝,mem_singleton → 𝖞,mem_insert → 𝖟,mem_image → Ā,mem_erase → ā,le_sup → Ă,induction_on → ă
open Fintype renaming card_fin → 𝒽,card → 𝓣,sum_prod_type → 𝔙,sum_sigma → 𝔭,equivFin → 𝕣
open Function renaming support → 𝔈,Injective → 𝔤,mem_support → 𝕠,comp_def → 𝕡,comp_apply → 𝕢
open Matrix renaming unitaryGroup → 𝒞,mul_assoc → 𝒦,smul_mul → 𝒩,one_mul → 𝒪,mul_smul → 𝒯,nonsing_inv_mul → 𝒰,mul_nonsing_inv → 𝒱,smul_apply → 𝒲,mul_one → 𝒳,add_mul → 𝒴,add_apply → 𝒵,mul_add → 𝒷,mem_unitaryGroup_iff → 𝒸,mul_apply → 𝒹,sub_apply → 𝒻,inv_eq_right_inv → 𝓁,one_apply → 𝓅,star_eq_conjTranspose → 𝓇,IsHermitian → 𝓉,conjTranspose_nonsing_inv → 𝓍,sub_mul → 𝓏,det_smul → 𝓑,mem_unitaryGroup_iff' → 𝓒,mul_sub → 𝓖,det_mul → 𝓗,det_conjTranspose → 𝓛,exists_mulVec_eq_zero_iff → 𝓨,det_one → 𝓮,smul_mulVec → 𝓯,mulVec_smul → 𝓰,transpose_transpose → 𝓱,det_of_mem_unitary → 𝓴,mulVec_add → 𝓵,dotProduct_mulVec → 𝓷,det_nonsing_inv → 𝓻,mul_neg → 𝓾,star_mulVec → 𝔄,one_mulVec → 𝔇,det_neg → 𝔎,updateRow_apply → 𝔘,diagonal_apply → 𝔞,adjugate_apply → 𝔟,vecMul_vecMul → 𝔢,eval_charpoly → 𝔣,scalar_apply → 𝔧,mul_inv_rev → 𝔫,det_isEmpty → 𝔬,vecMul_one → 𝔰,sub_mulVec → 𝔱,transpose → 𝔲,map_apply → 𝔳,det_apply → 𝔴,inv_def → 𝔶,transpose_smul → 𝕻,transpose_mul → 𝕼,transpose_add → 𝕽,toSquareBlock_def → 𝕾,toLin' → 𝕿,sum_mulVec → 𝖀,sum_apply → 𝖁,submatrix_apply → 𝖂,reindex_apply → 𝖃,reindex → 𝖄,of → 𝖅,neg_mul → 𝖆,neg_apply → 𝖇,mulVec → 𝖈,invertibleOfIsUnitDet → 𝖉,fromBlocks → 𝖊,det_transpose → 𝖋,det_reindex_self → 𝖌,det_eq_prod_roots_charpoly → 𝖍,det_diagonal → 𝖎,det → 𝖏,charpoly_natDegree_eq_dim → 𝖐,add_mulVec → 𝖑
open Multiset renaming mem_cons_of_mem → 𝓳,mem_toFinset → 𝔔,induction_on → 𝔖,mem_map → 𝔪,prod_nonneg → 𝕛,prod_cons → 𝕜,mem_cons_self → 𝕝,card_map → 𝕞,card_cons → 𝕟
open MvPolynomial renaming eval → 𝒬,X → 𝓩,C → 𝓸,finSuccEquiv → 𝕐,eval_eq_eval_mv_eval' → 𝕒,eval_C → 𝕓,continuous_eval → 𝕔
open Nat renaming div_eq_of_lt → 𝕀,mul_add_div → 𝕂,succ_pos → 𝕍
open Polynomial renaming mem_roots → 𝓺,coeff_map → 𝔓,IsRoot → 𝔜,splits_iff_card_roots → 𝕘,eval_zero → 𝕙,coeff → 𝕚
open Real renaming log → 𝒥,exp → 𝒿,two_pi_pos → 𝓎,norm_eq_abs → 𝓐,sqrt → 𝓔,log_pow → 𝓼,exp_pos → 𝓽,circleAverage → 𝔅,log_nonneg → 𝔹,log_le_log → 𝔾,log_pos → 𝕆,log_inv → 𝕊,volume_real_Ioc_of_le → Ć,volume_Ioc → ć,sqrt_sq → Ĉ,sqrt_pos → ĉ,sqrt_le_sqrt → Ċ,pi_pos → ċ,mul_self_sqrt → Č,measurable_log → č,log_sqrt → Ď,log_mul → ď,log_lt_log → Đ,log_le_sub_one_of_pos → đ,exp_zero → Ē,exp_neg → ē,exp_nat_mul → Ĕ,exp_add → ĕ,circleAverage_def → Ė,add_one_le_exp → ė
open Ring renaming inverse_eq_inv' → 𝓚
open Set renaming univ → 𝓫,sdiff_eq → 𝕌,InjOn → 𝕕


namespace MO414937

open MeasureTheory Filter Set Matrix
open scoped Topology ComplexOrder

/-! ### Section 1: Hermitian coordinates, spectral bounds, and unitary algebra -/

section HermAndUnitary

/-- Real `n × n` coordinate space parameterizing `n × n` complex Hermitian matrices. -/
abbrev HermCoord (n : ℕ) := Fin n → Fin n → ℝ

/-- Map from real `n × n` coordinates to `n × n` complex Hermitian matrices. -/
def toHerm {n : ℕ} (A : HermCoord n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j =>
    if i = j then (A i i : ℂ)
    else if i < j then (A i j : ℂ) + (A j i : ℂ) * Complex.I
    else (A j i : ℂ) - (A i j : ℂ) * Complex.I

/-- Map extracting real `n × n` coordinates from a complex matrix. -/
def fromHerm {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) : HermCoord n :=
  fun i j => if i ≤ j then (H i j).re else (H j i).im

private lemma toHerm_isHermitian {n : ℕ} (A : HermCoord n) : (toHerm A).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, toHerm, RCLike.star_def]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hne : i ≠ j := ne_of_lt hlt
    have hne' : j ≠ i := ne_of_gt hlt
    have hnot : ¬ j < i := not_lt_of_gt hlt
    simp [hne, hne', hlt, hnot]
  · simp
  · have hne : i ≠ j := ne_of_gt hgt
    have hne' : j ≠ i := ne_of_lt hgt
    have hnot : ¬ i < j := not_lt_of_gt hgt
    simp [hne, hne', hgt, hnot, sub_eq_add_neg]

private lemma fromHerm_toHerm {n : ℕ} (A : HermCoord n) : fromHerm (toHerm A) = A := by
  ext i j
  simp only [fromHerm, toHerm]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hle : i ≤ j := le_of_lt hlt
    have hne : i ≠ j := ne_of_lt hlt
    simp [hle, hne, hlt]
  · simp
  · have hnotle : ¬ i ≤ j := not_le_of_gt hgt
    have hne : j ≠ i := ne_of_lt hgt
    simp [hnotle, hne, hgt]

private lemma toHerm_fromHerm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) : toHerm (fromHerm H) = H := by
  ext i j
  simp only [toHerm, fromHerm]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hne : i ≠ j := ne_of_lt hlt
    have hle : i ≤ j := le_of_lt hlt
    have hnotle : ¬ j ≤ i := not_le_of_gt hlt
    simp only [hne, ↓reduceIte, hlt, hle, hnotle]
    exact 𝕩                 (H i j)
  · simp only [↓reduceIte, le_refl]
    have hdiag : star (H i i) = H i i := by
      have := congr_fun (congr_fun hH i) i
      simpa [conjTranspose_apply] using this
    rw [RCLike.star_def] at hdiag
    exact 𝕃           (by simp) (by
      have him := congr_arg 𝔦          hdiag
      simp only [𝕳              ] at him
      simp only [𝔯                ]
      linarith)
  · have hne : i ≠ j := ne_of_gt hgt
    have hnotlt : ¬ i < j := not_lt_of_gt hgt
    have hle : j ≤ i := le_of_lt hgt
    have hnotle : ¬ i ≤ j := not_le_of_gt hgt
    simp only [hne, ↓reduceIte, hnotlt, hle, hnotle]
    have hsym : star (H j i) = H i j := by
      have := congr_fun (congr_fun hH i) j
      simpa [conjTranspose_apply] using this
    rw [← hsym, RCLike.star_def]
    apply 𝕃           <;> simp

private lemma toHerm_add {n : ℕ} (A B : HermCoord n) :
    toHerm (A + B) = toHerm A + toHerm B := by
  ext i j
  simp only [toHerm, Pi.add_apply, 𝒵               ]
  split_ifs <;> push_cast <;> ring

private lemma toHerm_sub {n : ℕ} (A B : HermCoord n) :
    toHerm (A - B) = toHerm A - toHerm B := by
  ext i j
  simp only [toHerm, Pi.sub_apply, 𝒻               ]
  split_ifs <;> push_cast <;> ring

private lemma toHerm_smul {n : ℕ} (r : ℝ) (A : HermCoord n) :
    toHerm (r • A) = r • toHerm A := by
  ext i j
  simp only [toHerm, Pi.smul_apply, 𝒲                , smul_eq_mul, 𝓓                ]
  split_ifs <;> push_cast <;> ring

private lemma fromHerm_add {n : ℕ} (H K : Matrix (Fin n) (Fin n) ℂ) :
    fromHerm (H + K) = fromHerm H + fromHerm K := by
  ext i j
  simp only [fromHerm, Pi.add_apply, 𝒵               ]
  split_ifs <;> simp

private lemma fromHerm_sub {n : ℕ} (H K : Matrix (Fin n) (Fin n) ℂ) :
    fromHerm (H - K) = fromHerm H - fromHerm K := by
  ext i j
  simp only [fromHerm, Pi.sub_apply, 𝒻               ]
  split_ifs <;> simp

private lemma fromHerm_smul {n : ℕ} (r : ℝ) (H : Matrix (Fin n) (Fin n) ℂ) :
    fromHerm (r • H) = r • fromHerm H := by
  ext i j
  simp only [fromHerm, Pi.smul_apply, 𝒲                , smul_eq_mul, 𝓓                ]
  split_ifs <;> simp

private lemma toHerm_continuous (n : ℕ) : Continuous (toHerm (n := n)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [toHerm]
  split_ifs
  · exact 𝓃.comp                         ((continuous_apply i).comp (continuous_apply i))
  · exact (𝓃.comp                         ((continuous_apply j).comp (continuous_apply i))).add
      ((𝓃.comp                         ((continuous_apply i).comp (continuous_apply j))).mul
        continuous_const)
  · exact (𝓃.comp                         ((continuous_apply i).comp (continuous_apply j))).sub
      ((𝓃.comp                         ((continuous_apply j).comp (continuous_apply i))).mul
        continuous_const)

private lemma fromHerm_continuous (n : ℕ) : Continuous (fromHerm (n := n)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [fromHerm]
  split_ifs
  · exact 𝔛.comp                     ((continuous_apply j).comp (continuous_apply i))
  · exact 𝕲.comp                     ((continuous_apply i).comp (continuous_apply j))

/-- Real-linear isomorphism `HermCoord n × HermCoord n ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ`. -/
private noncomputable def hermProdEquiv (n : ℕ) :
    (HermCoord n × HermCoord n) ≃ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun p := toHerm p.1 + Complex.I • toHerm p.2
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, toHerm_add, smul_add]
    abel
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, toHerm_smul, RingHom.id_apply, smul_add]
    congr 1
    ext i j
    simp [𝓓                ]
    ring
  invFun M :=
    (fromHerm ((2⁻¹ : ℂ) • (M + Mᴴ)), fromHerm ((-(Complex.I / 2)) • (M - Mᴴ)))
  left_inv p := by
    have h1 : (toHerm p.1 + Complex.I • toHerm p.2)ᴴ =
        toHerm p.1 - Complex.I • toHerm p.2 := by
      rw [conjTranspose_add, conjTranspose_smul, (toHerm_isHermitian p.1).eq,
        (toHerm_isHermitian p.2).eq, RCLike.star_def, 𝓆             , neg_smul, sub_eq_add_neg]
    ext i j
    · simp only [h1]
      have hs : (2⁻¹ : ℂ) • ((toHerm p.1 + Complex.I • toHerm p.2) +
          (toHerm p.1 - Complex.I • toHerm p.2)) = toHerm p.1 := by
        ext a b
        simp only [𝒲                , 𝒵               , 𝒻               , smul_eq_mul]
        ring
      rw [hs, fromHerm_toHerm]
    · simp only [h1]
      have hs : (-(Complex.I / 2)) • ((toHerm p.1 + Complex.I • toHerm p.2) -
          (toHerm p.1 - Complex.I • toHerm p.2)) = toHerm p.2 := by
        ext a b
        simp only [𝒲                , 𝒵               , 𝒻               , smul_eq_mul]
        calc -(Complex.I / 2) * (toHerm p.1 a b + Complex.I * toHerm p.2 a b -
              (toHerm p.1 a b - Complex.I * toHerm p.2 a b))
            = -(Complex.I * Complex.I) * toHerm p.2 a b := by ring
          _ = toHerm p.2 a b := by rw [𝓀              ]; ring
      rw [hs, fromHerm_toHerm]
  right_inv M := by
    dsimp only
    have hH1 : ((2⁻¹ : ℂ) • (M + Mᴴ)).IsHermitian := by
      rw [𝓉                 , conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
      have hhalf : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by
        rw [RCLike.star_def, map_inv₀, map_ofNat]
      rw [hhalf, add_comm]
    have hH2 : ((-(Complex.I / 2)) • (M - Mᴴ)).IsHermitian := by
      rw [𝓉                 , conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
      have hc : star (-(Complex.I / 2)) = Complex.I / 2 := by
        rw [RCLike.star_def, map_neg, map_div₀, 𝓆             , map_ofNat, neg_div, neg_neg]
      rw [hc]
      ext a b
      simp only [𝒲                , 𝒻               , smul_eq_mul]
      ring
    rw [toHerm_fromHerm hH1, toHerm_fromHerm hH2]
    ext a b
    simp only [𝒵               , 𝒻               , 𝒲                , smul_eq_mul]
    calc 2⁻¹ * (M a b + Mᴴ a b) + Complex.I * (-(Complex.I / 2) * (M a b - Mᴴ a b))
        = 2⁻¹ * (M a b + Mᴴ a b) - (Complex.I * Complex.I) / 2 * (M a b - Mᴴ a b) := by ring
      _ = M a b := by rw [𝓀              ]; ring

/-- Congruence `H ↦ A H Aᴴ` on Hermitian coordinates. -/
private def conjHerm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    HermCoord n →ₗ[ℝ] HermCoord n where
  toFun H := fromHerm (A * toHerm H * Aᴴ)
  map_add' H K := by
    rw [toHerm_add, 𝒷             , 𝒴             , fromHerm_add]
  map_smul' r H := by
    simp only [toHerm_smul, 𝒯              , 𝒩              , fromHerm_smul, RingHom.id_apply]

private lemma conjHerm_isHermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) :
    (A * H * Aᴴ).IsHermitian := by
  rw [𝓉                 , conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hH.eq, 𝒦               ]

private lemma det_piMulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∀ k : ℕ,
      LinearMap.det
        ({ toFun := fun (f : Fin k → (Fin n → ℂ)) j => A *ᵥ f j
           map_add' := fun f g => by ext j i; simp [𝓵                ]
           map_smul' := fun c f => by ext j i; simp [𝓰                 ] } :
          (Fin k → (Fin n → ℂ)) →ₗ[ℂ] (Fin k → (Fin n → ℂ))) = A.det ^ k
  | 0 => by
      simp [LinearMap.det_eq_one_of_subsingleton]
  | k + 1 => by
      let T : (Fin (k + 1) → (Fin n → ℂ)) →ₗ[ℂ] (Fin (k + 1) → (Fin n → ℂ)) :=
        { toFun := fun f j => A *ᵥ f j
          map_add' := fun f g => by ext j i; simp [𝓵                ]
          map_smul' := fun c f => by ext j i; simp [𝓰                 ] }
      let Tk : (Fin k → (Fin n → ℂ)) →ₗ[ℂ] (Fin k → (Fin n → ℂ)) :=
        { toFun := fun f j => A *ᵥ f j
          map_add' := fun f g => by ext j i; simp [𝓵                ]
          map_smul' := fun c f => by ext j i; simp [𝓰                 ] }
      let e : (Fin (k + 1) → (Fin n → ℂ)) ≃ₗ[ℂ] (Fin n → ℂ) × (Fin k → (Fin n → ℂ)) :=
        { toFun := fun f => (f 0, Fin.tail f)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun p => Fin.cons (α := fun _ => Fin n → ℂ) p.1 p.2
          left_inv := fun f => Fin.cons_self_tail f
          right_inv := fun p => by
            apply Prod.ext
            · exact Fin.cons_zero (α := fun _ => Fin n → ℂ) p.1 p.2
            · exact Fin.tail_cons (α := fun _ => Fin n → ℂ) p.1 p.2 }
      have hconj : e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap = A.mulVecLin.prodMap Tk := by
        apply LinearMap.ext
        intro p
        apply Prod.ext
        · change A *ᵥ (Fin.cons (α := fun _ => Fin n → ℂ) p.1 p.2 0) = A *ᵥ p.1
          rw [Fin.cons_zero]
        · ext j i
          change (A *ᵥ (Fin.cons (α := fun _ => Fin n → ℂ) p.1 p.2 j.succ)) i = (A *ᵥ p.2 j) i
          rw [Fin.cons_succ]
      change LinearMap.det T = A.det ^ (k + 1)
      have hdet_mv : LinearMap.det A.mulVecLin = A.det := by
        change LinearMap.det (𝕿             A) = A.det
        exact LinearMap.det_toLin' A
      rw [← LinearMap.det_conj T e, hconj, LinearMap.det_prodMap, hdet_mv,
        det_piMulVec A k, pow_succ']

private lemma det_leftMulMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.det
      ({ toFun := fun M : Matrix (Fin n) (Fin n) ℂ => A * M
         map_add' := fun M N => 𝒷              A M N
         map_smul' := fun _ _ => by simp } :
        Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) = A.det ^ n := by
  let e : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] (Fin n → (Fin n → ℂ)) :=
    { toFun := fun M j i => M i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f i j => f j i
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun M => A * M
      map_add' := fun M N => 𝒷              A M N
      map_smul' := fun _ _ => by simp }
  change LinearMap.det L = A.det ^ n
  have hconj : e.toLinearMap ∘ₗ L ∘ₗ e.symm.toLinearMap =
      { toFun := fun (f : Fin n → (Fin n → ℂ)) j => A *ᵥ f j
        map_add' := fun f g => by ext j i; simp [𝓵                ]
        map_smul' := fun c f => by ext j i; simp [𝓰                 ] } := by
    apply LinearMap.ext
    intro f
    ext j i
    change (A * 𝖅         (fun a b => f b a)) i j = (A *ᵥ f j) i
    simp [𝒹               , 𝖈            , dotProduct]
  rw [← LinearMap.det_conj L e, hconj]
  exact det_piMulVec A n

private lemma det_rightMulMatrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.det
      ({ toFun := fun M : Matrix (Fin n) (Fin n) ℂ => M * B
         map_add' := fun M N => 𝒴              M N B
         map_smul' := fun _ _ => by simp } :
        Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ) = B.det ^ n := by
  let tr : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := 𝔲               
      map_add' := 𝕽                   
      map_smul' := fun c M => 𝕻                     c M
      invFun := 𝔲               
      left_inv := 𝓱                         
      right_inv := 𝓱                          }
  let R : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun M => M * B
      map_add' := fun M N => 𝒴              M N B
      map_smul' := fun _ _ => by simp }
  change LinearMap.det R = B.det ^ n
  have hconj : tr.toLinearMap ∘ₗ R ∘ₗ tr.symm.toLinearMap =
      { toFun := fun M : Matrix (Fin n) (Fin n) ℂ => Bᵀ * M
        map_add' := fun M N => 𝒷              Bᵀ M N
        map_smul' := fun _ _ => by simp } := by
    apply LinearMap.ext
    intro M
    change (Mᵀ * B)ᵀ = Bᵀ * M
    rw [𝕼                   , 𝓱                         ]
  rw [← LinearMap.det_conj R tr, hconj, det_leftMulMatrix, 𝖋                   ]

/-- The absolute real determinant of `H ↦ A H Aᴴ` on `HermCoord n` is `‖A.det‖ ^ (2 * n)`. -/
private lemma abs_det_conjHerm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    |LinearMap.det (conjHerm A)| = ‖A.det‖ ^ (2 * n) := by
  let Ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun M => A * M * Aᴴ
      map_add' := fun M N => by rw [𝒷             , 𝒴             ]
      map_smul' := fun _ _ => by simp }
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun M => A * M
      map_add' := fun M N => 𝒷              A M N
      map_smul' := fun _ _ => by simp }
  let R : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun M => M * Aᴴ
      map_add' := fun M N => 𝒴              M N Aᴴ
      map_smul' := fun _ _ => by simp }
  have hΨ_comp : Ψ = R.comp L := by
    apply LinearMap.ext; intro M; rfl
  have hΨ_det : LinearMap.det Ψ = ((‖A.det‖ ^ (2 * n) : ℝ) : ℂ) := by
    rw [hΨ_comp, LinearMap.det_comp, det_rightMulMatrix, det_leftMulMatrix,
      𝓛                       , ← mul_pow, RCLike.star_def, mul_comm, 𝓙               ]
    simp [𝓂                        , pow_mul]
  have hΨ_real : LinearMap.det (Ψ.restrictScalars ℝ) = (‖A.det‖ ^ (2 * n)) ^ 2 := by
    rw [LinearMap.det_restrictScalars, hΨ_det]
    change Algebra.norm ℝ (algebraMap ℝ ℂ (‖A.det‖ ^ (2 * n))) = _
    rw [Algebra.norm_algebraMap, 𝕰                           ]
  have hconj : (hermProdEquiv n).symm.toLinearMap ∘ₗ (Ψ.restrictScalars ℝ) ∘ₗ
      (hermProdEquiv n).symm.symm.toLinearMap =
      (conjHerm A).prodMap (conjHerm A) := by
    apply LinearMap.ext
    intro p
    have h1 : A * (toHerm p.1 + Complex.I • toHerm p.2) * Aᴴ =
        (A * toHerm p.1 * Aᴴ) + Complex.I • (A * toHerm p.2 * Aᴴ) := by
      rw [𝒷             , 𝒴             , 𝒯              , 𝒩              ]
    have h2 : (A * (toHerm p.1 + Complex.I • toHerm p.2) * Aᴴ)ᴴ =
        (A * toHerm p.1 * Aᴴ) - Complex.I • (A * toHerm p.2 * Aᴴ) := by
      rw [h1, conjTranspose_add, conjTranspose_smul,
        (conjHerm_isHermitian A (toHerm_isHermitian p.1)).eq,
        (conjHerm_isHermitian A (toHerm_isHermitian p.2)).eq,
        RCLike.star_def, 𝓆             , neg_smul, sub_eq_add_neg]
    apply Prod.ext
    · change fromHerm ((2⁻¹ : ℂ) • (A * (toHerm p.1 + Complex.I • toHerm p.2) * Aᴴ +
          (A * (toHerm p.1 + Complex.I • toHerm p.2) * Aᴴ)ᴴ)) =
          fromHerm (A * toHerm p.1 * Aᴴ)
      rw [h2, h1]
      congr 1
      ext a b
      simp only [𝒲                , 𝒵               , 𝒻               , smul_eq_mul]
      ring
    · change fromHerm ((-(Complex.I / 2)) • (A * (toHerm p.1 + Complex.I • toHerm p.2) * Aᴴ -
          (A * (toHerm p.1 + Complex.I • toHerm p.2) * Aᴴ)ᴴ)) =
          fromHerm (A * toHerm p.2 * Aᴴ)
      rw [h2, h1]
      congr 1
      ext a b
      simp only [𝒲                , 𝒵               , 𝒻               , smul_eq_mul]
      calc -(Complex.I / 2) * ((A * toHerm p.1 * Aᴴ) a b + Complex.I * (A * toHerm p.2 * Aᴴ) a b -
            ((A * toHerm p.1 * Aᴴ) a b - Complex.I * (A * toHerm p.2 * Aᴴ) a b))
          = -(Complex.I * Complex.I) * (A * toHerm p.2 * Aᴴ) a b := by ring
        _ = (A * toHerm p.2 * Aᴴ) a b := by rw [𝓀              ]; ring
  have hsq : (LinearMap.det (conjHerm A)) ^ 2 = (‖A.det‖ ^ (2 * n)) ^ 2 := by
    rw [← hΨ_real, ← LinearMap.det_conj (Ψ.restrictScalars ℝ) (hermProdEquiv n).symm, hconj,
      LinearMap.det_prodMap, sq]
  have habs_sq : |LinearMap.det (conjHerm A)| ^ 2 = (‖A.det‖ ^ (2 * n)) ^ 2 := by
    rw [sq_abs]; exact hsq
  have hnonneg : 0 ≤ ‖A.det‖ ^ (2 * n) := by positivity
  nlinarith [abs_nonneg (LinearMap.det (conjHerm A))]

/-- For any Hermitian matrix `H`, `1 - i H` is invertible (`det ≠ 0`). -/
private lemma det_one_sub_I_smul_ne_zero {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) : (1 - Complex.I • H).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_eq⟩ := 𝓨.mpr                                hdet
  have hHv : H *ᵥ v = (-Complex.I) • v := by
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v - (Complex.I • H) *ᵥ v = 0 := by
      simpa [𝔱                ] using hv_eq
    have h2 : Complex.I • (H *ᵥ v) = v := by
      rw [𝓯                 , 𝔇                ] at h1
      exact (sub_eq_zero.mp h1).symm
    calc H *ᵥ v = (-Complex.I) • (Complex.I • (H *ᵥ v)) := by
          rw [smul_smul, neg_mul, 𝓀              , neg_neg, one_smul]
      _ = (-Complex.I) • v := by rw [h2]
  have hdot_sym : star (dotProduct (star v) (H *ᵥ v)) = dotProduct (star v) (H *ᵥ v) := by
    calc star (dotProduct (star v) (H *ᵥ v))
        = dotProduct (star (H *ᵥ v)) v := (star_dotProduct (H *ᵥ v) v).symm
      _ = dotProduct (star v ᵥ* Hᴴ) v := by rw [𝔄                 ]
      _ = dotProduct (star v) (H *ᵥ v) := by rw [hH.eq, 𝓷                       ]
  have hdot_val : dotProduct (star v) (H *ᵥ v) =
      (-Complex.I) * ∑ i : Fin n, ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hHv, dotProduct_smul, smul_eq_mul, dotProduct]
    congr 1
    refine 𝒾                rfl fun i _ => ?_
    simp [RCLike.star_def, 𝓥                ]
  rw [hdot_val] at hdot_sym
  have hsum_real : star (∑ i : Fin n, ((‖v i‖ ^ 2 : ℝ) : ℂ)) =
      ∑ i : Fin n, ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [← 𝓬                 , RCLike.star_def, 𝔁                  ]
  rw [star_mul', hsum_real, RCLike.star_def, map_neg, 𝓆             , neg_neg] at hdot_sym
  have hsum_zero : ∑ i : Fin n, (‖v i‖ ^ 2 : ℝ) = 0 := by
    have h1 : Complex.I * (((∑ i : Fin n, ‖v i‖ ^ 2 : ℝ) : ℂ)) =
        (-Complex.I) * (((∑ i : Fin n, ‖v i‖ ^ 2 : ℝ) : ℂ)) := by
      simpa [𝓬                 ] using hdot_sym
    have him := congr_arg 𝔦          h1
    simp only [𝕯             , 𝕶           , 𝕸           , 𝕭             , 𝕮             ,
      𝒶                , 𝔯                ] at him
    linarith
  have hv0 : v = 0 := by
    ext i
    have hle : ‖v i‖ ^ 2 ≤ ∑ j : Fin n, ‖v j‖ ^ 2 :=
      𝓌                    (fun j _ => sq_nonneg ‖v j‖) (𝓊               i)
    have hsq0 : ‖v i‖ ^ 2 = 0 := le_antisymm (hle.trans_eq hsum_zero) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  exact hv_ne hv0

private lemma det_one_add_I_smul_ne_zero {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) : (1 + Complex.I • H).det ≠ 0 := by
  have hneg : (-H).IsHermitian := by
    rw [𝓉                 , conjTranspose_neg, hH.eq]
  simpa [smul_neg, sub_neg_eq_add] using det_one_sub_I_smul_ne_zero hneg

private lemma norm_det_one_sub_I_smul_sq {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) :
    ‖(1 - Complex.I • H).det‖ ^ 2 = ((1 + H ^ 2).det).re := by
  have hconj : (1 - Complex.I • H)ᴴ = 1 + Complex.I • H := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hH.eq,
      RCLike.star_def, 𝓆             , neg_smul, sub_neg_eq_add]
  have hprod : (1 - Complex.I • H) * (1 + Complex.I • H) = 1 + H ^ 2 := by
    have hII : (Complex.I • H) * (Complex.I • H) = -(H ^ 2) := by
      rw [𝒩              , 𝒯              , smul_smul, 𝓀              , neg_one_smul, pow_two]
    rw [𝒷             , 𝓏             , 𝓏             , 𝒪             , 𝒳             ,
      𝒯              , 𝒪             , hII]
    abel
  have hdet : ((1 - Complex.I • H).det) * star ((1 - Complex.I • H).det) = (1 + H ^ 2).det := by
    rw [← 𝓛                       , hconj, ← 𝓗             , hprod]
  have hre := congr_arg 𝓜          hdet
  rw [RCLike.star_def, 𝓙               , 𝒶                , 𝓂                        ] at hre
  exact hre

private lemma det_one_add_sq_eq_prod {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) (c : ℝ) :
    ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + H ^ 2).det =
      ∏ i : Fin n, ((c + (hH.eigenvalues i) ^ 2 : ℝ) : ℂ) := by
  let U : Matrix (Fin n) (Fin n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hU : U * Uᴴ = 1 := 𝒸.mp                           hH.eigenvectorUnitary.2
  have hU' : Uᴴ * U = 1 := 𝓒.mp                            hH.eigenvectorUnitary.2
  have hspec : H = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, 𝓇                           ] using hH.spectral_theorem
  have hsq : H ^ 2 = U * (D * D) * Uᴴ := by
    rw [pow_two, hspec]
    calc (U * D * Uᴴ) * (U * D * Uᴴ)
        = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [𝒦               ]
      _ = U * (D * D) * Uᴴ := by rw [hU', 𝒳             ]; simp only [𝒦               ]
  have hcomb : (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + H ^ 2 =
      U * ((c : ℂ) • 1 + D * D) * Uᴴ := by
    rw [hsq, 𝒷             , 𝒴             , 𝒯              , 𝒩              , 𝒳             , hU]
  rw [hcomb, 𝓗             , 𝓗             , mul_right_comm, ← 𝓗             , hU,
    𝓮             , one_mul]
  have hdiag : (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + D * D =
      diagonal (fun i => ((c + (hH.eigenvalues i) ^ 2 : ℝ) : ℂ)) := by
    ext i j
    simp only [D, 𝒵               , 𝒲                , 𝓅               , diagonal_mul_diagonal,
      diagonal_apply, 𝕢                  , RCLike.ofReal_eq_complex_ofReal, smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  rw [hdiag, 𝖎                  ]

private lemma det_one_add_sq_re_pos {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) : 0 < ((1 + H ^ 2).det).re := by
  have h := det_one_add_sq_eq_prod hH 1
  simp only [𝓭                 , one_smul] at h
  rw [h, ← 𝓪                  , 𝒶                ]
  exact 𝖘               fun i _ => by positivity

private lemma det_one_add_sq_re_ge_one {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) : 1 ≤ ((1 + H ^ 2).det).re := by
  have h := det_one_add_sq_eq_prod hH 1
  simp only [𝓭                 , one_smul] at h
  rw [h, ← 𝓪                  , 𝒶                ]
  have h1 : (1 : ℝ) = ∏ _ : Fin n, (1 : ℝ) := by simp
  rw [h1]
  exact 𝔂                   (fun _ _ => zero_le_one) fun i _ => by nlinarith [sq_nonneg (hH.eigenvalues i)]

private lemma det_one_add_smul_sq_le {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) {lam : ℝ} (h0 : 0 < lam) (h1 : lam ≤ 1) :
    ((1 + (lam⁻¹ • H) ^ 2).det).re ≤ (lam⁻¹) ^ (2 * n) * ((1 + H ^ 2).det).re := by
  have hscale : (1 : Matrix (Fin n) (Fin n) ℂ) + (lam⁻¹ • H) ^ 2 =
      ((lam⁻¹ ^ 2 : ℝ) : ℂ) • ((lam ^ 2 : ℂ) • 1 + H ^ 2) := by
    rw [pow_two, 𝒩              , 𝒯              , smul_smul, ← pow_two, smul_add, smul_smul]
    have hlam : lam ≠ 0 := ne_of_gt h0
    have hmul : ((lam⁻¹ ^ 2 : ℝ) : ℂ) * (lam ^ 2 : ℂ) = 1 := by
      push_cast
      field_simp [hlam]
    rw [hmul, one_smul]
    congr 1
    ext i j
    simp [𝓓                , sq]
  rw [hscale, 𝓑              , 𝒽               ]
  have hprod1 := det_one_add_sq_eq_prod hH (lam ^ 2)
  have hprod2 := det_one_add_sq_eq_prod hH 1
  simp only [𝓭                 , one_smul] at hprod2
  have hcast : ((lam ^ 2 : ℝ) : ℂ) = (lam : ℂ) ^ 2 := by push_cast; rfl
  rw [← hcast, hprod1, ← 𝓪                  , ← 𝓠                 , ← 𝕫                 ,
    𝒶                , hprod2, ← 𝓪                  , 𝒶                , ← pow_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine 𝔂                   (fun i _ => by positivity) (fun i _ => ?_)
  nlinarith [sq_nonneg lam]

/-! ### Section 2: Cayley transform and Möbius bijection on `U(n)` -/

/-- Cayley transform on matrices: `(1 + i H)(1 - i H)⁻¹`. -/
noncomputable def cayleyMat {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 + Complex.I • H) * (1 - Complex.I • H)⁻¹

/-- Inverse Cayley transform on matrices: `-i (U - 1)(U + 1)⁻¹`. -/
noncomputable def cayleyInvMat {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (-Complex.I) • ((U - 1) * (U + 1)⁻¹)

private lemma cayleyMat_mem_unitary {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) : cayleyMat H ∈ 𝒞                   (Fin n) ℂ := by
  rw [𝒸                          , 𝓇                           , cayleyMat]
  have hdet1 : IsUnit (1 - Complex.I • H).det :=
    isUnit_iff_ne_zero.mpr (det_one_sub_I_smul_ne_zero hH)
  have hdet2 : IsUnit (1 + Complex.I • H).det :=
    isUnit_iff_ne_zero.mpr (det_one_add_I_smul_ne_zero hH)
  have hconj1 : (1 - Complex.I • H)ᴴ = 1 + Complex.I • H := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hH.eq,
      RCLike.star_def, 𝓆             , neg_smul, sub_neg_eq_add]
  have hconj2 : (1 + Complex.I • H)ᴴ = 1 - Complex.I • H := by
    rw [conjTranspose_add, conjTranspose_one, conjTranspose_smul, hH.eq,
      RCLike.star_def, 𝓆             , neg_smul, ← sub_eq_add_neg]
  have hcomm : (1 - Complex.I • H) * (1 + Complex.I • H) =
      (1 + Complex.I • H) * (1 - Complex.I • H) := by
    rw [𝒷             , 𝓏             , 𝓏             , 𝒴             , 𝓖             ,
      𝓖             , 𝒪             , 𝒳             , 𝒯              , 𝒩              ,
      𝒪             ]
  have hcomm_inv : (1 - Complex.I • H)⁻¹ * (1 + Complex.I • H)⁻¹ =
      (1 + Complex.I • H)⁻¹ * (1 - Complex.I • H)⁻¹ := by
    have h1 := 𝔫                  (1 + Complex.I • H) (1 - Complex.I • H)
    have h2 := 𝔫                  (1 - Complex.I • H) (1 + Complex.I • H)
    rw [← h1, ← h2, hcomm]
  rw [conjTranspose_mul, 𝓍                               , hconj1, hconj2]
  calc (1 + Complex.I • H) * (1 - Complex.I • H)⁻¹ *
        ((1 + Complex.I • H)⁻¹ * (1 - Complex.I • H))
      = (1 + Complex.I • H) * ((1 - Complex.I • H)⁻¹ * (1 + Complex.I • H)⁻¹) *
        (1 - Complex.I • H) := by simp only [𝒦               ]
    _ = (1 + Complex.I • H) * ((1 + Complex.I • H)⁻¹ * (1 - Complex.I • H)⁻¹) *
        (1 - Complex.I • H) := by rw [hcomm_inv]
    _ = ((1 + Complex.I • H) * (1 + Complex.I • H)⁻¹) *
        ((1 - Complex.I • H)⁻¹ * (1 - Complex.I • H)) := by simp only [𝒦               ]
    _ = 1 := by
        rw [𝒱                      _ hdet2, 𝒰                      _ hdet1, 𝒪             ]

/-- Cayley transform from `HermCoord n` to `U(n)`. -/
noncomputable def cayley {n : ℕ} (H : HermCoord n) : 𝒞                   (Fin n) ℂ :=
  ⟨cayleyMat (toHerm H), cayleyMat_mem_unitary (toHerm_isHermitian H)⟩

private lemma cayleyMat_add_one {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) :
    cayleyMat H + 1 = (2 : ℂ) • (1 - Complex.I • H)⁻¹ := by
  have hdet : IsUnit (1 - Complex.I • H).det :=
    isUnit_iff_ne_zero.mpr (det_one_sub_I_smul_ne_zero hH)
  unfold cayleyMat
  calc (1 + Complex.I • H) * (1 - Complex.I • H)⁻¹ + 1
      = (1 + Complex.I • H) * (1 - Complex.I • H)⁻¹ +
        (1 - Complex.I • H) * (1 - Complex.I • H)⁻¹ := by
          rw [𝒱                      _ hdet]
    _ = ((1 + Complex.I • H) + (1 - Complex.I • H)) * (1 - Complex.I • H)⁻¹ := by
          rw [← 𝒴             ]
    _ = (2 : ℂ) • (1 - Complex.I • H)⁻¹ := by
          have h2 : (1 + Complex.I • H) + (1 - Complex.I • H) = (2 : ℂ) • 1 := by
            ext i j; simp [two_mul]
          rw [h2, 𝒩              , 𝒪             ]

private lemma cayleyMat_sub_one {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) :
    cayleyMat H - 1 = (2 * Complex.I) • (H * (1 - Complex.I • H)⁻¹) := by
  have hdet : IsUnit (1 - Complex.I • H).det :=
    isUnit_iff_ne_zero.mpr (det_one_sub_I_smul_ne_zero hH)
  unfold cayleyMat
  calc (1 + Complex.I • H) * (1 - Complex.I • H)⁻¹ - 1
      = (1 + Complex.I • H) * (1 - Complex.I • H)⁻¹ -
        (1 - Complex.I • H) * (1 - Complex.I • H)⁻¹ := by
          rw [𝒱                      _ hdet]
    _ = ((1 + Complex.I • H) - (1 - Complex.I • H)) * (1 - Complex.I • H)⁻¹ := by
          rw [← 𝓏             ]
    _ = (2 * Complex.I) • (H * (1 - Complex.I • H)⁻¹) := by
          have h2 : (1 + Complex.I • H) - (1 - Complex.I • H) = (2 * Complex.I) • H := by
            ext i j; simp; ring
          rw [h2, 𝒩              ]

private lemma cayleyInvMat_cayleyMat {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) : cayleyInvMat (cayleyMat H) = H := by
  have hdet : IsUnit (1 - Complex.I • H).det :=
    isUnit_iff_ne_zero.mpr (det_one_sub_I_smul_ne_zero hH)
  have hinv_add : (cayleyMat H + 1)⁻¹ = (2⁻¹ : ℂ) • (1 - Complex.I • H) := by
    rw [cayleyMat_add_one hH]
    apply 𝓁                      
    rw [𝒩              , 𝒯              , smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
      𝒰                      _ hdet]
  unfold cayleyInvMat
  rw [cayleyMat_sub_one hH, hinv_add, 𝒩              , 𝒯              , 𝒦               ,
    𝒰                      _ hdet, 𝒳             , smul_smul, smul_smul]
  have hc : (-Complex.I) * (2 * Complex.I) * 2⁻¹ = 1 := by
    calc (-Complex.I) * (2 * Complex.I) * 2⁻¹
        = -(Complex.I * Complex.I) * (2 * 2⁻¹) := by ring
      _ = 1 := by rw [𝓀              ]; norm_num
  rw [hc, one_smul]

private lemma cayleyInvMat_isHermitian {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ 𝒞                   (Fin n) ℂ) (hdet : (U + 1).det ≠ 0) :
    (cayleyInvMat U).IsHermitian := by
  have hUU : U * Uᴴ = 1 := 𝒸.mp                           hU
  have hdetU : IsUnit (U + 1).det := isUnit_iff_ne_zero.mpr hdet
  have hdetUh : IsUnit (Uᴴ + 1).det := by
    rw [isUnit_iff_ne_zero, ← conjTranspose_one, ← conjTranspose_add, 𝓛                       ]
    exact star_ne_zero.mpr hdet
  have hcomm : (U - 1) * (U + 1) = (U + 1) * (U - 1) := by
    simp only [𝓏             , 𝒷             , 𝓖             , 𝒴             ,
      𝒪             , 𝒳             ]
    abel
  have hcomm_inv : (U - 1) * (U + 1)⁻¹ = (U + 1)⁻¹ * (U - 1) := by
    calc (U - 1) * (U + 1)⁻¹
        = (U + 1)⁻¹ * ((U + 1) * (U - 1)) * (U + 1)⁻¹ := by
            rw [← 𝒦               , 𝒰                      _ hdetU, 𝒪             ]
      _ = (U + 1)⁻¹ * ((U - 1) * (U + 1)) * (U + 1)⁻¹ := by rw [hcomm]
      _ = (U + 1)⁻¹ * (U - 1) := by
            rw [𝒦               , 𝒦               , 𝒱                      _ hdetU, 𝒳             ]
  have hmul : (U + 1) * ((Uᴴ + 1)⁻¹ * (Uᴴ - 1)) = -(U - 1) := by
    have h1 : U + 1 = U * (Uᴴ + 1) := by
      rw [𝒷             , hUU, 𝒳             , add_comm]
    rw [h1, 𝒦               , ← 𝒦                (Uᴴ + 1), 𝒱                      _ hdetUh,
      𝒪             , 𝓖             , hUU, 𝒳             , neg_sub]
  have hkey : (Uᴴ + 1)⁻¹ * (Uᴴ - 1) = -((U + 1)⁻¹ * (U - 1)) := by
    calc (Uᴴ + 1)⁻¹ * (Uᴴ - 1)
        = (U + 1)⁻¹ * ((U + 1) * ((Uᴴ + 1)⁻¹ * (Uᴴ - 1))) := by
            rw [← 𝒦               , 𝒰                      _ hdetU, 𝒪             ]
      _ = (U + 1)⁻¹ * (-(U - 1)) := by rw [hmul]
      _ = -((U + 1)⁻¹ * (U - 1)) := 𝓾              _ _
  rw [𝓉                 , cayleyInvMat, conjTranspose_smul, conjTranspose_mul,
    𝓍                               , conjTranspose_add, conjTranspose_sub, conjTranspose_one,
    RCLike.star_def, map_neg, 𝓆             , neg_neg, hkey, ← hcomm_inv, smul_neg, neg_smul]

private lemma cayleyMat_cayleyInvMat {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hdet : (U + 1).det ≠ 0) : cayleyMat (cayleyInvMat U) = U := by
  have hdetU : IsUnit (U + 1).det := isUnit_iff_ne_zero.mpr hdet
  have h1 : 1 - Complex.I • cayleyInvMat U = (2 : ℂ) • (U + 1)⁻¹ := by
    unfold cayleyInvMat
    rw [smul_smul, mul_neg, 𝓀              , neg_neg, one_smul]
    calc (1 : Matrix (Fin n) (Fin n) ℂ) - (U - 1) * (U + 1)⁻¹
        = (U + 1) * (U + 1)⁻¹ - (U - 1) * (U + 1)⁻¹ := by rw [𝒱                      _ hdetU]
      _ = ((U + 1) - (U - 1)) * (U + 1)⁻¹ := by rw [← 𝓏             ]
      _ = (2 : ℂ) • (U + 1)⁻¹ := by
            have h2 : (U + 1) - (U - 1) = (2 : ℂ) • 1 := by ext i j; simp [two_mul]
            rw [h2, 𝒩              , 𝒪             ]
  have h2 : 1 + Complex.I • cayleyInvMat U = (2 : ℂ) • (U * (U + 1)⁻¹) := by
    unfold cayleyInvMat
    rw [smul_smul, mul_neg, 𝓀              , neg_neg, one_smul]
    calc (1 : Matrix (Fin n) (Fin n) ℂ) + (U - 1) * (U + 1)⁻¹
        = (U + 1) * (U + 1)⁻¹ + (U - 1) * (U + 1)⁻¹ := by rw [𝒱                      _ hdetU]
      _ = ((U + 1) + (U - 1)) * (U + 1)⁻¹ := by rw [← 𝒴             ]
      _ = (2 : ℂ) • (U * (U + 1)⁻¹) := by
            have h2 : (U + 1) + (U - 1) = (2 : ℂ) • U := by ext i j; simp [two_mul]
            rw [h2, 𝒩              ]
  have hinv1 : (1 - Complex.I • cayleyInvMat U)⁻¹ = (2⁻¹ : ℂ) • (U + 1) := by
    rw [h1]
    apply 𝓁                      
    rw [𝒩              , 𝒯              , smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
      𝒰                      _ hdetU]
  unfold cayleyMat
  rw [h2, hinv1, 𝒩              , 𝒯              , 𝒦               ,
    𝒰                      _ hdetU, 𝒳             , smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]

private lemma continuous_matrix_det {n : ℕ} :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => M.det) := by
  simp_rw [𝔴               ]
  refine continuous_finset_sum _ fun σ _ => Continuous.smul continuous_const ?_
  exact continuous_finset_prod _ fun i _ =>
    (continuous_apply i).comp (continuous_apply (σ i))

/-- Continuity of matrix inversion on the locus `det ≠ 0`. -/
private lemma continuousOn_matrix_inv {n : ℕ} :
    ContinuousOn (fun M : Matrix (Fin n) (Fin n) ℂ => M⁻¹) {M | M.det ≠ 0} := by
  have hadj_cont : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => M.adjugate) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [𝔟                    ]
    refine continuous_matrix_det.comp ?_
    refine continuous_pi fun a => continuous_pi fun b => ?_
    simp only [𝔘                     ]
    split_ifs
    · exact continuous_const
    · exact (continuous_apply b).comp (continuous_apply a)
  have hinv_eq : ∀ M : Matrix (Fin n) (Fin n) ℂ, M⁻¹ = (M.det)⁻¹ • M.adjugate := fun M => by
    rw [𝔶             , 𝓚                   ]
  simp_rw [hinv_eq]
  change ContinuousOn (fun M : Matrix (Fin n) (Fin n) ℂ =>
    fun i j => (M.det)⁻¹ * M.adjugate i j) {M | M.det ≠ 0}
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  have h1 : ContinuousOn (fun M : Matrix (Fin n) (Fin n) ℂ => (M.det)⁻¹) {M | M.det ≠ 0} :=
    ContinuousOn.inv₀ continuous_matrix_det.continuousOn (fun M hM => hM)
  have h2 : ContinuousOn (fun M : Matrix (Fin n) (Fin n) ℂ => M.adjugate i j) {M | M.det ≠ 0} :=
    ((continuous_apply j).comp ((continuous_apply i).comp hadj_cont)).continuousOn
  exact h1.mul h2

private lemma cayley_continuous (n : ℕ) : Continuous (cayley (n := n)) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun H : HermCoord n => (1 : Matrix (Fin n) (Fin n) ℂ) +
      Complex.I • toHerm H) :=
    continuous_const.add (Continuous.const_smul (toHerm_continuous n) Complex.I)
  have h2 : Continuous (fun H : HermCoord n => (1 : Matrix (Fin n) (Fin n) ℂ) -
      Complex.I • toHerm H) :=
    continuous_const.sub (Continuous.const_smul (toHerm_continuous n) Complex.I)
  have h2_inv : Continuous (fun H : HermCoord n =>
      ((1 : Matrix (Fin n) (Fin n) ℂ) - Complex.I • toHerm H)⁻¹) :=
    continuousOn_matrix_inv.comp_continuous h2
      (fun H => det_one_sub_I_smul_ne_zero (toHerm_isHermitian H))
  exact h1.mul h2_inv

/-- For `‖z‖ < 1` and unitary `U`, `1 + z • U` is invertible (`det ≠ 0`). -/
private lemma det_one_add_smul_unitary_ne_zero {n : ℕ} {z : ℂ} (hz : ‖z‖ < 1)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ 𝒞                   (Fin n) ℂ) :
    (1 + z • U).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_eq⟩ := 𝓨.mpr                                hdet
  have hUv : -(z • (U *ᵥ v)) = v := by
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v + (z • U) *ᵥ v = 0 := by
      simpa [𝖑                ] using hv_eq
    rw [𝔇                , 𝓯                 ] at h1
    exact (eq_neg_of_add_eq_zero_left h1).symm
  have hnorm_U : ∑ i : Fin n, ‖(U *ᵥ v) i‖ ^ 2 = ∑ i : Fin n, ‖v i‖ ^ 2 := by
    have hUU' : Uᴴ * U = 1 := 𝓒.mp                            hU
    have hdot : dotProduct (star (U *ᵥ v)) (U *ᵥ v) = dotProduct (star v) v := by
      rw [𝔄                 , 𝓷                       , 𝔢                   , hUU',
        𝔰                ]
    have hre := congr_arg 𝓜          hdot
    have hlhs : (dotProduct (star (U *ᵥ v)) (U *ᵥ v)).re = ∑ i : Fin n, ‖(U *ᵥ v) i‖ ^ 2 := by
      simp [dotProduct, RCLike.star_def, 𝓥                , ← 𝓠                 , 𝒶                ]
    have hrhs : (dotProduct (star v) v).re = ∑ i : Fin n, ‖v i‖ ^ 2 := by
      simp [dotProduct, RCLike.star_def, 𝓥                , ← 𝓠                 , 𝒶                ]
    linarith
  have hnorm_v : ∑ i : Fin n, ‖v i‖ ^ 2 = ‖z‖ ^ 2 * ∑ i : Fin n, ‖v i‖ ^ 2 := by
    calc ∑ i : Fin n, ‖v i‖ ^ 2
        = ∑ i : Fin n, ‖(-(z • (U *ᵥ v))) i‖ ^ 2 := by rw [hUv]
      _ = ∑ i : Fin n, (‖z‖ ^ 2 * ‖(U *ᵥ v) i‖ ^ 2) := by
            refine 𝒾                rfl fun i _ => ?_
            simp [mul_pow]
      _ = ‖z‖ ^ 2 * ∑ i : Fin n, ‖(U *ᵥ v) i‖ ^ 2 := by rw [← 𝔷             ]
      _ = ‖z‖ ^ 2 * ∑ i : Fin n, ‖v i‖ ^ 2 := by rw [hnorm_U]
  have hpos : 0 < ∑ i : Fin n, ‖v i‖ ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv_ne (funext hall)
    exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hi))
      (𝓌                    (fun j _ => sq_nonneg ‖v j‖) (𝓊               i))
  have hz1 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  nlinarith

/-- Möbius matrix map `φ_r(X) = (X + r I)(I + r X)⁻¹`. -/
noncomputable def mobiusMat {n : ℕ} (r : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (X + (r : ℂ) • 1) * (1 + (r : ℂ) • X)⁻¹

private lemma mobiusMat_mem_unitary {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ 𝒞                   (Fin n) ℂ) :
    mobiusMat r U ∈ 𝒞                   (Fin n) ℂ := by
  have hUU : U * Uᴴ = 1 := 𝒸.mp                           hU
  have hnorm_r : ‖(r : ℂ)‖ < 1 := by simpa [𝓐               , abs_of_nonneg hr0] using hr1
  have hdet1 : IsUnit (1 + (r : ℂ) • U).det :=
    isUnit_iff_ne_zero.mpr (det_one_add_smul_unitary_ne_zero hnorm_r hU)
  have hdet2 : IsUnit (1 + (r : ℂ) • Uᴴ).det := by
    rw [isUnit_iff_ne_zero, ← 𝔁                   r, ← RCLike.star_def,
      ← conjTranspose_one, ← conjTranspose_smul, ← conjTranspose_add, 𝓛                       ]
    exact star_ne_zero.mpr (isUnit_iff_ne_zero.mp hdet1)
  have hcomm : (U + (r : ℂ) • 1) * (1 + (r : ℂ) • U) = (1 + (r : ℂ) • U) * (U + (r : ℂ) • 1) := by
    simp [𝒴             , 𝒷             , 𝒪             , 𝒳             ,
      𝒩              , 𝒯              ]
    abel
  have hcomm_inv : (U + (r : ℂ) • 1) * (1 + (r : ℂ) • U)⁻¹ =
      (1 + (r : ℂ) • U)⁻¹ * (U + (r : ℂ) • 1) := by
    calc (U + (r : ℂ) • 1) * (1 + (r : ℂ) • U)⁻¹
        = (1 + (r : ℂ) • U)⁻¹ * ((1 + (r : ℂ) • U) * (U + (r : ℂ) • 1)) * (1 + (r : ℂ) • U)⁻¹ := by
            rw [← 𝒦               , 𝒰                      _ hdet1, 𝒪             ]
      _ = (1 + (r : ℂ) • U)⁻¹ * ((U + (r : ℂ) • 1) * (1 + (r : ℂ) • U)) * (1 + (r : ℂ) • U)⁻¹ := by
            rw [hcomm]
      _ = (1 + (r : ℂ) • U)⁻¹ * (U + (r : ℂ) • 1) := by
            rw [𝒦               , 𝒦               , 𝒱                      _ hdet1, 𝒳             ]
  have hfac1 : (U + (r : ℂ) • 1) * (Uᴴ + (r : ℂ) • 1) =
      (1 + (r : ℂ) • U) * (1 + (r : ℂ) • Uᴴ) := by
    simp [𝒴             , 𝒷             , 𝒯              , 𝒩              ,
      𝒳             , 𝒪             , hUU, smul_smul]
    abel
  rw [𝒸                          , 𝓇                           , mobiusMat, conjTranspose_mul,
    𝓍                               , conjTranspose_add, conjTranspose_add, conjTranspose_one,
    conjTranspose_smul, conjTranspose_smul, conjTranspose_one, RCLike.star_def, 𝔁                  ]
  have hcomm3 : (1 + (r : ℂ) • Uᴴ)⁻¹ * (Uᴴ + (r : ℂ) • 1) =
      (Uᴴ + (r : ℂ) • 1) * (1 + (r : ℂ) • Uᴴ)⁻¹ := by
    have hc : (Uᴴ + (r : ℂ) • 1) * (1 + (r : ℂ) • Uᴴ) =
        (1 + (r : ℂ) • Uᴴ) * (Uᴴ + (r : ℂ) • 1) := by
      simp [𝒴             , 𝒷             , 𝒪             , 𝒳             ,
        𝒩              , 𝒯              ]
      abel
    calc (1 + (r : ℂ) • Uᴴ)⁻¹ * (Uᴴ + (r : ℂ) • 1)
        = (1 + (r : ℂ) • Uᴴ)⁻¹ * ((Uᴴ + (r : ℂ) • 1) * (1 + (r : ℂ) • Uᴴ)) *
          (1 + (r : ℂ) • Uᴴ)⁻¹ := by
            rw [𝒦               , 𝒦               , 𝒱                      _ hdet2, 𝒳             ]
      _ = (1 + (r : ℂ) • Uᴴ)⁻¹ * ((1 + (r : ℂ) • Uᴴ) * (Uᴴ + (r : ℂ) • 1)) *
          (1 + (r : ℂ) • Uᴴ)⁻¹ := by rw [hc]
      _ = (Uᴴ + (r : ℂ) • 1) * (1 + (r : ℂ) • Uᴴ)⁻¹ := by
            rw [← 𝒦               , 𝒰                      _ hdet2, 𝒪             ]
  calc (U + (r : ℂ) • 1) * (1 + (r : ℂ) • U)⁻¹ *
        ((1 + (r : ℂ) • Uᴴ)⁻¹ * (Uᴴ + (r : ℂ) • 1))
      = (1 + (r : ℂ) • U)⁻¹ * (U + (r : ℂ) • 1) *
        ((Uᴴ + (r : ℂ) • 1) * (1 + (r : ℂ) • Uᴴ)⁻¹) := by rw [hcomm_inv, hcomm3]
    _ = (1 + (r : ℂ) • U)⁻¹ * ((U + (r : ℂ) • 1) * (Uᴴ + (r : ℂ) • 1)) *
        (1 + (r : ℂ) • Uᴴ)⁻¹ := by simp only [𝒦               ]
    _ = (1 + (r : ℂ) • U)⁻¹ * ((1 + (r : ℂ) • U) * (1 + (r : ℂ) • Uᴴ)) *
        (1 + (r : ℂ) • Uᴴ)⁻¹ := by rw [hfac1]
    _ = ((1 + (r : ℂ) • U)⁻¹ * (1 + (r : ℂ) • U)) *
        ((1 + (r : ℂ) • Uᴴ) * (1 + (r : ℂ) • Uᴴ)⁻¹) := by simp only [𝒦               ]
    _ = 1 := by
        rw [𝒰                      _ hdet1, 𝒱                      _ hdet2, 𝒪             ]

/-- Möbius bijection `φ_r : U(n) → U(n)`. -/
noncomputable def mobiusUnitary {n : ℕ} (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (U : 𝒞                   (Fin n) ℂ) : 𝒞                   (Fin n) ℂ :=
  ⟨mobiusMat r U.1, mobiusMat_mem_unitary hr0 hr1 U.2⟩

private lemma mobiusUnitary_continuous {n : ℕ} (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (mobiusUnitary (n := n) r hr0 hr1) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun U : 𝒞                   (Fin n) ℂ => U.1 + (r : ℂ) • 1) :=
    continuous_subtype_val.add continuous_const
  have h2 : Continuous (fun U : 𝒞                   (Fin n) ℂ => 1 + (r : ℂ) • U.1) :=
    continuous_const.add (Continuous.const_smul continuous_subtype_val (r : ℂ))
  have hnorm_r : ‖(r : ℂ)‖ < 1 := by simpa [𝓐               , abs_of_nonneg hr0] using hr1
  have h2_inv : Continuous (fun U : 𝒞                   (Fin n) ℂ => (1 + (r : ℂ) • U.1)⁻¹) :=
    continuousOn_matrix_inv.comp_continuous h2
      (fun U => det_one_add_smul_unitary_ne_zero hnorm_r U.2)
  exact h1.mul h2_inv

/-- Key conjugacy: under the Cayley chart, Möbius `φ_r` is scalar multiplication by `(1-r)/(1+r)`. -/
private lemma mobius_cayley {n : ℕ} (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (H : HermCoord n) :
    mobiusUnitary r hr0 hr1 (cayley H) = cayley (((1 - r) / (1 + r)) • H) := by
  apply Subtype.ext
  change mobiusMat r (cayleyMat (toHerm H)) = cayleyMat (toHerm (((1 - r) / (1 + r)) • H))
  set M := toHerm H
  have hM : M.IsHermitian := toHerm_isHermitian H
  have hdetM : IsUnit (1 - Complex.I • M).det :=
    isUnit_iff_ne_zero.mpr (det_one_sub_I_smul_ne_zero hM)
  set lam : ℝ := (1 - r) / (1 + r)
  have hrp : (1 + (r : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < 1 + r := by linarith
    have hne : ((1 + r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt this)
    simpa using hne
  have hlamM : (lam • M).IsHermitian := by
    rw [𝓉                 , conjTranspose_smul, hM.eq]
    simp
  have hdet_lam : IsUnit (1 - Complex.I • (lam • M)).det :=
    isUnit_iff_ne_zero.mpr (det_one_sub_I_smul_ne_zero hlamM)
  have hnum : cayleyMat M + (r : ℂ) • 1 =
      ((1 + (r : ℂ)) • (1 + Complex.I • (lam • M))) * (1 - Complex.I • M)⁻¹ := by
    unfold cayleyMat
    calc (1 + Complex.I • M) * (1 - Complex.I • M)⁻¹ + (r : ℂ) • 1
        = (1 + Complex.I • M) * (1 - Complex.I • M)⁻¹ +
          ((r : ℂ) • (1 - Complex.I • M)) * (1 - Complex.I • M)⁻¹ := by
            rw [𝒩              , 𝒱                      _ hdetM]
      _ = ((1 + Complex.I • M) + (r : ℂ) • (1 - Complex.I • M)) * (1 - Complex.I • M)⁻¹ := by
            rw [← 𝒴             ]
      _ = ((1 + (r : ℂ)) • (1 + Complex.I • (lam • M))) * (1 - Complex.I • M)⁻¹ := by
            congr 1
            ext i j
            simp only [𝒵               , 𝒻               , 𝒲                , 𝓅               ,
              smul_eq_mul, 𝓓                , lam]
            push_cast
            field_simp [hrp]
            ring
  have hden : 1 + (r : ℂ) • cayleyMat M =
      ((1 + (r : ℂ)) • (1 - Complex.I • (lam • M))) * (1 - Complex.I • M)⁻¹ := by
    unfold cayleyMat
    calc 1 + (r : ℂ) • ((1 + Complex.I • M) * (1 - Complex.I • M)⁻¹)
        = (1 - Complex.I • M) * (1 - Complex.I • M)⁻¹ +
          ((r : ℂ) • (1 + Complex.I • M)) * (1 - Complex.I • M)⁻¹ := by
            rw [𝒱                      _ hdetM, 𝒩              ]
      _ = ((1 - Complex.I • M) + (r : ℂ) • (1 + Complex.I • M)) * (1 - Complex.I • M)⁻¹ := by
            rw [← 𝒴             ]
      _ = ((1 + (r : ℂ)) • (1 - Complex.I • (lam • M))) * (1 - Complex.I • M)⁻¹ := by
            congr 1
            ext i j
            simp only [𝒵               , 𝒻               , 𝒲                , 𝓅               ,
              smul_eq_mul, 𝓓                , lam]
            push_cast
            field_simp [hrp]
            ring
  have hden_inv : (1 + (r : ℂ) • cayleyMat M)⁻¹ =
      (1 - Complex.I • M) * (((1 + (r : ℂ))⁻¹ • (1 - Complex.I • (lam • M))⁻¹)) := by
    rw [hden]
    apply 𝓁                      
    rw [𝒩              , 𝒯              , 𝒩              , 𝒯              , smul_smul,
      mul_inv_cancel₀ hrp, one_smul]
    calc ((1 - Complex.I • (lam • M)) * (1 - Complex.I • M)⁻¹) *
          ((1 - Complex.I • M) * (1 - Complex.I • (lam • M))⁻¹)
        = (1 - Complex.I • (lam • M)) * ((1 - Complex.I • M)⁻¹ * (1 - Complex.I • M)) *
          (1 - Complex.I • (lam • M))⁻¹ := by simp only [𝒦               ]
      _ = 1 := by
          rw [𝒰                      _ hdetM, 𝒳             , 𝒱                      _ hdet_lam]
  rw [mobiusMat, hnum, hden_inv, toHerm_smul, cayleyMat]
  rw [𝒩              , 𝒯              , 𝒩              , 𝒯              , smul_smul,
    mul_inv_cancel₀ hrp, one_smul]
  calc ((1 + Complex.I • (lam • M)) * (1 - Complex.I • M)⁻¹) *
        ((1 - Complex.I • M) * (1 - Complex.I • (lam • M))⁻¹)
      = (1 + Complex.I • (lam • M)) * ((1 - Complex.I • M)⁻¹ * (1 - Complex.I • M)) *
        (1 - Complex.I • (lam • M))⁻¹ := by simp only [𝒦               ]
    _ = (1 + Complex.I • (lam • M)) * (1 - Complex.I • (lam • M))⁻¹ := by
        rw [𝒰                      _ hdetM, 𝒳             ]

/-! ### Section 3: Cayley Haar measure on `U(n)`, uniqueness, and Möbius Jacobian bound -/

end HermAndUnitary

section CayleyHaar

local instance instSecondCountableMatrix (n : ℕ) :
    SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))

noncomputable local instance instMeasurableSpaceUnitary (n : ℕ) :
    MeasurableSpace (𝒞                   (Fin n) ℂ) := borel _

local instance instBorelSpaceUnitary (n : ℕ) :
    BorelSpace (𝒞                   (Fin n) ℂ) := ⟨rfl⟩

/-- Positive density `det(1 + H^2)^{-n}` on `HermCoord n`. -/
noncomputable def hermDensity {n : ℕ} (H : HermCoord n) : ℝ :=
  (((1 + (toHerm H) ^ 2).det).re)⁻¹ ^ n

private lemma hermDensity_pos {n : ℕ} (H : HermCoord n) : 0 < hermDensity H := by
  unfold hermDensity
  exact pow_pos (inv_pos.mpr (det_one_add_sq_re_pos (toHerm_isHermitian H))) n

private lemma hermDensity_le_one {n : ℕ} (H : HermCoord n) : hermDensity H ≤ 1 := by
  unfold hermDensity
  have h1 : 1 ≤ ((1 + (toHerm H) ^ 2).det).re := det_one_add_sq_re_ge_one (toHerm_isHermitian H)
  have hinv : (((1 + (toHerm H) ^ 2).det).re)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have hnn : 0 ≤ (((1 + (toHerm H) ^ 2).det).re)⁻¹ := by positivity
  exact pow_le_one₀ hnn hinv

private lemma hermDensity_continuous (n : ℕ) : Continuous (hermDensity (n := n)) := by
  unfold hermDensity
  have hbase : Continuous (fun H : HermCoord n => ((1 + (toHerm H) ^ 2).det).re) :=
    𝔛.comp                    
      (continuous_matrix_det.comp (continuous_const.add ((toHerm_continuous n).pow 2)))
  exact (hbase.inv₀ fun H => ne_of_gt (det_one_add_sq_re_pos (toHerm_isHermitian H))).pow n

/-- Unnormalized Cayley pushforward measure on `U(n)`. -/
noncomputable def cayleyRawMeasure (n : ℕ) : Measure (𝒞                   (Fin n) ℂ) :=
  Measure.map (cayley (n := n))
    (volume.withDensity (fun H => 𝒢              (hermDensity H)))

/-- The zero set of a nonzero multivariate polynomial over `ℂ` on `Fin d → ℝ` has volume 0. -/
private lemma volume_zero_of_mvPolynomial :
    ∀ {d : ℕ} (p : MvPolynomial (Fin d) ℂ),
      (∃ x : Fin d → ℝ, 𝒬                 (fun i => (x i : ℂ)) p ≠ 0) →
      volume {x : Fin d → ℝ | 𝒬                 (fun i => (x i : ℂ)) p = 0} = 0
  | 0, p, ⟨x₀, hx₀⟩ => by
      have hemp : {x : Fin 0 → ℝ | 𝒬                 (fun i => (x i : ℂ)) p = 0} = ∅ := by
        ext x
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        have hx : x = x₀ := Subsingleton.elim x x₀
        rw [hx]
        exact hx₀
      rw [hemp, measure_empty]
  | d + 1, p, ⟨x₀, hx₀⟩ => by
      let q : Polynomial (MvPolynomial (Fin d) ℂ) := 𝕐                         ℂ d p
      have hq_eval : ∀ (t : ℝ) (y : Fin d → ℝ),
          𝒬                 (fun i => ((Fin.cons (α := fun _ => ℝ) t y) i : ℂ)) p =
            (q.map (𝒬                 (fun i => (y i : ℂ)))).eval (t : ℂ) := by
        intro t y
        have h := 𝕒                                  (fun i : Fin d => (y i : ℂ)) (t : ℂ) p
        have hcons : (fun i : Fin (d + 1) => ((Fin.cons (α := fun _ => ℝ) t y) i : ℂ)) =
            Fin.cons (α := fun _ => ℂ) (t : ℂ) (fun i : Fin d => (y i : ℂ)) := by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp
        rw [hcons, h]
      have hpoly_ne : q.map (𝒬                 (fun i => ((Fin.tail x₀) i : ℂ))) ≠ 0 := by
        intro h0
        have hev := hq_eval (x₀ 0) (Fin.tail x₀)
        rw [Fin.cons_self_tail, h0, 𝕙                   ] at hev
        exact hx₀ hev
      obtain ⟨m, hm⟩ : ∃ m : ℕ,
          𝒬                 (fun i => ((Fin.tail x₀) i : ℂ)) (q.coeff m) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hpoly_ne
        ext m
        simp [𝔓                   , hall m]
      have hbad_y : volume {y : Fin d → ℝ | 𝒬                 (fun i => (y i : ℂ)) (q.coeff m) = 0} = 0 :=
        volume_zero_of_mvPolynomial (q.coeff m) ⟨Fin.tail x₀, hm⟩
      let S : Set (Fin (d + 1) → ℝ) := {x | 𝒬                 (fun i => (x i : ℂ)) p = 0}
      have hcont_p : Continuous (fun x : Fin (d + 1) → ℝ =>
          𝒬                 (fun i => (x i : ℂ)) p) := by
        have h1 : Continuous (fun x : Fin (d + 1) → ℝ => (fun i => (x i : ℂ))) :=
          continuous_pi fun i => 𝓃.comp                         (continuous_apply i)
        exact (𝕔                            p).comp h1
      have hS_meas : MeasurableSet S := (isClosed_eq hcont_p continuous_const).measurableSet
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
      have hmp : MeasurePreserving e volume (volume.prod volume) :=
        MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
      have hpre : S = e ⁻¹' (e '' S) := (e.preimage_image S).symm
      change volume S = 0
      rw [hpre, hmp.measure_preimage (e.measurableSet_image.mpr hS_meas).nullMeasurableSet,
        Measure.prod_apply_symm (e.measurableSet_image.mpr hS_meas)]
      refine lintegral_eq_zero_iff (measurable_measure_prodMk_right
        (e.measurableSet_image.mpr hS_meas)) |>.mpr ?_
      have hae : ∀ᵐ y : Fin d → ℝ ∂volume,
          𝒬                 (fun i => (y i : ℂ)) (q.coeff m) ≠ 0 := by
        rw [ae_iff]
        simpa using hbad_y
      filter_upwards [hae] with y hy
      have hpy_ne : q.map (𝒬                 (fun i => (y i : ℂ))) ≠ 0 := by
        intro h0
        have := congr_arg (fun r => 𝕚                r m) h0
        simp [𝔓                   ] at this
        exact hy this
      have hslice_sub : (Prod.mk · y) ⁻¹' (e '' S) ⊆
          {t : ℝ | (q.map (𝒬                 (fun i => (y i : ℂ)))).eval (t : ℂ) = 0} := by
        intro t ht
        simp only [mem_preimage, mem_image] at ht
        obtain ⟨x, hxS, hxe⟩ := ht
        have hx_eq : x = Fin.cons t y := by
          have h1 := congr_arg e.symm hxe
          rw [e.symm_apply_apply] at h1
          rw [h1]
          ext j
          refine Fin.cases ?_ ?_ j <;> simp [e]
        change (q.map (𝒬                 (fun i => (y i : ℂ)))).eval (t : ℂ) = 0
        rw [← hq_eval t y, ← hx_eq]
        exact hxS
      have hfin : Set.Finite
          {t : ℝ | (q.map (𝒬                 (fun i => (y i : ℂ)))).eval (t : ℂ) = 0} := by
        have hroots : ((q.map (𝒬                 (fun i => (y i : ℂ)))).roots.toFinset : Set ℂ).Finite :=
          𝔨                   _
        change (𝕬              ⁻¹'
          {z : ℂ | (q.map (𝒬                 (fun i => (y i : ℂ)))).eval z = 0}).Finite
        refine Set.Finite.preimage (𝔑.injOn                       ) (hroots.subset ?_)
        intro z hz
        simp only [mem_setOf_eq] at hz
        simp only [𝔸             , 𝔔                    , 𝓺                    hpy_ne,
          𝔜.def                ]
        exact hz
      exact measure_mono_null hslice_sub (hfin.measure_zero volume)

/-- The bad locus `{H | det((1 - i H) + V (1 + i H)) = 0}` has volume 0 in `HermCoord n`. -/
private lemma volume_cayley_bad_eq_zero {n : ℕ} (V : 𝒞                   (Fin n) ℂ) :
    volume {H : HermCoord n | (1 + V.1 * (cayley H).1).det = 0} = 0 := by
  let flatEquiv : (Fin (n * n) → ℝ) ≃ₗ[ℝ] HermCoord n :=
    { toFun := fun x i j => x (finProdFinEquiv (i, j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun H k => H (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      left_inv := fun x => by ext k; exact congr_arg x (finProdFinEquiv.apply_symm_apply k)
      right_inv := fun H => by ext i j; simp }
  let Xmat : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n * n)) ℂ) :=
    fun i j =>
      if i = j then 𝓩              (finProdFinEquiv (i, i))
      else if i < j then
        𝓩              (finProdFinEquiv (i, j)) +
          𝓸              Complex.I * 𝓩              (finProdFinEquiv (j, i))
      else
        𝓩              (finProdFinEquiv (j, i)) -
          𝓸              Complex.I * 𝓩              (finProdFinEquiv (i, j))
  let Vmat : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n * n)) ℂ) :=
    V.1.map (𝓸             )
  let cI : MvPolynomial (Fin (n * n)) ℂ := 𝓸              Complex.I
  let Qmat : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n * n)) ℂ) :=
    (1 - cI • Xmat) + Vmat * (1 + cI • Xmat)
  let p : MvPolynomial (Fin (n * n)) ℂ := Qmat.det
  have heval_X : ∀ (x : Fin (n * n) → ℝ),
      Xmat.map (𝒬                 (fun k => (x k : ℂ))) =
        toHerm (flatEquiv x) := by
    intro x
    ext i j
    change 𝒬                 (fun k => (x k : ℂ)) (Xmat i j) = toHerm (flatEquiv x) i j
    simp only [Xmat, toHerm, flatEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs <;> simp [mul_comm]
  have heval_p : ∀ (x : Fin (n * n) → ℝ),
      𝒬                 (fun k => (x k : ℂ)) p =
        ((1 - Complex.I • toHerm (flatEquiv x)) +
          V.1 * (1 + Complex.I • toHerm (flatEquiv x))).det := by
    intro x
    dsimp only [p]
    rw [RingHom.map_det (𝒬                 (fun k => (x k : ℂ))) Qmat]
    congr 1
    ext i j
    change 𝒬                 (fun k => (x k : ℂ)) (Qmat i j) = _
    simp only [Qmat, Vmat, cI, 𝒵               , 𝒻               , 𝓅               ,
      𝒲                , 𝒹               , 𝔳               , map_add, map_sub, map_sum, map_mul,
      𝕓                  , smul_eq_mul]
    have hX := fun a b => congr_fun (congr_fun (heval_X x) a) b
    simp only [𝔳               ] at hX
    simp only [hX, apply_ite (𝒬                 (fun k => (x k : ℂ))), map_one, map_zero]
  have hdet_eq : ∀ H : HermCoord n,
      (1 + V.1 * (cayley H).1).det = 0 ↔
        ((1 - Complex.I • toHerm H) + V.1 * (1 + Complex.I • toHerm H)).det = 0 := by
    intro H
    have hdetM : (1 - Complex.I • toHerm H).det ≠ 0 :=
      det_one_sub_I_smul_ne_zero (toHerm_isHermitian H)
    have hfac : (1 + V.1 * (cayley H).1) * (1 - Complex.I • toHerm H) =
        (1 - Complex.I • toHerm H) + V.1 * (1 + Complex.I • toHerm H) := by
      change (1 + V.1 * ((1 + Complex.I • toHerm H) * (1 - Complex.I • toHerm H)⁻¹)) *
          (1 - Complex.I • toHerm H) = _
      rw [𝒴             , 𝒪             , 𝒦               , 𝒦               ,
        𝒰                      _ (isUnit_iff_ne_zero.mpr hdetM), 𝒳             ]
    have hd := congr_arg 𝖏          hfac
    rw [𝓗             ] at hd
    rw [← hd, mul_eq_zero, or_iff_left hdetM]
  have hp_ne : ∃ x : Fin (n * n) → ℝ, 𝒬                 (fun k => (x k : ℂ)) p ≠ 0 := by
    have hinj : 𝔤                  (fun t : ℝ => -((1 - Complex.I * (t : ℂ)) / (1 + Complex.I * (t : ℂ)))) := by
      intro t₁ t₂ heq
      have h1 : (1 + Complex.I * (t₁ : ℂ)) ≠ 0 := by
        intro h0
        have := congr_arg 𝓜          h0
        simp at this
      have h2 : (1 + Complex.I * (t₂ : ℂ)) ≠ 0 := by
        intro h0
        have := congr_arg 𝓜          h0
        simp at this
      have heq' : (1 - Complex.I * (t₁ : ℂ)) / (1 + Complex.I * (t₁ : ℂ)) =
          (1 - Complex.I * (t₂ : ℂ)) / (1 + Complex.I * (t₂ : ℂ)) := neg_inj.mp heq
      rw [div_eq_div_iff h1 h2] at heq'
      have hdiff : 2 * Complex.I * ((t₂ : ℂ) - (t₁ : ℂ)) = 0 := by linear_combination heq'
      have h2I : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      have hsub := eq_zero_of_ne_zero_of_mul_left_eq_zero h2I hdiff
      exact 𝔑                        (sub_eq_zero.mp hsub).symm
    have hinf : Set.Infinite (Set.range (fun t : ℝ => -((1 - Complex.I * (t : ℂ)) / (1 + Complex.I * (t : ℂ))))) :=
      Set.infinite_range_of_injective hinj
    have hfin : (V.1.charpoly.roots.toFinset : Set ℂ).Finite := 𝔨                   _
    obtain ⟨z, ⟨t, rfl⟩, hz_not⟩ := (hinf.diff hfin).nonempty
    have h1t : (1 + Complex.I * (t : ℂ)) ≠ 0 := by
      intro h0; have := congr_arg 𝓜          h0; simp at this
    refine ⟨fun k => if (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm k).2 then t else 0, ?_⟩
    rw [heval_p]
    have htoH : toHerm (flatEquiv (fun k =>
        if (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm k).2 then t else 0)) =
        (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      simp only [flatEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Equiv.symm_apply_apply, toHerm, 𝒲                , 𝓅               , smul_eq_mul]
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hne : i ≠ j := ne_of_lt hlt
        have hne' : j ≠ i := ne_of_gt hlt
        simp [hne, hne', hlt]
      · simp
      · have hne : i ≠ j := ne_of_gt hgt
        have hne' : j ≠ i := ne_of_lt hgt
        have hnot : ¬ i < j := not_lt_of_gt hgt
        simp [hne, hne', hnot]
    rw [htoH]
    set lam : ℂ := -((1 - Complex.I * (t : ℂ)) / (1 + Complex.I * (t : ℂ)))
    have hmat : (1 - Complex.I • ((t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))) +
        V.1 * (1 + Complex.I • ((t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))) =
        (1 + Complex.I * (t : ℂ)) • (V.1 - lam • 1) := by
      ext i j
      simp only [𝒵               , 𝒻               , 𝒲                , 𝓅               ,
        𝒷             , 𝒳             , 𝒯              , smul_eq_mul, lam]
      field_simp [h1t]
      ring
    rw [hmat, 𝓑              , 𝒽               ]
    refine mul_ne_zero (pow_ne_zero n h1t) ?_
    intro hdet0
    apply hz_not
    simp only [𝔸             , 𝔔                    ,
      𝓺                    V.1.charpoly_monic.ne_zero, 𝔜.def                ]
    have hev : V.1.charpoly.eval lam = (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - V.1).det := by
      rw [𝔣                   ]
      congr 1
      ext i j
      simp [𝔧                  , 𝔞                    , 𝓅               ]
    rw [hev]
    have hneg : lam • (1 : Matrix (Fin n) (Fin n) ℂ) - V.1 = -(V.1 - lam • 1) := by abel
    rw [hneg, 𝔎             , hdet0, mul_zero]
  have hzero_flat := volume_zero_of_mvPolynomial p hp_ne
  let S : Set (HermCoord n) := {H | (1 + V.1 * (cayley H).1).det = 0}
  have hmeas_S : MeasurableSet S := by
    have hc : Continuous (fun H : HermCoord n => (1 + V.1 * (cayley H).1).det) :=
      continuous_matrix_det.comp (continuous_const.add
        (continuous_const.mul (continuous_subtype_val.comp (cayley_continuous n))))
    exact (isClosed_eq hc continuous_const).measurableSet
  have hpre_zero : volume (flatEquiv ⁻¹' S) = 0 := by
    have hset : flatEquiv ⁻¹' S =
        {x : Fin (n * n) → ℝ | 𝒬                 (fun k => (x k : ℂ)) p = 0} := by
      ext x
      simp only [mem_preimage, S, mem_ofPred_eq, hdet_eq, heval_p]
    rw [hset]
    exact hzero_flat
  have hclm_cont : Continuous flatEquiv := flatEquiv.toLinearMap.continuous_of_finiteDimensional
  have hclm_inv : Continuous flatEquiv.symm := flatEquiv.symm.toLinearMap.continuous_of_finiteDimensional
  let cle : (Fin (n * n) → ℝ) ≃L[ℝ] HermCoord n :=
    { flatEquiv with
      continuous_toFun := hclm_cont
      continuous_invFun := hclm_inv }
  have hmap_zero : Measure.map cle (volume : Measure (Fin (n * n) → ℝ)) S = 0 := by
    rw [Measure.map_apply cle.continuous.measurable hmeas_S]
    exact hpre_zero
  have hhaar_map : Measure.IsAddHaarMeasure (Measure.map cle (volume : Measure (Fin (n * n) → ℝ))) :=
    cle.isAddHaarMeasure_map volume
  let K₀ : TopologicalSpace.PositiveCompacts (HermCoord n) :=
    ⟨⟨Metric.closedBall 0 1, isCompact_closedBall 0 1⟩,
      ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)⟩⟩
  have hu1 := Measure.addHaarMeasure_unique (volume : Measure (HermCoord n)) K₀
  have hu2 := Measure.addHaarMeasure_unique
    (Measure.map cle (volume : Measure (Fin (n * n) → ℝ))) K₀
  haveI : Measure.IsAddHaarMeasure (Measure.map cle (volume : Measure (Fin (n * n) → ℝ))) := hhaar_map
  have hKpos : 0 < Measure.map cle (volume : Measure (Fin (n * n) → ℝ)) K₀ :=
    isOpen_interior.measure_pos _ K₀.interior_nonempty |>.trans_le
      (measure_mono interior_subset)
  have hbase_zero : Measure.addHaarMeasure K₀ S = 0 := by
    rw [hu2, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at hmap_zero
    exact hmap_zero.resolve_left hKpos.ne'
  change volume S = 0
  rw [hu1, Measure.smul_apply, hbase_zero, smul_zero]

/-- Open full-measure chart domain `Ω_V = {H | det(1 + V * cayley H) ≠ 0}`. -/
private def cayleyDom {n : ℕ} (V : 𝒞                   (Fin n) ℂ) : Set (HermCoord n) :=
  {H | (1 + V.1 * (cayley H).1).det ≠ 0}

/-- Left-translation map `T_V(H) = C⁻¹(V * C(H))` in Hermitian coordinates. -/
private noncomputable def cayleyTrans {n : ℕ} (V : 𝒞                   (Fin n) ℂ)
    (H : HermCoord n) : HermCoord n :=
  fromHerm (cayleyInvMat (V.1 * (cayley H).1))

private lemma cayleyDom_isOpen {n : ℕ} (V : 𝒞                   (Fin n) ℂ) :
    IsOpen (cayleyDom V) := by
  have hc : Continuous (fun H : HermCoord n => (1 + V.1 * (cayley H).1).det) :=
    continuous_matrix_det.comp (continuous_const.add
      (continuous_const.mul (continuous_subtype_val.comp (cayley_continuous n))))
  exact isOpen_ne.preimage hc

private lemma cayleyDom_compl_volume {n : ℕ} (V : 𝒞                   (Fin n) ℂ) :
    volume (cayleyDom V)ᶜ = 0 := by
  simpa [cayleyDom, compl_setOf] using volume_cayley_bad_eq_zero V

private lemma cayley_cayleyTrans {n : ℕ} (V : 𝒞                   (Fin n) ℂ)
    {H : HermCoord n} (hH : H ∈ cayleyDom V) :
    cayley (cayleyTrans V H) = V * cayley H := by
  apply Subtype.ext
  have hdet : (V.1 * (cayley H).1 + 1).det ≠ 0 := by rwa [add_comm]
  have hU : V.1 * (cayley H).1 ∈ 𝒞                   (Fin n) ℂ := (V * cayley H).2
  have hHerm : (cayleyInvMat (V.1 * (cayley H).1)).IsHermitian :=
    cayleyInvMat_isHermitian hU hdet
  change cayleyMat (toHerm (fromHerm (cayleyInvMat (V.1 * (cayley H).1)))) = V.1 * (cayley H).1
  rw [toHerm_fromHerm hHerm, cayleyMat_cayleyInvMat hdet]

private lemma cayleyTrans_mem_dom {n : ℕ} (V : 𝒞                   (Fin n) ℂ)
    {H : HermCoord n} (hH : H ∈ cayleyDom V) :
    cayleyTrans V H ∈ cayleyDom V⁻¹ := by
  change (1 + V⁻¹.1 * (cayley (cayleyTrans V H)).1).det ≠ 0
  rw [cayley_cayleyTrans V hH]
  have hmul : V⁻¹.1 * (V * cayley H).1 = (cayley H).1 := by
    have : (V⁻¹ * (V * cayley H)).1 = (cayley H).1 := by rw [inv_mul_cancel_left]
    exact this
  rw [hmul, add_comm]
  change (cayleyMat (toHerm H) + 1).det ≠ 0
  rw [cayleyMat_add_one (toHerm_isHermitian H), 𝓑              , 𝒽               ]
  refine mul_ne_zero (pow_ne_zero n two_ne_zero) ?_
  rw [𝓻                     , 𝓚                   ]
  exact inv_ne_zero (det_one_sub_I_smul_ne_zero (toHerm_isHermitian H))

private lemma cayleyTrans_inv_left {n : ℕ} (V : 𝒞                   (Fin n) ℂ)
    {H : HermCoord n} (hH : H ∈ cayleyDom V) :
    cayleyTrans V⁻¹ (cayleyTrans V H) = H := by
  change fromHerm (cayleyInvMat (V⁻¹.1 * (cayley (cayleyTrans V H)).1)) = H
  rw [cayley_cayleyTrans V hH]
  have hmul : V⁻¹.1 * (V * cayley H).1 = (cayley H).1 := by
    have : (V⁻¹ * (V * cayley H)).1 = (cayley H).1 := by rw [inv_mul_cancel_left]
    exact this
  rw [hmul]
  change fromHerm (cayleyInvMat (cayleyMat (toHerm H))) = H
  rw [cayleyInvMat_cayleyMat (toHerm_isHermitian H), fromHerm_toHerm]

private lemma cayleyTrans_image {n : ℕ} (V : 𝒞                   (Fin n) ℂ) :
    cayleyTrans V '' cayleyDom V = cayleyDom V⁻¹ := by
  ext K
  constructor
  · rintro ⟨H, hH, rfl⟩
    exact cayleyTrans_mem_dom V hH
  · intro hK
    refine ⟨cayleyTrans V⁻¹ K, ?_, ?_⟩
    · simpa [inv_inv] using cayleyTrans_mem_dom V⁻¹ hK
    · simpa [inv_inv] using cayleyTrans_inv_left V⁻¹ hK

private lemma cayleyTrans_injOn {n : ℕ} (V : 𝒞                   (Fin n) ℂ) :
    𝕕         (cayleyTrans V) (cayleyDom V) := by
  intro H₁ hH₁ H₂ hH₂ heq
  have h := congr_arg (cayleyTrans V⁻¹) heq
  rwa [cayleyTrans_inv_left V hH₁, cayleyTrans_inv_left V hH₂] at h

private lemma cayleyTrans_continuousOn {n : ℕ} (V : 𝒞                   (Fin n) ℂ) :
    ContinuousOn (cayleyTrans V) (cayleyDom V) := by
  unfold cayleyTrans cayleyInvMat
  refine (fromHerm_continuous n).comp_continuousOn ?_
  refine ContinuousOn.const_smul ?_ (-Complex.I)
  have hU : Continuous (fun H : HermCoord n => V.1 * (cayley H).1) :=
    continuous_const.mul (continuous_subtype_val.comp (cayley_continuous n))
  refine (hU.sub continuous_const).continuousOn.mul ?_
  refine continuousOn_matrix_inv.comp (hU.add continuous_const).continuousOn ?_
  intro H hH
  change (V.1 * (cayley H).1 + 1).det ≠ 0
  rwa [add_comm]

/-- Helper matrix `A_V(H) = (1 - i K) V (1 - i H)⁻¹` whose congruence is `D(T_V)_H`. -/
private noncomputable def cayleyJacMat {n : ℕ} (V : 𝒞                   (Fin n) ℂ)
    (H : HermCoord n) : Matrix (Fin n) (Fin n) ℂ :=
  (1 - Complex.I • toHerm (cayleyTrans V H)) * V.1 * (1 - Complex.I • toHerm H)⁻¹

private lemma cayleyJacMat_conjTranspose {n : ℕ} (V : 𝒞                   (Fin n) ℂ)
    {H : HermCoord n} (hH : H ∈ cayleyDom V) :
    (cayleyJacMat V H)ᴴ = (1 - Complex.I • toHerm H)⁻¹ * (1 - Complex.I • toHerm (cayleyTrans V H)) := by
  set Hm := toHerm H
  set Km := toHerm (cayleyTrans V H)
  have hHm : Hm.IsHermitian := toHerm_isHermitian H
  have hKm : Km.IsHermitian := toHerm_isHermitian (cayleyTrans V H)
  have hdetH1 : IsUnit (1 + Complex.I • Hm).det :=
    isUnit_iff_ne_zero.mpr (det_one_add_I_smul_ne_zero hHm)
  have hdetK2 : IsUnit (1 - Complex.I • Km).det :=
    isUnit_iff_ne_zero.mpr (det_one_sub_I_smul_ne_zero hKm)
  have hCK : cayleyMat Km = V.1 * cayleyMat Hm := congr_arg Subtype.val (cayley_cayleyTrans V hH)
  have hrel : V.1ᴴ * (1 + Complex.I • Km) = (1 + Complex.I • Hm) * (1 - Complex.I • Hm)⁻¹ * (1 - Complex.I • Km) := by
    have hV : V.1ᴴ * V.1 = 1 := 𝓒.mp                            V.2
    have h1 : V.1ᴴ * ((1 + Complex.I • Km) * (1 - Complex.I • Km)⁻¹) * (1 - Complex.I • Km) =
        V.1ᴴ * (V.1 * ((1 + Complex.I • Hm) * (1 - Complex.I • Hm)⁻¹)) * (1 - Complex.I • Km) :=
      congr_arg (fun M => V.1ᴴ * M * (1 - Complex.I • Km)) hCK
    calc V.1ᴴ * (1 + Complex.I • Km)
        = V.1ᴴ * (1 + Complex.I • Km) * ((1 - Complex.I • Km)⁻¹ * (1 - Complex.I • Km)) := by
            rw [𝒰                      _ hdetK2, 𝒳             ]
      _ = V.1ᴴ * ((1 + Complex.I • Km) * (1 - Complex.I • Km)⁻¹) * (1 - Complex.I • Km) := by
            simp only [𝒦               ]
      _ = V.1ᴴ * (V.1 * ((1 + Complex.I • Hm) * (1 - Complex.I • Hm)⁻¹)) * (1 - Complex.I • Km) := h1
      _ = (V.1ᴴ * V.1) * ((1 + Complex.I • Hm) * (1 - Complex.I • Hm)⁻¹) * (1 - Complex.I • Km) := by
            simp only [𝒦               ]
      _ = (1 + Complex.I • Hm) * (1 - Complex.I • Hm)⁻¹ * (1 - Complex.I • Km) := by
            rw [hV, 𝒪             ]
  unfold cayleyJacMat
  rw [conjTranspose_mul, conjTranspose_mul, 𝓍                               ]
  have hconjH : (1 - Complex.I • Hm)ᴴ = 1 + Complex.I • Hm := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hHm.eq,
      RCLike.star_def, 𝓆             , neg_smul, sub_neg_eq_add]
  have hconjK : (1 - Complex.I • Km)ᴴ = 1 + Complex.I • Km := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hKm.eq,
      RCLike.star_def, 𝓆             , neg_smul, sub_neg_eq_add]
  rw [hconjH, hconjK, hrel]
  calc (1 + Complex.I • Hm)⁻¹ * ((1 + Complex.I • Hm) * (1 - Complex.I • Hm)⁻¹ * (1 - Complex.I • Km))
      = ((1 + Complex.I • Hm)⁻¹ * (1 + Complex.I • Hm)) * (1 - Complex.I • Hm)⁻¹ * (1 - Complex.I • Km) := by
          simp only [𝒦               ]
    _ = (1 - Complex.I • Hm)⁻¹ * (1 - Complex.I • Km) := by
          rw [𝒰                      _ hdetH1, 𝒪             ]

/-- Exact algebraic increment identity for `cayleyTrans`. -/
private lemma cayleyTrans_sub_eq {n : ℕ} (V : 𝒞                   (Fin n) ℂ)
    {H X : HermCoord n} (hH : H ∈ cayleyDom V) (hHX : H + X ∈ cayleyDom V) :
    toHerm (cayleyTrans V (H + X)) - toHerm (cayleyTrans V H) =
      cayleyJacMat V H * toHerm X *
        ((1 - Complex.I • toHerm (H + X))⁻¹ * (1 - Complex.I • toHerm (cayleyTrans V (H + X)))) := by
  set Hm := toHerm H
  set Xm := toHerm X
  set HXm := toHerm (H + X)
  set Km := toHerm (cayleyTrans V H)
  set KXm := toHerm (cayleyTrans V (H + X))
  have hHXm_eq : HXm = Hm + Xm := toHerm_add H X
  have hHm : Hm.IsHermitian := toHerm_isHermitian H
  have hHXm : HXm.IsHermitian := toHerm_isHermitian (H + X)
  have hKm : Km.IsHermitian := toHerm_isHermitian (cayleyTrans V H)
  have hKXm : KXm.IsHermitian := toHerm_isHermitian (cayleyTrans V (H + X))
  have hdetH : IsUnit (1 - Complex.I • Hm).det := isUnit_iff_ne_zero.mpr (det_one_sub_I_smul_ne_zero hHm)
  have hdetHX : IsUnit (1 - Complex.I • HXm).det := isUnit_iff_ne_zero.mpr (det_one_sub_I_smul_ne_zero hHXm)
  have hdetK : IsUnit (1 - Complex.I • Km).det := isUnit_iff_ne_zero.mpr (det_one_sub_I_smul_ne_zero hKm)
  have hdetKX : IsUnit (1 - Complex.I • KXm).det := isUnit_iff_ne_zero.mpr (det_one_sub_I_smul_ne_zero hKXm)
  set U := V.1 * cayleyMat Hm
  set UX := V.1 * cayleyMat HXm
  have hU_eq : U = cayleyMat Km := (congr_arg Subtype.val (cayley_cayleyTrans V hH)).symm
  have hUX_eq : UX = cayleyMat KXm := (congr_arg Subtype.val (cayley_cayleyTrans V hHX)).symm
  have hU_add_inv : (U + 1)⁻¹ = (2⁻¹ : ℂ) • (1 - Complex.I • Km) := by
    rw [hU_eq, cayleyMat_add_one hKm]
    apply 𝓁                      
    rw [𝒩              , 𝒯              , smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
      𝒰                      _ hdetK]
  have hUX_add_inv : (UX + 1)⁻¹ = (2⁻¹ : ℂ) • (1 - Complex.I • KXm) := by
    rw [hUX_eq, cayleyMat_add_one hKXm]
    apply 𝓁                      
    rw [𝒩              , 𝒯              , smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
      𝒰                      _ hdetKX]
  have hdetU1 : IsUnit (U + 1).det := by
    rw [isUnit_iff_ne_zero, add_comm]; exact hH
  have hdetUX1 : IsUnit (UX + 1).det := by
    rw [isUnit_iff_ne_zero, add_comm]; exact hHX
  have hinv_diff : ∀ {P Q : Matrix (Fin n) (Fin n) ℂ}, IsUnit P.det → IsUnit Q.det →
      Q⁻¹ - P⁻¹ = P⁻¹ * (P - Q) * Q⁻¹ := fun {P Q} hP hQ => by
    rw [𝓖             , 𝓏             , 𝒰                      _ hP, 𝒪             ,
      𝒦               , 𝒱                      _ hQ, 𝒳             ]
  have hCdiff : cayleyMat HXm - cayleyMat Hm =
      (2 * Complex.I) • ((1 - Complex.I • Hm)⁻¹ * Xm * (1 - Complex.I • HXm)⁻¹) := by
    have h1 : cayleyMat HXm - cayleyMat Hm = (cayleyMat HXm + 1) - (cayleyMat Hm + 1) := by abel
    rw [h1, cayleyMat_add_one hHXm, cayleyMat_add_one hHm, ← smul_sub,
      hinv_diff hdetH hdetHX]
    have hsub : (1 - Complex.I • Hm) - (1 - Complex.I • HXm) = Complex.I • Xm := by
      rw [hHXm_eq, smul_add]; abel
    rw [hsub, 𝒯              , 𝒩              , smul_smul]
  have hUdiff : UX - U =
      (2 * Complex.I) • (V.1 * (1 - Complex.I • Hm)⁻¹ * Xm * (1 - Complex.I • HXm)⁻¹) := by
    change V.1 * cayleyMat HXm - V.1 * cayleyMat Hm = _
    rw [← 𝓖             , hCdiff, 𝒯              ]
    simp only [𝒦               ]
  have hK_eq : Km = (-Complex.I) • 1 + (2 * Complex.I) • (U + 1)⁻¹ := by
    rw [hU_add_inv, smul_smul]
    have h2 : (2 * Complex.I) * 2⁻¹ = Complex.I := by ring
    rw [h2, smul_sub, smul_smul, 𝓀              , neg_one_smul, sub_neg_eq_add, neg_smul]
    abel
  have hKX_eq : KXm = (-Complex.I) • 1 + (2 * Complex.I) • (UX + 1)⁻¹ := by
    rw [hUX_add_inv, smul_smul]
    have h2 : (2 * Complex.I) * 2⁻¹ = Complex.I := by ring
    rw [h2, smul_sub, smul_smul, 𝓀              , neg_one_smul, sub_neg_eq_add, neg_smul]
    abel
  have hKdiff : KXm - Km = (-2 * Complex.I) • ((U + 1)⁻¹ * (UX - U) * (UX + 1)⁻¹) := by
    rw [hKX_eq, hK_eq]
    have h1 : ((-Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) + (2 * Complex.I) • (UX + 1)⁻¹) -
        ((-Complex.I) • 1 + (2 * Complex.I) • (U + 1)⁻¹) =
        (2 * Complex.I) • ((UX + 1)⁻¹ - (U + 1)⁻¹) := by
      rw [smul_sub]; abel
    rw [h1, hinv_diff hdetU1 hdetUX1]
    have h2 : (U + 1) - (UX + 1) = -(UX - U) := by abel
    rw [h2, 𝓾             , 𝖆             , smul_neg, ← neg_smul]
    congr 1
    ring
  rw [hKdiff, hUdiff, hU_add_inv, hUX_add_inv]
  simp only [𝒯              , 𝒩              , smul_smul]
  have hcoeff : (-2 * Complex.I) * (2⁻¹ * (2 * Complex.I * 2⁻¹)) = 1 := by
    calc (-2 * Complex.I) * (2⁻¹ * (2 * Complex.I * 2⁻¹))
        = -(Complex.I * Complex.I) * (2 * 2⁻¹) * (2 * 2⁻¹) := by ring
      _ = 1 := by rw [𝓀              ]; norm_num
  rw [hcoeff, one_smul]
  unfold cayleyJacMat
  simp only [𝒦               ]
  rfl

/-- `HasFDerivAt` for `cayleyTrans V` at every point `H ∈ cayleyDom V`. -/
private lemma hasFDerivAt_cayleyTrans {n : ℕ} (V : 𝒞                   (Fin n) ℂ)
    {H : HermCoord n} (hH : H ∈ cayleyDom V) :
    HasFDerivAt (cayleyTrans V) (conjHerm (cayleyJacMat V H)).toContinuousLinearMap H := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  set A := cayleyJacMat V H
  let Mfun : HermCoord n → Matrix (Fin n) (Fin n) ℂ := fun X =>
    (1 - Complex.I • toHerm (H + X))⁻¹ * (1 - Complex.I • toHerm (cayleyTrans V (H + X))) -
      (1 - Complex.I • toHerm H)⁻¹ * (1 - Complex.I • toHerm (cayleyTrans V H))
  have hM0 : Mfun 0 = 0 := by simp [Mfun]
  have hMcont : ContinuousAt Mfun 0 := by
    have hadd : ContinuousAt (fun X : HermCoord n => H + X) 0 :=
      (continuous_const.add continuous_id).continuousAt
    have hT : ContinuousAt (fun X : HermCoord n => cayleyTrans V (H + X)) 0 := by
      have h1 : ContinuousAt (cayleyTrans V) (H + 0) :=
        (cayleyTrans_continuousOn V).continuousAt ((cayleyDom_isOpen V).mem_nhds (by simpa using hH))
      exact h1.comp hadd
    have hinv : ContinuousAt (fun X : HermCoord n => (1 - Complex.I • toHerm (H + X))⁻¹) 0 := by
      have hc : Continuous (fun X : HermCoord n => (1 : Matrix (Fin n) (Fin n) ℂ) -
          Complex.I • toHerm (H + X)) :=
        continuous_const.sub (Continuous.const_smul ((toHerm_continuous n).comp
          (continuous_const.add continuous_id)) Complex.I)
      exact (continuousOn_matrix_inv.comp_continuous hc
        (fun X => det_one_sub_I_smul_ne_zero (toHerm_isHermitian (H + X)))).continuousAt
    have hK : ContinuousAt (fun X : HermCoord n =>
        (1 : Matrix (Fin n) (Fin n) ℂ) - Complex.I • toHerm (cayleyTrans V (H + X))) 0 :=
      continuousAt_const.sub (((toHerm_continuous n).continuousAt.comp hT).const_smul Complex.I)
    exact (hinv.mul hK).sub continuousAt_const
  have hM_tendsto : Tendsto Mfun (𝓝 0) (𝓝 0) := by
    simpa [hM0] using hMcont.tendsto
  let C : ℝ := ∑ a : Fin n, ∑ b : Fin n, 2 * ‖A a b‖ + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, 2 * ‖A a b‖ :=
      𝓦                 fun _ _ => 𝓦                 fun _ _ => by positivity
    linarith
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hopen : ∀ᶠ X in 𝓝 (0 : HermCoord n), H + X ∈ cayleyDom V := by
    have hadd : ContinuousAt (fun X : HermCoord n => H + X) 0 :=
      (continuous_const.add continuous_id).continuousAt
    exact hadd.eventually ((cayleyDom_isOpen V).mem_nhds (by simpa using hH))
  have hsmall : ∀ᶠ X in 𝓝 (0 : HermCoord n), ∀ a b : Fin n,
      ‖Mfun X a b‖ ≤ ε / (C * ((n : ℝ) + 1)) := by
    have hδ : 0 < ε / (C * ((n : ℝ) + 1)) := by positivity
    have hall : ∀ a b : Fin n, ∀ᶠ X in 𝓝 (0 : HermCoord n),
        ‖Mfun X a b‖ < ε / (C * ((n : ℝ) + 1)) := by
      intro a b
      have hcomp : Tendsto (fun X => Mfun X a b) (𝓝 0) (𝓝 0) := by
        have h1 : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ => M a b) :=
          (continuous_apply b).comp (continuous_apply a)
        exact h1.continuousAt.tendsto.comp hM_tendsto
      have hev := (tendsto_iff_norm_sub_tendsto_zero.mp hcomp).eventually (Iio_mem_nhds hδ)
      simpa using hev
    have hfin : ∀ᶠ X in 𝓝 (0 : HermCoord n), ∀ p : Fin n × Fin n,
        ‖Mfun X p.1 p.2‖ < ε / (C * ((n : ℝ) + 1)) :=
      ą.mpr                     fun p => hall p.1 p.2
    filter_upwards [hfin] with X hX a b
    exact (hX (a, b)).le
  filter_upwards [hopen, hsmall] with X hHX hMsmall
  have hdiff : cayleyTrans V (H + X) - cayleyTrans V H -
      (conjHerm A).toContinuousLinearMap X = fromHerm (A * toHerm X * Mfun X) := by
    change cayleyTrans V (H + X) - cayleyTrans V H - fromHerm (A * toHerm X * Aᴴ) = _
    have h1 : cayleyTrans V (H + X) - cayleyTrans V H =
        fromHerm (toHerm (cayleyTrans V (H + X)) - toHerm (cayleyTrans V H)) := by
      rw [fromHerm_sub, fromHerm_toHerm, fromHerm_toHerm]
    rw [h1, ← fromHerm_sub, cayleyTrans_sub_eq V hH hHX, cayleyJacMat_conjTranspose V hH,
      ← 𝓖             ]
  rw [hdiff]
  have htoHerm_le : ∀ a b : Fin n, ‖toHerm X a b‖ ≤ 2 * ‖X‖ := by
    intro a b
    have hle : ∀ i j : Fin n, ‖X i j‖ ≤ ‖X‖ := fun i j =>
      (norm_le_pi_norm (X i) j).trans (norm_le_pi_norm X i)
    simp only [toHerm]
    split_ifs
    · have := hle a a; rw [𝓋                ]; linarith [norm_nonneg X]
    · calc ‖(X a b : ℂ) + (X b a : ℂ) * Complex.I‖
          ≤ ‖(X a b : ℂ)‖ + ‖(X b a : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = ‖X a b‖ + ‖X b a‖ := by simp [𝓋                ]
        _ ≤ ‖X‖ + ‖X‖ := add_le_add (hle a b) (hle b a)
        _ = 2 * ‖X‖ := by ring
    · calc ‖(X b a : ℂ) - (X a b : ℂ) * Complex.I‖
          ≤ ‖(X b a : ℂ)‖ + ‖(X a b : ℂ) * Complex.I‖ := norm_sub_le _ _
        _ = ‖X b a‖ + ‖X a b‖ := by simp [𝓋                ]
        _ ≤ ‖X‖ + ‖X‖ := add_le_add (hle b a) (hle a b)
        _ = 2 * ‖X‖ := by ring
  have hentry_le : ∀ i j : Fin n, ‖(A * toHerm X * Mfun X) i j‖ ≤ ε * ‖X‖ := by
    intro i j
    have hmul : (A * toHerm X * Mfun X) i j =
        ∑ c : Fin n, ∑ b : Fin n, A i b * toHerm X b c * Mfun X c j := by
      simp only [𝒹               , 𝓿             ]
    rw [hmul]
    calc ‖∑ c : Fin n, ∑ b : Fin n, A i b * toHerm X b c * Mfun X c j‖
        ≤ ∑ c : Fin n, ‖∑ b : Fin n, A i b * toHerm X b c * Mfun X c j‖ := norm_sum_le _ _
      _ ≤ ∑ c : Fin n, ∑ b : Fin n, ‖A i b * toHerm X b c * Mfun X c j‖ :=
            𝔉                 fun c _ => norm_sum_le _ _
      _ ≤ ∑ c : Fin n, ∑ b : Fin n, ‖A i b‖ * (2 * ‖X‖) * (ε / (C * ((n : ℝ) + 1))) := by
            refine 𝔉                 fun c _ => 𝔉                 fun b _ => ?_
            rw [norm_mul, norm_mul]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (htoHerm_le b c) (norm_nonneg _))
              (hMsmall c j) (norm_nonneg _) (by positivity)
      _ = (n : ℝ) * ((∑ b : Fin n, 2 * ‖A i b‖) * (ε / (C * ((n : ℝ) + 1))) * ‖X‖) := by
            simp only [𝖕               , 𝔵               , 𝒽               , nsmul_eq_mul]
            have hrearr : ∑ b : Fin n, ‖A i b‖ * (2 * ‖X‖) * (ε / (C * ((n : ℝ) + 1))) =
                (∑ b : Fin n, 2 * ‖A i b‖) * (ε / (C * ((n : ℝ) + 1))) * ‖X‖ := by
              rw [𝓿             , 𝓿             ]
              refine 𝒾                rfl fun b _ => by ring
            rw [hrearr]
      _ ≤ 1 * (ε * ‖X‖) := by
            have hrow_le : ∑ b : Fin n, 2 * ‖A i b‖ ≤ C := by
              have h1 : ∑ b : Fin n, 2 * ‖A i b‖ ≤ ∑ a : Fin n, ∑ b : Fin n, 2 * ‖A a b‖ :=
                𝓌                    (f := fun a : Fin n => ∑ b : Fin n, 2 * ‖A a b‖)
                  (fun a _ => 𝓦                 fun _ _ => by positivity) (𝓊               i)
              linarith
            have hrat : (n : ℝ) * ((∑ b : Fin n, 2 * ‖A i b‖) * (ε / (C * ((n : ℝ) + 1)))) ≤ ε := by
              have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
              have hprod : (n : ℝ) * (∑ b : Fin n, 2 * ‖A i b‖) ≤ C * ((n : ℝ) + 1) := by
                have hnn : 0 ≤ ∑ b : Fin n, 2 * ‖A i b‖ :=
                  𝓦                 fun _ _ => by positivity
                nlinarith
              calc (n : ℝ) * ((∑ b : Fin n, 2 * ‖A i b‖) * (ε / (C * ((n : ℝ) + 1))))
                  = ((n : ℝ) * (∑ b : Fin n, 2 * ‖A i b‖)) / (C * ((n : ℝ) + 1)) * ε := by ring
                _ ≤ 1 * ε := by
                      refine mul_le_mul_of_nonneg_right ?_ hε.le
                      exact (div_le_one (by positivity)).mpr hprod
                _ = ε := one_mul ε
            have hre : (n : ℝ) * ((∑ b : Fin n, 2 * ‖A i b‖) * (ε / (C * ((n : ℝ) + 1))) * ‖X‖) =
                ((n : ℝ) * ((∑ b : Fin n, 2 * ‖A i b‖) * (ε / (C * ((n : ℝ) + 1))))) * ‖X‖ := by ring
            rw [hre, one_mul]
            exact mul_le_mul_of_nonneg_right hrat (norm_nonneg X)
      _ = ε * ‖X‖ := one_mul _
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  simp only [fromHerm]
  split_ifs
  · exact (𝕴                      _).trans (hentry_le i j)
  · exact (𝕵                      _).trans (hentry_le j i)

/-- Exact Jacobian density identity: `|det D(T_V)_H| * hermDensity(T_V H) = hermDensity H`. -/
private lemma jac_mul_hermDensity {n : ℕ} (V : 𝒞                   (Fin n) ℂ)
    {H : HermCoord n} (_hH : H ∈ cayleyDom V) :
    |(conjHerm (cayleyJacMat V H)).toContinuousLinearMap.det| *
      hermDensity (cayleyTrans V H) = hermDensity H := by
  have hdet_eq : (conjHerm (cayleyJacMat V H)).toContinuousLinearMap.det =
      LinearMap.det (conjHerm (cayleyJacMat V H)) := rfl
  rw [hdet_eq, abs_det_conjHerm]
  unfold cayleyJacMat hermDensity
  have hHm := toHerm_isHermitian H
  have hKm := toHerm_isHermitian (cayleyTrans V H)
  have hVnorm : ‖V.1.det‖ = 1 := by
    have hVu := 𝓴                         V.2
    have hmul : V.1.det * star V.1.det = 1 := hVu.2
    have hsq : ‖V.1.det‖ ^ 2 = 1 := by
      have hre := congr_arg 𝓜          hmul
      rw [RCLike.star_def, 𝓙               , 𝒶                , 𝓂                        ,
        𝔍             ] at hre
      exact hre
    nlinarith [norm_nonneg V.1.det]
  have hnorm_A_sq : ‖((1 - Complex.I • toHerm (cayleyTrans V H)) * V.1 *
      (1 - Complex.I • toHerm H)⁻¹).det‖ ^ 2 =
      ((1 + (toHerm (cayleyTrans V H)) ^ 2).det).re *
      (((1 + (toHerm H) ^ 2).det).re)⁻¹ := by
    rw [𝓗             , 𝓗             , 𝓻                     , 𝓚                   ,
      norm_mul, norm_mul, hVnorm, mul_one, norm_inv, mul_pow, inv_pow,
      norm_det_one_sub_I_smul_sq hKm, norm_det_one_sub_I_smul_sq hHm]
  rw [pow_mul, hnorm_A_sq, mul_pow]
  have hKpos : ((1 + (toHerm (cayleyTrans V H)) ^ 2).det).re ≠ 0 :=
    ne_of_gt (det_one_add_sq_re_pos hKm)
  calc ((1 + toHerm (cayleyTrans V H) ^ 2).det.re ^ n *
        (((1 + toHerm H ^ 2).det.re)⁻¹) ^ n) *
        (((1 + toHerm (cayleyTrans V H) ^ 2).det.re)⁻¹) ^ n
      = (((1 + toHerm (cayleyTrans V H) ^ 2).det.re *
          ((1 + toHerm (cayleyTrans V H) ^ 2).det.re)⁻¹) ^ n) *
        (((1 + toHerm H ^ 2).det.re)⁻¹) ^ n := by rw [mul_pow]; ring
    _ = (((1 + toHerm H ^ 2).det.re)⁻¹) ^ n := by rw [mul_inv_cancel₀ hKpos, one_pow, one_mul]

/-- The unnormalized Cayley pushforward measure on `U(n)` is left-invariant! -/
private lemma cayleyRawMeasure_isMulLeftInvariant (n : ℕ) :
    Measure.IsMulLeftInvariant (cayleyRawMeasure n) := by
  constructor
  intro V
  ext s hs
  rw [Measure.map_apply (continuous_mul_left V).measurable hs]
  unfold cayleyRawMeasure
  have hc_meas : Measurable (cayley (n := n)) := (cayley_continuous n).measurable
  rw [Measure.map_apply hc_meas ((continuous_mul_left V).measurable hs),
    Measure.map_apply hc_meas hs,
    withDensity_apply _ (hc_meas ((continuous_mul_left V).measurable hs)),
    withDensity_apply _ (hc_meas hs)]
  have hrestrict_L :
      ∫⁻ H in cayley ⁻¹' ((V * ·) ⁻¹' s), 𝒢              (hermDensity H) ∂volume =
      ∫⁻ H in cayleyDom V,
        (s.indicator (fun _ => (1 : ENNReal)) (V * cayley H)) *
          𝒢              (hermDensity H) ∂volume := by
    rw [← lintegral_indicator (hc_meas ((continuous_const_mul V).measurable hs)),
      ← setLIntegral_univ]
    have huniv : (𝓫        : Set (HermCoord n)) =ᵐ[volume] cayleyDom V := by
      rw [ae_eq_set]
      exact ⟨by simpa [𝕌           , univ_inter] using cayleyDom_compl_volume V, by simp⟩
    rw [setLIntegral_congr huniv]
    refine setLIntegral_congr_fun (cayleyDom_isOpen V).measurableSet ?_
    intro H _
    by_cases hmem : V * cayley H ∈ s <;> simp [hmem]
  have hrestrict_R :
      ∫⁻ K in cayley ⁻¹' s, 𝒢              (hermDensity K) ∂volume =
      ∫⁻ K in cayleyDom V⁻¹,
        (s.indicator (fun _ => (1 : ENNReal)) (cayley K)) *
          𝒢              (hermDensity K) ∂volume := by
    rw [← lintegral_indicator (hc_meas hs), ← setLIntegral_univ]
    have huniv : (𝓫        : Set (HermCoord n)) =ᵐ[volume] cayleyDom V⁻¹ := by
      rw [ae_eq_set]
      exact ⟨by simpa [𝕌           , univ_inter] using cayleyDom_compl_volume V⁻¹, by simp⟩
    rw [setLIntegral_congr huniv]
    refine setLIntegral_congr_fun (cayleyDom_isOpen V⁻¹).measurableSet ?_
    intro K _
    by_cases hmem : cayley K ∈ s <;> simp [hmem]
  rw [hrestrict_L, hrestrict_R, ← cayleyTrans_image V]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (cayleyDom_isOpen V).measurableSet
    (fun H hH => (hasFDerivAt_cayleyTrans V hH).hasFDerivWithinAt) (cayleyTrans_injOn V)]
  refine setLIntegral_congr_fun (cayleyDom_isOpen V).measurableSet ?_
  intro H hH
  dsimp only
  rw [cayley_cayleyTrans V hH, mul_left_comm, ← 𝓈                  (abs_nonneg _),
    jac_mul_hermDensity V hH]

/-- `Matrix.unitaryGroup (Fin n) ℂ` is compact! -/
private lemma isCompact_unitaryGroup (n : ℕ) :
    IsCompact (𝒞                   (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  have hclosed : IsClosed (𝒞                   (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) := by
    have heq : (𝒞                   (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) =
        {U | U * Uᴴ = 1} := by
      ext U
      exact 𝒸                          
    rw [heq]
    have hconj : Continuous (fun U : Matrix (Fin n) (Fin n) ℂ => Uᴴ) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      exact continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    exact isClosed_eq (continuous_id.mul hconj) continuous_const
  have hbox : IsCompact
      (𝓫.pi        (fun _ : Fin n => 𝓫.pi        (fun _ : Fin n => Metric.closedBall (0 : ℂ) 1))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hbox.of_isClosed_subset hclosed ?_
  intro (U : Matrix (Fin n) (Fin n) ℂ) hU i _ j _
  rw [Metric.mem_closedBall, dist_zero_right]
  have hUU : (U * Uᴴ) i i = 1 := by
    have h1 := 𝒸.mp                           hU
    rw [𝓇                           ] at h1
    have := congr_fun (congr_fun h1 i) i
    simpa [𝓅               ] using this
  have hsum : ∑ k : Fin n, ‖U i k‖ ^ 2 = 1 := by
    have hre := congr_arg 𝓜          hUU
    simp only [𝒹               , conjTranspose_apply, RCLike.star_def,
      𝓙               , 𝓂                        , 𝔍             ] at hre
    rw [← 𝓬                 , 𝒶                ] at hre
    exact hre
  have hsq : ‖U i j‖ ^ 2 ≤ 1 := by
    calc ‖U i j‖ ^ 2 ≤ ∑ k : Fin n, ‖U i k‖ ^ 2 :=
          𝓌                    (fun k _ => sq_nonneg ‖U i k‖) (𝓊               j)
      _ = 1 := hsum
  nlinarith [norm_nonneg (U i j)]

private lemma compactSpace_unitaryGroup (n : ℕ) :
    CompactSpace (𝒞                   (Fin n) ℂ) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryGroup n)

/-- Total mass of `cayleyRawMeasure n` is strictly positive and finite (4-line compactness proof). -/
private lemma cayleyRawMeasure_univ_pos_and_lt_top (n : ℕ) :
    0 < cayleyRawMeasure n 𝓫        ∧ cayleyRawMeasure n 𝓫        < ⊤ := by
  have : CompactSpace (𝒞                   (Fin n) ℂ) := compactSpace_unitaryGroup n
  have : Measure.IsMulLeftInvariant (cayleyRawMeasure n) := cayleyRawMeasure_isMulLeftInvariant n
  let W : Set (𝒞                   (Fin n) ℂ) := {U | (U.1 + 1).det ≠ 0}
  have hW_open : IsOpen W :=
    isOpen_ne.preimage (continuous_matrix_det.comp (continuous_subtype_val.add continuous_const))
  let invMap : 𝒞                   (Fin n) ℂ → HermCoord n :=
    fun U => fromHerm (cayleyInvMat U.1)
  have hinv_cont : ContinuousOn invMap W := by
    unfold invMap cayleyInvMat
    refine (fromHerm_continuous n).comp_continuousOn ?_
    refine ContinuousOn.const_smul ?_ (-Complex.I)
    refine (continuous_subtype_val.sub continuous_const).continuousOn.mul ?_
    refine continuousOn_matrix_inv.comp (continuous_subtype_val.add continuous_const).continuousOn ?_
    intro U hU; exact hU
  let W₀ : Set (𝒞                   (Fin n) ℂ) := W ∩ invMap ⁻¹' Metric.ball 0 1
  have hW₀_open : IsOpen W₀ := hinv_cont.isOpen_inter_preimage hW_open Metric.isOpen_ball
  have h1_mem : (1 : 𝒞                   (Fin n) ℂ) ∈ W₀ := by
    refine ⟨?_, ?_⟩
    · change ((1 : Matrix (Fin n) (Fin n) ℂ) + 1).det ≠ 0
      have h2 : (1 : Matrix (Fin n) (Fin n) ℂ) + 1 = (2 : ℂ) • 1 := by
        ext i j; simp [two_mul]
      rw [h2, 𝓑              , 𝓮             , mul_one, 𝒽               ]
      exact pow_ne_zero n two_ne_zero
    · change fromHerm (cayleyInvMat (1 : Matrix (Fin n) (Fin n) ℂ)) ∈ Metric.ball 0 1
      have hci : cayleyInvMat (1 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
        simp [cayleyInvMat]
      have hf0 : fromHerm (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
        ext i j; simp [fromHerm]
      rw [hci, hf0]
      exact Metric.mem_ball_self zero_lt_one
  have hpre_W₀ : cayley ⁻¹' W₀ = Metric.ball (0 : HermCoord n) 1 := by
    ext H
    simp only [mem_preimage, W₀, W, mem_inter_iff, mem_ofPred_eq, invMap]
    have hH_det : ((cayley H).1 + 1).det ≠ 0 := by
      change (cayleyMat (toHerm H) + 1).det ≠ 0
      rw [cayleyMat_add_one (toHerm_isHermitian H), 𝓑              , 𝒽               ]
      refine mul_ne_zero (pow_ne_zero n two_ne_zero) ?_
      rw [𝓻                     , 𝓚                   ]
      exact inv_ne_zero (det_one_sub_I_smul_ne_zero (toHerm_isHermitian H))
    have hinv_H : fromHerm (cayleyInvMat (cayley H).1) = H := by
      change fromHerm (cayleyInvMat (cayleyMat (toHerm H))) = H
      rw [cayleyInvMat_cayleyMat (toHerm_isHermitian H), fromHerm_toHerm]
    simp [hH_det, hinv_H]
  have hW₀_meas : cayleyRawMeasure n W₀ =
      ∫⁻ H in Metric.ball (0 : HermCoord n) 1, 𝒢              (hermDensity H) ∂volume := by
    unfold cayleyRawMeasure
    rw [Measure.map_apply (cayley_continuous n).measurable hW₀_open.measurableSet,
      withDensity_apply _ ((cayley_continuous n).measurable hW₀_open.measurableSet), hpre_W₀]
  have hW₀_lt_top : cayleyRawMeasure n W₀ < ⊤ := by
    rw [hW₀_meas]
    calc ∫⁻ H in Metric.ball (0 : HermCoord n) 1, 𝒢              (hermDensity H) ∂volume
        ≤ ∫⁻ _ in Metric.ball (0 : HermCoord n) 1, (1 : ENNReal) ∂volume := by
            refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun H _ => ?_
            rw [← 𝔩                 ]
            exact 𝓶                        (hermDensity_le_one H)
      _ = volume (Metric.ball (0 : HermCoord n) 1) := by simp
      _ < ⊤ := measure_ball_lt_top
  have hW₀_pos : 0 < cayleyRawMeasure n W₀ := by
    rw [hW₀_meas]
    have hmeas_d : Measurable (fun H : HermCoord n => 𝒢              (hermDensity H)) :=
      𝓲.comp                         (hermDensity_continuous n).measurable
    rw [setLIntegral_pos_iff hmeas_d]
    have hball_pos : 0 < volume (Metric.ball (0 : HermCoord n) 1) :=
      Metric.measure_ball_pos volume 0 zero_lt_one
    have hsub : Metric.ball (0 : HermCoord n) 1 ⊆
        (𝔈                fun H : HermCoord n => 𝒢              (hermDensity H)) ∩ Metric.ball 0 1 := by
      intro H hH
      exact ⟨(𝔃.mpr                  (hermDensity_pos H)).ne', hH⟩
    exact hball_pos.trans_le (measure_mono hsub)
  constructor
  · exact hW₀_pos.trans_le (measure_mono (subset_univ W₀))
  · have hcov : (𝓫        : Set (𝒞                   (Fin n) ℂ)) ⊆
        ⋃ V : 𝒞                   (Fin n) ℂ, (V⁻¹ * ·) ⁻¹' W₀ := by
      intro U _
      simp only [mem_iUnion, mem_preimage]
      exact ⟨U, by simpa using h1_mem⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
      (fun V : 𝒞                   (Fin n) ℂ => (V⁻¹ * ·) ⁻¹' W₀)
      (fun V => hW₀_open.preimage (continuous_const_mul V⁻¹)) hcov
    calc cayleyRawMeasure n 𝓫       
        ≤ cayleyRawMeasure n (⋃ V ∈ t, (V⁻¹ * ·) ⁻¹' W₀) := measure_mono ht
      _ ≤ ∑ V ∈ t, cayleyRawMeasure n ((V⁻¹ * ·) ⁻¹' W₀) := measure_biUnion_finset_le _ _
      _ = ∑ _ ∈ t, cayleyRawMeasure n W₀ := by
            refine 𝒾                rfl fun V _ => ?_
            exact measure_preimage_mul (cayleyRawMeasure n) V⁻¹ W₀
      _ < ⊤ := 𝕤.mpr                  fun _ _ => hW₀_lt_top

/-- Normalized Haar probability measure on `U(n)` via the Cayley chart. -/
noncomputable def cayleyHaar (n : ℕ) : Measure (𝒞                   (Fin n) ℂ) :=
  (cayleyRawMeasure n 𝓫       )⁻¹ • cayleyRawMeasure n

private lemma cayleyHaar_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure (cayleyHaar n) := by
  constructor
  have ⟨hpos, hlt⟩ := cayleyRawMeasure_univ_pos_and_lt_top n
  simp only [cayleyHaar, Measure.smul_apply, smul_eq_mul]
  exact 𝓹                      hpos.ne' hlt.ne

private lemma cayleyHaar_isMulLeftInvariant (n : ℕ) :
    Measure.IsMulLeftInvariant (cayleyHaar n) := by
  have : Measure.IsMulLeftInvariant (cayleyRawMeasure n) := cayleyRawMeasure_isMulLeftInvariant n
  constructor
  intro V
  unfold cayleyHaar
  rw [Measure.map_smul, Measure.IsMulLeftInvariant.map_mul_left_eq_self]

/-- Single-factor Möbius pushforward Jacobian lower bound on `U(n)`. -/
private lemma lintegral_mobius_ge_single {n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {g : 𝒞                   (Fin n) ℂ → ENNReal} (hg : Measurable g) :
    𝒢              (((1 - r) / (1 + r)) ^ (n ^ 2)) * ∫⁻ V, g V ∂(cayleyHaar n) ≤
      ∫⁻ U, g (mobiusUnitary r hr0 hr1 U) ∂(cayleyHaar n) := by
  set lam : ℝ := (1 - r) / (1 + r)
  have hlam_pos : 0 < lam := div_pos (by linarith) (by linarith)
  have hlam_le : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  have hc_meas : Measurable (cayley (n := n)) := (cayley_continuous n).measurable
  have hm_meas : Measurable (mobiusUnitary (n := n) r hr0 hr1) :=
    (mobiusUnitary_continuous r hr0 hr1).measurable
  have hd_meas : Measurable (fun H : HermCoord n => 𝒢              (hermDensity H)) :=
    𝓲.comp                         (hermDensity_continuous n).measurable
  unfold cayleyHaar cayleyRawMeasure
  simp only [lintegral_smul_measure, smul_eq_mul]
  rw [mul_left_comm]
  gcongr
  change 𝒢              (lam ^ (n ^ 2)) *
      ∫⁻ V, g V ∂Measure.map cayley (volume.withDensity fun H => 𝒢              (hermDensity H)) ≤
      ∫⁻ U, (g ∘ mobiusUnitary r hr0 hr1) U
        ∂Measure.map cayley (volume.withDensity fun H => 𝒢              (hermDensity H))
  rw [lintegral_map (hg.comp hm_meas) hc_meas, lintegral_map hg hc_meas]
  have hL : ∫⁻ H : HermCoord n, g (cayley H) ∂volume.withDensity (fun H => 𝒢              (hermDensity H)) =
      ∫⁻ H : HermCoord n, 𝒢              (hermDensity H) * g (cayley H) ∂volume :=
    lintegral_withDensity_eq_lintegral_mul volume hd_meas (hg.comp hc_meas)
  have hR : ∫⁻ H : HermCoord n, (g ∘ mobiusUnitary r hr0 hr1) (cayley H)
        ∂volume.withDensity (fun H => 𝒢              (hermDensity H)) =
      ∫⁻ H : HermCoord n, 𝒢              (hermDensity H) * g (mobiusUnitary r hr0 hr1 (cayley H)) ∂volume :=
    lintegral_withDensity_eq_lintegral_mul volume hd_meas ((hg.comp hm_meas).comp hc_meas)
  rw [hL, hR]
  simp only [mobius_cayley]
  have hfinrank : Module.finrank ℝ (HermCoord n) = n ^ 2 := by
    change Module.finrank ℝ (Fin n → Fin n → ℝ) = n ^ 2
    simp [Module.finrank_pi_fintype, sq]
  have hmap : Measure.map (lam • ·) (volume : Measure (HermCoord n)) =
      𝒢              (|(lam ^ (n ^ 2))⁻¹|) • volume := by
    rw [Measure.map_addHaar_smul volume hlam_ne, hfinrank]
  have hchange :
      ∫⁻ H : HermCoord n, 𝒢              (hermDensity H) * g (cayley (lam • H)) ∂volume =
      𝒢              (lam⁻¹ ^ (n ^ 2)) *
        ∫⁻ K : HermCoord n, 𝒢              (hermDensity (lam⁻¹ • K)) * g (cayley K) ∂volume := by
    have hfun_meas : Measurable (fun K : HermCoord n =>
        𝒢              (hermDensity (lam⁻¹ • K)) * g (cayley K)) :=
      (hd_meas.comp (measurable_const_smul lam⁻¹)).mul (hg.comp hc_meas)
    have h1 := lintegral_map (μ := (volume : Measure (HermCoord n))) hfun_meas
      (measurable_const_smul lam)
    rw [hmap, lintegral_smul_measure, smul_eq_mul] at h1
    have hinv_cancel : ∀ H : HermCoord n, lam⁻¹ • (lam • H) = H := fun H => by
      rw [smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
    simp_rw [hinv_cancel] at h1
    rw [← h1, abs_of_pos (inv_pos.mpr (pow_pos hlam_pos _)), inv_pow]
  have hm1 : Measurable (fun H : HermCoord n => 𝒢              (hermDensity H) * g (cayley H)) :=
    hd_meas.mul (hg.comp hc_meas)
  have hm2 : Measurable (fun K : HermCoord n =>
      𝒢              (hermDensity (lam⁻¹ • K)) * g (cayley K)) :=
    (hd_meas.comp (measurable_const_smul lam⁻¹)).mul (hg.comp hc_meas)
  rw [hchange, ← lintegral_const_mul _ hm1, ← lintegral_const_mul _ hm2]
  refine lintegral_mono fun K => ?_
  rw [← mul_assoc, ← mul_assoc, ← 𝓈                  (by positivity),
    ← 𝓈                  (by positivity)]
  have hreal : ((1 - r) / (1 + r)) ^ (n ^ 2) * hermDensity K ≤
      lam⁻¹ ^ (n ^ 2) * hermDensity (lam⁻¹ • K) := by
    unfold hermDensity
    rw [toHerm_smul]
    have hK := toHerm_isHermitian K
    have hle := det_one_add_smul_sq_le hK hlam_pos hlam_le
    have hpos1 : 0 < ((1 + (lam⁻¹ • toHerm K) ^ 2).det).re :=
      det_one_add_sq_re_pos (by
        rw [𝓉                 , conjTranspose_smul, hK.eq]; simp)
    have hinv_ge : (lam⁻¹ ^ (2 * n) * ((1 + (toHerm K) ^ 2).det).re)⁻¹ ≤
        (((1 + (lam⁻¹ • toHerm K) ^ 2).det).re)⁻¹ :=
      inv_anti₀ hpos1 hle
    have hpow_ge : (lam⁻¹ ^ (2 * n) * ((1 + (toHerm K) ^ 2).det).re)⁻¹ ^ n ≤
        (((1 + (lam⁻¹ • toHerm K) ^ 2).det).re)⁻¹ ^ n :=
      pow_le_pow_left₀ (by have := det_one_add_sq_re_pos hK; positivity) hinv_ge n
    have hlhs_eq : lam ^ (n ^ 2) * (((1 + (toHerm K) ^ 2).det).re)⁻¹ ^ n =
        lam⁻¹ ^ (n ^ 2) * (lam⁻¹ ^ (2 * n) * ((1 + (toHerm K) ^ 2).det).re)⁻¹ ^ n := by
      have hlam_inv_pow : (lam⁻¹ ^ (2 * n))⁻¹ = lam ^ (2 * n) := by
        rw [inv_pow, inv_inv]
      rw [mul_inv, mul_pow, hlam_inv_pow, ← pow_mul, ← mul_assoc]
      congr 1
      have h2n : 2 * n * n = n ^ 2 + n ^ 2 := by ring
      rw [h2n, pow_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hlam_ne, one_pow, one_mul]
    change lam ^ (n ^ 2) * (((1 + (toHerm K) ^ 2).det).re)⁻¹ ^ n ≤ _
    rw [hlhs_eq]
    exact mul_le_mul_of_nonneg_left hpow_ge (by positivity)
  gcongr

/-- Generic `k`-fold product pushforward lower bound (avoids `MeasurableSpace.pi` vs `borel` clash). -/
private lemma lintegral_pi_push_ge {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν]
    (φ : α → α) (hφ : Measurable φ) (c : ENNReal)
    (hstep : ∀ g : α → ENNReal, Measurable g → c * ∫⁻ x, g x ∂ν ≤ ∫⁻ x, g (φ x) ∂ν) :
    ∀ {k : ℕ} {g : (Fin k → α) → ENNReal}, Measurable g →
      c ^ k * ∫⁻ v, g v ∂(Measure.pi (fun _ : Fin k => ν)) ≤
        ∫⁻ u, g (fun j => φ (u j)) ∂(Measure.pi (fun _ : Fin k => ν))
  | 0, g, _ => by
      simp only [pow_zero, one_mul]
      refine le_of_eq (lintegral_congr fun u => ?_)
      congr 1
      ext j
      exact Fin.elim0 j
  | k + 1, g, hg => by
      set μk := Measure.pi (fun _ : Fin k => ν)
      set μk1 := Measure.pi (fun _ : Fin (k + 1) => ν)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => α) 0
      have hmp : MeasurePreserving e μk1 (ν.prod μk) :=
        MeasureTheory.measurePreserving_piFinSuccAbove (fun _ => ν) 0
      have he_symm : ∀ (u : α) (v : Fin k → α),
          e.symm (u, v) = Fin.cons (α := fun _ => α) u v := fun u v => by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNth]
        · intro j
          simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNth]
      have hlhs : ∫⁻ v, g v ∂μk1 =
          ∫⁻ u, (∫⁻ v, g (Fin.cons (α := fun _ => α) u v) ∂μk) ∂ν := by
        rw [← hmp.symm.lintegral_comp hg, lintegral_prod]
        · refine lintegral_congr fun u => lintegral_congr fun v => ?_
          rw [he_symm]
        · exact (hg.comp e.symm.measurable).aemeasurable
      have hφ_pi : Measurable (fun u : Fin (k + 1) → α => fun j => φ (u j)) :=
        measurable_pi_lambda _ fun j => hφ.comp (measurable_pi_apply j)
      have hrhs : ∫⁻ u, g (fun j => φ (u j)) ∂μk1 =
          ∫⁻ u, (∫⁻ v, g (Fin.cons (α := fun _ => α) (φ u) (fun j => φ (v j))) ∂μk) ∂ν := by
        change ∫⁻ u, (g ∘ fun u j => φ (u j)) u ∂μk1 = _
        rw [← hmp.symm.lintegral_comp (hg.comp hφ_pi), lintegral_prod]
        · refine lintegral_congr fun u => lintegral_congr fun v => ?_
          change g (fun j => φ (e.symm (u, v) j)) = _
          rw [he_symm]
          congr 1
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        · exact ((hg.comp hφ_pi).comp e.symm.measurable).aemeasurable
      rw [hlhs, hrhs, pow_succ', mul_assoc]
      let inner : α → ENNReal := fun u => ∫⁻ v, g (Fin.cons (α := fun _ => α) u v) ∂μk
      have hinner_meas : Measurable inner := by
        have hcons_meas : Measurable (fun p : α × (Fin k → α) =>
            g (Fin.cons (α := fun _ => α) p.1 p.2)) := by
          have : (fun p : α × (Fin k → α) => g (Fin.cons (α := fun _ => α) p.1 p.2)) =
              g ∘ e.symm := by
            ext p; simp [he_symm]
          rw [this]
          exact hg.comp e.symm.measurable
        exact hcons_meas.lintegral_prod_right'
      rw [mul_left_comm]
      calc c ^ k * (c * ∫⁻ u, inner u ∂ν)
          ≤ c ^ k * ∫⁻ u, inner (φ u) ∂ν := by
            gcongr
            exact hstep inner hinner_meas
        _ = ∫⁻ u, c ^ k * inner (φ u) ∂ν :=
            (lintegral_const_mul _ (hinner_meas.comp hφ)).symm
        _ ≤ ∫⁻ u, (∫⁻ v, g (Fin.cons (α := fun _ => α) (φ u) (fun j => φ (v j))) ∂μk) ∂ν := by
            refine lintegral_mono fun u => ?_
            have hgu : Measurable (fun v : Fin k → α =>
                g (Fin.cons (α := fun _ => α) (φ u) v)) := by
              have hcons : Measurable (fun v : Fin k → α =>
                  Fin.cons (α := fun _ => α) (φ u) v) := by
                have : (fun v => Fin.cons (α := fun _ => α) (φ u) v) =
                    e.symm ∘ Prod.mk (φ u) := by
                  ext v i; simp [he_symm]
                rw [this]
                exact e.symm.measurable.comp measurable_prodMk_left
              exact hg.comp hcons
            exact lintegral_pi_push_ge ν φ hφ c hstep hgu

/-- Transport a `lintegral` pushforward lower bound between equal `MeasurableSpace` instances. -/
private lemma lintegral_push_cast {α : Type*} {m₁ m₂ : MeasurableSpace α}
    (hm : m₁ = m₂) (f : α → α) (c : ENNReal)
    (μ₁ : @Measure α m₁) (μ₂ : @Measure α m₂)
    (hμ : ∀ s, @MeasurableSet α m₂ s → μ₂ s = μ₁ s)
    (hbound : ∀ g : α → ENNReal, @Measurable _ _ m₁ _ g → c * ∫⁻ x, g x ∂μ₁ ≤ ∫⁻ x, g (f x) ∂μ₁)
    {g : α → ENNReal} (hg : @Measurable _ _ m₂ _ g) :
    c * ∫⁻ x, g x ∂μ₂ ≤ ∫⁻ x, g (f x) ∂μ₂ := by
  subst hm
  have heq : μ₂ = μ₁ := Measure.ext hμ
  rw [heq]
  exact hbound g hg

/-- Transport `IsProbabilityMeasure` and `IsMulLeftInvariant` between equal `MeasurableSpace`s. -/
private lemma eq_of_equal_measurableSpace_haar {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {m₁ m₂ : MeasurableSpace G} (hm : m₁ = m₂)
    [hm₂ : @BorelSpace G _ m₂]
    (μ₁ : @Measure G m₁) [@IsProbabilityMeasure G m₁ μ₁] [@Measure.IsMulLeftInvariant G m₁ _ μ₁]
    (μ₂ : @Measure G m₂) [@IsProbabilityMeasure G m₂ μ₂] [@Measure.IsMulLeftInvariant G m₂ _ μ₂] :
    ∀ s, @MeasurableSet G m₂ s → μ₂ s = μ₁ s := by
  subst hm
  let K₀ : TopologicalSpace.PositiveCompacts G := ⊤
  have h1 := Measure.haarMeasure_unique μ₁ K₀
  have h2 := Measure.haarMeasure_unique μ₂ K₀
  have hK : (K₀ : Set G) = 𝓫        := TopologicalSpace.PositiveCompacts.coe_top
  rw [hK, measure_univ, one_smul] at h1 h2
  intro s _
  rw [h2, ← h1]

/-- Bridge: Möbius Jacobian lower bound for any left-invariant probability measure on `UnitaryTuple k n`. -/
private lemma lintegral_mobius_ge_haar {k n : ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (μ : Measure (OMA.S_mo_414937.UnitaryTuple k n))
    [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    {g : OMA.S_mo_414937.UnitaryTuple k n → ENNReal} (hg : Measurable g) :
    𝒢              (((1 - r) / (1 + r)) ^ (k * n ^ 2)) * ∫⁻ V, g V ∂μ ≤
      ∫⁻ U, g (fun j => mobiusUnitary r hr0 hr1 (U j)) ∂μ := by
  have : CompactSpace (𝒞                   (Fin n) ℂ) := compactSpace_unitaryGroup n
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  have : SecondCountableTopology (𝒞                   (Fin n) ℂ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : BorelSpace (OMA.S_mo_414937.UnitaryTuple k n) := ⟨rfl⟩
  have hpi_eq : (@MeasurableSpace.pi (Fin k) (fun _ => 𝒞                   (Fin n) ℂ)
      (fun _ => borel _)) = borel (OMA.S_mo_414937.UnitaryTuple k n) :=
    (Pi.borelSpace (X := fun _ : Fin k => 𝒞                   (Fin n) ℂ)).measurable_eq
  have : IsProbabilityMeasure (cayleyHaar n) := cayleyHaar_isProbabilityMeasure n
  have : ∀ _ : Fin k, IsProbabilityMeasure (cayleyHaar n) := fun _ =>
    cayleyHaar_isProbabilityMeasure n
  have : ∀ _ : Fin k, Measure.IsMulLeftInvariant (cayleyHaar n) := fun _ =>
    cayleyHaar_isMulLeftInvariant n
  let μpi : @Measure (OMA.S_mo_414937.UnitaryTuple k n)
      (@MeasurableSpace.pi (Fin k) (fun _ => 𝒞                   (Fin n) ℂ) (fun _ => borel _)) :=
    @Measure.pi (Fin k) (fun _ => 𝒞                   (Fin n) ℂ) _ (fun _ => borel _)
      (fun _ => cayleyHaar n)
  have hμ_eq : ∀ s, @MeasurableSet _ (borel _) s → μ s = μpi s :=
    eq_of_equal_measurableSpace_haar hpi_eq μpi μ
  have hlam_nn : 0 ≤ (1 - r) / (1 + r) := div_nonneg (by linarith) (by linarith)
  have hpow : 𝒢              (((1 - r) / (1 + r)) ^ (k * n ^ 2)) =
      (𝒢              (((1 - r) / (1 + r)) ^ (n ^ 2))) ^ k := by
    rw [← 𝕧                  (pow_nonneg hlam_nn _), ← pow_mul, mul_comm]
  rw [hpow]
  exact lintegral_push_cast hpi_eq
    (fun U j => mobiusUnitary r hr0 hr1 (U j))
    ((𝒢              (((1 - r) / (1 + r)) ^ (n ^ 2))) ^ k)
    μpi μ hμ_eq
    (fun g' hg' => lintegral_pi_push_ge (cayleyHaar n)
      (mobiusUnitary r hr0 hr1) (mobiusUnitary_continuous r hr0 hr1).measurable
      (𝒢              (((1 - r) / (1 + r)) ^ (n ^ 2)))
      (fun g0 hg0 => lintegral_mobius_ge_single hr0 hr1 hg0) hg')
    hg

end CayleyHaar

/-! ### Section 4: Schur-complement linearization, holomorphicity, and 1D Jensen -/

section LinearizationAndJensen

noncomputable local instance instDecidableEqWord (k : ℕ) :
    DecidableEq (OMA.S_mo_414937.Word k) := Classical.decEq _

/-- Evaluate a list of signed generators on an arbitrary tuple of `n × n` matrices. -/
noncomputable def listWordEval {k n : ℕ} :
    List (Fin k × Bool) → (Fin k → Matrix (Fin n) (Fin n) ℂ) → Matrix (Fin n) (Fin n) ℂ
  | [], _ => 1
  | (j, false) :: l, X => X j * listWordEval l X
  | (j, true) :: l, X => (X j)⁻¹ * listWordEval l X

/-- Evaluate a noncommutative polynomial on an arbitrary tuple of `n × n` matrices. -/
noncomputable def listPolyEval {k n : ℕ} (c : OMA.S_mo_414937.Polynomial k)
    (X : Fin k → Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  c.coeff.sum fun w r => (r : ℂ) • listWordEval (FreeMonoid.toList w) X

private lemma unitary_inv_val_eq_inv {n : ℕ} (U : 𝒞                   (Fin n) ℂ) :
    (U⁻¹ : 𝒞                   (Fin n) ℂ).1 = (U.1)⁻¹ := by
  have hmul : U.1 * (U⁻¹ : 𝒞                   (Fin n) ℂ).1 = 1 := by
    have h1 : (U * U⁻¹).1 = (1 : 𝒞                   (Fin n) ℂ).1 := by rw [mul_inv_cancel]
    exact h1
  exact (𝓁                       hmul).symm

private lemma listWordEval_unitary {k n : ℕ} (w : OMA.S_mo_414937.Word k)
    (A : OMA.S_mo_414937.UnitaryTuple k n) :
    listWordEval (FreeMonoid.toList w) (fun j => (A j).1) = OMA.S_mo_414937.wordEval w A := by
  suffices ∀ l : List (Fin k × Bool),
      listWordEval l (fun j => (A j).1) = OMA.S_mo_414937.wordEval (FreeMonoid.ofList l) A by
    simpa using this (FreeMonoid.toList w)
  intro l
  induction l with
  | nil =>
      change (1 : Matrix (Fin n) (Fin n) ℂ) =
        (FreeMonoid.lift (fun t : Fin k × Bool => if t.2 then (A t.1)⁻¹ else A t.1) 1).val
      simp
  | cons t l ih =>
      rcases t with ⟨j, b⟩
      have hcons : FreeMonoid.ofList ((j, b) :: l) =
          FreeMonoid.of (j, b) * FreeMonoid.ofList l := rfl
      cases b
      · change (A j).1 * listWordEval l (fun j => (A j).1) = _
        rw [ih, OMA.S_mo_414937.wordEval, OMA.S_mo_414937.wordEval, hcons, map_mul,
          FreeMonoid.lift_eval_of]
        rfl
      · change (A j).1⁻¹ * listWordEval l (fun j => (A j).1) = _
        rw [ih, OMA.S_mo_414937.wordEval, OMA.S_mo_414937.wordEval, hcons, map_mul,
          FreeMonoid.lift_eval_of, ← unitary_inv_val_eq_inv (A j)]
        rfl

private lemma listPolyEval_unitary {k n : ℕ} (c : OMA.S_mo_414937.Polynomial k)
    (A : OMA.S_mo_414937.UnitaryTuple k n) :
    listPolyEval c (fun j => (A j).1) = OMA.S_mo_414937.polyEval c A := by
  unfold listPolyEval OMA.S_mo_414937.polyEval
  refine 𝒾                rfl fun w _ => ?_
  dsimp only
  rw [listWordEval_unitary]

/-- Number of non-inverted letters (`false`) in a word list. -/
private def posCount {k : ℕ} : List (Fin k × Bool) → ℕ
  | [] => 0
  | (_, false) :: l => posCount l + 1
  | (_, true) :: l => posCount l

/-- Number of inverted letters (`true`) in a word list. -/
private def negCount {k : ℕ} : List (Fin k × Bool) → ℕ
  | [] => 0
  | (_, false) :: l => negCount l
  | (_, true) :: l => negCount l + 1

private lemma posCount_le_length {k : ℕ} : ∀ l : List (Fin k × Bool), posCount l ≤ l.length
  | [] => le_rfl
  | (_, false) :: l => Nat.succ_le_succ (posCount_le_length l)
  | (_, true) :: l => (posCount_le_length l).trans (Nat.le_succ _)

private lemma listWordEval_scalar {k n : ℕ} (r : ℂ) (hr : r ≠ 0) :
    ∀ l : List (Fin k × Bool),
      listWordEval l (fun _ => r • (1 : Matrix (Fin n) (Fin n) ℂ)) =
        (r ^ posCount l * (r⁻¹) ^ negCount l) • (1 : Matrix (Fin n) (Fin n) ℂ)
  | [] => by simp [listWordEval, posCount, negCount]
  | (j, false) :: l => by
      simp only [listWordEval, posCount, negCount]
      rw [listWordEval_scalar r hr l, 𝒩              , 𝒯              , 𝒪             ,
        smul_smul, pow_succ', mul_assoc]
  | (j, true) :: l => by
      simp only [listWordEval, posCount, negCount]
      have hinv : (r • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ = r⁻¹ • 1 := by
        apply 𝓁                      
        rw [𝒩              , 𝒯              , 𝒪             , smul_smul, mul_inv_cancel₀ hr, one_smul]
      rw [hinv, listWordEval_scalar r hr l, 𝒩              , 𝒯              , 𝒪             ,
        smul_smul, pow_succ', mul_left_comm]

/-- Internal block index type for Schur-complement linearization of `c`. -/
abbrev LinIdx {k : ℕ} (c : OMA.S_mo_414937.Polynomial k) :=
  Σ w : c.coeff.support, Fin (FreeMonoid.toList w.1).length

private noncomputable def linA {k n : ℕ} (c : OMA.S_mo_414937.Polynomial k) :
    Matrix (Fin n) (Fin n) ℂ :=
  (c.coeff 1 : ℂ) • 1

private noncomputable def linB {k n : ℕ} (c : OMA.S_mo_414937.Polynomial k) :
    Matrix (Fin n) (LinIdx c × Fin n) ℂ :=
  fun a p =>
    if p.1.2.1 = 0 then (c.coeff p.1.1.1 : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) a p.2 else 0

private noncomputable def linC {k n : ℕ} (c : OMA.S_mo_414937.Polynomial k)
    (X : Fin k → Matrix (Fin n) (Fin n) ℂ) : Matrix (LinIdx c × Fin n) (Fin n) ℂ :=
  fun p b =>
    let l := FreeMonoid.toList p.1.1.1
    if p.1.2.1 + 1 = l.length then
      let t := l[p.1.2]
      if t.2 then (1 : Matrix (Fin n) (Fin n) ℂ) p.2 b else X t.1 p.2 b
    else 0

private noncomputable def linD {k n : ℕ} (c : OMA.S_mo_414937.Polynomial k)
    (X : Fin k → Matrix (Fin n) (Fin n) ℂ) : Matrix (LinIdx c × Fin n) (LinIdx c × Fin n) ℂ :=
  fun p q =>
    if p.1.1 = q.1.1 then
      let l := FreeMonoid.toList p.1.1.1
      let t := l[p.1.2]
      if p.1.2.1 = q.1.2.1 then
        if t.2 then -(X t.1 p.2 q.2) else -((1 : Matrix (Fin n) (Fin n) ℂ) p.2 q.2)
      else if p.1.2.1 + 1 = q.1.2.1 then
        if t.2 then (1 : Matrix (Fin n) (Fin n) ℂ) p.2 q.2 else X t.1 p.2 q.2
      else 0
    else 0

/-- Affine-linear block matrix realizing `polyEval c X` as its Schur complement. -/
private noncomputable def linMat {k n : ℕ} (c : OMA.S_mo_414937.Polynomial k)
    (X : Fin k → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n ⊕ (LinIdx c × Fin n)) (Fin n ⊕ (LinIdx c × Fin n)) ℂ :=
  𝖊                 (linA c) (linB c) (linC c X) (linD c X)

/-- Explicit solution block `S_mat` satisfying `linD c X * linSol c X = -linC c X`. -/
private noncomputable def linSol {k n : ℕ} (c : OMA.S_mo_414937.Polynomial k)
    (X : Fin k → Matrix (Fin n) (Fin n) ℂ) : Matrix (LinIdx c × Fin n) (Fin n) ℂ :=
  fun p b => listWordEval ((FreeMonoid.toList p.1.1.1).drop p.1.2.1) X p.2 b

/-- Determinant of the block upper-triangular internal matrix `linD c X`. -/
private lemma det_linD {k n : ℕ} (c : OMA.S_mo_414937.Polynomial k)
    (X : Fin k → Matrix (Fin n) (Fin n) ℂ) :
    (linD c X).det =
      ∏ u : LinIdx c,
        ((-1 : ℂ) ^ n *
          (if ((FreeMonoid.toList u.1.1)[u.2]).2 then
            (X ((FreeMonoid.toList u.1.1)[u.2]).1).det
          else 1)) := by
  by_cases hn : n = 0
  · subst hn
    haveI : IsEmpty (LinIdx c × Fin 0) := inferInstance
    rw [𝔬                 ]
    symm
    refine 𝔮                  fun u _ => ?_
    have hdet : ∀ M : Matrix (Fin 0) (Fin 0) ℂ, M.det = 1 := fun M => 𝔬                 
    split_ifs <;> simp [hdet]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    let idxEq : c.coeff.support ≃ Fin (𝓣            c.coeff.support) :=
      𝕣                c.coeff.support
    let Lmax : ℕ := c.coeff.support.sup (fun w => (FreeMonoid.toList w).length) + 1
    let key : LinIdx c → ℕ := fun u => (idxEq u.1).1 * Lmax + u.2.1
    have hlt_Lmax : ∀ u : LinIdx c, u.2.1 < Lmax := fun u => by
      have hle : (FreeMonoid.toList u.1.1).length ≤
          c.coeff.support.sup (fun w => (FreeMonoid.toList w).length) :=
        Ă             u.1.2
      exact Nat.lt_succ_of_lt (lt_of_lt_of_le u.2.2 hle)
    have hkey_inj : 𝔤                  key := by
      intro u v heq
      have hLpos : 0 < Lmax := 𝕍            _
      have hu := hlt_Lmax u
      have hv := hlt_Lmax v
      have hdiv : (idxEq u.1).1 = (idxEq v.1).1 := by
        have h1 : key u / Lmax = (idxEq u.1).1 := by
          dsimp only [key]
          rw [mul_comm _ Lmax, 𝕂               hLpos, 𝕀                hu, add_zero]
        have h2 : key v / Lmax = (idxEq v.1).1 := by
          dsimp only [key]
          rw [mul_comm _ Lmax, 𝕂               hLpos, 𝕀                hv, add_zero]
        rw [← h1, ← h2, heq]
      have hw : u.1 = v.1 := idxEq.injective (Fin.ext hdiv)
      have hmod : u.2.1 = v.2.1 := by
        dsimp only [key] at heq
        rw [hdiv] at heq
        exact Nat.add_left_cancel heq
      rcases u with ⟨w₁, i₁⟩
      rcases v with ⟨w₂, i₂⟩
      dsimp only at hw hmod
      subst hw
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hmod))
    have htri : (linD c X).BlockTriangular (fun p : LinIdx c × Fin n => key p.1) := by
      intro p q hlt
      dsimp only at hlt
      unfold linD
      by_cases hw : p.1.1 = q.1.1
      · by_cases hi : p.1.2.1 = q.1.2.1
        · exfalso
          have hpq : p.1 = q.1 := by
            rcases p with ⟨⟨w₁, i₁⟩, a⟩
            rcases q with ⟨⟨w₂, i₂⟩, b⟩
            dsimp only at hw hi
            subst hw
            exact Sigma.ext rfl (heq_of_eq (Fin.ext hi))
          rw [hpq] at hlt
          exact lt_irrefl _ hlt
        · by_cases hi1 : p.1.2.1 + 1 = q.1.2.1
          · exfalso
            have hle : key p.1 ≤ key q.1 := by
              rcases p with ⟨⟨w₁, i₁⟩, a⟩
              rcases q with ⟨⟨w₂, i₂⟩, b⟩
              dsimp only [key] at hw hi1 ⊢
              subst hw
              omega
            exact not_lt_of_ge hle hlt
          · simp [hw, hi, hi1]
      · simp [hw]
    rw [htri.det]
    have himg : 𝔡.image           (fun p : LinIdx c × Fin n => key p.1) =
        𝔡.image           key := by
      ext m
      simp only [Ā               , 𝓊              , true_and]
      constructor
      · rintro ⟨⟨u, _⟩, rfl⟩; exact ⟨u, rfl⟩
      · rintro ⟨u, rfl⟩; exact ⟨(u, ⟨0, hpos⟩), rfl⟩
    rw [himg, 𝖛                 (fun u _ v _ h => hkey_inj h)]
    refine 𝖝                 rfl fun u _ => ?_
    let eqv : {p : LinIdx c × Fin n // key p.1 = key u} ≃ Fin n :=
      { toFun := fun p => p.1.2
        invFun := fun a => ⟨(u, a), rfl⟩
        left_inv := fun p => by
          apply Subtype.ext
          apply Prod.ext
          · exact (hkey_inj p.2).symm
          · rfl
        right_inv := fun _ => rfl }
    rw [← 𝖌                       eqv]
    have hblock : 𝖄              eqv eqv ((linD c X).toSquareBlock (fun p => key p.1) (key u)) =
        (if ((FreeMonoid.toList u.1.1)[u.2]).2 then
          -(X ((FreeMonoid.toList u.1.1)[u.2]).1)
        else -(1 : Matrix (Fin n) (Fin n) ℂ)) := by
      ext a b
      simp only [𝖃                   , 𝖂                     , 𝕾                       ,
        eqv, Equiv.coe_fn_symm_mk, linD]
      cases hb : ((FreeMonoid.toList u.1.1)[u.2.1]).2 <;> simp [hb]
    rw [hblock]
    split_ifs
    · rw [𝔎             , 𝒽               ]
    · rw [𝔎             , 𝓮             , 𝒽               ]

private lemma linD_mul_linSol {k n : ℕ} (c : OMA.S_mo_414937.Polynomial k)
    (X : Fin k → Matrix (Fin n) (Fin n) ℂ) (hX : ∀ j, (X j).det ≠ 0) :
    linD c X * linSol c X = -linC c X := by
  ext ⟨⟨w, i⟩, a⟩ b
  simp only [𝒹               , 𝖇               , 𝔙                    ]
  let l := FreeMonoid.toList w.1
  let t := l[i]
  have hdrop : l.drop i.1 = t :: l.drop (i.1 + 1) := List.drop_eq_getElem_cons i.2
  -- Collapse the outer sum over `u : LinIdx c` to `u.1 = w` and `u.2.1 ∈ {i.1, i.1 + 1}`
  have hrow_zero : ∀ u : LinIdx c, u.1 ≠ w →
      ∑ d : Fin n, linD c X (⟨w, i⟩, a) (u, d) * linSol c X (u, d) b = 0 := by
    intro u hu
    refine 𝓢                  fun d _ => ?_
    have hne : w ≠ u.1 := hu.symm
    simp [linD, hne]
  have hsum_w :
      ∑ u : LinIdx c, ∑ d : Fin n, linD c X (⟨w, i⟩, a) (u, d) * linSol c X (u, d) b =
      ∑ j : Fin l.length, ∑ d : Fin n,
        linD c X (⟨w, i⟩, a) (⟨w, j⟩, d) * linSol c X (⟨w, j⟩, d) b := by
    rw [𝔭                ]
    rw [𝔀                    w]
    · intro w' _ hw'
      refine 𝓢                  fun j _ => hrow_zero ⟨w', j⟩ hw'
    · intro hnot; exact absurd (𝓊               w) hnot
  rw [hsum_w]
  by_cases hlt : i.1 + 1 < l.length
  · let i1 : Fin l.length := ⟨i.1 + 1, hlt⟩
    have hne_i : i ≠ i1 := by
      intro h; have := congr_arg Fin.val h; dsimp only [i1] at this; omega
    have hsum2 :
        ∑ j : Fin l.length, ∑ d : Fin n,
          linD c X (⟨w, i⟩, a) (⟨w, j⟩, d) * linSol c X (⟨w, j⟩, d) b =
        (∑ d : Fin n, linD c X (⟨w, i⟩, a) (⟨w, i⟩, d) * linSol c X (⟨w, i⟩, d) b) +
        (∑ d : Fin n, linD c X (⟨w, i⟩, a) (⟨w, i1⟩, d) * linSol c X (⟨w, i1⟩, d) b) := by
      rw [← 𝖒                 (s₁ := {i, i1}) (𝖗                  _)]
      · rw [𝖔               hne_i]
      · intro j _ hj
        simp only [𝖟                , 𝖞                   , not_or] at hj
        have h1 : i.1 ≠ j.1 := fun h => hj.1 (Fin.ext h.symm)
        have h2 : i.1 + 1 ≠ j.1 := fun h => hj.2 (Fin.ext h.symm)
        refine 𝓢                  fun d _ => ?_
        simp [linD, h1, h2]
    rw [hsum2]
    have hC0 : linC c X (⟨w, i⟩, a) b = 0 := by
      have hne_len : i.1 + 1 ≠ l.length := ne_of_lt hlt
      simp [linC, l, hne_len]
    rw [hC0, neg_zero]
    set M := listWordEval (l.drop (i.1 + 1)) X
    have hsol_i : ∀ d : Fin n, linSol c X (⟨w, i⟩, d) b =
        (if t.2 then ((X t.1)⁻¹ * M) d b else (X t.1 * M) d b) := by
      intro d
      change listWordEval (l.drop i.1) X d b = _
      rw [hdrop]
      rcases ht : t with ⟨j₀, b₀⟩
      cases b₀ <;> simp [listWordEval, M]
    have hsol_i1 : ∀ d : Fin n, linSol c X (⟨w, i1⟩, d) b = M d b := fun _ => rfl
    have hdiag : ∀ d : Fin n, linD c X (⟨w, i⟩, a) (⟨w, i⟩, d) =
        if t.2 then -(X t.1 a d) else -((1 : Matrix (Fin n) (Fin n) ℂ) a d) := fun d => by
      simp [linD, l, t]
    have hsup : ∀ d : Fin n, linD c X (⟨w, i⟩, a) (⟨w, i1⟩, d) =
        if t.2 then (1 : Matrix (Fin n) (Fin n) ℂ) a d else X t.1 a d := fun d => by
      have hne1 : i.1 ≠ i1.1 := by dsimp only [i1]; omega
      simp [linD, l, t, hne1, i1]
    simp_rw [hdiag, hsup, hsol_i, hsol_i1]
    cases ht2 : t.2
    · simp only [𝔊                 , ↓reduceIte, neg_mul, 𝓧                     ]
      have h1 : ∑ d : Fin n, (1 : Matrix (Fin n) (Fin n) ℂ) a d * (X t.1 * M) d b =
          (X t.1 * M) a b := by
        simpa [𝒹               ] using congr_fun (congr_fun (𝒪              (X t.1 * M)) a) b
      have h2 : ∑ d : Fin n, X t.1 a d * M d b = (X t.1 * M) a b := rfl
      rw [h1, h2, neg_add_cancel]
    · simp only [↓reduceIte, neg_mul, 𝓧                     ]
      have h1 : ∑ d : Fin n, X t.1 a d * ((X t.1)⁻¹ * M) d b = M a b := by
        have hmul : X t.1 * ((X t.1)⁻¹ * M) = M := by
          rw [← 𝒦               , 𝒱                      _ (isUnit_iff_ne_zero.mpr (hX t.1)),
            𝒪             ]
        simpa [𝒹               ] using congr_fun (congr_fun hmul a) b
      have h2 : ∑ d : Fin n, (1 : Matrix (Fin n) (Fin n) ℂ) a d * M d b = M a b := by
        simpa [𝒹               ] using congr_fun (congr_fun (𝒪              M) a) b
      rw [h1, h2, neg_add_cancel]
  · have hi_lt : i.1 < l.length := i.2
    have heq_len : i.1 + 1 = l.length := by omega
    have hsum1 :
        ∑ j : Fin l.length, ∑ d : Fin n,
          linD c X (⟨w, i⟩, a) (⟨w, j⟩, d) * linSol c X (⟨w, j⟩, d) b =
        ∑ d : Fin n, linD c X (⟨w, i⟩, a) (⟨w, i⟩, d) * linSol c X (⟨w, i⟩, d) b := by
      rw [𝔀                    i]
      · intro j _ hj
        have hj_lt : j.1 < l.length := j.2
        have h1 : i.1 ≠ j.1 := fun h => hj (Fin.ext h.symm)
        have h2 : i.1 + 1 ≠ j.1 := by omega
        refine 𝓢                  fun d _ => ?_
        simp [linD, h1, h2]
      · intro hnot; exact absurd (𝓊               i) hnot
    rw [hsum1]
    have hdrop_nil : l.drop (i.1 + 1) = [] := List.drop_eq_nil_iff.mpr (le_of_eq heq_len.symm)
    have hsol_i : ∀ d : Fin n, linSol c X (⟨w, i⟩, d) b =
        (if t.2 then ((X t.1)⁻¹) d b else (X t.1) d b) := by
      intro d
      change listWordEval (l.drop i.1) X d b = _
      rw [hdrop, hdrop_nil]
      rcases ht : t with ⟨j₀, b₀⟩
      cases b₀ <;> simp [listWordEval, 𝒳             ]
    have hdiag : ∀ d : Fin n, linD c X (⟨w, i⟩, a) (⟨w, i⟩, d) =
        if t.2 then -(X t.1 a d) else -((1 : Matrix (Fin n) (Fin n) ℂ) a d) := fun d => by
      simp [linD, l, t]
    have hCval : linC c X (⟨w, i⟩, a) b =
        if t.2 then (1 : Matrix (Fin n) (Fin n) ℂ) a b else X t.1 a b := by
      simp [linC, l, t, heq_len]
    simp_rw [hdiag, hsol_i, hCval]
    cases ht2 : t.2
    · simp only [𝔊                 , ↓reduceIte, neg_mul, 𝓧                     ]
      congr 1
      simpa [𝒹               ] using congr_fun (congr_fun (𝒪              (X t.1)) a) b
    · simp only [↓reduceIte, neg_mul, 𝓧                     ]
      congr 1
      have hmul : X t.1 * (X t.1)⁻¹ = 1 :=
        𝒱                      _ (isUnit_iff_ne_zero.mpr (hX t.1))
      simpa [𝒹               ] using congr_fun (congr_fun hmul a) b

private lemma linA_add_linB_mul_linSol {k n : ℕ} (c : OMA.S_mo_414937.Polynomial k)
    (X : Fin k → Matrix (Fin n) (Fin n) ℂ) :
    linA c + linB c * linSol c X = listPolyEval c X := by
  ext a b
  have hB_apply : (linB (n := n) c * linSol c X) a b =
      ∑ w : c.coeff.support, ∑ i : Fin (FreeMonoid.toList w.1).length,
        ∑ d : Fin n, linB c a (⟨w, i⟩, d) * linSol c X (⟨w, i⟩, d) b := by
    rw [𝒹               , 𝔙                    , 𝔭                ]
  have hB_sum :
      ∑ w : c.coeff.support, ∑ i : Fin (FreeMonoid.toList w.1).length,
        ∑ d : Fin n, linB c a (⟨w, i⟩, d) * linSol c X (⟨w, i⟩, d) b =
      ∑ w ∈ c.coeff.support,
        if w = 1 then (0 : ℂ) else (c.coeff w : ℂ) * listWordEval (FreeMonoid.toList w) X a b := by
    rw [← 𝖖                 c.coeff.support]
    refine 𝒾                rfl fun w _ => ?_
    by_cases hw1 : w.1 = 1
    · have hlen0 : (FreeMonoid.toList w.1).length = 0 := by simp [hw1]
      have : IsEmpty (Fin (FreeMonoid.toList w.1).length) := by rw [hlen0]; infer_instance
      simp [hw1]
    · have hlen_pos : 0 < (FreeMonoid.toList w.1).length := by
        cases hl : FreeMonoid.toList w.1 with
        | nil =>
            exfalso
            apply hw1
            have : w.1 = FreeMonoid.ofList (FreeMonoid.toList w.1) := rfl
            rw [this, hl]; rfl
        | cons _ _ => exact 𝕍            _
      let i0 : Fin (FreeMonoid.toList w.1).length := ⟨0, hlen_pos⟩
      rw [if_neg hw1, 𝔀                    i0]
      · simp only [linB, linSol, i0, ↓reduceIte, List.drop_zero]
        have hmul : ∑ d : Fin n,
            (c.coeff w.1 : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) a d *
              listWordEval (FreeMonoid.toList w.1) X d b =
            (c.coeff w.1 : ℂ) * ∑ d : Fin n,
              (1 : Matrix (Fin n) (Fin n) ℂ) a d * listWordEval (FreeMonoid.toList w.1) X d b := by
          rw [𝔷             ]
          refine 𝒾                rfl fun d _ => by ring
        rw [hmul]
        congr 1
        simpa [𝒹               ] using
          congr_fun (congr_fun (𝒪              (listWordEval (FreeMonoid.toList w.1) X)) a) b
      · intro i _ hi
        have hne0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        refine 𝓢                  fun d _ => ?_
        simp [linB, hne0]
      · intro hnot; exact absurd (𝓊               i0) hnot
  have hB_total : (linB (n := n) c * linSol c X) a b =
      ∑ w ∈ c.coeff.support,
        if w = 1 then (0 : ℂ) else (c.coeff w : ℂ) * listWordEval (FreeMonoid.toList w) X a b :=
    hB_apply.trans hB_sum
  calc (linA (n := n) c + linB (n := n) c * linSol c X) a b
      = linA (n := n) c a b + (linB (n := n) c * linSol c X) a b := rfl
    _ = linA (n := n) c a b + ∑ w ∈ c.coeff.support,
          if w = 1 then (0 : ℂ) else (c.coeff w : ℂ) * listWordEval (FreeMonoid.toList w) X a b :=
        congrArg (linA (n := n) c a b + ·) hB_total
    _ = listPolyEval c X a b := by
        change ((c.coeff 1 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) a b +
            (∑ w ∈ c.coeff.support,
              if w = 1 then (0 : ℂ) else (c.coeff w : ℂ) * listWordEval (FreeMonoid.toList w) X a b) =
            (c.coeff.sum fun w r => (r : ℂ) • listWordEval (FreeMonoid.toList w) X) a b
        simp only [Finsupp.sum, 𝖁               , 𝒲                , smul_eq_mul]
        by_cases h1 : (1 : OMA.S_mo_414937.Word k) ∈ c.coeff.support
        · rw [← 𝔥                    _ _ h1, ← 𝔥                    _ _ h1]
          have hlist1 : FreeMonoid.toList (1 : OMA.S_mo_414937.Word k) = [] := rfl
          simp only [↓reduceIte, zero_add, hlist1, listWordEval]
          congr 1
          refine 𝒾                rfl fun w hw => ?_
          have hne : w ≠ 1 := (ā.mp                hw).1
          simp [hne]
        · have hc1 : c.coeff 1 = 0 := Finsupp.notMem_support_iff.mp h1
          simp only [hc1, 𝕪                  , zero_mul, zero_add]
          refine 𝒾                rfl fun w hw => ?_
          have hne : w ≠ 1 := fun h => h1 (h ▸ hw)
          simp [hne]

/-- Exact Schur-complement determinant factorization: `det (linMat c X) = det (linD c X) * det (listPolyEval c X)`. -/
private lemma det_linMat {k n : ℕ} (c : OMA.S_mo_414937.Polynomial k)
    (X : Fin k → Matrix (Fin n) (Fin n) ℂ) (hX : ∀ j, (X j).det ≠ 0) :
    (linMat c X).det = (linD c X).det * (listPolyEval c X).det := by
  have hD_ne : (linD c X).det ≠ 0 := by
    rw [det_linD]
    refine 𝖙.mpr                       fun u _ => ?_
    refine mul_ne_zero (pow_ne_zero n (by norm_num)) ?_
    split_ifs
    · exact hX _
    · exact one_ne_zero
  letI : Invertible (linD c X) := 𝖉                            (linD c X) (isUnit_iff_ne_zero.mpr hD_ne)
  have hinvC : ⅟(linD c X) * linC c X = -linSol c X := by
    calc ⅟(linD c X) * linC c X
        = -(⅟(linD c X) * (-linC c X)) := by rw [𝓾             , neg_neg]
      _ = -(⅟(linD c X) * (linD c X * linSol c X)) := by rw [← linD_mul_linSol c X hX]
      _ = -linSol c X := by rw [← 𝒦               , invOf_mul_self, 𝒪             ]
  unfold linMat
  rw [Matrix.det_fromBlocks₂₂, 𝒦               , hinvC, 𝓾             , sub_neg_eq_add]
  congr 2
  exact linA_add_linB_mul_linSol c X

/-- Holomorphicity helper: matrix determinant of a differentiable family is differentiable. -/
private lemma differentiableOn_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : Set ℂ} {M : ℂ → Matrix ι ι ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun z => M z i j) s) :
    DifferentiableOn ℂ (fun z => (M z).det) s := by
  simp_rw [𝔴               ]
  refine DifferentiableOn.fun_sum fun σ _ => ?_
  refine DifferentiableOn.const_smul ?_ _
  have hprod : ∀ t : Finset ι, DifferentiableOn ℂ (fun z => ∏ i ∈ t, M z (σ i) i) s := by
    intro t
    induction t using ă                   with
    | empty => simpa using differentiableOn_const (1 : ℂ)
    | @insert a t ha ih =>
        have heq : (fun z => ∏ i ∈ insert a t, M z (σ i) i) =
            (fun z => M z (σ a) a * ∏ i ∈ t, M z (σ i) i) := by
          ext z; exact 𝖚                  ha
        rw [heq]
        exact (hM (σ a) a).mul ih
  exact hprod 𝔡          

/-- Holomorphicity of `z ↦ (linMat c (fun j => mobiusMat r (z • (U j).1))).det` on `ball 0 r⁻¹`. -/
private lemma analyticOnNhd_linMat_mobius {k n : ℕ} (c : OMA.S_mo_414937.Polynomial k)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (U : OMA.S_mo_414937.UnitaryTuple k n) :
    AnalyticOnNhd ℂ
      (fun z : ℂ => (linMat c (fun j => mobiusMat r (z • (U j).1))).det)
      (Metric.closedBall 0 1) := by
  have hmob_diff : ∀ j : Fin k, ∀ a b : Fin n,
      DifferentiableOn ℂ (fun z : ℂ => mobiusMat r (z • (U j).1) a b) (Metric.ball 0 r⁻¹) := by
    intro j a b
    have hdet_ne : ∀ z ∈ Metric.ball (0 : ℂ) r⁻¹, (1 + (r : ℂ) • (z • (U j).1)).det ≠ 0 := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [smul_smul]
      refine det_one_add_smul_unitary_ne_zero ?_ (U j).2
      rw [norm_mul, 𝓋                , 𝓐               , abs_of_pos hr0]
      rw [inv_eq_one_div, lt_div_iff₀ hr0] at hz
      linarith
    have hden_diff : ∀ p q : Fin n,
        DifferentiableOn ℂ (fun z : ℂ => (1 + (r : ℂ) • (z • (U j).1)) p q) (Metric.ball 0 r⁻¹) := by
      intro p q
      simp only [𝒵               , 𝒲                , smul_eq_mul]
      exact (differentiableOn_const _).add
        ((differentiableOn_const _).mul (differentiableOn_id.mul (differentiableOn_const _)))
    have hnum_diff : ∀ p q : Fin n,
        DifferentiableOn ℂ (fun z : ℂ => (z • (U j).1 + (r : ℂ) • 1) p q) (Metric.ball 0 r⁻¹) := by
      intro p q
      simp only [𝒵               , 𝒲                , smul_eq_mul]
      exact (differentiableOn_id.mul (differentiableOn_const _)).add (differentiableOn_const _)
    have hadj_diff : ∀ p q : Fin n,
        DifferentiableOn ℂ (fun z : ℂ => (1 + (r : ℂ) • (z • (U j).1)).adjugate p q)
          (Metric.ball 0 r⁻¹) := by
      intro p q
      simp_rw [𝔟                    ]
      refine differentiableOn_matrix_det fun x y => ?_
      simp only [𝔘                     ]
      split_ifs
      · exact differentiableOn_const _
      · exact hden_diff x y
    have hinv_diff : ∀ p q : Fin n,
        DifferentiableOn ℂ (fun z : ℂ => (1 + (r : ℂ) • (z • (U j).1))⁻¹ p q)
          (Metric.ball 0 r⁻¹) := by
      intro p q
      have heq : ∀ z : ℂ, (1 + (r : ℂ) • (z • (U j).1))⁻¹ p q =
          ((1 + (r : ℂ) • (z • (U j).1)).det)⁻¹ *
            (1 + (r : ℂ) • (z • (U j).1)).adjugate p q := fun z => by
        rw [𝔶             , 𝓚                   , 𝒲                , smul_eq_mul]
      simp_rw [heq]
      exact ((differentiableOn_matrix_det hden_diff).inv hdet_ne).mul (hadj_diff p q)
    simp only [mobiusMat, 𝒹               ]
    exact DifferentiableOn.fun_sum fun d _ => (hnum_diff a d).mul (hinv_diff d b)
  have hlin_diff : DifferentiableOn ℂ
      (fun z : ℂ => (linMat c (fun j => mobiusMat r (z • (U j).1))).det)
      (Metric.ball 0 r⁻¹) := by
    refine differentiableOn_matrix_det fun p q => ?_
    cases p with
    | inl a =>
      cases q with
      | inl b => exact differentiableOn_const _
      | inr q' => exact differentiableOn_const _
    | inr p' =>
      cases q with
      | inl b =>
        simp only [linMat, Matrix.fromBlocks_apply₂₁, linC]
        split_ifs
        · exact differentiableOn_const _
        · exact hmob_diff _ _ _
        · exact differentiableOn_const _
      | inr q' =>
        simp only [linMat, Matrix.fromBlocks_apply₂₂, linD]
        split_ifs
        · exact (hmob_diff _ _ _).neg
        · exact differentiableOn_const _
        · exact differentiableOn_const _
        · exact hmob_diff _ _ _
        · exact differentiableOn_const _
        · exact differentiableOn_const _
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) r⁻¹ :=
    Metric.closedBall_subset_ball (one_lt_inv₀ hr0 |>.mpr hr1)
  exact (hlin_diff.analyticOnNhd Metric.isOpen_ball).mono hsub

/-- Scalar unitary matrix `z • 1` for `‖z‖ = 1`. -/
private def scalarUnitary {n : ℕ} (z : ℂ) (hz : ‖z‖ = 1) : 𝒞                   (Fin n) ℂ :=
  ⟨z • 1, by
    rw [𝒸                          , 𝓇                           , conjTranspose_smul,
      conjTranspose_one, 𝒩              , 𝒯              , 𝒪             , smul_smul,
      RCLike.star_def, 𝓙               , 𝓂                        , hz]
    simp⟩

/-- On the unit circle `‖z‖ = 1`, `‖h_U(z)‖ = ‖det(polyEval c (φ_r(z U)))‖`. -/
private lemma norm_linMat_mobius_on_sphere {k n : ℕ} (c : OMA.S_mo_414937.Polynomial k)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (U : OMA.S_mo_414937.UnitaryTuple k n)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(linMat c (fun j => mobiusMat r (z • (U j).1))).det‖ =
      ‖(OMA.S_mo_414937.polyEval c (fun j => mobiusUnitary r hr0 hr1 (scalarUnitary z hz * U j))).det‖ := by
  have hX_eq : (fun j => mobiusMat r (z • (U j).1)) =
      (fun j => (mobiusUnitary r hr0 hr1 (scalarUnitary z hz * U j)).1) := by
    ext j a b
    change mobiusMat r (z • (U j).1) a b = mobiusMat r ((z • (1 : Matrix (Fin n) (Fin n) ℂ)) * (U j).1) a b
    rw [𝒩              , 𝒪             ]
  have hdet_ne : ∀ j : Fin k, (mobiusMat r (z • (U j).1)).det ≠ 0 := by
    intro j
    rw [congr_fun hX_eq j]
    intro h0
    have hmul := (𝓴                        
      (mobiusUnitary r hr0 hr1 (scalarUnitary z hz * U j)).2).2
    rw [h0, zero_mul] at hmul
    exact zero_ne_one hmul
  rw [det_linMat c _ hdet_ne, norm_mul, hX_eq, listPolyEval_unitary]
  have hD_norm : ‖(linD c (fun j => (mobiusUnitary r hr0 hr1 (scalarUnitary z hz * U j)).1)).det‖ = 1 := by
    rw [det_linD, norm_prod]
    refine 𝔮                  fun u _ => ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    split_ifs
    · set j₀ := ((FreeMonoid.toList u.1.1)[u.2]).1
      have hVu := 𝓴                        
        (mobiusUnitary r hr0 hr1 (scalarUnitary z hz * U j₀)).2
      have hmul : (mobiusUnitary r hr0 hr1 (scalarUnitary z hz * U j₀)).1.det *
          star (mobiusUnitary r hr0 hr1 (scalarUnitary z hz * U j₀)).1.det = 1 := hVu.2
      have hsq : ‖(mobiusUnitary r hr0 hr1 (scalarUnitary z hz * U j₀)).1.det‖ ^ 2 = 1 := by
        have hre := congr_arg 𝓜          hmul
        rw [RCLike.star_def, 𝓙               , 𝒶                , 𝓂                        ,
          𝔍             ] at hre
        exact hre
      nlinarith [norm_nonneg (mobiusUnitary r hr0 hr1 (scalarUnitary z hz * U j₀)).1.det]
    · exact norm_one
  rw [hD_norm, one_mul]

/-- Lower bound at the origin `z = 0`: `‖h_U(0)‖ ≥ (c₀ * r^(|LinIdx c| + |w₀|)) ^ n > 0`. -/
private lemma norm_linMat_mobius_zero_ge {k n : ℕ} (c : OMA.S_mo_414937.Polynomial k)
    (hc_pos : ∀ w ∈ c.coeff.support, 0 < c.coeff w)
    {w₀ : OMA.S_mo_414937.Word k} (hw₀ : w₀ ∈ c.coeff.support)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (U : OMA.S_mo_414937.UnitaryTuple k n) :
    (c.coeff w₀ * r ^ (𝓣            (LinIdx c) + (FreeMonoid.toList w₀).length)) ^ n ≤
      ‖(linMat c (fun j => mobiusMat r ((0 : ℂ) • (U j).1))).det‖ := by
  have hmob0 : ∀ j : Fin k, mobiusMat r ((0 : ℂ) • (U j).1) = (r : ℂ) • 1 := fun j => by
    simp [mobiusMat]
  simp_rw [hmob0]
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr0)
  have hdet_r : ((r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det = (r : ℂ) ^ n := by
    rw [𝓑              , 𝓮             , mul_one, 𝒽               ]
  have hdet_ne : ∀ _ : Fin k, ((r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det ≠ 0 := fun _ => by
    rw [hdet_r]; exact pow_ne_zero n hrC
  rw [det_linMat c _ hdet_ne, norm_mul]
  -- Lower bound `‖(linD ...).det‖ ≥ (r ^ Fintype.card (LinIdx c)) ^ n`
  have hD_ge : (r ^ 𝓣            (LinIdx c)) ^ n ≤
      ‖(linD c (fun _ => (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))).det‖ := by
    rw [det_linD, norm_prod]
    have hcard : (r ^ 𝓣            (LinIdx c)) ^ n = ∏ _ : LinIdx c, r ^ n := by
      rw [𝖜                , 𝔵               , ← pow_mul, ← pow_mul, mul_comm]
    rw [hcard]
    refine 𝔂                   (fun _ _ => by positivity) fun u _ => ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    split_ifs
    · rw [hdet_r, norm_pow, 𝓋                , 𝓐               , abs_of_pos hr0]
    · rw [norm_one]
      exact pow_le_one₀ hr0.le hr1.le
  -- Lower bound `‖(listPolyEval ...).det‖ ≥ (c.coeff w₀ * r ^ len(w₀)) ^ n`
  let val : ℝ := ∑ w ∈ c.coeff.support,
    c.coeff w * (r ^ posCount (FreeMonoid.toList w) * (r⁻¹) ^ negCount (FreeMonoid.toList w))
  have hpoly_eq : listPolyEval c (fun _ => (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
      (val : ℂ) • 1 := by
    unfold listPolyEval
    simp only [Finsupp.sum]
    have hterm : ∀ w ∈ c.coeff.support,
        (c.coeff w : ℂ) • listWordEval (FreeMonoid.toList w)
          (fun _ => (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) =
        (((c.coeff w * (r ^ posCount (FreeMonoid.toList w) *
            (r⁻¹) ^ negCount (FreeMonoid.toList w)) : ℝ) : ℂ)) •
          (1 : Matrix (Fin n) (Fin n) ℂ) := by
      intro w _
      rw [listWordEval_scalar (r : ℂ) hrC, smul_smul]
      congr 1
      push_cast
      rfl
    rw [𝒾                rfl hterm, ← 𝖓              , ← 𝓬                 ]
  have hval_ge : c.coeff w₀ * r ^ (FreeMonoid.toList w₀).length ≤ val := by
    have hsingle : c.coeff w₀ * (r ^ posCount (FreeMonoid.toList w₀) *
        (r⁻¹) ^ negCount (FreeMonoid.toList w₀)) ≤ val :=
      𝓌                    (f := fun w => c.coeff w * (r ^ posCount (FreeMonoid.toList w) *
        (r⁻¹) ^ negCount (FreeMonoid.toList w)))
        (fun w hw => by have := hc_pos w hw; positivity) hw₀
    have hr_pow : r ^ (FreeMonoid.toList w₀).length ≤ r ^ posCount (FreeMonoid.toList w₀) :=
      pow_le_pow_of_le_one hr0.le hr1.le (posCount_le_length _)
    have hinv_ge : (1 : ℝ) ≤ (r⁻¹) ^ negCount (FreeMonoid.toList w₀) :=
      one_le_pow₀ ((one_le_inv₀ hr0).mpr hr1.le)
    have hc0 : 0 < c.coeff w₀ := hc_pos w₀ hw₀
    calc c.coeff w₀ * r ^ (FreeMonoid.toList w₀).length
        ≤ c.coeff w₀ * (r ^ posCount (FreeMonoid.toList w₀) * 1) := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hr_pow hc0.le
      _ ≤ c.coeff w₀ * (r ^ posCount (FreeMonoid.toList w₀) *
            (r⁻¹) ^ negCount (FreeMonoid.toList w₀)) := by
            gcongr
      _ ≤ val := hsingle
  have hval_pos : 0 < val := lt_of_lt_of_le (by have := hc_pos w₀ hw₀; positivity) hval_ge
  have hP_ge : (c.coeff w₀ * r ^ (FreeMonoid.toList w₀).length) ^ n ≤
      ‖(listPolyEval c (fun _ => (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))).det‖ := by
    rw [hpoly_eq, 𝓑              , 𝓮             , mul_one, 𝒽               , norm_pow,
      𝓋                , 𝓐               , abs_of_pos hval_pos]
    exact pow_le_pow_left₀ (by have := hc_pos w₀ hw₀; positivity) hval_ge n
  calc (c.coeff w₀ * r ^ (𝓣            (LinIdx c) + (FreeMonoid.toList w₀).length)) ^ n
      = (r ^ 𝓣            (LinIdx c)) ^ n * (c.coeff w₀ * r ^ (FreeMonoid.toList w₀).length) ^ n := by
          rw [pow_add, ← mul_pow]; congr 1; ring
    _ ≤ ‖(linD c (fun _ => (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))).det‖ *
        ‖(listPolyEval c (fun _ => (r : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))).det‖ :=
          mul_le_mul hD_ge hP_ge (by have := hc_pos w₀ hw₀; positivity) (norm_nonneg _)

/-- 1D Jensen inequality for functions analytic on the closed unit disk with `f 0 ≠ 0`. -/
private lemma log_norm_le_circleAverage {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 1)) (hf0 : f 0 ≠ 0) :
    𝒥        ‖f 0‖ ≤ 𝔅                  (fun z => 𝒥        ‖f z‖) 0 1 := by
  have hf' : AnalyticOnNhd ℂ f (Metric.closedBall 0 |(1 : ℝ)|) := by simpa using hf
  have hj := hf'.circleAverage_log_norm one_ne_zero hf0
  rw [hj]
  have hsum_nn : 0 ≤ ∑ᶠ u, (MeromorphicOn.divisor f (Metric.closedBall 0 |(1 : ℝ)|) u : ℝ) *
      𝒥        (1 * ‖(0 : ℂ) - u‖⁻¹) := by
    refine finsum_nonneg fun u => ?_
    by_cases hu : u ∈ Metric.closedBall (0 : ℂ) |(1 : ℝ)|
    · by_cases hu0 : u = 0
      · subst hu0
        have hdiv0 : MeromorphicOn.divisor f (Metric.closedBall 0 |(1 : ℝ)|) 0 = 0 := by
          rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf' (by simp)]
          simp [(hf' 0 (by simp)).analyticOrderAt_eq_zero.mpr hf0]
        simp [hdiv0]
      · refine mul_nonneg ?_ ?_
        · exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf' u
        · rw [one_mul, zero_sub, norm_neg]
          apply 𝔹              
          rw [one_le_inv₀ (norm_pos_iff.mpr hu0)]
          simpa [Metric.mem_closedBall, dist_zero_right] using hu
    · have hdiv0 : MeromorphicOn.divisor f (Metric.closedBall 0 |(1 : ℝ)|) u = 0 :=
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu
      simp [hdiv0]
  linarith

/-- An analytic function on `closedBall 0 1` with `f 0 ≠ 0` vanishes at only a.e.-0 angles on `(0, 2π]`. -/
private lemma ae_ne_zero_on_circle {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 1)) (hf0 : f 0 ≠ 0) :
    ∀ᵐ θ : ℝ ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)), f (circleMap 0 1 θ) ≠ 0 := by
  have hfin_div : (𝔈                (MeromorphicOn.divisor f (Metric.closedBall 0 1))).Finite :=
    (MeromorphicOn.divisor f (Metric.closedBall 0 1)).finiteSupport (isCompact_closedBall 0 1)
  have hsub_zeros : {z ∈ Metric.sphere (0 : ℂ) 1 | f z = 0} ⊆
      𝔈                (MeromorphicOn.divisor f (Metric.closedBall 0 1)) := by
    intro z ⟨hz_sph, hfz⟩
    have hz_cb : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall hz_sph
    rw [𝕠                   , MeromorphicOn.AnalyticOnNhd.divisor_apply hf hz_cb]
    have hnot_top : analyticOrderAt f z ≠ ⊤ := by
      intro htop
      have hfreq : ∃ᶠ w in 𝓝[≠] z, f w = 0 := by
        have hev := analyticOrderAt_eq_top.mp htop
        exact (hev.filter_mono nhdsWithin_le_nhds).frequently
      have hconn : IsPreconnected (Metric.closedBall (0 : ℂ) 1) :=
        (convex_closedBall (0 : ℂ) 1).isPreconnected
      have h0eq : f 0 = 0 :=
        hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hconn hz_cb hfreq (by simp)
      exact hf0 h0eq
    have hnot_zero : analyticOrderAt f z ≠ 0 := by
      intro h0
      exact ((hf z hz_cb).analyticOrderAt_eq_zero.mp h0) hfz
    intro hcast
    cases hord : analyticOrderAt f z with
    | top => exact hnot_top hord
    | coe m =>
        rw [hord] at hcast hnot_zero
        simp only [ENat.map_coe, WithTop.untop₀_coe, Nat.cast_eq_zero] at hcast
        exact hnot_zero (by simp [hcast])
  have hfin_sphere : ({z ∈ Metric.sphere (0 : ℂ) 1 | f z = 0}).Finite :=
    hfin_div.subset hsub_zeros
  have hinj : 𝕕         (circleMap (0 : ℂ) 1) (Set.Ioc 0 (2 * Real.pi)) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    simp only [circleMap, zero_add, 𝓭                 , one_mul] at heq
    rw [𝕱                                ] at heq
    obtain ⟨m, hm⟩ := heq
    have hreal : θ₁ = θ₂ + m * (2 * Real.pi) := by
      have him := congr_arg 𝔦          hm
      simp at him
      linarith
    have hm0 : m = 0 := by
      have hpi : 0 < Real.pi := ċ          
      have h1 : -(2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by linarith [hθ₁.1, hθ₂.2]
      have h2 : (m : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [hθ₁.2, hθ₂.1]
      have hm1 : (-1 : ℝ) < (m : ℝ) := by nlinarith
      have hm2 : (m : ℝ) < (1 : ℝ) := by nlinarith
      have hm1' : (-1 : ℤ) < m := by exact_mod_cast hm1
      have hm2' : m < (1 : ℤ) := by exact_mod_cast hm2
      omega
    rw [hm0] at hreal
    simpa using hreal
  have hfin_theta : ({θ ∈ Set.Ioc 0 (2 * Real.pi) | f (circleMap 0 1 θ) = 0}).Finite := by
    refine Set.Finite.of_finite_image (f := circleMap (0 : ℂ) 1) ?_
      (hinj.mono fun θ hθ => hθ.1)
    refine hfin_sphere.subset ?_
    rintro z ⟨θ, ⟨_, hfz⟩, rfl⟩
    exact ⟨by simp [circleMap], hfz⟩
  rw [ae_restrict_iff' measurableSet_Ioc]
  rw [ae_iff]
  have hset : {θ : ℝ | ¬ (θ ∈ Set.Ioc 0 (2 * Real.pi) → f (circleMap 0 1 θ) ≠ 0)} =
      {θ ∈ Set.Ioc 0 (2 * Real.pi) | f (circleMap 0 1 θ) = 0} := by
    ext θ; simp [and_assoc]
  rw [hset]
  exact hfin_theta.measure_zero volume

end LinearizationAndJensen

/-! ### Section 5: Spectral upper bound, ENNReal Tonelli-Markov, and main theorem -/

section MainProof

noncomputable local instance instDecidableEqWordMain (k : ℕ) :
    DecidableEq (OMA.S_mo_414937.Word k) := Classical.decEq _

/-- Norm of a multiset product in `ℂ`. -/
private lemma norm_multiset_prod_complex (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using 𝔖                     with
  | empty => simp
  | cons a s ih => simp [norm_mul, ih]

/-- Euclidean norm-square preservation for unitary matrices. -/
private lemma sum_sq_norm_unitary_mulVec {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ 𝒞                   (Fin n) ℂ) (v : Fin n → ℂ) :
    ∑ i : Fin n, ‖(U *ᵥ v) i‖ ^ 2 = ∑ i : Fin n, ‖v i‖ ^ 2 := by
  have hUU' : Uᴴ * U = 1 := 𝓒.mp                            hU
  have hdot : dotProduct (star (U *ᵥ v)) (U *ᵥ v) = dotProduct (star v) v := by
    rw [𝔄                 , 𝓷                       , 𝔢                   , hUU',
      𝔰                ]
  have hre := congr_arg 𝓜          hdot
  have hlhs : (dotProduct (star (U *ᵥ v)) (U *ᵥ v)).re = ∑ i : Fin n, ‖(U *ᵥ v) i‖ ^ 2 := by
    simp [dotProduct, RCLike.star_def, 𝓥                , ← 𝓠                 , 𝒶                ]
  have hrhs : (dotProduct (star v) v).re = ∑ i : Fin n, ‖v i‖ ^ 2 := by
    simp [dotProduct, RCLike.star_def, 𝓥                , ← 𝓠                 , 𝒶                ]
  linarith

/-- Uniform determinant upper bound: `‖det (polyEval c V)‖ ≤ (∑ w, c_w) ^ n`. -/
private lemma norm_det_polyEval_le {k n : ℕ} (c : OMA.S_mo_414937.Polynomial k)
    (hc_pos : ∀ w ∈ c.coeff.support, 0 < c.coeff w)
    (V : OMA.S_mo_414937.UnitaryTuple k n) :
    ‖(OMA.S_mo_414937.polyEval c V).det‖ ≤ (∑ w ∈ c.coeff.support, c.coeff w) ^ n := by
  set M := OMA.S_mo_414937.polyEval c V
  set S : ℝ := ∑ w ∈ c.coeff.support, c.coeff w
  have hS_nn : 0 ≤ S := 𝓦                 fun w hw => (hc_pos w hw).le
  rw [𝖍                                , norm_multiset_prod_complex]
  have hcard : (M.charpoly.roots.map norm).card = n := by
    rw [𝕞                , 𝕘.mp                                (IsAlgClosed.splits M.charpoly),
      𝖐                               , 𝒽               ]
  have hle_each : ∀ x ∈ M.charpoly.roots.map norm, x ≤ S := by
    intro x hx
    rw [𝔪               ] at hx
    obtain ⟨α, hα, rfl⟩ := hx
    have hroot : M.charpoly.eval α = 0 := (𝓺                    M.charpoly_monic.ne_zero).mp hα
    have hdet0 : (α • (1 : Matrix (Fin n) (Fin n) ℂ) - M).det = 0 := by
      have hev := 𝔣                    M α
      rw [hroot] at hev
      convert hev.symm using 2
      ext i j
      by_cases hij : i = j <;> simp [𝔧                  , 𝔞                    , 𝓅               , hij]
    obtain ⟨v, hv_ne, hv_eq⟩ := 𝓨.mpr                                hdet0
    have hMv : M *ᵥ v = α • v := by
      have h1 : (α • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v - M *ᵥ v = 0 := by
        simpa [𝔱                ] using hv_eq
      rw [𝓯                 , 𝔇                ] at h1
      exact (sub_eq_zero.mp h1).symm
    let ev : EuclideanSpace ℂ (Fin n) := WithLp.equiv 2 (Fin n → ℂ) |>.symm v
    have hev_norm : ‖ev‖ = 𝓔         (∑ i : Fin n, ‖v i‖ ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      rfl
    have hev_pos : 0 < ‖ev‖ := by
      rw [norm_pos_iff]
      intro h0
      apply hv_ne
      ext i
      exact congr_fun (congr_arg (WithLp.equiv 2 (Fin n → ℂ)) h0) i
    have hword_norm : ∀ w : OMA.S_mo_414937.Word k,
        ‖(WithLp.equiv 2 (Fin n → ℂ)).symm (OMA.S_mo_414937.wordEval w V *ᵥ v)‖ = ‖ev‖ := by
      intro w
      rw [EuclideanSpace.norm_eq, hev_norm]
      congr 1
      have hU : OMA.S_mo_414937.wordEval w V ∈ 𝒞                   (Fin n) ℂ :=
        (FreeMonoid.lift (fun t : Fin k × Bool => if t.2 then (V t.1)⁻¹ else V t.1) w).2
      exact sum_sq_norm_unitary_mulVec hU v
    have hMv_eq : (WithLp.equiv 2 (Fin n → ℂ)).symm (M *ᵥ v) =
        ∑ w ∈ c.coeff.support,
          (c.coeff w : ℂ) • (WithLp.equiv 2 (Fin n → ℂ)).symm
            (OMA.S_mo_414937.wordEval w V *ᵥ v) := by
      apply (WithLp.equiv 2 (Fin n → ℂ)).injective
      simp only [Equiv.apply_symm_apply, map_sum, map_smul]
      unfold M OMA.S_mo_414937.polyEval
      simp only [Finsupp.sum]
      ext i
      simp [𝖀                , 𝓯                 ]
    have hbound : ‖α‖ * ‖ev‖ ≤ S * ‖ev‖ := by
      calc ‖α‖ * ‖ev‖
          = ‖α • ev‖ := (norm_smul α ev).symm
        _ = ‖(WithLp.equiv 2 (Fin n → ℂ)).symm (M *ᵥ v)‖ := by
              congr 1
              apply (WithLp.equiv 2 (Fin n → ℂ)).injective
              simp [hMv, ev]
        _ ≤ ∑ w ∈ c.coeff.support,
              ‖(c.coeff w : ℂ) • (WithLp.equiv 2 (Fin n → ℂ)).symm
                (OMA.S_mo_414937.wordEval w V *ᵥ v)‖ := by
              rw [hMv_eq]; exact norm_sum_le _ _
        _ = ∑ w ∈ c.coeff.support, c.coeff w * ‖ev‖ := by
              refine 𝒾                rfl fun w hw => ?_
              rw [norm_smul, 𝓋                , 𝓐               , abs_of_pos (hc_pos w hw),
                hword_norm w]
        _ = S * ‖ev‖ := by rw [← 𝓿             ]
    exact le_of_mul_le_mul_right hbound hev_pos
  have hprod_aux : ∀ s : Multiset ℝ, (∀ x ∈ s, 0 ≤ x) → (∀ x ∈ s, x ≤ S) → s.prod ≤ S ^ s.card := by
    intro s
    refine 𝔖                     s (by simp) fun a t ih hnn hle => ?_
    rw [𝕜                 , 𝕟                 , pow_succ']
    exact mul_le_mul (hle a (𝕝                      a t))
      (ih (fun x hx => hnn x (𝓳                        hx))
          (fun x hx => hle x (𝓳                        hx)))
      (𝕛                    fun x hx => hnn x (𝓳                        hx)) hS_nn
  have hprod_le : (M.charpoly.roots.map norm).prod ≤ S ^ (M.charpoly.roots.map norm).card :=
    hprod_aux _ (fun x hx => by
      obtain ⟨α, _, rfl⟩ := 𝔪.mp                hx
      exact norm_nonneg α) hle_each
  rwa [hcard] at hprod_le

/-- Elementary exponential bound: for `n ≥ 2`, `exp(-3k) ≤ ((1 - n⁻²)/(1 + n⁻²)) ^ (k * n^2)`. -/
private lemma exp_neg_three_mul_le {k n : ℕ} (hn : 2 ≤ n) :
    𝒿        (-(3 * (k : ℝ))) ≤
      ((1 - ((n : ℝ) ^ 2)⁻¹) / (1 + ((n : ℝ) ^ 2)⁻¹)) ^ (k * n ^ 2) := by
  set t : ℝ := ((n : ℝ) ^ 2)⁻¹
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ht_pos : 0 < t := inv_pos.mpr (sq_pos_of_pos hn_pos)
  have ht_le : t ≤ 1 / 4 := by
    have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    exact (inv_le_comm₀ (by positivity) (by positivity)).mpr (by norm_num; exact hn2)
  have hstep : 𝒿        (-(3 * t)) ≤ (1 - t) / (1 + t) := by
    have hexp : 1 + 3 * t ≤ 𝒿        (3 * t) := by linarith [ė                   (3 * t)]
    have hmul : 1 + t ≤ (1 - t) * 𝒿        (3 * t) := by
      have h1 : (1 - t) * (1 + 3 * t) ≤ (1 - t) * 𝒿        (3 * t) :=
        mul_le_mul_of_nonneg_left hexp (by linarith)
      nlinarith
    rw [ē           , le_div_iff₀ (by linarith), inv_mul_le_iff₀ (𝓽            _)]
    linarith
  have hexp_pow : 𝒿        (-(3 * (k : ℝ))) = (𝒿        (-(3 * t))) ^ (k * n ^ 2) := by
    rw [← Ĕ               ]
    congr 1
    have hn2_ne : ((n : ℝ) ^ 2) ≠ 0 := ne_of_gt (sq_pos_of_pos hn_pos)
    push_cast
    dsimp only [t]
    field_simp [hn2_ne]
  rw [hexp_pow]
  exact pow_le_pow_left₀ (𝓽            _).le hstep (k * n ^ 2)

/-- Continuity of `polyEval c` on `UnitaryTuple k n`. -/
private lemma continuous_polyEval {k n : ℕ} (c : OMA.S_mo_414937.Polynomial k) :
    Continuous (fun A : OMA.S_mo_414937.UnitaryTuple k n => OMA.S_mo_414937.polyEval c A) := by
  have hword : ∀ w : OMA.S_mo_414937.Word k,
      Continuous (fun A : OMA.S_mo_414937.UnitaryTuple k n => OMA.S_mo_414937.wordEval w A) := by
    intro w
    suffices ∀ l : List (Fin k × Bool),
        Continuous (fun A : OMA.S_mo_414937.UnitaryTuple k n =>
          OMA.S_mo_414937.wordEval (FreeMonoid.ofList l) A) by
      simpa using this (FreeMonoid.toList w)
    intro l
    induction l with
    | nil =>
        have : (fun A : OMA.S_mo_414937.UnitaryTuple k n =>
            OMA.S_mo_414937.wordEval (FreeMonoid.ofList []) A) = fun _ => 1 := by
          ext A i j; simp [OMA.S_mo_414937.wordEval]
        rw [this]; exact continuous_const
    | cons t l ih =>
        rcases t with ⟨j, b⟩
        have heq : (fun A : OMA.S_mo_414937.UnitaryTuple k n =>
            OMA.S_mo_414937.wordEval (FreeMonoid.ofList ((j, b) :: l)) A) =
            fun A => (if b then ((A j)⁻¹ : 𝒞                   (Fin n) ℂ).1 else (A j).1) *
              OMA.S_mo_414937.wordEval (FreeMonoid.ofList l) A := by
          ext A i j'
          change (FreeMonoid.lift (fun t : Fin k × Bool => if t.2 then (A t.1)⁻¹ else A t.1)
            (FreeMonoid.of (j, b) * FreeMonoid.ofList l)).val i j' = _
          rw [map_mul, FreeMonoid.lift_eval_of]
          cases b <;> rfl
        rw [heq]
        refine Continuous.mul ?_ ih
        cases b
        · simp only [𝔊                 , ↓reduceIte]
          exact continuous_subtype_val.comp (continuous_apply j)
        · simp only [↓reduceIte]
          exact continuous_subtype_val.comp (continuous_inv.comp (continuous_apply j))
  unfold OMA.S_mo_414937.polyEval
  simp only [Finsupp.sum]
  exact continuous_finsetSum _ fun w _ => Continuous.const_smul (hword w) (c.coeff w : ℂ)

/-- Main quantitative theorem for `mo-414937`. -/
private theorem main_proof :
    ∀ (k : ℕ) (c : OMA.S_mo_414937.Polynomial k), c ≠ 0 →
      (∀ w ∈ c.coeff.support, 0 < c.coeff w) →
      ∀ (μ : (n : ℕ) → Measure (OMA.S_mo_414937.UnitaryTuple k n)),
        (∀ n, IsProbabilityMeasure (μ n)) →
        (∀ n, Measure.IsMulLeftInvariant (μ n)) →
        Tendsto (fun n => μ n {A | ((2 : ℝ) ^ (n ^ 2))⁻¹ ≤
          ‖(OMA.S_mo_414937.polyEval c A).det‖}) atTop (𝓝 1) := by
  intro k c hc_ne hc_pos μ hprob hinv
  have hsupp_ne : c.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    intro h0
    apply hc_ne
    exact MonoidAlgebra.ext (Finsupp.ext fun w => by simpa using congr_fun (congr_arg DFunLike.coe h0) w)
  obtain ⟨w₀, hw₀⟩ := hsupp_ne
  set S : ℝ := ∑ w ∈ c.coeff.support, c.coeff w
  have hc₀_pos : 0 < c.coeff w₀ := hc_pos w₀ hw₀
  have hS_pos : 0 < S :=
    lt_of_lt_of_le hc₀_pos (𝓌                    (fun w hw => (hc_pos w hw).le) hw₀)
  set D : ℕ := 𝓣            (LinIdx c) + (FreeMonoid.toList w₀).length
  -- Define the explicit real upper bound `B(n)` tending to `0` as `n → ∞`
  let B : ℕ → ℝ := fun n =>
    𝒿        (3 * (k : ℝ)) *
      ((n : ℝ) * (𝒥        S - 𝒥        (c.coeff w₀)) + 2 * (D : ℝ) * (n : ℝ) * 𝒥        (n : ℝ)) /
      ((n : ℝ) * 𝒥        S + ((n : ℝ) ^ 2) * 𝒥        2)
  have hB_tendsto : Tendsto B atTop (𝓝 0) := by
    have hlog2 : 0 < 𝒥        2 := 𝕆            one_lt_two
    have hnum_tendsto : Tendsto (fun n : ℕ =>
        𝒿        (3 * (k : ℝ)) *
          ((𝒥        S - 𝒥        (c.coeff w₀)) / (n : ℝ) +
            2 * (D : ℝ) * (𝒥        (n : ℝ) / (n : ℝ)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (𝒥        S - 𝒥        (c.coeff w₀)) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      have hlog_div : Tendsto (fun n : ℕ => 𝒥        (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun n : ℕ => 2 / 𝓔         (n : ℝ)) ?_ ?_
        · filter_upwards [𝓘                          1] with n hn
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hpos : (0 : ℝ) < (n : ℝ) := by linarith
          have hsq_pos : 0 < 𝓔         (n : ℝ) := ĉ.mpr             hpos
          have hlog_nn : 0 ≤ 𝒥        (n : ℝ) := 𝔹               hn1
          rw [𝓐               , abs_of_nonneg (div_nonneg hlog_nn hpos.le)]
          have hlog_le : 𝒥        (n : ℝ) ≤ 2 * 𝓔         (n : ℝ) := by
            have h2 : 𝒥        (n : ℝ) = 2 * 𝒥        (𝓔         (n : ℝ)) := by
              rw [Ď             hpos.le]; ring
            rw [h2]
            have hle := đ                          hsq_pos
            linarith
          calc 𝒥        (n : ℝ) / (n : ℝ)
              ≤ (2 * 𝓔         (n : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right hlog_le hpos.le
            _ = 2 / 𝓔         (n : ℝ) := by
                  have hsq : (n : ℝ) = 𝓔         (n : ℝ) * 𝓔         (n : ℝ) :=
                    (Č                  hpos.le).symm
                  conv_lhs => arg 2; rw [hsq]
                  exact mul_div_mul_right 2 (𝓔         (n : ℝ)) hsq_pos.ne'
        · have hsqrt : Tendsto (fun n : ℕ => 𝓔         (n : ℝ)) atTop atTop := by
            rw [Ą                         ]
            intro M
            refine ⟨Nat.ceil ((max M 0) ^ 2), fun n hn => ?_⟩
            have h1 : (max M 0) ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
            have h2 : max M 0 ≤ 𝓔         (n : ℝ) := by
              rw [← Ĉ            (le_max_right M 0)]
              exact Ċ                 h1
            exact (le_max_left M 0).trans h2
          simpa using tendsto_const_nhds.div_atTop hsqrt
      have h2 : Tendsto (fun n : ℕ => 2 * (D : ℝ) * (𝒥        (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
        simpa using hlog_div.const_mul (2 * (D : ℝ))
      simpa using (h1.add h2).const_mul (𝒿        (3 * (k : ℝ)))
    have hden_tendsto : Tendsto (fun n : ℕ => 𝒥        S / (n : ℝ) + 𝒥        2) atTop (𝓝 (𝒥        2)) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (𝒥        S)).add tendsto_const_nhds
    have hdiv : Tendsto (fun n : ℕ =>
        (𝒿        (3 * (k : ℝ)) *
          ((𝒥        S - 𝒥        (c.coeff w₀)) / (n : ℝ) +
            2 * (D : ℝ) * (𝒥        (n : ℝ) / (n : ℝ)))) /
        (𝒥        S / (n : ℝ) + 𝒥        2)) atTop (𝓝 (0 / 𝒥        2)) :=
      hnum_tendsto.div hden_tendsto hlog2.ne'
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [𝓘                          1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [B]
    field_simp [hn_ne]
  -- Show eventually `μ n {bad} ≤ ENNReal.ofReal (B n)`
  have hbad_le : ∀ᶠ n : ℕ in atTop,
      μ n {A | ‖(OMA.S_mo_414937.polyEval c A).det‖ < ((2 : ℝ) ^ (n ^ 2))⁻¹} ≤
        𝒢              (B n) := by
    have hden_pos_ev : ∀ᶠ n : ℕ in atTop,
        0 < (n : ℝ) * 𝒥        S + ((n : ℝ) ^ 2) * 𝒥        2 := by
      have hlog2 : 0 < 𝒥        2 := 𝕆            one_lt_two
      have hlim : Tendsto (fun n : ℕ => 𝒥        S / (n : ℝ) + 𝒥        2) atTop (𝓝 (𝒥        2)) := by
        simpa using (tendsto_const_div_atTop_nhds_zero_nat (𝒥        S)).add tendsto_const_nhds
      filter_upwards [𝓘                          1,
        hlim.eventually (Ioi_mem_nhds (half_lt_self hlog2))] with n hn hpos
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have h1 : (n : ℝ) * 𝒥        S + ((n : ℝ) ^ 2) * 𝒥        2 =
          ((n : ℝ) ^ 2) * (𝒥        S / (n : ℝ) + 𝒥        2) := by
        field_simp [hn_pos.ne']
      rw [h1]
      exact mul_pos (sq_pos_of_pos hn_pos) (lt_trans (half_pos hlog2) hpos)
    filter_upwards [𝓘                          2, hden_pos_ev] with n hn hden_pos
    have : IsProbabilityMeasure (μ n) := hprob n
    have : Measure.IsMulLeftInvariant (μ n) := hinv n
    have : BorelSpace (OMA.S_mo_414937.UnitaryTuple k n) := ⟨rfl⟩
    set r : ℝ := ((n : ℝ) ^ 2)⁻¹
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hr0 : 0 < r := inv_pos.mpr (sq_pos_of_pos hn_pos)
    have hr1 : r < 1 := by
      have : (1 : ℝ) < (n : ℝ) ^ 2 := by
        have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      exact inv_lt_one_of_one_lt₀ this
    -- Nonnegative `ENNReal` log-deficit function `G`
    let G : OMA.S_mo_414937.UnitaryTuple k n → ENNReal := fun V =>
      if (OMA.S_mo_414937.polyEval c V).det = 0 then ⊤
      else 𝒢              ((n : ℝ) * 𝒥        S - 𝒥        ‖(OMA.S_mo_414937.polyEval c V).det‖)
    have hdet_cont : Continuous (fun V : OMA.S_mo_414937.UnitaryTuple k n =>
        (OMA.S_mo_414937.polyEval c V).det) :=
      continuous_matrix_det.comp (continuous_polyEval c)
    have hG_meas : Measurable G := by
      refine Measurable.ite (isClosed_eq hdet_cont continuous_const).measurableSet measurable_const ?_
      exact 𝓲.comp                        
        (measurable_const.sub (č.comp                   hdet_cont.norm.measurable))
    -- Bound `∫⁻ V, G V ∂(μ n)` via Möbius Jacobian + scalar-unitary invariance + Tonelli + 1D Jensen
    let boundR : ℝ :=
      (n : ℝ) * (𝒥        S - 𝒥        (c.coeff w₀)) + 2 * (D : ℝ) * (n : ℝ) * 𝒥        (n : ℝ)
    -- Step A: For each fixed `U`, `(2π)⁻¹ * ∫⁻ θ in Ioc 0 (2π), G(φ_r(e^{iθ} U)) ≤ ENNReal.ofReal boundR`
    have hjensen_U : ∀ U : OMA.S_mo_414937.UnitaryTuple k n,
        (𝒢              (2 * Real.pi))⁻¹ *
          ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
            G (fun j => mobiusUnitary r hr0.le hr1
              (scalarUnitary (circleMap 0 1 θ) (by simp [circleMap]) * U j)) ∂volume ≤
          𝒢              boundR := by
      intro U
      let hU : ℂ → ℂ := fun z => (linMat c (fun j => mobiusMat r (z • (U j).1))).det
      have hU_an : AnalyticOnNhd ℂ hU (Metric.closedBall 0 1) :=
        analyticOnNhd_linMat_mobius c hr0 hr1 U
      have hU0_ge : (c.coeff w₀ * r ^ D) ^ n ≤ ‖hU 0‖ := by
        simpa [hU, D] using norm_linMat_mobius_zero_ge c hc_pos hw₀ hr0 hr1 U
      have hU0_pos : 0 < ‖hU 0‖ := lt_of_lt_of_le (by positivity) hU0_ge
      have hU0_ne : hU 0 ≠ 0 := norm_pos_iff.mp hU0_pos
      have hj : 𝒥        ‖hU 0‖ ≤ 𝔅                  (fun z => 𝒥        ‖hU z‖) 0 1 :=
        log_norm_le_circleAverage hU_an hU0_ne
      have hint_log : CircleIntegrable (fun z => 𝒥        ‖hU z‖) 0 1 :=
        ((by simpa using hU_an : AnalyticOnNhd ℂ hU (Metric.closedBall 0 |(1 : ℝ)|)).mono
          Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
      have hae_ne : ∀ᵐ θ : ℝ ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)), hU (circleMap 0 1 θ) ≠ 0 :=
        ae_ne_zero_on_circle hU_an hU0_ne
      -- On `(0, 2π]`, `G(φ_r(e^{iθ} U)) = ENNReal.ofReal (n log S - log ‖hU(e^{iθ})‖)` a.e.
      have hae_G :
          (fun θ : ℝ => G (fun j => mobiusUnitary r hr0.le hr1
            (scalarUnitary (circleMap 0 1 θ) (by simp [circleMap]) * U j))) =ᵐ[volume.restrict (Set.Ioc 0 (2 * Real.pi))]
          (fun θ : ℝ => 𝒢              ((n : ℝ) * 𝒥        S - 𝒥        ‖hU (circleMap 0 1 θ)‖)) := by
        filter_upwards [hae_ne] with θ hne
        have hnorm_eq : ‖hU (circleMap 0 1 θ)‖ =
            ‖(OMA.S_mo_414937.polyEval c (fun j => mobiusUnitary r hr0.le hr1
              (scalarUnitary (circleMap 0 1 θ) (by simp [circleMap]) * U j))).det‖ :=
          norm_linMat_mobius_on_sphere c hr0.le hr1 U (by simp [circleMap])
        have hdet_ne : (OMA.S_mo_414937.polyEval c (fun j => mobiusUnitary r hr0.le hr1
            (scalarUnitary (circleMap 0 1 θ) (by simp [circleMap]) * U j))).det ≠ 0 := by
          intro h0
          rw [h0, norm_zero] at hnorm_eq
          exact hne (norm_eq_zero.mp hnorm_eq)
        simp [G, hdet_ne, hnorm_eq]
      rw [lintegral_congr_ae hae_G]
      -- Connect `∫⁻ ENNReal.ofReal (n log S - log ‖hU‖)` to `ENNReal.ofReal (∫ (n log S - log ‖hU‖))`
      have hnonneg : ∀ θ ∈ Set.Ioc 0 (2 * Real.pi),
          hU (circleMap 0 1 θ) ≠ 0 → 0 ≤ (n : ℝ) * 𝒥        S - 𝒥        ‖hU (circleMap 0 1 θ)‖ := by
        intro θ _ hne
        have hle := norm_det_polyEval_le c hc_pos (fun j => mobiusUnitary r hr0.le hr1
          (scalarUnitary (circleMap 0 1 θ) (by simp [circleMap]) * U j))
        rw [← norm_linMat_mobius_on_sphere c hr0.le hr1 U (by simp [circleMap])] at hle
        have hlog : 𝒥        ‖hU (circleMap 0 1 θ)‖ ≤ (n : ℝ) * 𝒥        S := by
          calc 𝒥        ‖hU (circleMap 0 1 θ)‖
              ≤ 𝒥        (S ^ n) := 𝔾               (norm_pos_iff.mpr hne) hle
            _ = (n : ℝ) * 𝒥        S := 𝓼            S n
        linarith
      have hint_sub : IntegrableOn (fun θ : ℝ => (n : ℝ) * 𝒥        S - 𝒥        ‖hU (circleMap 0 1 θ)‖)
          (Set.Ioc 0 (2 * Real.pi)) volume := by
        have hint_Ioc : IntegrableOn (fun θ : ℝ => 𝒥        ‖hU (circleMap 0 1 θ)‖)
            (Set.Ioc 0 (2 * Real.pi)) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le 𝓎.le              ).mp hint_log
        exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).sub hint_Ioc
      have hae_nn : ∀ᵐ θ : ℝ ∂volume.restrict (Set.Ioc 0 (2 * Real.pi)),
          0 ≤ (n : ℝ) * 𝒥        S - 𝒥        ‖hU (circleMap 0 1 θ)‖ := by
        filter_upwards [hae_ne, ae_restrict_mem measurableSet_Ioc] with θ hne hθ
        exact hnonneg θ hθ hne
      rw [← ofReal_integral_eq_lintegral_ofReal hint_sub hae_nn]
      rw [← 𝔏                         𝓎              ,
        ← 𝓈                  (inv_nonneg.mpr 𝓎.le              )]
      refine 𝓶                        ?_
      have hint_eq : (2 * Real.pi)⁻¹ *
          ∫ θ in Set.Ioc 0 (2 * Real.pi),
            ((n : ℝ) * 𝒥        S - 𝒥        ‖hU (circleMap 0 1 θ)‖) ∂volume =
          (n : ℝ) * 𝒥        S - 𝔅                  (fun z => 𝒥        ‖hU z‖) 0 1 := by
        rw [Ė                     , smul_eq_mul, intervalIntegral.integral_of_le 𝓎.le              ]
        have hint_Ioc : IntegrableOn (fun θ : ℝ => 𝒥        ‖hU (circleMap 0 1 θ)‖)
            (Set.Ioc 0 (2 * Real.pi)) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le 𝓎.le              ).mp hint_log
        have hconst : IntegrableOn (fun _ : ℝ => (n : ℝ) * 𝒥        S)
            (Set.Ioc 0 (2 * Real.pi)) volume :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        rw [integral_sub hconst hint_Ioc,
          setIntegral_const, smul_eq_mul, Ć                          𝓎.le              , sub_zero,
          mul_sub, ← mul_assoc, inv_mul_cancel₀ 𝓎.ne'              , one_mul]
      rw [hint_eq]
      have hlog0 : (n : ℝ) * 𝒥        (c.coeff w₀) - 2 * (D : ℝ) * (n : ℝ) * 𝒥        (n : ℝ) ≤
          𝒥        ‖hU 0‖ := by
        have h1 : 𝒥        ((c.coeff w₀ * r ^ D) ^ n) ≤ 𝒥        ‖hU 0‖ :=
          𝔾               (by positivity) hU0_ge
        rw [𝓼           , ď            hc₀_pos.ne' (pow_ne_zero D hr0.ne'),
          𝓼           , 𝕊           , 𝓼           ] at h1
        push_cast at h1
        calc (n : ℝ) * 𝒥        (c.coeff w₀) - 2 * (D : ℝ) * (n : ℝ) * 𝒥        (n : ℝ)
            = (n : ℝ) * (𝒥        (c.coeff w₀) + (D : ℝ) * -(2 * 𝒥        (n : ℝ))) := by ring
          _ ≤ 𝒥        ‖hU 0‖ := h1
      dsimp only [boundR]
      linarith
    -- Step B: Average `hjensen_U` over `μ n` and swap integrals via `ENNReal` Tonelli
    have hmean_G :
        𝒢              (𝒿        (-(3 * (k : ℝ)))) * ∫⁻ V, G V ∂(μ n) ≤ 𝒢              boundR := by
      have hstep1 : 𝒢              (𝒿        (-(3 * (k : ℝ)))) * ∫⁻ V, G V ∂(μ n) ≤
          ∫⁻ U, G (fun j => mobiusUnitary r hr0.le hr1 (U j)) ∂(μ n) := by
        calc 𝒢              (𝒿        (-(3 * (k : ℝ)))) * ∫⁻ V, G V ∂(μ n)
            ≤ 𝒢              (((1 - r) / (1 + r)) ^ (k * n ^ 2)) * ∫⁻ V, G V ∂(μ n) := by
                gcongr
                exact exp_neg_three_mul_le hn
          _ ≤ ∫⁻ U, G (fun j => mobiusUnitary r hr0.le hr1 (U j)) ∂(μ n) :=
                lintegral_mobius_ge_haar hr0.le hr1 (μ n) hG_meas
      -- Rewrite RHS as average over `θ ∈ (0, 2π]` using left-invariance under `scalarUnitary (circleMap 0 1 θ)`
      have hrot_inv : ∀ θ : ℝ,
          ∫⁻ U, G (fun j => mobiusUnitary r hr0.le hr1 (U j)) ∂(μ n) =
          ∫⁻ U, G (fun j => mobiusUnitary r hr0.le hr1
            (scalarUnitary (circleMap 0 1 θ) (by simp [circleMap]) * U j)) ∂(μ n) := by
        intro θ
        let Sθ : OMA.S_mo_414937.UnitaryTuple k n :=
          fun _ => scalarUnitary (circleMap 0 1 θ) (by simp [circleMap])
        have hmap_eq : Measure.map (Sθ * ·) (μ n) = μ n :=
          Measure.IsMulLeftInvariant.map_mul_left_eq_self Sθ
        have hcont_m : Continuous (fun U : OMA.S_mo_414937.UnitaryTuple k n =>
            fun j => mobiusUnitary r hr0.le hr1 (U j)) :=
          continuous_pi fun j => (mobiusUnitary_continuous r hr0.le hr1).comp (continuous_apply j)
        have hmeas_Gm : Measurable (fun U : OMA.S_mo_414937.UnitaryTuple k n =>
            G (fun j => mobiusUnitary r hr0.le hr1 (U j))) := hG_meas.comp hcont_m.measurable
        conv_lhs => rw [← hmap_eq]
        rw [lintegral_map hmeas_Gm (continuous_const_mul Sθ).measurable]
        rfl
      have havg_eq :
          ∫⁻ U, G (fun j => mobiusUnitary r hr0.le hr1 (U j)) ∂(μ n) =
          (𝒢              (2 * Real.pi))⁻¹ *
            ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
              (∫⁻ U, G (fun j => mobiusUnitary r hr0.le hr1
                (scalarUnitary (circleMap 0 1 θ) (by simp [circleMap]) * U j)) ∂(μ n)) ∂volume := by
        simp_rw [← hrot_inv]
        rw [setLIntegral_const, ć              , sub_zero,
          mul_comm _ (𝒢              (2 * Real.pi)), ← mul_assoc,
          𝓹                      (𝔃.mpr                  𝓎              ).ne' 𝔚                    ,
          one_mul]
      have hjoint_meas : Measurable (fun p : ℝ × OMA.S_mo_414937.UnitaryTuple k n =>
          G (fun j => mobiusUnitary r hr0.le hr1
            (scalarUnitary (circleMap 0 1 p.1) (by simp [circleMap]) * p.2 j))) := by
        refine hG_meas.comp (Continuous.measurable ?_)
        refine continuous_pi fun j => (mobiusUnitary_continuous r hr0.le hr1).comp ?_
        have hsc : Continuous (fun θ : ℝ => scalarUnitary (n := n) (circleMap 0 1 θ) (by simp [circleMap])) := by
          refine Continuous.subtype_mk ?_ _
          exact Continuous.smul (continuous_circleMap 0 1) continuous_const
        exact (hsc.comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)
      have htonelli :
          ∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
            (∫⁻ U, G (fun j => mobiusUnitary r hr0.le hr1
              (scalarUnitary (circleMap 0 1 θ) (by simp [circleMap]) * U j)) ∂(μ n)) ∂volume =
          ∫⁻ U,
            (∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
              G (fun j => mobiusUnitary r hr0.le hr1
                (scalarUnitary (circleMap 0 1 θ) (by simp [circleMap]) * U j)) ∂volume) ∂(μ n) :=
        lintegral_lintegral_swap hjoint_meas.aemeasurable
      calc 𝒢              (𝒿        (-(3 * (k : ℝ)))) * ∫⁻ V, G V ∂(μ n)
          ≤ ∫⁻ U, G (fun j => mobiusUnitary r hr0.le hr1 (U j)) ∂(μ n) := hstep1
        _ = (𝒢              (2 * Real.pi))⁻¹ *
              ∫⁻ U, (∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
                G (fun j => mobiusUnitary r hr0.le hr1
                  (scalarUnitary (circleMap 0 1 θ) (by simp [circleMap]) * U j)) ∂volume) ∂(μ n) := by
            rw [havg_eq, htonelli]
        _ = ∫⁻ U, (𝒢              (2 * Real.pi))⁻¹ *
              (∫⁻ θ in Set.Ioc 0 (2 * Real.pi),
                G (fun j => mobiusUnitary r hr0.le hr1
                  (scalarUnitary (circleMap 0 1 θ) (by simp [circleMap]) * U j)) ∂volume) ∂(μ n) := by
            rw [lintegral_const_mul _ hjoint_meas.lintegral_prod_left']
        _ ≤ ∫⁻ _, 𝒢              boundR ∂(μ n) := lintegral_mono hjensen_U
        _ = 𝒢              boundR := by simp
    -- Step C: Apply `ENNReal` Markov on the bad set `{V | ‖det‖ < (2 ^ (n^2))⁻¹}`
    set thresh : ℝ := (n : ℝ) * 𝒥        S + ((n : ℝ) ^ 2) * 𝒥        2
    have hsub_bad : {A : OMA.S_mo_414937.UnitaryTuple k n |
        ‖(OMA.S_mo_414937.polyEval c A).det‖ < ((2 : ℝ) ^ (n ^ 2))⁻¹} ⊆
        {A | 𝒢              thresh ≤ G A} := by
      intro A hA
      change 𝒢              thresh ≤ G A
      dsimp only [G]
      by_cases h0 : (OMA.S_mo_414937.polyEval c A).det = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        refine 𝓶                        ?_
        have hpos_det : 0 < ‖(OMA.S_mo_414937.polyEval c A).det‖ := norm_pos_iff.mpr h0
        have hlog_lt : 𝒥        ‖(OMA.S_mo_414937.polyEval c A).det‖ <
            -(((n : ℝ) ^ 2) * 𝒥        2) := by
          have h1 := Đ               hpos_det hA
          rw [𝕊           , 𝓼           ] at h1
          simpa using h1
        dsimp only [thresh]
        linarith
    have hmarkov : 𝒢              thresh *
        μ n {A | ‖(OMA.S_mo_414937.polyEval c A).det‖ < ((2 : ℝ) ^ (n ^ 2))⁻¹} ≤
        ∫⁻ V, G V ∂(μ n) := by
      calc 𝒢              thresh *
            μ n {A | ‖(OMA.S_mo_414937.polyEval c A).det‖ < ((2 : ℝ) ^ (n ^ 2))⁻¹}
          ≤ 𝒢              thresh * μ n {A | 𝒢              thresh ≤ G A} := by
              gcongr
        _ ≤ ∫⁻ V, G V ∂(μ n) := mul_meas_ge_le_lintegral₀ hG_meas.aemeasurable _
    have hG_le : ∫⁻ V, G V ∂(μ n) ≤ 𝒢              (𝒿        (3 * (k : ℝ)) * boundR) := by
      have hmul : 𝒢              (𝒿        (3 * (k : ℝ))) *
          (𝒢              (𝒿        (-(3 * (k : ℝ)))) * ∫⁻ V, G V ∂(μ n)) ≤
          𝒢              (𝒿        (3 * (k : ℝ))) * 𝒢              boundR := by gcongr
      rw [← mul_assoc, ← 𝓈                  (𝓽            _).le, ← ĕ           , add_neg_cancel,
        Ē            , 𝔩                 , one_mul] at hmul
      by_cases hb : 0 ≤ boundR
      · rwa [← 𝓈                  (𝓽            _).le] at hmul
      · have hbn : boundR ≤ 0 := le_of_not_ge hb
        have h0 : 𝒢              boundR = 0 := 𝔐                        hbn
        have h0' : 𝒢              (𝒿        (3 * (k : ℝ)) * boundR) = 0 :=
          𝔐                        (mul_nonpos_of_nonneg_of_nonpos (𝓽            _).le hbn)
        rw [h0, mul_zero] at hmul
        rw [h0']
        exact hmul
    have hfinal : μ n {A | ‖(OMA.S_mo_414937.polyEval c A).det‖ < ((2 : ℝ) ^ (n ^ 2))⁻¹} ≤
        𝒢              (𝒿        (3 * (k : ℝ)) * boundR / thresh) := by
      have h1 : 𝒢              thresh *
          μ n {A | ‖(OMA.S_mo_414937.polyEval c A).det‖ < ((2 : ℝ) ^ (n ^ 2))⁻¹} ≤
          𝒢              (𝒿        (3 * (k : ℝ)) * boundR) := hmarkov.trans hG_le
      have hth_pos : 0 < 𝒢              thresh := 𝔃.mpr                  hden_pos
      calc μ n {A | ‖(OMA.S_mo_414937.polyEval c A).det‖ < ((2 : ℝ) ^ (n ^ 2))⁻¹}
          = (𝒢              thresh)⁻¹ * (𝒢              thresh *
              μ n {A | ‖(OMA.S_mo_414937.polyEval c A).det‖ < ((2 : ℝ) ^ (n ^ 2))⁻¹}) := by
            rw [← mul_assoc, 𝓹                      hth_pos.ne' 𝔚                    , one_mul]
        _ ≤ (𝒢              thresh)⁻¹ * 𝒢              (𝒿        (3 * (k : ℝ)) * boundR) := by
            gcongr
        _ = 𝒢              (𝒿        (3 * (k : ℝ)) * boundR / thresh) := by
            rw [← 𝔏                         hden_pos,
              ← 𝓈                  (inv_nonneg.mpr hden_pos.le), mul_comm thresh⁻¹, div_eq_mul_inv]
    exact hfinal
  -- Deduce `μ n {good} → 1` via squeeze against `1 - ENNReal.ofReal (B n)`
  have hbad_zero : Tendsto (fun n => μ n {A | ‖(OMA.S_mo_414937.polyEval c A).det‖ <
      ((2 : ℝ) ^ (n ^ 2))⁻¹}) atTop (𝓝 0) := by
    have hofB : Tendsto (fun n => 𝒢              (B n)) atTop (𝓝 0) := by
      have h1 : Tendsto (𝒢              ∘ B) atTop (𝓝 (𝒢              0)) :=
        (𝕨.tendsto                         0).comp hB_tendsto
      simpa only [𝕡                , 𝕦                  ] using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hofB
      (Filter.Eventually.of_forall fun _ => bot_le) hbad_le
  have hgood_eq : ∀ n : ℕ,
      μ n {A | ((2 : ℝ) ^ (n ^ 2))⁻¹ ≤ ‖(OMA.S_mo_414937.polyEval c A).det‖} =
      1 - μ n {A | ‖(OMA.S_mo_414937.polyEval c A).det‖ < ((2 : ℝ) ^ (n ^ 2))⁻¹} := by
    intro n
    have : IsProbabilityMeasure (μ n) := hprob n
    have : BorelSpace (OMA.S_mo_414937.UnitaryTuple k n) := ⟨rfl⟩
    have hdet_cont : Continuous (fun V : OMA.S_mo_414937.UnitaryTuple k n =>
        (OMA.S_mo_414937.polyEval c V).det) :=
      continuous_matrix_det.comp (continuous_polyEval c)
    have hmeas_bad : MeasurableSet
        {A : OMA.S_mo_414937.UnitaryTuple k n |
          ‖(OMA.S_mo_414937.polyEval c A).det‖ < ((2 : ℝ) ^ (n ^ 2))⁻¹} :=
      (isOpen_lt hdet_cont.norm continuous_const).measurableSet
    have hcompl :
        {A : OMA.S_mo_414937.UnitaryTuple k n |
          ((2 : ℝ) ^ (n ^ 2))⁻¹ ≤ ‖(OMA.S_mo_414937.polyEval c A).det‖} =
        {A : OMA.S_mo_414937.UnitaryTuple k n |
          ‖(OMA.S_mo_414937.polyEval c A).det‖ < ((2 : ℝ) ^ (n ^ 2))⁻¹}ᶜ := by
      ext A; simp [not_lt]
    rw [hcompl, prob_compl_eq_one_sub hmeas_bad]
  simp_rw [hgood_eq]
  have hsub : Tendsto (fun n => (1 : ENNReal) -
      μ n {A | ‖(OMA.S_mo_414937.polyEval c A).det‖ < ((2 : ℝ) ^ (n ^ 2))⁻¹})
      atTop (𝓝 ((1 : ENNReal) - 0)) :=
    ENNReal.Tendsto.sub tendsto_const_nhds hbad_zero (Or.inl 𝕥                 )
  simpa using hsub

end MainProof

end MO414937

theorem OMA.solution : type_of% @OMA.S_mo_414937.main :=
  MO414937.main_proof
