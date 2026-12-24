import OMAStatements.S_mo_405241
open Complex renaming normSq_eq_norm_sq → 𝓗,ofReal_re → 𝓨,norm_real → 𝓴,mul_conj → 𝓷,norm_natCast → 𝓸,re_sum → 𝔀,ofReal_sin → 𝔂,ofReal_cos → 𝔃,exp_mul_I → 𝔈,re_le_norm → 𝔣,norm_two → 𝔧,re → 𝔸,norm_I → 𝔾,exp → 𝕊,conj_ofReal → 𝕓,ofReal_sum → 𝕚,ofReal_im → 𝕛,star_def → 𝕤,exp_add → 𝕪,conj_re → 𝕫,conjCLE → 𝕬,I_re → 𝕽,I_im → 𝕾,sub_re → 𝖗,sub_im → 𝖘,real_smul → 𝖙,one_re → 𝖚,one_im → 𝖛,ofReal_zero → 𝖜,ofReal_sub → 𝖝,ofReal_pow → 𝖞,ofReal_one → 𝖟,ofReal_ofNat → Ā,ofReal_mul → ā,ofReal_div → Ă,ofRealCLM → ă,norm_mul → Ą,norm_exp_ofReal_mul_I → ą,normSq_apply → Ć,normSq_add_mul_I → ć,mul_re → Ĉ,mul_im → ĉ,exp_zero → Ċ,exp_int_mul_two_pi_mul_I → ċ,exp_conj → Č,conj_I → č,add_re → Ď,add_im → ď,I_sq → Đ
open Finset renaming Icc → 𝒜,mem_Icc → 𝒞,sum_congr → 𝒢,range → 𝒦,mem_filter → 𝒪,sum_le_sum → 𝒳,mem_range → 𝒷,sum_const → 𝒻,filter_subset → 𝒽,mul_sum → 𝒾,mem_product → 𝓅,card_le_card → 𝓆,mem_image → 𝓇,sum_insert → 𝓈,mem_insert → 𝓉,disjoint_left → 𝓊,sum_fiberwise_of_maps_to → 𝓑,mem_union → 𝓖,sum_add_distrib → 𝓛,sum_filter → 𝓢,sum_le_sum_of_subset_of_nonneg → 𝓣,sum_bij → 𝓩,sum_union → 𝓪,sum_sub_distrib → 𝓬,sum_nonneg → 𝓮,sum_image → 𝓰,sum_empty → 𝓱,prod_le_prod → 𝓲,single_le_sum → 𝓺,card_image_le → 𝓻,sum_comm → 𝓽,union_subset → 𝓿,min'_le → 𝔄,sum_product → 𝔇,card_range → 𝔍,mem_sigma → 𝔑,Icc_eq_empty_iff → 𝔒,mem_univ → 𝔔,sum_range_succ → 𝔗,sum_mul → 𝔛,sum_singleton → 𝔞,card_union_le → 𝔟,sum_product' → 𝔡,card_le_one → 𝔤,sum_subset → 𝔦,sum_mul_sq_le_sq_mul_sq → 𝔬,card_image_of_injective → 𝔭,sum_lt_sum_of_nonempty → 𝔲,card_union_of_disjoint → 𝔳,min'_mem → 𝔶,Icc_self → 𝔷,Ico → 𝕀,sum_range_sub' → 𝕍,mul_prod_erase → 𝕎,biUnion_subset → 𝕏,card_biUnion → 𝕘,Icc_eq_empty → 𝕙,sum_sigma' → 𝕣,sum_nbij' → 𝕨,mem_inter → 𝕩,mem_sort → 𝕲,max'_mem → 𝕳,mem_Ico → 𝕷,le_max' → 𝕸,image → 𝖁,univ → Ē,sum_range_sub → ē,sum_range_one → Ĕ,sum_pow' → ĕ,sum_neg_distrib → Ė,sum_ite_eq' → ė,sum_ite → Ę,sum_filter_add_sum_filter_not → ę,sum_eq_single → Ě,sum_biUnion → ě,prod_range_succ → Ĝ,prod_pos → ĝ,prod_nonneg → Ğ,prod_insert → ğ,prod_const_one → Ġ,one_le_prod' → ġ,not_nonempty_iff_eq_empty → Ģ,mem_of_mem_erase → ģ,mem_coe → Ĥ,mem_biUnion → ĥ,length_sort → Ħ,induction → ħ,filter_subset_filter → Ĩ,exists_ne_map_eq_of_card_lt_of_maps_to → ĩ,dvd_prod_of_mem → Ī,disjoint_iff_inter_eq_empty → ī,disjoint_biUnion_right → Ĭ,card_singleton → ĭ,card_product → Į,card_pos → į,card_insert_of_notMem → İ,card_image_of_injOn → ı,card_filter_le → Ĳ,card_eq_sum_card_fiberwise → ĳ,Icc_subset_Icc_left → Ĵ
open Fintype renaming mem_piFinset → 𝓚,piFinset → 𝓠,card_piFinset → 𝔖
open Int renaming toNat → 𝓒,toNat_of_nonneg → 𝓘,card_Icc → 𝓜,fract → 𝓡,floor → 𝓵,emod_lt_of_pos → 𝔊,emod_nonneg → 𝔚,cast_natCast → 𝔹,floor_mono → 𝕃,lt_floor_add_one → 𝕢,natAbs_natCast → 𝕰,natAbs_eq_zero → 𝕱,one_le_abs → 𝖃,natAbs_mul → 𝖄,floor_le → 𝖇
open List renaming pairwise_iff_getElem → 𝔎,mem_iff_getElem → ő,getElem_mem → Œ
open MeasureTheory renaming volume → 𝒥,IntegrableOn → 𝓭,integrable_finsetSum → 𝓯,integrable_indicator_iff → 𝔐,integral_finsetSum → 𝔘,Integrable → 𝔨,setIntegral_mono_on → 𝖈,setIntegral_le_integral → 𝖉,setIntegral_const → 𝖊,integral_indicator → 𝖋,integral_add → 𝖌,integral_Icc_eq_integral_Ioc → 𝖍,integrableOn_const → 𝖎
open Nat renaming floor → 𝒿,factorial → 𝓌,one_le_pow → 𝓎,pow_le_pow_right → 𝓓,lt_floor_add_one → 𝓔,floor_le → 𝓙,cast_nonneg → 𝓥,eq_zero_or_pos → 𝓧,mem_divisors → 𝓼,pow_log_le_self → 𝔅,lt_succ_iff → 𝔙,zero_le → 𝔢,cast_sub → 𝔯,card_Icc → 𝔰,factorial_pos → 𝔱,div_add_mod → 𝕁,mod_lt → 𝕂,floor_pos → 𝕆,lt_pow_succ_log_self → 𝕌,strong_induction_on → 𝕒,le_floor → 𝕔,cast_one → 𝕕,descFactorial_succ → 𝕗,le_ceil → 𝕝,sub_one_lt_floor → 𝕡,ceil_lt_add_one → 𝕧,log_mono_right → 𝕮,add_sub_cancel → 𝕯,lt_succ_of_le → 𝕵,descFactorial → 𝕶,le_induction → 𝕻,le_floor_iff → 𝕼,div_le_self → 𝖀,sub_self → 𝖆,mul_pos → 𝖐,sub_le → 𝖒,ceil → 𝖕
open Real renaming rpow_le_rpow_of_exponent_le → 𝒩,sqrt → 𝒬,sin → 𝒯,rpow_natCast → 𝒰,rpow_mul → 𝒱,pi_pos → 𝒲,rpow_le_rpow → 𝒴,rpow_add → 𝒵,cos → 𝒸,continuousAt_rpow_const → 𝒹,rpow_one → 𝓀,rpow_le_rpow_of_nonpos → 𝓁,rpow_pos_of_pos → 𝓂,rpow_neg → 𝓋,sin_pos_of_pos_of_lt_pi → 𝓍,mul_rpow → 𝓏,log → 𝓐,hasDerivAt_rpow_const → 𝓦,one_le_rpow → 𝓫,sin_nonneg_of_nonneg_of_le_pi → 𝓳,cos_sq_add_sin_sq → 𝓶,rpow_nonneg → 𝓹,continuous_cos → 𝔁,rpow_neg_one → 𝔏,sqrt_nonneg → 𝔓,strictMonoOn_sin → 𝔜,log_rpow → 𝔥,sq_sqrt → 𝔩,log_pos → 𝔪,sqrt_eq_rpow → 𝔫,pi_gt_three → 𝔴,norm_eq_abs → 𝔵,one_rpow → 𝕄,sin_neg → 𝕐,strictAntiOn_cos → 𝕖,norm_of_nonneg → 𝕞,log_le_log_iff → 𝕟,hasDerivAt_sin → 𝕠,rpow_one_add' → 𝕥,mul_self_sqrt → 𝕦,sqrt_lt_sqrt → 𝕭,cos_two_mul → 𝕴,sin_pi_sub → 𝕹,log_le_log → 𝕺,sin_zero → 𝖂,sqrt_sq → 𝖅,zero_rpow → Ķ,volume_real_Ioc_of_le → ķ,sqrt_pos → ĸ,sqrt_le_sqrt → Ĺ,sqrt_eq_iff_mul_self_eq → ĺ,sin_two_mul → Ļ,sin_sub → ļ,sin_pi_div_three → Ľ,sin_add_pi → ľ,rpow_zero → Ŀ,rpow_two → ŀ,rpow_lt_one → Ł,pi_lt_four → Ń,pi_lt_d2 → ń,lt_sqrt → Ņ,log_nonpos → ņ,log_le_rpow_div → Ň,inv_rpow → ň,cos_pi_sub → ŉ,cos_pi_div_three → Ŋ,cos_pi_div_four → ŋ,cos_nonneg_of_mem_Icc → Ō,cos_neg → ō,cos_le_one → Ŏ,contDiffAt_rpow_const_of_ne → ŏ,abs_sin_le_abs → Ő
open Set renaming indicator → 𝓃,indicator_nonneg → 𝓾,uIcc_of_le → 𝔉,uIcc → 𝔮


/-!
# Proof of bounded gaps for sums of real powers

For every real exponent `l > 1`, we show that there exists `d : ℕ` such that
`W l d = { x_1^l + ... + x_d^l : x_i ∈ ℕ }` has bounded gaps on `[0, ∞)`.

The proof reduces the problem via Schnirelmann density and a Cauchy-Schwarz
mean-value bound on exponential sums `∑_{1 ≤ x ≤ P} e(t x^l)`, then bounds
the `L^{2h}` moment using van der Corput's derivative tests for non-integral `l`
and Weyl's inequality with major/minor arcs for integral `l`.
-/

namespace MO405241Proof

open scoped BigOperators Classical
open OMA.S_mo_405241

/-! ## Part 1: Schnirelmann's Theorem and Additive Reduction -/

def SetAdd (A B : Set ℕ) : Set ℕ := {n | ∃ a ∈ A, ∃ b ∈ B, n = a + b}

def iterAdd (A : Set ℕ) : ℕ → Set ℕ
  | 0 => {0}
  | m + 1 => SetAdd (iterAdd A m) A

lemma zero_mem_iterAdd {A : Set ℕ} (h0 : 0 ∈ A) : ∀ m : ℕ, 0 ∈ iterAdd A m
  | 0 => rfl
  | m + 1 => ⟨0, zero_mem_iterAdd h0 m, 0, h0, rfl⟩

lemma iterAdd_add {A : Set ℕ} : ∀ m k : ℕ,
    SetAdd (iterAdd A m) (iterAdd A k) ⊆ iterAdd A (m + k) := by
  intro m k
  induction k generalizing m with
  | zero =>
    rintro n ⟨a, ha, b, hb, rfl⟩
    obtain rfl : b = 0 := hb
    simpa using ha
  | succ k ih =>
    rintro n ⟨a, ha, c, ⟨b, hb, x, hx, rfl⟩, rfl⟩
    have h1 : a + b ∈ iterAdd A (m + k) := ih m ⟨a, ha, b, hb, rfl⟩
    refine ⟨a + b, h1, x, hx, ?_⟩
    ring

lemma mem_iterAdd_iff_sum {A : Set ℕ} : ∀ m : ℕ, ∀ n : ℕ,
    n ∈ iterAdd A m ↔ ∃ x : Fin m → ℕ, (∀ i, x i ∈ A) ∧ n = ∑ i, x i := by
  intro m
  induction m with
  | zero =>
    intro n
    simp [iterAdd]
  | succ m ih =>
    intro n
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (ih a).mp ha
      refine ⟨Fin.snoc x b, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [Fin.snoc_last] using hb
        · simpa [Fin.snoc_castSucc] using hx j
      · simp [Fin.sum_univ_castSucc]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨∑ i : Fin m, x i.castSucc, (ih _).mpr ⟨fun i => x i.castSucc, fun i => hx _, rfl⟩,
        x (Fin.last m), hx _, ?_⟩
      simp [Fin.sum_univ_castSucc]

noncomputable def countPos (A : Set ℕ) (n : ℕ) : ℕ :=
  ((𝒜          1 n).filter (fun k => k ∈ A)).card

def HasPosDensity (A : Set ℕ) (α : ℝ) : Prop :=
  0 ∈ A ∧ 0 < α ∧ α ≤ 1 ∧ ∀ n : ℕ, 1 ≤ n → α * (n : ℝ) ≤ (countPos A n : ℝ)

lemma countPos_le (A : Set ℕ) (n : ℕ) : countPos A n ≤ n := by
  calc countPos A n
      ≤ (𝒜          1 n).card := Ĳ                     _ _
    _ = n := by simp

lemma countPos_mono_set {A B : Set ℕ} (hAB : A ⊆ B) (n : ℕ) : countPos A n ≤ countPos B n := by
  apply 𝓆                  
  intro x hx
  simp only [𝒪                , 𝒞             ] at hx ⊢
  exact ⟨hx.1, hAB hx.2⟩

/-- Schnirelmann's inequality for positive density sets containing `0`. -/
lemma schnirelmann_ineq {A B : Set ℕ} {α β : ℝ}
    (hA0 : 0 ∈ A) (hB0 : 0 ∈ B) (_hα0 : 0 ≤ α) (_hα1 : α ≤ 1) (_hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hA : ∀ n : ℕ, 1 ≤ n → α * (n : ℝ) ≤ (countPos A n : ℝ))
    (hB : ∀ n : ℕ, 1 ≤ n → β * (n : ℝ) ≤ (countPos B n : ℝ)) :
    ∀ n : ℕ, 1 ≤ n → (α + β - α * β) * (n : ℝ) ≤ (countPos (SetAdd A B) n : ℝ) := by
  classical
  intro n hn
  let S_A : Finset ℕ := (𝒜          1 n).filter (fun k => k ∈ A)
  let S_B : Finset ℕ := (𝒜          1 n).filter (fun k => k ∈ B)
  let S_C : Finset ℕ := (𝒜          1 n).filter (fun k => k ∈ SetAdd A B)
  change (α + β - α * β) * (n : ℝ) ≤ (S_C.card : ℝ)
  have hSA_sub : S_A ⊆ S_C := by
    intro a ha
    simp only [S_A, S_C, 𝒪                , 𝒞             ] at ha ⊢
    exact ⟨ha.1, a, ha.2, 0, hB0, (Nat.add_zero a).symm⟩
  -- Sorted elements of S_A
  let L := S_A.sort (· ≤ ·)
  have hL_len : L.length = S_A.card := Ħ                  (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) := by
    have h1 : L.Pairwise (· ≤ ·) := S_A.pairwise_sort (· ≤ ·)
    have h2 : L.Nodup := S_A.sort_nodup (· ≤ ·)
    exact (𝔎.mpr                         fun i j hi hj hij => by
      have hle := 𝔎.mp                         h1 i j hi hj hij
      have hne : L[i] ≠ L[j] := fun heq => absurd (List.Nodup.getElem_inj_iff h2 |>.mp heq) (Nat.ne_of_lt hij)
      omega)
  -- Define a_seq : ℕ → ℕ on 0..r+1
  let r := S_A.card
  let a : ℕ → ℕ := fun i =>
    if i = 0 then 0
    else if hi : i - 1 < L.length then L[i - 1]
    else n + 1
  have ha0 : a 0 = 0 := rfl
  have ha_succ : a (r + 1) = n + 1 := by
    simp [a, r, hL_len]
  have ha_mem : ∀ i, 1 ≤ i → i ≤ r → a i ∈ S_A := by
    intro i hi1 hir
    have hi' : i - 1 < L.length := by omega
    simp only [a, show i ≠ 0 by omega, ↓reduceIte, hi']
    rw [← 𝕲               (r := (· ≤ ·))]
    exact Œ                hi'
  have ha_lt : ∀ i, i ≤ r → a i < a (i + 1) := by
    intro i hir
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hr0 : r = 0
      · simp [a, r, hr0, hL_len]
      · have h1 := ha_mem 1 (by omega) (by omega)
        simp only [S_A, 𝒪                , 𝒞             ] at h1
        rw [ha0]
        exact h1.1.1
    · by_cases hir_eq : i = r
      · subst hir_eq
        have hmem := ha_mem r (by omega) le_rfl
        simp only [S_A, 𝒪                , 𝒞             ] at hmem
        rw [ha_succ]
        omega
      · have h1 : i - 1 < L.length := by omega
        have h2 : i < L.length := by omega
        have hL_pair := 𝔎.mp                         hL_sorted (i - 1) i h1 h2 (by omega)
        simp only [a, show i ≠ 0 by omega, show i + 1 ≠ 0 by omega, 𝕯                 , ↓reduceIte,
          h1, h2]
        exact hL_pair
  -- For each i < r + 1, define the gap set T i ⊆ S_C \ S_A
  let T : ℕ → Finset ℕ := fun i =>
    ((𝒜          1 (a (i + 1) - a i - 1)).filter (fun b => b ∈ B)).image (fun b => a i + b)
  have hT_sub_Ioo : ∀ i, i ≤ r → ∀ x ∈ T i, a i < x ∧ x < a (i + 1) := by
    intro i hir x hx
    simp only [T, 𝓇               , 𝒪                , 𝒞             ] at hx
    rcases hx with ⟨b, ⟨⟨hb1, hb2⟩, _⟩, rfl⟩
    have hlt := ha_lt i hir
    omega
  have hT_sub_SC : ∀ i, i ≤ r → T i ⊆ S_C := by
    intro i hir x hx
    have hIoo := hT_sub_Ioo i hir x hx
    simp only [T, 𝓇               , 𝒪                , 𝒞             ] at hx
    rcases hx with ⟨b, ⟨⟨hb1, hb2⟩, hbB⟩, rfl⟩
    simp only [S_C, 𝒪                , 𝒞             ]
    have ha_ge : 0 ≤ a i := 𝔢           _
    have ha_le : a (i + 1) ≤ n + 1 := by
      by_cases h : i = r
      · rw [h, ha_succ]
      · have hm := ha_mem (i + 1) (by omega) (by omega)
        simp only [S_A, 𝒪                , 𝒞             ] at hm
        omega
    refine ⟨⟨by omega, by omega⟩, a i, ?_, b, hbB, rfl⟩
    by_cases hi0 : i = 0
    · rw [hi0, ha0]; exact hA0
    · have hm := ha_mem i (by omega) hir
      simp only [S_A, 𝒪                , 𝒞             ] at hm
      exact hm.2
  have hT_disj_SA : ∀ i, i ≤ r → Disjoint (T i) S_A := by
    intro i hir
    rw [𝓊                   ]
    intro x hxT hxSA
    have hIoo := hT_sub_Ioo i hir x hxT
    -- x ∈ S_A implies x = a j for some 1 ≤ j ≤ r, which contradicts a i < x < a (i + 1)
    have hxL : x ∈ L := (𝕲               (r := (· ≤ ·))).mpr hxSA
    obtain ⟨idx, hidx, rfl⟩ := ő.mp                    hxL
    have hj_ge : 1 ≤ idx + 1 := by omega
    have hj_le : idx + 1 ≤ r := by omega
    have ha_eq : a (idx + 1) = L[idx] := by
      simp [a, hidx]
    rw [← ha_eq] at hIoo
    have hmono : ∀ u v, u < v → v ≤ r + 1 → a u < a v := by
      intro u v huv hv
      induction huv with
      | refl => exact ha_lt u (by omega)
      | @step m hm ih => exact lt_trans (ih (by omega)) (ha_lt m (by omega))
    rcases lt_trichotomy (idx + 1) i with h | h | h
    · exact absurd hIoo.1 (not_lt_of_gt (hmono (idx + 1) i h (by omega)))
    · rw [h] at hIoo; exact lt_irrefl _ hIoo.1
    · have : i + 1 ≤ idx + 1 := h
      rcases eq_or_lt_of_le this with h' | h'
      · rw [h'] at hIoo; exact lt_irrefl _ hIoo.2
      · exact absurd hIoo.2 (not_lt_of_gt (hmono (i + 1) (idx + 1) h' (by omega)))
  have hT_disj : (𝒦            (r + 1) : Set ℕ).PairwiseDisjoint T := by
    intro i hi j hj hij
    rw [Ĥ             , 𝒷               ] at hi hj
    change Disjoint (T i) (T j)
    rw [𝓊                   ]
    intro x hxi hxj
    have hi_oo := hT_sub_Ioo i (by omega) x hxi
    have hj_oo := hT_sub_Ioo j (by omega) x hxj
    have hmono : ∀ u v, u ≤ v → v ≤ r + 1 → a u ≤ a v := by
      intro u v huv hv
      induction huv with
      | refl => exact le_rfl
      | @step m hm ih => exact le_trans (ih (by omega)) (le_of_lt (ha_lt m (by omega)))
    rcases lt_trichotomy i j with h | h | h
    · have := hmono (i + 1) j h (by omega); omega
    · exact hij h
    · have := hmono (j + 1) i h (by omega); omega
  let U := S_A ∪ (𝒦            (r + 1)).biUnion T
  have hU_sub : U ⊆ S_C := 𝓿                   hSA_sub (𝕏.mpr                     fun i hi =>
    hT_sub_SC i (𝔙.mp               (𝒷.mp                hi)))
  have h_disj_SA_U : Disjoint S_A ((𝒦            (r + 1)).biUnion T) := by
    rw [Ĭ                            ]
    intro i hi
    exact (hT_disj_SA i (𝔙.mp               (𝒷.mp                hi))).symm
  have hcard_SC : S_C.card ≥ r + ∑ i ∈ 𝒦            (r + 1), (T i).card := by
    calc S_C.card ≥ U.card := 𝓆                   hU_sub
      _ = S_A.card + ((𝒦            (r + 1)).biUnion T).card := 𝔳                             h_disj_SA_U
      _ = r + ∑ i ∈ 𝒦            (r + 1), (T i).card := by
          rw [𝕘                   hT_disj]
  have hT_card : ∀ i, i ≤ r → β * ((a (i + 1) - a i - 1 : ℕ) : ℝ) ≤ ((T i).card : ℝ) := by
    intro i hir
    have hcard_eq : (T i).card = ((𝒜          1 (a (i + 1) - a i - 1)).filter (fun b => b ∈ B)).card :=
      𝔭                              _ (fun x y hxy => by omega)
    rw [hcard_eq]
    by_cases hgap : 1 ≤ a (i + 1) - a i - 1
    · exact hB _ hgap
    · have hg0 : a (i + 1) - a i - 1 = 0 := by omega
      simp [hg0]
  have hsum_gaps : ∑ i ∈ 𝒦            (r + 1), (a (i + 1) - a i - 1 : ℕ) = n - r := by
    have h_step : ∀ i ∈ 𝒦            (r + 1),
        ((a (i + 1) - a i - 1 : ℕ) : ℤ) = (a (i + 1) : ℤ) - (a i : ℤ) - 1 := by
      intro i hi
      have hlt := ha_lt i (𝔙.mp               (𝒷.mp                hi))
      omega
    have hr_le : r ≤ n := countPos_le A n
    zify [hr_le]
    calc ∑ i ∈ 𝒦            (r + 1), ((a (i + 1) - a i - 1 : ℕ) : ℤ)
        = ∑ i ∈ 𝒦            (r + 1), ((a (i + 1) : ℤ) - (a i : ℤ) - 1) :=
          𝒢                rfl h_step
      _ = (∑ i ∈ 𝒦            (r + 1), ((a (i + 1) : ℤ) - (a i : ℤ))) - (r + 1 : ℤ) := by
          simp [𝓬                     ]
      _ = ((a (r + 1) : ℤ) - (a 0 : ℤ)) - (r + 1 : ℤ) := by
          rw [ē                    (fun i => (a i : ℤ))]
      _ = (n : ℤ) - (r : ℤ) := by
          rw [ha_succ, ha0]
          push_cast
          ring
  have hSC_real : (r : ℝ) + β * ((n - r : ℕ) : ℝ) ≤ (S_C.card : ℝ) := by
    calc (r : ℝ) + β * ((n - r : ℕ) : ℝ)
        = (r : ℝ) + ∑ i ∈ 𝒦            (r + 1), β * ((a (i + 1) - a i - 1 : ℕ) : ℝ) := by
          rw [← 𝒾             , ← Nat.cast_sum, hsum_gaps]
      _ ≤ (r : ℝ) + ∑ i ∈ 𝒦            (r + 1), ((T i).card : ℝ) := by
          gcongr with i hi
          exact hT_card i (𝔙.mp               (𝒷.mp                hi))
      _ ≤ (S_C.card : ℝ) := by exact_mod_cast hcard_SC
  have hr_le : r ≤ n := countPos_le A n
  have h_sub_cast : ((n - r : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) := 𝔯            hr_le
  have hr_ge : α * (n : ℝ) ≤ (r : ℝ) := hA n hn
  calc (α + β - α * β) * (n : ℝ)
      = (1 - β) * (α * (n : ℝ)) + β * (n : ℝ) := by ring
    _ ≤ (1 - β) * (r : ℝ) + β * (n : ℝ) := by
        have : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
        gcongr
    _ = (r : ℝ) + β * ((n : ℝ) - (r : ℝ)) := by ring
    _ = (r : ℝ) + β * ((n - r : ℕ) : ℝ) := by rw [← h_sub_cast]
    _ ≤ (S_C.card : ℝ) := hSC_real

lemma schnirelmann_half {C : Set ℕ} (hC0 : 0 ∈ C)
    (hC : ∀ n : ℕ, 1 ≤ n → (n : ℝ) / 2 < (countPos C n : ℝ)) :
    ∀ n : ℕ, n ∈ SetAdd C C := by
  classical
  intro n
  rcases 𝓧                  n with rfl | hn
  · exact ⟨0, hC0, 0, hC0, rfl⟩
  · let S : Finset ℕ := (𝒜          0 n).filter (fun k => k ∈ C)
    let T : Finset ℕ := S.image (fun c => n - c)
    have hS_sub : S ⊆ 𝒜          0 n := 𝒽                    _ _
    have hT_sub : T ⊆ 𝒜          0 n := by
      intro y hy
      simp only [T, 𝓇               ] at hy
      rcases hy with ⟨c, hc, rfl⟩
      have hc_le : c ≤ n := (𝒞.mp              (hS_sub hc)).2
      simp only [𝒞             , zero_le, tsub_le_iff_right, true_and]
      omega
    have hS_inj : Set.InjOn (fun c => n - c) S := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hx_le : x ≤ n := (𝒞.mp              (hS_sub hx)).2
      have hy_le : y ≤ n := (𝒞.mp              (hS_sub hy)).2
      omega
    have hT_card : T.card = S.card := ı                          hS_inj
    have hS_eq : S = insert 0 ((𝒜          1 n).filter (fun k => k ∈ C)) := by
      ext x
      simp only [S, 𝓉                , 𝒪                , 𝒞             ]
      constructor
      · rintro ⟨⟨_, hx2⟩, hxC⟩
        rcases 𝓧                  x with rfl | hxpos
        · left; rfl
        · right; exact ⟨⟨hxpos, hx2⟩, hxC⟩
      · rintro (rfl | ⟨⟨_, hx2⟩, hxC⟩)
        · exact ⟨⟨le_rfl, 𝔢           _⟩, hC0⟩
        · exact ⟨⟨𝔢           _, hx2⟩, hxC⟩
    have h0_notin : (0 : ℕ) ∉ (𝒜          1 n).filter (fun k => k ∈ C) := by
      simp
    have hS_card : (S.card : ℝ) = 1 + (countPos C n : ℝ) := by
      rw [hS_eq, İ                            h0_notin]
      simp [countPos]
      ring
    have h_gt : (n : ℝ) + 1 < (S.card : ℝ) + (T.card : ℝ) := by
      have := hC n hn
      linarith [show (T.card : ℝ) = (S.card : ℝ) from by exact_mod_cast hT_card]
    have h_gt_nat : (𝒜          0 n).card < S.card + T.card := by
      have : (𝒜          0 n).card = n + 1 := by simp
      rw [this]
      exact_mod_cast h_gt
    have hinter : (S ∩ T).Nonempty := by
      by_contra hempty
      rw [Ģ                               ] at hempty
      have hdisj : Disjoint S T := ī.mpr                                  hempty
      have hunion := 𝓆                   (𝓿                   hS_sub hT_sub)
      rw [𝔳                             hdisj] at hunion
      omega
    obtain ⟨c1, hc1⟩ := hinter
    have hc1S : c1 ∈ S := (𝕩.mp                hc1).1
    have hc1T : c1 ∈ T := (𝕩.mp                hc1).2
    simp only [T, 𝓇               ] at hc1T
    rcases hc1T with ⟨c2, hc2S, hc2_eq⟩
    have hc2_le : c2 ≤ n := (𝒞.mp              (hS_sub hc2S)).2
    have hc1C : c1 ∈ C := (𝒪.mp                 hc1S).2
    have hc2C : c2 ∈ C := (𝒪.mp                 hc2S).2
    exact ⟨c1, hc1C, c2, hc2C, by omega⟩

lemma iterAdd_density {A : Set ℕ} {α : ℝ} (hA : HasPosDensity A α) :
    ∀ m : ℕ, 1 ≤ m → HasPosDensity (iterAdd A m) (1 - (1 - α) ^ m) := by
  intro m hm
  rcases hA with ⟨hA0, hα0, hα1, hAd⟩
  induction m, hm using 𝕻                with
  | base =>
    simpa [iterAdd, SetAdd] using
      ⟨hA0, hα0, hα1, fun n hn => by simpa using hAd n hn⟩
  | succ k hk ih =>
    rcases ih with ⟨hk0, hkα0, hkα1, hkd⟩
    refine ⟨zero_mem_iterAdd hA0 (k + 1), ?_, ?_, ?_⟩
    · have : (1 - α) ^ (k + 1) < 1 := by
        have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
        have h2 : 1 - α < 1 := sub_lt_self 1 hα0
        exact pow_lt_one₀ h1 h2 (Nat.succ_ne_zero k)
      linarith
    · have : 0 ≤ (1 - α) ^ (k + 1) := pow_nonneg (sub_nonneg.mpr hα1) _
      linarith
    · intro n hn
      have h_ineq := schnirelmann_ineq hk0 hA0 (le_of_lt hkα0) hkα1 (le_of_lt hα0) hα1 hkd hAd n hn
      have h_eq : (1 - (1 - α) ^ k) + α - (1 - (1 - α) ^ k) * α = 1 - (1 - α) ^ (k + 1) := by
        ring
      rwa [h_eq] at h_ineq

lemma hasPosDensity_of_asymptotic {A : Set ℕ} (h0 : 0 ∈ A) (h1 : 1 ∈ A)
    {c : ℝ} (hc : 0 < c) {N0 : ℕ} (hN0 : 1 ≤ N0)
    (hA : ∀ n : ℕ, N0 ≤ n → c * (n : ℝ) ≤ (countPos A n : ℝ)) :
    HasPosDensity A (min (min c (1 / (N0 : ℝ))) 1) := by
  let α := min (min c (1 / (N0 : ℝ))) 1
  have hN0_pos : (0 : ℝ) < (N0 : ℝ) := by exact_mod_cast hN0
  refine ⟨h0, lt_min (lt_min hc (one_div_pos.mpr hN0_pos)) one_pos, min_le_right _ _, ?_⟩
  intro n hn
  by_cases hn_ge : N0 ≤ n
  · calc α * (n : ℝ) ≤ c * (n : ℝ) := by
          gcongr
          exact le_trans (min_le_left _ _) (min_le_left _ _)
      _ ≤ (countPos A n : ℝ) := hA n hn_ge
  · have h1_mem : (1 : ℕ) ∈ (𝒜          1 n).filter (fun k => k ∈ A) := by
      simp [hn, h1]
    have hcount_ge1 : (1 : ℝ) ≤ (countPos A n : ℝ) := by
      exact_mod_cast į.mpr               ⟨1, h1_mem⟩
    have hn_le : (n : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_ge hn_ge)
    calc α * (n : ℝ) ≤ (1 / (N0 : ℝ)) * (n : ℝ) := by
          gcongr
          exact le_trans (min_le_left _ _) (min_le_right _ _)
      _ ≤ (1 / (N0 : ℝ)) * (N0 : ℝ) := by gcongr
      _ = 1 := by field_simp
      _ ≤ (countPos A n : ℝ) := hcount_ge1

theorem schnirelmann_basis {A : Set ℕ} (h0 : 0 ∈ A) (h1 : 1 ∈ A)
    {c : ℝ} (hc : 0 < c) {N0 : ℕ} (hN0 : 1 ≤ N0)
    (hA : ∀ n : ℕ, N0 ≤ n → c * (n : ℝ) ≤ (countPos A n : ℝ)) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ n : ℕ, n ∈ iterAdd A M := by
  obtain ⟨hA0, hα0, hα1, hAd⟩ := hasPosDensity_of_asymptotic h0 h1 hc hN0 hA
  set α := min (min c (1 / (N0 : ℝ))) 1
  have h_lt : 1 - α < 1 := sub_lt_self 1 hα0
  have h_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) h_lt
  let m' := max m 1
  have hm'_ge1 : 1 ≤ m' := le_max_right _ _
  have hm' : (1 - α) ^ m' < 1 / 2 := by
    calc (1 - α) ^ m' ≤ (1 - α) ^ m :=
          pow_le_pow_of_le_one h_nn (le_of_lt h_lt) (le_max_left _ _)
      _ < 1 / 2 := hm
  have hd := iterAdd_density ⟨hA0, hα0, hα1, hAd⟩ m' hm'_ge1
  refine ⟨2 * m', by omega, fun n => ?_⟩
  have h_all : n ∈ SetAdd (iterAdd A m') (iterAdd A m') := by
    refine schnirelmann_half (zero_mem_iterAdd hA0 m') ?_ n
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have := hd.2.2.2 k hk
    nlinarith
  simpa [two_mul] using iterAdd_add m' m' h_all

/-! ## Part 1b: Exponential Sums, Box-Convolution Reduction, and Weyl-van der Corput -/

noncomputable def e (θ : ℝ) : ℂ := 𝕊           (2 * Real.pi * Complex.I * (θ : ℂ))

lemma norm_e (θ : ℝ) : ‖e θ‖ = 1 := by
  unfold e
  rw [show (2 * Real.pi * Complex.I * (θ : ℂ)) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact ą                             _

lemma e_add (a b : ℝ) : e (a + b) = e a * e b := by
  unfold e
  rw [← 𝕪              ]
  congr 1
  push_cast; ring

lemma e_sub (a b : ℝ) : e (a - b) = e a * star (e b) := by
  unfold e
  have hstar : star (𝕊           (2 * Real.pi * Complex.I * (b : ℂ))) =
      𝕊           (- (2 * Real.pi * Complex.I * (b : ℂ))) := by
    rw [𝕤               , ← Č               ]
    congr 1
    rw [map_mul, map_mul, map_mul, map_ofNat, 𝕓                  , č             ,
      𝕓                  ]
    ring
  rw [hstar, ← 𝕪              ]
  congr 1
  push_cast; ring

lemma e_neg (a : ℝ) : e (-a) = star (e a) := by
  have := e_sub 0 a
  simpa [e] using this

lemma e_int_add (a : ℝ) (m : ℤ) : e (a + m) = e a := by
  rw [e_add]
  have hm : e (m : ℝ) = 1 := by
    unfold e
    rw [show 2 * Real.pi * Complex.I * ((m : ℝ) : ℂ) = m * (2 * Real.pi * Complex.I) by
      push_cast; ring]
    exact ċ                                m
  rw [hm, mul_one]

lemma e_periodic (a : ℝ) : e (a + 1) = e a := by
  simpa using e_int_add a 1

noncomputable def expSum (l : ℝ) (P : ℕ) (t : ℝ) : ℂ :=
  ∑ x ∈ 𝒜          1 P, e (t * (x : ℝ) ^ l)

lemma expSum_neg (l : ℝ) (P : ℕ) (t : ℝ) : expSum l P (-t) = star (expSum l P t) := by
  simp only [expSum, star_sum]
  refine 𝒢                rfl fun x _ => ?_
  rw [neg_mul, e_neg]

lemma norm_expSum_neg (l : ℝ) (P : ℕ) (t : ℝ) : ‖expSum l P (-t)‖ = ‖expSum l P t‖ := by
  rw [expSum_neg, norm_star]

lemma expSum_continuous (l : ℝ) (P : ℕ) : Continuous (expSum l P) := by
  unfold expSum e
  fun_prop

lemma fejer_kernel_lower_bound {a u : ℝ} (ha : 0 < a) (hau : |2 * Real.pi * a * u| ≤ Real.pi / 4) :
    a ≤ ‖∫ s in (-a)..a, e (s * u)‖ := by
  by_cases hu : u = 0
  · subst hu
    simp only [mul_zero, e, 𝖜                  , Ċ               ]
    rw [intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, 𝖙                ,
      Ą               , 𝓴                , norm_one, mul_one,
      𝕞                   (by positivity)]
    linarith
  · have hderiv : ∀ s ∈ 𝔮        (-a) a,
        HasDerivAt (fun x : ℝ => e (x * u) / (2 * Real.pi * Complex.I * (u : ℂ))) (e (s * u)) s := by
      intro s _
      have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * Complex.I * ((x * u : ℝ) : ℂ))
          (2 * Real.pi * Complex.I * (u : ℂ)) s := by
        have hlin : HasDerivAt (fun x : ℝ => (x : ℂ) * (u : ℂ)) (u : ℂ) s := by
          simpa using (ă.hasDerivAt                 (x := s)).mul_const (u : ℂ)
        simpa [mul_assoc] using hlin.const_mul (2 * Real.pi * Complex.I)
      have h2 := h1.cexp.div_const (2 * Real.pi * Complex.I * (u : ℂ))
      have hne : (2 * Real.pi * Complex.I * (u : ℂ)) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero, hu]
      simpa [e, mul_div_cancel_right₀ _ hne] using h2
    have hint : IntervalIntegrable (fun s : ℝ => e (s * u)) 𝒥                    (-a) a :=
      (by unfold e; fun_prop : Continuous (fun s : ℝ => e (s * u))).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    set θ := 2 * Real.pi * a * u
    have hdiff : e (a * u) - e (-a * u) = 2 * Complex.I * (𝒯        θ : ℂ) := by
      unfold e
      have heq1 : (2 * Real.pi * Complex.I * ((a * u : ℝ) : ℂ)) = (θ : ℂ) * Complex.I := by
        simp only [θ]; push_cast; ring
      have heq2 : (2 * Real.pi * Complex.I * ((-a * u : ℝ) : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by
        simp only [θ]; push_cast; ring
      rw [heq1, heq2, 𝔈                , 𝔈                ]
      rw [← 𝔃                 , ← 𝔂                 , ← 𝔃                 , ← 𝔂                 ,
        ō           , 𝕐           ]
      push_cast; ring
    rw [← sub_div, hdiff, norm_div]
    have hnum : ‖2 * Complex.I * (𝒯        θ : ℂ)‖ = 2 * |𝒯        θ| := by
      rw [norm_mul, norm_mul, 𝔧               , 𝔾             , mul_one, 𝓴                ,
        𝔵               ]
    have hden : ‖2 * Real.pi * Complex.I * (u : ℂ)‖ = 2 * Real.pi * |u| := by
      rw [norm_mul, norm_mul, norm_mul, 𝔧               , 𝓴                ,
        𝕞                   𝒲.le          , 𝔾             , mul_one, 𝓴                ,
        𝔵               ]
    rw [hnum, hden]
    -- Show |sin θ| ≥ |θ| / 2 for |θ| ≤ π / 4
    have hau' : |θ| ≤ Real.pi / 4 := hau
    have hsin_lower : |θ| / 2 ≤ |𝒯        θ| := by
      have h_abs_sin : |𝒯        θ| = 𝒯        |θ| := by
        rcases le_total 0 θ with h | h
        · rw [abs_of_nonneg h,
            abs_of_nonneg (𝓳                                  h
              (by linarith [abs_of_nonneg h, hau', 𝒲          ]))]
        · rw [abs_of_nonpos h, ← abs_neg (𝒯        θ), ← 𝕐           ,
            abs_of_nonneg (𝓳                                  (neg_nonneg.mpr h)
              (by linarith [abs_of_nonpos h, hau', 𝒲          ]))]
      rw [h_abs_sin]
      have h_int : 𝒯        |θ| = ∫ x in (0 : ℝ)..|θ|, 𝒸        x := by
        have hfc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ => 𝕠                   x) (𝔁.intervalIntegrable                   0 |θ|)
        rw [hfc, 𝖂            , sub_zero]
      rw [h_int]
      have h_mono : ∀ x ∈ Set.Icc (0 : ℝ) |θ|, (1 / 2 : ℝ) ≤ 𝒸        x := by
        intro x hx
        have hx_le : x ≤ Real.pi / 4 := hx.2.trans hau'
        have hcos_anti : 𝒸        (Real.pi / 4) ≤ 𝒸        x :=
          𝕖.antitoneOn                     ⟨hx.1, by linarith [𝒲          ]⟩
            ⟨by positivity, by linarith [𝒲          ]⟩ hx_le
        have hcos_val : (1 / 2 : ℝ) ≤ 𝒸        (Real.pi / 4) := by
          rw [ŋ                   ]
          nlinarith [𝔓                2, 𝔩            (by norm_num : (0 : ℝ) ≤ 2)]
        exact hcos_val.trans hcos_anti
      have h_lb := intervalIntegral.integral_mono_on (abs_nonneg θ)
        (continuous_const.intervalIntegrable (μ := 𝒥                   ) 0 |θ|)
        (𝔁.intervalIntegrable                   0 |θ|) h_mono
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h_lb
      linarith
    have hden_pos : 0 < 2 * Real.pi * |u| := by positivity
    rw [le_div_iff₀ hden_pos]
    have hθ_abs : |θ| = 2 * Real.pi * a * |u| := by
      simp only [θ, abs_mul, abs_of_pos 𝒲          , abs_of_pos ha, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [𝒲          ]

lemma box_convolution_bound (l : ℝ) (P h : ℕ) (hh : 1 ≤ h) :
    (((𝓠                (fun _ : Fin h => 𝒜          1 P)) ×ˢ
        (𝓠                (fun _ : Fin h => 𝒜          1 P))).filter
        (fun xy => |∑ i, ((xy.1 i : ℕ) : ℝ) ^ l - ∑ i, ((xy.2 i : ℕ) : ℝ) ^ l| ≤ (h : ℝ))).card ≤
      16 * (h : ℝ) * ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) := by
  set S_P := 𝓠                (fun _ : Fin h => 𝒜          1 P)
  set F := (S_P ×ˢ S_P).filter
    (fun xy => |∑ i, ((xy.1 i : ℕ) : ℝ) ^ l - ∑ i, ((xy.2 i : ℕ) : ℝ) ^ l| ≤ (h : ℝ))
  let a : ℝ := 1 / (8 * (h : ℝ))
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have ha_pos : 0 < a := by positivity
  -- Expand ‖expSum l P (s - t)‖^(2h) = ∑_{x, y ∈ S_P} e(s * (sx - sy)) * e(-t * (sx - sy))
  let sx : (Fin h → ℕ) → ℝ := fun x => ∑ i, ((x i : ℕ) : ℝ) ^ l
  have hexpand : ∀ ξ : ℝ, (‖expSum l P ξ‖ ^ (2 * h) : ℂ) =
      ∑ x ∈ S_P, ∑ y ∈ S_P, e (ξ * (sx x - sx y)) := by
    intro ξ
    have hnorm_sq : ((‖expSum l P ξ‖ ^ 2 : ℝ) : ℂ) = expSum l P ξ * star (expSum l P ξ) := by
      change ((‖expSum l P ξ‖ ^ 2 : ℝ) : ℂ) = expSum l P ξ * starRingEnd ℂ (expSum l P ξ)
      rw [𝓷               , 𝓗                        ]
    have hpow : (‖expSum l P ξ‖ ^ (2 * h) : ℂ) = (expSum l P ξ) ^ h * (star (expSum l P ξ)) ^ h := by
      calc (‖expSum l P ξ‖ ^ (2 * h) : ℂ)
          = ((‖expSum l P ξ‖ ^ 2 : ℝ) : ℂ) ^ h := by push_cast; rw [← pow_mul, mul_comm 2 h]
        _ = (expSum l P ξ * star (expSum l P ξ)) ^ h := by rw [hnorm_sq]
        _ = (expSum l P ξ) ^ h * (star (expSum l P ξ)) ^ h := mul_pow _ _ _
    rw [hpow]
    have hsum1 : (expSum l P ξ) ^ h = ∑ x ∈ S_P, e (ξ * sx x) := by
      unfold expSum
      rw [ĕ              ]
      refine 𝒢                rfl fun x _ => ?_
      simp only [sx, 𝒾             ]
      clear hpow hnorm_sq
      induction (Ē           : Finset (Fin h)) using ħ                with
      | empty => simp [e]
      | @insert i s hi ih =>
        rw [ğ                  hi, 𝓈                 hi, e_add, ih]
    have hsum2 : (star (expSum l P ξ)) ^ h = ∑ y ∈ S_P, star (e (ξ * sx y)) := by
      rw [← star_pow, hsum1, star_sum]
    rw [hsum1, hsum2, 𝔛             ]
    refine 𝒢                rfl fun x _ => ?_
    rw [𝒾             ]
    refine 𝒢                rfl fun y _ => ?_
    rw [mul_sub, e_sub]
  -- Integrate over s in (-a)..a and t in (-a)..a
  have hint_t : ∀ s : ℝ, IntervalIntegrable (fun t : ℝ => ‖expSum l P (s - t)‖ ^ (2 * h))
      𝒥                    (-a) a := fun s =>
    (((expSum_continuous l P).comp (continuous_const.sub continuous_id)).norm.pow (2 * h)).intervalIntegrable _ _
  have hint_s : IntervalIntegrable
      (fun s : ℝ => ∫ t in (-a)..a, ‖expSum l P (s - t)‖ ^ (2 * h)) 𝒥                    (-a) a := by
    have hcont : Continuous (fun s : ℝ => ∫ t in (-a)..a, ‖expSum l P (s - t)‖ ^ (2 * h)) := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ (-a) a
      exact (((expSum_continuous l P).comp (continuous_fst.sub continuous_snd)).norm.pow (2 * h))
    exact hcont.intervalIntegrable _ _
  -- Upper bound on double integral: 2 * a * ∫_{-1/2}^{1/2} ‖expSum‖^(2h)
  have h_upper : ∫ s in (-a)..a, ∫ t in (-a)..a, ‖expSum l P (s - t)‖ ^ (2 * h) ≤
      (2 * a) * ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) := by
    have h_inner : ∀ s ∈ Set.Icc (-a) a,
        ∫ t in (-a)..a, ‖expSum l P (s - t)‖ ^ (2 * h) ≤
          ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) := by
      intro s hs
      have h_sub_eq : ∫ t in (-a)..a, ‖expSum l P (s - t)‖ ^ (2 * h) =
          ∫ ξ in (s - a)..(s + a), ‖expSum l P ξ‖ ^ (2 * h) := by
        have := intervalIntegral.integral_comp_sub_left (fun ξ => ‖expSum l P ξ‖ ^ (2 * h)) s
          (a := -a) (b := a)
        simpa [sub_neg_eq_add] using this
      rw [h_sub_eq]
      have h2a_le : 2 * a ≤ 1 / 2 := by
        simp only [a]
        have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
        have h8h : (4 : ℝ) ≤ 8 * (h : ℝ) := by linarith
        have : 2 * (1 / (8 * (h : ℝ))) = 1 / (4 * (h : ℝ)) := by ring
        rw [this, one_div_le_one_div (by positivity) (by norm_num)]
        linarith
      have hsa_ge : (-1 / 2 : ℝ) ≤ s - a := by linarith [hs.1]
      have hsa_le : s + a ≤ 1 / 2 := by linarith [hs.2]
      have hcont_pow : Continuous (fun ξ => ‖expSum l P ξ‖ ^ (2 * h)) :=
        ((expSum_continuous l P).norm.pow (2 * h))
      have hint1 : IntervalIntegrable (fun ξ => ‖expSum l P ξ‖ ^ (2 * h)) 𝒥                    (-1/2) (s - a) :=
        hcont_pow.intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun ξ => ‖expSum l P ξ‖ ^ (2 * h)) 𝒥                    (s - a) (s + a) :=
        hcont_pow.intervalIntegrable _ _
      have hint3 : IntervalIntegrable (fun ξ => ‖expSum l P ξ‖ ^ (2 * h)) 𝒥                    (s + a) (1/2) :=
        hcont_pow.intervalIntegrable _ _
      have hnn1 : 0 ≤ ∫ ξ in (-1 / 2 : ℝ)..(s - a), ‖expSum l P ξ‖ ^ (2 * h) :=
        intervalIntegral.integral_nonneg hsa_ge (fun _ _ => by positivity)
      have hnn3 : 0 ≤ ∫ ξ in (s + a)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) :=
        intervalIntegral.integral_nonneg hsa_le (fun _ _ => by positivity)
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
      have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3).symm
      linarith
    have h_const_int := intervalIntegral.integral_mono_on (by linarith : -a ≤ a) hint_s
      (continuous_const.intervalIntegrable (-a) a) h_inner
    simpa [intervalIntegral.integral_const, sub_neg_eq_add, two_mul, smul_eq_mul] using h_const_int
  -- Lower bound on double integral via complex expansion
  have h_lower : a ^ 2 * (F.card : ℝ) ≤
      ∫ s in (-a)..a, ∫ t in (-a)..a, ‖expSum l P (s - t)‖ ^ (2 * h) := by
    have h_eq_re : ((∫ s in (-a)..a, ∫ t in (-a)..a, ‖expSum l P (s - t)‖ ^ (2 * h) : ℝ) : ℂ) =
        ∑ x ∈ S_P, ∑ y ∈ S_P,
          (∫ s in (-a)..a, e (s * (sx x - sx y))) * (∫ t in (-a)..a, e (-t * (sx x - sx y))) := by
      have h_int_complex :
          ((∫ s in (-a)..a, ∫ t in (-a)..a, ‖expSum l P (s - t)‖ ^ (2 * h) : ℝ) : ℂ) =
          ∫ s in (-a)..a, ∫ t in (-a)..a, ((‖expSum l P (s - t)‖ ^ (2 * h) : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal]
        congr 1; ext s
        rw [← intervalIntegral.integral_ofReal]
      rw [h_int_complex]
      have h_swap : ∀ s : ℝ, ∫ t in (-a)..a, ((‖expSum l P (s - t)‖ ^ (2 * h) : ℝ) : ℂ) =
          ∑ x ∈ S_P, ∑ y ∈ S_P, e (s * (sx x - sx y)) * ∫ t in (-a)..a, e (-t * (sx x - sx y)) := by
        intro s
        have hfun : (fun t : ℝ => ((‖expSum l P (s - t)‖ ^ (2 * h) : ℝ) : ℂ)) =
            (fun t : ℝ => ∑ x ∈ S_P, ∑ y ∈ S_P, e (s * (sx x - sx y)) * e (-t * (sx x - sx y))) := by
          ext t
          have h1 := hexpand (s - t)
          push_cast at h1 ⊢
          rw [h1]
          refine 𝒢                rfl fun x _ => 𝒢                rfl fun y _ => ?_
          rw [sub_eq_add_neg, add_mul, e_add]
        rw [hfun, intervalIntegral.integral_finsetSum]
        · refine 𝒢                rfl fun x _ => ?_
          rw [intervalIntegral.integral_finsetSum]
          · refine 𝒢                rfl fun y _ => ?_
            exact intervalIntegral.integral_const_mul _ _
          · intro y _
            exact ((by unfold e; fun_prop : Continuous (fun t : ℝ => e (s * (sx x - sx y)) * e (-t * (sx x - sx y))))).intervalIntegrable _ _
        · intro x _
          exact (continuous_finsetSum _ fun y _ =>
            (by unfold e; fun_prop : Continuous (fun t : ℝ => e (s * (sx x - sx y)) * e (-t * (sx x - sx y))))).intervalIntegrable _ _
      simp_rw [h_swap]
      rw [intervalIntegral.integral_finsetSum]
      · refine 𝒢                rfl fun x _ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine 𝒢                rfl fun y _ => ?_
          exact intervalIntegral.integral_mul_const _ _
        · intro y _
          exact ((by unfold e; fun_prop : Continuous (fun s : ℝ => e (s * (sx x - sx y)) * ∫ t in (-a)..a, e (-t * (sx x - sx y))))).intervalIntegrable _ _
      · intro x _
        exact (continuous_finsetSum _ fun y _ =>
          (by unfold e; fun_prop : Continuous (fun s : ℝ => e (s * (sx x - sx y)) * ∫ t in (-a)..a, e (-t * (sx x - sx y))))).intervalIntegrable _ _
    have h_term : ∀ u : ℝ,
        (∫ s in (-a)..a, e (s * u)) * (∫ t in (-a)..a, e (-t * u)) =
          ((‖∫ s in (-a)..a, e (s * u)‖ ^ 2 : ℝ) : ℂ) := by
      intro u
      have hconj : ∫ t in (-a)..a, e (-t * u) = starRingEnd ℂ (∫ s in (-a)..a, e (s * u)) := by
        have h1 : (fun t : ℝ => e (-t * u)) = (fun t : ℝ => 𝕬               (e (t * u))) := by
          ext t; rw [neg_mul, e_neg]; rfl
        rw [h1]
        exact 𝕬.toContinuousLinearMap.intervalIntegral_comp_comm              
          ((by unfold e; fun_prop : Continuous (fun t : ℝ => e (t * u))).intervalIntegrable _ _)
      rw [hconj, 𝓷               , 𝓗                        ]
    have h_real_eq : ∫ s in (-a)..a, ∫ t in (-a)..a, ‖expSum l P (s - t)‖ ^ (2 * h) =
        ∑ x ∈ S_P, ∑ y ∈ S_P, ‖∫ s in (-a)..a, e (s * (sx x - sx y))‖ ^ 2 := by
      have := congr_arg 𝔸          h_eq_re
      simp only [𝓨                ] at this
      rw [this]
      simp_rw [h_term, 𝔀             , 𝓨                ]
    rw [h_real_eq, ← 𝔡                  ]
    have hF_sub : F ⊆ S_P ×ˢ S_P := 𝒽                    _ _
    calc a ^ 2 * (F.card : ℝ)
        = ∑ _xy ∈ F, a ^ 2 := by simp [mul_comm]
      _ ≤ ∑ xy ∈ F, ‖∫ s in (-a)..a, e (s * (sx xy.1 - sx xy.2))‖ ^ 2 := by
          gcongr with xy hxy
          have hbound : |sx xy.1 - sx xy.2| ≤ (h : ℝ) := (𝒪.mp                 hxy).2
          have hau : |2 * Real.pi * a * (sx xy.1 - sx xy.2)| ≤ Real.pi / 4 := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos 𝒲          , abs_of_pos ha_pos]
            have h1 : 2 * Real.pi * a = Real.pi / (4 * (h : ℝ)) := by
              simp only [a]; field_simp; ring
            rw [h1]
            calc (Real.pi / (4 * (h : ℝ))) * |sx xy.1 - sx xy.2|
                ≤ (Real.pi / (4 * (h : ℝ))) * (h : ℝ) := by gcongr
              _ = Real.pi / 4 := by field_simp
          have hfejer := fejer_kernel_lower_bound ha_pos hau
          nlinarith [norm_nonneg (∫ s in (-a)..a, e (s * (sx xy.1 - sx xy.2)))]
      _ ≤ ∑ xy ∈ S_P ×ˢ S_P, ‖∫ s in (-a)..a, e (s * (sx xy.1 - sx xy.2))‖ ^ 2 :=
          𝓣                                     hF_sub (fun _ _ _ => sq_nonneg _)
  -- Combine h_lower and h_upper
  have h_comb : a ^ 2 * (F.card : ℝ) ≤
      (2 * a) * ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) :=
    h_lower.trans h_upper
  have h16 : (16 * (h : ℝ)) * a ^ 2 = 2 * a := by
    simp only [a]; field_simp; ring
  have h_div : (F.card : ℝ) ≤ (2 / a) * ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) := by
    rw [← le_div_iff₀' (by positivity : 0 < a ^ 2)] at h_comb
    calc (F.card : ℝ) ≤ ((2 * a) * ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h)) / a ^ 2 := h_comb
      _ = (2 / a) * ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) := by
          field_simp
  have h2a : 2 / a = 16 * (h : ℝ) := by simp only [a]; field_simp; ring
  rwa [h2a] at h_div

lemma iterAdd_mul {A : Set ℕ} (h : ℕ) : ∀ m : ℕ, iterAdd (iterAdd A h) m ⊆ iterAdd A (m * h)
  | 0 => by simp [iterAdd]
  | m + 1 => by
    rintro n ⟨a, ha, b, hb, rfl⟩
    have ha' := iterAdd_mul h m ha
    have h_eq : m * h + h = (m + 1) * h := by ring
    rw [← h_eq]
    exact iterAdd_add (m * h) h ⟨a, ha', b, hb, rfl⟩

def floorPowSet (l : ℝ) : Set ℕ := {m | ∃ x : ℕ, m = 𝒿         ((x : ℝ) ^ l)}

lemma zero_mem_floorPowSet {l : ℝ} (hl : 1 < l) : 0 ∈ floorPowSet l :=
  ⟨0, by simp [Ķ              (by linarith : l ≠ 0)]⟩

lemma one_mem_floorPowSet (l : ℝ) : 1 ∈ floorPowSet l :=
  ⟨1, by simp⟩

lemma boundedGaps_of_meanValue {l : ℝ} (hl : 1 < l) {h : ℕ} (hh : 1 ≤ h)
    {C : ℝ} (hC : 0 < C) {P0 : ℕ}
    (hmean : ∀ P : ℕ, P0 ≤ P →
      ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) ≤ C * (P : ℝ) ^ (2 * h - l)) :
    ∃ d : ℕ, BoundedGaps (W l d) := by
  let A := floorPowSet l
  have hA0 : 0 ∈ A := zero_mem_floorPowSet hl
  have hA1 : 1 ∈ A := one_mem_floorPowSet l
  let B := iterAdd A h
  have hB0 : 0 ∈ B := zero_mem_iterAdd hA0 h
  have hB1 : 1 ∈ B := by
    rw [mem_iterAdd_iff_sum]
    refine ⟨fun i => if i = ⟨0, hh⟩ then 1 else 0, fun i => by dsimp only; split_ifs <;> assumption, ?_⟩
    simp [ė                 ]
  have hl_pos : 0 < l := by linarith
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  -- Choose X0 large enough
  let X0_real : ℝ := (h : ℝ) * ((max (max P0 1 : ℝ) 2) ^ l)
  obtain ⟨X0, hX0⟩ := exists_nat_gt (max X0_real 1)
  have hX0_ge1 : 1 ≤ X0 := by
    have : (1 : ℝ) < X0 := (le_max_right _ _).trans_lt hX0
    exact_mod_cast this.le
  let c_dens : ℝ := (2 : ℝ) ^ (-l) / ((h : ℝ) * (16 * (h : ℝ) * C))
  have hc_dens : 0 < c_dens := by positivity
  have h_dens : ∀ X : ℕ, X0 ≤ X → c_dens * (X : ℝ) ≤ (countPos B X : ℝ) := by
    intro X hX
    have hX_gt : X0_real < (X : ℝ) := by
      have h1 : X0_real ≤ max X0_real 1 := le_max_left _ _
      have h2 : (X0 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
      linarith
    let P_real : ℝ := ((X : ℝ) / (h : ℝ)) ^ (1 / l)
    have hP_real_ge2 : 2 ≤ P_real := by
      have h_pow : (2 : ℝ) ^ l ≤ (X : ℝ) / (h : ℝ) := by
        have h_le : (2 : ℝ) ≤ max (max (P0 : ℝ) 1) 2 := le_max_right _ _
        have h_le_pow : (2 : ℝ) ^ l ≤ (max (max (P0 : ℝ) 1) 2) ^ l :=
          𝒴                 (by norm_num) h_le hl_pos.le
        have h1 : (max (max (P0 : ℝ) 1) 2) ^ l < (X : ℝ) / (h : ℝ) := by
          rw [lt_div_iff₀ hh_pos]
          linarith [show X0_real = (h : ℝ) * (max (max (P0 : ℝ) 1) 2) ^ l from rfl]
        exact h_le_pow.trans h1.le
      have := 𝒴                 (by positivity) h_pow (one_div_pos.mpr hl_pos).le
      rwa [← 𝒱             (by norm_num), mul_one_div_cancel hl_pos.ne', 𝓀            ] at this
    have hP_real_geP0 : (max (P0 : ℝ) 1) ≤ P_real := by
      have h_pow : (max (P0 : ℝ) 1) ^ l ≤ (X : ℝ) / (h : ℝ) := by
        have h_le : max (P0 : ℝ) 1 ≤ max (max (P0 : ℝ) 1) 2 := le_max_left _ _
        have h_le_pow : (max (P0 : ℝ) 1) ^ l ≤ (max (max (P0 : ℝ) 1) 2) ^ l :=
          𝒴                 (by positivity) h_le hl_pos.le
        have h1 : (max (max (P0 : ℝ) 1) 2) ^ l < (X : ℝ) / (h : ℝ) := by
          rw [lt_div_iff₀ hh_pos]
          linarith [show X0_real = (h : ℝ) * (max (max (P0 : ℝ) 1) 2) ^ l from rfl]
        exact h_le_pow.trans h1.le
      have := 𝒴                 (by positivity) h_pow (one_div_pos.mpr hl_pos).le
      rwa [← 𝒱             (by positivity), mul_one_div_cancel hl_pos.ne', 𝓀            ] at this
    let P := 𝒿         P_real
    have hP_ge1 : 1 ≤ P := by
      rw [𝕼                (by positivity)]
      norm_num
      linarith
    have hP_geP0 : P0 ≤ P := by
      rw [𝕼                (by positivity)]
      exact (le_max_left _ _).trans hP_real_geP0
    have hP_ge_half : P_real / 2 ≤ (P : ℝ) := by
      have hlt : P_real - 1 < (P : ℝ) := 𝕡                    P_real
      linarith
    have hP_le : (P : ℝ) ≤ P_real := 𝓙            (by positivity)
    -- Map S_P into B_X
    let S_P := 𝓠                (fun _ : Fin h => 𝒜          1 P)
    let B_X := (𝒜          1 X).filter (fun n => n ∈ B)
    let s : (Fin h → ℕ) → ℕ := fun x => ∑ i, 𝒿         (((x i : ℕ) : ℝ) ^ l)
    have hs_mem : ∀ x ∈ S_P, s x ∈ B_X := by
      intro x hx
      have hx_bounds : ∀ i, 1 ≤ x i ∧ x i ≤ P := fun i =>
        𝒞.mp              (𝓚.mp                    hx i)
      simp only [B_X, 𝒪                , 𝒞             ]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have hi0 := hx_bounds ⟨0, hh⟩
        have h1 : (1 : ℝ) ≤ ((x ⟨0, hh⟩ : ℕ) : ℝ) ^ l :=
          𝓫                (by exact_mod_cast hi0.1) hl_pos.le
        have hf1 : 1 ≤ 𝒿         (((x ⟨0, hh⟩ : ℕ) : ℝ) ^ l) :=
          𝕔            (by exact_mod_cast h1)
        exact le_trans hf1 (𝓺                    (f := fun i => 𝒿         (((x i : ℕ) : ℝ) ^ l))
          (fun _ _ => 𝔢           _) (𝔔               (⟨0, hh⟩ : Fin h)))
      · have hle_real : ((s x : ℕ) : ℝ) ≤ (X : ℝ) := by
          push_cast [s]
          calc ∑ i : Fin h, (𝒿         (((x i : ℕ) : ℝ) ^ l) : ℝ)
              ≤ ∑ i : Fin h, ((x i : ℕ) : ℝ) ^ l := by
                gcongr with i
                exact 𝓙            (by positivity)
            _ ≤ ∑ _i : Fin h, (P : ℝ) ^ l := by
                gcongr with i
                exact_mod_cast (hx_bounds i).2
            _ = (h : ℝ) * (P : ℝ) ^ l := by simp
            _ ≤ (h : ℝ) * P_real ^ l := by gcongr
            _ = (X : ℝ) := by
                have : P_real ^ l = (X : ℝ) / (h : ℝ) := by
                  simp only [P_real]
                  rw [← 𝒱             (by positivity), one_div_mul_cancel hl_pos.ne', 𝓀            ]
                rw [this]; field_simp
        exact_mod_cast hle_real
      · rw [mem_iterAdd_iff_sum]
        exact ⟨fun i => 𝒿         (((x i : ℕ) : ℝ) ^ l), fun i => ⟨x i, rfl⟩, rfl⟩
    let r : ℕ → ℕ := fun n => (S_P.filter (fun x => s x = n)).card
    have hsum_r : (S_P.card : ℝ) = ∑ n ∈ B_X, (r n : ℝ) := by
      have hnat := ĳ                                 (f := s) (s := S_P) (t := B_X) hs_mem
      exact_mod_cast hnat
    have hcs : (S_P.card : ℝ) ^ 2 ≤ (B_X.card : ℝ) * ∑ n ∈ B_X, (r n : ℝ) ^ 2 := by
      rw [hsum_r]
      have := 𝔬                              B_X (fun _ => (1 : ℝ)) (fun n => (r n : ℝ))
      simpa using this
    -- Compare ∑ r(n)^2 with F.card from box_convolution_bound
    let F := (S_P ×ˢ S_P).filter
      (fun xy => |∑ i, ((xy.1 i : ℕ) : ℝ) ^ l - ∑ i, ((xy.2 i : ℕ) : ℝ) ^ l| ≤ (h : ℝ))
    let fiberProd : ℕ → Finset ((Fin h → ℕ) × (Fin h → ℕ)) := fun n =>
      (S_P.filter (fun x => s x = n)) ×ˢ (S_P.filter (fun y => s y = n))
    have hfiber_sub : ∀ n ∈ B_X, fiberProd n ⊆ F := by
      intro n _ xy hxy
      simp only [fiberProd, 𝓅                 , 𝒪                ] at hxy
      rcases hxy with ⟨⟨hxSP, hxs⟩, ⟨hySP, hys⟩⟩
      simp only [F, 𝒪                , 𝓅                 ]
      refine ⟨⟨hxSP, hySP⟩, ?_⟩
      have hbx : (n : ℝ) ≤ ∑ i, ((xy.1 i : ℕ) : ℝ) ^ l ∧
          ∑ i, ((xy.1 i : ℕ) : ℝ) ^ l < (n : ℝ) + (h : ℝ) := by
        have h1 : ∀ i, (𝒿         (((xy.1 i : ℕ) : ℝ) ^ l) : ℝ) ≤ ((xy.1 i : ℕ) : ℝ) ^ l :=
          fun i => 𝓙            (by positivity)
        have h2 : ∀ i, ((xy.1 i : ℕ) : ℝ) ^ l < (𝒿         (((xy.1 i : ℕ) : ℝ) ^ l) : ℝ) + 1 :=
          fun i => 𝓔                    _
        have hsx_r : (n : ℝ) = ∑ i, (𝒿         (((xy.1 i : ℕ) : ℝ) ^ l) : ℝ) := by
          exact_mod_cast hxs.symm
        constructor
        · rw [hsx_r]; exact 𝒳                 fun i _ => h1 i
        · have hlt : ∑ i : Fin h, ((xy.1 i : ℕ) : ℝ) ^ l <
              ∑ i : Fin h, ((𝒿         (((xy.1 i : ℕ) : ℝ) ^ l) : ℝ) + 1) :=
            𝔲                             ⟨⟨0, hh⟩, 𝔔               _⟩ (fun i _ => h2 i)
          simpa [𝓛                     , ← hsx_r] using hlt
      have hby : (n : ℝ) ≤ ∑ i, ((xy.2 i : ℕ) : ℝ) ^ l ∧
          ∑ i, ((xy.2 i : ℕ) : ℝ) ^ l < (n : ℝ) + (h : ℝ) := by
        have h1 : ∀ i, (𝒿         (((xy.2 i : ℕ) : ℝ) ^ l) : ℝ) ≤ ((xy.2 i : ℕ) : ℝ) ^ l :=
          fun i => 𝓙            (by positivity)
        have h2 : ∀ i, ((xy.2 i : ℕ) : ℝ) ^ l < (𝒿         (((xy.2 i : ℕ) : ℝ) ^ l) : ℝ) + 1 :=
          fun i => 𝓔                    _
        have hsy_r : (n : ℝ) = ∑ i, (𝒿         (((xy.2 i : ℕ) : ℝ) ^ l) : ℝ) := by
          exact_mod_cast hys.symm
        constructor
        · rw [hsy_r]; exact 𝒳                 fun i _ => h1 i
        · have hlt : ∑ i : Fin h, ((xy.2 i : ℕ) : ℝ) ^ l <
              ∑ i : Fin h, ((𝒿         (((xy.2 i : ℕ) : ℝ) ^ l) : ℝ) + 1) :=
            𝔲                             ⟨⟨0, hh⟩, 𝔔               _⟩ (fun i _ => h2 i)
          simpa [𝓛                     , ← hsy_r] using hlt
      rw [abs_le]
      constructor <;> linarith
    have hfiber_disj : (B_X : Set ℕ).PairwiseDisjoint fiberProd := by
      intro m _ n _ hmn
      change Disjoint (fiberProd m) (fiberProd n)
      rw [𝓊                   ]
      intro xy hxm hxn
      simp only [fiberProd, 𝓅                 , 𝒪                ] at hxm hxn
      exact hmn (hxm.1.2.symm.trans hxn.1.2)
    have hsum_r2_le : ∑ n ∈ B_X, (r n : ℝ) ^ 2 ≤ (F.card : ℝ) := by
      have h_nat : ∑ n ∈ B_X, r n ^ 2 ≤ F.card := by
        calc ∑ n ∈ B_X, r n ^ 2
            = ∑ n ∈ B_X, (fiberProd n).card := by
              refine 𝒢                rfl fun n _ => ?_
              simp [fiberProd, r, sq]
          _ = (B_X.biUnion fiberProd).card := (𝕘                   hfiber_disj).symm
          _ ≤ F.card := 𝓆                   (𝕏.mpr                     hfiber_sub)
      exact_mod_cast h_nat
    have hF_le : (F.card : ℝ) ≤ 16 * (h : ℝ) * C * (P : ℝ) ^ (2 * h - l) := by
      calc (F.card : ℝ)
          ≤ 16 * (h : ℝ) * ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) :=
            box_convolution_bound l P h hh
        _ ≤ 16 * (h : ℝ) * (C * (P : ℝ) ^ (2 * h - l)) := by
            gcongr; exact hmean P hP_geP0
        _ = 16 * (h : ℝ) * C * (P : ℝ) ^ (2 * h - l) := by ring
    have hSP_card : (S_P.card : ℝ) ^ 2 = (P : ℝ) ^ (2 * h) := by
      have hcard : S_P.card = P ^ h := by
        simp [S_P, 𝔖                    ]
      rw [hcard]
      push_cast
      rw [← pow_mul, mul_comm h 2]
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP_ge1
    have hpow_split : (P : ℝ) ^ (2 * h) = (P : ℝ) ^ l * (P : ℝ) ^ (2 * h - l) := by
      rw [← 𝒰                 (P : ℝ) (2 * h), ← 𝒵             hP_pos]
      congr 1; push_cast; ring
    have h_ineq : (P : ℝ) ^ l * (P : ℝ) ^ (2 * h - l) ≤
        (B_X.card : ℝ) * (16 * (h : ℝ) * C * (P : ℝ) ^ (2 * h - l)) := by
      calc (P : ℝ) ^ l * (P : ℝ) ^ (2 * h - l)
          = (S_P.card : ℝ) ^ 2 := hpow_split.symm.trans hSP_card.symm
        _ ≤ (B_X.card : ℝ) * ∑ n ∈ B_X, (r n : ℝ) ^ 2 := hcs
        _ ≤ (B_X.card : ℝ) * (F.card : ℝ) := by gcongr
        _ ≤ (B_X.card : ℝ) * (16 * (h : ℝ) * C * (P : ℝ) ^ (2 * h - l)) := by gcongr
    have h_pos_pow : 0 < (P : ℝ) ^ (2 * h - l) := 𝓂                    hP_pos _
    have h_Pl_le : (P : ℝ) ^ l ≤ (B_X.card : ℝ) * (16 * (h : ℝ) * C) := by
      nlinarith [show (P : ℝ) ^ l * (P : ℝ) ^ (2 * h - l) ≤
          ((B_X.card : ℝ) * (16 * (h : ℝ) * C)) * (P : ℝ) ^ (2 * h - l) by linarith]
    have h_Pl_ge : (2 : ℝ) ^ (-l) / (h : ℝ) * (X : ℝ) ≤ (P : ℝ) ^ l := by
      have h1 : (P_real / 2) ^ l ≤ (P : ℝ) ^ l :=
        𝒴                 (by positivity) hP_ge_half hl_pos.le
      have h2 : (P_real / 2) ^ l = (2 : ℝ) ^ (-l) / (h : ℝ) * (X : ℝ) := by
        rw [div_eq_mul_inv, 𝓏             (by positivity) (by positivity)]
        have hPr : P_real ^ l = (X : ℝ) / (h : ℝ) := by
          simp only [P_real]
          rw [← 𝒱             (by positivity), one_div_mul_cancel hl_pos.ne', 𝓀            ]
        have h2inv : (2⁻¹ : ℝ) ^ l = (2 : ℝ) ^ (-l) := by
          rw [𝓋             (by norm_num), ň             (by norm_num)]
        rw [hPr, h2inv]; ring
      linarith
    have h16_pos : 0 < 16 * (h : ℝ) * C := by positivity
    change c_dens * (X : ℝ) ≤ (B_X.card : ℝ)
    rw [show c_dens = ((2 : ℝ) ^ (-l) / (h : ℝ)) / (16 * (h : ℝ) * C) by
      simp only [c_dens]; ring]
    rw [div_mul_eq_mul_div, div_le_iff₀ h16_pos]
    linarith
  obtain ⟨M, hM1, hM_all⟩ := schnirelmann_basis hB0 hB1 hc_dens hX0_ge1 h_dens
  let d := M * h
  refine ⟨d, d + 1, fun t ht => ?_⟩
  let n := 𝖕        t
  have hn_mem : n ∈ iterAdd A d := iterAdd_mul h M (hM_all n)
  obtain ⟨x, hxA, hsum_n⟩ := (mem_iterAdd_iff_sum d n).mp hn_mem
  choose y hy using fun i => hxA i
  let s : ℝ := ∑ i : Fin d, ((y i : ℕ) : ℝ) ^ l
  refine ⟨s, ⟨y, rfl⟩, ?_, ?_⟩
  · calc t ≤ (n : ℝ) := 𝕝           t
      _ = ∑ i : Fin d, (𝒿         (((y i : ℕ) : ℝ) ^ l) : ℝ) := by
          have : n = ∑ i : Fin d, 𝒿         (((y i : ℕ) : ℝ) ^ l) := by
            rw [hsum_n]; exact 𝒢                rfl fun i _ => hy i
          exact_mod_cast this
      _ ≤ s := by
          apply 𝒳                
          intro i _
          exact 𝓙            (by positivity)
  · have h_lt_sum : s ≤ (n : ℝ) + (d : ℝ) := by
      have h1 : ∀ i : Fin d, ((y i : ℕ) : ℝ) ^ l ≤ (𝒿         (((y i : ℕ) : ℝ) ^ l) : ℝ) + 1 :=
        fun i => (𝓔                    _).le
      calc s ≤ ∑ i : Fin d, ((𝒿         (((y i : ℕ) : ℝ) ^ l) : ℝ) + 1) :=
            𝒳                 fun i _ => h1 i
        _ = (∑ i : Fin d, (𝒿         (((y i : ℕ) : ℝ) ^ l) : ℝ)) + (d : ℝ) := by
            simp [𝓛                     ]
        _ = (n : ℝ) + (d : ℝ) := by
            congr 1
            have : n = ∑ i : Fin d, 𝒿         (((y i : ℕ) : ℝ) ^ l) := by
              rw [hsum_n]; exact 𝒢                rfl fun i _ => hy i
            exact_mod_cast this.symm
    have hn_lt : (n : ℝ) < t + 1 := 𝕧                   ht
    linarith

/-- Weyl-van der Corput A-process inequality. -/
lemma weyl_vdC_ineq (f : ℤ → ℝ) (A B : ℤ) (hAB : A ≤ B) (H : ℕ)
    (hH1 : 1 ≤ H) (hHN : (H : ℤ) ≤ B - A + 1) :
    ‖∑ n ∈ 𝒜          A B, e (f n)‖ ^ 2 ≤
      2 * ((B - A + 1 : ℤ) : ℝ) ^ 2 / (H : ℝ) +
        4 * ((B - A + 1 : ℤ) : ℝ) / (H : ℝ) *
          ∑ r ∈ 𝒜          (1 : ℤ) ((H : ℤ) - 1),
            ‖∑ n ∈ 𝒜          A (B - r), e (f (n + r) - f n)‖ := by
  let N_int : ℤ := B - A + 1
  have hN_pos : (0 : ℝ) < (N_int : ℝ) := by
    have : 1 ≤ N_int := by dsimp [N_int]; omega
    exact_mod_cast this
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  let a : ℤ → ℂ := fun n => if n ∈ 𝒜          A B then e (f n) else 0
  let I_shift : Finset ℤ := 𝒜          (A - ((H : ℤ) - 1)) B
  let I_H : Finset ℤ := 𝒜          0 ((H : ℤ) - 1)
  -- Identity: H * ∑_{n ∈ Icc A B} e(f n) = ∑_{n ∈ I_shift} ∑_{h ∈ I_H} a(n + h)
  have h_shift_id : (H : ℂ) * ∑ n ∈ 𝒜          A B, e (f n) =
      ∑ n ∈ I_shift, ∑ h ∈ I_H, a (n + h) := by
    rw [𝓽              ]
    have h_inner : ∀ h ∈ I_H, ∑ n ∈ I_shift, a (n + h) = ∑ m ∈ 𝒜          A B, e (f m) := by
      intro h hh
      simp only [I_H, 𝒞             ] at hh
      have h_bij : ∑ n ∈ I_shift, a (n + h) = ∑ m ∈ I_shift.image (· + h), a m :=
        (𝓰                (fun x _ y _ hxy => add_right_cancel hxy)).symm
      rw [h_bij]
      have hsub : 𝒜          A B ⊆ I_shift.image (· + h) := by
        intro m hm
        simp only [𝒞             ] at hm
        simp only [𝓇               , I_shift, 𝒞             ]
        exact ⟨m - h, ⟨by omega, by omega⟩, by omega⟩
      rw [← 𝔦                 hsub]
      · refine 𝒢                rfl fun m hm => ?_
        simp only [a, if_pos hm]
      · intro m _ hm_not
        simp only [a, if_neg hm_not]
    rw [𝒢                rfl h_inner, 𝒻               ]
    have hcard : I_H.card = H := by
      simp only [I_H, 𝓜           ]
      omega
    rw [hcard, nsmul_eq_mul]
  -- Norm & Cauchy-Schwarz on I_shift
  have hnorm_eq : (H : ℝ) * ‖∑ n ∈ 𝒜          A B, e (f n)‖ =
      ‖∑ n ∈ I_shift, ∑ h ∈ I_H, a (n + h)‖ := by
    rw [← h_shift_id, norm_mul, 𝓸                   ]
  have hI_shift_card : (I_shift.card : ℝ) ≤ 2 * (N_int : ℝ) := by
    have hcard : I_shift.card = (B + 1 - (A - ((H : ℤ) - 1))).toNat := 𝓜            _ _
    have hle : B + 1 - (A - ((H : ℤ) - 1)) ≤ 2 * N_int := by
      dsimp [N_int]; omega
    have hnn : 0 ≤ B + 1 - (A - ((H : ℤ) - 1)) := by omega
    have : (I_shift.card : ℤ) ≤ 2 * N_int := by
      rw [hcard, 𝓘                   hnn]
      exact hle
    exact_mod_cast this
  have hCS : ((H : ℝ) * ‖∑ n ∈ 𝒜          A B, e (f n)‖) ^ 2 ≤
      2 * (N_int : ℝ) * ∑ n ∈ I_shift, ‖∑ h ∈ I_H, a (n + h)‖ ^ 2 := by
    rw [hnorm_eq]
    have htri : ‖∑ n ∈ I_shift, ∑ h ∈ I_H, a (n + h)‖ ≤
        ∑ n ∈ I_shift, ‖∑ h ∈ I_H, a (n + h)‖ := norm_sum_le _ _
    have hsq1 : ‖∑ n ∈ I_shift, ∑ h ∈ I_H, a (n + h)‖ ^ 2 ≤
        (∑ n ∈ I_shift, ‖∑ h ∈ I_H, a (n + h)‖) ^ 2 := by
      gcongr
    have hsq2 : (∑ n ∈ I_shift, ‖∑ h ∈ I_H, a (n + h)‖) ^ 2 ≤
        (I_shift.card : ℝ) * ∑ n ∈ I_shift, ‖∑ h ∈ I_H, a (n + h)‖ ^ 2 := by
      have := 𝔬                              I_shift (fun _ => (1 : ℝ))
        (fun n => ‖∑ h ∈ I_H, a (n + h)‖)
      simpa using this
    calc ‖∑ n ∈ I_shift, ∑ h ∈ I_H, a (n + h)‖ ^ 2
        ≤ (I_shift.card : ℝ) * ∑ n ∈ I_shift, ‖∑ h ∈ I_H, a (n + h)‖ ^ 2 := hsq1.trans hsq2
      _ ≤ 2 * (N_int : ℝ) * ∑ n ∈ I_shift, ‖∑ h ∈ I_H, a (n + h)‖ ^ 2 := by
          gcongr
  -- Expand ∑_{n ∈ I_shift} ‖∑_{h ∈ I_H} a(n+h)‖^2
  have hexpand : ∑ n ∈ I_shift, ‖∑ h ∈ I_H, a (n + h)‖ ^ 2 =
      ((∑ h1 ∈ I_H, ∑ h2 ∈ I_H, ∑ n ∈ I_shift, a (n + h1) * star (a (n + h2))).re) := by
    have h_complex : ((∑ n ∈ I_shift, ‖∑ h ∈ I_H, a (n + h)‖ ^ 2 : ℝ) : ℂ) =
        ∑ h1 ∈ I_H, ∑ h2 ∈ I_H, ∑ n ∈ I_shift, a (n + h1) * star (a (n + h2)) := by
      have hterm : ∀ n : ℤ, ((‖∑ h ∈ I_H, a (n + h)‖ ^ 2 : ℝ) : ℂ) =
          ∑ h1 ∈ I_H, ∑ h2 ∈ I_H, a (n + h1) * star (a (n + h2)) := by
        intro n
        have h1 : ((‖∑ h ∈ I_H, a (n + h)‖ ^ 2 : ℝ) : ℂ) =
            (∑ h ∈ I_H, a (n + h)) * starRingEnd ℂ (∑ h ∈ I_H, a (n + h)) := by
          rw [𝓷               , 𝓗                        ]
        rw [h1, map_sum, 𝔛             ]
        refine 𝒢                rfl fun h1 _ => ?_
        rw [𝒾             ]
        rfl
      rw [𝕚                 ]
      rw [𝒢                rfl fun n _ => hterm n, 𝓽              ]
      refine 𝒢                rfl fun h1 _ => 𝓽              
    have := congr_arg 𝔸          h_complex
    simpa only [𝓨                ] using this
  -- Helper for off-diagonal shift sum
  have h_off_diag : ∀ h_lo : ℤ, ∀ r : ℤ,
      h_lo ∈ I_H → 0 < r → h_lo + r ∈ I_H →
      ∑ n ∈ I_shift, a (n + (h_lo + r)) * star (a (n + h_lo)) =
        ∑ m ∈ 𝒜          A (B - r), e (f (m + r) - f m) := by
    intro h_lo r hh_lo hr hh_hi
    simp only [I_H, 𝒞             ] at hh_lo hh_hi
    have h_bij : ∑ n ∈ I_shift, a (n + (h_lo + r)) * star (a (n + h_lo)) =
        ∑ m ∈ I_shift.image (· + h_lo), a (m + r) * star (a m) := by
      rw [𝓰                (fun x _ y _ hxy => add_right_cancel hxy)]
      refine 𝒢                rfl fun n _ => ?_
      rw [show n + h_lo + r = n + (h_lo + r) by ring]
    rw [h_bij]
    have hsub : 𝒜          A (B - r) ⊆ I_shift.image (· + h_lo) := by
      intro m hm
      simp only [𝒞             ] at hm
      simp only [𝓇               , I_shift, 𝒞             ]
      exact ⟨m - h_lo, ⟨by omega, by omega⟩, by omega⟩
    rw [← 𝔦                 hsub]
    · refine 𝒢                rfl fun m hm => ?_
      simp only [𝒞             ] at hm
      have hm1 : m ∈ 𝒜          A B := 𝒞.mpr              ⟨hm.1, by omega⟩
      have hm2 : m + r ∈ 𝒜          A B := 𝒞.mpr              ⟨by omega, by omega⟩
      simp only [a, if_pos hm1, if_pos hm2]
      exact (e_sub (f (m + r)) (f m)).symm
    · intro m _ hm_not
      simp only [𝒞             , not_and, not_le] at hm_not
      by_cases hm1 : m ∈ 𝒜          A B
      · have hm1' := 𝒞.mp              hm1
        have hm2_not : m + r ∉ 𝒜          A B := by
          simp only [𝒞             , not_and, not_le]
          intro _; have := hm_not hm1'.1; omega
        simp only [a, if_pos hm1, if_neg hm2_not, zero_mul]
      · simp only [a, if_neg hm1, star_zero, mul_zero]
  -- Bound each pair (h1, h2) ∈ I_H × I_H
  have h_pair_bound : ∀ h1 h2 : ℤ, h1 ∈ I_H → h2 ∈ I_H →
      (∑ n ∈ I_shift, a (n + h1) * star (a (n + h2))).re ≤
        if h1 = h2 then (N_int : ℝ)
        else ‖∑ m ∈ 𝒜          A (B - |h1 - h2|), e (f (m + |h1 - h2|) - f m)‖ := by
    intro h1 h2 hh1 hh2
    have hh1' := 𝒞.mp              hh1
    have hh2' := 𝒞.mp              hh2
    by_cases heq : h1 = h2
    · subst heq
      simp only [↓reduceIte]
      have hsum_norm : ∑ n ∈ I_shift, a (n + h1) * star (a (n + h1)) =
          ((∑ n ∈ I_shift, ‖a (n + h1)‖ ^ 2 : ℝ) : ℂ) := by
        rw [𝕚                 ]
        refine 𝒢                rfl fun n _ => ?_
        rw [show star (a (n + h1)) = starRingEnd ℂ (a (n + h1)) from rfl,
          𝓷               , 𝓗                        ]
      rw [hsum_norm, 𝓨                ]
      have h_bij : ∑ n ∈ I_shift, ‖a (n + h1)‖ ^ 2 = ∑ m ∈ I_shift.image (· + h1), ‖a m‖ ^ 2 :=
        (𝓰                (f := fun m => ‖a m‖ ^ 2)
          (fun x _ y _ hxy => add_right_cancel hxy)).symm
      rw [h_bij]
      have hsub : 𝒜          A B ⊆ I_shift.image (· + h1) := by
        intro m hm
        simp only [𝒞             ] at hm
        simp only [𝓇               , I_shift, 𝒞             ]
        exact ⟨m - h1, ⟨by omega, by omega⟩, by omega⟩
      have h_eq : ∑ m ∈ I_shift.image (· + h1), ‖a m‖ ^ 2 = ∑ _m ∈ 𝒜          A B, (1 : ℝ) := by
        rw [← 𝔦                 hsub]
        · refine 𝒢                rfl fun m hm => ?_
          simp only [a, if_pos hm, norm_e, one_pow]
        · intro m _ hm_not
          simp only [a, if_neg hm_not, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow]
      rw [h_eq, 𝒻               , nsmul_eq_mul, mul_one]
      have hcard : (𝒜          A B).card = N_int.toNat := by
        dsimp [N_int]; rw [𝓜           ]; ring_nf
      have hnn : 0 ≤ N_int := by dsimp [N_int]; omega
      rw [hcard, ← 𝔹               , 𝓘                   hnn]
    · simp only [heq, ↓reduceIte]
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · set r := h2 - h1
        have hr_abs : |h1 - h2| = r := by rw [abs_of_neg (by omega)]; ring
        rw [hr_abs]
        have hconj_re : (∑ n ∈ I_shift, a (n + h1) * star (a (n + h2))).re =
            (∑ n ∈ I_shift, a (n + h2) * star (a (n + h1))).re := by
          have h1c : star (∑ n ∈ I_shift, a (n + h1) * star (a (n + h2))) =
              ∑ n ∈ I_shift, a (n + h2) * star (a (n + h1)) := by
            rw [star_sum]
            refine 𝒢                rfl fun n _ => ?_
            rw [star_mul, star_star, mul_comm]
          rw [← h1c]
          change _ = (starRingEnd ℂ _).re
          rw [𝕫              ]
        rw [hconj_re, show h2 = h1 + r by ring, h_off_diag h1 r hh1 (by omega) (by simpa [r] using hh2)]
        exact 𝔣                  _
      · set r := h1 - h2
        have hr_abs : |h1 - h2| = r := abs_of_pos (by omega)
        rw [hr_abs, show h1 = h2 + r by ring, h_off_diag h2 r hh2 (by omega) (by simpa [r] using hh1)]
        exact 𝔣                  _
  -- Sum h_pair_bound over (h1, h2) ∈ I_H × I_H
  have hsum_bound : ∑ n ∈ I_shift, ‖∑ h ∈ I_H, a (n + h)‖ ^ 2 ≤
      (H : ℝ) * (N_int : ℝ) +
        2 * (H : ℝ) * ∑ r ∈ 𝒜          (1 : ℤ) ((H : ℤ) - 1),
          ‖∑ m ∈ 𝒜          A (B - r), e (f (m + r) - f m)‖ := by
    rw [hexpand, 𝔀             ]
    calc ∑ h1 ∈ I_H, (∑ h2 ∈ I_H, ∑ n ∈ I_shift, a (n + h1) * star (a (n + h2))).re
        = ∑ h1 ∈ I_H, ∑ h2 ∈ I_H, (∑ n ∈ I_shift, a (n + h1) * star (a (n + h2))).re := by
          refine 𝒢                rfl fun h1 _ => 𝔀              _ _
      _ ≤ ∑ h1 ∈ I_H, ∑ h2 ∈ I_H,
            (if h1 = h2 then (N_int : ℝ)
             else ‖∑ m ∈ 𝒜          A (B - |h1 - h2|), e (f (m + |h1 - h2|) - f m)‖) := by
          gcongr with h1 hh1 h2 hh2
          exact h_pair_bound h1 h2 hh1 hh2
      _ = ∑ p ∈ I_H ×ˢ I_H,
            (if p.1 = p.2 then (N_int : ℝ)
             else ‖∑ m ∈ 𝒜          A (B - |p.1 - p.2|), e (f (m + |p.1 - p.2|) - f m)‖) := by
          rw [← 𝔡                  ]
      _ = ∑ p ∈ (I_H ×ˢ I_H).filter (fun p => p.1 = p.2), (N_int : ℝ) +
          ∑ p ∈ (I_H ×ˢ I_H).filter (fun p => p.1 ≠ p.2),
            ‖∑ m ∈ 𝒜          A (B - |p.1 - p.2|), e (f (m + |p.1 - p.2|) - f m)‖ := by
          rw [← ę                                    (I_H ×ˢ I_H) (fun p => p.1 = p.2)]
          congr 1
          · refine 𝒢                rfl fun p hp => ?_
            simp [(𝒪.mp                 hp).2]
          · refine 𝒢                rfl fun p hp => ?_
            simp [(𝒪.mp                 hp).2]
      _ ≤ (H : ℝ) * (N_int : ℝ) +
          2 * (H : ℝ) * ∑ r ∈ 𝒜          (1 : ℤ) ((H : ℤ) - 1),
            ‖∑ m ∈ 𝒜          A (B - r), e (f (m + r) - f m)‖ := by
          gcongr
          · have hdiag : ((I_H ×ˢ I_H).filter (fun p => p.1 = p.2)).card = H := by
              have : (I_H ×ˢ I_H).filter (fun p => p.1 = p.2) = I_H.image (fun h => (h, h)) := by
                ext ⟨x, y⟩
                simp only [𝒪                , 𝓅                 , 𝓇               ]
                constructor
                · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl⟩
                · rintro ⟨h, hh, hxy⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy; exact ⟨⟨hh, hh⟩, rfl⟩
              rw [this, 𝔭                              _ (fun x y h => (Prod.mk.inj h).1)]
              simp only [I_H, 𝓜           ]; omega
            rw [𝒻               , hdiag, nsmul_eq_mul]
          · have hmap : ∀ p ∈ (I_H ×ˢ I_H).filter (fun p => p.1 ≠ p.2),
                |p.1 - p.2| ∈ 𝒜          (1 : ℤ) ((H : ℤ) - 1) := by
              intro p hp
              simp only [𝒪                , 𝓅                 , I_H, 𝒞             ] at hp
              simp only [𝒞             ]
              have h1 : 1 ≤ |p.1 - p.2| := 𝖃              (sub_ne_zero.mpr hp.2)
              have h2 : |p.1 - p.2| ≤ (H : ℤ) - 1 := abs_le.mpr ⟨by omega, by omega⟩
              exact ⟨h1, h2⟩
            rw [← 𝓑                               hmap
              (fun p => ‖∑ m ∈ 𝒜          A (B - |p.1 - p.2|), e (f (m + |p.1 - p.2|) - f m)‖)]
            rw [𝒾             ]
            gcongr with r hr
            have hfiber_sum : ∑ p ∈ ((I_H ×ˢ I_H).filter (fun p => p.1 ≠ p.2)).filter
                (fun p => |p.1 - p.2| = r),
                ‖∑ m ∈ 𝒜          A (B - |p.1 - p.2|), e (f (m + |p.1 - p.2|) - f m)‖ =
                ((((I_H ×ˢ I_H).filter (fun p => p.1 ≠ p.2)).filter
                  (fun p => |p.1 - p.2| = r)).card : ℝ) *
                  ‖∑ m ∈ 𝒜          A (B - r), e (f (m + r) - f m)‖ := by
              rw [← nsmul_eq_mul, ← 𝒻               ]
              refine 𝒢                rfl fun p hp => ?_
              rw [(𝒪.mp                 hp).2]
            rw [hfiber_sum]
            have hfiber_card : (((I_H ×ˢ I_H).filter (fun p => p.1 ≠ p.2)).filter
                (fun p => |p.1 - p.2| = r)).card ≤ 2 * H := by
              let F1 := I_H.image (fun h2 => (h2 + r, h2))
              let F2 := I_H.image (fun h1 => (h1, h1 + r))
              have hsub : ((I_H ×ˢ I_H).filter (fun p => p.1 ≠ p.2)).filter
                  (fun p => |p.1 - p.2| = r) ⊆ F1 ∪ F2 := by
                intro ⟨x, y⟩ hp
                simp only [𝒪                , 𝓅                 ] at hp
                simp only [𝓖               , F1, F2, 𝓇               ]
                rcases lt_or_gt_of_ne hp.1.2 with hlt | hgt
                · right; refine ⟨x, hp.1.1.1, ?_⟩
                  have : y - x = r := by rw [← hp.2, abs_of_neg (by omega)]; ring
                  ext <;> dsimp <;> omega
                · left; refine ⟨y, hp.1.1.2, ?_⟩
                  have : x - y = r := by rw [← hp.2, abs_of_pos (by omega)]
                  ext <;> dsimp <;> omega
              calc (((I_H ×ˢ I_H).filter (fun p => p.1 ≠ p.2)).filter
                    (fun p => |p.1 - p.2| = r)).card
                  ≤ (F1 ∪ F2).card := 𝓆                   hsub
                _ ≤ F1.card + F2.card := 𝔟                    _ _
                _ ≤ I_H.card + I_H.card := add_le_add 𝓻                    𝓻                   
                _ = 2 * H := by
                    have : I_H.card = H := by simp only [I_H, 𝓜           ]; omega
                    omega
            have hcard_r : ((((I_H ×ˢ I_H).filter (fun p => p.1 ≠ p.2)).filter
                (fun p => |p.1 - p.2| = r)).card : ℝ) ≤ 2 * (H : ℝ) := by
              exact_mod_cast hfiber_card
            gcongr
  -- Combine hCS and hsum_bound and divide by H^2
  have h_comb : (H : ℝ) ^ 2 * ‖∑ n ∈ 𝒜          A B, e (f n)‖ ^ 2 ≤
      2 * (N_int : ℝ) * ((H : ℝ) * (N_int : ℝ) +
        2 * (H : ℝ) * ∑ r ∈ 𝒜          (1 : ℤ) ((H : ℤ) - 1),
          ‖∑ m ∈ 𝒜          A (B - r), e (f (m + r) - f m)‖) := by
    calc (H : ℝ) ^ 2 * ‖∑ n ∈ 𝒜          A B, e (f n)‖ ^ 2
        = ((H : ℝ) * ‖∑ n ∈ 𝒜          A B, e (f n)‖) ^ 2 := by ring
      _ ≤ 2 * (N_int : ℝ) * ∑ n ∈ I_shift, ‖∑ h ∈ I_H, a (n + h)‖ ^ 2 := hCS
      _ ≤ 2 * (N_int : ℝ) * ((H : ℝ) * (N_int : ℝ) +
          2 * (H : ℝ) * ∑ r ∈ 𝒜          (1 : ℤ) ((H : ℤ) - 1),
            ‖∑ m ∈ 𝒜          A (B - r), e (f (m + r) - f m)‖) := by gcongr
  rw [← le_div_iff₀' (by positivity : 0 < (H : ℝ) ^ 2)] at h_comb
  calc ‖∑ n ∈ 𝒜          A B, e (f n)‖ ^ 2
      ≤ (2 * (N_int : ℝ) * ((H : ℝ) * (N_int : ℝ) +
          2 * (H : ℝ) * ∑ r ∈ 𝒜          (1 : ℤ) ((H : ℤ) - 1),
            ‖∑ m ∈ 𝒜          A (B - r), e (f (m + r) - f m)‖)) / (H : ℝ) ^ 2 := h_comb
    _ = 2 * ((B - A + 1 : ℤ) : ℝ) ^ 2 / (H : ℝ) +
          4 * ((B - A + 1 : ℤ) : ℝ) / (H : ℝ) *
            ∑ r ∈ 𝒜          (1 : ℤ) ((H : ℤ) - 1),
              ‖∑ n ∈ 𝒜          A (B - r), e (f (n + r) - f n)‖ := by
        dsimp [N_int]; field_simp; ring

/-! ## Part 2: Non-Integer Exponents via Van der Corput Derivative Tests -/

lemma sin_ge_half_mul {φ : ℝ} (h0 : 0 ≤ φ) (hpi : φ ≤ Real.pi / 2) : φ / 2 ≤ 𝒯        φ := by
  by_cases h1 : φ ≤ Real.pi / 3
  · have h_int : 𝒯        φ = ∫ x in (0 : ℝ)..φ, 𝒸        x := by
      have hfc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => 𝕠                   x) (𝔁.intervalIntegrable                   0 φ)
      rw [hfc, 𝖂            , sub_zero]
    rw [h_int]
    have h_mono : ∀ x ∈ Set.Icc (0 : ℝ) φ, (1 / 2 : ℝ) ≤ 𝒸        x := by
      intro x hx
      have hx_le : x ≤ Real.pi / 3 := hx.2.trans h1
      have hcos_anti : 𝒸        (Real.pi / 3) ≤ 𝒸        x :=
        𝕖.antitoneOn                     ⟨hx.1, by linarith [𝒲          ]⟩
          ⟨by positivity, by linarith [𝒲          ]⟩ hx_le
      simpa [Ŋ                    ] using hcos_anti
    have h_lb := intervalIntegral.integral_mono_on h0
      (continuous_const.intervalIntegrable (μ := 𝒥                   ) 0 φ)
      (𝔁.intervalIntegrable                   0 φ) h_mono
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h_lb
    linarith
  · push Not at h1
    have hsin_mono : 𝒯        (Real.pi / 3) ≤ 𝒯        φ :=
      𝔜.monotoneOn                     ⟨by linarith [𝒲          ], by linarith [𝒲          ]⟩
        ⟨by linarith [𝒲          ], hpi⟩ h1.le
    rw [Ľ                    ] at hsin_mono
    have h_pi_lt : Real.pi < 3.15 := ń            
    have h_sqrt : (1.7 : ℝ) < 𝒬         3 := by
      rw [Ņ            (by norm_num)]
      norm_num
    linarith

lemma e_sub_one_inv {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    e θ - 1 ≠ 0 ∧
      1 / (e θ - 1) = -1 / 2 - (Complex.I / 2) * ((𝒸        (Real.pi * θ) / 𝒯        (Real.pi * θ) : ℝ) : ℂ) := by
  have hpi0 : 0 < Real.pi * θ := mul_pos 𝒲           h0
  have hpi1 : Real.pi * θ < Real.pi := by nlinarith [𝒲          ]
  have hsin_pos : 0 < 𝒯        (Real.pi * θ) := 𝓍                            hpi0 hpi1
  have hsin_ne : 𝒯        (Real.pi * θ) ≠ 0 := hsin_pos.ne'
  have h_prod : (e θ - 1) * (-1 / 2 - (Complex.I / 2) *
      ((𝒸        (Real.pi * θ) / 𝒯        (Real.pi * θ) : ℝ) : ℂ)) = 1 := by
    have he_eq : e θ = (𝒸        (2 * (Real.pi * θ)) : ℂ) + (𝒯        (2 * (Real.pi * θ)) : ℂ) * Complex.I := by
      unfold e
      rw [show 2 * Real.pi * Complex.I * (θ : ℂ) = ((2 * (Real.pi * θ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      rw [𝔈                , 𝔃                 , 𝔂                 ]
    have hsin_sq : 𝒸        (Real.pi * θ) ^ 2 + 𝒯        (Real.pi * θ) ^ 2 = 1 :=
      𝓶                      (Real.pi * θ)
    have hsin_ne_c : ((𝒯        (Real.pi * θ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsin_ne
    have hsin_sq_c : ((𝒸        (Real.pi * θ) : ℝ) : ℂ) ^ 2 + ((𝒯        (Real.pi * θ) : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast hsin_sq
    set c : ℂ := ((𝒸        (Real.pi * θ) : ℝ) : ℂ)
    set s : ℂ := ((𝒯        (Real.pi * θ) : ℝ) : ℂ)
    have h1_cs : e θ - 1 = 2 * s * (-s + c * Complex.I) := by
      rw [he_eq, 𝕴               , Ļ               ]
      simp only [𝖝                 , ā                 , 𝖞                 ,
        𝖟                 , Ā                   ]
      change (2 * c ^ 2 - 1 + 2 * s * c * Complex.I) - 1 = 2 * s * (-s + c * Complex.I)
      linear_combination (2 : ℂ) * hsin_sq_c
    have h2_cs : (-1 / 2 - Complex.I / 2 * ((𝒸        (Real.pi * θ) / 𝒯        (Real.pi * θ) : ℝ) : ℂ)) =
        (-s - c * Complex.I) / (2 * s) := by
      rw [Ă                 ]
      change -1 / 2 - Complex.I / 2 * (c / s) = (-s - c * Complex.I) / (2 * s)
      field_simp [hsin_ne_c]
    rw [h1_cs, h2_cs]
    calc 2 * s * (-s + c * Complex.I) * ((-s - c * Complex.I) / (2 * s))
        = (-s + c * Complex.I) * (-s - c * Complex.I) := by field_simp [hsin_ne_c]
      _ = s ^ 2 - c ^ 2 * Complex.I ^ 2 := by ring
      _ = c ^ 2 + s ^ 2 := by simp only [Đ           ]; ring
      _ = 1 := hsin_sq_c
  have hne : e θ - 1 ≠ 0 := by
    intro h0'; rw [h0', zero_mul] at h_prod; exact zero_ne_one h_prod
  refine ⟨hne, ?_⟩
  rw [one_div]
  exact inv_eq_of_mul_eq_one_right h_prod

lemma norm_e_sub_one_inv {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ‖1 / (e θ - 1)‖ = 1 / (2 * 𝒯        (Real.pi * θ)) := by
  have hpi0 : 0 < Real.pi * θ := mul_pos 𝒲           h0
  have hpi1 : Real.pi * θ < Real.pi := by nlinarith [𝒲          ]
  have hsin_pos : 0 < 𝒯        (Real.pi * θ) := 𝓍                            hpi0 hpi1
  rw [(e_sub_one_inv h0 h1).2]
  have hnorm_sq : ‖-1 / 2 - (Complex.I / 2) * ((𝒸        (Real.pi * θ) / 𝒯        (Real.pi * θ) : ℝ) : ℂ)‖ ^ 2 =
      (1 / (2 * 𝒯        (Real.pi * θ))) ^ 2 := by
    have hz : -1 / 2 - (Complex.I / 2) * ((𝒸        (Real.pi * θ) / 𝒯        (Real.pi * θ) : ℝ) : ℂ) =
        ((-1 / 2 : ℝ) : ℂ) + ((-(𝒸        (Real.pi * θ) / (2 * 𝒯        (Real.pi * θ))) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hz, ← 𝓗                        ]
    simp only [ć                       ]
    have hsin_sq : 𝒸        (Real.pi * θ) ^ 2 + 𝒯        (Real.pi * θ) ^ 2 = 1 :=
      𝓶                      (Real.pi * θ)
    have hsin_ne : 𝒯        (Real.pi * θ) ≠ 0 := hsin_pos.ne'
    field_simp
    nlinarith [hsin_sq]
  have h_pos : 0 ≤ 1 / (2 * 𝒯        (Real.pi * θ)) := by positivity
  exact sq_eq_sq₀ (norm_nonneg _) h_pos |>.mp hnorm_sq

lemma cot_pi_sub_nonneg {x y : ℝ} (hx0 : 0 < x) (hxy : x ≤ y) (hy1 : y < 1) :
    0 ≤ 𝒸        (Real.pi * x) / 𝒯        (Real.pi * x) -
      𝒸        (Real.pi * y) / 𝒯        (Real.pi * y) := by
  have hsx : 0 < 𝒯        (Real.pi * x) :=
    𝓍                            (mul_pos 𝒲           hx0) (by nlinarith [𝒲          ])
  have hsy : 0 < 𝒯        (Real.pi * y) :=
    𝓍                            (mul_pos 𝒲           (hx0.trans_le hxy)) (by nlinarith [𝒲          ])
  rw [div_sub_div _ _ hsx.ne' hsy.ne']
  apply div_nonneg _ (mul_pos hsx hsy).le
  have hsub : 𝒯        (Real.pi * y - Real.pi * x) =
      𝒯        (Real.pi * y) * 𝒸        (Real.pi * x) -
        𝒸        (Real.pi * y) * 𝒯        (Real.pi * x) := by
    rw [ļ           ]
  have h_eq : 𝒸        (Real.pi * x) * 𝒯        (Real.pi * y) -
      𝒯        (Real.pi * x) * 𝒸        (Real.pi * y) =
      𝒯        (Real.pi * y - Real.pi * x) := by
    linarith [hsub]
  rw [h_eq]
  apply 𝓳                                 
  · nlinarith [𝒲          ]
  · nlinarith [𝒲          ]

/-- Kusmin-Landau first derivative test for exponential sums. -/
lemma kusmin_landau (f : ℤ → ℝ) (A B : ℤ) (hAB : A ≤ B) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 2)
    (hdiff : ∀ n ∈ 𝒜          A (B - 1), lam ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ 1 - lam)
    (hmono : ∀ n m : ℤ, A ≤ n → n ≤ m → m ≤ B - 1 → f (n + 1) - f n ≤ f (m + 1) - f m) :
    ‖∑ n ∈ 𝒜          A B, e (f n)‖ ≤ 3 / lam := by
  by_cases hAB_eq : A = B
  · subst hAB_eq
    simp only [𝔷              , 𝔞                   , norm_e]
    rw [le_div_iff₀ hlam0]
    linarith
  · have hAB_lt : A < B := lt_of_le_of_ne hAB hAB_eq
    set C : ℤ := B - 1
    have hAC : A ≤ C := by omega
    have hsplit : ∑ n ∈ 𝒜          A B, e (f n) =
        (∑ n ∈ 𝒜          A C, e (f n)) + e (f B) := by
      have h_eq : 𝒜          A B = insert B (𝒜          A C) := by
        ext n; simp only [𝓉                , 𝒞             , C]; omega
      rw [h_eq, 𝓈                 (by simp [C])]
      ring
    let g : ℤ → ℂ := fun n => 1 / (e (f (n + 1) - f n) - 1)
    have hg_id : ∀ n ∈ 𝒜          A C, e (f n) = (e (f (n + 1)) - e (f n)) * g n := by
      intro n hn
      have hdn := hdiff n hn
      have h0 : 0 < f (n + 1) - f n := lt_of_lt_of_le hlam0 hdn.1
      have h1 : f (n + 1) - f n < 1 := lt_of_le_of_lt hdn.2 (by linarith)
      have hne := (e_sub_one_inv h0 h1).1
      have hexp : e (f (n + 1)) - e (f n) = e (f n) * (e (f (n + 1) - f n) - 1) := by
        rw [mul_sub, mul_one, ← e_add, add_sub_cancel]
      rw [hexp, mul_assoc, mul_one_div_cancel hne, mul_one]
    -- Summation by parts on Icc A C
    have hsbp : ∑ n ∈ 𝒜          A C, (e (f (n + 1)) - e (f n)) * g n =
        e (f B) * g C - e (f A) * g A +
          ∑ n ∈ 𝒜          A (C - 1), e (f (n + 1)) * (g n - g (n + 1)) := by
      have h_sub_sum : ∑ n ∈ 𝒜          A C, (e (f (n + 1)) - e (f n)) * g n =
          ∑ n ∈ 𝒜          A C, e (f (n + 1)) * g n - ∑ n ∈ 𝒜          A C, e (f n) * g n := by
        rw [← 𝓬                     ]
        refine 𝒢                rfl fun n _ => ?_
        ring
      rw [h_sub_sum]
      have h1 : ∑ n ∈ 𝒜          A C, e (f (n + 1)) * g n =
          e (f B) * g C + ∑ n ∈ 𝒜          A (C - 1), e (f (n + 1)) * g n := by
        have h_eq : 𝒜          A C = insert C (𝒜          A (C - 1)) := by
          ext n; simp only [𝓉                , 𝒞             ]; omega
        rw [h_eq, 𝓈                 (by simp), show C + 1 = B by dsimp [C]; omega]
      have h2 : ∑ n ∈ 𝒜          A C, e (f n) * g n =
          e (f A) * g A + ∑ n ∈ 𝒜          A (C - 1), e (f (n + 1)) * g (n + 1) := by
        have h_eq : 𝒜          A C = insert A (𝒜          (A + 1) C) := by
          ext n; simp only [𝓉                , 𝒞             ]; omega
        rw [h_eq, 𝓈                 (by simp)]
        congr 1
        have himg : 𝒜          (A + 1) C = (𝒜          A (C - 1)).image (· + 1) := by
          ext m; simp only [𝒞             , 𝓇               ]
          constructor
          · intro hm; exact ⟨m - 1, ⟨by omega, by omega⟩, by omega⟩
          · rintro ⟨n, hn, rfl⟩; omega
        rw [himg, 𝓰                (fun x _ y _ hxy => add_right_cancel hxy)]
      rw [h1, h2]
      have h_diff_sum : ∑ n ∈ 𝒜          A (C - 1), e (f (n + 1)) * g n -
          ∑ n ∈ 𝒜          A (C - 1), e (f (n + 1)) * g (n + 1) =
          ∑ n ∈ 𝒜          A (C - 1), e (f (n + 1)) * (g n - g (n + 1)) := by
        rw [← 𝓬                     ]
        refine 𝒢                rfl fun n _ => ?_; ring
      calc e (f B) * g C + ∑ n ∈ 𝒜          A (C - 1), e (f (n + 1)) * g n -
            (e (f A) * g A + ∑ n ∈ 𝒜          A (C - 1), e (f (n + 1)) * g (n + 1))
          = e (f B) * g C - e (f A) * g A +
              (∑ n ∈ 𝒜          A (C - 1), e (f (n + 1)) * g n -
               ∑ n ∈ 𝒜          A (C - 1), e (f (n + 1)) * g (n + 1)) := by ring
        _ = e (f B) * g C - e (f A) * g A +
              ∑ n ∈ 𝒜          A (C - 1), e (f (n + 1)) * (g n - g (n + 1)) := by
            rw [h_diff_sum]
    have hsum_eq : ∑ n ∈ 𝒜          A C, e (f n) =
        e (f B) * g C - e (f A) * g A +
          ∑ n ∈ 𝒜          A (C - 1), e (f (n + 1)) * (g n - g (n + 1)) := by
      rw [𝒢                rfl hg_id, hsbp]
    have hpi_sin : lam ≤ 𝒯        (Real.pi * lam) := by
      have h_le_pi2 : Real.pi * lam ≤ Real.pi / 2 := by nlinarith [𝒲          ]
      have h1 := sin_ge_half_mul (mul_pos 𝒲           hlam0).le h_le_pi2
      have hpi_gt : (2 : ℝ) < Real.pi := by linarith [𝔴               ]
      nlinarith
    have hg_bound : ∀ n ∈ 𝒜          A C, ‖g n‖ ≤ 1 / (2 * 𝒯        (Real.pi * lam)) := by
      intro n hn
      have hdn := hdiff n hn
      have h0 : 0 < f (n + 1) - f n := lt_of_lt_of_le hlam0 hdn.1
      have h1 : f (n + 1) - f n < 1 := lt_of_le_of_lt hdn.2 (by linarith)
      have hsin_lam_pos : 0 < 𝒯        (Real.pi * lam) :=
        𝓍                            (mul_pos 𝒲           hlam0) (by nlinarith [𝒲          ])
      rw [show ‖g n‖ = ‖1 / (e (f (n + 1) - f n) - 1)‖ from rfl, norm_e_sub_one_inv h0 h1]
      apply one_div_le_one_div_of_le (by positivity)
      have hsin_pos : 𝒯        (Real.pi * lam) ≤ 𝒯        (Real.pi * (f (n + 1) - f n)) := by
        rcases le_total (f (n + 1) - f n) (1 / 2) with hle | hge
        · exact 𝔜.monotoneOn                    
            ⟨by nlinarith [𝒲          ], by nlinarith [𝒲          ]⟩
            ⟨by nlinarith [𝒲          ], by nlinarith [𝒲          ]⟩
            (by nlinarith [𝒲          ])
        · have hsymm : 𝒯        (Real.pi * (f (n + 1) - f n)) =
              𝒯        (Real.pi * (1 - (f (n + 1) - f n))) := by
            rw [← 𝕹              ]; congr 1; ring
          rw [hsymm]
          exact 𝔜.monotoneOn                    
            ⟨by nlinarith [𝒲          ], by nlinarith [𝒲          ]⟩
            ⟨by nlinarith [𝒲          ], by nlinarith [𝒲          ]⟩
            (by nlinarith [𝒲          , hdn.2])
      linarith
    have hdiff_bound : ∑ n ∈ 𝒜          A (C - 1), ‖g n - g (n + 1)‖ ≤
        𝒸        (Real.pi * lam) / 𝒯        (Real.pi * lam) := by
      have h_cot_term : ∀ n ∈ 𝒜          A (C - 1), ‖g n - g (n + 1)‖ =
          (1 / 2 : ℝ) * (𝒸        (Real.pi * (f (n + 1) - f n)) / 𝒯        (Real.pi * (f (n + 1) - f n)) -
            𝒸        (Real.pi * (f (n + 2) - f (n + 1))) / 𝒯        (Real.pi * (f (n + 2) - f (n + 1)))) := by
        intro n hn
        simp only [𝒞             ] at hn
        have hn1 : n ∈ 𝒜          A C := 𝒞.mpr              ⟨hn.1, by omega⟩
        have hn2 : n + 1 ∈ 𝒜          A C := 𝒞.mpr              ⟨by omega, by omega⟩
        have hdn1 := hdiff n hn1
        have hdn2 := hdiff (n + 1) hn2
        have hg1 := (e_sub_one_inv (lt_of_lt_of_le hlam0 hdn1.1) (lt_of_le_of_lt hdn1.2 (by linarith))).2
        have hg2 := (e_sub_one_inv (lt_of_lt_of_le hlam0 hdn2.1) (lt_of_le_of_lt hdn2.2 (by linarith))).2
        have hd_sub : g n - g (n + 1) = (Complex.I / 2) *
            (((𝒸        (Real.pi * (f (n + 2) - f (n + 1))) / 𝒯        (Real.pi * (f (n + 2) - f (n + 1))) -
              𝒸        (Real.pi * (f (n + 1) - f n)) / 𝒯        (Real.pi * (f (n + 1) - f n)) : ℝ) : ℂ)) := by
          dsimp [g]
          rw [hg1, hg2]
          push_cast; ring
        rw [hd_sub, norm_mul, norm_div, 𝔾             , 𝔧               , 𝓴                ,
          𝔵               ]
        have h_nonpos : 𝒸        (Real.pi * (f (n + 2) - f (n + 1))) / 𝒯        (Real.pi * (f (n + 2) - f (n + 1))) -
            𝒸        (Real.pi * (f (n + 1) - f n)) / 𝒯        (Real.pi * (f (n + 1) - f n)) ≤ 0 := by
          have hm := hmono n (n + 1) hn.1 (by omega) (by dsimp [C] at hn ⊢; omega)
          have hnn := cot_pi_sub_nonneg (lt_of_lt_of_le hlam0 hdn1.1) (by linarith)
            (lt_of_le_of_lt hdn2.2 (by linarith))
          rw [show (n + 1 + 1 : ℤ) = n + 2 by ring] at hnn
          linarith
        rw [abs_of_nonpos h_nonpos]
        ring
      rw [𝒢                rfl h_cot_term, ← 𝒾             ]
      let cot_seq : ℤ → ℝ := fun n =>
        𝒸        (Real.pi * (f (n + 1) - f n)) / 𝒯        (Real.pi * (f (n + 1) - f n))
      by_cases hA_le : A ≤ C - 1
      · have h_tele : ∑ n ∈ 𝒜          A (C - 1), (cot_seq n - cot_seq (n + 1)) =
            cot_seq A - cot_seq C := by
          have hcard : 𝒜          A (C - 1) = 𝖁            (fun k : ℕ => A + (k : ℤ))
              (𝒦            ((C - 1 - A + 1).toNat)) := by
            ext m
            simp only [𝒞             , 𝓇               , 𝒷               ]
            constructor
            · intro hm; refine ⟨(m - A).toNat, ?_, ?_⟩ <;> omega
            · rintro ⟨k, hk, rfl⟩; omega
          rw [hcard, 𝓰                (fun x _ y _ hxy => by omega)]
          have h_sum := 𝕍                     (fun k : ℕ => cot_seq (A + (k : ℤ)))
            ((C - 1 - A + 1).toNat)
          simp only [Nat.cast_zero, add_zero] at h_sum
          convert h_sum using 2
          · simp; ring
          · have : A + (((C - 1 - A + 1).toNat : ℕ) : ℤ) = C := by omega
            rw [this]
        have h_eq_tele : ∑ n ∈ 𝒜          A (C - 1),
            (𝒸        (Real.pi * (f (n + 1) - f n)) / 𝒯        (Real.pi * (f (n + 1) - f n)) -
              𝒸        (Real.pi * (f (n + 2) - f (n + 1))) / 𝒯        (Real.pi * (f (n + 2) - f (n + 1)))) =
            cot_seq A - cot_seq C := by
          convert h_tele using 2 with n
          dsimp [cot_seq]; rw [show (n + 1 + 1 : ℤ) = n + 2 by ring]
        rw [h_eq_tele]
        have hA_mem : A ∈ 𝒜          A C := 𝒞.mpr              ⟨le_rfl, hAC⟩
        have hC_mem : C ∈ 𝒜          A C := 𝒞.mpr              ⟨hAC, le_rfl⟩
        have hdA := hdiff A hA_mem
        have hdC := hdiff C hC_mem
        have h_cot_A : cot_seq A ≤ 𝒸        (Real.pi * lam) / 𝒯        (Real.pi * lam) := by
          have := cot_pi_sub_nonneg hlam0 hdA.1 (lt_of_le_of_lt hdA.2 (by linarith))
          linarith [show cot_seq A = 𝒸        (Real.pi * (f (A + 1) - f A)) / 𝒯        (Real.pi * (f (A + 1) - f A)) from rfl]
        have h_cot_C : - (𝒸        (Real.pi * lam) / 𝒯        (Real.pi * lam)) ≤ cot_seq C := by
          have h1 := cot_pi_sub_nonneg (lt_of_lt_of_le hlam0 hdC.1) hdC.2 (by linarith)
          have hsymm : 𝒸        (Real.pi * (1 - lam)) / 𝒯        (Real.pi * (1 - lam)) =
              -(𝒸        (Real.pi * lam) / 𝒯        (Real.pi * lam)) := by
            rw [mul_sub, mul_one, ŉ              , 𝕹              ]; ring
          linarith [hsymm, show cot_seq C = 𝒸        (Real.pi * (f (C + 1) - f C)) / 𝒯        (Real.pi * (f (C + 1) - f C)) from rfl]
        linarith
      · have hempty : 𝒜          A (C - 1) = ∅ := by
          rw [𝔒                      ]; omega
        rw [hempty, 𝓱               , mul_zero]
        apply div_nonneg
        · exact Ō                          ⟨by nlinarith [𝒲          ], by nlinarith [𝒲          ]⟩
        · exact (𝓍                            (mul_pos 𝒲           hlam0)
            (by nlinarith [𝒲          ])).le
    -- Final triangle inequality
    have htri : ‖∑ n ∈ 𝒜          A B, e (f n)‖ ≤
        ‖e (f B) * g C‖ + ‖e (f A) * g A‖ +
          ∑ n ∈ 𝒜          A (C - 1), ‖e (f (n + 1)) * (g n - g (n + 1))‖ + ‖e (f B)‖ := by
      rw [hsplit, hsum_eq]
      calc ‖e (f B) * g C - e (f A) * g A +
              ∑ n ∈ 𝒜          A (C - 1), e (f (n + 1)) * (g n - g (n + 1)) + e (f B)‖
          ≤ ‖e (f B) * g C - e (f A) * g A +
              ∑ n ∈ 𝒜          A (C - 1), e (f (n + 1)) * (g n - g (n + 1))‖ + ‖e (f B)‖ := norm_add_le _ _
        _ ≤ ‖e (f B) * g C - e (f A) * g A‖ +
              ‖∑ n ∈ 𝒜          A (C - 1), e (f (n + 1)) * (g n - g (n + 1))‖ + ‖e (f B)‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ (‖e (f B) * g C‖ + ‖e (f A) * g A‖) +
              ∑ n ∈ 𝒜          A (C - 1), ‖e (f (n + 1)) * (g n - g (n + 1))‖ + ‖e (f B)‖ := by
            gcongr; exact norm_sub_le _ _
            exact norm_sum_le _ _
    have hgC_le := hg_bound C (𝒞.mpr              ⟨hAC, le_rfl⟩)
    have hgA_le := hg_bound A (𝒞.mpr              ⟨le_rfl, hAC⟩)
    have hsin_pi_lam_pos : 0 < 𝒯        (Real.pi * lam) :=
      𝓍                            (mul_pos 𝒲           hlam0) (by nlinarith [𝒲          ])
    have hcos_le1 : 𝒸        (Real.pi * lam) / 𝒯        (Real.pi * lam) ≤ 1 / 𝒯        (Real.pi * lam) := by
      gcongr; exact Ŏ               _
    have hsum_norms : ∑ n ∈ 𝒜          A (C - 1), ‖e (f (n + 1)) * (g n - g (n + 1))‖ =
        ∑ n ∈ 𝒜          A (C - 1), ‖g n - g (n + 1)‖ := by
      refine 𝒢                rfl fun n _ => ?_
      rw [norm_mul, norm_e, one_mul]
    rw [norm_mul, norm_e, one_mul, norm_mul, norm_e, one_mul, hsum_norms] at htri
    calc ‖∑ n ∈ 𝒜          A B, e (f n)‖
        ≤ 1 / (2 * 𝒯        (Real.pi * lam)) + 1 / (2 * 𝒯        (Real.pi * lam)) +
            1 / 𝒯        (Real.pi * lam) + 1 := by linarith
      _ = 2 / 𝒯        (Real.pi * lam) + 1 := by ring
      _ ≤ 2 / lam + 1 := by
          gcongr
      _ ≤ 2 / lam + 1 / (2 * lam) := by
          gcongr
          rw [le_div_iff₀ (by positivity)]
          linarith
      _ ≤ 3 / lam := by
          have h_eq : 2 / lam + 1 / (2 * lam) = (5 / 2) / lam := by ring
          rw [h_eq, div_le_div_iff_of_pos_right hlam0]
          norm_num

/-! ### Van der Corput j-th derivative test -/

lemma contDiffAt_comp_add_const {n : ℕ} {f : ℝ → ℝ} {x r : ℝ}
    (hf : ContDiffAt ℝ (n : WithTop ℕ∞) f (x + r)) : ContDiffAt ℝ (n : WithTop ℕ∞) (fun y => f (y + r)) x :=
  hf.comp x (contDiffAt_id.add contDiffAt_const)

lemma iteratedDeriv_comp_add_const (n : ℕ) (f : ℝ → ℝ) (r : ℝ) :
    ∀ x : ℝ, iteratedDeriv n (fun y => f (y + r)) x = iteratedDeriv n f (x + r) := by
  induction n with
  | zero => intro x; simp [iteratedDeriv_zero]
  | succ n ih =>
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun y => f (y + r)) = fun y => iteratedDeriv n f (y + r) := by
      ext y; exact ih y
    rw [hfun]
    have h_comp : (fun y => iteratedDeriv n f (y + r)) = (iteratedDeriv n f) ∘ (fun y => y + r) := rfl
    rw [deriv_comp_add_const]

lemma iteratedDeriv_sub_of_contDiffAt {n : ℕ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (n : WithTop ℕ∞) f x) (hg : ContDiffAt ℝ (n : WithTop ℕ∞) g x) :
    iteratedDeriv n (fun y => f y - g y) x = iteratedDeriv n f x - iteratedDeriv n g x :=
  iteratedDeriv_fun_sub (𝕜 := ℝ) hf hg

lemma contDiffAt_deriv_of_succ {n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f x) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (deriv f) x := by
  rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt] at hf
  rcases hf with ⟨f', ⟨u, hu, huf⟩, hf'⟩
  have heq : deriv f =ᶠ[nhds x] fun y => (f' y) 1 := by
    filter_upwards [hu] with y hy
    exact (huf y hy).hasDerivAt.deriv
  have hcont : ContDiffAt ℝ (n : WithTop ℕ∞) (fun y => (f' y) 1) x :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp x hf'
  exact hcont.congr_of_eventuallyEq heq

lemma contDiffAt_iteratedDeriv {k : ℕ} :
    ∀ {n : ℕ} {f : ℝ → ℝ} {x : ℝ},
      ContDiffAt ℝ ((n + k : ℕ) : WithTop ℕ∞) f x →
      ContDiffAt ℝ (k : WithTop ℕ∞) (iteratedDeriv n f) x
  | 0, f, x, hf => by simpa [iteratedDeriv_zero] using hf
  | n + 1, f, x, hf => by
    rw [iteratedDeriv_succ']
    apply contDiffAt_iteratedDeriv
    apply contDiffAt_deriv_of_succ
    rwa [show n + 1 + k = n + k + 1 by ring] at hf

lemma differentiableAt_iteratedDeriv_of_contDiffAt {j : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) f x) :
    DifferentiableAt ℝ (iteratedDeriv j f) x := by
  have h1 : ContDiffAt ℝ ((1 : ℕ) : WithTop ℕ∞) (iteratedDeriv j f) x :=
    contDiffAt_iteratedDeriv (k := 1) hf
  exact h1.differentiableAt (by simp)

lemma continuousAt_iteratedDeriv_of_contDiffAt {j : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ (j : WithTop ℕ∞) f x) :
    ContinuousAt (iteratedDeriv j f) x := by
  have h0 : ContDiffAt ℝ ((0 : ℕ) : WithTop ℕ∞) (iteratedDeriv j f) x := by
    apply contDiffAt_iteratedDeriv (k := 0)
    simpa using hf
  exact h0.continuousAt

lemma iteratedDeriv_diff_eq_integral {j : ℕ} {f : ℝ → ℝ} {a b r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) f x)
    {x : ℝ} (hxa : a ≤ x) (hxb : x + r ≤ b) :
    iteratedDeriv j (fun y => f (y + r) - f y) x =
      ∫ u in (0 : ℝ)..r, iteratedDeriv (j + 1) f (x + u) := by
  have h_sub : iteratedDeriv j (fun y => f (y + r) - f y) x =
      iteratedDeriv j f (x + r) - iteratedDeriv j f x := by
    have h1 : ContDiffAt ℝ (j : WithTop ℕ∞) (fun y => f (y + r)) x :=
      contDiffAt_comp_add_const ((hf (x + r) ⟨by linarith, hxb⟩).of_le (by norm_cast; omega))
    have h2 : ContDiffAt ℝ (j : WithTop ℕ∞) f x :=
      (hf x ⟨hxa, by linarith⟩).of_le (by norm_cast; omega)
    rw [iteratedDeriv_sub_of_contDiffAt h1 h2, iteratedDeriv_comp_add_const]
  rw [h_sub]
  have hderiv : ∀ u ∈ 𝔮        (0 : ℝ) r,
      HasDerivAt (fun v => iteratedDeriv j f (x + v)) (iteratedDeriv (j + 1) f (x + u)) u := by
    intro u hu
    rw [𝔉              hr] at hu
    have hcd : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) f (x + u) :=
      hf (x + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hdiff_it : DifferentiableAt ℝ (iteratedDeriv j f) (x + u) :=
      differentiableAt_iteratedDeriv_of_contDiffAt hcd
    have hcomp : HasDerivAt (fun v => iteratedDeriv j f (x + v)) (deriv (iteratedDeriv j f) (x + u)) u := by
      have h1 : HasDerivAt (fun v : ℝ => x + v) 1 u := (hasDerivAt_id u).const_add x
      simpa only [Function.comp_def, mul_one] using hdiff_it.hasDerivAt.comp u h1
    rwa [← iteratedDeriv_succ] at hcomp
  have hint : IntervalIntegrable (fun u => iteratedDeriv (j + 1) f (x + u)) 𝒥                    0 r := by
    have hcont : ContinuousOn (fun u => iteratedDeriv (j + 1) f (x + u)) (Set.Icc 0 r) := by
      intro u hu
      have hcd : ContDiffAt ℝ ((j + 1 : ℕ) : WithTop ℕ∞) f (x + u) :=
        hf (x + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hca := continuousAt_iteratedDeriv_of_contDiffAt hcd
      exact (hca.comp (continuousAt_const.add continuousAt_id)).continuousWithinAt
    exact hcont.intervalIntegrable_of_Icc hr
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [add_zero] at hint_eq
  exact hint_eq.symm

/-- Van der Corput second derivative test. -/
lemma vdC_second_deriv (α : ℝ) (hα : 1 ≤ α) :
    ∀ (A B : ℤ), A ≤ B → ∀ (lam : ℝ), 0 < lam →
      ∀ (f : ℝ → ℝ),
        (∀ x ∈ Set.Icc (A : ℝ) (B : ℝ), ContDiffAt ℝ (2 : WithTop ℕ∞) f x) →
        (∀ x ∈ Set.Icc (A : ℝ) (B : ℝ), lam ≤ iteratedDeriv 2 f x ∧ iteratedDeriv 2 f x ≤ α * lam) →
        ‖∑ n ∈ 𝒜          A B, e (f n)‖ ≤
          10 * α * ((B - A + 1 : ℤ) : ℝ) * 𝒬         lam + 20 / 𝒬         lam := by
  intro A B hAB lam hlam f hf_cd hf_bd
  set N : ℝ := ((B - A + 1 : ℤ) : ℝ)
  have hN_ge1 : 1 ≤ N := by dsimp [N]; exact_mod_cast (by omega : (1 : ℤ) ≤ B - A + 1)
  have hsqrt_pos : 0 < 𝒬         lam := ĸ.mpr             hlam
  by_cases hlam_big : 1 / 4 ≤ lam
  · have hsqrt_ge : 1 / 2 ≤ 𝒬         lam := by
      rw [← 𝖅            (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      apply Ĺ                
      norm_num; linarith
    have htri : ‖∑ n ∈ 𝒜          A B, e (f n)‖ ≤ N := by
      calc ‖∑ n ∈ 𝒜          A B, e (f n)‖
          ≤ ∑ _n ∈ 𝒜          A B, ‖e (f _n)‖ := norm_sum_le _ _
        _ = ((𝒜          A B).card : ℝ) := by simp [norm_e]
        _ = N := by
            have hcard : (𝒜          A B).card = (B - A + 1).toNat := by
              rw [𝓜           ]; ring_nf
            rw [hcard, ← 𝔹               , 𝓘                   (by omega)]
    calc ‖∑ n ∈ 𝒜          A B, e (f n)‖ ≤ N := htri
      _ ≤ 2 * N * 𝒬         lam := by nlinarith
      _ ≤ 10 * α * N * 𝒬         lam + 20 / 𝒬         lam := by
          have hnn : 0 ≤ 20 / 𝒬         lam := by positivity
          have h1 : N * 𝒬         lam ≤ α * N * 𝒬         lam := by
            rw [mul_assoc]
            exact le_mul_of_one_le_left (by positivity) hα
          nlinarith
  · push Not at hlam_big
    have hsqrt_lt : 𝒬         lam < 1 / 2 := by
      have : 𝒬         (1 / 4 : ℝ) = 1 / 2 := by
        rw [ĺ                            (by norm_num) (by norm_num)]; norm_num
      rw [← this]
      exact 𝕭                 hlam.le hlam_big
    by_cases hAB_eq : A = B
    · subst hAB_eq
      simp only [𝔷              , 𝔞                   , norm_e]
      have h1_le : 1 ≤ 20 / 𝒬         lam := by
        rw [le_div_iff₀ hsqrt_pos]; linarith
      have hnn : 0 ≤ 10 * α * N * 𝒬         lam := by positivity
      linarith
    · have hAB_lt : A < B := lt_of_le_of_ne hAB hAB_eq
      set C : ℤ := B - 1
      have hAC : A ≤ C := by omega
      let df : ℤ → ℝ := fun n => f ((n + 1 : ℤ) : ℝ) - f (n : ℝ)
      have hdf_step : ∀ n ∈ 𝒜          A (C - 1), lam ≤ df (n + 1) - df n ∧ df (n + 1) - df n ≤ α * lam := by
        intro n hn
        simp only [𝒞             ] at hn
        let g : ℝ → ℝ := fun y => f (y + 1) - f y
        have h_g_eq : df (n + 1) - df n = g ((n : ℝ) + 1) - g (n : ℝ) := by
          dsimp [df, g]; push_cast; ring
        have hg_cd : ∀ y ∈ Set.Icc (A : ℝ) (B - 1 : ℝ),
            ContDiffAt ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) g y := by
          intro y hy
          have h1 : ContDiffAt ℝ (2 : WithTop ℕ∞) (fun z => f (z + 1)) y :=
            contDiffAt_comp_add_const (hf_cd (y + 1) ⟨by linarith [hy.1], by linarith [hy.2]⟩)
          have h2 : ContDiffAt ℝ (2 : WithTop ℕ∞) f y :=
            hf_cd y ⟨hy.1, by linarith [hy.2]⟩
          exact h1.sub h2
        have h_eq_int := iteratedDeriv_diff_eq_integral (j := 0) (f := g) (a := (A : ℝ)) (b := (B : ℝ) - 1)
          (r := 1) zero_le_one (fun y hy => (hg_cd y hy).of_le (by norm_cast))
          (by exact_mod_cast hn.1 : (A : ℝ) ≤ (n : ℝ))
          (by have : n + 1 ≤ B - 1 := by dsimp [C] at hn; omega
              have hcast : ((n + 1 : ℤ) : ℝ) ≤ ((B - 1 : ℤ) : ℝ) := by exact_mod_cast this
              push_cast at hcast; exact hcast)
        simp only [iteratedDeriv_zero] at h_eq_int
        have h_g_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1,
            lam ≤ deriv g ((n : ℝ) + u) ∧ deriv g ((n : ℝ) + u) ≤ α * lam := by
          intro u hu
          have hnA : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
          have hval : deriv g ((n : ℝ) + u) =
              ∫ v in (0 : ℝ)..1, iteratedDeriv 2 f ((n : ℝ) + u + v) := by
            have := iteratedDeriv_diff_eq_integral (j := 1) (f := f) (a := (A : ℝ)) (b := (B : ℝ))
              (r := 1) (x := (n : ℝ) + u) zero_le_one hf_cd (by linarith [hnA, hu.1])
              (by have hle : (n : ℝ) ≤ (B : ℝ) - 2 := by
                    have : n ≤ B - 2 := by dsimp [C] at hn; omega
                    have hcast : (n : ℝ) ≤ ((B - 2 : ℤ) : ℝ) := by exact_mod_cast this
                    push_cast at hcast; exact hcast
                  linarith [hu.2])
            simpa [iteratedDeriv_one] using this
          rw [hval]
          have hint_v : IntervalIntegrable (fun v => iteratedDeriv 2 f ((n : ℝ) + u + v))
              𝒥                    0 1 := by
            have hcont : ContinuousOn (fun v => iteratedDeriv 2 f ((n : ℝ) + u + v)) (Set.Icc 0 1) := by
              intro v hv
              have hmem : (n : ℝ) + u + v ∈ Set.Icc (A : ℝ) (B : ℝ) := by
                have hn1 : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
                have hn2 : (n : ℝ) ≤ (B - 2 : ℝ) := by exact_mod_cast (by dsimp [C] at hn; omega : n ≤ B - 2)
                exact ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩
              have hca := continuousAt_iteratedDeriv_of_contDiffAt (hf_cd _ hmem)
              exact (hca.comp (continuousAt_const.add continuousAt_id)).continuousWithinAt
            exact hcont.intervalIntegrable_of_Icc zero_le_one
          constructor
          · have hlb := intervalIntegral.integral_mono_on zero_le_one
              (continuous_const.intervalIntegrable (μ := 𝒥                   ) 0 1) hint_v
              (fun v hv => (hf_bd _ ⟨by
                have : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
                linarith [hu.1, hv.1], by
                have : (n : ℝ) ≤ (B - 2 : ℝ) := by exact_mod_cast (by dsimp [C] at hn; omega : n ≤ B - 2)
                linarith [hu.2, hv.2]⟩).1)
            simpa using hlb
          · have hub := intervalIntegral.integral_mono_on zero_le_one hint_v
              (continuous_const.intervalIntegrable (μ := 𝒥                   ) 0 1)
              (fun v hv => (hf_bd _ ⟨by
                have : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
                linarith [hu.1, hv.1], by
                have : (n : ℝ) ≤ (B - 2 : ℝ) := by exact_mod_cast (by dsimp [C] at hn; omega : n ≤ B - 2)
                linarith [hu.2, hv.2]⟩).2)
            simpa using hub
        have hint_u : IntervalIntegrable (fun u => deriv g ((n : ℝ) + u)) 𝒥                    0 1 := by
          have hcont : ContinuousOn (fun u => deriv g ((n : ℝ) + u)) (Set.Icc 0 1) := by
            intro u hu
            have hcd : ContDiffAt ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) g ((n : ℝ) + u) :=
              hg_cd _ ⟨by
                have : (A : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
                linarith [hu.1], by
                have : (n : ℝ) ≤ (B - 2 : ℝ) := by exact_mod_cast (by dsimp [C] at hn; omega : n ≤ B - 2)
                linarith [hu.2]⟩
            have hca : ContinuousAt (deriv g) ((n : ℝ) + u) :=
              (contDiffAt_deriv_of_succ hcd).continuousAt
            exact (hca.comp (continuousAt_const.add continuousAt_id)).continuousWithinAt
          exact hcont.intervalIntegrable_of_Icc zero_le_one
        rw [h_g_eq, h_eq_int]
        constructor
        · have hlb := intervalIntegral.integral_mono_on zero_le_one
            (continuous_const.intervalIntegrable (μ := 𝒥                   ) 0 1) hint_u
            (fun u hu => (h_g_deriv u hu).1)
          simpa using hlb
        · have hub := intervalIntegral.integral_mono_on zero_le_one hint_u
            (continuous_const.intervalIntegrable (μ := 𝒥                   ) 0 1)
            (fun u hu => (h_g_deriv u hu).2)
          simpa using hub
      have hdf_mono : ∀ m n : ℤ, A ≤ m → m ≤ n → n ≤ C →
          ((n - m : ℤ) : ℝ) * lam ≤ df n - df m ∧ df n - df m ≤ ((n - m : ℤ) : ℝ) * (α * lam) := by
        intro m n hm hmn hnC
        have h_diff_eq : df n - df m = ∑ k ∈ 𝒦            (n - m).toNat,
            (df (m + (k : ℤ) + 1) - df (m + (k : ℤ))) := by
          have htele := 𝕍                     (fun k : ℕ => df (m + (k : ℤ))) (n - m).toNat
          have hm0 : df (m + ((0 : ℕ) : ℤ)) = df m := by simp
          have hmn1 : df (m + (((n - m).toNat : ℕ) : ℤ)) = df n := by
            congr 1; omega
          rw [hm0, hmn1] at htele
          have hneg : ∑ k ∈ 𝒦            (n - m).toNat,
              (df (m + (k : ℤ) + 1) - df (m + (k : ℤ))) =
              - ∑ k ∈ 𝒦            (n - m).toNat, (df (m + (k : ℤ)) - df (m + ((k + 1 : ℕ) : ℤ))) := by
            rw [← Ė                     ]
            refine 𝒢                rfl fun k _ => ?_
            push_cast; ring
          rw [hneg, htele]; ring
        rw [h_diff_eq]
        have hbounds : ∀ k ∈ 𝒦            (n - m).toNat,
            lam ≤ df (m + (k : ℤ) + 1) - df (m + (k : ℤ)) ∧
              df (m + (k : ℤ) + 1) - df (m + (k : ℤ)) ≤ α * lam := by
          intro k hk
          rw [𝒷               ] at hk
          exact hdf_step (m + (k : ℤ)) (𝒞.mpr              ⟨by omega, by omega⟩)
        have hnm_cast : ((n - m : ℤ) : ℝ) = ((n - m).toNat : ℝ) := by
          exact_mod_cast (by omega : n - m = ((n - m).toNat : ℤ))
        constructor
        · calc ((n - m : ℤ) : ℝ) * lam
              = ∑ _k ∈ 𝒦            (n - m).toNat, lam := by
                rw [𝒻               , 𝔍                , nsmul_eq_mul, hnm_cast]
            _ ≤ ∑ k ∈ 𝒦            (n - m).toNat, (df (m + (k : ℤ) + 1) - df (m + (k : ℤ))) :=
                𝒳                 fun k hk => (hbounds k hk).1
        · calc ∑ k ∈ 𝒦            (n - m).toNat, (df (m + (k : ℤ) + 1) - df (m + (k : ℤ)))
              ≤ ∑ _k ∈ 𝒦            (n - m).toNat, (α * lam) :=
                𝒳                 fun k hk => (hbounds k hk).2
            _ = ((n - m : ℤ) : ℝ) * (α * lam) := by
                rw [𝒻               , 𝔍                , nsmul_eq_mul, hnm_cast]
      -- Partition Icc A C by m = Int.floor (df n) ∈ Icc m0 m1
      set m0 : ℤ := 𝓵         (df A)
      set m1 : ℤ := 𝓵         (df C)
      have hm01 : m0 ≤ m1 := 𝕃              (by
        have := (hdf_mono A C le_rfl hAC le_rfl).1
        have hnn : 0 ≤ ((C - A : ℤ) : ℝ) * lam := by
          have : (0 : ℝ) ≤ ((C - A : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ C - A)
          positivity
        linarith)
      have hm_range : ∀ n ∈ 𝒜          A C, 𝓵         (df n) ∈ 𝒜          m0 m1 := by
        intro n hn
        simp only [𝒞             ] at hn ⊢
        constructor
        · apply 𝕃             
          have := (hdf_mono A n le_rfl hn.1 hn.2).1
          have hnn : 0 ≤ ((n - A : ℤ) : ℝ) * lam := by
            have : (0 : ℝ) ≤ ((n - A : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ n - A)
            positivity
          linarith
        · apply 𝕃             
          have := (hdf_mono n C hn.1 hn.2 le_rfl).1
          have hnn : 0 ≤ ((C - n : ℤ) : ℝ) * lam := by
            have : (0 : ℝ) ≤ ((C - n : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ C - n)
            positivity
          linarith
      let δ : ℝ := 𝒬         lam / 2
      have hδ_pos : 0 < δ := by positivity
      have hδ_lt : δ < 1 / 4 := by dsimp [δ]; linarith
      have hm_bound : ∀ m ∈ 𝒜          m0 m1,
          ‖∑ n ∈ (𝒜          A C).filter (fun n => 𝓵         (df n) = m), e (f n)‖ ≤
            9 / 𝒬         lam := by
        intro m _
        let S_m := (𝒜          A C).filter (fun n => 𝓵         (df n) = m)
        let S1 := S_m.filter (fun n => df n < (m : ℝ) + δ)
        let S2 := S_m.filter (fun n => (m : ℝ) + 1 - δ < df n)
        let S3 := S_m.filter (fun n => (m : ℝ) + δ ≤ df n ∧ df n ≤ (m : ℝ) + 1 - δ)
        have h_part : S_m ⊆ S1 ∪ (S2 ∪ S3) := by
          intro n hn
          simp only [𝓖               , S1, S2, S3, 𝒪                ]
          rcases lt_or_ge (df n) ((m : ℝ) + δ) with h1 | h1
          · left; exact ⟨hn, h1⟩
          · right
            rcases lt_or_ge ((m : ℝ) + 1 - δ) (df n) with h2 | h2
            · left; exact ⟨hn, h2⟩
            · right; exact ⟨hn, h1, h2⟩
        have h_disj12 : Disjoint S1 (S2 ∪ S3) := by
          rw [𝓊                   ]
          intro n hn1 hn23
          simp only [S1, S2, S3, 𝓖               , 𝒪                ] at hn1 hn23
          rcases hn23 with h2 | h3
          · linarith [hn1.2, h2.2, hδ_lt]
          · linarith [hn1.2, h3.2.1]
        have h_disj23 : Disjoint S2 S3 := by
          rw [𝓊                   ]
          intro n hn2 hn3
          simp only [S2, S3, 𝒪                ] at hn2 hn3
          linarith [hn2.2, hn3.2.2]
        have h_eq_union : S_m = S1 ∪ (S2 ∪ S3) := by
          refine Finset.Subset.antisymm h_part ?_
          exact 𝓿                   (𝒽                    _ _)
            (𝓿                   (𝒽                    _ _) (𝒽                    _ _))
        have hsum_split : ∑ n ∈ S_m, e (f n) =
            ∑ n ∈ S1, e (f n) + ∑ n ∈ S2, e (f n) + ∑ n ∈ S3, e (f n) := by
          rw [h_eq_union, 𝓪                h_disj12, 𝓪                h_disj23, add_assoc]
        -- Helper to bound |S| when |df b - df a| < δ for a, b ∈ S ⊆ Icc A C
        have h_gap_card : ∀ S : Finset ℤ, S ⊆ S_m →
            (∀ a ∈ S, ∀ b ∈ S, df b - df a < δ) → (S.card : ℝ) ≤ δ / lam + 1 := by
          intro S hS_sub hS_gap
          rcases S.eq_empty_or_nonempty with rfl | hSne
          · simp; positivity
          · let a0 := S.min' hSne
            let a1 := S.max' hSne
            have ha0_mem : a0 ∈ S := 𝔶               S hSne
            have ha1_mem : a1 ∈ S := 𝕳               S hSne
            have ha0_AC := 𝒞.mp              (𝒽                    _ _ (hS_sub ha0_mem))
            have ha1_AC := 𝒞.mp              (𝒽                    _ _ (hS_sub ha1_mem))
            have ha01 : a0 ≤ a1 := 𝔄              S a1 ha1_mem
            have h_sub_Icc : S ⊆ 𝒜          a0 a1 := fun x hx =>
              𝒞.mpr              ⟨𝔄              S x hx, 𝕸              S x hx⟩
            have hcard_le : S.card ≤ (a1 - a0 + 1).toNat := by
              calc S.card ≤ (𝒜          a0 a1).card := 𝓆                   h_sub_Icc
                _ = (a1 - a0 + 1).toNat := by rw [𝓜           ]; ring_nf
            have h_mono := (hdf_mono a0 a1 ha0_AC.1 ha01 ha1_AC.2).1
            have h_gap := hS_gap a0 ha0_mem a1 ha1_mem
            have h_diff_le : ((a1 - a0 : ℤ) : ℝ) ≤ δ / lam := by
              rw [le_div_iff₀ hlam]
              linarith
            have hcard_real : (S.card : ℝ) ≤ ((a1 - a0 : ℤ) : ℝ) + 1 := by
              have : (S.card : ℤ) ≤ a1 - a0 + 1 := by
                have := (Int.ofNat_le.mpr hcard_le)
                rwa [𝓘                   (by omega)] at this
              exact_mod_cast this
            linarith
        have hS1_bound : ‖∑ n ∈ S1, e (f n)‖ ≤ δ / lam + 1 := by
          calc ‖∑ n ∈ S1, e (f n)‖ ≤ ∑ _n ∈ S1, ‖e (f _n)‖ := norm_sum_le _ _
            _ = (S1.card : ℝ) := by simp [norm_e]
            _ ≤ δ / lam + 1 := by
                apply h_gap_card S1 (𝒽                    _ _)
                intro a ha b hb
                simp only [S1, S_m, 𝒪                ] at ha hb
                have ha_ge : (m : ℝ) ≤ df a := by
                  rw [← ha.1.2]; exact 𝖇            (df a)
                linarith [hb.2]
        have hS2_bound : ‖∑ n ∈ S2, e (f n)‖ ≤ δ / lam + 1 := by
          calc ‖∑ n ∈ S2, e (f n)‖ ≤ ∑ _n ∈ S2, ‖e (f _n)‖ := norm_sum_le _ _
            _ = (S2.card : ℝ) := by simp [norm_e]
            _ ≤ δ / lam + 1 := by
                apply h_gap_card S2 (𝒽                    _ _)
                intro a ha b hb
                simp only [S2, S_m, 𝒪                ] at ha hb
                have hb_lt : df b < (m : ℝ) + 1 := by
                  rw [← hb.1.2]; exact 𝕢                    (df b)
                linarith [ha.2]
        have hS3_bound : ‖∑ n ∈ S3, e (f n)‖ ≤ 3 / δ + 1 := by
          rcases S3.eq_empty_or_nonempty with hS3e | hS3ne
          · rw [hS3e, 𝓱               , norm_zero]; positivity
          · let A' := S3.min' hS3ne
            let B' := S3.max' hS3ne
            have hA'_mem : A' ∈ S3 := 𝔶               S3 hS3ne
            have hB'_mem : B' ∈ S3 := 𝕳               S3 hS3ne
            have hAB' : A' ≤ B' := 𝔄              S3 B' hB'_mem
            have hA'_AC := 𝒞.mp              (𝒽                    _ _ (𝒽                    _ _ hA'_mem))
            have hB'_AC := 𝒞.mp              (𝒽                    _ _ (𝒽                    _ _ hB'_mem))
            have hS3_eq : S3 = 𝒜          A' B' := by
              ext n
              simp only [𝒞             ]
              constructor
              · intro hn; exact ⟨𝔄              S3 n hn, 𝕸              S3 n hn⟩
              · rintro ⟨hn1, hn2⟩
                simp only [S3, S_m, 𝒪                , 𝒞             ] at hA'_mem hB'_mem ⊢
                have h_df_ge : (m : ℝ) + δ ≤ df n := by
                  have h1 := (hdf_mono A' n hA'_AC.1 hn1 (by omega)).1
                  have hnn : 0 ≤ ((n - A' : ℤ) : ℝ) * lam := by
                    have : (0 : ℝ) ≤ ((n - A' : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ n - A')
                    positivity
                  linarith [hA'_mem.2.1]
                have h_df_le : df n ≤ (m : ℝ) + 1 - δ := by
                  have h1 := (hdf_mono n B' (by omega) hn2 hB'_AC.2).1
                  have hnn : 0 ≤ ((B' - n : ℤ) : ℝ) * lam := by
                    have : (0 : ℝ) ≤ ((B' - n : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ B' - n)
                    positivity
                  linarith [hB'_mem.2.2]
                have h_floor : 𝓵         (df n) = m := by
                  rw [Int.floor_eq_iff]
                  exact ⟨by linarith, by linarith⟩
                exact ⟨⟨⟨by omega, by omega⟩, h_floor⟩, h_df_ge, h_df_le⟩
            rw [hS3_eq]
            let f' : ℤ → ℝ := fun n => f (n : ℝ) - (m : ℝ) * (n : ℝ)
            have he_shift : ∀ n : ℤ, e (f (n : ℝ)) = e (f' n) := by
              intro n
              have : f (n : ℝ) = f' n + ((m * n : ℤ) : ℝ) := by
                dsimp [f']; push_cast; ring
              rw [this, e_int_add]
            have hsum_shift : ∑ n ∈ 𝒜          A' B', e (f (n : ℝ)) =
                (∑ n ∈ 𝒜          A' (B' + 1), e (f' n)) - e (f' (B' + 1)) := by
              have h_eq : 𝒜          A' (B' + 1) = insert (B' + 1) (𝒜          A' B') := by
                ext n; simp only [𝓉                , 𝒞             ]; omega
              rw [h_eq, 𝓈                 (by simp)]
              have hcongr : ∑ n ∈ 𝒜          A' B', e (f (n : ℝ)) = ∑ n ∈ 𝒜          A' B', e (f' n) :=
                𝒢                rfl fun n _ => he_shift n
              rw [hcongr]; ring
            rw [hsum_shift]
            have hkl : ‖∑ n ∈ 𝒜          A' (B' + 1), e (f' n)‖ ≤ 3 / δ := by
              apply kusmin_landau f' A' (B' + 1) (by omega) hδ_pos (by linarith)
              · intro n hn
                simp only [𝒞             , add_sub_cancel_right] at hn
                have hn_S3 : n ∈ S3 := by rw [hS3_eq]; exact 𝒞.mpr              hn
                simp only [S3, 𝒪                ] at hn_S3
                have hdf_eq : f' (n + 1) - f' n = df n - (m : ℝ) := by
                  dsimp [f', df]; push_cast; ring
                rw [hdf_eq]
                exact ⟨by linarith [hn_S3.2.1], by linarith [hn_S3.2.2]⟩
              · intro n1 n2 hn1 hn12 hn2
                simp only [add_sub_cancel_right] at hn2
                have hn1_AC : A ≤ n1 := by omega
                have hn2_AC : n2 ≤ C := by omega
                have h_eq1 : f' (n1 + 1) - f' n1 = df n1 - (m : ℝ) := by
                  dsimp [f', df]; push_cast; ring
                have h_eq2 : f' (n2 + 1) - f' n2 = df n2 - (m : ℝ) := by
                  dsimp [f', df]; push_cast; ring
                rw [h_eq1, h_eq2]
                have := (hdf_mono n1 n2 hn1_AC hn12 hn2_AC).1
                have hnn : 0 ≤ ((n2 - n1 : ℤ) : ℝ) * lam := by
                  have : (0 : ℝ) ≤ ((n2 - n1 : ℤ) : ℝ) := by exact_mod_cast (by omega : 0 ≤ n2 - n1)
                  positivity
                linarith
            calc ‖(∑ n ∈ 𝒜          A' (B' + 1), e (f' n)) - e (f' (B' + 1))‖
                ≤ ‖∑ n ∈ 𝒜          A' (B' + 1), e (f' n)‖ + ‖e (f' (B' + 1))‖ := norm_sub_le _ _
              _ ≤ 3 / δ + 1 := by rw [norm_e]; linarith
        have h_tri : ‖∑ n ∈ S_m, e (f n)‖ ≤ (δ / lam + 1) + (δ / lam + 1) + (3 / δ + 1) := by
          rw [hsum_split]
          calc ‖∑ n ∈ S1, e (f n) + ∑ n ∈ S2, e (f n) + ∑ n ∈ S3, e (f n)‖
              ≤ ‖∑ n ∈ S1, e (f n) + ∑ n ∈ S2, e (f n)‖ + ‖∑ n ∈ S3, e (f n)‖ := norm_add_le _ _
            _ ≤ ‖∑ n ∈ S1, e (f n)‖ + ‖∑ n ∈ S2, e (f n)‖ + ‖∑ n ∈ S3, e (f n)‖ := by
                gcongr; exact norm_add_le _ _
            _ ≤ (δ / lam + 1) + (δ / lam + 1) + (3 / δ + 1) := by gcongr
        have h_alg : (δ / lam + 1) + (δ / lam + 1) + (3 / δ + 1) ≤ 9 / 𝒬         lam := by
          have hlam_eq : 𝒬         lam * 𝒬         lam = lam := 𝕦                  hlam.le
          have h1 : δ / lam = 1 / (2 * 𝒬         lam) := by
            calc δ / lam = (𝒬         lam / 2) / (𝒬         lam * 𝒬         lam) := by rw [hlam_eq]
              _ = 1 / (2 * 𝒬         lam) := by field_simp [hsqrt_pos.ne']
          have h2 : 3 / δ = 6 / 𝒬         lam := by
            dsimp [δ]; field_simp [hsqrt_pos.ne']; norm_num
          have h3 : (3 : ℝ) ≤ 2 / 𝒬         lam := by
            rw [le_div_iff₀ hsqrt_pos]; linarith
          have h4 : 1 / (2 * 𝒬         lam) + 1 / (2 * 𝒬         lam) + 6 / 𝒬         lam = 7 / 𝒬         lam := by
            field_simp [hsqrt_pos.ne']; norm_num
          have h5 : 7 / 𝒬         lam + 2 / 𝒬         lam = 9 / 𝒬         lam := by ring
          linarith [h1, h2, h3, h4, h5]
        exact h_tri.trans h_alg
      -- Combine over m ∈ Icc m0 m1 plus e(f B)
      have hsplit_B : 𝒜          A B = insert B (𝒜          A C) := by
        ext n; simp only [𝓉                , 𝒞             , C]; omega
      have h_sum_B : ‖∑ n ∈ 𝒜          A B, e (f n)‖ ≤
          1 + ∑ m ∈ 𝒜          m0 m1,
            ‖∑ n ∈ (𝒜          A C).filter (fun n => 𝓵         (df n) = m), e (f n)‖ := by
        rw [hsplit_B, 𝓈                 (by simp [C])]
        calc ‖e (f B) + ∑ n ∈ 𝒜          A C, e (f n)‖
            ≤ ‖e (f B)‖ + ‖∑ n ∈ 𝒜          A C, e (f n)‖ := norm_add_le _ _
          _ = 1 + ‖∑ n ∈ 𝒜          A C, e (f n)‖ := by rw [norm_e]
          _ = 1 + ‖∑ m ∈ 𝒜          m0 m1,
                ∑ n ∈ (𝒜          A C).filter (fun n => 𝓵         (df n) = m), e (f n)‖ := by
              congr 2
              exact (𝓑                               hm_range (fun n => e (f n))).symm
          _ ≤ 1 + ∑ m ∈ 𝒜          m0 m1,
                ‖∑ n ∈ (𝒜          A C).filter (fun n => 𝓵         (df n) = m), e (f n)‖ := by
              gcongr; exact norm_sum_le _ _
      have hm_card : ((𝒜          m0 m1).card : ℝ) ≤ α * lam * N + 2 := by
        have hcard : (𝒜          m0 m1).card = (m1 - m0 + 1).toNat := by
          rw [𝓜           ]; ring_nf
        have h_df_CA : df C - df A ≤ ((C - A : ℤ) : ℝ) * (α * lam) :=
          (hdf_mono A C le_rfl hAC le_rfl).2
        have h_m1_le : (m1 : ℝ) ≤ df C := 𝖇            (df C)
        have h_dfA_lt : df A < (m0 : ℝ) + 1 := 𝕢                    (df A)
        have h_CA_le : ((C - A : ℤ) : ℝ) ≤ N := by
          dsimp [N, C]; exact_mod_cast (by omega : B - 1 - A ≤ B - A + 1)
        have h_m_diff : (m1 : ℝ) - (m0 : ℝ) + 1 ≤ α * lam * N + 2 := by
          have : ((C - A : ℤ) : ℝ) * (α * lam) ≤ N * (α * lam) := by gcongr
          linarith
        have h_eq : ((𝒜          m0 m1).card : ℤ) = m1 - m0 + 1 := by
          rw [hcard, 𝓘                   (by omega)]
        have h_eq_r : ((𝒜          m0 m1).card : ℝ) = (m1 : ℝ) - (m0 : ℝ) + 1 := by
          exact_mod_cast h_eq
        linarith
      calc ‖∑ n ∈ 𝒜          A B, e (f n)‖
          ≤ 1 + ∑ m ∈ 𝒜          m0 m1,
              ‖∑ n ∈ (𝒜          A C).filter (fun n => 𝓵         (df n) = m), e (f n)‖ := h_sum_B
        _ ≤ 1 + ∑ _m ∈ 𝒜          m0 m1, (9 / 𝒬         lam) := by
            gcongr with m hm
            exact hm_bound m hm
        _ = 1 + ((𝒜          m0 m1).card : ℝ) * (9 / 𝒬         lam) := by
            rw [𝒻               , nsmul_eq_mul]
        _ ≤ 1 + (α * lam * N + 2) * (9 / 𝒬         lam) := by
            gcongr
        _ = 1 + 9 * α * N * (lam / 𝒬         lam) + 18 / 𝒬         lam := by ring
        _ = 1 + 9 * α * N * 𝒬         lam + 18 / 𝒬         lam := by
            congr 2; congr 1
            calc lam / 𝒬         lam
                = (𝒬         lam * 𝒬         lam) / 𝒬         lam := by rw [𝕦                  hlam.le]
              _ = 𝒬         lam := by field_simp [hsqrt_pos.ne']
        _ ≤ 10 * α * N * 𝒬         lam + 20 / 𝒬         lam := by
            have h1_le : (1 : ℝ) ≤ 2 / 𝒬         lam := by
              rw [le_div_iff₀ hsqrt_pos]; linarith
            have h_main : 9 * α * N * 𝒬         lam ≤ 10 * α * N * 𝒬         lam := by
              have hnn : 0 ≤ α * N * 𝒬         lam := by positivity
              linarith
            have h20 : 18 / 𝒬         lam + 2 / 𝒬         lam = 20 / 𝒬         lam := by ring
            linarith [h1_le, h_main, h20]

lemma sum_Icc_rpow_neg_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (H : ℕ) (hH : 2 ≤ H) :
    ∑ r ∈ 𝒜          (1 : ℤ) ((H : ℤ) - 1), (r : ℝ) ^ (-p) ≤ 3 * (H : ℝ) ^ (1 - p) := by
  have hsplit : 𝒜          (1 : ℤ) ((H : ℤ) - 1) = insert 1 (𝒜          (2 : ℤ) ((H : ℤ) - 1)) := by
    ext r; simp only [𝓉                , 𝒞             ]; omega
  rw [hsplit, 𝓈                 (by simp)]
  have h1_le : ((1 : ℤ) : ℝ) ^ (-p) ≤ (H : ℝ) ^ (1 - p) := by
    simp only [Int.cast_one, 𝕄            ]
    exact 𝓫                (by exact_mod_cast (by omega : 1 ≤ H)) (by linarith)
  have hint_step : ∀ r ∈ 𝒜          (2 : ℤ) ((H : ℤ) - 1),
      (r : ℝ) ^ (-p) ≤ ∫ u in ((r : ℝ) - 1)..(r : ℝ), u ^ (-p) := by
    intro r hr
    simp only [𝒞             ] at hr
    have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr.1
      linarith
    have hcont : ContinuousOn (fun u : ℝ => u ^ (-p)) (Set.Icc ((r : ℝ) - 1) (r : ℝ)) := by
      intro u hu
      exact (𝒹                            u (-p) (Or.inl (lt_of_lt_of_le hr1_pos hu.1).ne')).continuousWithinAt
    have hint : IntervalIntegrable (fun u : ℝ => u ^ (-p)) 𝒥                    ((r : ℝ) - 1) (r : ℝ) :=
      hcont.intervalIntegrable_of_Icc (by linarith)
    have hmono : ∀ u ∈ Set.Icc ((r : ℝ) - 1) (r : ℝ), (r : ℝ) ^ (-p) ≤ u ^ (-p) := by
      intro u hu
      exact 𝓁                           (lt_of_lt_of_le hr1_pos hu.1) hu.2 (by linarith)
    have hlb := intervalIntegral.integral_mono_on (by linarith)
      (continuous_const.intervalIntegrable (μ := 𝒥                   ) ((r : ℝ) - 1) (r : ℝ)) hint hmono
    simpa using hlb
  have hsum_int : ∑ r ∈ 𝒜          (2 : ℤ) ((H : ℤ) - 1), (r : ℝ) ^ (-p) ≤
      ∫ u in (1 : ℝ)..(H : ℝ), u ^ (-p) := by
    calc ∑ r ∈ 𝒜          (2 : ℤ) ((H : ℤ) - 1), (r : ℝ) ^ (-p)
        ≤ ∑ r ∈ 𝒜          (2 : ℤ) ((H : ℤ) - 1), ∫ u in ((r : ℝ) - 1)..(r : ℝ), u ^ (-p) :=
          𝒳                 hint_step
      _ = ∫ u in (1 : ℝ)..((H : ℤ) - 1 : ℝ), u ^ (-p) := by
          have hcard : 𝒜          (2 : ℤ) ((H : ℤ) - 1) =
              𝖁            (fun k : ℕ => 2 + (k : ℤ)) (𝒦            (H - 2)) := by
            ext m
            simp only [𝒞             , 𝓇               , 𝒷               ]
            constructor
            · intro hm; refine ⟨(m - 2).toNat, ?_, ?_⟩ <;> omega
            · rintro ⟨k, hk, rfl⟩; omega
          rw [hcard, 𝓰                (fun x _ y _ hxy => by omega)]
          have h_sum_adj : ∀ m : ℕ, m ≤ H - 2 →
              ∑ k ∈ 𝒦            m, ∫ u in (1 + (k : ℝ))..(2 + (k : ℝ)), u ^ (-p) =
                ∫ u in (1 : ℝ)..(1 + (m : ℝ)), u ^ (-p) := by
            intro m _
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [𝔗                    , ihm (by omega)]
              have hint1 : IntervalIntegrable (fun u : ℝ => u ^ (-p)) 𝒥                    1 (1 + (m : ℝ)) := by
                have hcont : ContinuousOn (fun u : ℝ => u ^ (-p)) (Set.Icc 1 (1 + (m : ℝ))) := fun u hu =>
                  (𝒹                            u (-p) (Or.inl (by linarith [hu.1]))).continuousWithinAt
                exact hcont.intervalIntegrable_of_Icc (by linarith)
              have hint2 : IntervalIntegrable (fun u : ℝ => u ^ (-p)) 𝒥                    (1 + (m : ℝ)) (2 + (m : ℝ)) := by
                have hcont : ContinuousOn (fun u : ℝ => u ^ (-p)) (Set.Icc (1 + (m : ℝ)) (2 + (m : ℝ))) := fun u hu =>
                  (𝒹                            u (-p) (Or.inl (by linarith [hu.1]))).continuousWithinAt
                exact hcont.intervalIntegrable_of_Icc (by linarith)
              have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
              rw [hadj]
              congr 1; push_cast; ring
          have heq_sub : ∑ k ∈ 𝒦            (H - 2), ∫ u in (((2 + (k : ℤ) : ℤ) : ℝ) - 1)..((2 + (k : ℤ) : ℤ) : ℝ), u ^ (-p) =
              ∑ k ∈ 𝒦            (H - 2), ∫ u in (1 + (k : ℝ))..(2 + (k : ℝ)), u ^ (-p) := by
            refine 𝒢                rfl fun k _ => ?_
            congr 1 <;> (push_cast; ring)
          rw [heq_sub, h_sum_adj (H - 2) le_rfl]
          congr 1
          have : ((H : ℤ) - 1 : ℝ) = (H : ℝ) - 1 := by push_cast; rfl
          have h1H : (H : ℝ) - 1 = 1 + ((H - 2 : ℕ) : ℝ) := by
            have hnat : (H : ℤ) - 1 = 1 + ((H - 2 : ℕ) : ℤ) := by omega
            exact_mod_cast hnat
          push_cast; linarith
      _ ≤ ∫ u in (1 : ℝ)..(H : ℝ), u ^ (-p) := by
          have hH2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
          have hint1 : IntervalIntegrable (fun u : ℝ => u ^ (-p)) 𝒥                    1 ((H : ℝ) - 1) := by
            have hcont : ContinuousOn (fun u : ℝ => u ^ (-p)) (Set.Icc 1 ((H : ℝ) - 1)) := fun u hu =>
              (𝒹                            u (-p) (Or.inl (by linarith [hu.1]))).continuousWithinAt
            exact hcont.intervalIntegrable_of_Icc (by linarith)
          have hint2 : IntervalIntegrable (fun u : ℝ => u ^ (-p)) 𝒥                    ((H : ℝ) - 1) (H : ℝ) := by
            have hcont : ContinuousOn (fun u : ℝ => u ^ (-p)) (Set.Icc ((H : ℝ) - 1) (H : ℝ)) := fun u hu =>
              (𝒹                            u (-p) (Or.inl (by linarith [hu.1]))).continuousWithinAt
            exact hcont.intervalIntegrable_of_Icc (by linarith)
          have hnn : 0 ≤ ∫ u in ((H : ℝ) - 1)..(H : ℝ), u ^ (-p) :=
            intervalIntegral.integral_nonneg (by linarith) (fun u hu => 𝓹                (by linarith [hu.1]) _)
          have hadj := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
          have hcast : ((H : ℤ) : ℝ) - 1 = (H : ℝ) - 1 := by push_cast; rfl
          rw [hcast]
          linarith
  have hint_eval : ∫ u in (1 : ℝ)..(H : ℝ), u ^ (-p) ≤ 2 * (H : ℝ) ^ (1 - p) := by
    have h1p : -p + 1 ≠ 0 := by linarith
    have hderiv : ∀ u ∈ 𝔮        (1 : ℝ) (H : ℝ),
        HasDerivAt (fun x : ℝ => x ^ (-p + 1) / (-p + 1)) (u ^ (-p)) u := by
      intro u hu
      rw [𝔉              (by exact_mod_cast (by omega : 1 ≤ H))] at hu
      have hu0 : u ≠ 0 := by linarith [hu.1]
      have hd := 𝓦                          (p := -p + 1) (Or.inl hu0)
      have hd' := hd.div_const (-p + 1)
      simpa [add_sub_cancel_right, mul_div_cancel_left₀ _ h1p] using hd'
    have hint_all : IntervalIntegrable (fun u : ℝ => u ^ (-p)) 𝒥                    1 (H : ℝ) := by
      have hcont : ContinuousOn (fun u : ℝ => u ^ (-p)) (Set.Icc 1 (H : ℝ)) := fun u hu =>
        (𝒹                            u (-p) (Or.inl (by linarith [hu.1]))).continuousWithinAt
      exact hcont.intervalIntegrable_of_Icc (by exact_mod_cast (by omega : 1 ≤ H))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_all]
    have h_eq : -p + 1 = 1 - p := by ring
    rw [h_eq, 𝕄            ]
    have h1p_ge : 1 / 2 ≤ 1 - p := by linarith
    have hH_pos : 0 ≤ (H : ℝ) ^ (1 - p) := by positivity
    calc ((H : ℝ) ^ (1 - p) / (1 - p) - 1 / (1 - p))
        ≤ (H : ℝ) ^ (1 - p) / (1 - p) := sub_le_self _ (by positivity)
      _ ≤ (H : ℝ) ^ (1 - p) / (1 / 2) := div_le_div_of_nonneg_left hH_pos (by norm_num) h1p_ge
      _ = 2 * (H : ℝ) ^ (1 - p) := by ring
  linarith

/-- Van der Corput j-th derivative test for j ≥ 2. -/
lemma vdC_deriv_test : ∀ j : ℕ, 2 ≤ j → ∀ α : ℝ, 1 ≤ α →
    ∃ C : ℝ, 0 < C ∧ ∀ (A B : ℤ), A ≤ B → ∀ (lam : ℝ), 0 < lam →
      ∀ (f : ℝ → ℝ),
        (∀ x ∈ Set.Icc (A : ℝ) (B : ℝ), ContDiffAt ℝ (j : WithTop ℕ∞) f x) →
        (∀ x ∈ Set.Icc (A : ℝ) (B : ℝ), lam ≤ iteratedDeriv j f x ∧ iteratedDeriv j f x ≤ α * lam) →
        ‖∑ n ∈ 𝒜          A B, e (f n)‖ ≤
          C * (((B - A + 1 : ℤ) : ℝ) * lam ^ (1 / ((2 ^ j - 2 : ℕ) : ℝ)) +
            ((B - A + 1 : ℤ) : ℝ) ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) *
              lam ^ (-1 / ((2 ^ j - 2 : ℕ) : ℝ))) := by
  intro j hj
  induction j, hj using 𝕻                with
  | base =>
    intro α hα
    refine ⟨20 * α, by positivity, ?_⟩
    intro A B hAB lam hlam f hf_cd hf_bd
    have h2 := vdC_second_deriv α hα A B hAB lam hlam f hf_cd hf_bd
    have hpow2 : ((2 ^ 2 - 2 : ℕ) : ℝ) = 2 := by norm_num
    have hpow0 : ((2 ^ (2 - 2) : ℕ) : ℝ) = 1 := by norm_num
    rw [hpow2, hpow0, div_self (by norm_num), sub_self, Ŀ             , one_mul,
      𝔫                ] at *
    have hneg_half : lam ^ (-1 / (2 : ℝ)) = 1 / lam ^ (1 / (2 : ℝ)) := by
      rw [neg_div, 𝓋             hlam.le, ← one_div]
    rw [hneg_half]
    have h_α_le : 20 ≤ 20 * α := by linarith
    have h1 : 10 * α * ((B - A + 1 : ℤ) : ℝ) * lam ^ (1 / (2 : ℝ)) ≤
        20 * α * (((B - A + 1 : ℤ) : ℝ) * lam ^ (1 / (2 : ℝ))) := by
      have hnn : 0 ≤ ((B - A + 1 : ℤ) : ℝ) * lam ^ (1 / (2 : ℝ)) := by positivity
      nlinarith
    have h2' : 20 / lam ^ (1 / (2 : ℝ)) ≤ 20 * α * (1 / lam ^ (1 / (2 : ℝ))) := by
      rw [div_eq_mul_one_div]
      have hnn : 0 ≤ 1 / lam ^ (1 / (2 : ℝ)) := by positivity
      nlinarith
    linarith
  | succ j hj ih =>
    intro α hα
    obtain ⟨Cj, hCj_pos, hCj⟩ := ih α hα
    let C : ℝ := max 2 (2 + 2 * 𝒬         Cj + 𝒬         (24 * Cj))
    have hC_ge2 : 2 ≤ C := le_max_left _ _
    have hC_pos : 0 < C := by positivity
    refine ⟨C, hC_pos, ?_⟩
    intro A B hAB lam hlam f hf_cd hf_bd
    set N : ℝ := ((B - A + 1 : ℤ) : ℝ)
    have hN_ge1 : 1 ≤ N := by dsimp [N]; exact_mod_cast (by omega : (1 : ℤ) ≤ B - A + 1)
    have hN_pos : 0 < N := by linarith
    let D : ℝ := ((2 ^ j - 2 : ℕ) : ℝ)
    have h2j_ge4 : 4 ≤ 2 ^ j := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ j := 𝓓                    (by norm_num) hj
    have hD_ge2 : 2 ≤ D := by
      dsimp [D]
      exact_mod_cast (by omega : 2 ≤ 2 ^ j - 2)
    have hD_pos : 0 < D := by linarith
    have hD1_eq : ((2 ^ (j + 1) - 2 : ℕ) : ℝ) = 2 * (D + 1) := by
      have hnat : 2 ^ (j + 1) - 2 = 2 * (2 ^ j - 2 + 1) := by
        rw [pow_succ]; omega
      dsimp [D]
      exact_mod_cast hnat
    have h2jm1_eq : ((2 ^ (j + 1 - 2) : ℕ) : ℝ) = 2 * ((2 ^ (j - 2) : ℕ) : ℝ) := by
      have hnat : 2 ^ (j + 1 - 2) = 2 * 2 ^ (j - 2) := by
        rw [show j + 1 - 2 = (j - 2) + 1 by omega, pow_succ]; ring
      exact_mod_cast hnat
    have htri : ‖∑ n ∈ 𝒜          A B, e (f n)‖ ≤ N := by
      calc ‖∑ n ∈ 𝒜          A B, e (f n)‖
          ≤ ∑ _n ∈ 𝒜          A B, ‖e (f _n)‖ := norm_sum_le _ _
        _ = ((𝒜          A B).card : ℝ) := by simp [norm_e]
        _ = N := by
            have hcard : (𝒜          A B).card = (B - A + 1).toNat := by
              rw [𝓜           ]; ring_nf
            rw [hcard, ← 𝔹               , 𝓘                   (by omega)]
    rw [hD1_eq]
    let H0 : ℝ := lam ^ (-1 / (D + 1))
    have hH0_pos : 0 < H0 := 𝓂                    hlam _
    have h_rhs_nonneg1 : 0 ≤ N * lam ^ (1 / (2 * (D + 1))) := by positivity
    have h_rhs_nonneg2 : 0 ≤ N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) * lam ^ (-1 / (2 * (D + 1))) := by
      positivity
    by_cases hH0_lt2 : H0 < 2
    · -- Case 1: H0 < 2 => lam^(-1/(D+1)) < 2 => 1 ≤ 2 * lam^(1/(2*(D+1)))
      have h_lam_inv : lam ^ (-1 / (D + 1)) < 2 := hH0_lt2
      have h_pow_half : (lam ^ (-1 / (D + 1))) ^ (1 / (2 : ℝ)) ≤ 2 ^ (1 / (2 : ℝ)) :=
        𝒴                 hH0_pos.le h_lam_inv.le (by norm_num)
      have h_eq_pow : (lam ^ (-1 / (D + 1))) ^ (1 / (2 : ℝ)) = lam ^ (-1 / (2 * (D + 1))) := by
        rw [← 𝒱             hlam.le]
        congr 1; field_simp
      rw [h_eq_pow] at h_pow_half
      have h_inv_le : 1 ≤ 2 * lam ^ (1 / (2 * (D + 1))) := by
        have h2_le : (2 : ℝ) ^ (1 / (2 : ℝ)) ≤ 2 := by
          rw [← 𝔫                ]
          nlinarith [𝔓                2, 𝔩            (by norm_num : (0 : ℝ) ≤ 2)]
        have hpos_p : 0 < lam ^ (1 / (2 * (D + 1))) := by positivity
        have hneg_eq : lam ^ (-1 / (2 * (D + 1))) = 1 / lam ^ (1 / (2 * (D + 1))) := by
          rw [neg_div, 𝓋             hlam.le, ← one_div]
        rw [hneg_eq, one_div_le hpos_p (by positivity)] at h_pow_half
        rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 2)]
        calc 1 / (2 : ℝ) ≤ 1 / (2 : ℝ) ^ (1 / (2 : ℝ)) :=
              one_div_le_one_div_of_le (by positivity) h2_le
          _ ≤ lam ^ (1 / (2 * (D + 1))) := h_pow_half
      calc ‖∑ n ∈ 𝒜          A B, e (f n)‖
          ≤ N := htri
        _ ≤ N * (2 * lam ^ (1 / (2 * (D + 1)))) := le_mul_of_one_le_right hN_pos.le h_inv_le
        _ = 2 * (N * lam ^ (1 / (2 * (D + 1)))) := by ring
        _ ≤ C * (N * lam ^ (1 / (2 * (D + 1))) +
              N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) * lam ^ (-1 / (2 * (D + 1)))) := by
            have h1 : 2 * (N * lam ^ (1 / (2 * (D + 1)))) ≤ C * (N * lam ^ (1 / (2 * (D + 1)))) := by
              gcongr
            linarith [mul_nonneg hC_pos.le h_rhs_nonneg2]
    · push Not at hH0_lt2
      by_cases hN_lt_H0 : N < H0
      · -- Case 2: N < H0 => N^(1/2^(j-1)) ≤ N^(1/2) ≤ H0^(1/2) = lam^(-1/(2*(D+1)))
        have h2jm1_ge2 : (2 : ℝ) ≤ ((2 ^ (j + 1 - 2) : ℕ) : ℝ) := by
          have : 2 ≤ 2 ^ (j + 1 - 2) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (j + 1 - 2) := 𝓓                    (by norm_num) (by omega)
          exact_mod_cast this
        have hexp_le : 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) h2jm1_ge2
        have hN_pow_le : N ^ (1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) ≤ N ^ (1 / (2 : ℝ)) :=
          𝒩                                hN_ge1 hexp_le
        have hNH0 : N ^ (1 / (2 : ℝ)) ≤ H0 ^ (1 / (2 : ℝ)) :=
          𝒴                 hN_pos.le hN_lt_H0.le (by norm_num)
        have hH0_half : H0 ^ (1 / (2 : ℝ)) = lam ^ (-1 / (2 * (D + 1))) := by
          dsimp [H0]
          rw [← 𝒱             hlam.le]
          congr 1; field_simp
        have hN_split : N = N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) *
            N ^ (1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) := by
          rw [← 𝒵             hN_pos]
          simp
        calc ‖∑ n ∈ 𝒜          A B, e (f n)‖
            ≤ N := htri
          _ = N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) *
                N ^ (1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) := hN_split
          _ ≤ N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) * lam ^ (-1 / (2 * (D + 1))) := by
              gcongr
              exact hN_pow_le.trans (hNH0.trans_eq hH0_half)
          _ ≤ C * (N * lam ^ (1 / (2 * (D + 1))) +
                N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) * lam ^ (-1 / (2 * (D + 1)))) := by
              have h1 : 1 ≤ C := by linarith
              have h2 : N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) * lam ^ (-1 / (2 * (D + 1))) ≤
                  C * (N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) * lam ^ (-1 / (2 * (D + 1)))) :=
                le_mul_of_one_le_left h_rhs_nonneg2 h1
              linarith [mul_nonneg hC_pos.le h_rhs_nonneg1]
      · -- Case 3: 2 ≤ H0 ≤ N
        push Not at hN_lt_H0
        let H := 𝒿         H0
        have hH_ge2 : 2 ≤ H := 𝕔            hH0_lt2
        have hH_ge1 : 1 ≤ H := by omega
        have hH_le_H0 : (H : ℝ) ≤ H0 := 𝓙            hH0_pos.le
        have hH_ge_half : H0 / 2 ≤ (H : ℝ) := by
          have := 𝕡                    H0
          linarith
        have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_ge1
        have hH_le_N : (H : ℤ) ≤ B - A + 1 := by
          have : ((H : ℤ) : ℝ) ≤ ((B - A + 1 : ℤ) : ℝ) := hH_le_H0.trans hN_lt_H0
          exact_mod_cast this
        have h_vdC := weyl_vdC_ineq (fun n => f (n : ℝ)) A B hAB H hH_ge1 hH_le_N
        have hr_bound : ∀ r ∈ 𝒜          (1 : ℤ) ((H : ℤ) - 1),
            ‖∑ n ∈ 𝒜          A (B - r), e (f ((n + r : ℤ) : ℝ) - f (n : ℝ))‖ ≤
              Cj * (N * ((r : ℝ) * lam) ^ (1 / D) +
                N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * ((r : ℝ) * lam) ^ (-1 / D)) := by
          intro r hr
          simp only [𝒞             ] at hr
          have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr.1
          have hABr : A ≤ B - r := by omega
          let g_r : ℝ → ℝ := fun y => f (y + (r : ℝ)) - f y
          have hg_eq : ∑ n ∈ 𝒜          A (B - r), e (f ((n + r : ℤ) : ℝ) - f (n : ℝ)) =
              ∑ n ∈ 𝒜          A (B - r), e (g_r (n : ℝ)) := by
            refine 𝒢                rfl fun n _ => ?_
            dsimp [g_r]; push_cast; rfl
          rw [hg_eq]
          have hg_cd : ∀ x ∈ Set.Icc (A : ℝ) ((B - r : ℤ) : ℝ), ContDiffAt ℝ (j : WithTop ℕ∞) g_r x := by
            intro x hx
            have hx2 : x ≤ (B : ℝ) - (r : ℝ) := by
              have h2 := hx.2
              push_cast at h2
              exact h2
            have h1 : ContDiffAt ℝ (j : WithTop ℕ∞) (fun y => f (y + (r : ℝ))) x := by
              apply contDiffAt_comp_add_const
              have hmem : x + (r : ℝ) ∈ Set.Icc (A : ℝ) (B : ℝ) := ⟨by linarith [hx.1], by linarith⟩
              exact (hf_cd _ hmem).of_le (by norm_cast; omega)
            have h2 : ContDiffAt ℝ (j : WithTop ℕ∞) f x := by
              have hmem : x ∈ Set.Icc (A : ℝ) (B : ℝ) := ⟨hx.1, by linarith⟩
              exact (hf_cd _ hmem).of_le (by norm_cast; omega)
            exact h1.sub h2
          have hg_bd : ∀ x ∈ Set.Icc (A : ℝ) ((B - r : ℤ) : ℝ),
              (r : ℝ) * lam ≤ iteratedDeriv j g_r x ∧ iteratedDeriv j g_r x ≤ α * ((r : ℝ) * lam) := by
            intro x hx
            have hx2 : x + (r : ℝ) ≤ (B : ℝ) := by
              have : x ≤ ((B - r : ℤ) : ℝ) := hx.2
              push_cast at this; linarith
            have hint_eq := iteratedDeriv_diff_eq_integral (j := j) (f := f) (a := (A : ℝ)) (b := (B : ℝ))
              hr_pos.le hf_cd hx.1 hx2
            change iteratedDeriv j g_r x = ∫ u in (0 : ℝ)..(r : ℝ), iteratedDeriv (j + 1) f (x + u) at hint_eq
            rw [hint_eq]
            have hint_u : IntervalIntegrable (fun u => iteratedDeriv (j + 1) f (x + u))
                𝒥                    0 (r : ℝ) := by
              have hcont : ContinuousOn (fun u => iteratedDeriv (j + 1) f (x + u))
                  (Set.Icc 0 (r : ℝ)) := by
                intro u hu
                have hmem : x + u ∈ Set.Icc (A : ℝ) (B : ℝ) := ⟨by linarith [hx.1, hu.1], by linarith [hu.2]⟩
                have hca := continuousAt_iteratedDeriv_of_contDiffAt (hf_cd _ hmem)
                exact (hca.comp (continuousAt_const.add continuousAt_id)).continuousWithinAt
              exact hcont.intervalIntegrable_of_Icc hr_pos.le
            constructor
            · have hlb := intervalIntegral.integral_mono_on hr_pos.le
                (continuous_const.intervalIntegrable (μ := 𝒥                   ) 0 (r : ℝ)) hint_u
                (fun u hu => (hf_bd _ ⟨by linarith [hx.1, hu.1], by linarith [hu.2]⟩).1)
              simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlb
              exact hlb
            · have hub := intervalIntegral.integral_mono_on hr_pos.le hint_u
                (continuous_const.intervalIntegrable (μ := 𝒥                   ) 0 (r : ℝ))
                (fun u hu => (hf_bd _ ⟨by linarith [hx.1, hu.1], by linarith [hu.2]⟩).2)
              simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hub
              linarith
          have h_ih := hCj A (B - r) hABr ((r : ℝ) * lam) (mul_pos hr_pos hlam) g_r hg_cd hg_bd
          set Nr : ℝ := (((B - r) - A + 1 : ℤ) : ℝ)
          have hNr_ge1 : 1 ≤ Nr := by dsimp [Nr]; exact_mod_cast (by omega : (1 : ℤ) ≤ (B - r) - A + 1)
          have hNr_le : Nr ≤ N := by dsimp [Nr, N]; exact_mod_cast (by omega : (B - r) - A + 1 ≤ B - A + 1)
          have h_mon : Nr * ((r : ℝ) * lam) ^ (1 / D) +
              Nr ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * ((r : ℝ) * lam) ^ (-1 / D) ≤
              N * ((r : ℝ) * lam) ^ (1 / D) +
              N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * ((r : ℝ) * lam) ^ (-1 / D) := by
            have h2jm2_ge1 : (1 : ℝ) ≤ ((2 ^ (j - 2) : ℕ) : ℝ) := by
              exact_mod_cast 𝓎              (j - 2) 2 (by norm_num)
            have hexp_nn : 0 ≤ 1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ) := by
              have : 1 / ((2 ^ (j - 2) : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ h2jm2_ge1 (by positivity)
              linarith
            have hNr_pow : Nr ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) ≤
                N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) :=
              𝒴                 (by positivity) hNr_le hexp_nn
            gcongr
          exact h_ih.trans (by gcongr)
        -- Sum over r ∈ Icc 1 (H - 1)
        have hsum_pos_pow : ∑ r ∈ 𝒜          (1 : ℤ) ((H : ℤ) - 1), (r : ℝ) ^ (1 / D) ≤
            (H : ℝ) * (H : ℝ) ^ (1 / D) := by
          have hterm : ∀ r ∈ 𝒜          (1 : ℤ) ((H : ℤ) - 1), (r : ℝ) ^ (1 / D) ≤ (H : ℝ) ^ (1 / D) := by
            intro r hr
            simp only [𝒞             ] at hr
            exact 𝒴                 (by exact_mod_cast (by omega : 0 ≤ r))
              (by exact_mod_cast (by omega : r ≤ (H : ℤ))) (by positivity)
          calc ∑ r ∈ 𝒜          (1 : ℤ) ((H : ℤ) - 1), (r : ℝ) ^ (1 / D)
              ≤ ∑ _r ∈ 𝒜          (1 : ℤ) ((H : ℤ) - 1), (H : ℝ) ^ (1 / D) := 𝒳                 hterm
            _ = ((𝒜          (1 : ℤ) ((H : ℤ) - 1)).card : ℝ) * (H : ℝ) ^ (1 / D) := by
                rw [𝒻               , nsmul_eq_mul]
            _ ≤ (H : ℝ) * (H : ℝ) ^ (1 / D) := by
                gcongr
                have hcard : (𝒜          (1 : ℤ) ((H : ℤ) - 1)).card = H - 1 := by
                  rw [𝓜           ]; omega
                rw [hcard]
                exact_mod_cast (𝖒          H 1)
        have hsum_neg_pow : ∑ r ∈ 𝒜          (1 : ℤ) ((H : ℤ) - 1), (r : ℝ) ^ (-1 / D) ≤
            3 * (H : ℝ) ^ (1 - 1 / D) := by
          simpa [neg_div] using sum_Icc_rpow_neg_le (one_div_pos.mpr hD_pos)
            (one_div_le_one_div_of_le (by norm_num) hD_ge2 |>.trans (by norm_num)) H hH_ge2
        have h_sum_r_le : ∑ r ∈ 𝒜          (1 : ℤ) ((H : ℤ) - 1),
              ‖∑ n ∈ 𝒜          A (B - r), e (f ((n + r : ℤ) : ℝ) - f (n : ℝ))‖ ≤
            Cj * (N * lam ^ (1 / D) * (H : ℝ) * (H : ℝ) ^ (1 / D) +
              3 * N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / D) * (H : ℝ) ^ (1 - 1 / D)) := by
          calc ∑ r ∈ 𝒜          (1 : ℤ) ((H : ℤ) - 1),
                ‖∑ n ∈ 𝒜          A (B - r), e (f ((n + r : ℤ) : ℝ) - f (n : ℝ))‖
              ≤ ∑ r ∈ 𝒜          (1 : ℤ) ((H : ℤ) - 1),
                  Cj * (N * ((r : ℝ) * lam) ^ (1 / D) +
                    N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * ((r : ℝ) * lam) ^ (-1 / D)) :=
                𝒳                 hr_bound
            _ = Cj * (N * lam ^ (1 / D) * ∑ r ∈ 𝒜          (1 : ℤ) ((H : ℤ) - 1), (r : ℝ) ^ (1 / D) +
                  N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / D) *
                    ∑ r ∈ 𝒜          (1 : ℤ) ((H : ℤ) - 1), (r : ℝ) ^ (-1 / D)) := by
                rw [← 𝒾             , 𝓛                     ]
                congr 1; congr 1
                · rw [𝒾             ]
                  refine 𝒢                rfl fun r hr => ?_
                  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by linarith [(𝒞.mp              hr).1] : 0 ≤ r)
                  rw [𝓏             hr_nn hlam.le]; ring
                · rw [𝒾             ]
                  refine 𝒢                rfl fun r hr => ?_
                  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by linarith [(𝒞.mp              hr).1] : 0 ≤ r)
                  rw [𝓏             hr_nn hlam.le]; ring
            _ ≤ Cj * (N * lam ^ (1 / D) * ((H : ℝ) * (H : ℝ) ^ (1 / D)) +
                  N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / D) * (3 * (H : ℝ) ^ (1 - 1 / D))) := by
                gcongr
            _ = Cj * (N * lam ^ (1 / D) * (H : ℝ) * (H : ℝ) ^ (1 / D) +
                  3 * N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / D) * (H : ℝ) ^ (1 - 1 / D)) := by
                ring
        -- Simplify H powers using H0 / 2 ≤ H ≤ H0 and H0 = lam^(-1/(D+1))
        have hD1_ne : 1 + (-1 / (D + 1)) ≠ 0 := by
          have h1 : 1 + (-1 / (D + 1)) = D / (D + 1) := by
            have : 0 < D + 1 := by linarith
            field_simp; ring
          rw [h1]; positivity
        have hlam_H0 : (lam * H0) ^ (1 / D) = lam ^ (1 / (D + 1)) := by
          dsimp [H0]
          rw [← 𝕥                  hlam.le hD1_ne, ← 𝒱             hlam.le]
          congr 1; field_simp; ring
        have hlam_H0_neg : (lam * H0) ^ (-1 / D) = lam ^ (-1 / (D + 1)) := by
          dsimp [H0]
          rw [← 𝕥                  hlam.le hD1_ne, ← 𝒱             hlam.le]
          congr 1; field_simp; ring
        have h_term1 : 2 * N ^ 2 / (H : ℝ) ≤ 4 * N ^ 2 * lam ^ (1 / (D + 1)) := by
          have h1 : 1 / (H : ℝ) ≤ 2 / H0 := by
            rw [div_le_div_iff₀ hH_pos hH0_pos]; linarith
          have h2 : 1 / H0 = lam ^ (1 / (D + 1)) := by
            dsimp [H0]; rw [neg_div, 𝓋             hlam.le, one_div, inv_inv]
          calc 2 * N ^ 2 / (H : ℝ) = 2 * N ^ 2 * (1 / (H : ℝ)) := by ring
            _ ≤ 2 * N ^ 2 * (2 / H0) := by gcongr
            _ = 4 * N ^ 2 * lam ^ (1 / (D + 1)) := by rw [← h2]; ring
        have h_term2 : (4 * N / (H : ℝ)) * (Cj * (N * lam ^ (1 / D) * (H : ℝ) * (H : ℝ) ^ (1 / D))) ≤
            4 * Cj * N ^ 2 * lam ^ (1 / (D + 1)) := by
          have h_eq : (4 * N / (H : ℝ)) * (Cj * (N * lam ^ (1 / D) * (H : ℝ) * (H : ℝ) ^ (1 / D))) =
              4 * Cj * N ^ 2 * (lam * (H : ℝ)) ^ (1 / D) := by
            rw [𝓏             hlam.le hH_pos.le]
            field_simp [hH_pos.ne']
          have h_le : (lam * (H : ℝ)) ^ (1 / D) ≤ (lam * H0) ^ (1 / D) := by
            apply 𝒴                 (by positivity) (by gcongr) (by positivity)
          rw [h_eq, ← hlam_H0]
          gcongr
        have h_term3 : (4 * N / (H : ℝ)) * (Cj * (3 * N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) *
              lam ^ (-1 / D) * (H : ℝ) ^ (1 - 1 / D))) ≤
            24 * Cj * N ^ (2 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / (D + 1)) := by
          have hH_split : (H : ℝ) ^ (1 - 1 / D) / (H : ℝ) = (H : ℝ) ^ (-1 / D) := by
            rw [sub_eq_add_neg, 𝒵             hH_pos, 𝓀            ]
            field_simp [hH_pos.ne']
          have hN_pow : N * N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) =
              N ^ (2 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) := by
            conv_lhs => congr; rw [← 𝓀             N]
            rw [← 𝒵             hN_pos]
            congr 1; ring
          have h_eq : (4 * N / (H : ℝ)) * (Cj * (3 * N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) *
                lam ^ (-1 / D) * (H : ℝ) ^ (1 - 1 / D))) =
              12 * Cj * N ^ (2 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * (lam * (H : ℝ)) ^ (-1 / D) := by
            rw [𝓏             hlam.le hH_pos.le]
            calc (4 * N / (H : ℝ)) * (Cj * (3 * N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) *
                    lam ^ (-1 / D) * (H : ℝ) ^ (1 - 1 / D)))
                = 12 * Cj * (N * N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ))) *
                    (lam ^ (-1 / D) * ((H : ℝ) ^ (1 - 1 / D) / (H : ℝ))) := by ring
              _ = 12 * Cj * N ^ (2 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) *
                    (lam ^ (-1 / D) * (H : ℝ) ^ (-1 / D)) := by rw [hN_pow, hH_split]
          have h_le : (lam * (H : ℝ)) ^ (-1 / D) ≤ 2 * (lam * H0) ^ (-1 / D) := by
            have h_half : (lam * (H0 / 2)) ^ (-1 / D) = (2 : ℝ) ^ (1 / D) * (lam * H0) ^ (-1 / D) := by
              rw [show lam * (H0 / 2) = (2 : ℝ)⁻¹ * (lam * H0) by ring,
                𝓏             (by positivity) (by positivity),
                ← 𝔏                , ← 𝒱             (by norm_num)]
              ring_nf
            have h_mon : (lam * (H : ℝ)) ^ (-1 / D) ≤ (lam * (H0 / 2)) ^ (-1 / D) :=
              𝓁                           (by positivity) (by gcongr) (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
            have h2D_le2 : (2 : ℝ) ^ (1 / D) ≤ 2 := by
              calc (2 : ℝ) ^ (1 / D) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    𝒩                                (by norm_num) (by
                      have : 1 / D ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hD_ge2
                      linarith)
                _ = 2 := 𝓀             2
            calc (lam * (H : ℝ)) ^ (-1 / D) ≤ (2 : ℝ) ^ (1 / D) * (lam * H0) ^ (-1 / D) :=
                  h_mon.trans_eq h_half
              _ ≤ 2 * (lam * H0) ^ (-1 / D) := by gcongr
          rw [h_eq, ← hlam_H0_neg]
          have h_mul : 12 * Cj * N ^ (2 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * (lam * (H : ℝ)) ^ (-1 / D) ≤
              12 * Cj * N ^ (2 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * (2 * (lam * H0) ^ (-1 / D)) := by
            gcongr
          linarith
        have h_sq_bound : ‖∑ n ∈ 𝒜          A B, e (f n)‖ ^ 2 ≤
            (4 + 4 * Cj) * N ^ 2 * lam ^ (1 / (D + 1)) +
              24 * Cj * N ^ (2 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / (D + 1)) := by
          calc ‖∑ n ∈ 𝒜          A B, e (f n)‖ ^ 2
              ≤ 2 * N ^ 2 / (H : ℝ) +
                  4 * N / (H : ℝ) * ∑ r ∈ 𝒜          (1 : ℤ) ((H : ℤ) - 1),
                    ‖∑ n ∈ 𝒜          A (B - r), e (f ((n + r : ℤ) : ℝ) - f (n : ℝ))‖ := h_vdC
            _ ≤ 2 * N ^ 2 / (H : ℝ) +
                  (4 * N / (H : ℝ)) * (Cj * (N * lam ^ (1 / D) * (H : ℝ) * (H : ℝ) ^ (1 / D) +
                    3 * N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / D) * (H : ℝ) ^ (1 - 1 / D))) := by
                gcongr
            _ = 2 * N ^ 2 / (H : ℝ) +
                  (4 * N / (H : ℝ)) * (Cj * (N * lam ^ (1 / D) * (H : ℝ) * (H : ℝ) ^ (1 / D))) +
                  (4 * N / (H : ℝ)) * (Cj * (3 * N ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) *
                    lam ^ (-1 / D) * (H : ℝ) ^ (1 - 1 / D))) := by ring
            _ ≤ 4 * N ^ 2 * lam ^ (1 / (D + 1)) +
                  4 * Cj * N ^ 2 * lam ^ (1 / (D + 1)) +
                  24 * Cj * N ^ (2 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / (D + 1)) := by
                gcongr
            _ = (4 + 4 * Cj) * N ^ 2 * lam ^ (1 / (D + 1)) +
                  24 * Cj * N ^ (2 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / (D + 1)) := by ring
        -- Take square root
        have h_sqrt_main : ‖∑ n ∈ 𝒜          A B, e (f n)‖ ≤
            (2 + 2 * 𝒬         Cj) * (N * lam ^ (1 / (2 * (D + 1)))) +
              𝒬         (24 * Cj) * (N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) *
                lam ^ (-1 / (2 * (D + 1)))) := by
          have h_rhs1_sq : (N * lam ^ (1 / (2 * (D + 1)))) ^ 2 = N ^ 2 * lam ^ (1 / (D + 1)) := by
            rw [mul_pow, ← 𝒰                 (lam ^ _), ← 𝒱             hlam.le]
            congr 1; congr 1; push_cast; field_simp
          have h_rhs2_sq : (N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) * lam ^ (-1 / (2 * (D + 1)))) ^ 2 =
              N ^ (2 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / (D + 1)) := by
            rw [mul_pow, ← 𝒰                 (N ^ _), ← 𝒱             hN_pos.le,
              ← 𝒰                 (lam ^ _), ← 𝒱             hlam.le]
            congr 1
            · congr 1; rw [h2jm1_eq]; push_cast; field_simp
            · congr 1; push_cast; field_simp
          have h_sum_sq : ‖∑ n ∈ 𝒜          A B, e (f n)‖ ^ 2 ≤
              ((2 + 2 * 𝒬         Cj) * (N * lam ^ (1 / (2 * (D + 1)))) +
                𝒬         (24 * Cj) * (N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) *
                  lam ^ (-1 / (2 * (D + 1))))) ^ 2 := by
            have h_ab : (4 + 4 * Cj : ℝ) ≤ (2 + 2 * 𝒬         Cj) ^ 2 := by
              have hsq : 𝒬         Cj ^ 2 = Cj := 𝔩            hCj_pos.le
              have hnn : 0 ≤ 𝒬         Cj := 𝔓                Cj
              nlinarith only [hsq, hnn]
            have h_cd : (24 * Cj : ℝ) = (𝒬         (24 * Cj)) ^ 2 := (𝔩            (by positivity)).symm
            set U1 := N * lam ^ (1 / (2 * (D + 1)))
            set U2 := N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) * lam ^ (-1 / (2 * (D + 1)))
            set A_c := (2 + 2 * 𝒬         Cj) * U1
            set B_c := 𝒬         (24 * Cj) * U2
            have hnn1 : 0 ≤ A_c := by positivity
            have hnn2 : 0 ≤ B_c := by positivity
            calc ‖∑ n ∈ 𝒜          A B, e (f n)‖ ^ 2
                ≤ (4 + 4 * Cj) * U1 ^ 2 + 24 * Cj * U2 ^ 2 := by
                  rw [h_rhs1_sq, h_rhs2_sq]; simpa only [mul_assoc] using h_sq_bound
              _ ≤ (2 + 2 * 𝒬         Cj) ^ 2 * U1 ^ 2 + (𝒬         (24 * Cj)) ^ 2 * U2 ^ 2 := by
                  rw [← h_cd]; gcongr
              _ = A_c ^ 2 + B_c ^ 2 := by ring
              _ ≤ (A_c + B_c) ^ 2 := by nlinarith only [hnn1, hnn2]
          exact le_of_sq_le_sq h_sum_sq (by positivity)
        have hC_ge : 2 + 2 * 𝒬         Cj + 𝒬         (24 * Cj) ≤ C := le_max_right _ _
        calc ‖∑ n ∈ 𝒜          A B, e (f n)‖
            ≤ (2 + 2 * 𝒬         Cj) * (N * lam ^ (1 / (2 * (D + 1)))) +
                𝒬         (24 * Cj) * (N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) *
                  lam ^ (-1 / (2 * (D + 1)))) := h_sqrt_main
          _ ≤ C * (N * lam ^ (1 / (2 * (D + 1)))) +
                C * (N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) * lam ^ (-1 / (2 * (D + 1)))) := by
              have h1 : 2 + 2 * 𝒬         Cj ≤ C := by
                have : 0 ≤ 𝒬         (24 * Cj) := 𝔓                _
                linarith
              have h2 : 𝒬         (24 * Cj) ≤ C := by
                have : 0 ≤ 2 + 2 * 𝒬         Cj := by positivity
                linarith
              gcongr
          _ = C * (N * lam ^ (1 / (2 * (D + 1))) +
                N ^ (1 - 1 / ((2 ^ (j + 1 - 2) : ℕ) : ℝ)) * lam ^ (-1 / (2 * (D + 1)))) := by ring

/-! ### Part 2b: Mean-value bound for non-integer exponents `l > 1` -/

lemma contDiffAt_rpow_const_pos {l : ℝ} {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (fun y : ℝ => y ^ l) x :=
  ŏ                                hx.ne'

lemma iteratedDeriv_rpow_const_pos (l : ℝ) : ∀ (j : ℕ) (x : ℝ), 0 < x →
    iteratedDeriv j (fun y : ℝ => y ^ l) x =
      (∏ i ∈ 𝒦            j, (l - (i : ℝ))) * x ^ (l - (j : ℝ))
  | 0, x, _ => by simp [iteratedDeriv_zero]
  | j + 1, x, hx => by
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv j (fun y : ℝ => y ^ l) =ᶠ[nhds x]
        fun y : ℝ => (∏ i ∈ 𝒦            j, (l - (i : ℝ))) * y ^ (l - (j : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact iteratedDeriv_rpow_const_pos l j y hy
    rw [heq.deriv_eq]
    have hd : HasDerivAt (fun y : ℝ => (∏ i ∈ 𝒦            j, (l - (i : ℝ))) * y ^ (l - (j : ℝ)))
        ((∏ i ∈ 𝒦            j, (l - (i : ℝ))) * ((l - (j : ℝ)) * x ^ (l - (j : ℝ) - 1))) x :=
      (𝓦                          (p := l - (j : ℝ)) (Or.inl hx.ne')).const_mul _
    rw [hd.deriv, Ĝ                     , mul_assoc]
    congr 2
    push_cast; ring

lemma iteratedDeriv_const_mul_rpow_pos (t l : ℝ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv j (fun y : ℝ => t * y ^ l) x =
      t * (∏ i ∈ 𝒦            j, (l - (i : ℝ))) * x ^ (l - (j : ℝ)) := by
  have h1 : iteratedDeriv j (fun y : ℝ => t * y ^ l) x = t * iteratedDeriv j (fun y : ℝ => y ^ l) x := by
    have hcd : ContDiffAt ℝ (j : WithTop ℕ∞) (fun y : ℝ => y ^ l) x := contDiffAt_rpow_const_pos hx j
    simpa [smul_eq_mul] using iteratedDeriv_const_smul (𝕜 := ℝ) t hcd
  rw [h1, iteratedDeriv_rpow_const_pos l j x hx]
  ring

lemma nonint_medium_t_bound {l : ℝ} (hl : 1 < l) {P : ℕ} (hP : 1 ≤ P) {t : ℝ}
    (ht1 : (P : ℝ) ^ (-l) ≤ t) (ht2 : t ≤ (1 / (4 * l)) * (P : ℝ) ^ (-(l - 1))) :
    ‖expSum l P t‖ ≤ (1 + 3 / l) * t ^ (-1 / l) := by
  have hl_pos : 0 < l := by linarith
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have ht_pos : 0 < t := lt_of_lt_of_le (𝓂                    hP_pos _) ht1
  have hP_pow_le1 : (P : ℝ) ^ (-(l - 1)) ≤ 1 := by
    rw [𝓋             hP_pos.le]
    have h1 : (1 : ℝ) ≤ (P : ℝ) ^ (l - 1) := 𝓫                (by exact_mod_cast hP) (by linarith)
    exact inv_le_one_of_one_le₀ h1
  have ht_le_4l : t ≤ 1 / (4 * l) := by
    calc t ≤ (1 / (4 * l)) * (P : ℝ) ^ (-(l - 1)) := ht2
      _ ≤ (1 / (4 * l)) * 1 := by gcongr
      _ = 1 / (4 * l) := mul_one _
  have ht_lt1 : t < 1 := by
    have : 1 / (4 * l) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  let M : ℕ := 𝒿         (t ^ (-1 / l))
  have h_tinv_gt1 : 1 < t ^ (-1 / l) := by
    rw [neg_div, 𝓋             ht_pos.le, one_lt_inv_iff₀]
    exact ⟨𝓂                    ht_pos _, Ł                ht_pos.le ht_lt1 (by positivity)⟩
  have hM_ge1 : 1 ≤ M := 𝕔            (by exact_mod_cast h_tinv_gt1.le)
  have hM_le : (M : ℝ) ≤ t ^ (-1 / l) := 𝓙            (by positivity)
  have htinv_lt_M1 : t ^ (-1 / l) < (M : ℝ) + 1 := 𝓔                    _
  -- Split Icc 1 P at min M P
  let M' := min M P
  have hM'_ge1 : 1 ≤ M' := le_min hM_ge1 hP
  have h_part : 𝒜          1 P = 𝒜          1 M' ∪ 𝒜          (M' + 1) P := by
    ext x
    simp only [𝓖               , 𝒞             ]
    omega
  have h_disj : Disjoint (𝒜          1 M') (𝒜          (M' + 1) P) := by
    rw [𝓊                   ]
    intro x hx1 hx2
    simp only [𝒞             ] at hx1 hx2
    omega
  have hsum_split : expSum l P t =
      (∑ x ∈ 𝒜          1 M', e (t * (x : ℝ) ^ l)) +
        ∑ x ∈ 𝒜          (M' + 1) P, e (t * (x : ℝ) ^ l) := by
    unfold expSum
    rw [h_part, 𝓪                h_disj]
  have h_head : ‖∑ x ∈ 𝒜          1 M', e (t * (x : ℝ) ^ l)‖ ≤ t ^ (-1 / l) := by
    calc ‖∑ x ∈ 𝒜          1 M', e (t * (x : ℝ) ^ l)‖
        ≤ ∑ _x ∈ 𝒜          1 M', ‖e (t * (_x : ℝ) ^ l)‖ := norm_sum_le _ _
      _ = (M' : ℝ) := by simp [norm_e]
      _ ≤ (M : ℝ) := by exact_mod_cast min_le_left M P
      _ ≤ t ^ (-1 / l) := hM_le
  have h_tail : ‖∑ x ∈ 𝒜          (M' + 1) P, e (t * (x : ℝ) ^ l)‖ ≤ (3 / l) * t ^ (-1 / l) := by
    by_cases hMP : P ≤ M
    · have hM'_eq : M' = P := min_eq_right hMP
      have hempty : 𝒜          (M' + 1) P = ∅ := by rw [𝔒                      ]; omega
      rw [hempty, 𝓱               , norm_zero]
      positivity
    · push Not at hMP
      have hM'_eq : M' = M := min_eq_left hMP.le
      rw [hM'_eq]
      let f : ℤ → ℝ := fun n => t * ((n : ℝ) ^ l)
      have hsum_cast : ∑ x ∈ 𝒜          (M + 1) P, e (t * (x : ℝ) ^ l) =
          ∑ n ∈ 𝒜          ((M + 1 : ℕ) : ℤ) (P : ℤ), e (f n) := by
        refine 𝕨                (fun x : ℕ => (x : ℤ)) 𝓒         ?_ ?_ ?_ ?_ ?_
        · intro x hx; simp only [𝒞             ] at hx ⊢; omega
        · intro n hn; simp only [𝒞             ] at hn ⊢; omega
        · intro x _; simp
        · intro n hn; simp only [𝒞             ] at hn; omega
        · intro x _; dsimp [f]; simp
      rw [hsum_cast]
      let lam : ℝ := l * t ^ (1 / l)
      have hlam_pos : 0 < lam := by positivity
      have h_upper_P : t * l * (P : ℝ) ^ (l - 1) ≤ 1 / 4 := by
        have hPl1 : (P : ℝ) ^ (-(l - 1)) * (P : ℝ) ^ (l - 1) = 1 := by
          rw [← 𝒵             hP_pos]; simp
        calc t * l * (P : ℝ) ^ (l - 1)
            ≤ ((1 / (4 * l)) * (P : ℝ) ^ (-(l - 1))) * l * (P : ℝ) ^ (l - 1) := by
              gcongr
          _ = (1 / 4) * ((P : ℝ) ^ (-(l - 1)) * (P : ℝ) ^ (l - 1)) := by
              field_simp
          _ = 1 / 4 := by rw [hPl1, mul_one]
      have hlam_le_quarter : lam ≤ 1 / 4 := by
        have hMP_r : t ^ (-1 / l) < (P : ℝ) := by
          have : ((M : ℝ) + 1) ≤ (P : ℝ) := by exact_mod_cast hMP
          linarith
        have hP_l1 : (t ^ (-1 / l)) ^ (l - 1) ≤ (P : ℝ) ^ (l - 1) :=
          𝒴                 (by positivity) hMP_r.le (by linarith)
        have hpow_eq : t * l * (t ^ (-1 / l)) ^ (l - 1) = lam := by
          rw [← 𝒱             ht_pos.le]
          have h1 : t = t ^ (1 : ℝ) := (𝓀             t).symm
          conv_lhs => congr; congr; rw [h1]
          rw [mul_comm (t ^ (1 : ℝ)) l, mul_assoc, ← 𝒵             ht_pos]
          congr 2; field_simp; ring
        calc lam = t * l * (t ^ (-1 / l)) ^ (l - 1) := hpow_eq.symm
          _ ≤ t * l * (P : ℝ) ^ (l - 1) := by gcongr
          _ ≤ 1 / 4 := h_upper_P
      have hlam_half : lam ≤ 1 / 2 := by linarith
      have hderiv_step : ∀ n : ℤ, ((M + 1 : ℕ) : ℤ) ≤ n → n ≤ (P : ℤ) - 1 →
          f (n + 1) - f n = ∫ u in (0 : ℝ)..1, t * l * ((n : ℝ) + u) ^ (l - 1) := by
        intro n hnM hnP
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          linarith
        have hderiv : ∀ u ∈ 𝔮        (0 : ℝ) 1,
            HasDerivAt (fun v : ℝ => t * ((n : ℝ) + v) ^ l) (t * l * ((n : ℝ) + u) ^ (l - 1)) u := by
          intro u hu
          rw [𝔉              zero_le_one] at hu
          have hne : (n : ℝ) + u ≠ 0 := by linarith [hu.1]
          have hd := (𝓦                          (p := l) (Or.inl hne)).comp u ((hasDerivAt_id u).const_add (n : ℝ))
          have hdm := hd.const_mul t
          simpa [mul_assoc] using hdm
        have hint : IntervalIntegrable (fun u : ℝ => t * l * ((n : ℝ) + u) ^ (l - 1)) 𝒥                    0 1 := by
          have hcont : ContinuousOn (fun u : ℝ => t * l * ((n : ℝ) + u) ^ (l - 1)) (Set.Icc 0 1) := by
            intro u hu
            have hne : (n : ℝ) + u ≠ 0 := by linarith [hu.1]
            exact ((𝒹                            ((n : ℝ) + u) (l - 1) (Or.inl hne)).comp
              (continuousAt_const.add continuousAt_id)).const_mul _ |>.continuousWithinAt
          exact hcont.intervalIntegrable_of_Icc zero_le_one
        have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
        simp only [add_zero] at hint_eq
        dsimp [f]
        have heq1 : ((n + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
        rw [heq1, ← hint_eq]
      have hkl := kusmin_landau f ((M + 1 : ℕ) : ℤ) (P : ℤ) (by omega) hlam_pos hlam_half
        (by
          intro n hn
          simp only [𝒞             ] at hn
          rw [hderiv_step n hn.1 hn.2]
          have hn_ge_tinv : t ^ (-1 / l) ≤ (n : ℝ) := by
            have : (M : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn.1
            linarith
          have hn1_le_P : (n : ℝ) + 1 ≤ (P : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ (P : ℤ))
          have h_integrable : IntervalIntegrable (fun u : ℝ => t * l * ((n : ℝ) + u) ^ (l - 1))
              𝒥                    0 1 := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hcont : ContinuousOn (fun u : ℝ => t * l * ((n : ℝ) + u) ^ (l - 1)) (Set.Icc 0 1) := by
              intro u hu
              exact ((𝒹                            ((n : ℝ) + u) (l - 1) (Or.inl (by linarith [hu.1]))).comp
                (continuousAt_const.add continuousAt_id)).const_mul _ |>.continuousWithinAt
            exact hcont.intervalIntegrable_of_Icc zero_le_one
          constructor
          · have h_lb : ∀ u ∈ Set.Icc (0 : ℝ) 1, lam ≤ t * l * ((n : ℝ) + u) ^ (l - 1) := by
              intro u hu
              have h1 : t ^ (-1 / l) ≤ (n : ℝ) + u := by linarith [hu.1]
              have h2 : (t ^ (-1 / l)) ^ (l - 1) ≤ ((n : ℝ) + u) ^ (l - 1) :=
                𝒴                 (by positivity) h1 (by linarith)
              have hpow_eq : t * l * (t ^ (-1 / l)) ^ (l - 1) = lam := by
                rw [← 𝒱             ht_pos.le]
                conv_lhs => congr; congr; rw [← 𝓀             t]
                rw [mul_comm (t ^ (1 : ℝ)) l, mul_assoc, ← 𝒵             ht_pos]
                congr 2; field_simp; ring
              calc lam = t * l * (t ^ (-1 / l)) ^ (l - 1) := hpow_eq.symm
                _ ≤ t * l * ((n : ℝ) + u) ^ (l - 1) := by gcongr
            simpa using intervalIntegral.integral_mono_on zero_le_one
              (continuous_const.intervalIntegrable (μ := 𝒥                   ) 0 1) h_integrable h_lb
          · have h_ub : ∀ u ∈ Set.Icc (0 : ℝ) 1, t * l * ((n : ℝ) + u) ^ (l - 1) ≤ 1 - lam := by
              intro u hu
              have h1 : (n : ℝ) + u ≤ (P : ℝ) := by linarith [hu.2]
              have h2 : ((n : ℝ) + u) ^ (l - 1) ≤ (P : ℝ) ^ (l - 1) :=
                𝒴                 (by
                  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 0 ≤ n)
                  exact add_nonneg hn_nn hu.1) h1 (by linarith)
              calc t * l * ((n : ℝ) + u) ^ (l - 1)
                  ≤ t * l * (P : ℝ) ^ (l - 1) := by gcongr
                _ ≤ 1 / 4 := h_upper_P
                _ ≤ 1 - lam := by linarith
            simpa using intervalIntegral.integral_mono_on zero_le_one
              h_integrable (continuous_const.intervalIntegrable (μ := 𝒥                   ) 0 1) h_ub)
        (by
          intro n m hnM hnm hmP
          rw [hderiv_step n hnM (hnm.trans hmP), hderiv_step m (hnM.trans hnm) hmP]
          have h_int_n : IntervalIntegrable (fun u : ℝ => t * l * ((n : ℝ) + u) ^ (l - 1))
              𝒥                    0 1 := by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hcont : ContinuousOn (fun u : ℝ => t * l * ((n : ℝ) + u) ^ (l - 1)) (Set.Icc 0 1) := fun u hu =>
              ((𝒹                            ((n : ℝ) + u) (l - 1) (Or.inl (by linarith [hu.1]))).comp
                (continuousAt_const.add continuousAt_id)).const_mul _ |>.continuousWithinAt
            exact hcont.intervalIntegrable_of_Icc zero_le_one
          have h_int_m : IntervalIntegrable (fun u : ℝ => t * l * ((m : ℝ) + u) ^ (l - 1))
              𝒥                    0 1 := by
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            have hcont : ContinuousOn (fun u : ℝ => t * l * ((m : ℝ) + u) ^ (l - 1)) (Set.Icc 0 1) := fun u hu =>
              ((𝒹                            ((m : ℝ) + u) (l - 1) (Or.inl (by linarith [hu.1]))).comp
                (continuousAt_const.add continuousAt_id)).const_mul _ |>.continuousWithinAt
            exact hcont.intervalIntegrable_of_Icc zero_le_one
          apply intervalIntegral.integral_mono_on zero_le_one h_int_n h_int_m
          intro u hu
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) + u := by
            have : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 0 ≤ n)
            linarith [hu.1]
          have hnm_r : (n : ℝ) + u ≤ (m : ℝ) + u := by
            have : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
            linarith
          gcongr)
      have h_inv_eq : 3 / lam = (3 / l) * t ^ (-1 / l) := by
        dsimp [lam]
        rw [neg_div, 𝓋             ht_pos.le]
        field_simp
      linarith
  calc ‖expSum l P t‖
      ≤ ‖∑ x ∈ 𝒜          1 M', e (t * (x : ℝ) ^ l)‖ +
          ‖∑ x ∈ 𝒜          (M' + 1) P, e (t * (x : ℝ) ^ l)‖ := by
        rw [hsum_split]; exact norm_add_le _ _
    _ ≤ t ^ (-1 / l) + (3 / l) * t ^ (-1 / l) := add_le_add h_head h_tail
    _ = (1 + 3 / l) * t ^ (-1 / l) := by ring

lemma dyadic_split {M0 P : ℕ} (h1 : 1 ≤ M0) (hMP : M0 ≤ P) (g : ℕ → ℂ) :
    ∑ x ∈ 𝒜          1 P, g x =
      (∑ x ∈ 𝒜          1 (M0 - 1), g x) +
        ∑ m ∈ 𝒦            (Nat.log 2 P + 1),
          ∑ x ∈ 𝒜          (max M0 (2 ^ m)) (min P (2 ^ (m + 1) - 1)), g x := by
  have hpart : 𝒜          1 P = 𝒜          1 (M0 - 1) ∪ 𝒜          M0 P := by
    ext x; simp only [𝓖               , 𝒞             ]; omega
  have hdisj : Disjoint (𝒜          1 (M0 - 1)) (𝒜          M0 P) := by
    rw [𝓊                   ]
    intro x hx1 hx2
    simp only [𝒞             ] at hx1 hx2
    omega
  rw [hpart, 𝓪                hdisj]
  congr 1
  let B : ℕ → Finset ℕ := fun m => 𝒜          (max M0 (2 ^ m)) (min P (2 ^ (m + 1) - 1))
  have hbi : 𝒜          M0 P = (𝒦            (Nat.log 2 P + 1)).biUnion B := by
    ext x
    simp only [𝒞             , ĥ                 , 𝒷               , B]
    constructor
    · rintro ⟨hxM0, hxP⟩
      have hx1 : 1 ≤ x := h1.trans hxM0
      refine ⟨Nat.log 2 x, 𝕵                 (𝕮                  hxP), ?_, ?_⟩
      · exact max_le hxM0 (𝔅                   2 (by omega))
      · refine le_min hxP ?_
        have := 𝕌                        (by norm_num : 1 < 2) x
        omega
    · rintro ⟨m, _, hx1, hx2⟩
      exact ⟨(le_max_left _ _).trans hx1, hx2.trans (min_le_left _ _)⟩
  have hpw : (𝒦            (Nat.log 2 P + 1) : Set ℕ).PairwiseDisjoint B := by
    intro m _ n _ hmn
    change Disjoint (B m) (B n)
    rw [𝓊                   ]
    intro x hxm hxn
    simp only [B, 𝒞             ] at hxm hxn
    have hm1 : 2 ^ m ≤ x := (le_max_right _ _).trans hxm.1
    have hm2 : x < 2 ^ (m + 1) := by
      have : x ≤ 2 ^ (m + 1) - 1 := hxm.2.trans (min_le_right _ _)
      have : 1 ≤ 2 ^ (m + 1) := 𝓎              _ _ (by norm_num)
      omega
    have hn1 : 2 ^ n ≤ x := (le_max_right _ _).trans hxn.1
    have hn2 : x < 2 ^ (n + 1) := by
      have : x ≤ 2 ^ (n + 1) - 1 := hxn.2.trans (min_le_right _ _)
      have : 1 ≤ 2 ^ (n + 1) := 𝓎              _ _ (by norm_num)
      omega
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have : 2 ^ (m + 1) ≤ 2 ^ n := 𝓓                    (by norm_num) hlt
      omega
    · have : 2 ^ (n + 1) ≤ 2 ^ m := 𝓓                    (by norm_num) hgt
      omega
  rw [hbi, ě                  hpw]

lemma choose_vdC_order {l : ℝ} {k : ℕ} (hk2 : 2 ≤ k) (hl_hi : l < (k : ℝ))
    {γ θ : ℝ} (hγ : γ ≤ 1 / 4) (hγ_k : γ ≤ ((k : ℝ) - l) / 2)
    (hθ0 : 0 ≤ θ) (hθ_hi : θ ≤ l - 1 / 2) :
    ∃ j ∈ 𝒜          2 k, l - (j : ℝ) + γ ≤ θ ∧ θ ≤ l - (j : ℝ) + 3 / 2 := by
  let S : Finset ℕ := (𝒜          2 k).filter (fun j : ℕ => l - (j : ℝ) + γ ≤ θ)
  have hk_mem : k ∈ S := by
    simp only [S, 𝒪                , 𝒞             ]
    refine ⟨⟨hk2, le_rfl⟩, ?_⟩
    linarith
  have hSne : S.Nonempty := ⟨k, hk_mem⟩
  let j := S.min' hSne
  have hj_mem : j ∈ S := 𝔶               S hSne
  simp only [S, 𝒪                , 𝒞             ] at hj_mem
  refine ⟨j, 𝒞.mpr              hj_mem.1, hj_mem.2, ?_⟩
  by_cases hj2 : j = 2
  · rw [hj2]; norm_num; linarith
  · have hj_gt2 : 2 < j := lt_of_le_of_ne hj_mem.1.1 (Ne.symm hj2)
    have hjm1_mem : j - 1 ∈ 𝒜          2 k := 𝒞.mpr              ⟨by omega, by omega⟩
    have hjm1_notin : j - 1 ∉ S := by
      intro hmem
      have := 𝔄              S (j - 1) hmem
      omega
    simp only [S, 𝒪                , hjm1_mem, true_and, not_le] at hjm1_notin
    have hcast' : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      have hsub := 𝔯            (R := ℝ) (by omega : 1 ≤ j)
      simpa using hsub
    rw [hcast'] at hjm1_notin
    linarith

lemma min_rpow_bounds {P A_nat k j : ℕ} {l η : ℝ}
    (hP2 : (2 : ℝ) ≤ (P : ℝ)) (hA_pos : (0 : ℝ) < (A_nat : ℝ)) (hA_le_P : (A_nat : ℝ) ≤ (P : ℝ))
    (hA_ge_Peta : (P : ℝ) ^ (1 - η) ≤ (A_nat : ℝ)) (hη_pos : 0 < η)
    (h_abs_lj : |l - (j : ℝ)| ≤ (k : ℝ)) :
    (2 : ℝ) ^ (-(k : ℝ)) * (P : ℝ) ^ (l - (j : ℝ) - (k : ℝ) * η) ≤
      min ((A_nat : ℝ) ^ (l - (j : ℝ))) ((2 * (A_nat : ℝ)) ^ (l - (j : ℝ))) ∧
    min ((A_nat : ℝ) ^ (l - (j : ℝ))) ((2 * (A_nat : ℝ)) ^ (l - (j : ℝ))) ≤
      (2 : ℝ) ^ k * (P : ℝ) ^ (l - (j : ℝ) + (k : ℝ) * η) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have h2_neg_le1 : (2 : ℝ) ^ (-(k : ℝ)) ≤ 1 := by
    rw [𝓋             (by norm_num)]
    exact inv_le_one_of_one_le₀ (𝓫                (by norm_num) hk_nn)
  have h2_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast 𝓎              k 2 (by norm_num)
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by linarith
  have h_abs1 : -(k : ℝ) ≤ l - (j : ℝ) := (abs_le.mp h_abs_lj).1
  have h_abs2 : l - (j : ℝ) ≤ (k : ℝ) := (abs_le.mp h_abs_lj).2
  constructor
  · apply le_min
    · by_cases hlj : 0 ≤ l - (j : ℝ)
      · have h1 : (P : ℝ) ^ (l - (j : ℝ) - (k : ℝ) * η) ≤ (P : ℝ) ^ (l - (j : ℝ) - (l - (j : ℝ)) * η) :=
          𝒩                                hP1 (by nlinarith only [h_abs2, hη_pos])
        have h2 : (P : ℝ) ^ (l - (j : ℝ) - (l - (j : ℝ)) * η) = ((P : ℝ) ^ (1 - η)) ^ (l - (j : ℝ)) := by
          rw [← 𝒱             hP_pos.le]; congr 1; ring
        have h3 : ((P : ℝ) ^ (1 - η)) ^ (l - (j : ℝ)) ≤ (A_nat : ℝ) ^ (l - (j : ℝ)) :=
          𝒴                 (by positivity) hA_ge_Peta hlj
        exact (mul_le_of_le_one_left (by positivity) h2_neg_le1).trans (h1.trans (h2.symm ▸ h3))
      · push Not at hlj
        have h1 : (P : ℝ) ^ (l - (j : ℝ) - (k : ℝ) * η) ≤ (P : ℝ) ^ (l - (j : ℝ)) :=
          𝒩                                hP1 (by linarith [mul_nonneg hk_nn hη_pos.le])
        have h2 : (P : ℝ) ^ (l - (j : ℝ)) ≤ (A_nat : ℝ) ^ (l - (j : ℝ)) :=
          𝓁                           hA_pos hA_le_P hlj.le
        exact (mul_le_of_le_one_left (by positivity) h2_neg_le1).trans (h1.trans h2)
    · by_cases hlj : 0 ≤ l - (j : ℝ)
      · have h1 : (P : ℝ) ^ (l - (j : ℝ) - (k : ℝ) * η) ≤ (P : ℝ) ^ (l - (j : ℝ) - (l - (j : ℝ)) * η) :=
          𝒩                                hP1 (by nlinarith only [h_abs2, hη_pos])
        have h2 : (P : ℝ) ^ (l - (j : ℝ) - (l - (j : ℝ)) * η) = ((P : ℝ) ^ (1 - η)) ^ (l - (j : ℝ)) := by
          rw [← 𝒱             hP_pos.le]; congr 1; ring
        have h3 : ((P : ℝ) ^ (1 - η)) ^ (l - (j : ℝ)) ≤ (A_nat : ℝ) ^ (l - (j : ℝ)) :=
          𝒴                 (by positivity) hA_ge_Peta hlj
        have h4 : (A_nat : ℝ) ^ (l - (j : ℝ)) ≤ (2 * (A_nat : ℝ)) ^ (l - (j : ℝ)) :=
          𝒴                 hA_pos.le (by linarith) hlj
        exact (mul_le_of_le_one_left (by positivity) h2_neg_le1).trans (h1.trans (h2.symm ▸ (h3.trans h4)))
      · push Not at hlj
        have h2_ge : (2 : ℝ) ^ (-(k : ℝ)) ≤ (2 : ℝ) ^ (l - (j : ℝ)) :=
          𝒩                                (by norm_num) h_abs1
        have hP_le : (P : ℝ) ^ (l - (j : ℝ) - (k : ℝ) * η) ≤ (P : ℝ) ^ (l - (j : ℝ)) :=
          𝒩                                hP1 (by linarith [mul_nonneg hk_nn hη_pos.le])
        have hmul : (2 : ℝ) ^ (l - (j : ℝ)) * (P : ℝ) ^ (l - (j : ℝ)) = (2 * (P : ℝ)) ^ (l - (j : ℝ)) :=
          (𝓏             (by norm_num) hP_pos.le).symm
        have h2PA : (2 * (P : ℝ)) ^ (l - (j : ℝ)) ≤ (2 * (A_nat : ℝ)) ^ (l - (j : ℝ)) :=
          𝓁                           (by positivity) (by linarith) hlj.le
        exact (mul_le_mul h2_ge hP_le (by positivity) (by positivity)).trans (hmul.symm ▸ h2PA)
  · by_cases hlj : 0 ≤ l - (j : ℝ)
    · have h1 : (A_nat : ℝ) ^ (l - (j : ℝ)) ≤ (P : ℝ) ^ (l - (j : ℝ)) :=
        𝒴                 hA_pos.le hA_le_P hlj
      have h2 : (P : ℝ) ^ (l - (j : ℝ)) ≤ (P : ℝ) ^ (l - (j : ℝ) + (k : ℝ) * η) :=
        𝒩                                hP1 (by linarith [mul_nonneg hk_nn hη_pos.le])
      exact (min_le_left _ _).trans ((h1.trans h2).trans (le_mul_of_one_le_left (by positivity) h2_ge1))
    · push Not at hlj
      have h1 : (A_nat : ℝ) ^ (l - (j : ℝ)) ≤ ((P : ℝ) ^ (1 - η)) ^ (l - (j : ℝ)) :=
        𝓁                           (by positivity) hA_ge_Peta hlj.le
      have h2 : ((P : ℝ) ^ (1 - η)) ^ (l - (j : ℝ)) = (P : ℝ) ^ (l - (j : ℝ) - (l - (j : ℝ)) * η) := by
        rw [← 𝒱             hP_pos.le]; congr 1; ring
      have h3 : (P : ℝ) ^ (l - (j : ℝ) - (l - (j : ℝ)) * η) ≤ (P : ℝ) ^ (l - (j : ℝ) + (k : ℝ) * η) :=
        𝒩                                hP1 (by nlinarith only [h_abs1, hη_pos])
      exact (min_le_left _ _).trans ((h1.trans (h2 ▸ h3)).trans (le_mul_of_one_le_left (by positivity) h2_ge1))

lemma nonint_block_bound {l t : ℝ} {k j P A_nat B_nat : ℕ}
    (hl_lo : (k : ℝ) - 1 < l) (hl_hi : l < (k : ℝ)) (hj2 : 2 ≤ j) (hjk : j ≤ k) (hk2 : 2 ≤ k)
    (hP2 : (2 : ℝ) ≤ (P : ℝ)) (hAB : A_nat ≤ B_nat) (hB_le_P : B_nat ≤ P)
    (hB_le_2A : B_nat ≤ 2 * A_nat)
    {γ η δ_raw Cj : ℝ} (hγ_pos : 0 < γ) (hγ_le_quarter : γ ≤ 1 / 4)
    (hη_pos : 0 < η) (hkη : (k : ℝ) * η = γ / 4)
    (hδ_le_eta : δ_raw ≤ η)
    (hδ_le_gamma : δ_raw ≤ γ / (2 * ((2 ^ k - 2 : ℕ) : ℝ)))
    (hδ_le_two : δ_raw ≤ 1 / (8 * ((2 ^ (k - 2) : ℕ) : ℝ)))
    (hA_ge_Peta : (P : ℝ) ^ (1 - η) ≤ (A_nat : ℝ))
    (ht_lo_j : (P : ℝ) ^ (-(l - (j : ℝ) + 3 / 2)) ≤ t)
    (ht_hi_j : t ≤ (P : ℝ) ^ (-(l - (j : ℝ) + γ)))
    (hCj_pos : 0 < Cj)
    (hCj_bd : ∀ (A B : ℤ), A ≤ B → ∀ (lam : ℝ), 0 < lam → ∀ (f : ℝ → ℝ),
      (∀ x ∈ Set.Icc (A : ℝ) (B : ℝ), ContDiffAt ℝ (j : WithTop ℕ∞) f x) →
      (∀ x ∈ Set.Icc (A : ℝ) (B : ℝ), lam ≤ iteratedDeriv j f x ∧ iteratedDeriv j f x ≤ ((2 ^ k : ℕ) : ℝ) * lam) →
      ‖∑ n ∈ 𝒜          A B, e (f n)‖ ≤
        Cj * (((B - A + 1 : ℤ) : ℝ) * lam ^ (1 / ((2 ^ j - 2 : ℕ) : ℝ)) +
          ((B - A + 1 : ℤ) : ℝ) ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) *
            lam ^ (-1 / ((2 ^ j - 2 : ℕ) : ℝ)))) :
    ‖∑ x ∈ 𝒜          A_nat B_nat, e (t * (x : ℝ) ^ l)‖ ≤
      max 1 (Cj * (((∏ i ∈ 𝒦            j, (l - (i : ℝ))) * (2 : ℝ) ^ k) ^ (1 / ((2 ^ j - 2 : ℕ) : ℝ)) +
        ((∏ i ∈ 𝒦            j, (l - (i : ℝ))) * (2 : ℝ) ^ (-(k : ℝ))) ^ (-1 / ((2 ^ j - 2 : ℕ) : ℝ)))) *
        (P : ℝ) ^ (1 - δ_raw) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hA_ge_1 : 1 ≤ A_nat := by
    have hη_le : η ≤ 1 / 4 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have : (k : ℝ) * η ≤ 1 / 16 := by linarith
      nlinarith only [this, hk1, hη_pos]
    have h1 : (1 : ℝ) ≤ (P : ℝ) ^ (1 - η) := 𝓫                (by linarith) (by linarith)
    exact_mod_cast h1.trans hA_ge_Peta
  have hA_pos : (0 : ℝ) < (A_nat : ℝ) := by exact_mod_cast hA_ge_1
  have hA_le_P : (A_nat : ℝ) ≤ (P : ℝ) := by exact_mod_cast hAB.trans hB_le_P
  let N_nat := B_nat - A_nat + 1
  by_cases hN_small : (N_nat : ℝ) ≤ (P : ℝ) ^ (1 - η)
  · have htri : ‖∑ x ∈ 𝒜          A_nat B_nat, e (t * (x : ℝ) ^ l)‖ ≤ (N_nat : ℝ) := by
      calc ‖∑ x ∈ 𝒜          A_nat B_nat, e (t * (x : ℝ) ^ l)‖
          ≤ ∑ _x ∈ 𝒜          A_nat B_nat, ‖e (t * (_x : ℝ) ^ l)‖ := norm_sum_le _ _
        _ = ((𝒜          A_nat B_nat).card : ℝ) := by simp [norm_e]
        _ = (N_nat : ℝ) := by
            have : (𝒜          A_nat B_nat).card = N_nat := by simp [N_nat, 𝔰           ]; omega
            rw [this]
    have h_pow_le : (P : ℝ) ^ (1 - η) ≤ (P : ℝ) ^ (1 - δ_raw) :=
      𝒩                                (by linarith) (by linarith)
    calc ‖∑ x ∈ 𝒜          A_nat B_nat, e (t * (x : ℝ) ^ l)‖
        ≤ (N_nat : ℝ) := htri
      _ ≤ (P : ℝ) ^ (1 - η) := hN_small
      _ ≤ (P : ℝ) ^ (1 - δ_raw) := h_pow_le
      _ ≤ max 1 _ * (P : ℝ) ^ (1 - δ_raw) := le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  · push Not at hN_small
    let f : ℝ → ℝ := fun y => t * y ^ l
    have hsum_cast : ∑ x ∈ 𝒜          A_nat B_nat, e (t * (x : ℝ) ^ l) =
        ∑ n ∈ 𝒜          (A_nat : ℤ) (B_nat : ℤ), e (f (n : ℝ)) := by
      refine 𝕨                (fun x : ℕ => (x : ℤ)) 𝓒         ?_ ?_ ?_ ?_ ?_
      · intro x hx; simp only [𝒞             ] at hx ⊢; omega
      · intro n hn; simp only [𝒞             ] at hn ⊢; omega
      · intro x _; simp
      · intro n hn; simp only [𝒞             ] at hn; omega
      · intro x _; dsimp [f]; simp
    rw [hsum_cast]
    let cj : ℝ := ∏ i ∈ 𝒦            j, (l - (i : ℝ))
    have hcj_pos : 0 < cj := ĝ               fun i hi => by
      rw [𝒷               ] at hi
      have h1 : i + 1 ≤ k := by omega
      have h2 : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
      linarith
    have ht_pos : 0 < t := lt_of_lt_of_le (𝓂                    hP_pos _) ht_lo_j
    let lam : ℝ := t * cj * min ((A_nat : ℝ) ^ (l - (j : ℝ))) ((2 * (A_nat : ℝ)) ^ (l - (j : ℝ)))
    have hlam_pos : 0 < lam := by positivity
    have h_bd := hCj_bd (A_nat : ℤ) (B_nat : ℤ) (by exact_mod_cast hAB) lam hlam_pos f
      (by
        intro x hx
        have hAx : (A_nat : ℝ) ≤ x := by exact_mod_cast hx.1
        have hx_pos : 0 < x := lt_of_lt_of_le hA_pos hAx
        exact contDiffAt_const.mul (contDiffAt_rpow_const_pos hx_pos j))
      (by
        intro x hx
        have hAx : (A_nat : ℝ) ≤ x := by exact_mod_cast hx.1
        have hBx : x ≤ (B_nat : ℝ) := by exact_mod_cast hx.2
        have hx_pos : 0 < x := lt_of_lt_of_le hA_pos hAx
        have hx_le_2A : x ≤ 2 * (A_nat : ℝ) := by
          have : (B_nat : ℝ) ≤ 2 * (A_nat : ℝ) := by exact_mod_cast hB_le_2A
          linarith
        rw [iteratedDeriv_const_mul_rpow_pos t l j hx_pos]
        change lam ≤ t * cj * x ^ (l - (j : ℝ)) ∧ t * cj * x ^ (l - (j : ℝ)) ≤ ((2 ^ k : ℕ) : ℝ) * lam
        by_cases hlj : 0 ≤ l - (j : ℝ)
        · have hmin : min ((A_nat : ℝ) ^ (l - (j : ℝ))) ((2 * (A_nat : ℝ)) ^ (l - (j : ℝ))) =
              (A_nat : ℝ) ^ (l - (j : ℝ)) :=
            min_eq_left (𝒴                 hA_pos.le (by linarith) hlj)
          have h_hi : x ^ (l - (j : ℝ)) ≤ (2 * (A_nat : ℝ)) ^ (l - (j : ℝ)) :=
            𝒴                 hx_pos.le hx_le_2A hlj
          have h2lj : (2 * (A_nat : ℝ)) ^ (l - (j : ℝ)) = (2 : ℝ) ^ (l - (j : ℝ)) * (A_nat : ℝ) ^ (l - (j : ℝ)) :=
            𝓏             (by norm_num) hA_pos.le
          have h2lj_le : (2 : ℝ) ^ (l - (j : ℝ)) ≤ ((2 ^ k : ℕ) : ℝ) := by
            have hle : l - (j : ℝ) ≤ (k : ℝ) := by
              have : (0 : ℝ) ≤ (j : ℝ) := by positivity
              linarith
            calc (2 : ℝ) ^ (l - (j : ℝ)) ≤ (2 : ℝ) ^ (k : ℝ) :=
                  𝒩                                (by norm_num) hle
              _ = ((2 ^ k : ℕ) : ℝ) := by norm_cast
          constructor
          · dsimp [lam]; rw [hmin]; gcongr
          · dsimp [lam]; rw [hmin]
            calc t * cj * x ^ (l - (j : ℝ))
                ≤ t * cj * ((2 : ℝ) ^ (l - (j : ℝ)) * (A_nat : ℝ) ^ (l - (j : ℝ))) := by
                  gcongr; exact h_hi.trans_eq h2lj
              _ ≤ t * cj * (((2 ^ k : ℕ) : ℝ) * (A_nat : ℝ) ^ (l - (j : ℝ))) := by gcongr
              _ = ((2 ^ k : ℕ) : ℝ) * (t * cj * (A_nat : ℝ) ^ (l - (j : ℝ))) := by ring
        · push Not at hlj
          have hmin : min ((A_nat : ℝ) ^ (l - (j : ℝ))) ((2 * (A_nat : ℝ)) ^ (l - (j : ℝ))) =
              (2 * (A_nat : ℝ)) ^ (l - (j : ℝ)) :=
            min_eq_right (𝓁                           hA_pos (by linarith) hlj.le)
          have h_lo : (2 * (A_nat : ℝ)) ^ (l - (j : ℝ)) ≤ x ^ (l - (j : ℝ)) :=
            𝓁                           hx_pos hx_le_2A hlj.le
          have h_hi : x ^ (l - (j : ℝ)) ≤ (A_nat : ℝ) ^ (l - (j : ℝ)) :=
            𝓁                           hA_pos hAx hlj.le
          have h2lj : (A_nat : ℝ) ^ (l - (j : ℝ)) = (2 : ℝ) ^ ((j : ℝ) - l) * (2 * (A_nat : ℝ)) ^ (l - (j : ℝ)) := by
            rw [𝓏             (by norm_num) hA_pos.le, ← mul_assoc, ← 𝒵             (by norm_num : (0 : ℝ) < 2)]
            simp
          have h2lj_le : (2 : ℝ) ^ ((j : ℝ) - l) ≤ ((2 ^ k : ℕ) : ℝ) := by
            have hle : (j : ℝ) - l ≤ (k : ℝ) := by
              have hj_le_k : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
              have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
              linarith
            calc (2 : ℝ) ^ ((j : ℝ) - l) ≤ (2 : ℝ) ^ (k : ℝ) :=
                  𝒩                                (by norm_num) hle
              _ = ((2 ^ k : ℕ) : ℝ) := by norm_cast
          constructor
          · dsimp [lam]; rw [hmin]; gcongr
          · dsimp [lam]; rw [hmin]
            calc t * cj * x ^ (l - (j : ℝ))
                ≤ t * cj * ((2 : ℝ) ^ ((j : ℝ) - l) * (2 * (A_nat : ℝ)) ^ (l - (j : ℝ))) := by
                  gcongr; exact h_hi.trans_eq h2lj
              _ ≤ t * cj * (((2 ^ k : ℕ) : ℝ) * (2 * (A_nat : ℝ)) ^ (l - (j : ℝ))) := by gcongr
              _ = ((2 ^ k : ℕ) : ℝ) * (t * cj * (2 * (A_nat : ℝ)) ^ (l - (j : ℝ))) := by ring)
    -- Bounds on lam in terms of P
    have h_abs_lj : |l - (j : ℝ)| ≤ (k : ℝ) := by
      have hj_le_k : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
      have hk2_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      rw [abs_le]; constructor <;> linarith
    have h_min_bds := min_rpow_bounds hP2 hA_pos hA_le_P hA_ge_Peta hη_pos h_abs_lj
    have hlam_ub : lam ≤ cj * (2 : ℝ) ^ k * (P : ℝ) ^ (-γ / 2) := by
      calc lam = t * cj * min ((A_nat : ℝ) ^ (l - (j : ℝ))) ((2 * (A_nat : ℝ)) ^ (l - (j : ℝ))) := rfl
        _ ≤ (P : ℝ) ^ (-(l - (j : ℝ) + γ)) * cj * ((2 : ℝ) ^ k * (P : ℝ) ^ (l - (j : ℝ) + (k : ℝ) * η)) := by
            exact mul_le_mul (mul_le_mul ht_hi_j le_rfl (by positivity) (by positivity))
              h_min_bds.2 (by positivity) (by positivity)
        _ = cj * (2 : ℝ) ^ k * ((P : ℝ) ^ (-(l - (j : ℝ) + γ)) * (P : ℝ) ^ (l - (j : ℝ) + (k : ℝ) * η)) := by
            ring
        _ = cj * (2 : ℝ) ^ k * (P : ℝ) ^ (-γ + (k : ℝ) * η) := by
            rw [← 𝒵             hP_pos]; congr 2; ring
        _ ≤ cj * (2 : ℝ) ^ k * (P : ℝ) ^ (-γ / 2) :=
            mul_le_mul_of_nonneg_left
              (𝒩                                (by linarith [hP2] : (1 : ℝ) ≤ P) (by linarith))
              (by positivity)
    have hlam_lb : cj * (2 : ℝ) ^ (-(k : ℝ)) * (P : ℝ) ^ (-(7 / 4 : ℝ)) ≤ lam := by
      have h_pow_r : (P : ℝ) ^ (-(7 / 4 : ℝ)) ≤ (P : ℝ) ^ (-(3 / 2 : ℝ) - (k : ℝ) * η) :=
        𝒩                                (by linarith) (by linarith)
      have h_pow_split : (P : ℝ) ^ (-(3 / 2 : ℝ) - (k : ℝ) * η) =
          (P : ℝ) ^ (-(l - (j : ℝ) + 3 / 2)) * (P : ℝ) ^ (l - (j : ℝ) - (k : ℝ) * η) := by
        rw [← 𝒵             hP_pos]; congr 1; ring
      calc cj * (2 : ℝ) ^ (-(k : ℝ)) * (P : ℝ) ^ (-(7 / 4 : ℝ))
          ≤ cj * (2 : ℝ) ^ (-(k : ℝ)) * (P : ℝ) ^ (-(3 / 2 : ℝ) - (k : ℝ) * η) :=
            mul_le_mul_of_nonneg_left h_pow_r (by positivity)
        _ = (P : ℝ) ^ (-(l - (j : ℝ) + 3 / 2)) * cj *
              ((2 : ℝ) ^ (-(k : ℝ)) * (P : ℝ) ^ (l - (j : ℝ) - (k : ℝ) * η)) := by
            rw [h_pow_split]; ring
        _ ≤ t * cj * min ((A_nat : ℝ) ^ (l - (j : ℝ))) ((2 * (A_nat : ℝ)) ^ (l - (j : ℝ))) :=
            mul_le_mul (mul_le_mul ht_lo_j le_rfl (by positivity) ht_pos.le)
              h_min_bds.1 (by positivity) (by positivity)
    -- Bound the two terms from h_bd
    let Dj : ℝ := ((2 ^ j - 2 : ℕ) : ℝ)
    let Dk : ℝ := ((2 ^ k - 2 : ℕ) : ℝ)
    have hDj_ge2 : 2 ≤ Dj := by
      dsimp [Dj]
      have : 4 ≤ 2 ^ j := calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ j := 𝓓                    (by norm_num) hj2
      exact_mod_cast (by omega : 2 ≤ 2 ^ j - 2)
    have hDj_le_Dk : Dj ≤ Dk := by
      dsimp [Dj, Dk]
      exact_mod_cast Nat.sub_le_sub_right (𝓓                    (by norm_num) hjk) 2
    have hDk_pos : 0 < Dk := by linarith
    let N_blk : ℝ := (((B_nat : ℤ) - (A_nat : ℤ) + 1 : ℤ) : ℝ)
    have hN_blk_le_P : N_blk ≤ (P : ℝ) := by
      dsimp [N_blk]; exact_mod_cast (by omega : (B_nat : ℤ) - (A_nat : ℤ) + 1 ≤ (P : ℤ))
    have hN_blk_pos : 0 < N_blk := by
      dsimp [N_blk]; exact_mod_cast (by omega : (0 : ℤ) < (B_nat : ℤ) - (A_nat : ℤ) + 1)
    have h_term1 : N_blk * lam ^ (1 / Dj) ≤ (cj * (2 : ℝ) ^ k) ^ (1 / Dj) * (P : ℝ) ^ (1 - δ_raw) := by
      have h1 : lam ^ (1 / Dj) ≤ (cj * (2 : ℝ) ^ k * (P : ℝ) ^ (-γ / 2)) ^ (1 / Dj) :=
        𝒴                 hlam_pos.le hlam_ub (by positivity)
      have h2 : (cj * (2 : ℝ) ^ k * (P : ℝ) ^ (-γ / 2)) ^ (1 / Dj) =
          (cj * (2 : ℝ) ^ k) ^ (1 / Dj) * (P : ℝ) ^ ((-γ / 2) / Dj) := by
        rw [𝓏             (by positivity) (by positivity), ← 𝒱             hP_pos.le]
        congr 2; ring
      have h3 : (-γ / 2) / Dj ≤ -γ / (2 * Dk) := by
        rw [neg_div, neg_div, neg_div, neg_le_neg_iff, div_div]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have h4 : (P : ℝ) ^ ((-γ / 2) / Dj) ≤ (P : ℝ) ^ (-γ / (2 * Dk)) :=
        𝒩                                (by linarith) h3
      have h5 : N_blk * (P : ℝ) ^ (-γ / (2 * Dk)) ≤ (P : ℝ) ^ (1 - γ / (2 * Dk)) := by
        calc N_blk * (P : ℝ) ^ (-γ / (2 * Dk))
            ≤ (P : ℝ) * (P : ℝ) ^ (-γ / (2 * Dk)) := by gcongr
          _ = (P : ℝ) ^ (1 - γ / (2 * Dk)) := by
              conv_lhs => congr; rw [← 𝓀             (P : ℝ)]
              rw [← 𝒵             hP_pos]; congr 1; ring
      have h6 : (P : ℝ) ^ (1 - γ / (2 * Dk)) ≤ (P : ℝ) ^ (1 - δ_raw) :=
        𝒩                                (by linarith) (by linarith)
      calc N_blk * lam ^ (1 / Dj)
          ≤ N_blk * ((cj * (2 : ℝ) ^ k) ^ (1 / Dj) * (P : ℝ) ^ (-γ / (2 * Dk))) := by
            gcongr; exact h1.trans (h2.symm ▸ by gcongr)
        _ = (cj * (2 : ℝ) ^ k) ^ (1 / Dj) * (N_blk * (P : ℝ) ^ (-γ / (2 * Dk))) := by ring
        _ ≤ (cj * (2 : ℝ) ^ k) ^ (1 / Dj) * (P : ℝ) ^ (1 - δ_raw) :=
            mul_le_mul_of_nonneg_left (h5.trans h6) (by positivity)
    have h_term2 : N_blk ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / Dj) ≤
        (cj * (2 : ℝ) ^ (-(k : ℝ))) ^ (-1 / Dj) * (P : ℝ) ^ (1 - δ_raw) := by
      have h1 : lam ^ (-1 / Dj) ≤ (cj * (2 : ℝ) ^ (-(k : ℝ)) * (P : ℝ) ^ (-(7 / 4 : ℝ))) ^ (-1 / Dj) :=
        𝓁                           (by positivity) hlam_lb (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
      have h2 : (cj * (2 : ℝ) ^ (-(k : ℝ)) * (P : ℝ) ^ (-(7 / 4 : ℝ))) ^ (-1 / Dj) =
          (cj * (2 : ℝ) ^ (-(k : ℝ))) ^ (-1 / Dj) * (P : ℝ) ^ ((7 / 4 : ℝ) / Dj) := by
        rw [𝓏             (by positivity) (by positivity), ← 𝒱             hP_pos.le]
        congr 2; ring
      have h2jm2_pos : (0 : ℝ) < ((2 ^ (j - 2) : ℕ) : ℝ) := by positivity
      have hexp_nn : 0 ≤ 1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ) := by
        have : (1 : ℝ) ≤ ((2 ^ (j - 2) : ℕ) : ℝ) := by exact_mod_cast 𝓎              (j - 2) 2 (by norm_num)
        have : 1 / ((2 ^ (j - 2) : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ this (by positivity)
        linarith
      have hN_pow : N_blk ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) ≤
          (P : ℝ) ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) :=
        𝒴                 hN_blk_pos.le hN_blk_le_P hexp_nn
      have h_exp_bound : 1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ) + (7 / 4 : ℝ) / Dj ≤ 1 - δ_raw := by
        have h_key : 7 / (4 * Dj) ≤ (7 / 8 : ℝ) * (1 / ((2 ^ (j - 2) : ℕ) : ℝ)) := by
          have h_rel : 2 * ((2 ^ (j - 2) : ℕ) : ℝ) ≤ Dj := by
            have hnat : 2 * 2 ^ (j - 2) ≤ 2 ^ j - 2 := by
              have h4 : 2 ^ j = 4 * 2 ^ (j - 2) := by
                conv_lhs => rw [show j = (j - 2) + 2 by omega, pow_add]
                ring
              have h1 : 1 ≤ 2 ^ (j - 2) := 𝓎              (j - 2) 2 (by norm_num)
              omega
            calc 2 * ((2 ^ (j - 2) : ℕ) : ℝ)
                = ((2 * 2 ^ (j - 2) : ℕ) : ℝ) := by push_cast; rfl
              _ ≤ Dj := by dsimp [Dj]; exact_mod_cast hnat
          rw [div_le_iff₀ (by positivity)]
          have hmul : (7 / 8 : ℝ) * (1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * (4 * Dj) =
              (7 / 2 : ℝ) * (Dj / ((2 ^ (j - 2) : ℕ) : ℝ)) := by ring
          rw [hmul]
          have h2_le : 2 ≤ Dj / ((2 ^ (j - 2) : ℕ) : ℝ) := by
            rw [le_div_iff₀ h2jm2_pos]; linarith
          linarith
        have h_k_le : 1 / (8 * ((2 ^ (k - 2) : ℕ) : ℝ)) ≤ 1 / (8 * ((2 ^ (j - 2) : ℕ) : ℝ)) := by
          apply one_div_le_one_div_of_le (by positivity)
          have : 2 ^ (j - 2) ≤ 2 ^ (k - 2) := 𝓓                    (by norm_num) (by omega)
          have : ((2 ^ (j - 2) : ℕ) : ℝ) ≤ ((2 ^ (k - 2) : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        have : (7 / 4 : ℝ) / Dj = 7 / (4 * Dj) := by ring
        have h18 : 1 / (8 * ((2 ^ (j - 2) : ℕ) : ℝ)) = (1 / 8 : ℝ) * (1 / ((2 ^ (j - 2) : ℕ) : ℝ)) := by ring
        linarith
      have hP_comb : (P : ℝ) ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * (P : ℝ) ^ ((7 / 4 : ℝ) / Dj) ≤
          (P : ℝ) ^ (1 - δ_raw) := by
        rw [← 𝒵             hP_pos]
        exact 𝒩                                (by linarith) h_exp_bound
      calc N_blk ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / Dj)
          ≤ (P : ℝ) ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) *
              ((cj * (2 : ℝ) ^ (-(k : ℝ))) ^ (-1 / Dj) * (P : ℝ) ^ ((7 / 4 : ℝ) / Dj)) := by
            gcongr; exact h1.trans_eq h2
        _ = (cj * (2 : ℝ) ^ (-(k : ℝ))) ^ (-1 / Dj) *
              ((P : ℝ) ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * (P : ℝ) ^ ((7 / 4 : ℝ) / Dj)) := by ring
        _ ≤ (cj * (2 : ℝ) ^ (-(k : ℝ))) ^ (-1 / Dj) * (P : ℝ) ^ (1 - δ_raw) := by gcongr
    calc ‖∑ n ∈ 𝒜          (A_nat : ℤ) (B_nat : ℤ), e (f (n : ℝ))‖
        ≤ Cj * (N_blk * lam ^ (1 / Dj) + N_blk ^ (1 - 1 / ((2 ^ (j - 2) : ℕ) : ℝ)) * lam ^ (-1 / Dj)) := h_bd
      _ ≤ Cj * ((cj * (2 : ℝ) ^ k) ^ (1 / Dj) * (P : ℝ) ^ (1 - δ_raw) +
            (cj * (2 : ℝ) ^ (-(k : ℝ))) ^ (-1 / Dj) * (P : ℝ) ^ (1 - δ_raw)) := by gcongr
      _ = Cj * ((cj * (2 : ℝ) ^ k) ^ (1 / Dj) + (cj * (2 : ℝ) ^ (-(k : ℝ))) ^ (-1 / Dj)) *
            (P : ℝ) ^ (1 - δ_raw) := by ring
      _ ≤ max 1 (Cj * ((cj * (2 : ℝ) ^ k) ^ (1 / Dj) + (cj * (2 : ℝ) ^ (-(k : ℝ))) ^ (-1 / Dj))) *
            (P : ℝ) ^ (1 - δ_raw) := by
          gcongr; exact le_max_right _ _

noncomputable def blockConst (l : ℝ) (k j : ℕ) : ℝ :=
  if hj : 2 ≤ j then
    let Cj := (vdC_deriv_test j hj ((2 ^ k : ℕ) : ℝ) (by
      exact_mod_cast 𝓎              k 2 (by norm_num))).choose
    let cj := ∏ i ∈ 𝒦            j, (l - (i : ℝ))
    let Dj := ((2 ^ j - 2 : ℕ) : ℝ)
    max 1 (Cj * ((cj * (2 : ℝ) ^ k) ^ (1 / Dj) + (cj * (2 : ℝ) ^ (-(k : ℝ))) ^ (-1 / Dj)))
  else 0

lemma blockConst_nonneg (l : ℝ) (k j : ℕ) : 0 ≤ blockConst l k j := by
  unfold blockConst
  split_ifs
  · exact le_trans zero_le_one (le_max_left _ _)
  · exact le_rfl

lemma nonint_large_t_bound {l : ℝ} (hl : 1 < l) (hnot_int : ∀ k : ℕ, l ≠ (k : ℝ)) :
    ∃ (δ0 C0 : ℝ) (P0 : ℕ), 0 < δ0 ∧ 0 < C0 ∧ 2 ≤ P0 ∧
      ∀ P : ℕ, P0 ≤ P → ∀ t : ℝ,
        (1 / (4 * l)) * (P : ℝ) ^ (-(l - 1)) ≤ t → t ≤ 1 / 2 →
          ‖expSum l P t‖ ≤ C0 * (P : ℝ) ^ (1 - δ0) := by
  let k : ℕ := 𝒿         l + 1
  have hk2 : 2 ≤ k := by
    have : 1 ≤ 𝒿         l := 𝕆.mpr             hl.le
    omega
  have hl_lo : (k : ℝ) - 1 < l := by
    have h1 : (𝒿         l : ℝ) ≤ l := 𝓙            (by linarith)
    have hne : l ≠ (𝒿         l : ℝ) := hnot_int (𝒿         l)
    have hlt : (𝒿         l : ℝ) < l := lt_of_le_of_ne h1 hne.symm
    have : (k : ℝ) - 1 = (𝒿         l : ℝ) := by dsimp [k]; push_cast; ring
    linarith
  have hl_hi : l < (k : ℝ) := by
    have := 𝓔                    l
    dsimp [k]; push_cast at *; linarith
  let γ : ℝ := min (1 / 4) (((k : ℝ) - l) / 2)
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by linarith)
  have hγ_le_quarter : γ ≤ 1 / 4 := min_le_left _ _
  have hγ_le_k : γ ≤ ((k : ℝ) - l) / 2 := min_le_right _ _
  let η : ℝ := γ / (4 * (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hη_pos : 0 < η := by positivity
  have hkη : (k : ℝ) * η = γ / 4 := by dsimp [η]; field_simp [hk_pos.ne']
  have hη_lt1 : η < 1 := by
    dsimp [η]
    rw [div_lt_one (by positivity)]
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  let Dk : ℝ := ((2 ^ k - 2 : ℕ) : ℝ)
  have h2k_ge4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := 𝓓                    (by norm_num) hk2
  have hDk_pos : 0 < Dk := by dsimp [Dk]; exact_mod_cast (by omega : 0 < 2 ^ k - 2)
  let δ_raw : ℝ := min η (min (γ / (2 * Dk)) (1 / (8 * ((2 ^ (k - 2) : ℕ) : ℝ))))
  have hδ_raw_pos : 0 < δ_raw := by positivity
  let δ0 : ℝ := δ_raw / 2
  have hδ0_pos : 0 < δ0 := by positivity
  let C_block : ℝ := 1 + ∑ j ∈ 𝒜          2 k, blockConst l k j
  have hC_block_ge1 : 1 ≤ C_block := by
    have hnn : 0 ≤ ∑ j ∈ 𝒜          2 k, blockConst l k j :=
      𝓮                 fun j _ => blockConst_nonneg l k j
    dsimp [C_block]; linarith
  let C0 : ℝ := C_block * (1 / (𝓐        2 * δ0) + 2)
  have hC0_pos : 0 < C0 := by
    have : 0 < 𝓐        2 := 𝔪            (by norm_num)
    positivity
  let P0_real : ℝ := max 2 (max ((4 * l) ^ 2) ((2 : ℝ) ^ (1 / (1 - η))))
  obtain ⟨P0, hP0⟩ := exists_nat_gt P0_real
  have hP0_ge2 : 2 ≤ P0 := by
    have : (2 : ℝ) < P0 := lt_of_le_of_lt (le_max_left _ _) hP0
    exact_mod_cast this.le
  refine ⟨δ0, C0, P0, hδ0_pos, hC0_pos, hP0_ge2, ?_⟩
  intro P hP t ht_lo ht_hi
  have hP_gt : P0_real < (P : ℝ) := lt_of_lt_of_le hP0 (by exact_mod_cast hP)
  have hP_ge2 : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (hP0_ge2.trans hP)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by linarith
  have h_logP_pos : 0 < 𝓐        (P : ℝ) := 𝔪            (by linarith)
  have ht_ge_Pl : (P : ℝ) ^ (-(l - 1 / 2)) ≤ t := by
    have h4l_le : 4 * l ≤ (P : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (4 * l) ^ 2 < (P : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hP_gt
      have h2 := 𝕭                 (by positivity) h1
      rw [𝖅            (by positivity), 𝔫                ] at h2
      exact h2.le
    have h1 : (P : ℝ) ^ (-(l - 1 / 2)) = (P : ℝ) ^ (-1 / 2 : ℝ) * (P : ℝ) ^ (-(l - 1)) := by
      rw [← 𝒵             hP_pos]; congr 1; ring
    have h2 : (P : ℝ) ^ (-1 / 2 : ℝ) ≤ 1 / (4 * l) := by
      rw [neg_div, 𝓋             hP_pos.le, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) h4l_le
    calc (P : ℝ) ^ (-(l - 1 / 2)) = (P : ℝ) ^ (-1 / 2 : ℝ) * (P : ℝ) ^ (-(l - 1)) := h1
      _ ≤ (1 / (4 * l)) * (P : ℝ) ^ (-(l - 1)) := by gcongr
      _ ≤ t := ht_lo
  have ht_pos : 0 < t := lt_of_lt_of_le (𝓂                    hP_pos _) ht_ge_Pl
  let θ : ℝ := -𝓐        t / 𝓐        (P : ℝ)
  have hθ0 : 0 ≤ θ := by
    dsimp [θ]
    exact div_nonneg (neg_nonneg.mpr (ņ               ht_pos.le (by linarith))) h_logP_pos.le
  have hθ_hi : θ ≤ l - 1 / 2 := by
    dsimp [θ]
    rw [div_le_iff₀ h_logP_pos, neg_le]
    have h1 : 𝓐        ((P : ℝ) ^ (-(l - 1 / 2))) ≤ 𝓐        t := 𝕺               (by positivity) ht_ge_Pl
    rw [𝔥             hP_pos] at h1
    linarith
  obtain ⟨j, hj_mem, hθ_lo_j, hθ_hi_j⟩ := choose_vdC_order hk2 hl_hi hγ_le_quarter hγ_le_k hθ0 hθ_hi
  have hj2 : 2 ≤ j := (𝒞.mp              hj_mem).1
  have hjk : j ≤ k := (𝒞.mp              hj_mem).2
  have ht_lo_j : (P : ℝ) ^ (-(l - (j : ℝ) + 3 / 2)) ≤ t := by
    have h1 : -(l - (j : ℝ) + 3 / 2) * 𝓐        (P : ℝ) ≤ 𝓐        t := by
      have : θ ≤ l - (j : ℝ) + 3 / 2 := hθ_hi_j
      dsimp [θ] at this; rw [div_le_iff₀ h_logP_pos] at this; linarith
    have h2 : 𝓐        ((P : ℝ) ^ (-(l - (j : ℝ) + 3 / 2))) ≤ 𝓐        t := by
      rwa [𝔥             hP_pos]
    exact (𝕟                   (𝓂                    hP_pos _) ht_pos).mp h2
  have ht_hi_j : t ≤ (P : ℝ) ^ (-(l - (j : ℝ) + γ)) := by
    have h1 : 𝓐        t ≤ -(l - (j : ℝ) + γ) * 𝓐        (P : ℝ) := by
      have : l - (j : ℝ) + γ ≤ θ := hθ_lo_j
      dsimp [θ] at this; rw [le_div_iff₀ h_logP_pos] at this; linarith
    have h2 : 𝓐        t ≤ 𝓐        ((P : ℝ) ^ (-(l - (j : ℝ) + γ))) := by
      rwa [𝔥             hP_pos]
    exact (𝕟                   ht_pos (𝓂                    hP_pos _)).mp h2
  let M0 : ℕ := 𝖕        ((P : ℝ) ^ (1 - η))
  have h_P1eta_ge2 : 2 ≤ (P : ℝ) ^ (1 - η) := by
    have h1 : (2 : ℝ) ^ (1 / (1 - η)) < (P : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hP_gt
    have h2 := 𝒴                 (by positivity) h1.le (by linarith : 0 ≤ 1 - η)
    rw [← 𝒱             (by norm_num), one_div_mul_cancel (by linarith : 1 - η ≠ 0), 𝓀            ] at h2
    exact h2
  have hM0_ge2 : 2 ≤ M0 := by exact_mod_cast h_P1eta_ge2.trans (𝕝           _)
  have hM0_ge1 : 1 ≤ M0 := by omega
  have hM0_le_P : M0 ≤ P := by
    have h_le : (P : ℝ) ^ (1 - η) ≤ (P : ℝ) := by
      calc (P : ℝ) ^ (1 - η) ≤ (P : ℝ) ^ (1 : ℝ) :=
            𝒩                                (by linarith) (by linarith)
        _ = (P : ℝ) := 𝓀             _
    exact Nat.ceil_le.mpr h_le
  have hM0_ge_rpow : (P : ℝ) ^ (1 - η) ≤ (M0 : ℝ) := 𝕝           _
  have hblockConst_le : blockConst l k j ≤ C_block := by
    have h1 := 𝓺                    (f := blockConst l k) (fun j' _ => blockConst_nonneg l k j') hj_mem
    dsimp [C_block]; linarith
  have h_block_bound : ∀ m ∈ 𝒦            (Nat.log 2 P + 1),
      ‖∑ x ∈ 𝒜          (max M0 (2 ^ m)) (min P (2 ^ (m + 1) - 1)), e (t * (x : ℝ) ^ l)‖ ≤
        C_block * (P : ℝ) ^ (1 - δ_raw) := by
    intro m _
    let A_nat := max M0 (2 ^ m)
    let B_nat := min P (2 ^ (m + 1) - 1)
    by_cases hAB_empty : B_nat < A_nat
    · have hempty : 𝒜          A_nat B_nat = ∅ := by rw [𝔒                      ]; omega
      rw [hempty, 𝓱               , norm_zero]
      have : 0 ≤ C_block := by linarith
      positivity
    · push Not at hAB_empty
      have hB_le_2A : B_nat ≤ 2 * A_nat := by
        have h1 : B_nat ≤ 2 ^ (m + 1) - 1 := min_le_right _ _
        have h2 : 2 ^ m ≤ A_nat := le_max_right _ _
        rw [pow_succ'] at h1
        omega
      have hA_ge_Peta : (P : ℝ) ^ (1 - η) ≤ (A_nat : ℝ) :=
        hM0_ge_rpow.trans (by exact_mod_cast le_max_left M0 (2 ^ m))
      have h2k_ge1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast 𝓎              k 2 (by norm_num)
      have hCj_spec := (vdC_deriv_test j hj2 ((2 ^ k : ℕ) : ℝ) h2k_ge1).choose_spec
      have hblk := nonint_block_bound hl_lo hl_hi hj2 hjk hk2 hP_ge2 hAB_empty (min_le_left _ _) hB_le_2A
        hγ_pos hγ_le_quarter hη_pos hkη (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans (min_le_right _ _)) hA_ge_Peta ht_lo_j ht_hi_j
        hCj_spec.1 hCj_spec.2
      have hbc_eq : max 1 ((vdC_deriv_test j hj2 ((2 ^ k : ℕ) : ℝ) h2k_ge1).choose *
          (((∏ i ∈ 𝒦            j, (l - (i : ℝ))) * (2 : ℝ) ^ k) ^ (1 / ((2 ^ j - 2 : ℕ) : ℝ)) +
           ((∏ i ∈ 𝒦            j, (l - (i : ℝ))) * (2 : ℝ) ^ (-(k : ℝ))) ^ (-1 / ((2 ^ j - 2 : ℕ) : ℝ)))) =
          blockConst l k j := by
        unfold blockConst; rw [dif_pos hj2]
      rw [hbc_eq] at hblk
      calc ‖∑ x ∈ 𝒜          A_nat B_nat, e (t * (x : ℝ) ^ l)‖
          ≤ blockConst l k j * (P : ℝ) ^ (1 - δ_raw) := hblk
        _ ≤ C_block * (P : ℝ) ^ (1 - δ_raw) := by gcongr
  have hhead_le : ‖∑ x ∈ 𝒜          1 (M0 - 1), e (t * (x : ℝ) ^ l)‖ ≤ C_block * (P : ℝ) ^ (1 - δ_raw) := by
    have htri : ‖∑ x ∈ 𝒜          1 (M0 - 1), e (t * (x : ℝ) ^ l)‖ ≤ ((M0 - 1 : ℕ) : ℝ) := by
      calc ‖∑ x ∈ 𝒜          1 (M0 - 1), e (t * (x : ℝ) ^ l)‖
          ≤ ∑ _x ∈ 𝒜          1 (M0 - 1), ‖e (t * (_x : ℝ) ^ l)‖ := norm_sum_le _ _
        _ = ((𝒜          1 (M0 - 1)).card : ℝ) := by simp [norm_e]
        _ = ((M0 - 1 : ℕ) : ℝ) := by simp
    have hM0_sub_le : ((M0 - 1 : ℕ) : ℝ) ≤ (P : ℝ) ^ (1 - η) := by
      have h1 : (M0 : ℝ) < (P : ℝ) ^ (1 - η) + 1 := 𝕧                   (by positivity)
      have h2 : ((M0 - 1 : ℕ) : ℝ) = (M0 : ℝ) - 1 := by simpa using 𝔯            (R := ℝ) hM0_ge1
      linarith
    have h_pow_le : (P : ℝ) ^ (1 - η) ≤ (P : ℝ) ^ (1 - δ_raw) :=
      𝒩                                (by linarith) (by linarith [min_le_left η (min (γ / (2 * Dk)) (1 / (8 * ((2 ^ (k - 2) : ℕ) : ℝ))))])
    calc ‖∑ x ∈ 𝒜          1 (M0 - 1), e (t * (x : ℝ) ^ l)‖
        ≤ ((M0 - 1 : ℕ) : ℝ) := htri
      _ ≤ (P : ℝ) ^ (1 - η) := hM0_sub_le
      _ ≤ (P : ℝ) ^ (1 - δ_raw) := h_pow_le
      _ ≤ C_block * (P : ℝ) ^ (1 - δ_raw) := le_mul_of_one_le_left (by positivity) hC_block_ge1
  have hlog_bound : ((Nat.log 2 P + 2 : ℕ) : ℝ) ≤ (1 / (𝓐        2 * δ0) + 2) * (P : ℝ) ^ δ0 := by
    have h_log_nat : (2 : ℝ) ^ (Nat.log 2 P : ℝ) ≤ (P : ℝ) := by
      have : 2 ^ Nat.log 2 P ≤ P := 𝔅                   2 (by omega)
      exact_mod_cast this
    have h_log_le : (Nat.log 2 P : ℝ) ≤ 𝓐        (P : ℝ) / 𝓐        2 := by
      have hlog2 : 0 < 𝓐        2 := 𝔪            (by norm_num)
      rw [le_div_iff₀ hlog2]
      have := 𝕺               (by positivity) h_log_nat
      rwa [𝔥             (by norm_num)] at this
    have h_rpow_log : 𝓐        (P : ℝ) ≤ (P : ℝ) ^ δ0 / δ0 := Ň                    hP_pos.le hδ0_pos
    have h_Pδ_ge1 : (1 : ℝ) ≤ (P : ℝ) ^ δ0 := 𝓫                (by linarith) hδ0_pos.le
    have hlog2 : 0 < 𝓐        2 := 𝔪            (by norm_num)
    push_cast
    calc (Nat.log 2 P : ℝ) + 2
        ≤ 𝓐        (P : ℝ) / 𝓐        2 + 2 := by linarith
      _ ≤ ((P : ℝ) ^ δ0 / δ0) / 𝓐        2 + 2 * (P : ℝ) ^ δ0 := by
          gcongr; exact le_mul_of_one_le_right (by norm_num) h_Pδ_ge1
      _ = (1 / (𝓐        2 * δ0) + 2) * (P : ℝ) ^ δ0 := by ring
  calc ‖expSum l P t‖
      = ‖(∑ x ∈ 𝒜          1 (M0 - 1), e (t * (x : ℝ) ^ l)) +
          ∑ m ∈ 𝒦            (Nat.log 2 P + 1),
            ∑ x ∈ 𝒜          (max M0 (2 ^ m)) (min P (2 ^ (m + 1) - 1)), e (t * (x : ℝ) ^ l)‖ := by
        unfold expSum; rw [dyadic_split hM0_ge1 hM0_le_P]
    _ ≤ ‖∑ x ∈ 𝒜          1 (M0 - 1), e (t * (x : ℝ) ^ l)‖ +
          ∑ m ∈ 𝒦            (Nat.log 2 P + 1),
            ‖∑ x ∈ 𝒜          (max M0 (2 ^ m)) (min P (2 ^ (m + 1) - 1)), e (t * (x : ℝ) ^ l)‖ := by
        calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
          _ ≤ _ + ∑ m ∈ 𝒦            (Nat.log 2 P + 1), ‖_‖ := by gcongr; exact norm_sum_le _ _
    _ ≤ C_block * (P : ℝ) ^ (1 - δ_raw) +
          ∑ _m ∈ 𝒦            (Nat.log 2 P + 1), (C_block * (P : ℝ) ^ (1 - δ_raw)) := by
        gcongr with m hm
        exact h_block_bound m hm
    _ = ((Nat.log 2 P + 2 : ℕ) : ℝ) * (C_block * (P : ℝ) ^ (1 - δ_raw)) := by
        rw [𝒻               , 𝔍                , nsmul_eq_mul]
        push_cast; ring
    _ ≤ ((1 / (𝓐        2 * δ0) + 2) * (P : ℝ) ^ δ0) * (C_block * (P : ℝ) ^ (1 - δ_raw)) := by
        gcongr
    _ = C0 * ((P : ℝ) ^ δ0 * (P : ℝ) ^ (1 - δ_raw)) := by dsimp [C0]; ring
    _ = C0 * (P : ℝ) ^ (1 - δ0) := by
        rw [← 𝒵             hP_pos]
        congr 2; dsimp [δ0]; ring

lemma nonint_meanValue {l : ℝ} (hl : 1 < l) (hnot_int : ∀ k : ℕ, l ≠ (k : ℝ)) :
    ∃ (h : ℕ) (C : ℝ) (P0 : ℕ), 1 ≤ h ∧ 0 < C ∧
      ∀ P : ℕ, P0 ≤ P →
        ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) ≤ C * (P : ℝ) ^ (2 * h - l) := by
  obtain ⟨δ0, C0, P0_lg, hδ0_pos, hC0_pos, hP0_lg, h_large⟩ := nonint_large_t_bound hl hnot_int
  obtain ⟨h_raw, hh_raw⟩ := exists_nat_gt (max (l / 2) (l / (2 * δ0)))
  let h : ℕ := max h_raw 1
  have hh1 : 1 ≤ h := le_max_right _ _
  have hh_gt : l / 2 < (h : ℝ) := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hh_raw (by exact_mod_cast le_max_left h_raw 1))
  have hh_δ0 : l / (2 * δ0) < (h : ℝ) := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hh_raw (by exact_mod_cast le_max_left h_raw 1))
  have h2h_gt_l : l < 2 * (h : ℝ) := by linarith
  have h2hδ_ge_l : l ≤ 2 * (h : ℝ) * δ0 := by
    have := (div_lt_iff₀ (by positivity : 0 < 2 * δ0)).mp hh_δ0
    linarith
  let C1 : ℝ := (1 + 3 / l) ^ (2 * h) / (2 * (h : ℝ) / l - 1)
  have hC1_pos : 0 < C1 := by
    have : 1 < 2 * (h : ℝ) / l := (one_lt_div (by linarith)).mpr h2h_gt_l
    positivity
  let C_tot : ℝ := 2 * (1 + C1 + C0 ^ (2 * h))
  have hC_tot_pos : 0 < C_tot := by positivity
  -- Ensure P0 ≥ max P0_lg 2 and t1 ≤ t2 ≤ 1/2
  obtain ⟨P0_extra, hP0_extra⟩ := exists_nat_gt (max (4 * l) 2)
  let P0 : ℕ := max P0_lg P0_extra
  refine ⟨h, C_tot, P0, hh1, hC_tot_pos, ?_⟩
  intro P hP
  have hP_lg : P0_lg ≤ P := (le_max_left _ _).trans hP
  have hP_ge2 : 2 ≤ P := by
    have : (2 : ℝ) < P0_extra := lt_of_le_of_lt (le_max_right _ _) hP0_extra
    have : (2 : ℝ) < (P : ℝ) := lt_of_lt_of_le this (by exact_mod_cast (le_max_right P0_lg P0_extra).trans hP)
    exact_mod_cast this.le
  have hP_gt_4l : 4 * l < (P : ℝ) := by
    have : 4 * l < P0_extra := lt_of_le_of_lt (le_max_left _ _) hP0_extra
    exact lt_of_lt_of_le this (by exact_mod_cast (le_max_right P0_lg P0_extra).trans hP)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  let t1 : ℝ := (P : ℝ) ^ (-l)
  let t2 : ℝ := (1 / (4 * l)) * (P : ℝ) ^ (-(l - 1))
  have ht1_pos : 0 < t1 := 𝓂                    hP_pos _
  have ht1_le_t2 : t1 ≤ t2 := by
    dsimp [t1, t2]
    have h1 : (P : ℝ) ^ (-l) = (P : ℝ) ^ (-1 : ℝ) * (P : ℝ) ^ (-(l - 1)) := by
      rw [← 𝒵             hP_pos]; congr 1; ring
    have h2 : (P : ℝ) ^ (-1 : ℝ) ≤ 1 / (4 * l) := by
      rw [𝔏                , ← one_div]
      exact one_div_le_one_div_of_le (by linarith) hP_gt_4l.le
    rw [h1]; gcongr
  have ht2_le_half : t2 ≤ 1 / 2 := by
    dsimp [t2]
    have h1 : (P : ℝ) ^ (-(l - 1)) ≤ 1 := by
      rw [𝓋             hP_pos.le]
      exact inv_le_one_of_one_le₀ (𝓫                (by exact_mod_cast (by omega : 1 ≤ P)) (by linarith))
    have h2 : 1 / (4 * l) ≤ 1 / 2 := by
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    calc (1 / (4 * l)) * (P : ℝ) ^ (-(l - 1)) ≤ (1 / (4 * l)) * 1 := by gcongr
      _ = 1 / (4 * l) := mul_one _
      _ ≤ 1 / 2 := h2
  have hcont : Continuous (fun ξ : ℝ => ‖expSum l P ξ‖ ^ (2 * h)) :=
    (expSum_continuous l P).norm.pow (2 * h)
  -- Split [-1/2, 1/2] into [-1/2, 0] + [0, 1/2], both equal
  have hsymm : ∫ ξ in (-1 / 2 : ℝ)..(0 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) =
      ∫ ξ in (0 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) := by
    have := intervalIntegral.integral_comp_neg (fun ξ => ‖expSum l P ξ‖ ^ (2 * h)) (a := (0 : ℝ)) (b := 1 / 2)
    simp only [neg_zero] at this
    have heq : (fun ξ : ℝ => ‖expSum l P (-ξ)‖ ^ (2 * h)) = (fun ξ : ℝ => ‖expSum l P ξ‖ ^ (2 * h)) := by
      ext ξ; rw [norm_expSum_neg]
    rw [heq] at this
    simpa [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring] using this.symm
  have hsplit_sym : ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) =
      2 * ∫ ξ in (0 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) := by
    have hadj := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := 𝒥                   ) (-1 / 2) 0)
      (hcont.intervalIntegrable (μ := 𝒥                   ) 0 (1 / 2))).symm
    linarith [hsymm, hadj]
  -- Split [0, 1/2] at t1 and t2
  have hsplit1 : ∫ ξ in (0 : ℝ)..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) =
      (∫ ξ in (0 : ℝ)..t1, ‖expSum l P ξ‖ ^ (2 * h)) +
      (∫ ξ in t1..t2, ‖expSum l P ξ‖ ^ (2 * h)) +
      (∫ ξ in t2..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h)) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := 𝒥                   ) 0 t1)
      (hcont.intervalIntegrable (μ := 𝒥                   ) t1 t2)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      ((hcont.intervalIntegrable (μ := 𝒥                   ) 0 t1).trans
        (hcont.intervalIntegrable (μ := 𝒥                   ) t1 t2))
      (hcont.intervalIntegrable (μ := 𝒥                   ) t2 (1 / 2))
    linarith
  have hint_0_t1 : ∫ ξ in (0 : ℝ)..t1, ‖expSum l P ξ‖ ^ (2 * h) ≤ (P : ℝ) ^ (2 * h - l) := by
    have hpt : ∀ ξ ∈ Set.Icc (0 : ℝ) t1, ‖expSum l P ξ‖ ^ (2 * h) ≤ (P : ℝ) ^ (2 * h) := by
      intro ξ _
      have h1 : ‖expSum l P ξ‖ ≤ (P : ℝ) := by
        calc ‖expSum l P ξ‖ ≤ ∑ _x ∈ 𝒜          1 P, ‖e (ξ * (_x : ℝ) ^ l)‖ := norm_sum_le _ _
          _ = (P : ℝ) := by simp [norm_e]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 (2 * h)
    have hub := intervalIntegral.integral_mono_on ht1_pos.le (hcont.intervalIntegrable 0 t1)
      (continuous_const.intervalIntegrable (μ := 𝒥                   ) 0 t1) hpt
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hub
    calc ∫ ξ in (0 : ℝ)..t1, ‖expSum l P ξ‖ ^ (2 * h)
        ≤ t1 * (P : ℝ) ^ (2 * h) := hub
      _ = (P : ℝ) ^ (-l) * (P : ℝ) ^ ((2 * h : ℕ) : ℝ) := by
          dsimp [t1]; rw [𝒰                ]
      _ = (P : ℝ) ^ (2 * h - l) := by
          rw [← 𝒵             hP_pos]; congr 1; push_cast; ring
  have hint_t1_t2 : ∫ ξ in t1..t2, ‖expSum l P ξ‖ ^ (2 * h) ≤ C1 * (P : ℝ) ^ (2 * h - l) := by
    let K : ℝ := (1 + 3 / l) ^ (2 * h)
    let q : ℝ := (2 * (h : ℝ)) / l
    have hq_gt1 : 1 < q := (one_lt_div (by linarith)).mpr h2h_gt_l
    have hpt : ∀ ξ ∈ Set.Icc t1 t2, ‖expSum l P ξ‖ ^ (2 * h) ≤ K * ξ ^ (-q) := by
      intro ξ hξ
      have hξ_pos : 0 < ξ := lt_of_lt_of_le ht1_pos hξ.1
      have hmed := nonint_medium_t_bound hl (by omega) hξ.1 hξ.2
      have hpow := pow_le_pow_left₀ (norm_nonneg _) hmed (2 * h)
      have hrhs : ((1 + 3 / l) * ξ ^ (-1 / l)) ^ (2 * h) = K * ξ ^ (-q) := by
        rw [mul_pow, ← 𝒰                 (ξ ^ _), ← 𝒱             hξ_pos.le]
        dsimp [K, q]; congr 2; push_cast; ring
      exact hpow.trans_eq hrhs
    have hcont_rhs : ContinuousOn (fun ξ : ℝ => K * ξ ^ (-q)) (Set.Icc t1 t2) := fun ξ hξ =>
      ((𝒹                            ξ (-q) (Or.inl (lt_of_lt_of_le ht1_pos hξ.1).ne')).const_mul K).continuousWithinAt
    have hint_rhs := intervalIntegral.integral_mono_on ht1_le_t2
      (hcont.intervalIntegrable (μ := 𝒥                   ) t1 t2)
      (hcont_rhs.intervalIntegrable_of_Icc ht1_le_t2) hpt
    have hderiv_rhs : ∀ ξ ∈ 𝔮        t1 t2,
        HasDerivAt (fun x : ℝ => K * (x ^ (1 - q) / (1 - q))) (K * ξ ^ (-q)) ξ := by
      intro ξ hξ
      rw [𝔉              ht1_le_t2] at hξ
      have hξ_ne : ξ ≠ 0 := (lt_of_lt_of_le ht1_pos hξ.1).ne'
      have h1q : 1 - q ≠ 0 := by linarith
      have hd := (𝓦                          (p := 1 - q) (Or.inl hξ_ne)).div_const (1 - q)
      have hd' := hd.const_mul K
      simpa [show (1 - q) - 1 = -q by ring, mul_div_cancel_left₀ _ h1q] using hd'
    have h_eval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_rhs
      (hcont_rhs.intervalIntegrable_of_Icc ht1_le_t2)
    have h_eval_le : K * (t2 ^ (1 - q) / (1 - q)) - K * (t1 ^ (1 - q) / (1 - q)) ≤
        (K / (q - 1)) * t1 ^ (1 - q) := by
      have h1q_neg : 1 - q < 0 := by linarith
      have ht2_neg : K * (t2 ^ (1 - q) / (1 - q)) ≤ 0 := by
        have hK : 0 ≤ K := by positivity
        have ht2_nn : 0 ≤ t2 ^ (1 - q) := 𝓹                (ht1_pos.trans_le ht1_le_t2).le _
        exact mul_nonpos_of_nonneg_of_nonpos hK (div_nonpos_of_nonneg_of_nonpos ht2_nn h1q_neg.le)
      have h_eq : - (K * (t1 ^ (1 - q) / (1 - q))) = (K / (q - 1)) * t1 ^ (1 - q) := by
        have : q - 1 ≠ 0 := by linarith
        have : 1 - q = -(q - 1) := by ring
        rw [this, div_neg]; ring
      linarith
    have ht1_pow_eq : t1 ^ (1 - q) = (P : ℝ) ^ (2 * h - l) := by
      dsimp [t1, q]
      rw [← 𝒱             hP_pos.le]
      congr 1; field_simp [show l ≠ 0 by linarith]; ring
    have hC1_eq : K / (q - 1) = C1 := rfl
    rw [ht1_pow_eq] at h_eval h_eval_le
    rw [hC1_eq] at h_eval_le
    linarith [hint_rhs, h_eval, h_eval_le]
  have hint_t2_half : ∫ ξ in t2..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) ≤
      C0 ^ (2 * h) * (P : ℝ) ^ (2 * h - l) := by
    have hpt : ∀ ξ ∈ Set.Icc t2 (1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h) ≤
        (C0 * (P : ℝ) ^ (1 - δ0)) ^ (2 * h) := by
      intro ξ hξ
      exact pow_le_pow_left₀ (norm_nonneg _) (h_large P hP_lg ξ hξ.1 hξ.2) (2 * h)
    have hub := intervalIntegral.integral_mono_on ht2_le_half
      (hcont.intervalIntegrable (μ := 𝒥                   ) t2 (1 / 2))
      (continuous_const.intervalIntegrable (μ := 𝒥                   ) t2 (1 / 2)) hpt
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hub
    have hlen : 1 / 2 - t2 ≤ 1 := by linarith [ht1_pos.trans_le ht1_le_t2]
    have hpow_le : (P : ℝ) ^ (2 * (h : ℝ) * (1 - δ0)) ≤ (P : ℝ) ^ (2 * (h : ℝ) - l) :=
      𝒩                                (by exact_mod_cast (by omega : 1 ≤ P)) (by linarith)
    have hrhs_eq : (C0 * (P : ℝ) ^ (1 - δ0)) ^ (2 * h) =
        C0 ^ (2 * h) * (P : ℝ) ^ (2 * (h : ℝ) * (1 - δ0)) := by
      rw [mul_pow, ← 𝒰                 ((P : ℝ) ^ _), ← 𝒱             hP_pos.le]
      congr 2; push_cast; ring
    calc ∫ ξ in t2..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h)
        ≤ (1 / 2 - t2) * (C0 * (P : ℝ) ^ (1 - δ0)) ^ (2 * h) := hub
      _ ≤ 1 * (C0 * (P : ℝ) ^ (1 - δ0)) ^ (2 * h) := by gcongr
      _ = C0 ^ (2 * h) * (P : ℝ) ^ (2 * (h : ℝ) * (1 - δ0)) := by rw [one_mul, hrhs_eq]
      _ ≤ C0 ^ (2 * h) * (P : ℝ) ^ (2 * (h : ℝ) - l) := by gcongr
      _ = C0 ^ (2 * h) * (P : ℝ) ^ (2 * h - l) := by congr 2
  rw [hsplit_sym, hsplit1]
  have hsum_half : (∫ ξ in (0 : ℝ)..t1, ‖expSum l P ξ‖ ^ (2 * h)) +
      (∫ ξ in t1..t2, ‖expSum l P ξ‖ ^ (2 * h)) +
      (∫ ξ in t2..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h)) ≤
      (1 + C1 + C0 ^ (2 * h)) * (P : ℝ) ^ (2 * h - l) := by
    linarith [hint_0_t1, hint_t1_t2, hint_t2_half]
  calc 2 * ((∫ ξ in (0 : ℝ)..t1, ‖expSum l P ξ‖ ^ (2 * h)) +
        (∫ ξ in t1..t2, ‖expSum l P ξ‖ ^ (2 * h)) +
        (∫ ξ in t2..(1 / 2 : ℝ), ‖expSum l P ξ‖ ^ (2 * h)))
      ≤ 2 * ((1 + C1 + C0 ^ (2 * h)) * (P : ℝ) ^ (2 * h - l)) := by gcongr
    _ = C_tot * (P : ℝ) ^ (2 * h - l) := by dsimp [C_tot]; ring

/-! ### Part 3: Integer Exponents (Weyl's Inequality and Major/Minor Arcs) -/

/-- Split a natural number `n ≥ 1` at a prime `p` into `p ^ v * a` with `p ∤ a`. -/
lemma nat_split_prime {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, 1 ≤ n → ∃ v a : ℕ, 1 ≤ a ∧ ¬ p ∣ a ∧ n = p ^ v * a := by
  intro n
  induction n using 𝕒                       with
  | h n ih =>
    intro hn
    by_cases hd : p ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hm1 : 1 ≤ m := by
        rcases 𝓧                  m with rfl | hm
        · simp at hn
        · exact hm
      have hm_lt : m < p * m := lt_mul_of_one_lt_left hm1 hp.one_lt
      obtain ⟨v, a, ha1, hpa, hEq⟩ := ih m hm_lt hm1
      refine ⟨v + 1, a, ha1, hpa, ?_⟩
      rw [hEq, pow_succ']; ring
    · exact ⟨0, n, hn, hd, by simp⟩

/-- Elementary bound `(v + 1 : ℝ) ≤ M * (p ^ v : ℝ) ^ (1 / (M : ℝ))` for `p ≥ 2`,
and without `M` when `p ≥ 2 ^ M`. -/
lemma prime_power_divisor_weight {M p v : ℕ} (hM : 1 ≤ M) (hp : 2 ≤ p) :
    (v + 1 : ℝ) ≤ (if p < 2 ^ M then (M : ℝ) else 1) * ((p ^ v : ℕ) : ℝ) ^ (1 / (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have h2pow : ∀ q : ℕ, (q + 1 : ℝ) ≤ (2 : ℝ) ^ q := by
    intro q
    induction q with
    | zero => norm_num
    | succ q ih =>
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast 𝓎              q 2 (by norm_num)
      calc ((q + 1 : ℕ) : ℝ) + 1 = (q : ℝ) + 1 + 1 := by push_cast; ring
        _ ≤ (2 : ℝ) ^ q + 1 := by linarith
        _ ≤ (2 : ℝ) ^ q + (2 : ℝ) ^ q := by linarith
        _ = (2 : ℝ) ^ (q + 1) := by ring
  have hrpow_ge2 : (2 : ℝ) ^ ((v : ℝ) / (M : ℝ)) ≤ ((p ^ v : ℕ) : ℝ) ^ (1 / (M : ℝ)) := by
    have h2v_le : (2 : ℝ) ^ v ≤ ((p ^ v : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_left hp v
    calc (2 : ℝ) ^ ((v : ℝ) / (M : ℝ))
        = ((2 : ℝ) ^ (v : ℝ)) ^ (1 / (M : ℝ)) := by
          rw [← 𝒱             (by norm_num)]; congr 1; ring
      _ = ((2 : ℝ) ^ v) ^ (1 / (M : ℝ)) := by rw [𝒰                ]
      _ ≤ ((p ^ v : ℕ) : ℝ) ^ (1 / (M : ℝ)) := 𝒴                 (by positivity) h2v_le (by positivity)
  split_ifs with hlt
  · set q := v / M
    have hq_le : v ≤ M * q + (M - 1) := by
      have : v = M * q + v % M := (𝕁               v M).symm
      have hmod : v % M ≤ M - 1 := Nat.le_pred_of_lt (𝕂          v hM)
      omega
    have hv1 : (v + 1 : ℝ) ≤ (M : ℝ) * (q + 1 : ℝ) := by
      have hnat : v + 1 ≤ M * (q + 1) := by
        have hm_exp : M * (q + 1) = M * q + M := by ring
        omega
      exact_mod_cast hnat
    have hq_div : (q : ℝ) ≤ (v : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos]
      have hqm : q * M ≤ v := by dsimp [q]; rw [mul_comm]; exact Nat.mul_div_le v M
      exact_mod_cast hqm
    have h2q : (2 : ℝ) ^ q ≤ (2 : ℝ) ^ ((v : ℝ) / (M : ℝ)) := by
      rw [← 𝒰                 (2 : ℝ) q]
      exact 𝒩                                (by norm_num) hq_div
    calc (v + 1 : ℝ)
        ≤ (M : ℝ) * (q + 1 : ℝ) := hv1
      _ ≤ (M : ℝ) * (2 : ℝ) ^ q := mul_le_mul_of_nonneg_left (h2pow q) hM_pos.le
      _ ≤ (M : ℝ) * (2 : ℝ) ^ ((v : ℝ) / (M : ℝ)) := mul_le_mul_of_nonneg_left h2q hM_pos.le
      _ ≤ (M : ℝ) * ((p ^ v : ℕ) : ℝ) ^ (1 / (M : ℝ)) := mul_le_mul_of_nonneg_left hrpow_ge2 hM_pos.le
  · push Not at hlt
    have h2M_le_p : (2 : ℝ) ^ M ≤ (p : ℝ) := by exact_mod_cast hlt
    have h2_le_pM : (2 : ℝ) ≤ (p : ℝ) ^ (1 / (M : ℝ)) := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (M : ℝ)) ^ (1 / (M : ℝ)) := by
            rw [← 𝒱             (by norm_num), mul_one_div_cancel hM_pos.ne', 𝓀            ]
        _ = ((2 : ℝ) ^ M) ^ (1 / (M : ℝ)) := by rw [𝒰                ]
        _ ≤ (p : ℝ) ^ (1 / (M : ℝ)) := 𝒴                 (by positivity) h2M_le_p (by positivity)
    calc (v + 1 : ℝ) ≤ (2 : ℝ) ^ v := h2pow v
      _ ≤ ((p : ℝ) ^ (1 / (M : ℝ))) ^ v := pow_le_pow_left₀ (by norm_num) h2_le_pM v
      _ = ((p : ℝ) ^ (1 / (M : ℝ))) ^ (v : ℝ) := (𝒰                 _ v).symm
      _ = (p : ℝ) ^ ((v : ℝ) * (1 / (M : ℝ))) := by
          rw [← 𝒱             hp_pos.le]; congr 1; ring
      _ = ((p : ℝ) ^ (v : ℝ)) ^ (1 / (M : ℝ)) := 𝒱             hp_pos.le _ _
      _ = 1 * ((p ^ v : ℕ) : ℝ) ^ (1 / (M : ℝ)) := by
          rw [𝒰                , one_mul]; norm_cast

/-- Divisor function bound: for any `M ≥ 1`, `d(n) ≤ M^(2^M) * n^(1/M)` for all `n ≥ 1`. -/
lemma card_divisors_le {M : ℕ} (hM : 1 ≤ M) :
    ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ (M : ℝ) ^ (2 ^ M) * (n : ℝ) ^ (1 / (M : ℝ)) := by
  have hmain : ∀ n : ℕ, 1 ≤ n →
      (n.divisors.card : ℝ) ≤
        (∏ q ∈ 𝒦            (2 ^ M), if q ∣ n then (M : ℝ) else 1) * (n : ℝ) ^ (1 / (M : ℝ)) := by
    intro n
    induction n using 𝕒                       with
    | h n ih =>
      intro hn
      rcases eq_or_lt_of_le hn with rfl | hn2
      · simp only [Nat.divisors_one, ĭ                    , 𝕕           , 𝕄            , mul_one]
        have h1_eq : (1 : ℝ) = ∏ _q ∈ 𝒦            (2 ^ M), (1 : ℝ) := by simp only [Ġ                    ]
        conv_lhs => rw [h1_eq]
        exact 𝓲                   (fun _ _ => by norm_num)
          (fun q _ => by
            split_ifs
            · exact_mod_cast hM
            · exact le_rfl)
      · set p := n.minFac
        have hp_prime : p.Prime := Nat.minFac_prime (by omega)
        have hp_dvd : p ∣ n := Nat.minFac_dvd n
        obtain ⟨v, a, ha1, hpa, hEq⟩ := nat_split_prime hp_prime n hn
        have ha_lt : a < n := by
          have hv1 : 1 ≤ v := by
            rcases 𝓧                  v with rfl | hv
            · simp only [pow_zero, one_mul] at hEq
              exact absurd (hEq ▸ hp_dvd) hpa
            · exact hv
          have hpv_gt1 : 1 < p ^ v := one_lt_pow₀ hp_prime.one_lt (by omega)
          calc a = 1 * a := (one_mul a).symm
            _ < p ^ v * a := Nat.mul_lt_mul_of_pos_right hpv_gt1 ha1
            _ = n := hEq.symm
        have hih := ih a ha_lt ha1
        have hpv_card : (p ^ v).divisors.card ≤ v + 1 := by
          have hsub : (p ^ v).divisors ⊆ (𝒦            (v + 1)).image (p ^ ·) := by
            intro d hd
            rw [𝓼               ] at hd
            obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp_prime).mp hd.1
            exact 𝓇.mpr                ⟨i, 𝒷.mpr                (by omega), rfl⟩
          exact (𝓆                   hsub).trans 𝓻                    |>.trans (by simp)
        -- Actually let's check `div_card_mul` from `hEq` and `hcop`
        have hdiv_le : n.divisors.card ≤ (v + 1) * a.divisors.card := by
          have hsub : n.divisors ⊆ ((p ^ v).divisors ×ˢ a.divisors).image (fun x => x.1 * x.2) := by
            intro d hd
            rw [𝓼               ] at hd
            have hd' : d ∣ p ^ v * a := hEq ▸ hd.1
            obtain ⟨d1, d2, hd1, hd2, rfl⟩ := Nat.dvd_mul.mp hd'
            refine 𝓇.mpr                ⟨(d1, d2), 𝓅.mpr                  ⟨?_, ?_⟩, rfl⟩
            · exact 𝓼.mpr                ⟨hd1, (pow_pos hp_prime.pos v).ne'⟩
            · exact 𝓼.mpr                ⟨hd2, (by omega : a ≠ 0)⟩
          calc n.divisors.card
              ≤ (((p ^ v).divisors ×ˢ a.divisors).image (fun x => x.1 * x.2)).card := 𝓆                   hsub
            _ ≤ ((p ^ v).divisors ×ˢ a.divisors).card := 𝓻                   
            _ = (p ^ v).divisors.card * a.divisors.card := Į                   _ _
            _ ≤ (v + 1) * a.divisors.card := Nat.mul_le_mul_right _ hpv_card
        have h_pv_wt := prime_power_divisor_weight hM hp_prime.two_le (v := v)
        have hprod_mul : (if p < 2 ^ M then (M : ℝ) else 1) *
            (∏ q ∈ 𝒦            (2 ^ M), if q ∣ a then (M : ℝ) else 1) ≤
            ∏ q ∈ 𝒦            (2 ^ M), if q ∣ n then (M : ℝ) else 1 := by
          have h_term : ∀ q ∈ 𝒦            (2 ^ M),
              (if q ∣ a then (M : ℝ) else 1) ≤ if q ∣ n then (M : ℝ) else 1 := by
            intro q _
            by_cases hqa : q ∣ a
            · have hqn : q ∣ n := hEq ▸ dvd_mul_of_dvd_right hqa _
              simp [hqa, hqn]
            · simp only [hqa, ↓reduceIte]
              split_ifs <;> [exact_mod_cast hM; exact le_rfl]
          split_ifs with hp_lt
          · rw [← 𝕎                     (𝒦            (2 ^ M)) (fun q => if q ∣ a then (M : ℝ) else 1)
              (𝒷.mpr                hp_lt)]
            rw [← 𝕎                     (𝒦            (2 ^ M)) (fun q => if q ∣ n then (M : ℝ) else 1)
              (𝒷.mpr                hp_lt)]
            simp only [hpa, ↓reduceIte, hp_dvd, one_mul]
            exact mul_le_mul_of_nonneg_left
              (𝓲                   (fun _ _ => by split_ifs <;> positivity)
                (fun q hq => h_term q (ģ                       hq)))
              (by positivity)
          · rw [one_mul]
            exact 𝓲                   (fun _ _ => by split_ifs <;> positivity) h_term
        have hrpow_mul : ((p ^ v : ℕ) : ℝ) ^ (1 / (M : ℝ)) * (a : ℝ) ^ (1 / (M : ℝ)) =
            (n : ℝ) ^ (1 / (M : ℝ)) := by
          rw [← 𝓏             (by positivity) (by positivity)]
          congr 1; exact_mod_cast hEq.symm
        have ha_prod_nn : 0 ≤ ∏ q ∈ 𝒦            (2 ^ M), if q ∣ a then (M : ℝ) else 1 :=
          Ğ                  (fun _ _ => by split_ifs <;> positivity)
        have h_rhs_nn : 0 ≤ (if p < 2 ^ M then (M : ℝ) else 1) * ((p ^ v : ℕ) : ℝ) ^ (1 / (M : ℝ)) := by
          split_ifs <;> positivity
        calc (n.divisors.card : ℝ)
            ≤ (v + 1 : ℝ) * (a.divisors.card : ℝ) := by exact_mod_cast hdiv_le
          _ ≤ ((if p < 2 ^ M then (M : ℝ) else 1) * ((p ^ v : ℕ) : ℝ) ^ (1 / (M : ℝ))) *
              ((∏ q ∈ 𝒦            (2 ^ M), if q ∣ a then (M : ℝ) else 1) * (a : ℝ) ^ (1 / (M : ℝ))) :=
              mul_le_mul h_pv_wt hih (𝓥               _) h_rhs_nn
          _ = ((if p < 2 ^ M then (M : ℝ) else 1) *
              (∏ q ∈ 𝒦            (2 ^ M), if q ∣ a then (M : ℝ) else 1)) *
              (((p ^ v : ℕ) : ℝ) ^ (1 / (M : ℝ)) * (a : ℝ) ^ (1 / (M : ℝ))) := by ring
          _ ≤ (∏ q ∈ 𝒦            (2 ^ M), if q ∣ n then (M : ℝ) else 1) * (n : ℝ) ^ (1 / (M : ℝ)) := by
              rw [hrpow_mul]
              exact mul_le_mul_of_nonneg_right hprod_mul (by positivity)
  intro n hn
  have hprod_le : (∏ q ∈ 𝒦            (2 ^ M), if q ∣ n then (M : ℝ) else 1) ≤ (M : ℝ) ^ (2 ^ M) := by
    calc ∏ q ∈ 𝒦            (2 ^ M), (if q ∣ n then (M : ℝ) else 1)
        ≤ ∏ _q ∈ 𝒦            (2 ^ M), (M : ℝ) :=
          𝓲                   (fun _ _ => by split_ifs <;> positivity)
            (fun _ _ => by split_ifs <;> [exact le_rfl; exact_mod_cast hM])
      _ = (M : ℝ) ^ (2 ^ M) := by simp
  exact (hmain n hn).trans (mul_le_mul_of_nonneg_right hprod_le (by positivity))

/-- Dirichlet's approximation theorem: for any `t : ℝ` and `R ≥ 1`, there exist `a : ℤ`, `q : ℕ`
with `1 ≤ q`, `(q : ℝ) ≤ R`, `Int.gcd a q = 1`, and `|t - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * R)`. -/
lemma dirichlet_approx (t : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ (q : ℝ) ≤ R ∧ Int.gcd a q = 1 ∧ |t - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * R) := by
  set Q : ℕ := 𝒿         R
  have hQ1 : 1 ≤ Q := 𝕆.mpr             hR
  have hQR : (Q : ℝ) ≤ R := 𝓙            (by linarith)
  have hRlt : R < (Q : ℝ) + 1 := 𝓔                    R
  have hQ1_pos : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  have hraw : ∃ (a0 : ℤ) (q0 : ℕ), 1 ≤ q0 ∧ q0 ≤ Q ∧ |(q0 : ℝ) * t - (a0 : ℝ)| ≤ 1 / ((Q : ℝ) + 1) := by
    by_cases h_end : ∃ n ∈ 𝒜          1 Q,
        𝓡         ((n : ℝ) * t) < 1 / ((Q : ℝ) + 1) ∨
        ((Q : ℝ) / ((Q : ℝ) + 1) ≤ 𝓡         ((n : ℝ) * t))
    · obtain ⟨n, hn, hcase⟩ := h_end
      rw [𝒞             ] at hn
      rcases hcase with hlt | hge
      · refine ⟨⌊(n : ℝ) * t⌋, n, hn.1, hn.2, ?_⟩
        rw [abs_of_nonneg (Int.fract_nonneg _)]
        exact hlt.le
      · refine ⟨⌊(n : ℝ) * t⌋ + 1, n, hn.1, hn.2, ?_⟩
        have hfrac : (n : ℝ) * t - ((⌊(n : ℝ) * t⌋ + 1 : ℤ) : ℝ) = 𝓡         ((n : ℝ) * t) - 1 := by
          push_cast; unfold 𝓡        ; ring
        have hlt1 : 𝓡         ((n : ℝ) * t) < 1 := Int.fract_lt_one _
        rw [hfrac, abs_of_nonpos (by linarith)]
        have hqeq : 1 - (Q : ℝ) / ((Q : ℝ) + 1) = 1 / ((Q : ℝ) + 1) := by
          field_simp [hQ1_pos.ne']; ring
        linarith
    · push Not at h_end
      have hQ2 : 2 ≤ Q := by
        by_contra hlt
        have hQeq : Q = 1 := by omega
        have h1 := h_end 1 (𝒞.mpr              ⟨le_rfl, hQ1⟩)
        simp only [hQeq, 𝕕           ] at h1
        linarith
      let box : ℕ → ℕ := fun n => 𝒿         (((Q : ℝ) + 1) * 𝓡         ((n : ℝ) * t))
      have hmaps : ∀ n ∈ 𝒜          1 Q, box n ∈ 𝒜          1 (Q - 1) := by
        intro n hn
        have hbd := h_end n hn
        have hlo : (1 : ℝ) ≤ ((Q : ℝ) + 1) * 𝓡         ((n : ℝ) * t) := by
          have := hbd.1
          rw [div_le_iff₀ hQ1_pos] at this
          linarith
        have hhi : ((Q : ℝ) + 1) * 𝓡         ((n : ℝ) * t) < (Q : ℝ) := by
          have := hbd.2
          rw [lt_div_iff₀ hQ1_pos] at this
          linarith
        rw [𝒞             ]
        refine ⟨𝕆.mpr             hlo, ?_⟩
        have hltQ : box n < Q := (Nat.floor_lt (by positivity)).mpr hhi
        omega
      have hcard : (𝒜          1 (Q - 1)).card < (𝒜          1 Q).card := by
        simp only [𝔰           ]; omega
      obtain ⟨m0, hm0, n0, hn0, hne0, heq0⟩ := ĩ                                             hcard hmaps
      have hpair : ∀ m n : ℕ, m ∈ 𝒜          1 Q → n ∈ 𝒜          1 Q → box m = box n → m < n →
          ∃ (a0 : ℤ) (q0 : ℕ), 1 ≤ q0 ∧ q0 ≤ Q ∧ |(q0 : ℝ) * t - (a0 : ℝ)| ≤ 1 / ((Q : ℝ) + 1) := by
        intro m n hm hn heq hmn
        rw [𝒞             ] at hm hn
        have hm_floor : (box m : ℝ) ≤ ((Q : ℝ) + 1) * 𝓡         ((m : ℝ) * t) ∧
            ((Q : ℝ) + 1) * 𝓡         ((m : ℝ) * t) < (box m : ℝ) + 1 :=
          ⟨𝓙            (by positivity), 𝓔                    _⟩
        have hn_floor : (box n : ℝ) ≤ ((Q : ℝ) + 1) * 𝓡         ((n : ℝ) * t) ∧
            ((Q : ℝ) + 1) * 𝓡         ((n : ℝ) * t) < (box n : ℝ) + 1 :=
          ⟨𝓙            (by positivity), 𝓔                    _⟩
        rw [heq] at hm_floor
        have hdiff_abs : |𝓡         ((n : ℝ) * t) - 𝓡         ((m : ℝ) * t)| ≤ 1 / ((Q : ℝ) + 1) := by
          rw [abs_le]
          constructor
          · rw [← neg_div, div_le_iff₀ hQ1_pos]
            nlinarith
          · rw [le_div_iff₀ hQ1_pos]
            nlinarith
        refine ⟨⌊(n : ℝ) * t⌋ - ⌊(m : ℝ) * t⌋, n - m, by omega, by omega, ?_⟩
        have h_eq : ((n - m : ℕ) : ℝ) * t - ((⌊(n : ℝ) * t⌋ - ⌊(m : ℝ) * t⌋ : ℤ) : ℝ) =
            𝓡         ((n : ℝ) * t) - 𝓡         ((m : ℝ) * t) := by
          rw [𝔯            hmn.le]; push_cast; unfold 𝓡        ; ring
        rwa [h_eq]
      rcases Nat.lt_or_gt_of_ne hne0 with hlt | hgt
      · exact hpair m0 n0 hm0 hn0 heq0 hlt
      · exact hpair n0 m0 hn0 hm0 heq0.symm hgt
  obtain ⟨a0, q0, hq0_ge1, hq0_le, happrox⟩ := hraw
  set g : ℕ := Int.gcd a0 q0
  have hg_pos : 0 < g := Nat.pos_of_ne_zero (fun hg0 => by
    have : (q0 : ℤ) = 0 := (Int.gcd_eq_zero_iff.mp hg0).2
    omega)
  have hg_dvd_q : g ∣ q0 := by exact_mod_cast Int.gcd_dvd_right a0 q0
  have hg_dvd_a : (g : ℤ) ∣ a0 := Int.gcd_dvd_left a0 q0
  set q : ℕ := q0 / g
  set a : ℤ := a0 / g
  have hq_eq : q * g = q0 := Nat.div_mul_cancel hg_dvd_q
  have ha_eq : a * (g : ℤ) = a0 := Int.ediv_mul_cancel hg_dvd_a
  have hq1 : 1 ≤ q := by
    by_contra hq0
    have hqz : q = 0 := Nat.eq_zero_of_not_pos (by omega)
    have h0 : 0 = q0 := by rw [← hq_eq, hqz, zero_mul]
    omega
  have hq_le_R : (q : ℝ) ≤ R := by
    have hq_le_q0 : q ≤ q0 := 𝖀               q0 g
    exact (by exact_mod_cast hq_le_q0 : (q : ℝ) ≤ q0).trans ((by exact_mod_cast hq0_le : (q0 : ℝ) ≤ Q).trans hQR)
  have hcop : Int.gcd a q = 1 := by
    have ha_nat : a.natAbs * g = a0.natAbs := by
      have h1 : (a * (g : ℤ)).natAbs = a0.natAbs := congrArg Int.natAbs ha_eq
      rwa [𝖄             , 𝕰                 ] at h1
    have hmul : Nat.gcd a0.natAbs q0 = Nat.gcd a.natAbs q * g := by
      rw [← ha_nat, ← hq_eq, Nat.gcd_mul_right]
    change g = Nat.gcd a.natAbs q * g at hmul
    exact (Nat.eq_of_mul_eq_mul_right hg_pos (hmul.symm.trans (one_mul g).symm))
  have hq0_pos : (0 : ℝ) < (q0 : ℝ) := by exact_mod_cast hq0_ge1
  have h_rat_eq : (a : ℝ) / (q : ℝ) = (a0 : ℝ) / (q0 : ℝ) := by
    have hqg_r : (q : ℝ) * (g : ℝ) = (q0 : ℝ) := by exact_mod_cast hq_eq
    have hag_r : (a : ℝ) * (g : ℝ) = (a0 : ℝ) := by exact_mod_cast ha_eq
    have hq_ne : (q : ℝ) ≠ 0 := (by exact_mod_cast hq1 : (0 : ℝ) < q).ne'
    have hg_ne : (g : ℝ) ≠ 0 := (by exact_mod_cast hg_pos : (0 : ℝ) < g).ne'
    calc (a : ℝ) / (q : ℝ) = ((a : ℝ) * (g : ℝ)) / ((q : ℝ) * (g : ℝ)) := by
          field_simp [hq_ne, hg_ne]
      _ = (a0 : ℝ) / (q0 : ℝ) := by rw [hag_r, hqg_r]
  refine ⟨a, q, hq1, hq_le_R, hcop, ?_⟩
  rw [h_rat_eq]
  have h_abs_div : |t - (a0 : ℝ) / (q0 : ℝ)| = |(q0 : ℝ) * t - (a0 : ℝ)| / (q0 : ℝ) := by
    have : t - (a0 : ℝ) / (q0 : ℝ) = ((q0 : ℝ) * t - (a0 : ℝ)) / (q0 : ℝ) := by
      field_simp [hq0_pos.ne']
    rw [this, abs_div, abs_of_pos hq0_pos]
  rw [h_abs_div]
  have h1_le : 1 / ((Q : ℝ) + 1) ≤ 1 / R := one_div_le_one_div_of_le (by linarith) hRlt.le
  have hq_pos' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq_le_q0 : (q : ℝ) ≤ (q0 : ℝ) := by exact_mod_cast 𝖀               q0 g
  calc |(q0 : ℝ) * t - (a0 : ℝ)| / (q0 : ℝ)
      ≤ (1 / ((Q : ℝ) + 1)) / (q0 : ℝ) := div_le_div_of_nonneg_right happrox hq0_pos.le
    _ ≤ (1 / R) / (q0 : ℝ) := div_le_div_of_nonneg_right h1_le hq0_pos.le
    _ ≤ (1 / R) / (q : ℝ) := div_le_div_of_nonneg_left (by positivity) hq_pos' hq_le_q0
    _ = 1 / ((q : ℝ) * R) := by rw [div_div, mul_comm]

/-- Distance from `x : ℝ` to the nearest integer, in `[0, 1/2]`. -/
noncomputable def distToInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _

lemma distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := by
  simpa [distToInt] using abs_sub_round x

lemma distToInt_le_abs_sub (x : ℝ) (n : ℤ) : distToInt x ≤ |x - (n : ℝ)| := by
  simpa [distToInt] using round_le x n

lemma distToInt_eq_zero_iff (x : ℝ) : distToInt x = 0 ↔ ∃ n : ℤ, x = n := by
  unfold distToInt
  rw [abs_eq_zero, sub_eq_zero]
  exact ⟨fun h => ⟨round x, h⟩, fun ⟨n, hn⟩ => by rw [hn, round_intCast]⟩

/-- Lower bound on `distToInt (u / q + ε)` when `q ≥ 1` and `ε` is small. -/
lemma distToInt_add_div_ge (u : ℤ) {q : ℕ} {ε : ℝ} :
    distToInt (((u : ℝ) / (q : ℝ)) + ε) ≥ distToInt ((u : ℝ) / (q : ℝ)) - |ε| := by
  unfold distToInt
  set n := round (((u : ℝ) / (q : ℝ)) + ε)
  have h1 : |((u : ℝ) / (q : ℝ)) - (round ((u : ℝ) / (q : ℝ)) : ℝ)| ≤ |((u : ℝ) / (q : ℝ)) - (n : ℝ)| :=
    round_le _ n
  have h2 : |((u : ℝ) / (q : ℝ)) - (n : ℝ)| - |ε| ≤ |((u : ℝ) / (q : ℝ)) + ε - (n : ℝ)| := by
    have := abs_sub_abs_le_abs_sub (((u : ℝ) / (q : ℝ)) - (n : ℝ)) (-ε)
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
  linarith

/-- Safe reciprocal truncation `min P (1 / distToInt α)`, returning `P` when `distToInt α = 0`. -/
noncomputable def recDist (P : ℕ) (α : ℝ) : ℝ :=
  if distToInt α = 0 then (P : ℝ) else min (P : ℝ) (1 / distToInt α)

lemma recDist_nonneg (P : ℕ) (α : ℝ) : 0 ≤ recDist P α := by
  unfold recDist
  split_ifs
  · exact 𝓥               P
  · exact le_min (𝓥               P) (one_div_nonneg.mpr (distToInt_nonneg α))

lemma recDist_le_P (P : ℕ) (α : ℝ) : recDist P α ≤ (P : ℝ) := by
  unfold recDist
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma recDist_le_inv {P : ℕ} {α d : ℝ} (hd_pos : 0 < d) (hd : d ≤ distToInt α) :
    recDist P α ≤ 1 / d := by
  unfold recDist
  split_ifs with h0
  · linarith [h0 ▸ hd]
  · exact (min_le_right _ _).trans (one_div_le_one_div_of_le hd_pos hd)

lemma norm_e_geom_sum_recDist (θ : ℝ) (A B : ℤ) (hAB : A ≤ B) :
    ‖∑ n ∈ 𝒜          A B, e (θ * (n : ℝ))‖ ≤ recDist (𝓒         (B - A + 1)) θ := by
  set N : ℕ := 𝓒         (B - A + 1)
  have hN_eq : (N : ℤ) = B - A + 1 := by omega
  have htriv : ‖∑ n ∈ 𝒜          A B, e (θ * (n : ℝ))‖ ≤ (N : ℝ) := by
    calc ‖∑ n ∈ 𝒜          A B, e (θ * (n : ℝ))‖
        ≤ ∑ _n ∈ 𝒜          A B, ‖e (θ * (_n : ℝ))‖ := norm_sum_le _ _
      _ = ∑ _n ∈ 𝒜          A B, (1 : ℝ) := by simp [norm_e]
      _ = ((𝒜          A B).card : ℝ) := by simp
      _ = (N : ℝ) := by
          rw [𝓜           ]; congr 1; omega
  unfold recDist
  split_ifs with h0
  · exact htriv
  · refine le_min htriv ?_
    have hdist_pos : 0 < distToInt θ := lt_of_le_of_ne (distToInt_nonneg θ) (Ne.symm h0)
    -- Use `m = round θ`, `δ = θ - m` so `|δ| = distToInt θ ∈ (0, 1/2]`
    set m : ℤ := round θ
    set δ : ℝ := θ - (m : ℝ)
    have hδ_abs : |δ| = distToInt θ := rfl
    have hδ_ne : δ ≠ 0 := by intro h; exact h0 (by rw [← hδ_abs, h, abs_zero])
    have hδ_pos_abs : 0 < |δ| := abs_pos.mpr hδ_ne
    have hδ_le : |δ| ≤ 1 / 2 := distToInt_le_half θ
    have he_eq : ∀ n : ℤ, e (θ * (n : ℝ)) = e (δ * (n : ℝ)) := by
      intro n
      have : θ * (n : ℝ) = δ * (n : ℝ) + ((m * n : ℤ) : ℝ) := by
        push_cast; dsimp [δ]; ring
      rw [this, e_int_add]
    have he_mul_nat : ∀ j : ℕ, e ((j : ℝ) * δ) = e δ ^ j := by
      intro j
      induction j with
      | zero => simp [e]
      | succ j ih =>
        have : ((j + 1 : ℕ) : ℝ) * δ = (j : ℝ) * δ + δ := by push_cast; ring
        rw [this, e_add, ih, pow_succ]
    have hshift : ∑ n ∈ 𝒜          A B, e (θ * (n : ℝ)) =
        e (δ * (A : ℝ)) * ∑ j ∈ 𝒦            N, e (δ) ^ j := by
      calc ∑ n ∈ 𝒜          A B, e (θ * (n : ℝ))
          = ∑ n ∈ 𝒜          A B, e (δ * (n : ℝ)) := 𝒢                rfl (fun n _ => he_eq n)
        _ = ∑ j ∈ 𝒦            N, e (δ * ((A + (j : ℤ) : ℤ) : ℝ)) := by
            refine 𝓩              (fun n _ => 𝓒         (n - A)) ?_ ?_ ?_ ?_
            · intro n hn; rw [𝒞             ] at hn; rw [𝒷               ]; omega
            · intro n1 hn1 n2 hn2 heq
              rw [𝒞             ] at hn1 hn2; omega
            · intro j hj; rw [𝒷               ] at hj
              refine ⟨A + j, 𝒞.mpr              ⟨by omega, by omega⟩, by omega⟩
            · intro n hn
              rw [𝒞             ] at hn
              have h_idx : A + (𝓒         (n - A) : ℤ) = n := by omega
              rw [h_idx]
        _ = ∑ j ∈ 𝒦            N, e (δ * (A : ℝ)) * (e δ) ^ j := by
            refine 𝒢                rfl (fun j _ => ?_)
            have : δ * ((A + (j : ℤ) : ℤ) : ℝ) = δ * (A : ℝ) + (j : ℝ) * δ := by push_cast; ring
            rw [this, e_add, he_mul_nat]
        _ = e (δ * (A : ℝ)) * ∑ j ∈ 𝒦            N, (e δ) ^ j := (𝒾              _ _ _).symm
    -- Represent `e δ` as `e θ'` with `0 < θ' < 1` and `sin(π θ') = sin(π |δ|)`
    obtain ⟨θ', hθ0, hθ1, heθ', hsinθ'⟩ : ∃ θ' : ℝ,
        0 < θ' ∧ θ' < 1 ∧ e δ = e θ' ∧ 𝒯        (Real.pi * θ') = 𝒯        (Real.pi * |δ|) := by
      have hδ_abs_bds := abs_le.mp hδ_le
      rcases lt_or_gt_of_ne hδ_ne with hneg | hpos
      · refine ⟨δ + 1, by linarith [hδ_abs_bds.1], by linarith, (e_periodic δ).symm, ?_⟩
        rw [mul_add, mul_one, ľ              , abs_of_neg hneg, mul_neg, 𝕐           ]
      · exact ⟨δ, hpos, by linarith [hδ_abs_bds.2], rfl, by rw [abs_of_pos hpos]⟩
    have heδ_sub_ne : e δ - 1 ≠ 0 := by rw [heθ']; exact (e_sub_one_inv hθ0 hθ1).1
    have heδ_ne : e δ ≠ 1 := sub_ne_zero.mp heδ_sub_ne
    rw [hshift, norm_mul, norm_e, one_mul, geom_sum_eq heδ_ne, div_eq_mul_inv, norm_mul]
    have hnum : ‖e δ ^ N - 1‖ ≤ 2 := by
      calc ‖e δ ^ N - 1‖ ≤ ‖e δ ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖e δ‖ ^ N + 1 := by rw [norm_pow, norm_one]
        _ = 2 := by rw [norm_e, one_pow]; norm_num
    have hinv_norm : ‖(e δ - 1)⁻¹‖ ≤ 1 / (2 * distToInt θ) := by
      rw [← one_div, heθ', norm_e_sub_one_inv hθ0 hθ1, hsinθ']
      have h_sin := sin_ge_half_mul (φ := Real.pi * |δ|) (by positivity)
        (by nlinarith [𝒲          , 𝔴               , hδ_le])
      have h_sin_ge : distToInt θ ≤ 𝒯        (Real.pi * |δ|) := by
        rw [← hδ_abs]
        nlinarith [𝔴               ]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    calc ‖e δ ^ N - 1‖ * ‖(e δ - 1)⁻¹‖
        ≤ 2 * (1 / (2 * distToInt θ)) := mul_le_mul hnum hinv_norm (norm_nonneg _) (by norm_num)
      _ = 1 / distToInt θ := by ring

/-- Harmonic sum bound `∑_{j=1}^q 1/j ≤ 1 + Nat.log 2 q`. -/
lemma harmonic_le_log2 (q : ℕ) :
    ∑ j ∈ 𝒜          1 q, (1 / (j : ℝ)) ≤ 1 + (Nat.log 2 q : ℝ) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  set L := Nat.log 2 q
  rw [← 𝓑                               (g := fun j : ℕ => Nat.log 2 j) (t := 𝒦            (L + 1))
    (fun j hj => by
      rw [𝒞             ] at hj
      exact 𝒷.mpr                (𝕵                 (𝕮                  hj.2)))]
  calc ∑ i ∈ 𝒦            (L + 1),
        ∑ j ∈ (𝒜          1 q).filter (fun j => Nat.log 2 j = i), (1 / (j : ℝ))
      ≤ ∑ i ∈ 𝒦            (L + 1), (1 : ℝ) := by
        refine 𝒳                 (fun i _ => ?_)
        have hfib_sub : (𝒜          1 q).filter (fun j => Nat.log 2 j = i) ⊆
            𝕀          (2 ^ i : ℕ) (2 ^ (i + 1)) := by
          intro j hj
          rw [𝒪                , 𝒞             ] at hj
          rw [𝕷             , ← hj.2]
          exact ⟨𝔅                   2 (by omega), 𝕌                        (by norm_num) j⟩
        calc ∑ j ∈ (𝒜          1 q).filter (fun j => Nat.log 2 j = i), (1 / (j : ℝ))
            ≤ ∑ j ∈ 𝕀          (2 ^ i : ℕ) (2 ^ (i + 1)), (1 / (j : ℝ)) :=
              𝓣                                     hfib_sub (fun _ _ _ => by positivity)
          _ ≤ ∑ _j ∈ 𝕀          (2 ^ i : ℕ) (2 ^ (i + 1)), (1 / ((2 ^ i : ℕ) : ℝ)) := by
              refine 𝒳                 (fun j hj => ?_)
              rw [𝕷             ] at hj
              exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hj.1)
          _ = ((𝕀          (2 ^ i : ℕ) (2 ^ (i + 1))).card : ℝ) * (1 / ((2 ^ i : ℕ) : ℝ)) := by
              rw [𝒻               , nsmul_eq_mul]
          _ = ((2 ^ (i + 1) - 2 ^ i : ℕ) : ℝ) * (1 / ((2 ^ i : ℕ) : ℝ)) := by rw [Nat.card_Ico]
          _ = 1 := by
              have : 2 ^ (i + 1) - 2 ^ i = 2 ^ i := by rw [pow_succ]; omega
              rw [this]
              have h2i_ne : ((2 ^ i : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [h2i_ne]
    _ = 1 + (L : ℝ) := by simp [add_comm]

/-- Sum of `recDist P (m * t)` over a single block `[B+1, B+q]` of length `q`. -/
lemma sum_recDist_block {P q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {t : ℝ} (ht : |t - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2)) (B : ℤ) :
    ∑ r ∈ 𝒜          1 q, recDist P ((B + (r : ℤ) : ℤ) * t) ≤
      3 * (P : ℝ) + 8 * (q : ℝ) * (1 + (Nat.log 2 q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  -- Write `B * t = c / q + θ` with `|θ| ≤ 1 / (2 q)`
  set c : ℤ := round ((q : ℝ) * ((B : ℝ) * t))
  set θ : ℝ := (B : ℝ) * t - (c : ℝ) / (q : ℝ)
  have hθ_bd : |θ| ≤ 1 / (2 * (q : ℝ)) := by
    have hc := abs_sub_round ((q : ℝ) * ((B : ℝ) * t))
    have hmul : (q : ℝ) * θ = (q : ℝ) * ((B : ℝ) * t) - (c : ℝ) := by
      dsimp [θ]; field_simp [hq_pos.ne']
    have hdiv : |θ| = |(q : ℝ) * θ| / (q : ℝ) := by
      rw [abs_mul, abs_of_pos hq_pos, mul_div_cancel_left₀ _ hq_pos.ne']
    rw [hdiv, hmul]
    calc |(q : ℝ) * ((B : ℝ) * t) - (c : ℝ)| / (q : ℝ)
        ≤ (1 / 2) / (q : ℝ) := div_le_div_of_nonneg_right hc hq_pos.le
      _ = 1 / (2 * (q : ℝ)) := by ring
  -- Define symmetric residue `symRes (u : ℤ) : ℤ` in `(-q/2, q/2]`
  let symRes : ℤ → ℤ := fun u =>
    let r0 := u % (q : ℤ)
    if 2 * r0 ≤ (q : ℤ) then r0 else r0 - (q : ℤ)
  have hsym_cong : ∀ u : ℤ, ∃ k : ℤ, u = k * (q : ℤ) + symRes u := by
    intro u
    dsimp [symRes]
    have he : (u / (q : ℤ)) * (q : ℤ) + u % (q : ℤ) = u := by
      rw [mul_comm]; exact Int.mul_ediv_add_emod u (q : ℤ)
    split_ifs
    · exact ⟨u / (q : ℤ), by linarith⟩
    · exact ⟨u / (q : ℤ) + 1, by linarith⟩
  have hsym_inj : ∀ r1 r2 : ℕ, r1 ∈ 𝒜          1 q → r2 ∈ 𝒜          1 q →
      symRes (c + (r1 : ℤ) * a) = symRes (c + (r2 : ℤ) * a) → r1 = r2 := by
    intro r1 r2 hr1 hr2 heq
    rw [𝒞             ] at hr1 hr2
    have hmod : (c + (r1 : ℤ) * a) % (q : ℤ) = (c + (r2 : ℤ) * a) % (q : ℤ) := by
      dsimp [symRes] at heq
      have h0 : 0 ≤ (c + (r1 : ℤ) * a) % (q : ℤ) ∧ (c + (r1 : ℤ) * a) % (q : ℤ) < q :=
        ⟨𝔚               _ (by omega), 𝔊                  _ (by omega)⟩
      have h1 : 0 ≤ (c + (r2 : ℤ) * a) % (q : ℤ) ∧ (c + (r2 : ℤ) * a) % (q : ℤ) < q :=
        ⟨𝔚               _ (by omega), 𝔊                  _ (by omega)⟩
      split_ifs at heq <;> omega
    have hdvd : (q : ℤ) ∣ ((r1 : ℤ) - (r2 : ℤ)) * a := by
      have hsub_mod : ((c + (r1 : ℤ) * a) - (c + (r2 : ℤ) * a)) % (q : ℤ) = 0 := by
        rw [Int.sub_emod, hmod, sub_self, Int.zero_emod]
      have h_eq_sub : (c + (r1 : ℤ) * a) - (c + (r2 : ℤ) * a) = ((r1 : ℤ) - (r2 : ℤ)) * a := by ring
      rw [← h_eq_sub]
      exact Int.dvd_of_emod_eq_zero hsub_mod
    have hcop_sym : Nat.Coprime q a.natAbs := Nat.Coprime.symm hcop
    have hdvd_nat : q ∣ ((r1 : ℤ) - (r2 : ℤ)).natAbs * a.natAbs := by
      have : ((q : ℤ)).natAbs ∣ (((r1 : ℤ) - (r2 : ℤ)) * a).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
      rwa [𝕰                 , 𝖄             ] at this
    have hdvd_r : q ∣ ((r1 : ℤ) - (r2 : ℤ)).natAbs := hcop_sym.dvd_of_dvd_mul_right hdvd_nat
    by_contra hne
    have hpos : 0 < ((r1 : ℤ) - (r2 : ℤ)).natAbs := Int.natAbs_pos.mpr (by omega)
    have hle := Nat.le_of_dvd hpos hdvd_r
    omega
  -- Map `r ∈ Icc 1 q` to `u = symRes (c + r * a)`, whose abs is in `{0, ..., q/2}`, at most 2 hits per j ≥ 1
  let idx : ℕ → ℕ := fun r => (symRes (c + (r : ℤ) * a)).natAbs
  have hterm_bd : ∀ r ∈ 𝒜          1 q,
      recDist P ((B + (r : ℤ) : ℤ) * t) ≤
        if idx r ≤ 1 then (P : ℝ) else 4 * (q : ℝ) / (idx r : ℝ) := by
    intro r hr
    rw [𝒞             ] at hr
    split_ifs with hle1
    · exact recDist_le_P P _
    · push Not at hle1
      have hidx_pos : (0 : ℝ) < (idx r : ℝ) := by exact_mod_cast (by omega : 0 < idx r)
      obtain ⟨k, hk⟩ := hsym_cong (c + (r : ℤ) * a)
      set u := symRes (c + (r : ℤ) * a)
      have hu_abs : u.natAbs = idx r := rfl
      have h_dist_u : distToInt ((u : ℝ) / (q : ℝ)) = (idx r : ℝ) / (q : ℝ) := by
        have hu_bd : 2 * |u| ≤ (q : ℤ) := by
          dsimp [u, symRes]
          have hrem : 0 ≤ (c + (r : ℤ) * a) % (q : ℤ) ∧ (c + (r : ℤ) * a) % (q : ℤ) < q :=
            ⟨𝔚               _ (by omega), 𝔊                  _ (by omega)⟩
          split_ifs with h2 <;> [rw [abs_of_nonneg hrem.1]; rw [abs_of_nonpos (by omega)]] <;> omega
        have h_half' : |(u : ℝ) / (q : ℝ)| ≤ 1 / 2 := by
          rw [abs_div, abs_of_pos hq_pos, div_le_div_iff₀ hq_pos (by norm_num)]
          exact_mod_cast (by linarith : |u| * 2 ≤ 1 * (q : ℤ))
        have hmin : |(u : ℝ) / (q : ℝ)| ≤ distToInt ((u : ℝ) / (q : ℝ)) := by
          unfold distToInt
          set z := round ((u : ℝ) / (q : ℝ))
          rcases eq_or_ne z 0 with hz | hz
          · simp [hz]
          · have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast 𝖃              hz
            have : |(u : ℝ) / (q : ℝ) - (z : ℝ)| ≥ |(z : ℝ)| - |(u : ℝ) / (q : ℝ)| := by
              have := abs_sub_abs_le_abs_sub ((z : ℝ)) ((u : ℝ) / (q : ℝ))
              rw [abs_sub_comm] at this
              linarith
            linarith
        have hmax : distToInt ((u : ℝ) / (q : ℝ)) ≤ |(u : ℝ) / (q : ℝ)| := distToInt_le_abs_sub _ 0 |>.trans (by simp)
        have heq_u : |(u : ℝ) / (q : ℝ)| = (idx r : ℝ) / (q : ℝ) := by
          rw [abs_div, abs_of_pos hq_pos]
          congr 1
          rcases le_total 0 u with hu0 | hu0
          · have h1 : (u.natAbs : ℤ) = u := Int.natAbs_of_nonneg hu0
            have h2 : (idx r : ℝ) = (u : ℝ) := by
              change ((u.natAbs : ℤ) : ℝ) = (u : ℝ)
              rw [h1]
            rw [abs_of_nonneg (by exact_mod_cast hu0), h2]
          · have h1 : (u.natAbs : ℤ) = -u := Int.ofNat_natAbs_of_nonpos hu0
            have h2 : (idx r : ℝ) = -(u : ℝ) := by
              change ((u.natAbs : ℤ) : ℝ) = -(u : ℝ)
              rw [h1, Int.cast_neg]
            rw [abs_of_nonpos (by exact_mod_cast hu0), h2]
        linarith
      -- Relate `(B + r) * t` to `u / q + θ + r * (t - a / q)` modulo integer `k + B * a?`
      have h_split_t : ((B + (r : ℤ) : ℤ) : ℝ) * t =
          (c + (r : ℤ) * a : ℤ) / (q : ℝ) + (θ + (r : ℝ) * (t - (a : ℝ) / (q : ℝ))) := by
        dsimp [θ]; push_cast; ring
      have h_int_u : ((c + (r : ℤ) * a : ℤ) : ℝ) / (q : ℝ) = (k : ℝ) + (u : ℝ) / (q : ℝ) := by
        have hk_r : ((c + (r : ℤ) * a : ℤ) : ℝ) = (k : ℝ) * (q : ℝ) + (u : ℝ) := by exact_mod_cast hk
        rw [hk_r]; field_simp [hq_pos.ne']
      set ε := θ + (r : ℝ) * (t - (a : ℝ) / (q : ℝ))
      have hε_bd : |ε| ≤ 3 / (2 * (q : ℝ)) := by
        have hr_le_q : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr.2
        have hrt : |(r : ℝ) * (t - (a : ℝ) / (q : ℝ))| ≤ 1 / (q : ℝ) := by
          rw [abs_mul, abs_of_nonneg (𝓥               r)]
          calc (r : ℝ) * |t - (a : ℝ) / (q : ℝ)|
              ≤ (q : ℝ) * (1 / (q : ℝ) ^ 2) := mul_le_mul hr_le_q ht (abs_nonneg _) hq_pos.le
            _ = 1 / (q : ℝ) := by field_simp [hq_pos.ne']
        calc |ε| ≤ |θ| + |(r : ℝ) * (t - (a : ℝ) / (q : ℝ))| := abs_add_le _ _
          _ ≤ 1 / (2 * (q : ℝ)) + 1 / (q : ℝ) := add_le_add hθ_bd hrt
          _ = 3 / (2 * (q : ℝ)) := by ring
      have hdist_eq : distToInt (((B + (r : ℤ) : ℤ) : ℝ) * t) = distToInt ((u : ℝ) / (q : ℝ) + ε) := by
        rw [h_split_t, h_int_u, add_assoc]
        unfold distToInt
        have hround : round ((k : ℝ) + ((u : ℝ) / (q : ℝ) + ε)) = k + round ((u : ℝ) / (q : ℝ) + ε) := by
          rw [add_comm (k : ℝ), round_add_intCast]; ring
        rw [hround]; push_cast; ring_nf
      have hdist_ge : (idx r : ℝ) / (4 * (q : ℝ)) ≤ distToInt (((B + (r : ℤ) : ℤ) : ℝ) * t) := by
        have h_step := distToInt_add_div_ge u (q := q) (ε := ε)
        rw [← hdist_eq, h_dist_u] at h_step
        have hidx_ge2 : (2 : ℝ) ≤ (idx r : ℝ) := by exact_mod_cast hle1
        have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
        calc (idx r : ℝ) / (4 * (q : ℝ))
            ≤ (idx r : ℝ) / (q : ℝ) - 3 / (2 * (q : ℝ)) := by
              rw [le_sub_iff_add_le, div_add_div _ _ (by positivity) (by positivity)]
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
          _ ≤ (idx r : ℝ) / (q : ℝ) - |ε| := by linarith
          _ ≤ distToInt (((B + (r : ℤ) : ℤ) : ℝ) * t) := h_step
      calc recDist P (((B + (r : ℤ) : ℤ) : ℝ) * t)
          ≤ 1 / ((idx r : ℝ) / (4 * (q : ℝ))) := recDist_le_inv (by positivity) hdist_ge
        _ = 4 * (q : ℝ) / (idx r : ℝ) := by field_simp [hq_pos.ne', hidx_pos.ne']
  -- Count hits per `j`: for any `j`, `{r ∈ Icc 1 q | idx r = j}.card ≤ 2`
  have hfiber_card : ∀ j : ℕ, ((𝒜          (1 : ℕ) q).filter (fun r : ℕ => idx r = j)).card ≤ 2 := by
    intro j
    have hsub : (𝒜          (1 : ℕ) q).filter (fun r : ℕ => idx r = j) ⊆
        (𝒜          (1 : ℕ) q).filter (fun r : ℕ => symRes (c + (r : ℤ) * a) = (j : ℤ)) ∪
        (𝒜          (1 : ℕ) q).filter (fun r : ℕ => symRes (c + (r : ℤ) * a) = -(j : ℤ)) := by
      intro r hr
      rw [𝒪                ] at hr
      rw [𝓖               , 𝒪                , 𝒪                ]
      set z := symRes (c + (r : ℤ) * a)
      have hz_nat : z.natAbs = j := hr.2
      have hz_abs : z = (j : ℤ) ∨ z = -(j : ℤ) := by omega
      rcases hz_abs with hpos | hneg
      · exact Or.inl ⟨hr.1, hpos⟩
      · exact Or.inr ⟨hr.1, hneg⟩
    have hcard1 : ((𝒜          (1 : ℕ) q).filter (fun r : ℕ => symRes (c + (r : ℤ) * a) = (j : ℤ))).card ≤ 1 := by
      refine 𝔤.mpr                  (fun r1 hr1 r2 hr2 => ?_)
      rw [𝒪                ] at hr1 hr2
      exact hsym_inj r1 r2 hr1.1 hr2.1 (hr1.2.trans hr2.2.symm)
    have hcard2 : ((𝒜          (1 : ℕ) q).filter (fun r : ℕ => symRes (c + (r : ℤ) * a) = -(j : ℤ))).card ≤ 1 := by
      refine 𝔤.mpr                  (fun r1 hr1 r2 hr2 => ?_)
      rw [𝒪                ] at hr1 hr2
      exact hsym_inj r1 r2 hr1.1 hr2.1 (hr1.2.trans hr2.2.symm)
    exact (𝓆                   hsub).trans (𝔟                    _ _) |>.trans (by omega)
  have hfiber0 : ((𝒜          1 q).filter (fun r => idx r = 0)).card ≤ 1 := by
    refine 𝔤.mpr                  (fun r1 hr1 r2 hr2 => ?_)
    rw [𝒪                ] at hr1 hr2
    have hz1 : symRes (c + (r1 : ℤ) * a) = 0 := 𝕱.mp                  hr1.2
    have hz2 : symRes (c + (r2 : ℤ) * a) = 0 := 𝕱.mp                  hr2.2
    exact hsym_inj r1 r2 hr1.1 hr2.1 (hz1.trans hz2.symm)
  -- Split sum into `idx r ≤ 1` (card ≤ 3) and `2 ≤ idx r ≤ q`
  have hle1_card : ((𝒜          1 q).filter (fun r => idx r ≤ 1)).card ≤ 3 := by
    have hsub : (𝒜          1 q).filter (fun r => idx r ≤ 1) ⊆
        (𝒜          1 q).filter (fun r => idx r = 0) ∪ (𝒜          1 q).filter (fun r => idx r = 1) := by
      intro r hr; rw [𝒪                ] at hr; rw [𝓖               , 𝒪                , 𝒪                ]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr.2 with h0 | h1
      · exact Or.inl ⟨hr.1, h0⟩
      · exact Or.inr ⟨hr.1, h1⟩
    exact (𝓆                   hsub).trans (𝔟                    _ _) |>.trans (by linarith [hfiber0, hfiber_card 1])
  have hidx_le_q : ∀ r ∈ 𝒜          1 q, idx r ≤ q := by
    intro r _
    dsimp [idx, symRes]
    have hrem : 0 ≤ (c + (r : ℤ) * a) % (q : ℤ) ∧ (c + (r : ℤ) * a) % (q : ℤ) < q :=
      ⟨𝔚               _ (by omega), 𝔊                  _ (by omega)⟩
    split_ifs <;> omega
  calc ∑ r ∈ 𝒜          1 q, recDist P ((B + (r : ℤ) : ℤ) * t)
      ≤ ∑ r ∈ 𝒜          1 q, (if idx r ≤ 1 then (P : ℝ) else 4 * (q : ℝ) / (idx r : ℝ)) :=
        𝒳                 hterm_bd
    _ = ∑ r ∈ (𝒜          1 q).filter (fun r => idx r ≤ 1), (P : ℝ) +
        ∑ r ∈ (𝒜          1 q).filter (fun r => ¬ idx r ≤ 1), 4 * (q : ℝ) / (idx r : ℝ) := by
        rw [Ę             ]
    _ ≤ 3 * (P : ℝ) + ∑ j ∈ 𝒜          2 q,
          ∑ r ∈ ((𝒜          (1 : ℕ) q).filter (fun r => ¬ idx r ≤ 1)).filter (fun r => idx r = j),
            4 * (q : ℝ) / (j : ℝ) := by
        refine add_le_add ?_ ?_
        · rw [𝒻               , nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle1_card) (𝓥               P)
        · rw [← 𝓑                               (g := idx) (t := 𝒜          2 q)]
          · refine 𝒳                 (fun j _ => 𝒳                 (fun r hr => ?_))
            rw [𝒪                ] at hr
            rw [hr.2]
          · intro r hr; rw [𝒪                ] at hr
            exact 𝒞.mpr              ⟨by omega, hidx_le_q r hr.1⟩
    _ ≤ 3 * (P : ℝ) + ∑ j ∈ 𝒜          2 q, 2 * (4 * (q : ℝ) / (j : ℝ)) := by
        refine add_le_add le_rfl (𝒳                 (fun j hj => ?_))
        rw [𝒻               , nsmul_eq_mul]
        have hcf : (((𝒜          1 q).filter (fun r => ¬ idx r ≤ 1)).filter (fun r => idx r = j)).card ≤ 2 :=
          (𝓆                   (Ĩ                           _ (𝒽                    _ _))).trans (hfiber_card j)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcf) (by positivity)
    _ = 3 * (P : ℝ) + 8 * (q : ℝ) * ∑ j ∈ 𝒜          2 q, (1 / (j : ℝ)) := by
        congr 1
        rw [𝒾             ]
        refine 𝒢                rfl (fun j _ => by ring)
    _ ≤ 3 * (P : ℝ) + 8 * (q : ℝ) * ∑ j ∈ 𝒜          (1 : ℕ) q, (1 / (j : ℝ)) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact 𝓣                                     (Ĵ                          (by norm_num : (1 : ℕ) ≤ 2))
          (fun _ _ _ => by positivity)
    _ ≤ 3 * (P : ℝ) + 8 * (q : ℝ) * (1 + (Nat.log 2 q : ℝ)) := by
        gcongr; exact harmonic_le_log2 q

/-- Sum of `recDist P (m * t)` over `m ∈ [1, M]` bounded via block decomposition of length `q`. -/
lemma sum_recDist_bound {P M q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : Int.gcd a q = 1)
    {t : ℝ} (ht : |t - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2)) :
    ∑ m ∈ 𝒜          1 M, recDist P ((m : ℝ) * t) ≤
      12 * (1 + (Nat.log 2 q : ℝ)) * ((M : ℝ) * (P : ℝ) / (q : ℝ) + (P : ℝ) + (M : ℝ) + (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set K : ℕ := (M + q - 1) / q
  have hMK : M ≤ K * q := by
    have h1 : M + q - 1 < K * q + q := by
      have hdiv : K * q + (M + q - 1) % q = M + q - 1 := Nat.div_add_mod' _ _
      have hmod : (M + q - 1) % q < q := 𝕂          _ hq
      omega
    omega
  have hK_le : (K : ℝ) ≤ (M : ℝ) / (q : ℝ) + 1 := by
    have hnat : K * q ≤ M + q - 1 := Nat.div_mul_le_self (M + q - 1) q
    rw [← mul_le_mul_iff_left₀ hq_pos]
    have hreal : (K : ℝ) * (q : ℝ) ≤ (M : ℝ) + (q : ℝ) := by exact_mod_cast (by omega : K * q ≤ M + q)
    calc (K : ℝ) * (q : ℝ) ≤ (M : ℝ) + (q : ℝ) := hreal
      _ = ((M : ℝ) / (q : ℝ) + 1) * (q : ℝ) := by field_simp [hq_pos.ne']
  have hsum_blocks : ∑ m ∈ 𝒜          1 M, recDist P ((m : ℝ) * t) ≤
      (K : ℝ) * (3 * (P : ℝ) + 8 * (q : ℝ) * (1 + (Nat.log 2 q : ℝ))) := by
    rw [← 𝓑                               (g := fun m : ℕ => (m - 1) / q) (t := 𝒦            K)
      (fun m hm => by
        rw [𝒞             ] at hm
        rw [𝒷               ]
        have hm_lt : m - 1 < q * K := by
          have : q * K = K * q := mul_comm q K
          omega
        exact Nat.div_lt_of_lt_mul hm_lt)]
    calc ∑ s ∈ 𝒦            K,
          ∑ m ∈ (𝒜          1 M).filter (fun m => (m - 1) / q = s), recDist P ((m : ℝ) * t)
        ≤ ∑ s ∈ 𝒦            K, ∑ m ∈ 𝒜          (s * q + 1) (s * q + q), recDist P ((m : ℝ) * t) := by
          refine 𝒳                 (fun s _ => ?_)
          refine 𝓣                                     (fun m hm => ?_) (fun _ _ _ => recDist_nonneg _ _)
          rw [𝒪                , 𝒞             ] at hm
          rw [𝒞             ]
          have hdiv : s * q + (m - 1) % q = m - 1 := by
            have h := 𝕁               (m - 1) q
            rw [hm.2, mul_comm] at h
            exact h
          have hmod := 𝕂          (m - 1) hq
          omega
      _ = ∑ s ∈ 𝒦            K, ∑ r ∈ 𝒜          1 q,
            recDist P ((((s * q : ℕ) : ℤ) + (r : ℤ) : ℤ) * t) := by
          refine 𝒢                rfl (fun s _ => ?_)
          refine 𝓩              (fun m _ => m - s * q) ?_ ?_ ?_ ?_
          · intro m hm; rw [𝒞             ] at hm ⊢; omega
          · intro m1 hm1 m2 hm2 heq; rw [𝒞             ] at hm1 hm2; omega
          · intro r hr; rw [𝒞             ] at hr
            refine ⟨s * q + r, 𝒞.mpr              ⟨by omega, by omega⟩, by omega⟩
          · intro m hm
            rw [𝒞             ] at hm
            have hm_eq : s * q + (m - s * q) = m := by omega
            congr 1
            have hsum_r : ((s * q : ℕ) : ℝ) + ((m - s * q : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq
            calc (m : ℝ) * t = (((s * q : ℕ) : ℝ) + ((m - s * q : ℕ) : ℝ)) * t := by rw [hsum_r]
              _ = (((((s * q : ℕ) : ℤ) + ((m - s * q : ℕ) : ℤ) : ℤ) : ℝ)) * t := by push_cast; ring
      _ ≤ ∑ _s ∈ 𝒦            K, (3 * (P : ℝ) + 8 * (q : ℝ) * (1 + (Nat.log 2 q : ℝ))) :=
          𝒳                 (fun s _ => sum_recDist_block hq hcop ht ((s * q : ℕ) : ℤ))
      _ = (K : ℝ) * (3 * (P : ℝ) + 8 * (q : ℝ) * (1 + (Nat.log 2 q : ℝ))) := by
          rw [𝒻               , 𝔍                , nsmul_eq_mul]
  have hL_ge1 : (1 : ℝ) ≤ 1 + (Nat.log 2 q : ℝ) := by linarith [show (0 : ℝ) ≤ (Nat.log 2 q : ℝ) by positivity]
  calc ∑ m ∈ 𝒜          1 M, recDist P ((m : ℝ) * t)
      ≤ ((M : ℝ) / (q : ℝ) + 1) * (3 * (P : ℝ) + 8 * (q : ℝ) * (1 + (Nat.log 2 q : ℝ))) :=
        hsum_blocks.trans (mul_le_mul_of_nonneg_right hK_le (by positivity))
    _ ≤ ((M : ℝ) / (q : ℝ) + 1) * (3 * (P : ℝ) * (1 + (Nat.log 2 q : ℝ)) + 8 * (q : ℝ) * (1 + (Nat.log 2 q : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
        calc 3 * (P : ℝ) = 3 * (P : ℝ) * 1 := (mul_one _).symm
          _ ≤ 3 * (P : ℝ) * (1 + (Nat.log 2 q : ℝ)) := mul_le_mul_of_nonneg_left hL_ge1 (by positivity)
    _ = (1 + (Nat.log 2 q : ℝ)) * (3 * ((M : ℝ) * (P : ℝ) / (q : ℝ)) + 3 * (P : ℝ) + 8 * (M : ℝ) + 8 * (q : ℝ)) := by
        field_simp [hq_pos.ne']; ring
    _ ≤ 12 * (1 + (Nat.log 2 q : ℝ)) * ((M : ℝ) * (P : ℝ) / (q : ℝ) + (P : ℝ) + (M : ℝ) + (q : ℝ)) := by
        have h_nn1 : 0 ≤ (M : ℝ) * (P : ℝ) / (q : ℝ) := by positivity
        have h_nn2 : 0 ≤ (P : ℝ) := by positivity
        have h_nn3 : 0 ≤ (M : ℝ) := by positivity
        have h_nn4 : 0 ≤ (q : ℝ) := by positivity
        nlinarith

/-! ### Part 3b: Weyl Differencing, Complete Weyl Sums, and Minor Arcs -/

lemma recDist_mono_P {P1 P2 : ℕ} (hP : P1 ≤ P2) (α : ℝ) : recDist P1 α ≤ recDist P2 α := by
  unfold recDist
  split_ifs
  · exact_mod_cast hP
  · exact le_min ((min_le_left _ _).trans (by exact_mod_cast hP)) (min_le_right _ _)

/-- Single Weyl differencing step on `Icc 1 B` (`B ≤ P`). -/
lemma weyl_diff_step (g : ℝ → ℝ) (B : ℤ) (P : ℕ) (hBP : B ≤ (P : ℤ)) :
    ‖∑ n ∈ 𝒜          (1 : ℤ) B, e (g (n : ℝ))‖ ^ 2 ≤
      (P : ℝ) + 2 * ∑ h ∈ 𝒜          1 P,
        ‖∑ n ∈ 𝒜          (1 : ℤ) (B - (h : ℤ)), e (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ))‖ := by
  by_cases hB1 : B < 1
  · have hemp : 𝒜          (1 : ℤ) B = ∅ := 𝕙                   (by omega)
    rw [hemp, 𝓱               , norm_zero, sq, zero_mul]
    have hnn : 0 ≤ ∑ h ∈ 𝒜          1 P,
        ‖∑ n ∈ 𝒜          (1 : ℤ) (B - (h : ℤ)), e (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ))‖ :=
      𝓮                 (fun _ _ => norm_nonneg _)
    have hP0 : (0 : ℝ) ≤ (P : ℝ) := 𝓥               P
    linarith
  · push Not at hB1
    have hBP_nat : (B : ℤ) - 1 + 1 ≤ (P : ℤ) := by omega
    have h1P : (1 : ℤ) ≤ B - 1 + 1 := by omega
    have hvd := weyl_vdC_ineq (fun n : ℤ => g (n : ℝ)) 1 B hB1 1 le_rfl h1P
    -- Actually prove directly without `H = 1` restriction, via `normSq` / `conj` expansion!
    -- Wait: `‖∑_{n=1}^B e(g n)‖^2 = Re(∑_{n=1}^B ∑_{m=1}^B e(g n - g m))`:
    have hexp : ‖∑ n ∈ 𝒜          (1 : ℤ) B, e (g (n : ℝ))‖ ^ 2 =
        ∑ m ∈ 𝒜          (1 : ℤ) B, ∑ n ∈ 𝒜          (1 : ℤ) B,
          (e (g (n : ℝ) - g (m : ℝ))).re := by
      set S : ℂ := ∑ n ∈ 𝒜          (1 : ℤ) B, e (g (n : ℝ))
      have hsq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S := by
        rw [← 𝓗                        , 𝓷               ]
      have hre : ‖S‖ ^ 2 = (S * starRingEnd ℂ S).re := by
        have := congrArg 𝔸          hsq
        rw [𝓨                ] at this
        exact this
      rw [hre]
      have hconj : starRingEnd ℂ S = ∑ m ∈ 𝒜          (1 : ℤ) B, e (-g (m : ℝ)) := by
        dsimp [S]
        rw [map_sum]
        refine 𝒢                rfl (fun m _ => ?_)
        exact (e_neg (g (m : ℝ))).symm
      rw [hconj, 𝔛             ]
      simp_rw [𝒾             , 𝔀             ]
      rw [𝓽              ]
      refine 𝒢                rfl (fun m _ => 𝒢                rfl (fun n _ => ?_))
      rw [← e_add, sub_eq_add_neg]
    -- Group pairs `(m, n) ∈ [1, B]^2` by `d = n - m ∈ [-(B-1), B-1]`:
    -- Separate `d = 0` (`B` terms of `1`), `d ≥ 1` (`m ∈ [1, B-d]`), `d ≤ -1` (`n ∈ [1, B+d]`, same Re by cos(-θ)=cos θ)
    have hsplit_pairs : ∑ m ∈ 𝒜          (1 : ℤ) B, ∑ n ∈ 𝒜          (1 : ℤ) B,
          (e (g (n : ℝ) - g (m : ℝ))).re =
        (B : ℝ) +
          ∑ h ∈ 𝒜          1 P,
            ∑ n ∈ 𝒜          (1 : ℤ) (B - (h : ℤ)), (e (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ))).re +
          ∑ h ∈ 𝒜          1 P,
            ∑ n ∈ 𝒜          (1 : ℤ) (B - (h : ℤ)), (e (g (n : ℝ) - g ((n : ℝ) + (h : ℝ)))).re := by
      -- Split inner sum `[1, B]` at `n = m`, `m < n`, `n < m`
      have hdiag : ∀ m ∈ 𝒜          (1 : ℤ) B,
          ∑ n ∈ 𝒜          (1 : ℤ) B, (e (g (n : ℝ) - g (m : ℝ))).re =
            1 + ∑ n ∈ 𝒜          (m + 1) B, (e (g (n : ℝ) - g (m : ℝ))).re +
              ∑ n ∈ 𝒜          1 (m - 1), (e (g (n : ℝ) - g (m : ℝ))).re := by
        intro m hm
        rw [𝒞             ] at hm
        have hpart : 𝒜          (1 : ℤ) B =
            insert m (𝒜          (m + 1) B ∪ 𝒜          1 (m - 1)) := by
          ext x; simp only [𝓉                , 𝓖               , 𝒞             ]; omega
        have hdisj1 : Disjoint (𝒜          (m + 1) B) (𝒜          (1 : ℤ) (m - 1)) := by
          rw [𝓊                   ]; intro x hx1 hx2; rw [𝒞             ] at hx1 hx2; omega
        have hnot : m ∉ 𝒜          (m + 1) B ∪ 𝒜          (1 : ℤ) (m - 1) := by
          simp only [𝓖               , 𝒞             ]; omega
        rw [hpart, 𝓈                 hnot, 𝓪                hdisj1, sub_self]
        have he0 : (e 0).re = 1 := by simp [e]
        rw [he0, add_assoc]
      calc ∑ m ∈ 𝒜          (1 : ℤ) B, ∑ n ∈ 𝒜          (1 : ℤ) B, (e (g (n : ℝ) - g (m : ℝ))).re
          = ∑ m ∈ 𝒜          (1 : ℤ) B,
              (1 + ∑ n ∈ 𝒜          (m + 1) B, (e (g (n : ℝ) - g (m : ℝ))).re +
                ∑ n ∈ 𝒜          1 (m - 1), (e (g (n : ℝ) - g (m : ℝ))).re) :=
            𝒢                rfl hdiag
        _ = (B : ℝ) +
              (∑ m ∈ 𝒜          (1 : ℤ) B, ∑ n ∈ 𝒜          (m + 1) B, (e (g (n : ℝ) - g (m : ℝ))).re) +
              (∑ m ∈ 𝒜          (1 : ℤ) B, ∑ n ∈ 𝒜          1 (m - 1), (e (g (n : ℝ) - g (m : ℝ))).re) := by
            simp_rw [𝓛                     ]
            have hb : ∑ _m ∈ 𝒜          (1 : ℤ) B, (1 : ℝ) = (B : ℝ) := by
              rw [𝒻               , 𝓜           , nsmul_eq_mul, mul_one]
              have hB_toNat : ((B + 1 - 1).toNat : ℤ) = B := by omega
              exact_mod_cast hB_toNat
            rw [hb]
        _ = (B : ℝ) +
              (∑ h ∈ 𝒜          1 P, ∑ n ∈ 𝒜          (1 : ℤ) (B - (h : ℤ)), (e (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ))).re) +
              (∑ h ∈ 𝒜          1 P, ∑ n ∈ 𝒜          (1 : ℤ) (B - (h : ℤ)), (e (g (n : ℝ) - g ((n : ℝ) + (h : ℝ)))).re) := by
            congr 1
            · congr 1
              -- Both equal `∑ (m, n) ∈ (Icc 1 B ×ˢ Icc 1 B).filter (m < n), ...`
              have hL : ∑ m ∈ 𝒜          (1 : ℤ) B, ∑ n ∈ 𝒜          (m + 1) B, (e (g (n : ℝ) - g (m : ℝ))).re =
                  ∑ p ∈ (𝒜          (1 : ℤ) B ×ˢ 𝒜          (1 : ℤ) B).filter (fun p => p.1 < p.2),
                    (e (g (p.2 : ℝ) - g (p.1 : ℝ))).re := by
                symm
                rw [𝓢                , 𝔇                 ]
                refine 𝒢                rfl (fun m hm => ?_)
                rw [𝒞             ] at hm
                rw [← 𝓢                ]
                refine 𝒢                (by ext n; simp only [𝒪                , 𝒞             ]; omega) (fun _ _ => rfl)
              have hR : ∑ h ∈ 𝒜          1 P, ∑ n ∈ 𝒜          (1 : ℤ) (B - (h : ℤ)), (e (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ))).re =
                  ∑ p ∈ (𝒜          (1 : ℤ) B ×ˢ 𝒜          (1 : ℤ) B).filter (fun p => p.1 < p.2),
                    (e (g (p.2 : ℝ) - g (p.1 : ℝ))).re := by
                rw [𝕣                ]
                refine 𝓩              (fun x _ => (x.2, x.2 + (x.1 : ℤ))) ?_ ?_ ?_ ?_
                · rintro ⟨h, n⟩ hx
                  rw [𝔑               , 𝒞             , 𝒞             ] at hx
                  rw [𝒪                , 𝓅                 , 𝒞             , 𝒞             ]
                  exact ⟨⟨⟨hx.2.1, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
                · rintro ⟨h1, n1⟩ _ ⟨h2, n2⟩ _ heq
                  have heq1 := congrArg Prod.fst heq
                  have heq2 := congrArg Prod.snd heq
                  dsimp at heq1 heq2
                  subst heq1
                  have : h1 = h2 := by omega
                  subst this; rfl
                · rintro ⟨m, n⟩ hmn
                  rw [𝒪                , 𝓅                 , 𝒞             , 𝒞             ] at hmn
                  obtain ⟨⟨⟨hm1, hmB⟩, ⟨hn1, hnB⟩⟩, hlt⟩ := hmn
                  have hnm_pos : 0 < n - m := by omega
                  have htoNat_eq : (𝓒         (n - m) : ℤ) = n - m := 𝓘                   hnm_pos.le
                  have hk1 : 1 ≤ 𝓒         (n - m) := by
                    have : (1 : ℤ) ≤ (𝓒         (n - m) : ℤ) := by omega
                    exact_mod_cast this
                  have hkP : 𝓒         (n - m) ≤ P := by
                    have : (𝓒         (n - m) : ℤ) ≤ (P : ℤ) := by omega
                    exact_mod_cast this
                  have hm_le : m ≤ B - (𝓒         (n - m) : ℤ) := by omega
                  refine ⟨⟨𝓒         (n - m), m⟩, 𝔑.mpr                ⟨𝒞.mpr              ⟨hk1, hkP⟩,
                    𝒞.mpr              ⟨hm1, hm_le⟩⟩, ?_⟩
                  ext <;> dsimp <;> omega
                · rintro ⟨h, n⟩ _; dsimp; push_cast; rfl
              exact hL.trans hR.symm
            · have hL : ∑ m ∈ 𝒜          (1 : ℤ) B, ∑ n ∈ 𝒜          1 (m - 1), (e (g (n : ℝ) - g (m : ℝ))).re =
                  ∑ p ∈ (𝒜          (1 : ℤ) B ×ˢ 𝒜          (1 : ℤ) B).filter (fun p => p.2 < p.1),
                    (e (g (p.2 : ℝ) - g (p.1 : ℝ))).re := by
                symm
                rw [𝓢                , 𝔇                 ]
                refine 𝒢                rfl (fun m hm => ?_)
                rw [𝒞             ] at hm
                rw [← 𝓢                ]
                refine 𝒢                (by ext n; simp only [𝒪                , 𝒞             ]; omega) (fun _ _ => rfl)
              have hR : ∑ h ∈ 𝒜          1 P, ∑ n ∈ 𝒜          (1 : ℤ) (B - (h : ℤ)), (e (g (n : ℝ) - g ((n : ℝ) + (h : ℝ)))).re =
                  ∑ p ∈ (𝒜          (1 : ℤ) B ×ˢ 𝒜          (1 : ℤ) B).filter (fun p => p.2 < p.1),
                    (e (g (p.2 : ℝ) - g (p.1 : ℝ))).re := by
                rw [𝕣                ]
                refine 𝓩              (fun x _ => (x.2 + (x.1 : ℤ), x.2)) ?_ ?_ ?_ ?_
                · rintro ⟨h, n⟩ hx
                  rw [𝔑               , 𝒞             , 𝒞             ] at hx
                  rw [𝒪                , 𝓅                 , 𝒞             , 𝒞             ]
                  exact ⟨⟨⟨by omega, by omega⟩, ⟨hx.2.1, by omega⟩⟩, by omega⟩
                · rintro ⟨h1, n1⟩ _ ⟨h2, n2⟩ _ heq
                  have heq1 := congrArg Prod.fst heq
                  have heq2 := congrArg Prod.snd heq
                  dsimp at heq1 heq2
                  subst heq2
                  have : h1 = h2 := by omega
                  subst this; rfl
                · rintro ⟨m, n⟩ hmn
                  rw [𝒪                , 𝓅                 , 𝒞             , 𝒞             ] at hmn
                  obtain ⟨⟨⟨hm1, hmB⟩, ⟨hn1, hnB⟩⟩, hlt⟩ := hmn
                  have hmn_pos : 0 < m - n := by omega
                  have htoNat_eq : (𝓒         (m - n) : ℤ) = m - n := 𝓘                   hmn_pos.le
                  have hk1 : 1 ≤ 𝓒         (m - n) := by
                    have : (1 : ℤ) ≤ (𝓒         (m - n) : ℤ) := by omega
                    exact_mod_cast this
                  have hkP : 𝓒         (m - n) ≤ P := by
                    have : (𝓒         (m - n) : ℤ) ≤ (P : ℤ) := by omega
                    exact_mod_cast this
                  have hn_le : n ≤ B - (𝓒         (m - n) : ℤ) := by omega
                  refine ⟨⟨𝓒         (m - n), n⟩, 𝔑.mpr                ⟨𝒞.mpr              ⟨hk1, hkP⟩,
                    𝒞.mpr              ⟨hn1, hn_le⟩⟩, ?_⟩
                  ext <;> dsimp <;> omega
                · rintro ⟨h, n⟩ _; dsimp; push_cast; rfl
              exact hL.trans hR.symm
    have hre1 : ∀ h : ℕ, ∑ n ∈ 𝒜          (1 : ℤ) (B - (h : ℤ)), (e (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ))).re ≤
        ‖∑ n ∈ 𝒜          (1 : ℤ) (B - (h : ℤ)), e (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ))‖ := by
      intro h
      rw [← 𝔀             ]
      exact 𝔣                  _
    have hre2 : ∀ h : ℕ, ∑ n ∈ 𝒜          (1 : ℤ) (B - (h : ℤ)), (e (g (n : ℝ) - g ((n : ℝ) + (h : ℝ)))).re ≤
        ‖∑ n ∈ 𝒜          (1 : ℤ) (B - (h : ℤ)), e (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ))‖ := by
      intro h
      have h_eq : ∑ n ∈ 𝒜          (1 : ℤ) (B - (h : ℤ)), (e (g (n : ℝ) - g ((n : ℝ) + (h : ℝ)))).re =
          ∑ n ∈ 𝒜          (1 : ℤ) (B - (h : ℤ)), (e (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ))).re := by
        refine 𝒢                rfl (fun n _ => ?_)
        have := congrArg 𝔸          (e_neg (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ)))
        simp only [𝕤               , 𝕫              , neg_sub] at this
        exact this
      rw [h_eq]
      exact hre1 h
    have hB_le_P : (B : ℝ) ≤ (P : ℝ) := by exact_mod_cast hBP
    calc ‖∑ n ∈ 𝒜          (1 : ℤ) B, e (g (n : ℝ))‖ ^ 2
        = (B : ℝ) + _ + _ := hexp.trans hsplit_pairs
      _ ≤ (P : ℝ) + ∑ h ∈ 𝒜          1 P, ‖∑ n ∈ 𝒜          (1 : ℤ) (B - (h : ℤ)), e (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ))‖ +
            ∑ h ∈ 𝒜          1 P, ‖∑ n ∈ 𝒜          (1 : ℤ) (B - (h : ℤ)), e (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ))‖ := by
          exact add_le_add (add_le_add hB_le_P (𝒳                 (fun h _ => hre1 h))) (𝒳                 (fun h _ => hre2 h))
      _ = (P : ℝ) + 2 * ∑ h ∈ 𝒜          1 P,
            ‖∑ n ∈ 𝒜          (1 : ℤ) (B - (h : ℤ)), e (g ((n : ℝ) + (h : ℝ)) - g (n : ℝ))‖ := by ring

/-- Iterative forward difference on `ℝ → ℝ` indexed by `Fin r → ℕ`. -/
def diffAt (f : ℝ → ℝ) : ∀ r : ℕ, (Fin r → ℕ) → ℝ → ℝ
  | 0, _, x => f x
  | r + 1, h, x => diffAt f r (fun i => h i.castSucc) (x + (h (Fin.last r) : ℝ)) -
                     diffAt f r (fun i => h i.castSucc) x

def hiSum : ∀ r : ℕ, (Fin r → ℕ) → ℤ
  | 0, _ => 0
  | r + 1, h => hiSum r (fun i => h i.castSucc) + (h (Fin.last r) : ℤ)

lemma hiSum_nonneg : ∀ (r : ℕ) (h : Fin r → ℕ), 0 ≤ hiSum r h
  | 0, _ => le_rfl
  | r + 1, h => by
    unfold hiSum
    have := hiSum_nonneg r (fun i => h i.castSucc)
    omega

/-- `J P f r` sums the `r`-th differenced exponential sum norm over `h ∈ [1, P]^r`. -/
noncomputable def weylJ (P : ℕ) (f : ℝ → ℝ) (r : ℕ) : ℝ :=
  ∑ h ∈ 𝓠                (fun _ : Fin r => 𝒜          1 P),
    ‖∑ n ∈ 𝒜          (1 : ℤ) ((P : ℤ) - hiSum r h), e (diffAt f r h (n : ℝ))‖

lemma weylJ_nonneg (P : ℕ) (f : ℝ → ℝ) (r : ℕ) : 0 ≤ weylJ P f r :=
  𝓮                 (fun _ _ => norm_nonneg _)

lemma weylJ_step (P : ℕ) (hP : 1 ≤ P) (f : ℝ → ℝ) (r : ℕ) :
    (weylJ P f r) ^ 2 ≤ (P : ℝ) ^ (2 * r + 1) + 2 * (P : ℝ) ^ r * weylJ P f (r + 1) := by
  set S := 𝓠                (fun _ : Fin r => 𝒜          1 P)
  have hS_card : (S.card : ℝ) = (P : ℝ) ^ r := by
    have hnat : S.card = P ^ r := by
      simp [S, 𝔖                    , 𝔰           ]
    exact_mod_cast hnat
  have hCS : (weylJ P f r) ^ 2 ≤ (P : ℝ) ^ r * ∑ h ∈ S,
      ‖∑ n ∈ 𝒜          (1 : ℤ) ((P : ℤ) - hiSum r h), e (diffAt f r h (n : ℝ))‖ ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := S)
      (f := fun h => ‖∑ n ∈ 𝒜          (1 : ℤ) ((P : ℤ) - hiSum r h), e (diffAt f r h (n : ℝ))‖)
    rwa [hS_card] at h1
  have h_each : ∀ h ∈ S,
      ‖∑ n ∈ 𝒜          (1 : ℤ) ((P : ℤ) - hiSum r h), e (diffAt f r h (n : ℝ))‖ ^ 2 ≤
        (P : ℝ) + 2 * ∑ h' ∈ 𝒜          1 P,
          ‖∑ n ∈ 𝒜          (1 : ℤ) ((P : ℤ) - (hiSum r h + (h' : ℤ))),
            e (diffAt f r h ((n : ℝ) + (h' : ℝ)) - diffAt f r h (n : ℝ))‖ := by
    intro h hh
    have hhi_nn : 0 ≤ hiSum r h := hiSum_nonneg r h
    have hB_le : (P : ℤ) - hiSum r h ≤ (P : ℤ) := by omega
    have hstep := weyl_diff_step (diffAt f r h) ((P : ℤ) - hiSum r h) P hB_le
    refine hstep.trans_eq ?_
    congr 2
    refine 𝒢                rfl (fun h' _ => ?_)
    have : (P : ℤ) - hiSum r h - (h' : ℤ) = (P : ℤ) - (hiSum r h + (h' : ℤ)) := by ring
    rw [this]
  have hJ1_eq : weylJ P f (r + 1) =
      ∑ h ∈ S, ∑ h' ∈ 𝒜          1 P,
        ‖∑ n ∈ 𝒜          (1 : ℤ) ((P : ℤ) - (hiSum r h + (h' : ℤ))),
          e (diffAt f r h ((n : ℝ) + (h' : ℝ)) - diffAt f r h (n : ℝ))‖ := by
    unfold weylJ
    rw [← 𝔡                  ]
    refine 𝓩              (fun (p : (Fin (r + 1) → ℕ)) _ => ((fun i => p i.castSucc), p (Fin.last r)))
      ?_ ?_ ?_ ?_
    · intro p hp
      rw [𝓚                   ] at hp
      exact 𝓅.mpr                  ⟨𝓚.mpr                    (fun i => hp _), hp _⟩
    · intro p1 _ p2 _ heq
      ext i
      refine Fin.lastCases ?_ ?_ i
      · exact congrArg Prod.snd heq
      · intro j; exact congrFun (congrArg Prod.fst heq) j
    · rintro ⟨h, h'⟩ hp
      rw [𝓅                 , 𝓚                   ] at hp
      let p : Fin (r + 1) → ℕ := Fin.snoc h h'
      refine ⟨p, 𝓚.mpr                    (fun i => ?_), ?_⟩
      · refine Fin.lastCases ?_ ?_ i
        · simpa [p] using hp.2
        · intro j; simpa [p] using hp.1 j
      · refine Prod.ext (funext fun i => ?_) ?_ <;> simp [p, Fin.snoc_castSucc, Fin.snoc_last]
    · intro p _; rfl
  calc (weylJ P f r) ^ 2
      ≤ (P : ℝ) ^ r * ∑ h ∈ S,
          ((P : ℝ) + 2 * ∑ h' ∈ 𝒜          1 P,
            ‖∑ n ∈ 𝒜          (1 : ℤ) ((P : ℤ) - (hiSum r h + (h' : ℤ))),
              e (diffAt f r h ((n : ℝ) + (h' : ℝ)) - diffAt f r h (n : ℝ))‖) :=
        hCS.trans (mul_le_mul_of_nonneg_left (𝒳                 h_each) (by positivity))
    _ = (P : ℝ) ^ r * ((S.card : ℝ) * (P : ℝ) + 2 * weylJ P f (r + 1)) := by
        rw [𝓛                     , 𝒻               , nsmul_eq_mul, ← 𝒾             , hJ1_eq]
    _ = (P : ℝ) ^ (2 * r + 1) + 2 * (P : ℝ) ^ r * weylJ P f (r + 1) := by
        rw [hS_card]; ring

lemma weyl_diff_iter :
    ∀ r : ℕ, ∃ C D : ℝ, 0 ≤ C ∧ 0 < D ∧
      ∀ (P : ℕ), 1 ≤ P → ∀ (f : ℝ → ℝ),
        ‖∑ n ∈ 𝒜          (1 : ℤ) (P : ℤ), e (f (n : ℝ))‖ ^ (2 ^ r) ≤
          C * (P : ℝ) ^ (2 ^ r - 1) + D * (P : ℝ) ^ (2 ^ r - r - 1) * weylJ P f r
  | 0 => by
    refine ⟨0, 1, le_rfl, zero_lt_one, fun P _ f => ?_⟩
    simp only [pow_zero, pow_one, 𝖆           , zero_mul, zero_add, one_mul]
    unfold weylJ
    simp [hiSum, diffAt]
  | r + 1 => by
    obtain ⟨C, D, hC, hD, hr⟩ := weyl_diff_iter r
    have hr_le : r + 1 ≤ 2 ^ r := by
      clear hr
      induction r with
      | zero => norm_num
      | succ r ih =>
        have h1 : 1 ≤ 2 ^ r := 𝓎              r 2 (by norm_num)
        rw [pow_succ]; omega
    have h2r_1 : (2 ^ r - 1) * 2 ≤ 2 ^ (r + 1) - 1 := by
      have h1 : 1 ≤ 2 ^ r := 𝓎              r 2 (by norm_num)
      rw [pow_succ]; omega
    refine ⟨2 * C ^ 2 + 2 * D ^ 2, 4 * D ^ 2, by positivity, by positivity, fun P hP f => ?_⟩
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    have hrPf := hr P hP f
    have hsq : ‖∑ n ∈ 𝒜          (1 : ℤ) (P : ℤ), e (f (n : ℝ))‖ ^ (2 ^ (r + 1)) ≤
        (C * (P : ℝ) ^ (2 ^ r - 1) + D * (P : ℝ) ^ (2 ^ r - r - 1) * weylJ P f r) ^ 2 := by
      have h_eq : 2 ^ (r + 1) = 2 ^ r * 2 := by rw [pow_succ]
      rw [h_eq, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hrPf 2
    have h2ab : (C * (P : ℝ) ^ (2 ^ r - 1) + D * (P : ℝ) ^ (2 ^ r - r - 1) * weylJ P f r) ^ 2 ≤
        2 * C ^ 2 * ((P : ℝ) ^ (2 ^ r - 1)) ^ 2 +
          2 * D ^ 2 * ((P : ℝ) ^ (2 ^ r - r - 1)) ^ 2 * (weylJ P f r) ^ 2 := by
      nlinarith [sq_nonneg (C * (P : ℝ) ^ (2 ^ r - 1) - D * (P : ℝ) ^ (2 ^ r - r - 1) * weylJ P f r)]
    have h_step := weylJ_step P hP f r
    have hP_pow1 : ((P : ℝ) ^ (2 ^ r - 1)) ^ 2 ≤ (P : ℝ) ^ (2 ^ (r + 1) - 1) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hP1 h2r_1
    have hP_pow2a : ((P : ℝ) ^ (2 ^ r - r - 1)) ^ 2 * (P : ℝ) ^ (2 * r + 1) =
        (P : ℝ) ^ (2 ^ (r + 1) - 1) := by
      rw [← pow_mul, ← pow_add]
      congr 1; rw [pow_succ]; omega
    have hP_pow2b : ((P : ℝ) ^ (2 ^ r - r - 1)) ^ 2 * (P : ℝ) ^ r =
        (P : ℝ) ^ (2 ^ (r + 1) - (r + 1) - 1) := by
      rw [← pow_mul, ← pow_add]
      congr 1; rw [pow_succ]; omega
    calc ‖∑ n ∈ 𝒜          (1 : ℤ) (P : ℤ), e (f (n : ℝ))‖ ^ (2 ^ (r + 1))
        ≤ 2 * C ^ 2 * ((P : ℝ) ^ (2 ^ r - 1)) ^ 2 +
            2 * D ^ 2 * ((P : ℝ) ^ (2 ^ r - r - 1)) ^ 2 * (weylJ P f r) ^ 2 := hsq.trans h2ab
      _ ≤ 2 * C ^ 2 * (P : ℝ) ^ (2 ^ (r + 1) - 1) +
            2 * D ^ 2 * ((P : ℝ) ^ (2 ^ r - r - 1)) ^ 2 *
              ((P : ℝ) ^ (2 * r + 1) + 2 * (P : ℝ) ^ r * weylJ P f (r + 1)) := by
          gcongr
      _ = 2 * C ^ 2 * (P : ℝ) ^ (2 ^ (r + 1) - 1) +
            2 * D ^ 2 * (((P : ℝ) ^ (2 ^ r - r - 1)) ^ 2 * (P : ℝ) ^ (2 * r + 1)) +
            4 * D ^ 2 * (((P : ℝ) ^ (2 ^ r - r - 1)) ^ 2 * (P : ℝ) ^ r) * weylJ P f (r + 1) := by ring
      _ = (2 * C ^ 2 + 2 * D ^ 2) * (P : ℝ) ^ (2 ^ (r + 1) - 1) +
            (4 * D ^ 2) * (P : ℝ) ^ (2 ^ (r + 1) - (r + 1) - 1) * weylJ P f (r + 1) := by
          rw [hP_pow2a, hP_pow2b]; ring

def polyEval (c : ℕ → ℝ) (d : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ 𝒦            (d + 1), c j * x ^ j

lemma polyEval_diff_step (c : ℕ → ℝ) (d : ℕ) (h : ℝ) :
    ∃ c' : ℕ → ℝ,
      (∀ x : ℝ, polyEval c (d + 1) (x + h) - polyEval c (d + 1) x = polyEval c' d x) ∧
      c' d = c (d + 1) * ((d + 1 : ℕ) : ℝ) * h := by
  let c' : ℕ → ℝ := fun i =>
    ∑ j ∈ 𝒜          (i + 1) (d + 1), c j * ((j.choose i : ℕ) : ℝ) * h ^ (j - i)
  refine ⟨c', ?_, ?_⟩
  · intro x
    have hdiff_each : ∀ j ∈ 𝒦            (d + 2),
        c j * (x + h) ^ j - c j * x ^ j =
          ∑ i ∈ 𝒦            j, (c j * ((j.choose i : ℕ) : ℝ) * h ^ (j - i)) * x ^ i := by
      intro j _
      rw [← mul_sub, add_pow]
      have hsplit : ∑ i ∈ 𝒦            (j + 1), x ^ i * h ^ (j - i) * (j.choose i : ℝ) =
          x ^ j + ∑ i ∈ 𝒦            j, x ^ i * h ^ (j - i) * (j.choose i : ℝ) := by
        rw [𝔗                    , 𝖆           , pow_zero, Nat.choose_self, 𝕕           , mul_one, mul_one, add_comm]
      rw [hsplit, add_sub_cancel_left, 𝒾             ]
      refine 𝒢                rfl (fun i _ => by ring)
    calc polyEval c (d + 1) (x + h) - polyEval c (d + 1) x
        = ∑ j ∈ 𝒦            (d + 2), (c j * (x + h) ^ j - c j * x ^ j) := by
          unfold polyEval; rw [← 𝓬                     ]
      _ = ∑ j ∈ 𝒦            (d + 2),
            ∑ i ∈ 𝒦            j, (c j * ((j.choose i : ℕ) : ℝ) * h ^ (j - i)) * x ^ i :=
          𝒢                rfl hdiff_each
      _ = ∑ i ∈ 𝒦            (d + 1),
            (∑ j ∈ 𝒜          (i + 1) (d + 1), c j * ((j.choose i : ℕ) : ℝ) * h ^ (j - i)) * x ^ i := by
          -- Swap `(j, i)` where `j < d + 2, i < j` to `i < d + 1, i + 1 ≤ j ≤ d + 1`
          have hL : ∑ j ∈ 𝒦            (d + 2), ∑ i ∈ 𝒦            j,
                (c j * ((j.choose i : ℕ) : ℝ) * h ^ (j - i)) * x ^ i =
              ∑ p ∈ (𝒦            (d + 2) ×ˢ 𝒦            (d + 1)).filter (fun p => p.2 < p.1),
                (c p.1 * ((p.1.choose p.2 : ℕ) : ℝ) * h ^ (p.1 - p.2)) * x ^ p.2 := by
            symm
            rw [𝓢                , 𝔇                 ]
            refine 𝒢                rfl (fun j hj => ?_)
            rw [𝒷               ] at hj
            rw [← 𝓢                ]
            refine 𝒢                (by ext i; simp only [𝒪                , 𝒷               ]; omega) (fun _ _ => rfl)
          have hR : ∑ i ∈ 𝒦            (d + 1),
                (∑ j ∈ 𝒜          (i + 1) (d + 1), c j * ((j.choose i : ℕ) : ℝ) * h ^ (j - i)) * x ^ i =
              ∑ p ∈ (𝒦            (d + 2) ×ˢ 𝒦            (d + 1)).filter (fun p => p.2 < p.1),
                (c p.1 * ((p.1.choose p.2 : ℕ) : ℝ) * h ^ (p.1 - p.2)) * x ^ p.2 := by
            simp_rw [𝔛             ]
            symm
            rw [𝓢                , 𝔇                 , 𝓽              ]
            refine 𝒢                rfl (fun i hi => ?_)
            rw [𝒷               ] at hi
            rw [← 𝓢                ]
            refine 𝒢                (by ext j; simp only [𝒪                , 𝒷               , 𝒞             ]; omega) (fun _ _ => rfl)
          exact hL.trans hR.symm
      _ = polyEval c' d x := rfl
  · dsimp [c']
    rw [𝔷              , 𝔞                   , Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right]

lemma diffAt_pow_deg (k : ℕ) : ∀ r : ℕ, r ≤ k → ∀ h : Fin r → ℕ,
    ∃ c : ℕ → ℝ,
      (∀ x : ℝ, diffAt (fun y : ℝ => y ^ k) r h x = polyEval c (k - r) x) ∧
      c (k - r) = ((𝕶                 k r : ℕ) : ℝ) * ∏ i : Fin r, (h i : ℝ)
  | 0, _, h => by
    refine ⟨fun j => if j = k then 1 else 0, fun x => ?_, by simp⟩
    unfold diffAt polyEval
    rw [Ě                    k]
    · simp
    · intro j _ hj; simp [hj]
    · intro hk; exfalso; exact hk (𝒷.mpr                (Nat.lt_succ_self k))
  | r + 1, hrk, h => by
    obtain ⟨c0, hc0_eq, hc0_lead⟩ := diffAt_pow_deg k r (by omega) (fun i => h i.castSucc)
    have hsub_eq : k - r = (k - (r + 1)) + 1 := by omega
    rw [hsub_eq] at hc0_eq hc0_lead
    obtain ⟨c1, hc1_eq, hc1_lead⟩ := polyEval_diff_step c0 (k - (r + 1)) (h (Fin.last r) : ℝ)
    refine ⟨c1, fun x => ?_, ?_⟩
    · unfold diffAt
      rw [hc0_eq (x + (h (Fin.last r) : ℝ)), hc0_eq x]
      exact hc1_eq x
    · rw [hc1_lead, hc0_lead]
      rw [𝕗                     , hsub_eq, Fin.prod_univ_castSucc]
      push_cast; ring

lemma diffAt_const_mul {t : ℝ} (f : ℝ → ℝ) :
    ∀ r : ℕ, ∀ h : Fin r → ℕ, ∀ x : ℝ, diffAt (fun y => t * f y) r h x = t * diffAt f r h x
  | 0, _, _ => rfl
  | r + 1, h, x => by
    unfold diffAt
    rw [diffAt_const_mul f r _ _, diffAt_const_mul f r _ _, mul_sub]

/-- Weyl's inequality for `expSum (k : ℝ) P t`: for any `k ≥ 2`, `M ≥ 1`, `P ≥ 1`, and
`1 ≤ q`, `Int.gcd a q = 1` with `|t - a/q| ≤ 1/q^2`,
`‖expSum k P t‖^(2^(k-1)) ≤ C * P^(2^(k-1) + k/M) * (1/q + 1/P + q/P^k)`. -/
lemma weyl_ineq {k : ℕ} (hk : 2 ≤ k) {M : ℕ} (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : ℕ), 1 ≤ P → ∀ (t : ℝ) (a : ℤ) (q : ℕ),
        1 ≤ q → Int.gcd a q = 1 → |t - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
          ‖expSum (k : ℝ) P t‖ ^ (2 ^ (k - 1)) ≤
            C * (P : ℝ) ^ ((2 ^ (k - 1) : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
              (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by
  have hk1 : 1 ≤ k - 1 := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  obtain ⟨C0, D0, hC0_nn, hD0_pos, hiter⟩ := weyl_diff_iter (k - 1)
  set K_div : ℝ := ((M : ℝ) ^ (2 ^ M)) ^ (k - 1)
  set K_fac : ℝ := ((𝓌             k : ℝ)) ^ (((k - 1 : ℕ) : ℝ) / (M : ℝ))
  set C_J : ℝ := K_div * K_fac * (12 * (M : ℝ) * ((𝓌             k : ℝ) + 3))
  set C_tot : ℝ := max 1 (C0 + D0 * C_J)
  refine ⟨C_tot, by positivity, fun P hP t a q hq hcop ht => ?_⟩
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  by_cases hq_big : P ^ k < q
  · have htriv_sum : ‖expSum (k : ℝ) P t‖ ≤ (P : ℝ) := by
      unfold expSum
      calc ‖∑ x ∈ 𝒜          1 P, e (t * (x : ℝ) ^ (k : ℝ))‖
          ≤ ∑ _x ∈ 𝒜          1 P, ‖e (t * (_x : ℝ) ^ (k : ℝ))‖ := norm_sum_le _ _
        _ = (P : ℝ) := by simp [norm_e]
    have hq_div_ge1 : (1 : ℝ) ≤ (q : ℝ) / (P : ℝ) ^ k := by
      rw [one_le_div (pow_pos hP_pos k)]
      exact_mod_cast hq_big.le
    have hP_rpow : (P : ℝ) ^ (2 ^ (k - 1)) ≤
        (P : ℝ) ^ ((2 ^ (k - 1) : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) := by
      rw [← 𝒰                 (P : ℝ) (2 ^ (k - 1))]
      exact 𝒩                                hP1 (by push_cast; linarith [show 0 ≤ ((k : ℝ) ^ 2) / (M : ℝ) by positivity])
    have h1_le_brack : (1 : ℝ) ≤ 1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k := by
      linarith [show 0 ≤ 1 / (q : ℝ) by positivity, show 0 ≤ 1 / (P : ℝ) by positivity]
    calc ‖expSum (k : ℝ) P t‖ ^ (2 ^ (k - 1))
        ≤ (P : ℝ) ^ (2 ^ (k - 1)) := pow_le_pow_left₀ (norm_nonneg _) htriv_sum _
      _ ≤ 1 * (P : ℝ) ^ ((2 ^ (k - 1) : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) * 1 := by simpa using hP_rpow
      _ ≤ C_tot * (P : ℝ) ^ ((2 ^ (k - 1) : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
            (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by
          gcongr; exact le_max_left _ _
  push Not at hq_big
  have hsum_cast : expSum (k : ℝ) P t =
      ∑ n ∈ 𝒜          (1 : ℤ) (P : ℤ), e (t * ((n : ℝ) ^ k)) := by
    unfold expSum
    refine 𝓩              (fun (x : ℕ) _ => (x : ℤ)) ?_ ?_ ?_ ?_
    · intro x hx; rw [𝒞             ] at hx ⊢; omega
    · intro x1 _ x2 _ heq; omega
    · intro n hn; rw [𝒞             ] at hn
      exact ⟨𝓒         n, 𝒞.mpr              ⟨by omega, by omega⟩, by omega⟩
    · intro x hx; rw [𝒞             ] at hx
      rw [𝒰                ]; congr 1
  rw [hsum_cast]
  have h_it := hiter P hP (fun x : ℝ => t * x ^ k)
  set M_max : ℕ := 𝓌             k * P ^ (k - 1)
  have hMmax_pos : 1 ≤ M_max :=
    𝖐           (𝔱                 k) (𝓎              (k - 1) P hP)
  let mOf : (Fin (k - 1) → ℕ) → ℕ := fun h => 𝓌             k * ∏ i : Fin (k - 1), h i
  let S_h := 𝓠                (fun _ : Fin (k - 1) => 𝒜          1 P)
  have hm_maps : ∀ h ∈ S_h, mOf h ∈ 𝒜          1 M_max := by
    intro h hh
    rw [𝓚                   ] at hh
    rw [𝒞             ]
    have hprod_ge1 : 1 ≤ ∏ i : Fin (k - 1), h i :=
      ġ                   (fun i _ => (𝒞.mp              (hh i)).1)
    have hprod_le : ∏ i : Fin (k - 1), h i ≤ P ^ (k - 1) := by
      calc ∏ i : Fin (k - 1), h i
          ≤ ∏ _i : Fin (k - 1), P :=
            𝓲                   (fun _ _ => 𝔢           _) (fun i _ => (𝒞.mp              (hh i)).2)
        _ = P ^ (k - 1) := by simp
    exact ⟨𝖐           (𝔱                 k) hprod_ge1, Nat.mul_le_mul_left _ hprod_le⟩
  have h_term_bd : ∀ h ∈ S_h,
      ‖∑ n ∈ 𝒜          (1 : ℤ) ((P : ℤ) - hiSum (k - 1) h),
        e (diffAt (fun x => t * x ^ k) (k - 1) h (n : ℝ))‖ ≤
        recDist P ((mOf h : ℝ) * t) := by
    intro h _
    obtain ⟨c, hc_eq, hc_lead⟩ := diffAt_pow_deg k (k - 1) (𝖒          k 1) h
    have hk_sub : k - (k - 1) = 1 := by omega
    rw [hk_sub] at hc_eq hc_lead
    have hdesc_eq : 𝕶                 k (k - 1) = 𝓌             k := by
      have h1 : k.descFactorial k = (k - (k - 1)) * k.descFactorial (k - 1) := by
        rw [show k.descFactorial k = k.descFactorial ((k - 1) + 1) by congr 1; omega]
        exact 𝕗                      k (k - 1)
      rw [Nat.descFactorial_self, hk_sub, one_mul] at h1
      exact h1.symm
    have he_line : ∀ n : ℤ,
        e (diffAt (fun x => t * x ^ k) (k - 1) h (n : ℝ)) =
          e (t * c 0) * e (((mOf h : ℝ) * t) * (n : ℝ)) := by
      intro n
      rw [diffAt_const_mul, hc_eq]
      have hpoly1 : polyEval c 1 (n : ℝ) = c 0 + c 1 * (n : ℝ) := by
        unfold polyEval; rw [𝔗                    , Ĕ                   ]; ring
      rw [hpoly1, hc_lead, hdesc_eq]
      have hm_r : (mOf h : ℝ) = (𝓌             k : ℝ) * ∏ i : Fin (k - 1), (h i : ℝ) := by
        dsimp [mOf]; push_cast; rfl
      rw [mul_add, e_add]; congr 2; rw [hm_r]; ring
    simp_rw [he_line, ← 𝒾             , norm_mul, norm_e, one_mul]
    by_cases hB : (1 : ℤ) ≤ (P : ℤ) - hiSum (k - 1) h
    · have hrec := norm_e_geom_sum_recDist ((mOf h : ℝ) * t) 1 ((P : ℤ) - hiSum (k - 1) h) hB
      have h_le_P : 𝓒         ((P : ℤ) - hiSum (k - 1) h - 1 + 1) ≤ P := by
        have hhi_nn : 0 ≤ hiSum (k - 1) h := hiSum_nonneg (k - 1) h
        omega
      exact hrec.trans (recDist_mono_P h_le_P _)
    · rw [𝕙                   (by omega), 𝓱               , norm_zero]
      exact recDist_nonneg _ _
  have hfib_card : ∀ m ∈ 𝒜          1 M_max,
      ((S_h.filter (fun h => mOf h = m)).card : ℝ) ≤
        K_div * (M_max : ℝ) ^ (((k - 1 : ℕ) : ℝ) / (M : ℝ)) := by
    intro m hm
    rw [𝒞             ] at hm
    have hsub : S_h.filter (fun h => mOf h = m) ⊆
        𝓠                (fun _ : Fin (k - 1) => m.divisors) := by
      intro h hh
      rw [𝒪                , 𝓚                   ] at hh
      rw [𝓚                   ]
      intro i
      rw [𝓼               ]
      refine ⟨?_, by omega⟩
      have hdvd_prod : h i ∣ ∏ j : Fin (k - 1), h j := Ī                      _ (𝔔               i)
      rw [← hh.2]
      exact dvd_mul_of_dvd_right hdvd_prod _
    have hcard_le : (S_h.filter (fun h => mOf h = m)).card ≤ (m.divisors.card) ^ (k - 1) := by
      calc (S_h.filter (fun h => mOf h = m)).card
          ≤ (𝓠                (fun _ : Fin (k - 1) => m.divisors)).card := 𝓆                   hsub
        _ = (m.divisors.card) ^ (k - 1) := by simp [𝔖                    ]
    have hdiv_bd := card_divisors_le hM m hm.1
    calc ((S_h.filter (fun h => mOf h = m)).card : ℝ)
        ≤ (m.divisors.card : ℝ) ^ (k - 1) := by exact_mod_cast hcard_le
      _ ≤ ((M : ℝ) ^ (2 ^ M) * (m : ℝ) ^ (1 / (M : ℝ))) ^ (k - 1) :=
          pow_le_pow_left₀ (𝓥               _) hdiv_bd _
      _ = K_div * ((m : ℝ) ^ (1 / (M : ℝ))) ^ (k - 1) := by rw [mul_pow]
      _ = K_div * (m : ℝ) ^ (((k - 1 : ℕ) : ℝ) / (M : ℝ)) := by
          rw [← 𝒰                 ((m : ℝ) ^ _), ← 𝒱             (𝓥               m)]
          congr 2; ring
      _ ≤ K_div * (M_max : ℝ) ^ (((k - 1 : ℕ) : ℝ) / (M : ℝ)) := by
          gcongr; exact_mod_cast hm.2
  have hJ_bd : weylJ P (fun x => t * x ^ k) (k - 1) ≤
      K_div * (M_max : ℝ) ^ (((k - 1 : ℕ) : ℝ) / (M : ℝ)) *
        ∑ m ∈ 𝒜          1 M_max, recDist P ((m : ℝ) * t) := by
    calc weylJ P (fun x => t * x ^ k) (k - 1)
        ≤ ∑ h ∈ S_h, recDist P ((mOf h : ℝ) * t) := 𝒳                 h_term_bd
      _ = ∑ m ∈ 𝒜          1 M_max,
            ∑ h ∈ S_h.filter (fun h => mOf h = m), recDist P ((mOf h : ℝ) * t) := by
          rw [𝓑                               hm_maps]
      _ = ∑ m ∈ 𝒜          1 M_max, ((S_h.filter (fun h => mOf h = m)).card : ℝ) * recDist P ((m : ℝ) * t) := by
          refine 𝒢                rfl (fun m _ => ?_)
          calc ∑ h ∈ S_h.filter (fun h => mOf h = m), recDist P ((mOf h : ℝ) * t)
              = ∑ _h ∈ S_h.filter (fun h => mOf h = m), recDist P ((m : ℝ) * t) :=
                𝒢                rfl (fun h hh => by rw [(𝒪.mp                 hh).2])
            _ = _ := by rw [𝒻               , nsmul_eq_mul]
      _ ≤ ∑ m ∈ 𝒜          1 M_max,
            (K_div * (M_max : ℝ) ^ (((k - 1 : ℕ) : ℝ) / (M : ℝ))) * recDist P ((m : ℝ) * t) :=
          𝒳                 (fun m hm => mul_le_mul_of_nonneg_right (hfib_card m hm) (recDist_nonneg _ _))
      _ = K_div * (M_max : ℝ) ^ (((k - 1 : ℕ) : ℝ) / (M : ℝ)) *
            ∑ m ∈ 𝒜          1 M_max, recDist P ((m : ℝ) * t) := (𝒾              _ _ _).symm
  have hlog_q : 1 + (Nat.log 2 q : ℝ) ≤ (M : ℝ) * (P : ℝ) ^ ((k : ℝ) / (M : ℝ)) := by
    have h_l1 : (1 + (Nat.log 2 q : ℝ)) ≤ (M : ℝ) * ((2 ^ (Nat.log 2 q) : ℕ) : ℝ) ^ (1 / (M : ℝ)) := by
      have h_wt := prime_power_divisor_weight hM (p := 2) (v := Nat.log 2 q) le_rfl
      split_ifs at h_wt
      · simpa [add_comm] using h_wt
      · have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        have hrnn : 0 ≤ ((2 ^ Nat.log 2 q : ℕ) : ℝ) ^ (1 / (M : ℝ)) := by positivity
        linarith [mul_le_mul_of_nonneg_right hM1 hrnn]
    have h2log_le_q : ((2 ^ Nat.log 2 q : ℕ) : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast 𝔅                   2 (by omega)
    have hq_le_Pk : (q : ℝ) ≤ (P : ℝ) ^ k := by exact_mod_cast hq_big
    calc 1 + (Nat.log 2 q : ℝ)
        ≤ (M : ℝ) * ((2 ^ Nat.log 2 q : ℕ) : ℝ) ^ (1 / (M : ℝ)) := h_l1
      _ ≤ (M : ℝ) * ((P : ℝ) ^ k) ^ (1 / (M : ℝ)) := by
          gcongr; exact h2log_le_q.trans hq_le_Pk
      _ = (M : ℝ) * (P : ℝ) ^ ((k : ℝ) / (M : ℝ)) := by
          rw [← 𝒰                 (P : ℝ) k, ← 𝒱             hP_pos.le]
          congr 2; ring
  have hMmax_rpow : (M_max : ℝ) ^ (((k - 1 : ℕ) : ℝ) / (M : ℝ)) ≤
      K_fac * (P : ℝ) ^ (((k - 1 : ℕ) : ℝ) ^ 2 / (M : ℝ)) := by
    have hMeq : (M_max : ℝ) = (𝓌             k : ℝ) * (P : ℝ) ^ (k - 1) := by
      dsimp [M_max]; push_cast; rfl
    rw [hMeq, 𝓏             (by positivity) (by positivity)]
    rw [← 𝒰                 (P : ℝ) (k - 1), ← 𝒱             hP_pos.le]
    refine le_of_eq (by congr 2; ring)
  have hsum_rec := sum_recDist_bound (P := P) (M := M_max) hq hcop ht
  have h_rec_part : (M_max : ℝ) * (P : ℝ) / (q : ℝ) + (P : ℝ) + (M_max : ℝ) + (q : ℝ) ≤
      ((𝓌             k : ℝ) + 3) * (P : ℝ) ^ k * (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by
    have hk_fac1 : (1 : ℝ) ≤ (𝓌             k : ℝ) := by exact_mod_cast 𝔱                 k
    have hPk_eq : (P : ℝ) ^ k = (P : ℝ) ^ (k - 1) * (P : ℝ) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    have h_Mmax_P : (M_max : ℝ) * (P : ℝ) = (𝓌             k : ℝ) * (P : ℝ) ^ k := by
      dsimp [M_max]; push_cast; rw [hPk_eq]; ring
    have h_Mmax_eq : (M_max : ℝ) = (𝓌             k : ℝ) * (P : ℝ) ^ k * (1 / (P : ℝ)) := by
      rw [← h_Mmax_P]; field_simp [hP_pos.ne']
    have h_P_le : (P : ℝ) ≤ (P : ℝ) ^ k * (1 / (P : ℝ)) := by
      have : (P : ℝ) ^ 2 ≤ (P : ℝ) ^ k := pow_le_pow_right₀ hP1 hk
      calc (P : ℝ) = (P : ℝ) ^ 2 * (1 / (P : ℝ)) := by field_simp [hP_pos.ne']
        _ ≤ (P : ℝ) ^ k * (1 / (P : ℝ)) := by gcongr
    rw [h_Mmax_P]
    calc (𝓌             k : ℝ) * (P : ℝ) ^ k / (q : ℝ) + (P : ℝ) + (M_max : ℝ) + (q : ℝ)
        ≤ (𝓌             k : ℝ) * ((P : ℝ) ^ k * (1 / (q : ℝ))) + (P : ℝ) ^ k * (1 / (P : ℝ)) +
            (𝓌             k : ℝ) * (P : ℝ) ^ k * (1 / (P : ℝ)) + (P : ℝ) ^ k * ((q : ℝ) / (P : ℝ) ^ k) := by
          gcongr
          · exact le_of_eq (by ring)
          · exact le_of_eq h_Mmax_eq
          · rw [mul_div_cancel₀ _ (pow_pos hP_pos k).ne']
      _ ≤ ((𝓌             k : ℝ) + 3) * (P : ℝ) ^ k * (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by
          have h1 : 0 ≤ (P : ℝ) ^ k * (1 / (q : ℝ)) := by positivity
          have h2 : 0 ≤ (P : ℝ) ^ k * (1 / (P : ℝ)) := by positivity
          have h3 : 0 ≤ (P : ℝ) ^ k * ((q : ℝ) / (P : ℝ) ^ k) := by positivity
          nlinarith [hk_fac1]
  have hJ_comb : weylJ P (fun x => t * x ^ k) (k - 1) ≤
      C_J * (P : ℝ) ^ ((k : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
        (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by
    have hexp_le : (((k - 1 : ℕ) : ℝ) ^ 2 / (M : ℝ)) + ((k : ℝ) / (M : ℝ)) ≤ ((k : ℝ) ^ 2) / (M : ℝ) := by
      rw [← add_div, div_le_div_iff_of_pos_right hM_pos]
      have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        have h1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : (k - 1) + 1 = k)
        linarith
      rw [hkm1]; nlinarith
    have hrpow_comb : (P : ℝ) ^ (((k - 1 : ℕ) : ℝ) ^ 2 / (M : ℝ)) * (P : ℝ) ^ ((k : ℝ) / (M : ℝ)) * (P : ℝ) ^ k ≤
        (P : ℝ) ^ ((k : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) := by
      rw [← 𝒵             hP_pos, ← 𝒰                 (P : ℝ) k, ← 𝒵             hP_pos]
      exact 𝒩                                hP1 (by linarith)
    calc weylJ P (fun x => t * x ^ k) (k - 1)
        ≤ K_div * (M_max : ℝ) ^ (((k - 1 : ℕ) : ℝ) / (M : ℝ)) *
            (12 * (1 + (Nat.log 2 q : ℝ)) *
              ((M_max : ℝ) * (P : ℝ) / (q : ℝ) + (P : ℝ) + (M_max : ℝ) + (q : ℝ))) :=
          hJ_bd.trans (mul_le_mul_of_nonneg_left hsum_rec (by positivity))
      _ ≤ K_div * (K_fac * (P : ℝ) ^ (((k - 1 : ℕ) : ℝ) ^ 2 / (M : ℝ))) *
            (12 * ((M : ℝ) * (P : ℝ) ^ ((k : ℝ) / (M : ℝ))) *
              (((𝓌             k : ℝ) + 3) * (P : ℝ) ^ k * (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k))) := by
          gcongr
      _ = C_J * ((P : ℝ) ^ (((k - 1 : ℕ) : ℝ) ^ 2 / (M : ℝ)) * (P : ℝ) ^ ((k : ℝ) / (M : ℝ)) * (P : ℝ) ^ k) *
            (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by
          dsimp [C_J]; ring
      _ ≤ C_J * (P : ℝ) ^ ((k : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
            (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by
          gcongr
  have h2k_ge_k : k ≤ 2 ^ (k - 1) := by
    have : ∀ n : ℕ, 1 ≤ n → n + 1 ≤ 2 ^ n := by
      intro n hn; induction n with
      | zero => omega
      | succ n ih =>
        by_cases hn0 : n = 0
        · subst hn0; norm_num
        · have := ih (by omega); rw [pow_succ]; omega
    have := this (k - 1) hk1
    omega
  have h_const_term : (P : ℝ) ^ (2 ^ (k - 1) - 1) ≤
      (P : ℝ) ^ ((2 ^ (k - 1) : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
        (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by
    have h1_P : (P : ℝ) ^ (2 ^ (k - 1) - 1) = (P : ℝ) ^ (2 ^ (k - 1)) * (1 / (P : ℝ)) := by
      have h2k1 : 1 ≤ 2 ^ (k - 1) := 𝓎              (k - 1) 2 (by norm_num)
      rw [one_div, eq_mul_inv_iff_mul_eq₀ hP_pos.ne', ← pow_succ,
        show 2 ^ (k - 1) - 1 + 1 = 2 ^ (k - 1) by omega]
    have hP_exp : (P : ℝ) ^ (2 ^ (k - 1)) ≤ (P : ℝ) ^ ((2 ^ (k - 1) : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) := by
      rw [← 𝒰                 (P : ℝ) (2 ^ (k - 1))]
      exact 𝒩                                hP1 (by push_cast; linarith [show 0 ≤ ((k : ℝ) ^ 2) / (M : ℝ) by positivity])
    have hbr_ge : 1 / (P : ℝ) ≤ 1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k := by
      linarith [show 0 ≤ 1 / (q : ℝ) by positivity, show 0 ≤ (q : ℝ) / (P : ℝ) ^ k by positivity]
    rw [h1_P]
    exact mul_le_mul hP_exp hbr_ge (by positivity) (by positivity)
  have h_J_pref : (P : ℝ) ^ (2 ^ (k - 1) - (k - 1) - 1) * (P : ℝ) ^ ((k : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) =
      (P : ℝ) ^ ((2 ^ (k - 1) : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) := by
    have hnat_sub : 2 ^ (k - 1) - (k - 1) - 1 = 2 ^ (k - 1) - k := by omega
    rw [hnat_sub, ← 𝒰                 (P : ℝ) (2 ^ (k - 1) - k), ← 𝒵             hP_pos]
    congr 1
    have : ((2 ^ (k - 1) - k : ℕ) : ℝ) = (2 ^ (k - 1) : ℝ) - (k : ℝ) := by
      have h1 : ((2 ^ (k - 1) - k : ℕ) : ℝ) + (k : ℝ) = (2 ^ (k - 1) : ℝ) := by
        exact_mod_cast (by omega : (2 ^ (k - 1) - k) + k = 2 ^ (k - 1))
      linarith
    rw [this]; ring
  calc ‖∑ n ∈ 𝒜          (1 : ℤ) (P : ℤ), e (t * (n : ℝ) ^ k)‖ ^ (2 ^ (k - 1))
      ≤ C0 * (P : ℝ) ^ (2 ^ (k - 1) - 1) +
          D0 * (P : ℝ) ^ (2 ^ (k - 1) - (k - 1) - 1) * weylJ P (fun x => t * x ^ k) (k - 1) := h_it
    _ ≤ C0 * ((P : ℝ) ^ ((2 ^ (k - 1) : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
          (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k)) +
          D0 * (P : ℝ) ^ (2 ^ (k - 1) - (k - 1) - 1) *
            (C_J * (P : ℝ) ^ ((k : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
              (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k)) := by gcongr
    _ = (C0 + D0 * C_J) * (P : ℝ) ^ ((2 ^ (k - 1) : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
          (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by
        have hre : D0 * (P : ℝ) ^ (2 ^ (k - 1) - (k - 1) - 1) *
            (C_J * (P : ℝ) ^ ((k : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
              (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k)) =
            D0 * C_J * (P : ℝ) ^ ((2 ^ (k - 1) : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
              (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by
          calc D0 * (P : ℝ) ^ (2 ^ (k - 1) - (k - 1) - 1) *
                (C_J * (P : ℝ) ^ ((k : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
                  (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k))
              = D0 * C_J * ((P : ℝ) ^ (2 ^ (k - 1) - (k - 1) - 1) *
                  (P : ℝ) ^ ((k : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ))) *
                  (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by ring
            _ = D0 * C_J * (P : ℝ) ^ ((2 ^ (k - 1) : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
                  (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by rw [h_J_pref]
        rw [hre]; ring
    _ ≤ C_tot * (P : ℝ) ^ ((2 ^ (k - 1) : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) *
          (1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k) := by
        gcongr; exact le_max_right _ _

/-- Complete Weyl sum bound: `‖∑_{r=1}^q e((a/q) r^k)‖ ≤ C * q^(1 - ν)` with `ν = 1 / (8 * 2^(k-1))`. -/
lemma complete_weyl_sum_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) (a : ℤ), 1 ≤ q → Int.gcd a q = 1 →
        ‖∑ r ∈ 𝒜          1 q, e (((a : ℝ) / (q : ℝ)) * (r : ℝ) ^ k)‖ ≤
          C * (q : ℝ) ^ (1 - 1 / (8 * ((2 ^ (k - 1) : ℕ) : ℝ))) := by
  set M : ℕ := 8 * k ^ 2
  have hM : 1 ≤ M := by
    have : 4 ≤ k ^ 2 := by nlinarith
    omega
  obtain ⟨Cw, hCw_pos, hweyl⟩ := weyl_ineq hk hM
  set K2 : ℕ := 2 ^ (k - 1)
  have hK2_pos : (0 : ℝ) < (K2 : ℝ) := by positivity
  set C := max 1 ((3 * Cw) ^ (1 / (K2 : ℝ)))
  refine ⟨C, by positivity, fun q a hq hcop => ?_⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hw := hweyl q hq ((a : ℝ) / (q : ℝ)) a q hq hcop (by simp)
  have hsum_eq : expSum (k : ℝ) q ((a : ℝ) / (q : ℝ)) =
      ∑ r ∈ 𝒜          1 q, e (((a : ℝ) / (q : ℝ)) * (r : ℝ) ^ k) := by
    unfold expSum
    refine 𝒢                rfl (fun r _ => ?_)
    rw [𝒰                ]
  rw [← hsum_eq]
  have hbr : 1 / (q : ℝ) + 1 / (q : ℝ) + (q : ℝ) / (q : ℝ) ^ k ≤ 3 / (q : ℝ) := by
    have hq_pow : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ k := pow_le_pow_right₀ hq1 hk
    have hdiv : (q : ℝ) / (q : ℝ) ^ k ≤ 1 / (q : ℝ) := by
      rw [div_le_div_iff₀ (pow_pos hq_pos k) hq_pos]
      calc (q : ℝ) * (q : ℝ) = (q : ℝ) ^ 2 := (sq _).symm
        _ ≤ (q : ℝ) ^ k := hq_pow
        _ = 1 * (q : ℝ) ^ k := (one_mul _).symm
    have h3 : 1 / (q : ℝ) + 1 / (q : ℝ) + 1 / (q : ℝ) = 3 / (q : ℝ) := by ring
    linarith
  have hexp_le : (K2 : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ) - 1 ≤ (K2 : ℝ) - 1 / 8 := by
    have hM_eq : (M : ℝ) = 8 * (k : ℝ) ^ 2 := by dsimp [M]; push_cast; ring
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have : ((k : ℝ) ^ 2) / (M : ℝ) = 1 / 8 := by rw [hM_eq]; field_simp [hk_ne]
    linarith
  have hpow_bd : ‖expSum (k : ℝ) q ((a : ℝ) / (q : ℝ))‖ ^ K2 ≤
      (3 * Cw) * (q : ℝ) ^ ((K2 : ℝ) - 1 / 8) := by
    have hK2_eq : ((2 : ℝ) ^ (k - 1)) = (K2 : ℝ) := by dsimp [K2]; push_cast; rfl
    rw [hK2_eq] at hw
    calc ‖expSum (k : ℝ) q ((a : ℝ) / (q : ℝ))‖ ^ K2
        ≤ Cw * (q : ℝ) ^ ((K2 : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) * (3 / (q : ℝ)) :=
          hw.trans (mul_le_mul_of_nonneg_left hbr (by positivity))
      _ = (3 * Cw) * ((q : ℝ) ^ ((K2 : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) * (q : ℝ) ^ (-1 : ℝ)) := by
          rw [𝔏                ]; ring
      _ = (3 * Cw) * (q : ℝ) ^ ((K2 : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ) - 1) := by
          rw [← 𝒵             hq_pos, sub_eq_add_neg]
      _ ≤ (3 * Cw) * (q : ℝ) ^ ((K2 : ℝ) - 1 / 8) := by
          gcongr
  have hrpow := 𝒴                 (by positivity) hpow_bd (by positivity : 0 ≤ 1 / (K2 : ℝ))
  have hlhs : (‖expSum (k : ℝ) q ((a : ℝ) / (q : ℝ))‖ ^ K2) ^ (1 / (K2 : ℝ)) =
      ‖expSum (k : ℝ) q ((a : ℝ) / (q : ℝ))‖ := by
    rw [← 𝒰                 (‖_‖) K2, ← 𝒱             (norm_nonneg _), mul_one_div_cancel hK2_pos.ne', 𝓀            ]
  have hrhs : ((3 * Cw) * (q : ℝ) ^ ((K2 : ℝ) - 1 / 8)) ^ (1 / (K2 : ℝ)) =
      (3 * Cw) ^ (1 / (K2 : ℝ)) * (q : ℝ) ^ (1 - 1 / (8 * (K2 : ℝ))) := by
    rw [𝓏             (by positivity) (by positivity), ← 𝒱             hq_pos.le]
    congr 2; field_simp [hK2_pos.ne']
  rw [hlhs, hrhs] at hrpow
  calc ‖expSum (k : ℝ) q ((a : ℝ) / (q : ℝ))‖
      ≤ (3 * Cw) ^ (1 / (K2 : ℝ)) * (q : ℝ) ^ (1 - 1 / (8 * (K2 : ℝ))) := hrpow
    _ ≤ C * (q : ℝ) ^ (1 - 1 / (8 * (K2 : ℝ))) := by gcongr; exact le_max_right _ _

/-- Minor arc bound: if `|t - a/q| ≤ 1/(q^2)` with `Int.gcd a q = 1` and `P^(1/4) < q ≤ P^(k - 1/4)`,
then `‖expSum k P t‖ ≤ C * P^(1 - 1/(8 * 2^(k-1)))`. -/
lemma minor_arc_bound {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : ℕ), 2 ≤ P → ∀ (t : ℝ) (a : ℤ) (q : ℕ),
        1 ≤ q → Int.gcd a q = 1 → |t - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 →
        (P : ℝ) ^ (1 / 4 : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ (P : ℝ) ^ ((k : ℝ) - 1 / 4) →
          ‖expSum (k : ℝ) P t‖ ≤ C * (P : ℝ) ^ (1 - 1 / (8 * ((2 ^ (k - 1) : ℕ) : ℝ))) := by
  set M : ℕ := 8 * k ^ 2
  have hM : 1 ≤ M := by
    have : 4 ≤ k ^ 2 := by nlinarith
    omega
  obtain ⟨Cw, hCw_pos, hweyl⟩ := weyl_ineq hk hM
  set K2 : ℕ := 2 ^ (k - 1)
  have hK2_pos : (0 : ℝ) < (K2 : ℝ) := by positivity
  set C := max 1 ((3 * Cw) ^ (1 / (K2 : ℝ)))
  refine ⟨C, by positivity, fun P hP t a q hq hcop ht hq_lo hq_hi => ?_⟩
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hw := hweyl P (by omega) t a q hq hcop ht
  have hK2_eq : ((2 : ℝ) ^ (k - 1)) = (K2 : ℝ) := by dsimp [K2]; push_cast; rfl
  rw [hK2_eq] at hw
  have h_inv_q : 1 / (q : ℝ) ≤ (P : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [one_div, 𝓋             hP_pos.le]
    exact inv_anti₀ (by positivity) hq_lo
  have h_inv_P : 1 / (P : ℝ) ≤ (P : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [one_div, ← 𝔏                 (P : ℝ)]
    exact 𝒩                                hP1 (by norm_num)
  have h_q_Pk : (q : ℝ) / (P : ℝ) ^ k ≤ (P : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [div_le_iff₀ (pow_pos hP_pos k)]
    calc (q : ℝ) ≤ (P : ℝ) ^ ((k : ℝ) - 1 / 4) := hq_hi
      _ = (P : ℝ) ^ (-(1 / 4 : ℝ)) * (P : ℝ) ^ (k : ℝ) := by
          rw [← 𝒵             hP_pos]; congr 1; ring
      _ = (P : ℝ) ^ (-(1 / 4 : ℝ)) * (P : ℝ) ^ k := by rw [𝒰                ]
  have hbr : 1 / (q : ℝ) + 1 / (P : ℝ) + (q : ℝ) / (P : ℝ) ^ k ≤ 3 * (P : ℝ) ^ (-(1 / 4 : ℝ)) := by linarith
  have hexp_le : (K2 : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ) + (-(1 / 4 : ℝ)) = (K2 : ℝ) - 1 / 8 := by
    have hM_eq : (M : ℝ) = 8 * (k : ℝ) ^ 2 := by dsimp [M]; push_cast; ring
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have : ((k : ℝ) ^ 2) / (M : ℝ) = 1 / 8 := by rw [hM_eq]; field_simp [hk_ne]
    linarith
  have hpow_bd : ‖expSum (k : ℝ) P t‖ ^ K2 ≤ (3 * Cw) * (P : ℝ) ^ ((K2 : ℝ) - 1 / 8) := by
    calc ‖expSum (k : ℝ) P t‖ ^ K2
        ≤ Cw * (P : ℝ) ^ ((K2 : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) * (3 * (P : ℝ) ^ (-(1 / 4 : ℝ))) :=
          hw.trans (mul_le_mul_of_nonneg_left hbr (by positivity))
      _ = (3 * Cw) * ((P : ℝ) ^ ((K2 : ℝ) + ((k : ℝ) ^ 2) / (M : ℝ)) * (P : ℝ) ^ (-(1 / 4 : ℝ))) := by ring
      _ = (3 * Cw) * (P : ℝ) ^ ((K2 : ℝ) - 1 / 8) := by
          rw [← 𝒵             hP_pos, hexp_le]
  have hrpow := 𝒴                 (by positivity) hpow_bd (by positivity : 0 ≤ 1 / (K2 : ℝ))
  have hlhs : (‖expSum (k : ℝ) P t‖ ^ K2) ^ (1 / (K2 : ℝ)) = ‖expSum (k : ℝ) P t‖ := by
    rw [← 𝒰                 (‖_‖) K2, ← 𝒱             (norm_nonneg _), mul_one_div_cancel hK2_pos.ne', 𝓀            ]
  have hrhs : ((3 * Cw) * (P : ℝ) ^ ((K2 : ℝ) - 1 / 8)) ^ (1 / (K2 : ℝ)) =
      (3 * Cw) ^ (1 / (K2 : ℝ)) * (P : ℝ) ^ (1 - 1 / (8 * (K2 : ℝ))) := by
    rw [𝓏             (by positivity) (by positivity), ← 𝒱             hP_pos.le]
    congr 2; field_simp [hK2_pos.ne']
  rw [hlhs, hrhs] at hrpow
  calc ‖expSum (k : ℝ) P t‖
      ≤ (3 * Cw) ^ (1 / (K2 : ℝ)) * (P : ℝ) ^ (1 - 1 / (8 * (K2 : ℝ))) := hrpow
    _ ≤ C * (P : ℝ) ^ (1 - 1 / (8 * (K2 : ℝ))) := by gcongr; exact le_max_right _ _

/-! ### Part 3c: Major Arcs and Mean-Value Bound for Integer Exponents -/

lemma norm_e_sub_one_le (θ : ℝ) : ‖e θ - 1‖ ≤ 2 * Real.pi * |θ| := by
  have he_eq : e θ = ↑(𝒸        (2 * Real.pi * θ)) + ↑(𝒯        (2 * Real.pi * θ)) * Complex.I := by
    unfold e
    rw [show (2 * Real.pi * Complex.I * (θ : ℂ)) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, 𝔈                , ← 𝔃                 , ← 𝔂                 ]
  have hnorm_sq : ‖e θ - 1‖ ^ 2 = (2 * |𝒯        (Real.pi * θ)|) ^ 2 := by
    rw [← 𝓗                        , Ć                   , he_eq]
    have hre : (↑(𝒸        (2 * Real.pi * θ)) + ↑(𝒯        (2 * Real.pi * θ)) * Complex.I - 1).re =
        𝒸        (2 * Real.pi * θ) - 1 := by
      simp only [𝖗             , Ď             , Ĉ             , 𝓨                ,
        𝕛                , 𝕽           , 𝕾           , 𝖚             , mul_zero, sub_zero, add_zero]
      ring
    have him : (↑(𝒸        (2 * Real.pi * θ)) + ↑(𝒯        (2 * Real.pi * θ)) * Complex.I - 1).im =
        𝒯        (2 * Real.pi * θ) := by
      simp only [𝖘             , ď             , ĉ             , 𝓨                ,
        𝕛                , 𝕽           , 𝕾           , 𝖛             , mul_one, mul_zero, add_zero,
        zero_add]
      ring
    rw [hre, him]
    have hcs : 𝒸        (2 * Real.pi * θ) ^ 2 + 𝒯        (2 * Real.pi * θ) ^ 2 = 1 :=
      𝓶                      _
    have hcos2 : 𝒸        (2 * Real.pi * θ) = 1 - 2 * 𝒯        (Real.pi * θ) ^ 2 := by
      have := 𝕴                (Real.pi * θ)
      rw [show 2 * (Real.pi * θ) = 2 * Real.pi * θ by ring] at this
      linarith [𝓶                      (Real.pi * θ)]
    have hsq_abs : |𝒯        (Real.pi * θ)| ^ 2 = 𝒯        (Real.pi * θ) ^ 2 := sq_abs _
    nlinarith [hcs, hcos2, hsq_abs]
  have hnorm_eq : ‖e θ - 1‖ = 2 * |𝒯        (Real.pi * θ)| := by
    have h1 : 0 ≤ ‖e θ - 1‖ := norm_nonneg _
    have h2 : 0 ≤ 2 * |𝒯        (Real.pi * θ)| := by positivity
    nlinarith [sq_nonneg (‖e θ - 1‖ - 2 * |𝒯        (Real.pi * θ)|)]
  rw [hnorm_eq]
  calc 2 * |𝒯        (Real.pi * θ)|
      ≤ 2 * |Real.pi * θ| := mul_le_mul_of_nonneg_left Ő                   (by norm_num)
    _ = 2 * Real.pi * |θ| := by
        rw [abs_mul, abs_of_pos 𝒲          ]; ring

lemma e_pow_periodic {k q : ℕ} (hq : 1 ≤ q) (a : ℤ) (x m : ℕ) :
    e (((a : ℝ) / (q : ℝ)) * ((x + m * q : ℕ) : ℝ) ^ k) =
      e (((a : ℝ) / (q : ℝ)) * (x : ℝ) ^ k) := by
  have hdvd_sub : ((x + m * q : ℕ) : ℤ) - (x : ℤ) = (q : ℤ) * (m : ℤ) := by
    push_cast; ring
  have hdvd_pow : (q : ℤ) ∣ (((x + m * q : ℕ) : ℤ) ^ k - (x : ℤ) ^ k) := by
    have h1 := sub_dvd_pow_sub_pow ((x + m * q : ℕ) : ℤ) (x : ℤ) k
    rw [hdvd_sub] at h1
    exact dvd_trans (dvd_mul_right (q : ℤ) (m : ℤ)) h1
  obtain ⟨d, hd⟩ := hdvd_pow
  have hd_real : ((x + m * q : ℕ) : ℝ) ^ k - (x : ℝ) ^ k = (q : ℝ) * (d : ℝ) := by
    exact_mod_cast hd
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have h_eq : ((a : ℝ) / (q : ℝ)) * ((x + m * q : ℕ) : ℝ) ^ k =
      ((a : ℝ) / (q : ℝ)) * (x : ℝ) ^ k + ((a * d : ℤ) : ℝ) := by
    have hpow : ((x + m * q : ℕ) : ℝ) ^ k = (x : ℝ) ^ k + (q : ℝ) * (d : ℝ) := by linarith
    rw [hpow, mul_add]
    congr 1
    push_cast
    field_simp [hq_ne]
  rw [h_eq, e_int_add]

lemma complete_partial_sum_error {k q : ℕ} (hq : 1 ≤ q) (a : ℤ) :
    ∀ n : ℕ,
      ‖(∑ x ∈ 𝒜          1 n, e (((a : ℝ) / (q : ℝ)) * (x : ℝ) ^ k)) -
        ((n : ℂ) / (q : ℂ)) * (∑ r ∈ 𝒜          1 q, e (((a : ℝ) / (q : ℝ)) * (r : ℝ) ^ k))‖ ≤
          2 * (q : ℝ) := by
  let S : ℂ := ∑ r ∈ 𝒜          1 q, e (((a : ℝ) / (q : ℝ)) * (r : ℝ) ^ k)
  let A : ℕ → ℂ := fun n => ∑ x ∈ 𝒜          1 n, e (((a : ℝ) / (q : ℝ)) * (x : ℝ) ^ k)
  have hS_norm : ‖S‖ ≤ (q : ℝ) := by
    calc ‖S‖ ≤ ∑ _r ∈ 𝒜          1 q, ‖e (((a : ℝ) / (q : ℝ)) * (_r : ℝ) ^ k)‖ := norm_sum_le _ _
      _ = (q : ℝ) := by simp [norm_e]
  have hA_mul : ∀ m : ℕ, A (m * q) = (m : ℂ) * S := by
    intro m
    induction m with
    | zero => simp [A]
    | succ m ih =>
      have hpart : 𝒜          1 ((m + 1) * q) = 𝒜          1 (m * q) ∪ 𝒜          (m * q + 1) (m * q + q) := by
        ext x; simp only [𝓖               , 𝒞             ]
        rw [add_mul, one_mul]; omega
      have hdisj : Disjoint (𝒜          1 (m * q)) (𝒜          (m * q + 1) (m * q + q)) := by
        rw [𝓊                   ]; intro x hx1 hx2; rw [𝒞             ] at hx1 hx2; omega
      have hshift : ∑ x ∈ 𝒜          (m * q + 1) (m * q + q), e (((a : ℝ) / (q : ℝ)) * (x : ℝ) ^ k) = S := by
        refine 𝓩              (fun x _ => x - m * q) ?_ ?_ ?_ ?_
        · intro x hx; rw [𝒞             ] at hx ⊢; omega
        · intro x1 hx1 x2 hx2 heq; rw [𝒞             ] at hx1 hx2; omega
        · intro r hr; rw [𝒞             ] at hr
          exact ⟨r + m * q, 𝒞.mpr              ⟨by omega, by omega⟩, by omega⟩
        · intro x hx; rw [𝒞             ] at hx
          have hxm : (x - m * q) + m * q = x := by omega
          conv_lhs => rw [← hxm]
          exact e_pow_periodic hq a (x - m * q) m
      dsimp only [A]
      rw [hpart, 𝓪                hdisj]
      change A (m * q) + ∑ x ∈ 𝒜          (m * q + 1) (m * q + q), e (((a : ℝ) / (q : ℝ)) * (x : ℝ) ^ k) =
        ((m + 1 : ℕ) : ℂ) * S
      rw [ih, hshift]
      push_cast; ring
  have hA_split : ∀ m r : ℕ, A (m * q + r) = (m : ℂ) * S + A r := by
    intro m r
    have hpart : 𝒜          1 (m * q + r) = 𝒜          1 (m * q) ∪ 𝒜          (m * q + 1) (m * q + r) := by
      ext x; simp only [𝓖               , 𝒞             ]; omega
    have hdisj : Disjoint (𝒜          1 (m * q)) (𝒜          (m * q + 1) (m * q + r)) := by
      rw [𝓊                   ]; intro x hx1 hx2; rw [𝒞             ] at hx1 hx2; omega
    have hshift : ∑ x ∈ 𝒜          (m * q + 1) (m * q + r), e (((a : ℝ) / (q : ℝ)) * (x : ℝ) ^ k) = A r := by
      refine 𝓩              (fun x _ => x - m * q) ?_ ?_ ?_ ?_
      · intro x hx; rw [𝒞             ] at hx ⊢; omega
      · intro x1 hx1 x2 hx2 heq; rw [𝒞             ] at hx1 hx2; omega
      · intro y hy; rw [𝒞             ] at hy
        exact ⟨y + m * q, 𝒞.mpr              ⟨by omega, by omega⟩, by omega⟩
      · intro x hx; rw [𝒞             ] at hx
        have hxm : (x - m * q) + m * q = x := by omega
        conv_lhs => rw [← hxm]
        exact e_pow_periodic hq a (x - m * q) m
    dsimp only [A]
    rw [hpart, 𝓪                hdisj]
    change A (m * q) + ∑ x ∈ 𝒜          (m * q + 1) (m * q + r), e (((a : ℝ) / (q : ℝ)) * (x : ℝ) ^ k) =
      (m : ℂ) * S + A r
    rw [hA_mul m, hshift]
  intro n
  set m := n / q
  set r := n % q
  have hn_eq : n = m * q + r := by
    dsimp [m, r]
    rw [mul_comm, 𝕁              ]
  have hr_lt : r < q := 𝕂          n hq
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hdiff : A n - ((n : ℂ) / (q : ℂ)) * S = A r - ((r : ℂ) / (q : ℂ)) * S := by
    conv_lhs => rw [hn_eq, hA_split]
    push_cast
    field_simp [hq_ne]
    ring
  change ‖A n - ((n : ℂ) / (q : ℂ)) * S‖ ≤ 2 * (q : ℝ)
  rw [hdiff]
  have hAr : ‖A r‖ ≤ (r : ℝ) := by
    calc ‖A r‖ ≤ ∑ _x ∈ 𝒜          1 r, ‖e (((a : ℝ) / (q : ℝ)) * (_x : ℝ) ^ k)‖ := norm_sum_le _ _
      _ = (r : ℝ) := by simp [norm_e]
  have hrq : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast hr_lt.le
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hrq_norm : ‖((r : ℂ) / (q : ℂ)) * S‖ ≤ (q : ℝ) := by
    rw [norm_mul, norm_div, 𝓸                   , 𝓸                   ]
    have hdiv1 : (r : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr hrq
    calc ((r : ℝ) / (q : ℝ)) * ‖S‖ ≤ 1 * (q : ℝ) := mul_le_mul hdiv1 hS_norm (norm_nonneg _) zero_le_one
      _ = (q : ℝ) := one_mul _
  calc ‖A r - ((r : ℂ) / (q : ℂ)) * S‖
      ≤ ‖A r‖ + ‖((r : ℂ) / (q : ℂ)) * S‖ := norm_sub_le _ _
    _ ≤ (r : ℝ) + (q : ℝ) := add_le_add hAr hrq_norm
    _ ≤ (q : ℝ) + (q : ℝ) := add_le_add hrq le_rfl
    _ = 2 * (q : ℝ) := by ring

lemma summation_by_parts (E b : ℕ → ℂ) (hE0 : E 0 = 0) :
    ∀ P : ℕ, ∑ x ∈ 𝒜          1 P, (E x - E (x - 1)) * b x =
      E P * b P + ∑ x ∈ 𝒜          1 (P - 1), E x * (b x - b (x + 1)) := by
  intro P
  induction P with
  | zero => simp [hE0]
  | succ P ih =>
    rcases 𝓧                  P with rfl | hP
    · simp [hE0]
    · have hpart1 : 𝒜          1 (P + 1) = insert (P + 1) (𝒜          1 P) := by
        ext x; simp only [𝓉                , 𝒞             ]; omega
      have hnot1 : P + 1 ∉ 𝒜          1 P := by simp [𝒞             ]
      have hpart2 : 𝒜          1 P = insert P (𝒜          1 (P - 1)) := by
        ext x; simp only [𝓉                , 𝒞             ]; omega
      have hnot2 : P ∉ 𝒜          1 (P - 1) := by simp [𝒞             ]; omega
      rw [hpart1, 𝓈                 hnot1, 𝕯                 , ih]
      rw [hpart2, 𝓈                 hnot2]
      ring

lemma major_arc_approx {k P q : ℕ} (hk : 2 ≤ k) (hP : 1 ≤ P) (hq : 1 ≤ q) (a : ℤ) (β : ℝ) :
    ‖expSum (k : ℝ) P ((a : ℝ) / (q : ℝ) + β) -
      ((∑ r ∈ 𝒜          1 q, e (((a : ℝ) / (q : ℝ)) * (r : ℝ) ^ k)) / (q : ℂ)) *
        expSum (k : ℝ) P β‖ ≤
      2 * (q : ℝ) + 4 * Real.pi * (q : ℝ) * |β| * (P : ℝ) ^ k := by
  let S : ℂ := ∑ r ∈ 𝒜          1 q, e (((a : ℝ) / (q : ℝ)) * (r : ℝ) ^ k)
  let A : ℕ → ℂ := fun n => ∑ x ∈ 𝒜          1 n, e (((a : ℝ) / (q : ℝ)) * (x : ℝ) ^ k)
  let E : ℕ → ℂ := fun n => A n - ((n : ℂ) / (q : ℂ)) * S
  let b : ℕ → ℂ := fun x => e (β * (x : ℝ) ^ k)
  have hE0 : E 0 = 0 := by simp [E, A]
  have hE_bd : ∀ n : ℕ, ‖E n‖ ≤ 2 * (q : ℝ) := complete_partial_sum_error hq a
  have hdiff_id : expSum (k : ℝ) P ((a : ℝ) / (q : ℝ) + β) - (S / (q : ℂ)) * expSum (k : ℝ) P β =
      ∑ x ∈ 𝒜          1 P, (E x - E (x - 1)) * b x := by
    unfold expSum
    rw [𝒾             , ← 𝓬                     ]
    refine 𝒢                rfl (fun x hx => ?_)
    rw [𝒞             ] at hx
    rw [𝒰                , add_mul, e_add]
    have hAx : A x - A (x - 1) = e (((a : ℝ) / (q : ℝ)) * (x : ℝ) ^ k) := by
      have hpart : 𝒜          1 x = insert x (𝒜          1 (x - 1)) := by
        ext y; simp only [𝓉                , 𝒞             ]; omega
      have hnot : x ∉ 𝒜          1 (x - 1) := by simp [𝒞             ]; omega
      dsimp only [A]
      rw [hpart, 𝓈                 hnot, add_sub_cancel_right]
    have hEx : E x - E (x - 1) = e (((a : ℝ) / (q : ℝ)) * (x : ℝ) ^ k) - S / (q : ℂ) := by
      dsimp only [E]
      have hx_cast : ((x : ℂ) - ((x - 1 : ℕ) : ℂ)) = 1 := by
        have hsub1 : (x - 1 : ℕ) + 1 = x := by omega
        have h1 : (((x - 1 : ℕ) : ℂ) + 1) = (x : ℂ) := by exact_mod_cast hsub1
        rw [← h1]; ring
      calc (A x - (x : ℂ) / (q : ℂ) * S) - (A (x - 1) - ((x - 1 : ℕ) : ℂ) / (q : ℂ) * S)
          = (A x - A (x - 1)) - (((x : ℂ) - ((x - 1 : ℕ) : ℂ)) / (q : ℂ)) * S := by ring
        _ = e (((a : ℝ) / (q : ℝ)) * (x : ℝ) ^ k) - S / (q : ℂ) := by rw [hAx, hx_cast, one_div]; ring
    rw [hEx]
    dsimp only [b]
    ring
  rw [hdiff_id, summation_by_parts E b hE0 P]
  have h1 : ‖E P * b P‖ ≤ 2 * (q : ℝ) := by
    rw [norm_mul]
    have hb1 : ‖b P‖ = 1 := norm_e _
    rw [hb1, mul_one]
    exact hE_bd P
  have hb_diff : ∀ x : ℕ, ‖b x - b (x + 1)‖ ≤ 2 * Real.pi * |β| * (((x + 1 : ℕ) : ℝ) ^ k - (x : ℝ) ^ k) := by
    intro x
    have hfact : b x - b (x + 1) = -b x * (e (β * (((x + 1 : ℕ) : ℝ) ^ k - (x : ℝ) ^ k)) - 1) := by
      have he_diff : e (β * (((x + 1 : ℕ) : ℝ) ^ k - (x : ℝ) ^ k)) =
          e (β * ((x + 1 : ℕ) : ℝ) ^ k) * star (e (β * (x : ℝ) ^ k)) := by
        rw [mul_sub, e_sub]
      have h_cancel : e (β * (x : ℝ) ^ k) * star (e (β * (x : ℝ) ^ k)) = 1 := by
        rw [← e_neg, ← e_add, add_neg_cancel]
        simp [e]
      dsimp only [b]
      rw [he_diff]
      calc e (β * (x : ℝ) ^ k) - e (β * ((x + 1 : ℕ) : ℝ) ^ k)
          = e (β * (x : ℝ) ^ k) - e (β * ((x + 1 : ℕ) : ℝ) ^ k) * (e (β * (x : ℝ) ^ k) * star (e (β * (x : ℝ) ^ k))) := by
            rw [h_cancel, mul_one]
        _ = -e (β * (x : ℝ) ^ k) * (e (β * ((x + 1 : ℕ) : ℝ) ^ k) * star (e (β * (x : ℝ) ^ k)) - 1) := by
            ring
    rw [hfact, norm_mul, norm_neg]
    have hb_norm : ‖b x‖ = 1 := norm_e _
    rw [hb_norm, one_mul]
    calc ‖e (β * (((x + 1 : ℕ) : ℝ) ^ k - (x : ℝ) ^ k)) - 1‖
        ≤ 2 * Real.pi * |β * (((x + 1 : ℕ) : ℝ) ^ k - (x : ℝ) ^ k)| := norm_e_sub_one_le _
      _ = 2 * Real.pi * |β| * (((x + 1 : ℕ) : ℝ) ^ k - (x : ℝ) ^ k) := by
          have hnonneg : 0 ≤ (((x + 1 : ℕ) : ℝ) ^ k - (x : ℝ) ^ k) := by
            have hle : (x : ℝ) ≤ ((x + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ x
            have hpow : (x : ℝ) ^ k ≤ ((x + 1 : ℕ) : ℝ) ^ k := pow_le_pow_left₀ (𝓥               x) hle k
            linarith
          rw [abs_mul, abs_of_nonneg hnonneg]; ring
  have hsum_tel : ∑ x ∈ 𝒜          1 (P - 1), (((x + 1 : ℕ) : ℝ) ^ k - (x : ℝ) ^ k) ≤ (P : ℝ) ^ k := by
    have h_tel : ∀ M : ℕ, ∑ x ∈ 𝒜          1 M, (((x + 1 : ℕ) : ℝ) ^ k - (x : ℝ) ^ k) =
        ((M + 1 : ℕ) : ℝ) ^ k - 1 := by
      intro M
      induction M with
      | zero => simp [one_pow]
      | succ M ih =>
        have hpart : 𝒜          1 (M + 1) = insert (M + 1) (𝒜          1 M) := by
          ext x; simp only [𝓉                , 𝒞             ]; omega
        have hnot : M + 1 ∉ 𝒜          1 M := by simp [𝒞             ]
        rw [hpart, 𝓈                 hnot, ih]
        ring
    rw [h_tel (P - 1), show (P - 1) + 1 = P by omega]
    linarith
  have h2 : ‖∑ x ∈ 𝒜          1 (P - 1), E x * (b x - b (x + 1))‖ ≤
      4 * Real.pi * (q : ℝ) * |β| * (P : ℝ) ^ k := by
    calc ‖∑ x ∈ 𝒜          1 (P - 1), E x * (b x - b (x + 1))‖
        ≤ ∑ x ∈ 𝒜          1 (P - 1), ‖E x * (b x - b (x + 1))‖ := norm_sum_le _ _
      _ = ∑ x ∈ 𝒜          1 (P - 1), ‖E x‖ * ‖b x - b (x + 1)‖ := by
          refine 𝒢                rfl (fun x _ => norm_mul _ _)
      _ ≤ ∑ x ∈ 𝒜          1 (P - 1), (2 * (q : ℝ)) * (2 * Real.pi * |β| * (((x + 1 : ℕ) : ℝ) ^ k - (x : ℝ) ^ k)) := by
          refine 𝒳                 (fun x _ => mul_le_mul (hE_bd x) (hb_diff x) (norm_nonneg _) (by positivity))
      _ = (4 * Real.pi * (q : ℝ) * |β|) * ∑ x ∈ 𝒜          1 (P - 1), (((x + 1 : ℕ) : ℝ) ^ k - (x : ℝ) ^ k) := by
          rw [𝒾             ]
          refine 𝒢                rfl (fun x _ => by ring)
      _ ≤ (4 * Real.pi * (q : ℝ) * |β|) * (P : ℝ) ^ k := by
          gcongr
  calc ‖E P * b P + ∑ x ∈ 𝒜          1 (P - 1), E x * (b x - b (x + 1))‖
      ≤ ‖E P * b P‖ + ‖∑ x ∈ 𝒜          1 (P - 1), E x * (b x - b (x + 1))‖ := norm_add_le _ _
    _ ≤ 2 * (q : ℝ) + 4 * Real.pi * (q : ℝ) * |β| * (P : ℝ) ^ k := add_le_add h1 h2

lemma sum_inv_sq_le_two : ∀ N : ℕ, ∑ q ∈ 𝒜          1 N, 1 / (q : ℝ) ^ 2 ≤ 2 := by
  have h_strong : ∀ N : ℕ, 1 ≤ N → ∑ q ∈ 𝒜          1 N, 1 / (q : ℝ) ^ 2 ≤ 2 - 1 / (N : ℝ) := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      rcases 𝓧                  N with rfl | hN_pos
      · norm_num
      · have hpart : 𝒜          1 (N + 1) = insert (N + 1) (𝒜          1 N) := by
          ext x; simp only [𝓉                , 𝒞             ]; omega
        have hnot : N + 1 ∉ 𝒜          1 N := by simp [𝒞             ]
        rw [hpart, 𝓈                 hnot]
        have ihN := ih hN_pos
        have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
        have hN1_pos_r : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        have hstep : 1 / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) := by
          have : 1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) = 1 / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) := by
            push_cast; field_simp [hN_pos_r.ne', hN1_pos_r.ne']; ring
          rw [this]
          refine one_div_le_one_div_of_le (by positivity) ?_
          push_cast; nlinarith
        linarith
  intro N
  rcases 𝓧                  N with rfl | hN_pos
  · norm_num
  · have h1 := h_strong N hN_pos
    have h2 : 0 ≤ 1 / (N : ℝ) := by positivity
    linarith

lemma add_pow_le_two_pow {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    (x + y) ^ n ≤ 2 ^ n * (x ^ n + y ^ n) := by
  have h1 : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
  have h2 : (x + y) ^ n ≤ (2 * max x y) ^ n := pow_le_pow_left₀ (by linarith) h1 n
  have h3 : (max x y) ^ n ≤ x ^ n + y ^ n := by
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy]; linarith [pow_nonneg hx n]
    · rw [max_eq_left hyx]; linarith [pow_nonneg hy n]
  calc (x + y) ^ n ≤ (2 * max x y) ^ n := h2
    _ = 2 ^ n * (max x y) ^ n := mul_pow _ _ _
    _ ≤ 2 ^ n * (x ^ n + y ^ n) := mul_le_mul_of_nonneg_left h3 (by positivity)

noncomputable def majorV (k P : ℕ) (β : ℝ) : ℝ :=
  4 * (max |β| ((P : ℝ) ^ (-(k : ℝ)))) ^ (-1 / (k : ℝ))

lemma majorV_nonneg (k P : ℕ) (β : ℝ) : 0 ≤ majorV k P β := by
  unfold majorV; positivity

lemma majorV_continuous {k P : ℕ} (hP : 1 ≤ P) : Continuous (majorV k P) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have ht1_pos : (0 : ℝ) < (P : ℝ) ^ (-(k : ℝ)) := 𝓂                    hP_pos _
  unfold majorV
  refine Continuous.const_mul ?_ 4
  refine Continuous.rpow_const ((continuous_abs).max continuous_const) ?_
  intro x
  left
  exact (lt_of_lt_of_le ht1_pos (le_max_right _ _)).ne'

lemma norm_expSum_le_majorV {k P : ℕ} (hk : 2 ≤ k) (hP : 1 ≤ P) {β : ℝ}
    (hβ : |β| ≤ (1 / (4 * (k : ℝ))) * (P : ℝ) ^ (-((k : ℝ) - 1))) :
    ‖expSum (k : ℝ) P β‖ ≤ majorV k P β := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  unfold majorV
  by_cases h_small : |β| ≤ (P : ℝ) ^ (-(k : ℝ))
  · rw [max_eq_right h_small, ← 𝒱             hP_pos.le]
    have hexp : -(k : ℝ) * (-1 / (k : ℝ)) = 1 := by field_simp [hk_pos.ne']
    rw [hexp, 𝓀            ]
    have htriv : ‖expSum (k : ℝ) P β‖ ≤ (P : ℝ) := by
      unfold expSum
      calc ‖∑ x ∈ 𝒜          1 P, e (β * (x : ℝ) ^ (k : ℝ))‖
          ≤ ∑ _x ∈ 𝒜          1 P, ‖e (β * (_x : ℝ) ^ (k : ℝ))‖ := norm_sum_le _ _
        _ = (P : ℝ) := by simp [norm_e]
    linarith [hP_pos]
  · push Not at h_small
    rw [max_eq_left h_small.le]
    have hnorm_abs : ‖expSum (k : ℝ) P β‖ = ‖expSum (k : ℝ) P |β|‖ := by
      rcases le_total 0 β with h0 | h0
      · rw [abs_of_nonneg h0]
      · rw [abs_of_nonpos h0, norm_expSum_neg]
    rw [hnorm_abs]
    have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hmed := nonint_medium_t_bound hk1 hP h_small.le hβ
    have hconst : 1 + 3 / (k : ℝ) ≤ 4 := by
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
      have hdiv : 3 / (k : ℝ) ≤ 3 := div_le_self (by norm_num) hk_ge1
      linarith
    exact hmed.trans (mul_le_mul_of_nonneg_right hconst (by positivity))

lemma integral_majorV_pow {k P h : ℕ} (hk : 2 ≤ k) (hP : 1 ≤ P) (hh : k < 2 * h)
    {δ : ℝ} (hδ : (P : ℝ) ^ (-(k : ℝ)) ≤ δ) :
    ∫ β in (-δ)..δ, (majorV k P β) ^ (2 * h) ≤
      2 * (4 : ℝ) ^ (2 * h) * (1 + 1 / (2 * (h : ℝ) / (k : ℝ) - 1)) *
        (P : ℝ) ^ (2 * h - (k : ℝ)) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let t1 : ℝ := (P : ℝ) ^ (-(k : ℝ))
  have ht1_pos : 0 < t1 := 𝓂                    hP_pos _
  have hδ_pos : 0 < δ := lt_of_lt_of_le ht1_pos hδ
  have hcont : Continuous (fun β : ℝ => (majorV k P β) ^ (2 * h)) :=
    (majorV_continuous hP).pow (2 * h)
  have hsymm : ∫ β in (-δ)..(0 : ℝ), (majorV k P β) ^ (2 * h) =
      ∫ β in (0 : ℝ)..δ, (majorV k P β) ^ (2 * h) := by
    have := intervalIntegral.integral_comp_neg (fun β => (majorV k P β) ^ (2 * h)) (a := (0 : ℝ)) (b := δ)
    simp only [neg_zero] at this
    have heq : (fun β : ℝ => (majorV k P (-β)) ^ (2 * h)) = (fun β : ℝ => (majorV k P β) ^ (2 * h)) := by
      ext β; unfold majorV; rw [abs_neg]
    rw [heq] at this
    exact this.symm
  have hsplit_sym : ∫ β in (-δ)..δ, (majorV k P β) ^ (2 * h) =
      2 * ∫ β in (0 : ℝ)..δ, (majorV k P β) ^ (2 * h) := by
    have hadj := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := 𝒥                   ) (-δ) 0)
      (hcont.intervalIntegrable (μ := 𝒥                   ) 0 δ)).symm
    linarith [hsymm, hadj]
  have hsplit_0 : ∫ β in (0 : ℝ)..δ, (majorV k P β) ^ (2 * h) =
      (∫ β in (0 : ℝ)..t1, (majorV k P β) ^ (2 * h)) +
      (∫ β in t1..δ, (majorV k P β) ^ (2 * h)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := 𝒥                   ) 0 t1)
      (hcont.intervalIntegrable (μ := 𝒥                   ) t1 δ)).symm
  have hint_0_t1 : ∫ β in (0 : ℝ)..t1, (majorV k P β) ^ (2 * h) ≤
      (4 : ℝ) ^ (2 * h) * (P : ℝ) ^ (2 * h - (k : ℝ)) := by
    have hpt : ∀ β ∈ Set.Icc (0 : ℝ) t1, (majorV k P β) ^ (2 * h) ≤ ((4 : ℝ) * (P : ℝ)) ^ (2 * h) := by
      intro β hβ
      have habs : |β| ≤ t1 := abs_le.mpr ⟨by linarith [hβ.1, ht1_pos], hβ.2⟩
      have hv : majorV k P β = 4 * (P : ℝ) := by
        unfold majorV
        rw [max_eq_right habs, ← 𝒱             hP_pos.le]
        have hexp : -(k : ℝ) * (-1 / (k : ℝ)) = 1 := by field_simp [hk_pos.ne']
        rw [hexp, 𝓀            ]
      rw [hv]
    have hub := intervalIntegral.integral_mono_on ht1_pos.le
      (hcont.intervalIntegrable (μ := 𝒥                   ) 0 t1)
      (continuous_const.intervalIntegrable (μ := 𝒥                   ) 0 t1) hpt
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hub
    calc ∫ β in (0 : ℝ)..t1, (majorV k P β) ^ (2 * h)
        ≤ t1 * ((4 : ℝ) * (P : ℝ)) ^ (2 * h) := hub
      _ = (4 : ℝ) ^ (2 * h) * ((P : ℝ) ^ (-(k : ℝ)) * (P : ℝ) ^ ((2 * h : ℕ) : ℝ)) := by
          rw [mul_pow, ← 𝒰                 (P : ℝ) (2 * h)]; dsimp [t1]; ring
      _ = (4 : ℝ) ^ (2 * h) * (P : ℝ) ^ (2 * h - (k : ℝ)) := by
          rw [← 𝒵             hP_pos]; congr 2; push_cast; ring
  have hint_t1_δ : ∫ β in t1..δ, (majorV k P β) ^ (2 * h) ≤
      ((4 : ℝ) ^ (2 * h) / (2 * (h : ℝ) / (k : ℝ) - 1)) * (P : ℝ) ^ (2 * h - (k : ℝ)) := by
    let K : ℝ := (4 : ℝ) ^ (2 * h)
    let q : ℝ := (2 * (h : ℝ)) / (k : ℝ)
    have h2h_gt_k : (k : ℝ) < 2 * (h : ℝ) := by exact_mod_cast hh
    have hq_gt1 : 1 < q := (one_lt_div hk_pos).mpr h2h_gt_k
    have hpt : ∀ β ∈ Set.Icc t1 δ, (majorV k P β) ^ (2 * h) ≤ K * β ^ (-q) := by
      intro β hβ
      have hβ_pos : 0 < β := lt_of_lt_of_le ht1_pos hβ.1
      have habs : t1 ≤ |β| := by rw [abs_of_pos hβ_pos]; exact hβ.1
      have hv : majorV k P β = 4 * β ^ (-1 / (k : ℝ)) := by
        unfold majorV
        rw [max_eq_left habs, abs_of_pos hβ_pos]
      rw [hv, mul_pow, ← 𝒰                 (β ^ _), ← 𝒱             hβ_pos.le]
      refine le_of_eq ?_
      dsimp [K, q]; congr 2; push_cast; ring
    have hcont_rhs : ContinuousOn (fun β : ℝ => K * β ^ (-q)) (Set.Icc t1 δ) := fun β hβ =>
      ((𝒹                            β (-q) (Or.inl (lt_of_lt_of_le ht1_pos hβ.1).ne')).const_mul K).continuousWithinAt
    have hint_rhs := intervalIntegral.integral_mono_on hδ
      (hcont.intervalIntegrable (μ := 𝒥                   ) t1 δ)
      (hcont_rhs.intervalIntegrable_of_Icc hδ) hpt
    have hderiv_rhs : ∀ β ∈ 𝔮        t1 δ,
        HasDerivAt (fun x : ℝ => K * (x ^ (1 - q) / (1 - q))) (K * β ^ (-q)) β := by
      intro β hβ
      rw [𝔉              hδ] at hβ
      have hβ_ne : β ≠ 0 := (lt_of_lt_of_le ht1_pos hβ.1).ne'
      have h1q : 1 - q ≠ 0 := by linarith
      have hd := (𝓦                          (p := 1 - q) (Or.inl hβ_ne)).div_const (1 - q)
      have hd' := hd.const_mul K
      simpa [show (1 - q) - 1 = -q by ring, mul_div_cancel_left₀ _ h1q] using hd'
    have h_eval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_rhs
      (hcont_rhs.intervalIntegrable_of_Icc hδ)
    have h_eval_le : K * (δ ^ (1 - q) / (1 - q)) - K * (t1 ^ (1 - q) / (1 - q)) ≤
        (K / (q - 1)) * t1 ^ (1 - q) := by
      have h1q_neg : 1 - q < 0 := by linarith
      have hδ_neg : K * (δ ^ (1 - q) / (1 - q)) ≤ 0 := by
        have hK : 0 ≤ K := by positivity
        have hδ_nn : 0 ≤ δ ^ (1 - q) := 𝓹                hδ_pos.le _
        exact mul_nonpos_of_nonneg_of_nonpos hK (div_nonpos_of_nonneg_of_nonpos hδ_nn h1q_neg.le)
      have h_eq : -(K * (t1 ^ (1 - q) / (1 - q))) = (K / (q - 1)) * t1 ^ (1 - q) := by
        have hqm1 : q - 1 ≠ 0 := by linarith
        have h1q : 1 - q = -(q - 1) := by ring
        rw [h1q, div_neg]; ring
      linarith
    have ht1_pow_eq : t1 ^ (1 - q) = (P : ℝ) ^ (2 * h - (k : ℝ)) := by
      dsimp [t1, q]
      rw [← 𝒱             hP_pos.le]
      congr 1; field_simp [hk_pos.ne']; ring
    rw [ht1_pow_eq] at h_eval h_eval_le
    linarith [hint_rhs, h_eval, h_eval_le]
  rw [hsplit_sym, hsplit_0]
  have hsum : (∫ β in (0 : ℝ)..t1, (majorV k P β) ^ (2 * h)) +
      (∫ β in t1..δ, (majorV k P β) ^ (2 * h)) ≤
      (4 : ℝ) ^ (2 * h) * (1 + 1 / (2 * (h : ℝ) / (k : ℝ) - 1)) *
        (P : ℝ) ^ (2 * h - (k : ℝ)) := by
    have h1 := add_le_add hint_0_t1 hint_t1_δ
    refine h1.trans_eq ?_
    ring
  calc 2 * ((∫ β in (0 : ℝ)..t1, (majorV k P β) ^ (2 * h)) +
        (∫ β in t1..δ, (majorV k P β) ^ (2 * h)))
      ≤ 2 * ((4 : ℝ) ^ (2 * h) * (1 + 1 / (2 * (h : ℝ) / (k : ℝ) - 1)) *
          (P : ℝ) ^ (2 * h - (k : ℝ))) := by gcongr
    _ = 2 * (4 : ℝ) ^ (2 * h) * (1 + 1 / (2 * (h : ℝ) / (k : ℝ) - 1)) *
          (P : ℝ) ^ (2 * h - (k : ℝ)) := by ring

lemma major_arc_pt_bound {k P h q : ℕ} {a : ℤ} {C_S ν ξ : ℝ}
    (hk : 2 ≤ k) (hP : 1 ≤ P) (h4k : 4 * (k : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ))
    (hq1 : 1 ≤ q) (hq_le : (q : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ))
    (hCS_pos : 0 < C_S)
    (hS_bd : ‖∑ r ∈ 𝒜          1 q, e (((a : ℝ) / (q : ℝ)) * (r : ℝ) ^ k)‖ ≤ C_S * (q : ℝ) ^ (1 - ν))
    (happrox : |ξ - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (P : ℝ) ^ ((k : ℝ) - 1 / 4))) :
    ‖expSum (k : ℝ) P ξ‖ ^ (2 * h) ≤
      (2 * C_S) ^ (2 * h) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν)) *
        (majorV k P (ξ - (a : ℝ) / (q : ℝ))) ^ (2 * h) +
      (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hR_pos : 0 < (P : ℝ) ^ ((k : ℝ) - 1 / 4) := 𝓂                    hP_pos _
  let β : ℝ := ξ - (a : ℝ) / (q : ℝ)
  have hβ_bd : |β| ≤ (1 / (4 * (k : ℝ))) * (P : ℝ) ^ (-((k : ℝ) - 1)) := by
    have h1 : |β| ≤ (P : ℝ) ^ (-((k : ℝ) - 1 / 4)) := by
      refine happrox.trans ?_
      rw [one_div, 𝓋             hP_pos.le]
      refine inv_anti₀ hR_pos ?_
      calc (P : ℝ) ^ ((k : ℝ) - 1 / 4) = 1 * (P : ℝ) ^ ((k : ℝ) - 1 / 4) := (one_mul _).symm
        _ ≤ (q : ℝ) * (P : ℝ) ^ ((k : ℝ) - 1 / 4) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hq1) hR_pos.le
    have h2 : (P : ℝ) ^ (-((k : ℝ) - 1 / 4)) = (P : ℝ) ^ (-(3 / 4 : ℝ)) * (P : ℝ) ^ (-((k : ℝ) - 1)) := by
      rw [← 𝒵             hP_pos]; congr 1; ring
    have h3 : (P : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / (4 * (k : ℝ)) := by
      rw [𝓋             hP_pos.le, one_div]
      refine inv_anti₀ (by exact_mod_cast (by omega : 0 < 4 * k)) ?_
      have hP14_34 : (P : ℝ) ^ (1 / 4 : ℝ) ≤ (P : ℝ) ^ (3 / 4 : ℝ) :=
        𝒩                                hP1 (by norm_num)
      linarith
    calc |β| ≤ (P : ℝ) ^ (-((k : ℝ) - 1 / 4)) := h1
      _ = (P : ℝ) ^ (-(3 / 4 : ℝ)) * (P : ℝ) ^ (-((k : ℝ) - 1)) := h2
      _ ≤ (1 / (4 * (k : ℝ))) * (P : ℝ) ^ (-((k : ℝ) - 1)) := by gcongr
  let S_comp : ℂ := ∑ r ∈ 𝒜          1 q, e (((a : ℝ) / (q : ℝ)) * (r : ℝ) ^ k)
  have hmaj : ‖expSum (k : ℝ) P ξ - (S_comp / (q : ℂ)) * expSum (k : ℝ) P β‖ ≤
      2 * (q : ℝ) + 4 * Real.pi * (q : ℝ) * |β| * (P : ℝ) ^ k := by
    have hm := major_arc_approx hk hP hq1 a β
    rw [show (a : ℝ) / (q : ℝ) + β = ξ by dsimp [β]; ring] at hm
    exact hm
  have hV_bd : ‖expSum (k : ℝ) P β‖ ≤ majorV k P β := norm_expSum_le_majorV hk hP hβ_bd
  have hmain_term : ‖(S_comp / (q : ℂ)) * expSum (k : ℝ) P β‖ ≤
      C_S * (q : ℝ) ^ (-ν) * majorV k P β := by
    rw [norm_mul, norm_div, 𝓸                   ]
    have hSq : ‖S_comp‖ / (q : ℝ) ≤ C_S * (q : ℝ) ^ (-ν) := by
      rw [div_le_iff₀ hq_pos]
      have hpow_q : (q : ℝ) ^ (1 - ν) = (q : ℝ) ^ (-ν) * (q : ℝ) := by
        rw [sub_eq_add_neg, 𝒵             hq_pos, 𝓀            , mul_comm]
      calc ‖S_comp‖ ≤ C_S * (q : ℝ) ^ (1 - ν) := hS_bd
        _ = C_S * (q : ℝ) ^ (-ν) * (q : ℝ) := by rw [hpow_q]; ring
    exact mul_le_mul hSq hV_bd (norm_nonneg _) (mul_nonneg hCS_pos.le (𝓹                hq_pos.le _))
  have herr_term : 2 * (q : ℝ) + 4 * Real.pi * (q : ℝ) * |β| * (P : ℝ) ^ k ≤
      18 * (P : ℝ) ^ (1 / 4 : ℝ) := by
    have hq_β : (q : ℝ) * |β| ≤ (P : ℝ) ^ (-((k : ℝ) - 1 / 4)) := by
      rw [← le_div_iff₀' hq_pos]
      refine happrox.trans (le_of_eq ?_)
      rw [one_div, 𝓋             hP_pos.le, div_eq_mul_inv, mul_inv]
      ring
    have h_prod : (q : ℝ) * |β| * (P : ℝ) ^ k ≤ (P : ℝ) ^ (1 / 4 : ℝ) := by
      calc (q : ℝ) * |β| * (P : ℝ) ^ k
          ≤ (P : ℝ) ^ (-((k : ℝ) - 1 / 4)) * (P : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hq_β (by positivity)
        _ = (P : ℝ) ^ (-((k : ℝ) - 1 / 4)) * (P : ℝ) ^ (k : ℝ) := by rw [𝒰                ]
        _ = (P : ℝ) ^ (1 / 4 : ℝ) := by rw [← 𝒵             hP_pos]; congr 1; ring
    have hpi4 : 4 * Real.pi ≤ 16 := by linarith [Ń              ]
    have hnn : 0 ≤ (q : ℝ) * |β| * (P : ℝ) ^ k := by positivity
    calc 2 * (q : ℝ) + 4 * Real.pi * (q : ℝ) * |β| * (P : ℝ) ^ k
        = 2 * (q : ℝ) + (4 * Real.pi) * ((q : ℝ) * |β| * (P : ℝ) ^ k) := by ring
      _ ≤ 2 * (P : ℝ) ^ (1 / 4 : ℝ) + 16 * ((q : ℝ) * |β| * (P : ℝ) ^ k) := by gcongr
      _ ≤ 2 * (P : ℝ) ^ (1 / 4 : ℝ) + 16 * (P : ℝ) ^ (1 / 4 : ℝ) := by gcongr
      _ = 18 * (P : ℝ) ^ (1 / 4 : ℝ) := by ring
  have hnorm_xi : ‖expSum (k : ℝ) P ξ‖ ≤
      C_S * (q : ℝ) ^ (-ν) * majorV k P β + 18 * (P : ℝ) ^ (1 / 4 : ℝ) := by
    have htri : ‖expSum (k : ℝ) P ξ‖ ≤
        ‖(S_comp / (q : ℂ)) * expSum (k : ℝ) P β‖ +
        ‖expSum (k : ℝ) P ξ - (S_comp / (q : ℂ)) * expSum (k : ℝ) P β‖ := by
      calc ‖expSum (k : ℝ) P ξ‖
          = ‖(S_comp / (q : ℂ)) * expSum (k : ℝ) P β +
              (expSum (k : ℝ) P ξ - (S_comp / (q : ℂ)) * expSum (k : ℝ) P β)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    linarith [htri, hmain_term, hmaj, herr_term]
  have hpow2h := (pow_le_pow_left₀ (norm_nonneg _) hnorm_xi (2 * h)).trans
    (add_pow_le_two_pow
      (mul_nonneg (mul_nonneg hCS_pos.le (𝓹                hq_pos.le _)) (majorV_nonneg k P β))
      (by positivity) (2 * h))
  rw [mul_add] at hpow2h
  have h_eq1 : 2 ^ (2 * h) * (C_S * (q : ℝ) ^ (-ν) * majorV k P β) ^ (2 * h) =
      (2 * C_S) ^ (2 * h) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν)) * (majorV k P β) ^ (2 * h) := by
    rw [mul_pow, mul_pow, mul_pow]
    have hq_pow : ((q : ℝ) ^ (-ν)) ^ (2 * h) = (q : ℝ) ^ (-(2 * (h : ℝ) * ν)) := by
      rw [← 𝒰                 ((q : ℝ) ^ _), ← 𝒱             hq_pos.le]
      congr 1; push_cast; ring
    rw [hq_pow]; ring
  have h_eq2 : 2 ^ (2 * h) * (18 * (P : ℝ) ^ (1 / 4 : ℝ)) ^ (2 * h) =
      (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2) := by
    have h1 : 2 ^ (2 * h) * (18 * (P : ℝ) ^ (1 / 4 : ℝ)) ^ (2 * h) =
        (36 : ℝ) ^ (2 * h) * ((P : ℝ) ^ (1 / 4 : ℝ)) ^ (2 * h) := by
      rw [mul_pow, ← mul_assoc, ← mul_pow]; norm_num
    have h2 : ((P : ℝ) ^ (1 / 4 : ℝ)) ^ (2 * h) = (P : ℝ) ^ ((h : ℝ) / 2) := by
      rw [← 𝒰                 ((P : ℝ) ^ _), ← 𝒱             hP_pos.le]
      congr 1; push_cast; ring
    rw [h1, h2]
  rw [h_eq1, h_eq2] at hpow2h
  exact hpow2h

lemma major_arc_ind_integral_le {k P h q : ℕ} (hk : 2 ≤ k) (hP : 1 ≤ P) (hh : k < 2 * h)
    (hq1 : 1 ≤ q) (hq_le : (q : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ)) (a : ℤ)
    {A_coeff B_coeff : ℝ} (hA : 0 ≤ A_coeff) (hB : 0 ≤ B_coeff) :
    ∫ ξ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ),
      𝓃             (Set.Icc ((a : ℝ) / (q : ℝ) - 1 / ((q : ℝ) * (P : ℝ) ^ ((k : ℝ) - 1 / 4)))
        ((a : ℝ) / (q : ℝ) + 1 / ((q : ℝ) * (P : ℝ) ^ ((k : ℝ) - 1 / 4))))
        (fun ξ => A_coeff * (majorV k P (ξ - (a : ℝ) / (q : ℝ))) ^ (2 * h) + B_coeff) ξ ≤
      A_coeff * (2 * (4 : ℝ) ^ (2 * h) * (1 + 1 / (2 * (h : ℝ) / (k : ℝ) - 1))) *
        (P : ℝ) ^ (2 * h - (k : ℝ)) +
      2 * (1 / ((q : ℝ) * (P : ℝ) ^ ((k : ℝ) - 1 / 4))) * B_coeff := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  let δ : ℝ := 1 / ((q : ℝ) * (P : ℝ) ^ ((k : ℝ) - 1 / 4))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  let I : Set ℝ := Set.Icc ((a : ℝ) / (q : ℝ) - δ) ((a : ℝ) / (q : ℝ) + δ)
  let g : ℝ → ℝ := fun ξ => A_coeff * (majorV k P (ξ - (a : ℝ) / (q : ℝ))) ^ (2 * h) + B_coeff
  have hg_cont : Continuous g := by
    dsimp [g]
    exact (((majorV_continuous hP).comp (continuous_id.sub continuous_const)).pow (2 * h)).const_mul _ |>.add continuous_const
  have hind_int : 𝔨                        (𝓃             I g) :=
    (𝔐                                      measurableSet_Icc).mpr hg_cont.continuousOn.integrableOn_Icc
  have hg_nn : ∀ ξ, 0 ≤ g ξ := fun ξ => by
    dsimp [g]
    exact add_nonneg (mul_nonneg hA (pow_nonneg (majorV_nonneg k P _) _)) hB
  have h_univ : ∫ ξ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), 𝓃             I g ξ ≤
      ∫ ξ, 𝓃             I g ξ :=
    𝖉                                     hind_int (Filter.Eventually.of_forall (fun ξ =>
      𝓾                    (fun _ _ => hg_nn ξ) _))
  have h_ind_eq : ∫ ξ, 𝓃             I g ξ =
      ∫ ξ in ((a : ℝ) / (q : ℝ) - δ)..((a : ℝ) / (q : ℝ) + δ), g ξ := by
    rw [𝖋                                measurableSet_Icc, 𝖍                                         ,
      ← intervalIntegral.integral_of_le (by linarith)]
  have hg_int1 : IntervalIntegrable
      (fun ξ => A_coeff * (majorV k P (ξ - (a : ℝ) / (q : ℝ))) ^ (2 * h))
      𝒥                    ((a : ℝ) / (q : ℝ) - δ) ((a : ℝ) / (q : ℝ) + δ) :=
    ((((majorV_continuous hP).comp (continuous_id.sub continuous_const)).pow (2 * h)).const_mul _).intervalIntegrable _ _
  have hg_int2 : IntervalIntegrable (fun _ => B_coeff)
      𝒥                    ((a : ℝ) / (q : ℝ) - δ) ((a : ℝ) / (q : ℝ) + δ) :=
    continuous_const.intervalIntegrable _ _
  have h_split_g : ∫ ξ in ((a : ℝ) / (q : ℝ) - δ)..((a : ℝ) / (q : ℝ) + δ), g ξ =
      A_coeff * (∫ β in (-δ)..δ, (majorV k P β) ^ (2 * h)) + 2 * δ * B_coeff := by
    dsimp only [g]
    rw [intervalIntegral.integral_add hg_int1 hg_int2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    have htrans := intervalIntegral.integral_comp_sub_right
      (fun β => (majorV k P β) ^ (2 * h)) ((a : ℝ) / (q : ℝ))
      (a := (a : ℝ) / (q : ℝ) - δ) (b := (a : ℝ) / (q : ℝ) + δ)
    rw [show (a : ℝ) / (q : ℝ) - δ - (a : ℝ) / (q : ℝ) = -δ by ring,
        show (a : ℝ) / (q : ℝ) + δ - (a : ℝ) / (q : ℝ) = δ by ring] at htrans
    rw [htrans]
    ring
  have hδ_ge_t1 : (P : ℝ) ^ (-(k : ℝ)) ≤ δ := by
    dsimp [δ]
    rw [le_div_iff₀ (by positivity), 𝓋             hP_pos.le, inv_mul_eq_div, div_le_one (by positivity)]
    calc (q : ℝ) * (P : ℝ) ^ ((k : ℝ) - 1 / 4)
        ≤ (P : ℝ) ^ (1 / 4 : ℝ) * (P : ℝ) ^ ((k : ℝ) - 1 / 4) := by gcongr
      _ = (P : ℝ) ^ (k : ℝ) := by rw [← 𝒵             hP_pos]; congr 1; ring
  have hV_int := integral_majorV_pow hk hP hh hδ_ge_t1
  have h_part1 : A_coeff * (∫ β in (-δ)..δ, (majorV k P β) ^ (2 * h)) ≤
      A_coeff * (2 * (4 : ℝ) ^ (2 * h) * (1 + 1 / (2 * (h : ℝ) / (k : ℝ) - 1))) *
        (P : ℝ) ^ (2 * h - (k : ℝ)) := by
    exact (mul_le_mul_of_nonneg_left hV_int hA).trans_eq (by ring)
  rw [h_ind_eq, h_split_g] at h_univ
  linarith [h_univ, h_part1]

lemma integer_meanValue {k : ℕ} (hk : 2 ≤ k) :
    ∃ (h : ℕ) (C : ℝ) (P0 : ℕ), 1 ≤ h ∧ 0 < C ∧
      ∀ P : ℕ, P0 ≤ P →
        ∫ ξ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ‖expSum (k : ℝ) P ξ‖ ^ (2 * h) ≤
          C * (P : ℝ) ^ (2 * h - (k : ℝ)) := by
  obtain ⟨C_S, hCS_pos, hCS⟩ := complete_weyl_sum_bound hk
  obtain ⟨C_m, hCm_pos, hCm⟩ := minor_arc_bound hk
  let K2 : ℕ := 2 ^ (k - 1)
  have hK2_pos : 1 ≤ K2 := 𝓎              (k - 1) 2 (by norm_num)
  let ν : ℝ := 1 / (8 * (K2 : ℝ))
  let m_h : ℕ := max k 3
  have hm_h_ge3 : 3 ≤ m_h := le_max_right _ _
  have hm_h_ge_k : k ≤ m_h := le_max_left _ _
  let h : ℕ := m_h * 4 * K2
  have hh1 : 1 ≤ h := by
    have : 1 ≤ m_h := by omega
    dsimp [h]; nlinarith
  have h2hν_eq : 2 * (h : ℝ) * ν = (m_h : ℝ) := by
    have hK2_ne : (K2 : ℝ) ≠ 0 := by exact_mod_cast (by omega : K2 ≠ 0)
    dsimp [h, ν]; push_cast; field_simp [hK2_ne]; ring
  have h2hν_ge3 : (3 : ℝ) ≤ 2 * (h : ℝ) * ν := by
    rw [h2hν_eq]; exact_mod_cast hm_h_ge3
  have h2hν_ge_k : (k : ℝ) ≤ 2 * (h : ℝ) * ν := by
    rw [h2hν_eq]; exact_mod_cast hm_h_ge_k
  have hk_lt_2h : k < 2 * h := by
    have hK2_ge2 : 2 ≤ K2 := by
      have hk1 : 1 ≤ k - 1 := by omega
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k - 1) := 𝓓                    (by norm_num) hk1
    dsimp [h]; nlinarith
  let P0 : ℕ := max 2 ((4 * k) ^ 4)
  let K1 : ℝ := 2 * (4 : ℝ) ^ (2 * h) * (1 + 1 / (2 * (h : ℝ) / (k : ℝ) - 1))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h2h_k_gt1 : 1 < 2 * (h : ℝ) / (k : ℝ) := by
    rw [one_lt_div hk_pos]; exact_mod_cast hk_lt_2h
  have hK1_pos : 0 < K1 := by positivity
  let C : ℝ := C_m ^ (2 * h) + 6 * (2 * C_S) ^ (2 * h) * K1 + 6 * (36 : ℝ) ^ (2 * h)
  have hC_pos : 0 < C := by positivity
  refine ⟨h, C, P0, hh1, hC_pos, fun P hP => ?_⟩
  have hP2 : 2 ≤ P := (le_max_left _ _).trans hP
  have hP1_nat : 1 ≤ P := by omega
  have hP_pow4 : (4 * k) ^ 4 ≤ P := (le_max_right _ _).trans hP
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1_nat
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1_nat
  have h4k_le_P14 : 4 * (k : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ) := by
    have hnat : ((4 * k : ℕ) : ℝ) ^ 4 ≤ (P : ℝ) := by exact_mod_cast hP_pow4
    have hr := 𝒴                 (by positivity) hnat (by positivity : 0 ≤ (1 / 4 : ℝ))
    have hlhs : (((4 * k : ℕ) : ℝ) ^ 4) ^ (1 / 4 : ℝ) = 4 * (k : ℝ) := by
      rw [← 𝒰                , ← 𝒱             (by positivity)]
      norm_num
    rwa [hlhs] at hr
  let R : ℝ := (P : ℝ) ^ ((k : ℝ) - 1 / 4)
  have hR2 : 2 ≤ R := by
    have hP2_r : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP2
    have hexp1 : (1 : ℝ) ≤ (k : ℝ) - 1 / 4 := by
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    calc (2 : ℝ) ≤ (P : ℝ) := hP2_r
      _ = (P : ℝ) ^ (1 : ℝ) := (𝓀             _).symm
      _ ≤ R := 𝒩                                hP1 hexp1
  have hR1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  let Q_max : ℕ := 𝒿         ((P : ℝ) ^ (1 / 4 : ℝ))
  let δ : ℕ → ℝ := fun q => 1 / ((q : ℝ) * R)
  let I : ℕ → ℤ → Set ℝ := fun q a => Set.Icc ((a : ℝ) / (q : ℝ) - δ q) ((a : ℝ) / (q : ℝ) + δ q)
  let M_minor : ℝ := C_m ^ (2 * h) * (P : ℝ) ^ (2 * (h : ℝ) * (1 - ν))
  let g : ℕ → ℤ → ℝ → ℝ := fun q a ξ =>
    (2 * C_S) ^ (2 * h) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν)) *
      (majorV k P (ξ - (a : ℝ) / (q : ℝ))) ^ (2 * h) +
    (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2)
  let F : ℝ → ℝ := fun ξ =>
    M_minor + ∑ q ∈ 𝒜          1 Q_max, ∑ a ∈ 𝒜          (-(q : ℤ)) (q : ℤ),
      𝓃             (I q a) (g q a) ξ
  have hg_nn : ∀ q a ξ, 0 ≤ g q a ξ := fun q a ξ => by
    dsimp [g]
    exact add_nonneg (mul_nonneg (by positivity) (pow_nonneg (majorV_nonneg k P _) _)) (by positivity)
  have hpt : ∀ ξ ∈ Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ),
      ‖expSum (k : ℝ) P ξ‖ ^ (2 * h) ≤ F ξ := by
    intro ξ hξ
    have hξ_abs : |ξ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hξ.1], hξ.2⟩
    obtain ⟨a, q, hq1, hqR, hcop, happrox⟩ := dirichlet_approx ξ hR1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hq_sq_le_qR : (q : ℝ) ^ 2 ≤ (q : ℝ) * R := by nlinarith
    have happrox_sq : |ξ - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 :=
      happrox.trans (one_div_le_one_div_of_le (by positivity) hq_sq_le_qR)
    have hsum_nn : 0 ≤ ∑ q' ∈ 𝒜          1 Q_max, ∑ a' ∈ 𝒜          (-(q' : ℤ)) (q' : ℤ),
        𝓃             (I q' a') (g q' a') ξ :=
      𝓮                 (fun q' _ => 𝓮                 (fun a' _ =>
        𝓾                    (fun _ _ => hg_nn q' a' ξ) _))
    by_cases hq_big : Q_max < q
    · have hq_lo : (P : ℝ) ^ (1 / 4 : ℝ) ≤ (q : ℝ) := by
        have hlt : (P : ℝ) ^ (1 / 4 : ℝ) < (Q_max : ℝ) + 1 := 𝓔                    _
        have hq_ge : (Q_max : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hq_big
        linarith
      have hm := hCm P hP2 ξ a q hq1 hcop happrox_sq hq_lo hqR
      have hpow := pow_le_pow_left₀ (norm_nonneg _) hm (2 * h)
      have hrhs : (C_m * (P : ℝ) ^ (1 - ν)) ^ (2 * h) = M_minor := by
        rw [mul_pow, ← 𝒰                 ((P : ℝ) ^ _), ← 𝒱             hP_pos.le]
        dsimp [M_minor, ν, K2]; congr 2; push_cast; ring
      rw [hrhs] at hpow
      dsimp only [F]
      linarith
    · push Not at hq_big
      have hq_le_P14 : (q : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ) :=
        (by exact_mod_cast hq_big : (q : ℝ) ≤ (Q_max : ℝ)).trans (𝓙            (by positivity))
      have ha_abs : |a| ≤ (q : ℤ) := by
        have haq_abs : |(a : ℝ) / (q : ℝ)| ≤ 1 := by
          have h1 : |(a : ℝ) / (q : ℝ)| ≤ |ξ| + |ξ - (a : ℝ) / (q : ℝ)| := by
            calc |(a : ℝ) / (q : ℝ)| = |((a : ℝ) / (q : ℝ) - ξ) + ξ| := by ring_nf
              _ ≤ |(a : ℝ) / (q : ℝ) - ξ| + |ξ| := abs_add_le _ _
              _ = |ξ| + |ξ - (a : ℝ) / (q : ℝ)| := by rw [abs_sub_comm, add_comm]
          have h2 : |ξ - (a : ℝ) / (q : ℝ)| ≤ 1 / 2 := by
            refine happrox.trans ?_
            have : 2 ≤ (q : ℝ) * R := by nlinarith [show (1 : ℝ) ≤ (q : ℝ) by exact_mod_cast hq1, hR2]
            rw [one_div_le (by positivity) (by norm_num)]
            linarith
          linarith
        rw [abs_div, abs_of_pos hq_pos, div_le_one hq_pos] at haq_abs
        exact_mod_cast haq_abs
      have ha_mem : a ∈ 𝒜          (-(q : ℤ)) (q : ℤ) := by
        rw [𝒞             ]; rw [abs_le] at ha_abs; exact ha_abs
      have hq_mem : q ∈ 𝒜          1 Q_max := 𝒞.mpr              ⟨hq1, hq_big⟩
      have hξ_mem_I : ξ ∈ I q a := by
        rw [Set.mem_Icc]
        have := abs_le.mp happrox
        constructor <;> linarith
      have hg_bd : ‖expSum (k : ℝ) P ξ‖ ^ (2 * h) ≤ g q a ξ :=
        major_arc_pt_bound hk hP1_nat h4k_le_P14 hq1 hq_le_P14 hCS_pos (hCS q a hq1 hcop) happrox
      have hinner : 𝓃             (I q a) (g q a) ξ ≤
          ∑ a' ∈ 𝒜          (-(q : ℤ)) (q : ℤ), 𝓃             (I q a') (g q a') ξ :=
        𝓺                    (fun a' _ => 𝓾                    (fun _ _ => hg_nn q a' ξ) _) ha_mem
      have houter : (∑ a' ∈ 𝒜          (-(q : ℤ)) (q : ℤ), 𝓃             (I q a') (g q a') ξ) ≤
          ∑ q' ∈ 𝒜          1 Q_max, ∑ a' ∈ 𝒜          (-(q' : ℤ)) (q' : ℤ),
            𝓃             (I q' a') (g q' a') ξ :=
        𝓺                    (f := fun q' : ℕ => ∑ a' ∈ 𝒜          (-(q' : ℤ)) (q' : ℤ),
          𝓃             (I q' a') (g q' a') ξ)
          (fun q' _ => 𝓮                 (fun a' _ => 𝓾                    (fun _ _ => hg_nn q' a' ξ) _))
          hq_mem
      have hterm_le_sum := hinner.trans houter
      rw [Set.indicator_of_mem hξ_mem_I] at hterm_le_sum
      have hM_nn : 0 ≤ M_minor := by positivity
      dsimp only [F]
      linarith
  have hcont_lhs : Continuous (fun ξ : ℝ => ‖expSum (k : ℝ) P ξ‖ ^ (2 * h)) :=
    (expSum_continuous (k : ℝ) P).norm.pow (2 * h)
  have hint_lhs : 𝓭                          (fun ξ : ℝ => ‖expSum (k : ℝ) P ξ‖ ^ (2 * h))
      (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)) :=
    (hcont_lhs.continuousOn.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hind_int : ∀ q a, 𝔨                        (𝓃             (I q a) (g q a)) := by
    intro q a
    have hg_cont : Continuous (g q a) := by
      dsimp [g]
      exact (((majorV_continuous hP1_nat).comp (continuous_id.sub continuous_const)).pow (2 * h)).const_mul _ |>.add continuous_const
    exact (𝔐                                      measurableSet_Icc).mpr hg_cont.continuousOn.integrableOn_Icc
  have hM_int : 𝓭                          (fun _ : ℝ => M_minor) (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)) :=
    𝖎                                (hs := measure_Ioc_lt_top.ne)
  have hsum_int : 𝓭                         
      (fun ξ => ∑ q ∈ 𝒜          1 Q_max, ∑ a ∈ 𝒜          (-(q : ℤ)) (q : ℤ),
        𝓃             (I q a) (g q a) ξ) (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)) := by
    refine 𝓯                                  _ (fun q _ => ?_)
    exact 𝓯                                  _ (fun a _ => (hind_int q a).integrableOn)
  have hint_F : 𝓭                          F (Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ)) := hM_int.add hsum_int
  have hmono := 𝖈                                 hint_lhs hint_F measurableSet_Ioc hpt
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  have hF_split : ∫ ξ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), F ξ =
      M_minor + ∑ q ∈ 𝒜          1 Q_max, ∑ a ∈ 𝒜          (-(q : ℤ)) (q : ℤ),
        ∫ ξ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), 𝓃             (I q a) (g q a) ξ := by
    dsimp only [F]
    rw [𝖌                          hM_int hsum_int]
    have hconst_int : ∫ _ξ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), M_minor = M_minor := by
      rw [𝖊                              , ķ                          (by norm_num)]
      norm_num
    rw [hconst_int]
    congr 1
    rw [𝔘                                _ (fun q _ =>
      𝓯                                  _ (fun a _ => (hind_int q a).integrableOn))]
    refine 𝒢                rfl (fun q _ => ?_)
    exact 𝔘                                _ (fun a _ => (hind_int q a).integrableOn)
  have h_each_qa : ∀ q ∈ 𝒜          1 Q_max, ∀ a : ℤ,
      ∫ ξ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), 𝓃             (I q a) (g q a) ξ ≤
        (2 * C_S) ^ (2 * h) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν)) * K1 * (P : ℝ) ^ (2 * h - (k : ℝ)) +
          2 * δ q * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2) := by
    intro q hq a
    rw [𝒞             ] at hq
    have hq_le_P14 : (q : ℝ) ≤ (P : ℝ) ^ (1 / 4 : ℝ) :=
      (by exact_mod_cast hq.2 : (q : ℝ) ≤ (Q_max : ℝ)).trans (𝓙            (by positivity))
    have h_ind := major_arc_ind_integral_le hk hP1_nat hk_lt_2h hq.1 hq_le_P14 a
      (A_coeff := (2 * C_S) ^ (2 * h) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν)))
      (B_coeff := (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2))
      (by positivity) (by positivity)
    refine h_ind.trans_eq ?_
    dsimp [K1, δ, R]
    ring
  have h_card_a : ∀ q : ℕ, 1 ≤ q → ((𝒜          (-(q : ℤ)) (q : ℤ)).card : ℝ) ≤ 3 * (q : ℝ) := by
    intro q hq1
    rw [𝓜           ]
    have h2 : (((q : ℤ) + 1 - -(q : ℤ)).toNat : ℝ) = 2 * (q : ℝ) + 1 := by
      have hpos : (0 : ℤ) ≤ (q : ℤ) + 1 - -(q : ℤ) := by omega
      have hcast : (((q : ℤ) + 1 - -(q : ℤ)).toNat : ℤ) = (q : ℤ) + 1 - -(q : ℤ) :=
        𝓘                   hpos
      have hr : ((((q : ℤ) + 1 - -(q : ℤ)).toNat : ℤ) : ℝ) = 2 * (q : ℝ) + 1 := by
        rw [hcast]; push_cast; ring
      exact_mod_cast hr
    rw [h2]
    have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    linarith
  have hsum_part1 : 3 * ∑ q ∈ 𝒜          1 Q_max, (q : ℝ) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν)) ≤ 6 := by
    have hq_inv : ∑ q ∈ 𝒜          1 Q_max, (q : ℝ) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν)) ≤
        ∑ q ∈ 𝒜          1 Q_max, 1 / (q : ℝ) ^ 2 := by
      refine 𝒳                 (fun q hq => ?_)
      rw [𝒞             ] at hq
      have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1
      have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
      calc (q : ℝ) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν))
          = (q : ℝ) ^ (1 : ℝ) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν)) := by rw [𝓀            ]
        _ = (q : ℝ) ^ (1 - 2 * (h : ℝ) * ν) := by
            rw [← 𝒵             hq_pos, sub_eq_add_neg]
        _ ≤ (q : ℝ) ^ (-2 : ℝ) := 𝒩                                hq1_r (by linarith)
        _ = 1 / (q : ℝ) ^ 2 := by rw [𝓋             hq_pos.le, ŀ            , one_div]
    linarith [hq_inv, sum_inv_sq_le_two Q_max]
  have hsum_part2 : ∑ q ∈ 𝒜          1 Q_max,
      6 * ((q : ℝ) * δ q) * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2) ≤
      6 * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ (2 * h - (k : ℝ)) := by
    have hqδ : ∀ q ∈ 𝒜          1 Q_max, (q : ℝ) * δ q = 1 / R := by
      intro q hq
      rw [𝒞             ] at hq
      have hq_ne : (q : ℝ) ≠ 0 := (by exact_mod_cast hq.1 : (0 : ℝ) < q).ne'
      dsimp [δ]; field_simp [hq_ne, hR_pos.ne']
    calc ∑ q ∈ 𝒜          1 Q_max, 6 * ((q : ℝ) * δ q) * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2)
        = ∑ _q ∈ 𝒜          1 Q_max, 6 * (1 / R) * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2) :=
          𝒢                rfl (fun q hq => by rw [hqδ q hq])
      _ = (Q_max : ℝ) * (6 * (1 / R) * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2)) := by
          rw [𝒻               , 𝔰           , nsmul_eq_mul, show Q_max + 1 - 1 = Q_max by omega]
      _ ≤ (P : ℝ) ^ (1 / 4 : ℝ) * (6 * (1 / R) * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2)) := by
          gcongr; exact 𝓙            (by positivity)
      _ = 6 * (36 : ℝ) ^ (2 * h) *
            ((P : ℝ) ^ (1 / 4 : ℝ) * (P : ℝ) ^ (-((k : ℝ) - 1 / 4)) * (P : ℝ) ^ ((h : ℝ) / 2)) := by
          rw [show (1 / R) = (P : ℝ) ^ (-((k : ℝ) - 1 / 4)) by
            dsimp [R]; rw [one_div, 𝓋             hP_pos.le]]
          ring
      _ = 6 * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2 + 1 / 2 - (k : ℝ)) := by
          rw [← 𝒵             hP_pos, ← 𝒵             hP_pos]; congr 2; ring
      _ ≤ 6 * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ (2 * h - (k : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (𝒩                                hP1 ?_) (by positivity)
          have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
          push_cast; linarith
  have hsum_qa : ∑ q ∈ 𝒜          1 Q_max, ∑ a ∈ 𝒜          (-(q : ℤ)) (q : ℤ),
        ∫ ξ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), 𝓃             (I q a) (g q a) ξ ≤
      (6 * (2 * C_S) ^ (2 * h) * K1 + 6 * (36 : ℝ) ^ (2 * h)) * (P : ℝ) ^ (2 * h - (k : ℝ)) := by
    calc ∑ q ∈ 𝒜          1 Q_max, ∑ a ∈ 𝒜          (-(q : ℤ)) (q : ℤ),
          ∫ ξ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), 𝓃             (I q a) (g q a) ξ
        ≤ ∑ q ∈ 𝒜          1 Q_max, ∑ _a ∈ 𝒜          (-(q : ℤ)) (q : ℤ),
            ((2 * C_S) ^ (2 * h) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν)) * K1 * (P : ℝ) ^ (2 * h - (k : ℝ)) +
              2 * δ q * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2)) :=
          𝒳                 (fun q hq => 𝒳                 (fun a _ => h_each_qa q hq a))
      _ = ∑ q ∈ 𝒜          1 Q_max,
            ((𝒜          (-(q : ℤ)) (q : ℤ)).card : ℝ) *
              ((2 * C_S) ^ (2 * h) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν)) * K1 * (P : ℝ) ^ (2 * h - (k : ℝ)) +
                2 * δ q * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2)) := by
          refine 𝒢                rfl (fun q _ => by rw [𝒻               , nsmul_eq_mul])
      _ ≤ ∑ q ∈ 𝒜          1 Q_max,
            (3 * (q : ℝ)) *
              ((2 * C_S) ^ (2 * h) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν)) * K1 * (P : ℝ) ^ (2 * h - (k : ℝ)) +
                2 * δ q * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2)) := by
          refine 𝒳                 (fun q hq =>
            mul_le_mul_of_nonneg_right (h_card_a q (𝒞.mp              hq).1) (by positivity))
      _ = ((2 * C_S) ^ (2 * h) * K1 * (P : ℝ) ^ (2 * h - (k : ℝ))) *
            (3 * ∑ q ∈ 𝒜          1 Q_max, (q : ℝ) * (q : ℝ) ^ (-(2 * (h : ℝ) * ν))) +
          ∑ q ∈ 𝒜          1 Q_max, 6 * ((q : ℝ) * δ q) * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ ((h : ℝ) / 2) := by
          simp_rw [mul_add, 𝓛                     ]
          congr 1
          · rw [𝒾             , 𝒾             ]
            refine 𝒢                rfl (fun q _ => by ring)
          · refine 𝒢                rfl (fun q _ => by ring)
      _ ≤ ((2 * C_S) ^ (2 * h) * K1 * (P : ℝ) ^ (2 * h - (k : ℝ))) * 6 +
            6 * (36 : ℝ) ^ (2 * h) * (P : ℝ) ^ (2 * h - (k : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hsum_part1 (by positivity)) hsum_part2
      _ = (6 * (2 * C_S) ^ (2 * h) * K1 + 6 * (36 : ℝ) ^ (2 * h)) * (P : ℝ) ^ (2 * h - (k : ℝ)) := by ring
  have hM_minor_le : M_minor ≤ C_m ^ (2 * h) * (P : ℝ) ^ (2 * h - (k : ℝ)) := by
    dsimp [M_minor]
    refine mul_le_mul_of_nonneg_left (𝒩                                hP1 ?_) (by positivity)
    rw [mul_sub, mul_one]; push_cast; linarith
  calc ∫ ξ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), ‖expSum (k : ℝ) P ξ‖ ^ (2 * h)
      ≤ ∫ ξ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), F ξ := hmono
    _ = M_minor + ∑ q ∈ 𝒜          1 Q_max, ∑ a ∈ 𝒜          (-(q : ℤ)) (q : ℤ),
          ∫ ξ in Set.Ioc (-1 / 2 : ℝ) (1 / 2 : ℝ), 𝓃             (I q a) (g q a) ξ := hF_split
    _ ≤ C_m ^ (2 * h) * (P : ℝ) ^ (2 * h - (k : ℝ)) +
          (6 * (2 * C_S) ^ (2 * h) * K1 + 6 * (36 : ℝ) ^ (2 * h)) * (P : ℝ) ^ (2 * h - (k : ℝ)) :=
        add_le_add hM_minor_le hsum_qa
    _ = C * (P : ℝ) ^ (2 * h - (k : ℝ)) := by dsimp [C]; ring

end MO405241Proof

theorem OMA.solution : type_of% @OMA.S_mo_405241.main := by
  intro l hl
  by_cases hint : ∃ k : ℕ, l = (k : ℝ)
  · obtain ⟨k, rfl⟩ := hint
    have hk : 2 ≤ k := by
      have : (1 : ℕ) < k := by exact_mod_cast hl
      omega
    obtain ⟨h, C, P0, hh, hC, hmean⟩ := MO405241Proof.integer_meanValue hk
    exact MO405241Proof.boundedGaps_of_meanValue hl hh hC hmean
  · push Not at hint
    obtain ⟨h, C, P0, hh, hC, hmean⟩ := MO405241Proof.nonint_meanValue hl hint
    exact MO405241Proof.boundedGaps_of_meanValue hl hh hC hmean
