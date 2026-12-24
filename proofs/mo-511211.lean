import OMAStatements.S_mo_511211
open Finset renaming mem_univ → 𝓁,mul_sum → 𝓆,sum_le_sum → 𝓈,prod_congr → 𝓧,prod_pos → 𝓪,card_image_of_injOn → 𝓬,prod_mul_distrib → 𝓰,range → 𝓱,sum_sub_distrib → 𝓲,sum_add_distrib → 𝓳,single_le_sum → 𝓹,sum_nonneg → 𝔁,card_range → 𝔂,sum_congr → 𝔄,mem_range → 𝔅,mem_image → 𝔇,univ → 𝔒,univ_nonempty → 𝕖,sum_ite_eq' → 𝕗,sum_eq_zero → 𝕘,sum_eq_single_of_mem → 𝕙,sum_eq_multiset_sum → 𝕚,prod_nonneg → 𝕛,prod_neg → 𝕝,prod_ne_zero_iff → 𝕞,prod_le_prod → 𝕟,prod_eq_zero_iff → 𝕠,prod_eq_zero → 𝕡,prod_eq_multiset_prod → 𝕢,ne_of_mem_erase → 𝕣,mul_prod_erase → 𝕤,exists_min_image → 𝕥,card_fin → 𝕦
open Function renaming comp_def → 𝓥,comp_apply → 𝔣,Injective → 𝔤,Bijective → 𝔥
open Matrix renaming fromBlocks → 𝒪,diagonal → 𝒬,mulVec_mulVec → 𝒲,det_submatrix_equiv_self → 𝒵,one_mulVec → 𝓇,submatrix_apply → 𝓉,scalar → 𝓌,mul_assoc → 𝓐,ext → 𝓑,mulVec_diagonal → 𝓒,det_fin_three → 𝓖,scalar_apply → 𝓘,smul_mulVec → 𝓠,det_fin_two → 𝓢,det_fin_one → 𝓣,sub_apply → 𝓨,diagonal_mulVec_single → 𝓩,transpose_mul → 𝓷,eval_charpoly → 𝓸,mulVec_zero → 𝓻,mulVec_smul → 𝓼,sub_mulVec → 𝓿,smul_apply → 𝔀,one_apply → 𝔃,one_mul → 𝔏,det_mul → 𝔐,vecMul_vecMul → 𝔨,vecMul_transpose → 𝔩,vecMul_permMatrix → 𝔪,vecMul_one → 𝔫,transpose_transpose → 𝔬,transpose_sub → 𝔭,transpose_permMatrix → 𝔮,transpose_nonsing_inv → 𝔯,transpose_apply → 𝔰,transpose_add → 𝔱,submatrix → 𝔲,permMatrix_one → 𝔳,permMatrix_mulVec → 𝔴,permMatrix_mul → 𝔵,of_apply → 𝔶,neg_mulVec → 𝔷,neg_apply → 𝔸,mul_one → 𝔹,mul_diagonal → 𝔾,mul_apply → 𝕀,mulVec → 𝕁,invertibleOfIsUnitDet → 𝕂,exists_mulVec_eq_zero_iff → 𝕃,dotProduct_mulVec → 𝕄,diagonal_transpose → 𝕆,diagonal_one → 𝕊,diagonal_mul_diagonal → 𝕌,diagonal_mul → 𝕍,det_succ_row_zero → 𝕎,det_one → 𝕏,det_neg → 𝕐,det_isEmpty → 𝕒,charpoly_monic → 𝕓,add_mulVec → 𝕔,add_mul → 𝕕
open Nat renaming cast_one → 𝒾,cast_zero → 𝓴,twoStepInduction → 𝓾,cast_sub → 𝔔
open Polynomial renaming eval_sub → 𝓔,eval_X → 𝓗,continuous → 𝓭,eval_mul → 𝓯,mem_rootSet_of_ne → 𝔗,hasDerivAt → 𝔘,eval_prod → 𝔙,eval_pow → 𝔚,eval_one → 𝔛,eval_ofNat → 𝔜,eval_natCast → 𝔞,eval_add → 𝔟,eval_C → 𝔡
open Polynomial.Chebyshev renaming U_real_cos → 𝒴,U → 𝒹,roots_U_real → 𝔈,U_eval_two_mul_zero → 𝔉,U_eval_one → 𝔊,U_add_two → 𝔍
open Real renaming pi_pos → 𝒜,sqrt → 𝒞,sin → 𝒢,strictAntiOn_cos → 𝒥,cos → 𝒦,sin_pos_of_pos_of_lt_pi → 𝒩,sq_sqrt → 𝒯,log → 𝒰,cos_le_one → 𝒱,sqrt_nonneg → 𝒳,sin_sq_add_cos_sq → 𝒶,sqrt_pos → 𝒷,cos_arccos → 𝒸,arccos → 𝒻,sqrt_sq → 𝒽,cos_nonneg_of_mem_Icc → 𝒿,arccos_le_pi → 𝓀,arccos_pos → 𝓂,sin_nonneg_of_nonneg_of_le_pi → 𝓃,sin_add_nat_mul_pi → 𝓅,sqrt_lt_sqrt → 𝓊,sqrt_le_sqrt → 𝓋,cos_two_mul → 𝓍,hasDerivAt_sin → 𝓎,sqrt_mul → 𝓏,log_mul → 𝓓,sin_lt_sin_of_lt_of_le_pi_div_two → 𝓙,sqrt_sq_eq_abs → 𝓚,cos_pi_div_two → 𝓛,continuous_sin → 𝓜,arccos_nonneg → 𝓦,cos_pi_sub → 𝓫,arccos_le_pi_div_two → 𝓮,cos_pos_of_mem_Ioo → 𝓵,cos_pi_div_two_sub → 𝓶,sin_lt → 𝓺,log_lt_log_iff → 𝓽,sin_two_mul → 𝔎,log_prod → 𝔑,exp_log → 𝔓,exp → 𝔖,strictMonoOn_sin → 𝕧,strictMonoOn_log → 𝕨,strictAntiOn_arccos → 𝕩,sqrt_pos_of_pos → 𝕪,sqrt_one → 𝕫,sqrt_lt' → 𝕬,sin_zero → 𝕭,sin_sub → 𝕮,sin_sq_le_one → 𝕯,sin_pi_sub → 𝕰,sin_pi_div_two_sub → 𝕱,sin_pi_div_two → 𝕲,sin_nat_mul_pi → 𝕳,sin_add → 𝕴,sInf_nonneg → 𝕵,pi_lt_d20 → 𝕶,norm_eq_abs → 𝕷,log_sqrt → 𝕸,log_le_sub_one_of_pos → 𝕹,log_div → 𝕺,le_sqrt_of_sq_le → 𝕻,hasDerivAt_cos → 𝕼,exp_sub → 𝕽,exp_le_exp → 𝕾,exp_add → 𝕿,dist_eq → 𝖀,continuous_cos → 𝖁,arccos_lt_pi → 𝖂,antitoneOn_cos → 𝖃,add_one_le_exp → 𝖄


/-!
# Size monotonicity of the real-axis Toeplitz barrier

This formalizes the monotonicity assertion in Theorem 1.1 of Shanmu Jin,
Connectedness Thresholds for Pseudospectra of Tridiagonal Toeplitz Matrices.
The folding recurrence is obtained by eliminating the unexposed matrix tail.
Lipschitz continuity of the least singular value gives real chord coordinates
throughout the positive spectral interval. Gap comparisons then use the
Chebyshev determinant identities and the central-gap test point.
-/

namespace OMA.X_mo_511211

open OMA.S_mo_511211

noncomputable def energy {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i, v i ^ 2

noncomputable def shifted (n : ℕ) (x a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  x • (1 : Matrix (Fin n) (Fin n) ℝ) - A n a

lemma energy_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ energy v :=
  𝔁                 fun _ _ => sq_nonneg _

lemma energy_smul {n : ℕ} (c : ℝ) (v : Fin n → ℝ) :
    energy (c • v) = c ^ 2 * energy v := by
  unfold energy
  rw [𝓆             ]
  exact 𝔄                rfl fun _ _ => mul_pow _ _ _

lemma sMin_le_unit {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (h : energy v = 1) :
    sMin B ≤ 𝒞         (energy (B.mulVec v)) := by
  apply csInf_le
  · use 0
    rintro _ ⟨w, hw, rfl⟩
    exact 𝒳                _
  · exact ⟨v, h, rfl⟩

lemma sMin_le_normalized {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (h : 0 < energy v) :
    sMin B ≤ 𝒞         (energy (B.mulVec v)) / 𝒞         (energy v) := by
  let c := (𝒞         (energy v))⁻¹
  have hpos := 𝕪                    h
  have hc : 0 ≤ c := inv_nonneg.mpr hpos.le
  have hv : energy (c • v) = 1 := by
    rw [energy_smul, show c ^ 2 = (energy v)⁻¹ by
      dsimp [c]
      rw [inv_pow, 𝒯            h.le]]
    exact inv_mul_cancel₀ h.ne'
  have hw := sMin_le_unit B (c • v) hv
  have hmul : B.mulVec (c • v) = c • B.mulVec v := by
    exact 𝓼                  _ _ _
  rw [hmul, energy_smul, 𝓏             (sq_nonneg c), 𝒽            hc] at hw
  simpa only [c, div_eq_mul_inv, mul_comm] using hw

lemma sum_fin_val_eq {n : ℕ} (f : Fin n → ℝ) (j : ℕ) :
    (∑ i : Fin n, if (i : ℕ) = j then f i else 0) =
      if h : j < n then f ⟨j, h⟩ else 0 := by
  split_ifs with h
  · let j' : Fin n := ⟨j, h⟩
    rw [𝕙                           j' (𝓁               _) (fun i _ hi => ?_)]
    · simp [j']
    · have hj : (i : ℕ) ≠ j := fun he => hi (Fin.ext he)
      rw [if_neg hj]
  · apply 𝕘                 
    intro i _
    have hne : (i : ℕ) ≠ j := by have := i.isLt; omega
    rw [if_neg hne]

lemma shifted_mulVec_apply {n : ℕ} (a x : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    (shifted n x a).mulVec v i =
      x * v i - (if hi : (i : ℕ) + 1 < n then v ⟨(i : ℕ) + 1, hi⟩ else 0) -
        (if h₀ : 0 < (i : ℕ) then a * v ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ else 0) := by
  have ha (j : Fin n) :
      A n a i j * v j =
        (if (j : ℕ) = (i : ℕ) + 1 then v j else 0) +
        (if 0 < (i : ℕ) then if (j : ℕ) = (i : ℕ) - 1 then a * v j else 0 else 0) := by
    simp only [A, 𝔶              ]
    split_ifs <;> first | omega | ring
  rw [shifted, 𝓿                , 𝓠                 , 𝓇                ]
  have hsum : (A n a).mulVec v i =
      (if hi : (i : ℕ) + 1 < n then v ⟨(i : ℕ) + 1, hi⟩ else 0) +
        (if h₀ : 0 < (i : ℕ) then a * v ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ else 0) := by
    simp only [𝕁            , dotProduct, ha, 𝓳                     , sum_fin_val_eq]
    congr 1
    by_cases hi : 0 < (i : ℕ)
    · simp only [hi, if_pos, dite_true]
      rw [sum_fin_val_eq, dif_pos (by have := i.isLt; omega)]
    · simp [hi]
  change x * v i - (A n a).mulVec v i = _
  rw [hsum]
  ring

/-- The solution of the scalar row recurrence with boundary values zero and one. -/
noncomputable def recurrence (a x : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | i + 2 => x * recurrence a x (i + 1) - a * recurrence a x i

noncomputable def trialVector (n : ℕ) (a x : ℝ) : Fin n → ℝ :=
  fun i => recurrence a x ((i : ℕ) + 1)

lemma shifted_trialVector_apply {n : ℕ} (a x : ℝ) (i : Fin n) :
    (shifted n x a).mulVec (trialVector n a x) i =
      if (i : ℕ) + 1 = n then recurrence a x (n + 1) else 0 := by
  rw [shifted_mulVec_apply]
  have hsub : (if h₀ : 0 < (i : ℕ) then
        a * trialVector n a x ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩ else 0) =
      a * recurrence a x (i : ℕ) := by
    split_ifs with h₀
    · simp only [trialVector, show (i : ℕ) - 1 + 1 = (i : ℕ) by omega]
    · simp [show (i : ℕ) = 0 by omega, recurrence]
  rw [hsub]
  have hrec : recurrence a x ((i : ℕ) + 2) =
      x * recurrence a x ((i : ℕ) + 1) - a * recurrence a x (i : ℕ) := rfl
  by_cases hi : (i : ℕ) + 1 < n
  · rw [dif_pos hi, if_neg hi.ne]
    change x * recurrence a x ((i : ℕ) + 1) - recurrence a x ((i : ℕ) + 2) -
      a * recurrence a x (i : ℕ) = 0
    rw [hrec]
    ring
  · have hlast : (i : ℕ) + 1 = n := by have := i.isLt; omega
    rw [dif_neg hi, if_pos hlast]
    rw [show n + 1 = (i : ℕ) + 2 by omega]
    change x * recurrence a x ((i : ℕ) + 1) - 0 -
      a * recurrence a x (i : ℕ) = recurrence a x ((i : ℕ) + 2)
    rw [hrec, sub_zero]

lemma trialVector_energy_pos {n : ℕ} (hn : 0 < n) (a x : ℝ) :
    0 < energy (trialVector n a x) := by
  have h : (trialVector n a x (⟨0, hn⟩ : Fin n)) ^ 2 ≤ energy (trialVector n a x) := by
    unfold energy
    exact 𝓹                    (fun _ _ => sq_nonneg _) (𝓁               _)
  simpa [trialVector, recurrence] using (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (by
    simpa [trialVector, recurrence] using h))

lemma sMin_le_recurrence {n : ℕ} (hn : 0 < n) (a x : ℝ) :
    sMin (shifted n x a) ≤ |recurrence a x (n + 1)| /
      𝒞         (energy (trialVector n a x)) := by
  have hu := sMin_le_normalized (shifted n x a) (trialVector n a x)
    (trialVector_energy_pos hn a x)
  have he : energy ((shifted n x a).mulVec (trialVector n a x)) =
      (recurrence a x (n + 1)) ^ 2 := by
    unfold energy
    simp_rw [shifted_trialVector_apply]
    simp only [ite_pow, zero_pow (by decide : 2 ≠ 0)]
    convert sum_fin_val_eq (fun _ : Fin n => (recurrence a x (n + 1)) ^ 2) (n - 1) using 1
    · exact 𝔄                rfl fun i _ => by
        simp only [show ((i : ℕ) + 1 = n) ↔ ((i : ℕ) = n - 1) by omega]
    · rw [dif_pos (by omega)]
  rw [he, 𝓚                  ] at hu
  exact hu


lemma eigenvalue_antitone (a : ℝ) (n k j : ℕ) (hkj : k ≤ j) (hj : j ≤ n + 1) :
    μ n a j ≤ μ n a k := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have harg {i : ℕ} (hi : i ≤ n + 1) :
      (i : ℝ) * Real.pi / ((n : ℝ) + 1) ∈ Set.Icc 0 Real.pi := by
    refine ⟨by positivity, (div_le_iff₀ hn).mpr ?_⟩
    have hcast : (i : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hi
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hcast 𝒜.le          
  have hk : k ≤ n + 1 := hkj.trans hj
  have horder : (k : ℝ) * Real.pi / ((n : ℝ) + 1) ≤
      (j : ℝ) * Real.pi / ((n : ℝ) + 1) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hkj) 𝒜.le          ) hn.le
  unfold μ
  exact mul_le_mul_of_nonneg_left (𝖃                   (harg hk) (harg hj) horder) (by positivity)

lemma in_adjacent_interval (v : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) (x : ℝ)
    (hlow : v (N + 1) ≤ x) (hhigh : x ≤ v 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ v (k + 1) ≤ x ∧ x ≤ v k := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases h : x ≤ v (n + 1)
    · exact ⟨n + 1, by omega, le_rfl, hlow, h⟩
    · have hn : 1 ≤ n := by
        by_contra! h'
        obtain rfl : n = 0 := by omega
        exact h hhigh
      obtain ⟨k, hk, hk', hx, hx'⟩ := ih hn (le_of_not_ge h)
      exact ⟨k, hk, by omega, hx, hx'⟩

/-- The consecutive closed gaps in the statement cover the full spectral interval. -/
lemma eta_eq_sup_interval (n : ℕ) (a : ℝ) (hn : 2 ≤ n) :
    η n a = sSup ((fun x : ℝ => sMin (shifted n x a)) '' Set.Icc (μ n a n) (μ n a 1)) := by
  unfold η
  apply congrArg sSup
  ext r
  change (∃ k : ℕ, 1 ≤ k ∧ k ≤ n - 1 ∧ ∃ x : ℝ,
    μ n a (k + 1) ≤ x ∧ x ≤ μ n a k ∧ r = sMin (shifted n x a)) ↔ _
  constructor
  · rintro ⟨k, hk, hk', x, hlow, hhigh, rfl⟩
    exact ⟨x, ⟨(eigenvalue_antitone a n (k + 1) n (by omega) (by omega)).trans hlow,
      hhigh.trans (eigenvalue_antitone a n 1 k hk (by omega))⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hb : μ n a (n - 1 + 1) ≤ x := by rw [show n - 1 + 1 = n by omega]; exact hx.1
    obtain ⟨k, hk, hk', hl, hu⟩ := in_adjacent_interval (μ n a) (by omega) x hb hx.2
    exact ⟨k, hk, hk', x, hl, hu, rfl⟩


/-- Coordinate reversal converts the shifted tridiagonal matrix to a symmetric matrix. -/
def reversal (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Fin.revPerm.permMatrix ℝ

lemma reversal_mulVec {n : ℕ} (v : Fin n → ℝ) :
    (reversal n).mulVec v = v ∘ Fin.rev := by
  exact 𝔴                        Fin.revPerm

lemma reversal_mul_reversal (n : ℕ) : reversal n * reversal n = 1 := by
  unfold reversal
  rw [← 𝔵                    ]
  have h : (Fin.revPerm : Equiv.Perm (Fin n)) * Fin.revPerm = 1 := by
    ext i
    exact congrArg Fin.val (Fin.rev_rev i)
  rw [h, 𝔳                    ]

lemma mul_reversal_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (B * reversal n) i j = B i j.rev := by
  exact congrFun (𝔪                        Fin.revPerm (v := B i)) j

lemma shifted_apply {n : ℕ} (x a : ℝ) (i j : Fin n) :
    shifted n x a i j = (if i = j then x else 0) -
      (if (j : ℕ) = (i : ℕ) + 1 then 1 else if (i : ℕ) = (j : ℕ) + 1 then a else 0) := by
  simp [shifted, 𝓨               , 𝔀                , 𝔃               , A, mul_ite]

noncomputable def signedMatrix (n : ℕ) (x a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  shifted n x a * reversal n

lemma signedMatrix_isHermitian (n : ℕ) (x a : ℝ) : (signedMatrix n x a).IsHermitian := by
  ext i j
  change signedMatrix n x a j i = signedMatrix n x a i j
  simp only [signedMatrix, mul_reversal_apply, shifted_apply, Fin.ext_iff, Fin.val_rev]
  have hi := i.isLt
  have hj := j.isLt
  simp only [show (j : ℕ) = n - ((i : ℕ) + 1) ↔ (i : ℕ) = n - ((j : ℕ) + 1) by omega,
    show n - ((i : ℕ) + 1) = (j : ℕ) + 1 ↔ n - ((j : ℕ) + 1) = (i : ℕ) + 1 by omega,
    show (j : ℕ) = n - ((i : ℕ) + 1) + 1 ↔ (i : ℕ) = n - ((j : ℕ) + 1) + 1 by omega]

lemma energy_comp_equiv {n : ℕ} (e : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    energy (v ∘ e) = energy v := by
  unfold energy
  exact Equiv.sum_comp e (fun i => v i ^ 2)

lemma sMin_mul_reversal {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    sMin (B * reversal n) = sMin B := by
  unfold sMin
  apply congrArg sInf
  ext r
  change (∃ v, energy v = 1 ∧ r = 𝒞         (energy ((B * reversal n).mulVec v))) ↔
    (∃ v, energy v = 1 ∧ r = 𝒞         (energy (B.mulVec v)))
  simp only [← 𝒲                   , reversal_mulVec]
  constructor
  · rintro ⟨v, hv, hr⟩
    exact ⟨v ∘ Fin.rev, (energy_comp_equiv Fin.revPerm v).trans hv, hr⟩
  · rintro ⟨v, hv, hr⟩
    refine ⟨v ∘ Fin.rev, (energy_comp_equiv Fin.revPerm v).trans hv, ?_⟩
    simpa [𝓥                ] using hr

lemma energy_eq_dotProduct {n : ℕ} (v : Fin n → ℝ) :
    energy v = dotProduct v v := by
  simp only [energy, dotProduct, pow_two]

lemma energy_mulVec_of_transpose_mul {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (h : U.transpose * U = 1) (v : Fin n → ℝ) : energy (U.mulVec v) = energy v := by
  rw [energy_eq_dotProduct, energy_eq_dotProduct, 𝕄                       ,
    ← 𝔩                      , 𝔨                   , h, 𝔫                ]

lemma sMin_mul_orthogonal_left {n : ℕ} (U B : Matrix (Fin n) (Fin n) ℝ)
    (h : U.transpose * U = 1) : sMin (U * B) = sMin B := by
  unfold sMin
  apply congrArg sInf
  ext r
  change (∃ v, energy v = 1 ∧ r = 𝒞         (energy ((U * B).mulVec v))) ↔
    (∃ v, energy v = 1 ∧ r = 𝒞         (energy (B.mulVec v)))
  simp only [← 𝒲                   , energy_mulVec_of_transpose_mul U h]

lemma sMin_mul_orthogonal_right {n : ℕ} (B U : Matrix (Fin n) (Fin n) ℝ)
    (h₁ : U.transpose * U = 1) (h₂ : U * U.transpose = 1) : sMin (B * U) = sMin B := by
  unfold sMin
  apply congrArg sInf
  ext r
  change (∃ v, energy v = 1 ∧ r = 𝒞         (energy ((B * U).mulVec v))) ↔
    (∃ v, energy v = 1 ∧ r = 𝒞         (energy (B.mulVec v)))
  simp only [← 𝒲                   ]
  constructor
  · rintro ⟨v, hv, hr⟩
    exact ⟨U.mulVec v, (energy_mulVec_of_transpose_mul U h₁ v).trans hv, hr⟩
  · rintro ⟨v, hv, hr⟩
    refine ⟨U.transpose.mulVec v, ?_, ?_⟩
    · rw [energy_mulVec_of_transpose_mul _ (by simpa using h₂), hv]
    · simpa [𝒲                   , h₂] using hr

lemma sMin_diagonal_min_abs {n : ℕ} (hn : 0 < n) (d : Fin n → ℝ) :
    ∃ i : Fin n, sMin (𝒬               d) = |d i| ∧ ∀ j : Fin n, |d i| ≤ |d j| := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, _, hmin⟩ := 𝕥                       𝔒           (fun i : Fin n => |d i|)
    𝕖                   
  have hmin (j : Fin n) := hmin j (𝓁               j)
  have henergy : energy (Pi.single i 1 : Fin n → ℝ) = 1 := by
    simp [energy, Pi.single_apply, ite_pow]
  have hup := sMin_le_unit (𝒬               d) (Pi.single i 1) henergy
  have hident : 𝒞         (energy ((𝒬               d).mulVec (Pi.single i 1))) = |d i| := by
    rw [𝓩                            ]
    simp [energy, Pi.single_apply, ite_pow, 𝓚                  ]
  rw [hident] at hup
  refine ⟨i, le_antisymm hup ?_, hmin⟩
  apply le_csInf
  · exact ⟨_, Pi.single i 1, henergy, rfl⟩
  · rintro r ⟨v, hv, rfl⟩
    change energy v = 1 at hv
    change |d i| ≤ 𝒞         (energy ((𝒬               d).mulVec v))
    apply 𝕻                    
    calc
      |d i| ^ 2 = |d i| ^ 2 * energy v := by rw [hv, mul_one]
      _ = ∑ j, |d i| ^ 2 * v j ^ 2 := by rw [energy, 𝓆             ]
      _ ≤ energy ((𝒬               d).mulVec v) := by
        unfold energy
        apply 𝓈                
        intro j _
        rw [𝓒                     , mul_pow, ← sq_abs (d j)]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (hmin j) 2) (sq_nonneg _)

lemma sMin_hermitian_min_abs {n : ℕ} (hn : 0 < n) (B : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.IsHermitian) :
    ∃ i : Fin n, sMin B = |hB.eigenvalues i| ∧
      ∀ j : Fin n, |hB.eigenvalues i| ≤ |hB.eigenvalues j| := by
  let U : Matrix (Fin n) (Fin n) ℝ := hB.eigenvectorUnitary
  have hstar : star U = U.transpose := by ext i j; rfl
  have hleft : U.transpose * U = 1 := hstar ▸ Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hright : U * U.transpose = 1 := hstar ▸ Unitary.coe_mul_star_self hB.eigenvectorUnitary
  have hs : B = U * 𝒬               hB.eigenvalues * U.transpose := by
    calc
      B = Unitary.conjStarAlgAut ℝ _ hB.eigenvectorUnitary
          (𝒬               (RCLike.ofReal ∘ hB.eigenvalues)) := hB.spectral_theorem
      _ = U * 𝒬               hB.eigenvalues * U.transpose := by
        rw [Unitary.conjStarAlgAut_apply]
        change U * 𝒬               (RCLike.ofReal ∘ hB.eigenvalues) * star U = _
        rw [hstar]
        rfl
  have hmin : sMin B = sMin (𝒬               hB.eigenvalues) := by
    calc
      sMin B = sMin (U * 𝒬               hB.eigenvalues * U.transpose) := congrArg sMin hs
      _ = sMin (U * 𝒬               hB.eigenvalues) :=
        sMin_mul_orthogonal_right _ _ (by simpa using hright) (by simpa using hleft)
      _ = _ := sMin_mul_orthogonal_left _ _ hleft
  rw [hmin]
  exact sMin_diagonal_min_abs hn _


noncomputable def signedDet (n : ℕ) (a x s : ℝ) : ℝ :=
  (shifted n x a - s • reversal n).det

lemma signedDet_mul_reversal_det (n : ℕ) (a x s : ℝ) :
    signedDet n a x s * (reversal n).det = (signedMatrix n x a - s • 1).det := by
  rw [signedDet, ← 𝔐             , sub_mul, smul_mul_assoc, reversal_mul_reversal, signedMatrix]

lemma reversal_det_sq (n : ℕ) : (reversal n).det ^ 2 = 1 := by
  rw [pow_two, ← 𝔐             , reversal_mul_reversal, 𝕏             ]

lemma signedDet_mul_reversal_eq_prod (n : ℕ) (a x s : ℝ) :
    signedDet n a x s * (reversal n).det =
      ∏ i : Fin n, ((signedMatrix_isHermitian n x a).eigenvalues i - s) := by
  rw [signedDet_mul_reversal_det]
  have hdiag : (s • (1 : Matrix (Fin n) (Fin n) ℝ)) = 𝓌             (Fin n) s := by
    ext i j
    by_cases hij : i = j <;> simp [hij, 𝓘                  ]
  rw [hdiag, ← neg_sub, 𝕐             , ← 𝓸                   ,
    (signedMatrix_isHermitian n x a).charpoly_eq]
  simp only [Fintype.card_fin, 𝔙                   , 𝓔                  , 𝓗                ,
    𝔡                ]
  let f : Fin n → ℝ := fun i => s - ↑((signedMatrix_isHermitian n x a).eigenvalues i)
  change (-1) ^ n * (∏ i : Fin n, f i) = _
  calc
    _ = ∏ i : Fin n, -(f i) := by
      simpa only [𝕦              ] using (𝕝               (s := (𝔒           : Finset (Fin n))) f).symm
    _ = _ := by
      apply 𝓧                 rfl
      intro i hi
      change -(s - (signedMatrix_isHermitian n x a).eigenvalues i) = _
      rw [neg_sub]

lemma signedDet_eq_zero_iff (n : ℕ) (a x s : ℝ) :
    signedDet n a x s = 0 ↔ ∃ i : Fin n, (signedMatrix_isHermitian n x a).eigenvalues i = s := by
  have hne : (reversal n).det ≠ 0 := by
    intro h
    simpa [h] using reversal_det_sq n
  have he : (signedDet n a x s * (reversal n).det = 0) ↔
      (∏ i : Fin n, ((signedMatrix_isHermitian n x a).eigenvalues i - s)) = 0 := by
    rw [signedDet_mul_reversal_eq_prod]
  simpa only [mul_eq_zero, hne, or_false, 𝕠                      , 𝓁              , true_and,
    sub_eq_zero] using he

lemma signedDet_mul_negative (n : ℕ) (a x s : ℝ) :
    signedDet n a x s * signedDet n a x (-s) =
      ∏ i : Fin n, ((signedMatrix_isHermitian n x a).eigenvalues i ^ 2 - s ^ 2) := by
  calc
    signedDet n a x s * signedDet n a x (-s) =
        (signedDet n a x s * (reversal n).det) *
          (signedDet n a x (-s) * (reversal n).det) := by
      rw [show (signedDet n a x s * (reversal n).det) *
          (signedDet n a x (-s) * (reversal n).det) =
          signedDet n a x s * signedDet n a x (-s) * (reversal n).det ^ 2 by ring,
        reversal_det_sq, mul_one]
    _ = _ := by
      rw [signedDet_mul_reversal_eq_prod, signedDet_mul_reversal_eq_prod, ← 𝓰                      ]
      exact 𝓧                 rfl (fun i _ => by ring)

lemma sMin_shifted_signedDet {n : ℕ} (hn : 0 < n) (a x : ℝ) :
    ∃ s : ℝ, signedDet n a x s = 0 ∧ sMin (shifted n x a) = |s| ∧
      ∀ t : ℝ, signedDet n a x t = 0 → |s| ≤ |t| := by
  obtain ⟨i, hei, hmin⟩ := sMin_hermitian_min_abs hn (signedMatrix n x a)
    (signedMatrix_isHermitian n x a)
  refine ⟨_, (signedDet_eq_zero_iff n a x _).mpr ⟨i, rfl⟩, ?_, ?_⟩
  · simpa only [signedMatrix, sMin_mul_reversal] using hei
  · intro t ht
    obtain ⟨j, rfl⟩ := (signedDet_eq_zero_iff n a x t).mp ht
    exact hmin j

lemma recurrence_sine (r θ : ℝ) (k : ℕ) :
    recurrence (r ^ 2) (2 * r * 𝒦        θ) (k + 1) * 𝒢        θ =
      r ^ k * 𝒢        ((k + 1 : ℕ) * θ) := by
  induction k using 𝓾                    with
  | zero => simp [recurrence]
  | one =>
    norm_num [recurrence, 𝔎               ]
    ring
  | more k h₀ h₁ =>
    simp only [Nat.cast_add, 𝒾           , Nat.cast_ofNat] at h₀ h₁ ⊢
    have hrec :
        recurrence (r ^ 2) (2 * r * 𝒦        θ) (k + 2 + 1) =
          (2 * r * 𝒦        θ) * recurrence (r ^ 2) (2 * r * 𝒦        θ) (k + 2) -
            r ^ 2 * recurrence (r ^ 2) (2 * r * 𝒦        θ) (k + 1) := rfl
    rw [hrec, sub_mul, mul_assoc (2 * r * 𝒦        θ), mul_assoc (r ^ 2), h₀, h₁,
      pow_add, pow_add]
    have hsin :
        𝒢        (((k : ℝ) + 2 + 1) * θ) = 2 * 𝒦        θ *
          𝒢        (((k : ℝ) + 1 + 1) * θ) - 𝒢        (((k : ℝ) + 1) * θ) := by
      let t := ((k : ℝ) + 1 + 1) * θ
      rw [show ((k : ℝ) + 2 + 1) * θ = t + θ by dsimp [t]; ring,
        show ((k : ℝ) + 1) * θ = t - θ by dsimp [t]; ring,
        𝕴           , 𝕮           ]
      ring
    rw [hsin]
    ring

lemma recurrence_zero_at_mu {n k : ℕ} (a : ℝ) (ha : 0 ≤ a) (hk : 1 ≤ k) (hkn : k ≤ n) :
    recurrence a (μ n a k) (n + 1) = 0 := by
  let θ := (k : ℝ) * Real.pi / ((n : ℝ) + 1)
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hθ : 0 < θ := by
    have hp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    positivity
  have hθp : θ < Real.pi := by
    have hlt : (k : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (show k < n + 1 by omega)
    dsimp [θ]
    rw [div_lt_iff₀ hn]
    simpa only [mul_comm] using mul_lt_mul_of_pos_right hlt 𝒜          
  have hs := 𝒩                            hθ hθp
  have he := recurrence_sine (𝒞         a) θ n
  rw [𝒯            ha] at he
  have hmul : ((n + 1 : ℕ) : ℝ) * θ = (k : ℝ) * Real.pi := by
    push_cast
    dsimp [θ]
    field_simp
  rw [hmul, 𝕳                  , mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_right hs.ne'

lemma sMin_nonneg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ sMin B := by
  apply 𝕵               
  rintro _ ⟨v, _, rfl⟩
  exact 𝒳                _

lemma sMin_zero_at_mu {n k : ℕ} (a : ℝ) (ha : 0 ≤ a) (hk : 1 ≤ k) (hkn : k ≤ n) :
    sMin (shifted n (μ n a k) a) = 0 := by
  apply le_antisymm _ (sMin_nonneg _)
  simpa only [recurrence_zero_at_mu a ha hk hkn, abs_zero, zero_div] using
    sMin_le_recurrence (show 0 < n by omega) a (μ n a k)


lemma energy_single_one {n : ℕ} (i : Fin n) :
    energy (Pi.single i 1 : Fin n → ℝ) = 1 := by
  simp [energy, Pi.single_apply, ite_pow]

lemma sMin_values_nonempty {n : ℕ} (hn : 0 < n) (B : Matrix (Fin n) (Fin n) ℝ) :
    {r : ℝ | ∃ v : Fin n → ℝ, energy v = 1 ∧
      r = 𝒞         (energy (B.mulVec v))}.Nonempty :=
  ⟨_, Pi.single ⟨0, hn⟩ 1, energy_single_one _, rfl⟩

lemma sqrt_energy_eq_norm {n : ℕ} (v : Fin n → ℝ) :
    𝒞         (energy v) = ‖WithLp.toLp 2 v‖ := by
  change 𝒞         (∑ i, ((WithLp.toLp 2 v).ofLp i) ^ 2) = _
  rw [← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v), 𝒽            (norm_nonneg _)]

lemma shifted_sub (n : ℕ) (a x y : ℝ) :
    shifted n x a - shifted n y a = (x - y) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simp only [shifted, sub_smul]
  abel

lemma sMin_shifted_le_add_abs {n : ℕ} (hn : 0 < n) (a x y : ℝ) :
    sMin (shifted n x a) ≤ sMin (shifted n y a) + |x - y| := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (sMin_values_nonempty hn _)
  rintro _ ⟨v, hv, rfl⟩
  change energy v = 1 at hv
  have hv' : ‖WithLp.toLp 2 v‖ = 1 := by
    rw [← sqrt_energy_eq_norm, hv, 𝕫            ]
  apply sub_le_iff_le_add.mpr
  refine (sMin_le_unit _ v hv).trans ?_
  simp only [sqrt_energy_eq_norm]
  have hvec : (shifted n x a).mulVec v =
      (shifted n y a).mulVec v + (x - y) • v := by
    have h := congrArg (fun B : Matrix (Fin n) (Fin n) ℝ => B.mulVec v) (shifted_sub n a x y)
    change (shifted n x a - shifted n y a).mulVec v = _ at h
    rw [𝓿                , 𝓠                 , 𝓇                ] at h
    exact eq_add_of_sub_eq' h
  rw [hvec, WithLp.toLp_add, WithLp.toLp_smul]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul, hv', mul_one, 𝕷               ])

lemma sMin_shifted_lipschitz {n : ℕ} (hn : 0 < n) (a : ℝ) :
    LipschitzWith 1 (fun x : ℝ => sMin (shifted n x a)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, 𝖀           ]
  apply abs_le.mpr
  constructor
  · have h := sMin_shifted_le_add_abs hn a y x
    rw [abs_sub_comm y x] at h
    linarith
  · linarith [sMin_shifted_le_add_abs hn a x y]

lemma shifted_kernel_multiple {n : ℕ} (hn : 0 < n) (a x : ℝ)
    (v : Fin n → ℝ) (hv : (shifted n x a).mulVec v = 0) :
    ∀ (i : ℕ) (hi : i < n), v ⟨i, hi⟩ =
      v ⟨0, hn⟩ * recurrence a x (i + 1) := by
  intro i
  induction i using 𝓾                    with
  | zero => intro hi; simp [recurrence]
  | one =>
    intro hi
    have h := congrFun hv (⟨0, hn⟩ : Fin n)
    rw [shifted_mulVec_apply] at h
    simp only [zero_add, hi, dite_true, Nat.lt_irrefl, dite_false, sub_zero,
      Pi.zero_apply] at h
    rw [show recurrence a x 2 = x by norm_num [recurrence]]
    linarith
  | more k h₀ h₁ =>
    intro hi
    have hk₁ : k + 1 < n := by omega
    have hk : k < n := by omega
    have hh := congrFun hv (⟨k + 1, hk₁⟩ : Fin n)
    rw [shifted_mulVec_apply] at hh
    simp only [hi, dite_true, Nat.zero_lt_succ, Nat.add_sub_cancel, Pi.zero_apply] at hh
    rw [h₀ hk, h₁ hk₁] at hh
    change v ⟨k + 2, hi⟩ =
      v ⟨0, hn⟩ * (x * recurrence a x (k + 2) - a * recurrence a x (k + 1))
    linarith

lemma shifted_det_zero_iff_recurrence {n : ℕ} (hn : 0 < n) (a x : ℝ) :
    (shifted n x a).det = 0 ↔ recurrence a x (n + 1) = 0 := by
  rw [← 𝕃                               ]
  constructor
  · rintro ⟨v, hvne, hv⟩
    have hc : v ⟨0, hn⟩ ≠ 0 := by
      intro h
      apply hvne
      funext i
      exact (shifted_kernel_multiple hn a x v hv i i.isLt).trans (by simp [h])
    have hlast := congrFun hv (⟨n - 1, by omega⟩ : Fin n)
    rw [shifted_mulVec_apply] at hlast
    simp only [show n - 1 + 1 = n by omega, lt_irrefl, dite_false,
      sub_zero, Pi.zero_apply] at hlast
    rw [shifted_kernel_multiple hn a x v hv (n - 1) (by omega),
      show n - 1 + 1 = n by omega] at hlast
    have hlo : (if hz : 0 < n - 1 then a * v ⟨n - 1 - 1, by omega⟩ else 0) =
        a * (v ⟨0, hn⟩ * recurrence a x (n - 1)) := by
      split_ifs with hz
      · rw [shifted_kernel_multiple hn a x v hv (n - 1 - 1) (by omega),
          show n - 1 - 1 + 1 = n - 1 by omega]
      · simp [show n - 1 = 0 by omega, recurrence]
    rw [hlo] at hlast
    have hre : recurrence a x (n + 1) = x * recurrence a x n - a * recurrence a x (n - 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rfl
    apply (mul_eq_zero.mp ?_).resolve_left hc
    rw [hre]
    nlinarith only [hlast]
  · intro h
    refine ⟨trialVector n a x, ?_, ?_⟩
    · intro hz
      have h1 := congrFun hz (⟨0, hn⟩ : Fin n)
      simp [trialVector, recurrence] at h1
    · funext i
      simp [shifted_trialVector_apply, h]

lemma sMin_shifted_eq_zero_iff {n : ℕ} (hn : 0 < n) (a x : ℝ) :
    sMin (shifted n x a) = 0 ↔ recurrence a x (n + 1) = 0 := by
  obtain ⟨s, hs, he, hleast⟩ := sMin_shifted_signedDet hn a x
  have hzero : signedDet n a x 0 = (shifted n x a).det := by simp [signedDet]
  constructor
  · intro h
    rw [he, abs_eq_zero] at h
    rw [h, hzero] at hs
    exact (shifted_det_zero_iff_recurrence hn a x).mp hs
  · intro h
    rw [he]
    refine le_antisymm ?_ (abs_nonneg _)
    simpa using hleast 0 (hzero.trans ((shifted_det_zero_iff_recurrence hn a x).mpr h))

end OMA.X_mo_511211


namespace OMA.X_mo_511211

open Matrix

noncomputable def interiorPair (x s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-s, x; x, -s]

noncomputable def pairLink (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, -1; -a, 0]

def prependBlock {k : ℕ} {ι : Type*}
    (A : Matrix (Fin k) (Fin k) ℝ)
    (E : Matrix (Fin k) (Fin 2) ℝ) (F : Matrix (Fin 2) (Fin k) ℝ)
    (K : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ) :
    Matrix (Fin k ⊕ (Fin 2 ⊕ ι)) (Fin k ⊕ (Fin 2 ⊕ ι)) ℝ :=
  𝒪                 A (fun i => Sum.elim (E i) fun _ => 0)
    (fun i => Sum.elim F (fun _ _ => 0) i) K

lemma prependBlock_det {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix (Fin k) (Fin k) ℝ)
    (E : Matrix (Fin k) (Fin 2) ℝ) (F : Matrix (Fin 2) (Fin k) ℝ)
    (H : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 2) ι ℝ) (C : Matrix ι (Fin 2) ℝ)
    (D : Matrix ι ι ℝ) [Invertible D] :
    (prependBlock A E F (𝒪                 H B C D)).det =
      D.det * (𝒪                 A E F (H - B * ⅟D * C)).det := by
  let W : Matrix (Fin k ⊕ Fin 2) ι ℝ := fun i j => Sum.elim (fun _ => 0) (fun l => B l j) i
  let Z : Matrix ι (Fin k ⊕ Fin 2) ℝ := fun i => Sum.elim (fun _ => 0) (C i)
  let e : (Fin k ⊕ Fin 2) ⊕ ι ≃ Fin k ⊕ (Fin 2 ⊕ ι) := Equiv.sumAssoc _ _ _
  have hm :
      (prependBlock A E F (𝒪                 H B C D)).submatrix e e =
        𝒪                 (𝒪                 A E F H) W Z D := by
    apply 𝓑         
    rintro ((i | i) | i) ((j | j) | j) <;> rfl
  have hsub :
      𝒪                 A E F H - W * ⅟D * Z =
        𝒪                 A E F (H - B * ⅟D * C) := by
    apply 𝓑         
    rintro (i | i) (j | j) <;>
      simp only [𝓨               , Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, 𝕀               ] <;>
      simp [W, Z]
  rw [← 𝒵                               e, hm, Matrix.det_fromBlocks₂₂, hsub]

def minorPair {ι : Type*} (K : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ) (i j : Fin 2) :
    Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) ℝ :=
  K.submatrix (Sum.map (fun _ => i) id) (Sum.map (fun _ => j) id)

lemma minorPair_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 2) ι ℝ) (C : Matrix ι (Fin 2) ℝ)
    (D : Matrix ι ι ℝ) [Invertible D] (i j : Fin 2) :
    (minorPair (𝒪                 H B C D) i j).det = D.det * (H - B * ⅟D * C) i j := by
  have hblock :
      minorPair (𝒪                 H B C D) i j =
      𝒪                 (fun (_ _ : Fin 1) => H i j) (fun (_ : Fin 1) v => B i v)
        (fun v (_ : Fin 1) => C v j) D := by
    ext (r | r) (c | c) <;> rfl
  rw [hblock]
  have hdet := Matrix.det_fromBlocks₂₂ (fun (_ _ : Fin 1) => H i j)
    (fun (_ : Fin 1) v => B i v) (fun v (_ : Fin 1) => C v j) D
  rw [hdet, 𝓣                 ]
  rfl

lemma prependBlock_minorPair {ι : Type*} (A E F : Matrix (Fin 2) (Fin 2) ℝ)
    (K : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ) (i j : Fin 2) :
    minorPair (prependBlock A E F K) i j =
      prependBlock (fun (_ _ : Fin 1) => A i j) (fun (_ : Fin 1) v => E i v)
        (fun v (_ : Fin 1) => F v j) K := by
  apply 𝓑         
  rintro (u | (u | u)) (v | (v | v)) <;> rfl

lemma det_block_fin2 {H : Matrix (Fin 2) (Fin 2) ℝ} (u v w a x s : ℝ)
    (h00 : H 0 0 = u) (h11 : H 1 1 = v) (h01 : H 0 1 = w) (h10 : H 1 0 = w) :
    (𝒪                 (interiorPair x s) (pairLink a) (pairLink a).transpose H).det =
      (s ^ 2 - x ^ 2) * (u * v - w ^ 2) + s * (a ^ 2 * v + u) - 2 * a * x * w + a ^ 2 := by
  let e : Fin 4 ≃ Fin 2 ⊕ Fin 2 := (finSumFinEquiv (m := 2) (n := 2)).symm
  rw [← 𝒵                               e]
  have hh : (𝒪                 (interiorPair x s) (pairLink a) (pairLink a).transpose H).submatrix e e =
      !![-s, x, 0, -1; x, -s, -a, 0; 0, -a, u, w; -1, 0, w, v] := by
    ext i j
    fin_cases i <;> fin_cases j <;> first
    | exact h00
    | exact h11
    | exact h01
    | exact h10
    | rfl
  rw [hh, 𝕎                       ]
  simp only [Fin.sum_univ_four, 𝓖                   ]
  simp [𝔲               , Fin.succAbove, Fin.lt_def]
  ring

lemma det_three_border (D : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ)
    (C : Matrix (Fin 2) (Fin 1) ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ) :
    (𝒪                 D B C H).det =
      D 0 0 * (H 0 0 * H 1 1 - H 0 1 * H 1 0) -
      B 0 0 * (C 0 0 * H 1 1 - H 0 1 * C 1 0) +
      B 0 1 * (C 0 0 * H 1 0 - H 0 0 * C 1 0) := by
  let e : Fin 3 ≃ Fin 1 ⊕ Fin 2 := (finSumFinEquiv (m := 1) (n := 2)).symm
  rw [← 𝒵                               e]
  have hh : (𝒪                 D B C H).submatrix e e =
      !![D 0 0, B 0 0, B 0 1; C 0 0, H 0 0, H 0 1; C 1 0, H 1 0, H 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hh, 𝓖                   ]
  simp
  ring

lemma det_block_fin1 {H : Matrix (Fin 2) (Fin 2) ℝ} (u v w a x s : ℝ)
    (h00 : H 0 0 = u) (h11 : H 1 1 = v) (h01 : H 0 1 = w) (h10 : H 1 0 = w)
    (i j : Fin 2) :
    (𝒪                 (fun (_ _ : Fin 1) => interiorPair x s i j)
       (fun (_ : Fin 1) k => pairLink a i k) (fun k (_ : Fin 1) => pairLink a j k) H).det =
      if i = j then
        if i = 0 then -s * (u * v - w ^ 2) - u else -s * (u * v - w ^ 2) - a ^ 2 * v
      else x * (u * v - w ^ 2) + a * w := by
  have hb := det_three_border (fun (_ _ : Fin 1) => interiorPair x s i j)
    (fun (_ : Fin 1) k => pairLink a i k) (fun k (_ : Fin 1) => pairLink a j k) H
  refine hb.trans ?_
  rw [h00, h11, h01, h10]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.ext_iff, interiorPair, pairLink] <;> first | exact Or.inl trivial | (ring; try exact Or.inl trivial)


structure FoldData where
  d : ℝ
  p : ℝ
  q : ℝ
  c : ℝ
  r : ℝ

noncomputable def FoldData.transfer (a x s : ℝ) (v : FoldData) : FoldData :=
  ⟨(s ^ 2 - x ^ 2) * v.d + s * (a ^ 2 * v.p + v.q) - 2 * a * x * v.c + a ^ 2 * v.r,
    -s * v.d - a ^ 2 * v.p, -s * v.d - v.q, x * v.d + a * v.c, v.d⟩

noncomputable def FoldData.minors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ) : FoldData :=
  ⟨K.det, (minorPair K 1 1).det, (minorPair K 0 0).det, (minorPair K 1 0).det,
    (K.submatrix Sum.inr Sum.inr).det⟩

lemma FoldData.ext' {v w : FoldData} (hd : v.d = w.d) (hp : v.p = w.p)
    (hq : v.q = w.q) (hc : v.c = w.c) (hr : v.r = w.r) : v = w := by
  cases v
  cases w
  cases hd
  cases hp
  cases hq
  cases hc
  cases hr
  rfl

noncomputable def FoldData.coords (v : FoldData) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (v.d, v.p, v.q, v.c, v.r)

lemma FoldData.coords_injective : 𝔤                  FoldData.coords := by
  intro v w h
  exact FoldData.ext' (congrArg (·.1) h) (congrArg (·.2.1) h) (congrArg (·.2.2.1) h)
    (congrArg (·.2.2.2.1) h) (congrArg (·.2.2.2.2) h)

lemma fold_step_invertible {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.IsSymm) (B : Matrix (Fin 2) ι ℝ)
    (D : Matrix ι ι ℝ) (hD : D.IsSymm) [Invertible D] (a x s : ℝ) :
    FoldData.minors (prependBlock (interiorPair x s) (pairLink a) (pairLink a).transpose
      (𝒪                 H B B.transpose D)) =
      (FoldData.minors (𝒪                 H B B.transpose D)).transfer a x s := by
  let C := H - B * ⅟D * B.transpose
  let K := 𝒪                 H B B.transpose D
  have hC : C.IsSymm := by
    change C.transpose = C
    unfold C
    rw [𝔭                   , 𝓷                   , 𝓷                   ,
      𝔬                         , invOf_eq_nonsing_inv, 𝔯                           ,
      show D.transpose = D by exact hD, show H.transpose = H by exact hH, 𝓐               ]
  have h10 : C 1 0 = C 0 1 := congrFun (congrFun hC 0) 1
  have hm := minorPair_det H B B.transpose D
  have hK : K.det = D.det * (C 0 0 * C 1 1 - C 0 1 ^ 2) := by
    rw [show K.det = D.det * C.det from Matrix.det_fromBlocks₂₂ H B B.transpose D,
      𝓢                 , h10]
    ring
  have hr : (K.submatrix Sum.inr Sum.inr).det = D.det := rfl
  have hpre (i j : Fin 2) := prependBlock_det
    (fun (_ _ : Fin 1) => interiorPair x s i j) (fun (_ : Fin 1) v => pairLink a i v)
    (fun v (_ : Fin 1) => pairLink a j v) H B B.transpose D
  apply FoldData.ext'
  · change (prependBlock _ _ _ K).det = (s ^ 2 - x ^ 2) * K.det +
      s * (a ^ 2 * (minorPair K 1 1).det + (minorPair K 0 0).det) -
      2 * a * x * (minorPair K 1 0).det + a ^ 2 * (K.submatrix Sum.inr Sum.inr).det
    rw [prependBlock_det (interiorPair x s) (pairLink a) (pairLink a).transpose H B _ D]
    rw [det_block_fin2 (C 0 0) (C 1 1) (C 0 1) a x s rfl rfl rfl h10,
      hK, hm 1 1, hm 0 0, hm 1 0, hr]
    change _ = _ + s * (a ^ 2 * (D.det * C 1 1) + D.det * C 0 0) -
      2 * a * x * (D.det * C 1 0) + _
    rw [h10]
    ring
  · change (minorPair (prependBlock _ _ _ K) 1 1).det =
      -s * K.det - a ^ 2 * (minorPair K 1 1).det
    rw [prependBlock_minorPair]
    refine (hpre 1 1).trans ?_
    have hh := det_block_fin1 (H := C) (C 0 0) (C 1 1) (C 0 1) a x s rfl rfl rfl h10 1 1
    rw [hh, hK, hm 1 1]
    simp only [if_true, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
    change _ = _ - a ^ 2 * (D.det * C 1 1)
    ring
  · change (minorPair (prependBlock _ _ _ K) 0 0).det = -s * K.det - (minorPair K 0 0).det
    rw [prependBlock_minorPair]
    refine (hpre 0 0).trans ?_
    have hh := det_block_fin1 (H := C) (C 0 0) (C 1 1) (C 0 1) a x s rfl rfl rfl h10 0 0
    rw [hh, hK, hm 0 0]
    simp only [if_true]
    change _ = _ - D.det * C 0 0
    ring
  · change (minorPair (prependBlock _ _ _ K) 1 0).det = x * K.det + a * (minorPair K 1 0).det
    rw [prependBlock_minorPair]
    refine (hpre 1 0).trans ?_
    have hh := det_block_fin1 (H := C) (C 0 0) (C 1 1) (C 0 1) a x s rfl rfl rfl h10 1 0
    rw [hh, hK, hm 1 0]
    simp only [if_neg (show (1 : Fin 2) ≠ 0 by decide)]
    change _ = _ + a * (D.det * C 1 0)
    rw [h10]
    ring
  · rfl


lemma extend_symmetric_matrices {ι Y : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace Y] [T2Space Y] (D : Matrix ι ι ℝ) (hD : D.IsSymm)
    (f g : Matrix ι ι ℝ → Y) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ T : Matrix ι ι ℝ, T.IsSymm → T.det ≠ 0 → f T = g T) :
    f D = g D := by
  let P := (-D).charpoly
  have hP : P ≠ 0 := 𝕓                     (-D) |>.ne_zero
  have hDense : Dense ((P.rootSet ℝ)ᶜ) := (P.rootSet_finite ℝ).countable.dense_compl ℝ
  let U : ℝ → Matrix ι ι ℝ := fun t => 𝓌             ι t + D
  have hU : Continuous U := by
    unfold U
    have he : (fun t : ℝ => 𝓌             ι t) = fun t => t • (1 : Matrix ι ι ℝ) := by
      ext t i j
      by_cases hij : i = j <;> simp [hij, 𝓘                  ]
    have hc : Continuous (fun t : ℝ => 𝓌             ι t) := by
      rw [he]
      fun_prop
    exact hc.add continuous_const
  have hi : ∀ t ∈ (P.rootSet ℝ)ᶜ, f (U t) = g (U t) := by
    intro t ht
    have hs : (U t).IsSymm := by
      change (𝓌             ι t + D).transpose = 𝓌             ι t + D
      simp [𝔱                   , 𝓘                  , show D.transpose = D by exact hD]
    have hv : (U t).det ≠ 0 := by
      intro hz
      apply ht
      rw [𝔗                            hP]
      change P.eval t = 0
      simpa [P, U, 𝓸                   , sub_neg_eq_add] using hz
    exact h _ hs hv
  have he := Continuous.ext_on hDense (hf.comp hU) (hg.comp hU) hi
  have he0 := congrFun he 0
  simpa [U, 𝓥                ] using he0

lemma continuous_fromBlocks_tail {ι : Type*} (H : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 2) ι ℝ) :
    Continuous (fun D : Matrix ι ι ℝ => 𝒪                 H B B.transpose D) := by
  apply continuous_pi
  rintro (i | i) <;> apply continuous_pi <;> rintro (j | j) <;>
    first | exact continuous_const | exact (continuous_apply j).comp (continuous_apply i)

lemma continuous_prependBlock {k : ℕ} {ι : Type*} (A : Matrix (Fin k) (Fin k) ℝ)
    (E : Matrix (Fin k) (Fin 2) ℝ) (F : Matrix (Fin 2) (Fin k) ℝ) :
    Continuous (fun K : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ => prependBlock A E F K) := by
  apply continuous_pi
  rintro (i | i) <;> apply continuous_pi <;> rintro (j | j) <;>
    first | exact continuous_const | exact (continuous_apply j).comp (continuous_apply i)

lemma continuous_minors_coords {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Continuous (fun K : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ =>
      (FoldData.minors K).coords) := by
  have hminor (i j : Fin 2) : Continuous (fun K : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ =>
      minorPair K i j) := by
    apply continuous_pi
    intro u
    apply continuous_pi
    intro v
    change Continuous fun K : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ =>
      K (Sum.map (fun _ => i) id u) (Sum.map (fun _ => j) id v)
    exact (continuous_apply _).comp (continuous_apply _)
  have ht : Continuous (fun K : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ =>
      K.submatrix (Sum.inr : ι → Fin 2 ⊕ ι) Sum.inr) := by
    apply continuous_pi
    intro u
    apply continuous_pi
    intro v
    change Continuous fun K : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ => K (Sum.inr u) (Sum.inr v)
    exact (continuous_apply _).comp (continuous_apply _)
  unfold FoldData.coords FoldData.minors
  exact continuous_id.matrix_det.prodMk ((hminor 1 1).matrix_det.prodMk
    ((hminor 0 0).matrix_det.prodMk ((hminor 1 0).matrix_det.prodMk ht.matrix_det)))

lemma fold_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix (Fin 2) (Fin 2) ℝ) (hH : H.IsSymm) (B : Matrix (Fin 2) ι ℝ)
    (D : Matrix ι ι ℝ) (hD : D.IsSymm) (a x s : ℝ) :
    FoldData.minors (prependBlock (interiorPair x s) (pairLink a) (pairLink a).transpose
      (𝒪                 H B B.transpose D)) =
      (FoldData.minors (𝒪                 H B B.transpose D)).transfer a x s := by
  apply FoldData.coords_injective
  let f := fun T : Matrix ι ι ℝ => (FoldData.minors (prependBlock (interiorPair x s) (pairLink a)
    (pairLink a).transpose (𝒪                 H B B.transpose T))).coords
  let g := fun T : Matrix ι ι ℝ => ((FoldData.minors (𝒪                 H B B.transpose T)).transfer a x s).coords
  change f D = g D
  have htrail := continuous_fromBlocks_tail H B
  have hf : Continuous f := continuous_minors_coords.comp ((continuous_prependBlock
    (interiorPair x s) (pairLink a) (pairLink a).transpose).comp htrail)
  let G : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ × ℝ × ℝ :=
    fun v => ((s ^ 2 - x ^ 2) * v.1 + s * (a ^ 2 * v.2.1 + v.2.2.1) -
      2 * a * x * v.2.2.2.1 + a ^ 2 * v.2.2.2.2,
      -s * v.1 - a ^ 2 * v.2.1, -s * v.1 - v.2.2.1,
      x * v.1 + a * v.2.2.2.1, v.1)
  have hG : Continuous G := by unfold G; fun_prop
  have hg : Continuous g := hG.comp (continuous_minors_coords.comp htrail)
  apply extend_symmetric_matrices D hD f g hf hg
  intro T hT hne
  let : Invertible T := 𝕂                            T (isUnit_iff_ne_zero.mpr hne)
  exact congrArg FoldData.coords (fold_step_invertible H hH B T hT a x s)

end OMA.X_mo_511211


namespace OMA.X_mo_511211

noncomputable def FoldData.scale (t : ℝ) (v : FoldData) : FoldData :=
  ⟨t * v.d, t * v.p, t * v.q, t * v.c, t * v.r⟩

noncomputable def FoldData.step (a x s : ℝ) (v : FoldData) : FoldData :=
  (v.transfer a x s).scale (-1)

noncomputable def FoldData.seq (a x s : ℝ) (v : FoldData) : ℕ → FoldData
  | 0 => v
  | k + 1 => (FoldData.seq a x s v k).step a x s

noncomputable def foldC (a x s : ℝ) : ℝ := x ^ 2 + (1 - a) ^ 2 - s ^ 2

noncomputable def foldB (a x s : ℝ) : ℝ :=
  (1 + a ^ 2) * x ^ 2 + 2 * a * s ^ 2 + 2 * a ^ 2 - 2 * a - 2 * a ^ 3

noncomputable def foldInvariant (a x s : ℝ) (v : FoldData) : ℝ :=
  (1 - a) * (v.d + x * v.c - a * v.r) - s * a * v.p + s * v.q

lemma foldInvariant_step (a x s : ℝ) (v : FoldData) :
    foldInvariant a x s (v.step a x s) = a * foldInvariant a x s v := by
  simp only [foldInvariant, FoldData.step, FoldData.scale, FoldData.transfer]
  ring

lemma fold_seq_invariant (a x s : ℝ) (v : FoldData) (h : foldInvariant a x s v = 0)
    (m : ℕ) : foldInvariant a x s (v.seq a x s m) = 0 := by
  induction m with
  | zero => exact h
  | succ m ih => rw [FoldData.seq, foldInvariant_step, ih, mul_zero]

def FoldRec (C B Q : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ m, f (m + 4) - C * f (m + 3) + B * f (m + 2) -
    Q * C * f (m + 1) + Q ^ 2 * f m = 0

set_option maxHeartbeats 1000000 in
lemma fold_rec_aux (a x s : ℝ) (v : FoldData) :
    (v.seq a x s 4).d - foldC a x s * (v.seq a x s 3).d +
      foldB a x s * (v.seq a x s 2).d -
      a ^ 2 * foldC a x s * (v.seq a x s 1).d + (a ^ 2) ^ 2 * v.d =
      2 * a ^ 3 * (a - 1) * foldInvariant a x s v := by
  simp only [FoldData.seq, foldInvariant, FoldData.step, FoldData.scale, FoldData.transfer,
    foldC, foldB]
  ring

lemma fold_seq_add (a x s : ℝ) (v : FoldData) (m k : ℕ) :
    v.seq a x s (m + k) = (v.seq a x s m).seq a x s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (v.seq a x s (m + k)).step a x s = ((v.seq a x s m).seq a x s k).step a x s
    rw [ih]

lemma fold_rec (a x s : ℝ) (v : FoldData) (hv : foldInvariant a x s v = 0) :
    FoldRec (foldC a x s) (foldB a x s) (a ^ 2) (fun m => (v.seq a x s m).d) := by
  intro m
  simp only [fold_seq_add a x s v m]
  rw [fold_rec_aux, fold_seq_invariant a x s v hv m, mul_zero]

noncomputable def foldEven (a : ℝ) : FoldData := ⟨1, a⁻¹, 1, 0, a⁻¹⟩

noncomputable def foldOdd (x s : ℝ) : FoldData := ⟨x - s, 1, 1, -1, 0⟩

lemma even_invariant (a x s : ℝ) (ha : a ≠ 0) :
    foldInvariant a x s (foldEven a) = 0 := by
  simp only [foldInvariant, foldEven]
  field_simp
  ring

lemma odd_invariant (a x s : ℝ) : foldInvariant a x s (foldOdd x s) = 0 := by
  simp only [foldInvariant, foldOdd]
  ring

def foldCoeffs (C B Q : ℝ) (f : ℕ → ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (f 0, f 1 - C * f 0, f 2 - C * f 1 + B * f 0,
    f 3 - C * f 2 + B * f 1 - Q * C * f 0)

set_option maxHeartbeats 1500000 in
lemma foldEven_coeffs (a x s : ℝ) (ha : a ≠ 0) :
    foldCoeffs (foldC a x s) (foldB a x s) (a ^ 2) (fun m => ((foldEven a).seq a x s m).d) =
      (1, a - (1 + a ^ 2 + (1 + a) * s),
        a ^ 2 - a * (1 + a ^ 2 + (1 + a) * s), a ^ 3) := by
  simp only [foldCoeffs, FoldData.seq, FoldData.step, FoldData.scale, FoldData.transfer,
    foldEven, foldC, foldB, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_, ?_⟩ <;> field_simp <;> ring

set_option maxHeartbeats 1500000 in
lemma foldOdd_coeffs (a x s : ℝ) :
    foldCoeffs (foldC a x s) (foldB a x s) (a ^ 2) (fun m => ((foldOdd x s).seq a x s m).d) =
      (x - s, -(x * (1 + a ^ 2) + 2 * a * s), a ^ 2 * (x - s), 0) := by
  simp only [foldCoeffs, FoldData.seq, FoldData.step, FoldData.scale, FoldData.transfer,
    foldOdd, foldC, foldB, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_, ?_⟩ <;> ring

lemma fold_rec_unique (C B Q : ℝ) (f g : ℕ → ℝ)
    (hf : FoldRec C B Q f) (hg : FoldRec C B Q g)
    (h : foldCoeffs C B Q f = foldCoeffs C B Q g) : f = g := by
  have h0 : f 0 = g 0 := congrArg (·.1) h
  have h1 : f 1 = g 1 := by
    have hh := congrArg (·.2.1) h
    change f 1 - C * f 0 = g 1 - C * g 0 at hh
    rw [h0] at hh
    linarith only [hh]
  have h2 : f 2 = g 2 := by
    have hh := congrArg (·.2.2.1) h
    change f 2 - C * f 1 + B * f 0 = g 2 - C * g 1 + B * g 0 at hh
    rw [h0, h1] at hh
    linarith only [hh]
  have h3 : f 3 = g 3 := by
    have hh := congrArg (·.2.2.2) h
    change f 3 - C * f 2 + B * f 1 - Q * C * f 0 =
      g 3 - C * g 2 + B * g 1 - Q * C * g 0 at hh
    rw [h0, h1, h2] at hh
    linarith only [hh]
  funext m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < 4
    · interval_cases m <;> assumption
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
      have hz := hf k
      rw [ih (k + 3) (by omega), ih (k + 2) (by omega), ih (k + 1) (by omega), ih k (by omega)] at hz
      linarith only [hz, hg k]


noncomputable def toeU (m : ℤ) (t : ℝ) :=
  (𝒹                      ℝ m).eval t

lemma toeU_add_two (m : ℤ) (t : ℝ) :
    toeU (m + 2) t = 2 * t * toeU (m + 1) t - toeU m t := by
  simp only [toeU, 𝔍                             , 𝓔                  , 𝓯                  ,
    𝔜                    , 𝓗                ]

lemma toeU_neg_one (t : ℝ) : toeU (-1) t = 0 := by simp [toeU]
lemma toeU_zero (t : ℝ) : toeU 0 t = 1 := by simp [toeU]
lemma toeU_one (t : ℝ) : toeU 1 t = 2 * t := by simp [toeU]

def SecondRec (A Q : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ m, f (m + 2) - A * f (m + 1) + Q * f m = 0

lemma secondrec_cheb_aux (a t c d : ℝ) :
    SecondRec (2 * a * t) (a ^ 2)
      (fun m : ℕ => a ^ m * (c * toeU m t + d * toeU ((m : ℤ) - 1) t)) := by
  intro m
  push_cast
  have h0 := toeU_add_two (m : ℤ) t
  have h1 := toeU_add_two ((m : ℤ) - 1) t
  rw [show (m : ℤ) + 2 - 1 = ((m : ℤ) - 1) + 2 by omega, h0, h1,
    show ((m : ℤ) - 1) + 1 = m by omega,
    show (m : ℤ) + 1 - 1 = m by omega, pow_add, pow_succ]
  ring

lemma secondrec_fold (A B Q : ℝ) (f : ℕ → ℝ) (h : SecondRec A Q f) :
    FoldRec (A + B) (A * B + 2 * Q) Q f := by
  intro m
  linear_combination h (m + 2) - B * h (m + 1) + Q * h m

lemma fold_rec_combination (C B Q c d : ℝ) (f g : ℕ → ℝ)
    (hf : FoldRec C B Q f) (hg : FoldRec C B Q g) :
    FoldRec C B Q (fun m => c * f m + d * g m) := by
  intro m
  linear_combination c * hf m + d * hg m

lemma fold_coeffs_secondrec (A B Q f₀ f₁ : ℝ) (f : ℕ → ℝ)
    (hf : SecondRec A Q f) (h0 : f 0 = f₀) (h1 : f 1 - A * f 0 = f₁) :
    foldCoeffs (A + B) (A * B + 2 * Q) Q f =
      (f₀, f₁ - B * f₀, Q * f₀ - B * f₁, Q * f₁) := by
  simp only [foldCoeffs, Prod.mk.injEq]
  refine ⟨h0, ?_, ?_, ?_⟩
  · linear_combination h1 - B * h0
  · linear_combination hf 0 + Q * h0 - B * h1
  · linear_combination hf 1 - B * hf 0 + Q * h1

lemma fold_coeffs_combination (C B Q c d : ℝ) (f g : ℕ → ℝ)
    (f0 f1 f2 f3 g0 g1 g2 g3 : ℝ)
    (hf : foldCoeffs C B Q f = (f0, f1, f2, f3))
    (hg : foldCoeffs C B Q g = (g0, g1, g2, g3)) :
    foldCoeffs C B Q (fun m => c * f m + d * g m) =
      (c * f0 + d * g0, c * f1 + d * g1, c * f2 + d * g2, c * f3 + d * g3) := by
  simp only [foldCoeffs, Prod.mk.injEq] at hf hg ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination c * hf.1 + d * hg.1
  · linear_combination c * hf.2.1 + d * hg.2.1
  · linear_combination c * hf.2.2.1 + d * hg.2.2.1
  · linear_combination c * hf.2.2.2 + d * hg.2.2.2

noncomputable def foldZeta (a s : ℝ) : ℝ := (1 + a ^ 2 + (1 + a) * s) / (2 * a)

set_option maxHeartbeats 4000000 in
lemma foldEven_divided_difference (a x s u v : ℝ) (ha : a ≠ 0)
    (hC : 2 * a * u + 2 * a * v = foldC a x s)
    (hB : (2 * a * u) * (2 * a * v) + 2 * a ^ 2 = foldB a x s) (m : ℕ) :
    (u - v) * ((foldEven a).seq a x s m).d =
      a ^ m * ((u - foldZeta a s) * (toeU m u + toeU ((m : ℤ) - 1) u) -
        (v - foldZeta a s) * (toeU m v + toeU ((m : ℤ) - 1) v)) := by
  let c := foldZeta a s
  let f := fun k : ℕ => a ^ k * (toeU k u + toeU ((k : ℤ) - 1) u)
  let g := fun k : ℕ => a ^ k * (toeU k v + toeU ((k : ℤ) - 1) v)
  have hf : SecondRec (2 * a * u) (a ^ 2) f := by
    simpa [f] using secondrec_cheb_aux a u 1 1
  have hg : SecondRec (2 * a * v) (a ^ 2) g := by
    simpa [g] using secondrec_cheb_aux a v 1 1
  have hf0 : f 0 = 1 := by simp [f, toeU_zero, toeU_neg_one]
  have hg0 : g 0 = 1 := by simp [g, toeU_zero, toeU_neg_one]
  have hf1 : f 1 - (2 * a * u) * f 0 = a := by
    simp [f, toeU_one, toeU_zero, toeU_neg_one]
    ring
  have hg1 : g 1 - (2 * a * v) * g 0 = a := by
    simp [g, toeU_one, toeU_zero, toeU_neg_one]
    ring
  have hr₀ := fold_rec a x s (foldEven a) (even_invariant a x s ha)
  have hr₁ := fold_rec_combination (foldC a x s) (foldB a x s) _ (u - v) 0 _ _ hr₀ hr₀
  have hr₂ := fold_rec_combination (foldC a x s) (foldB a x s) _ (u-c) (c-v) f g
    (by simpa [hC, hB] using secondrec_fold (2*a*u) (2*a*v) _ f hf)
    (by
      have HR := secondrec_fold (2*a*v) (2*a*u) _ g hg
      rwa [add_comm (2*a*v), mul_comm (2*a*v), hC, hB] at HR)
  have hc0 := foldEven_coeffs a x s ha
  have hc1 := fold_coeffs_combination (foldC a x s) (foldB a x s) _ (u-v) 0 _ _
    _ _ _ _ _ _ _ _ hc0 hc0
  have hc2 := fold_coeffs_combination (foldC a x s) (foldB a x s) _ (u-c) (c-v) f g
    1 (a-2*a*v) (a^2-2*a*v*a) (a^2*a) 1 (a-2*a*u) (a^2-2*a*u*a) (a^2*a)
    (by simpa [hC, hB] using fold_coeffs_secondrec _ (2*a*v) _ 1 a f hf hf0 hf1)
    (by
      have HR := fold_coeffs_secondrec _ (2*a*u) _ 1 a g hg hg0 hg1
      rw [add_comm (2*a*v), mul_comm (2*a*v), hC, hB] at HR
      simpa [mul_one] using HR)
  have hcoeff :
      foldCoeffs (foldC a x s) (foldB a x s) (a^2)
          (fun k => (u-v) * ((foldEven a).seq a x s k).d + 0 * ((foldEven a).seq a x s k).d) =
      foldCoeffs (foldC a x s) (foldB a x s) (a^2) (fun k => (u-c)*f k + (c-v)*g k) := by
    rw [hc1, hc2]
    dsimp only [c]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold foldZeta <;> field_simp <;> ring
  have he := congrFun (fold_rec_unique _ _ _ _ _ hr₁ hr₂ hcoeff) m
  dsimp only [f, g, c] at he
  linear_combination he

set_option maxHeartbeats 4000000 in
lemma foldOdd_divided_difference (a x s u v : ℝ) (ha : a ≠ 0)
    (hC : 2 * a * u + 2 * a * v = foldC a x s)
    (hB : (2 * a * u) * (2 * a * v) + 2 * a ^ 2 = foldB a x s) (m : ℕ) :
    let c := (x * (1 + a ^ 2) + 2 * a * s) / (2 * a)
    (u - v) * ((foldOdd x s).seq a x s m).d =
      a ^ m * (((x-s) * u-c) * toeU m u - ((x-s) * v-c) * toeU m v) := by
  let c := (x * (1 + a ^ 2) + 2 * a * s) / (2 * a)
  let f := fun k : ℕ => a ^ k * toeU k u
  let g := fun k : ℕ => a ^ k * toeU k v
  have hf : SecondRec (2*a*u) (a^2) f := by simpa [f] using secondrec_cheb_aux a u 1 0
  have hg : SecondRec (2*a*v) (a^2) g := by simpa [g] using secondrec_cheb_aux a v 1 0
  have hf0 : f 0 = 1 := by simp [f, toeU_zero]
  have hg0 : g 0 = 1 := by simp [g, toeU_zero]
  have hf1 : f 1 - (2*a*u) * f 0 = 0 := by simp [f, toeU_zero, toeU_one]; ring
  have hg1 : g 1 - (2*a*v) * g 0 = 0 := by simp [g, toeU_zero, toeU_one]; ring
  have hr₀ := fold_rec a x s (foldOdd x s) (odd_invariant a x s)
  have hr₁ := fold_rec_combination (foldC a x s) (foldB a x s) _ (u-v) 0 _ _ hr₀ hr₀
  have hr₂ := fold_rec_combination (foldC a x s) (foldB a x s) _
    ((x-s)*u-c) (c-(x-s)*v) f g
    (by simpa [hC, hB] using secondrec_fold (2*a*u) (2*a*v) _ f hf)
    (by
      have HR := secondrec_fold (2*a*v) (2*a*u) _ g hg
      rwa [add_comm (2*a*v), mul_comm (2*a*v), hC, hB] at HR)
  have hc0 := foldOdd_coeffs a x s
  have hc1 := fold_coeffs_combination (foldC a x s) (foldB a x s) _ (u-v) 0 _ _
    _ _ _ _ _ _ _ _ hc0 hc0
  have hc2 := fold_coeffs_combination (foldC a x s) (foldB a x s) _ ((x-s)*u-c) (c-(x-s)*v) f g
    1 (-(2*a*v)) (a^2) 0 1 (-(2*a*u)) (a^2) 0
    (by simpa [hC, hB] using fold_coeffs_secondrec _ (2*a*v) _ 1 0 f hf hf0 hf1)
    (by
      have HR := fold_coeffs_secondrec _ (2*a*u) _ 1 0 g hg hg0 hg1
      rw [add_comm (2*a*v), mul_comm (2*a*v), hC, hB] at HR
      simpa [mul_one] using HR)
  have hcoeff :
      foldCoeffs (foldC a x s) (foldB a x s) (a^2)
          (fun k => (u-v) * ((foldOdd x s).seq a x s k).d + 0 * ((foldOdd x s).seq a x s k).d) =
      foldCoeffs (foldC a x s) (foldB a x s) (a^2) (fun k => ((x-s)*u-c)*f k + (c-(x-s)*v)*g k) := by
    rw [hc1, hc2]
    dsimp only [c]
    simp only [Prod.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  have he := congrFun (fold_rec_unique _ _ _ _ _ hr₁ hr₂ hcoeff) m
  dsimp only [f, g, c] at he
  dsimp only [c]
  linear_combination he

end OMA.X_mo_511211


namespace OMA.X_mo_511211

noncomputable def chordCap (a : ℝ) : ℝ := (1 + a) / (2 * 𝒞         a)
noncomputable def chordScale (a : ℝ) : ℝ := 4 * a / (1 + a)

noncomputable def chordLeft (a x s : ℝ) : ℝ :=
  (𝒞         ((1 + a + x) ^ 2 - s ^ 2) -
    𝒞         ((1 + a - x) ^ 2 - s ^ 2)) / (4 * 𝒞         a)

noncomputable def chordRight (a x s : ℝ) : ℝ :=
  (𝒞         ((1 + a + x) ^ 2 - s ^ 2) +
    𝒞         ((1 + a - x) ^ 2 - s ^ 2)) / (4 * 𝒞         a)

lemma chordCap_gt_one {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    1 < chordCap a := by
  have hr := 𝒷.2             ha
  have hr1 : 𝒞         a < 1 := by simpa using 𝓊                 ha.le ha1
  have hn := mul_pos (show 0 < 1 - 𝒞         a by linarith) (show 0 < 1 - 𝒞         a by linarith)
  unfold chordCap
  rw [lt_div_iff₀ (by positivity), one_mul]
  nlinarith [𝒯            ha.le]

lemma sqrt_chord_radical_le (u s : ℝ) (hu : 0 ≤ u) :
    𝒞         (u ^ 2 - s ^ 2) ≤ u := by
  calc
    𝒞         (u ^ 2 - s ^ 2) ≤ 𝒞         (u ^ 2) := 𝓋                 (by nlinarith)
    _ = u := 𝒽            hu

lemma chordCoordinates {a x s : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hs : 0 ≤ s)
    (hbound : s < 1 + a - x) :
    let y := chordLeft a x s
    let z := chordRight a x s
    0 ≤ y ∧ y < z ∧ z ≤ chordCap a ∧ (0 < s → z < chordCap a) ∧
      x = chordScale a * y * z ∧
      s ^ 2 = chordScale a ^ 2 * ((chordCap a) ^ 2 - y ^ 2) * ((chordCap a) ^ 2 - z ^ 2) := by
  let u := 𝒞         ((1 + a + x) ^ 2 - s ^ 2)
  let v := 𝒞         ((1 + a - x) ^ 2 - s ^ 2)
  have hp₀ : 0 < 1 + a - x := hs.trans_lt hbound
  have hp₁ : 0 < 1 + a + x := by linarith
  have hvpos : 0 < (1 + a - x) ^ 2 - s ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hbound) (show 0 < 1 + a - x + s by linarith)]
  have hupos : 0 < (1 + a + x) ^ 2 - s ^ 2 := by
    have hnd : (1 + a - x) ^ 2 ≤ (1 + a + x) ^ 2 := by nlinarith
    linarith
  have hv : 0 < v := 𝒷.2             hvpos
  have huv : v ≤ u := 𝓋                 (by nlinarith)
  have hu2 : u ^ 2 = (1 + a + x) ^ 2 - s ^ 2 := 𝒯            hupos.le
  have hv2 : v ^ 2 = (1 + a - x) ^ 2 - s ^ 2 := 𝒯            hvpos.le
  have hr : 0 < 𝒞         a := 𝒷.2             ha
  have hr2 := 𝒯            ha.le
  change 0 ≤ (u - v) / (4 * 𝒞         a) ∧
    (u - v) / (4 * 𝒞         a) < (u + v) / (4 * 𝒞         a) ∧
    (u + v) / (4 * 𝒞         a) ≤ chordCap a ∧
    (0 < s → (u + v) / (4 * 𝒞         a) < chordCap a) ∧ _ ∧ _
  have hzcap : chordCap a = (2 * (1 + a)) / (4 * 𝒞         a) := by
    unfold chordCap
    field_simp
    ring
  refine ⟨div_nonneg (sub_nonneg.mpr huv) (by positivity),
    div_lt_div_of_pos_right (by linarith) (by positivity), ?_, ?_, ?_, ?_⟩
  · rw [hzcap]
    exact div_le_div_of_nonneg_right
      (by linarith [sqrt_chord_radical_le (1 + a + x) s hp₁.le,
        sqrt_chord_radical_le (1 + a - x) s hp₀.le]) (by positivity)
  · intro ht
    rw [hzcap]
    apply div_lt_div_of_pos_right _ (by positivity)
    have hu : u < 1 + a + x := by
      dsimp only [u]
      apply (𝕬             hp₁).mpr
      nlinarith [sq_pos_of_pos ht]
    have hv' := sqrt_chord_radical_le (1 + a - x) s hp₀.le
    linarith
  · change x = chordScale a * ((u - v) / (4 * 𝒞         a)) * ((u + v) / (4 * 𝒞         a))
    unfold chordScale
    field_simp
    rw [hr2]
    nlinarith only [congrArg (4 * a * ·) hu2, congrArg (4 * a * ·) hv2]
  · change s ^ 2 = chordScale a ^ 2 *
      (chordCap a ^ 2 - ((u - v) / (4 * 𝒞         a)) ^ 2) *
      (chordCap a ^ 2 - ((u + v) / (4 * 𝒞         a)) ^ 2)
    have h0 : (u - v) * (u + v) = 4 * (1 + a) * x := by
      nlinarith only [hu2, hv2]
    have h1 : (u - v) ^ 2 + (u + v) ^ 2 = 4 * ((1 + a) ^ 2 + x ^ 2 - s ^ 2) := by
      nlinarith only [hu2, hv2]
    have hnum : ((2 * (1 + a)) ^ 2 - (u - v) ^ 2) *
        ((2 * (1 + a)) ^ 2 - (u + v) ^ 2) = 16 * (1 + a) ^ 2 * s ^ 2 := by
      calc
        _ = (2 * (1 + a)) ^ 4 - (2 * (1 + a)) ^ 2 *
          ((u - v) ^ 2 + (u + v) ^ 2) + ((u - v) * (u + v)) ^ 2 := by ring
        _ = _ := by rw [h0, h1]; ring
    rw [hzcap]
    simp only [div_pow]
    rw [← sub_div, ← sub_div]
    unfold chordScale
    rw [div_pow]
    field_simp
    rw [show 𝒞         a ^ 4 = a ^ 2 by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hr2]]
    linear_combination -a ^ 2 * hnum

lemma chordCoordinates_zero {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (hx' : x ≤ 1 + a) :
    chordLeft a x 0 = x / (2 * 𝒞         a) ∧ chordRight a x 0 = chordCap a := by
  have hr : 0 < 𝒞         a := 𝒷.2             ha
  have hup : 0 ≤ 1 + a + x := by linarith
  have hlo : 0 ≤ 1 + a - x := by linarith
  unfold chordLeft chordRight chordCap
  simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, 𝒽            hup, 𝒽            hlo]
  constructor <;> field_simp <;> ring

lemma chordLeft_continuous (a : ℝ) : Continuous fun p : ℝ × ℝ => chordLeft a p.1 p.2 := by
  unfold chordLeft
  fun_prop

lemma chordRight_continuous (a : ℝ) : Continuous fun p : ℝ × ℝ => chordRight a p.1 p.2 := by
  unfold chordRight
  fun_prop

end OMA.X_mo_511211


namespace OMA.X_mo_511211

open Matrix OMA.S_mo_511211

def outerFun (n : ℕ) : Fin 2 ⊕ Fin n → Fin (n + 2)
  | Sum.inl i => ⟨if i = 0 then 0 else n + 1, by split <;> omega⟩
  | Sum.inr i => ⟨i.val + 1, by have := i.isLt; omega⟩

lemma outerFun_bijective (n : ℕ) : 𝔥                  (outerFun n) := by
  constructor
  · rintro (i | i) (j | j) h
    · fin_cases i <;> fin_cases j <;> simp [outerFun, Fin.ext_iff] at h ⊢ <;> omega
    · have hv := congrArg Fin.val h
      have hj := j.isLt
      fin_cases i <;> simp [outerFun, Fin.ext_iff] at hv <;> omega
    · have hv := congrArg Fin.val h
      have hi := i.isLt
      fin_cases j <;> simp [outerFun, Fin.ext_iff] at hv <;> omega
    · have hv := congrArg Fin.val h
      simp [outerFun, Fin.ext_iff] at hv ⊢
      omega
  · intro i
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · exact ⟨Sum.inl 0, Fin.ext h0.symm⟩
    · by_cases hlast : i.val = n + 1
      · exact ⟨Sum.inl 1, Fin.ext hlast.symm⟩
      · refine ⟨Sum.inr ⟨i.val - 1, by omega⟩, Fin.ext ?_⟩
        change i.val - 1 + 1 = i.val
        omega

noncomputable def outerPairs (n : ℕ) : Fin 2 ⊕ Fin n ≃ Fin (n + 2) :=
  Equiv.ofBijective (outerFun n) (outerFun_bijective n)

lemma outerPairs_apply (n : ℕ) (i : Fin 2 ⊕ Fin n) : outerPairs n i = outerFun n i := rfl

noncomputable def spectralPencil (n : ℕ) (a x s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  signedMatrix n x a - s • 1

lemma spectralPencil_apply {n : ℕ} (a x s : ℝ) (i j : Fin n) :
    spectralPencil n a x s i j =
      (if i.val + j.val + 1 = n then x else 0) -
      (if i.val + j.val + 2 = n then 1 else if i.val + j.val = n then a else 0) -
      (if i = j then s else 0) := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [spectralPencil, signedMatrix, mul_reversal_apply, shifted_apply, 𝓨               ,
    𝔀                , 𝔃               , smul_eq_mul, mul_ite, mul_one, mul_zero, Fin.ext_iff,
    Fin.val_rev]
  simp only [show i.val = n - (j.val + 1) ↔ i.val + j.val + 1 = n by omega,
    show n - (j.val + 1) = i.val + 1 ↔ i.val + j.val + 2 = n by omega,
    show i.val = n - (j.val + 1) + 1 ↔ i.val + j.val = n by omega]

lemma spectralPencil_isSymm (n : ℕ) (a x s : ℝ) : (spectralPencil n a x s).IsSymm := by
  apply 𝓑         
  intro i j
  rw [𝔰                     , spectralPencil_apply, spectralPencil_apply, add_comm j.val i.val]
  by_cases h : i = j
  · subst j
    rfl
  · simp only [if_neg h, if_neg (Ne.symm h)]

noncomputable def pairMatrix (n : ℕ) (a x s : ℝ) : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℝ :=
  (spectralPencil (n + 2) a x s).submatrix (outerPairs n) (outerPairs n)

lemma pairMatrix_isSymm (n : ℕ) (a x s : ℝ) : (pairMatrix n a x s).IsSymm := by
  ext i j
  exact congrFun (congrFun (spectralPencil_isSymm _ a x s) (outerPairs n i)) (outerPairs n j)

lemma pairMatrix_det (n : ℕ) (a x s : ℝ) :
    (pairMatrix n a x s).det = signedDet (n + 2) a x s * (reversal (n + 2)).det := by
  unfold pairMatrix
  rw [𝒵                              , signedDet_mul_reversal_det]
  rfl

lemma outerPairs_zero_val (n : ℕ) : (outerPairs n (Sum.inl 0)).val = 0 := rfl

lemma outerPairs_one_val (n : ℕ) : (outerPairs n (Sum.inl 1)).val = n + 1 := rfl

lemma outerPairs_right_val (n : ℕ) (i : Fin n) :
    (outerPairs n (Sum.inr i)).val = i.val + 1 := rfl

lemma pairMatrix_ij (n : ℕ) (a x s : ℝ) (i j : Fin 2 ⊕ Fin n) :
    pairMatrix n a x s i j =
      (if (outerPairs n i).val + (outerPairs n j).val + 1 = n + 2 then x else 0) -
      (if (outerPairs n i).val + (outerPairs n j).val + 2 = n + 2 then 1
        else if (outerPairs n i).val + (outerPairs n j).val = n + 2 then a else 0) -
      (if (outerPairs n i).val = (outerPairs n j).val then s else 0) := by
  simp only [pairMatrix, 𝓉                     , spectralPencil_apply, Fin.ext_iff]

lemma pairMatrix_expand (n : ℕ) (a x s : ℝ) :
    let e := Equiv.sumCongr (Equiv.refl (Fin 2)) (outerPairs n)
    (pairMatrix (n + 2) a x s).submatrix e e =
      prependBlock (interiorPair x s) (pairLink a) (pairLink a).transpose (pairMatrix n a x s) := by
  dsimp only
  have cross (i : Fin 2) (j : Fin 2 ⊕ Fin n) :
      pairMatrix (n + 2) a x s (Sum.inl i) (Sum.inr (outerPairs n j)) =
        Sum.elim (pairLink a i) (fun _ => 0) j := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases j with j | j
    · have hj : j = 0 ∨ j = 1 := by omega
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        rw [pairMatrix_ij, outerPairs_right_val] <;>
        (try rw [outerPairs_zero_val]) <;> (try rw [outerPairs_one_val]) <;>
        (try rw [outerPairs_zero_val]) <;> (try rw [outerPairs_one_val]) <;>
        norm_num [pairLink] <;> (try split_ifs) <;> first | omega | (intro h; omega) | ring
    · have hj := j.isLt
      rcases hi with rfl | rfl <;> rw [pairMatrix_ij, outerPairs_right_val, outerPairs_right_val]
      · rw [outerPairs_zero_val]
        simp only [Sum.elim_inr]
        split_ifs <;> first | contradiction | omega | rfl | ring
      · rw [outerPairs_one_val]
        simp only [Sum.elim_inr]
        split_ifs <;> first | contradiction | omega | rfl | ring
  apply 𝓑         
  rintro (i | i) (j | j)
  · change pairMatrix (n + 2) a x s (Sum.inl i) (Sum.inl j) = interiorPair x s i j
    have hi : i = 0 ∨ i = 1 := by omega
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      rw [pairMatrix_ij] <;> (try rw [outerPairs_zero_val]) <;>
      (try rw [outerPairs_one_val]) <;> norm_num [interiorPair] <;>
      split_ifs <;> first | omega | ring
  · exact cross i j
  · calc
      _ = pairMatrix (n + 2) a x s (Sum.inl j) (Sum.inr (outerPairs n i)) :=
        (congrFun (congrFun (pairMatrix_isSymm (n + 2) a x s)
          (Sum.inr (outerPairs n i))) (Sum.inl j)).symm
      _ = _ := by
        rw [cross]
        rcases i with i | i <;> rfl
  · change pairMatrix (n + 2) a x s (Sum.inr (outerPairs n i)) (Sum.inr (outerPairs n j)) =
        pairMatrix n a x s i j
    rw [pairMatrix_ij, pairMatrix_ij, outerPairs_right_val, outerPairs_right_val]
    let I := (outerPairs n i).val
    let J := (outerPairs n j).val
    change ((if I + 1 + (J + 1) + 1 = n + 2 + 2 then x else 0) -
        (if I + 1 + (J + 1) + 2 = n + 2 + 2 then 1 else if I + 1 + (J + 1) = n + 2 + 2 then a else 0) -
        (if I + 1 = J + 1 then s else 0)) =
      ((if I + J + 1 = n + 2 then x else 0) -
        (if I + J + 2 = n + 2 then 1 else if I + J = n + 2 then a else 0) -
        (if I = J then s else 0))
    simp only [show I + 1 + (J + 1) + 1 = n + 2 + 2 ↔ I + J + 1 = n + 2 by omega,
      show I + 1 + (J + 1) + 2 = n + 2 + 2 ↔ I + J + 2 = n + 2 by omega,
      show I + 1 + (J + 1) = n + 2 + 2 ↔ I + J = n + 2 by omega,
      show I + 1 = J + 1 ↔ I = J by omega]

lemma minors_reindex_inner {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (K : Matrix (Fin 2 ⊕ κ) (Fin 2 ⊕ κ) ℝ) :
    FoldData.minors (K.submatrix (Equiv.sumCongr (Equiv.refl _) e)
      (Equiv.sumCongr (Equiv.refl _) e)) = FoldData.minors K := by
  have hm (i j : Fin 2) :
      minorPair (K.submatrix (Equiv.sumCongr (Equiv.refl _) e) (Equiv.sumCongr (Equiv.refl _) e))
        i j = (minorPair K i j).submatrix (Equiv.sumCongr (Equiv.refl _) e)
          (Equiv.sumCongr (Equiv.refl _) e) := by
    ext (u | u) (v | v) <;> rfl
  have ht :
      (K.submatrix (Equiv.sumCongr (Equiv.refl _) e) (Equiv.sumCongr (Equiv.refl _) e)).submatrix
        Sum.inr Sum.inr = (K.submatrix Sum.inr Sum.inr).submatrix e e := rfl
  apply FoldData.ext' <;> simp only [FoldData.minors, hm, ht, 𝒵                              ]

lemma fold_step_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ) (hK : K.IsSymm) (a x s : ℝ) :
    FoldData.minors (prependBlock (interiorPair x s) (pairLink a) (pairLink a).transpose K) =
      (FoldData.minors K).transfer a x s := by
  let H := K.submatrix Sum.inl Sum.inl
  let B := K.submatrix Sum.inl Sum.inr
  let D := K.submatrix Sum.inr Sum.inr
  have hH : H.IsSymm := by
    ext i j
    exact congrFun (congrFun hK (Sum.inl i)) (Sum.inl j)
  have hD : D.IsSymm := by
    ext i j
    exact congrFun (congrFun hK (Sum.inr i)) (Sum.inr j)
  have hk : 𝒪                 H B B.transpose D = K := by
    apply 𝓑         
    rintro (i | i) (j | j) <;> try rfl
    exact congrFun (congrFun hK (Sum.inr i)) (Sum.inl j)
  simpa only [hk] using fold_step H hH B D hD a x s

lemma pairMatrix_step (n : ℕ) (a x s : ℝ) :
    FoldData.minors (pairMatrix (n + 2) a x s) =
      (FoldData.minors (pairMatrix n a x s)).transfer a x s := by
  rw [← minors_reindex_inner (outerPairs n), pairMatrix_expand]
  exact fold_step_symmetric (pairMatrix n a x s) (pairMatrix_isSymm n a x s) a x s

end OMA.X_mo_511211


namespace OMA.X_mo_511211

lemma toeU_two_stride (k : ℤ) (t : ℝ) :
    toeU (k + 4) t = 2 * (2 * t ^ 2 - 1) * toeU (k + 2) t - toeU k t := by
  have h₀ := toeU_add_two k t
  have h₁ := toeU_add_two (k + 1) t
  have h₂ := toeU_add_two (k + 2) t
  rw [show k + 2 + 2 = k + 4 by omega, show k + 2 + 1 = k + 3 by omega] at h₂
  rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at h₁
  linear_combination h₂ + 2 * t * h₁ + h₀

lemma toeU_half_even (m : ℕ) (t : ℝ) :
    toeU (2 * (m : ℤ)) t =
      toeU m (2 * t ^ 2 - 1) + toeU ((m : ℤ) - 1) (2 * t ^ 2 - 1) := by
  let b := 2 * t ^ 2 - 1
  have base₀ : toeU 0 t = toeU 0 b + toeU (-1) b := by
    simp only [toeU_zero, toeU_neg_one, add_zero]
  have base₁ : toeU 2 t = toeU 1 b + toeU 0 b := by
    rw [show (2 : ℤ) = 0 + 2 by decide, toeU_add_two, zero_add, toeU_one, toeU_zero, toeU_one, toeU_zero]
    dsimp only [b]
    ring
  have hp (k : ℕ) :
      toeU (2 * (k : ℤ)) t = toeU k b + toeU ((k : ℤ) - 1) b ∧
      toeU (2 * ((k : ℤ) + 1)) t = toeU ((k : ℤ) + 1) b + toeU k b := by
    induction k with
    | zero => exact ⟨base₀, base₁⟩
    | succ k ih =>
      push_cast
      refine ⟨by simpa only [add_sub_cancel_right] using ih.2, ?_⟩
      rw [show 2 * ((k : ℤ) + 1 + 1) = 2 * (k : ℤ) + 4 by omega, toeU_two_stride,
        show 2 * (k : ℤ) + 2 = 2 * ((k : ℤ) + 1) by omega, ih.1, ih.2,
        show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 by omega, toeU_add_two]
      have h := toeU_add_two ((k : ℤ) - 1) b
      rw [show (k : ℤ) - 1 + 2 = (k : ℤ) + 1 by omega,
        show (k : ℤ) - 1 + 1 = (k : ℤ) by omega] at h
      change _ * (toeU ((k : ℤ) + 1) b + toeU k b) - _ =
        2 * b * toeU ((k : ℤ) + 1) b - toeU k b + _
      linear_combination -h
  exact (hp m).1

lemma toeU_half_odd (m : ℕ) (t : ℝ) :
    toeU (2 * (m : ℤ) + 1) t = 2 * t * toeU m (2 * t ^ 2 - 1) := by
  let b := 2 * t ^ 2 - 1
  have base₀ : toeU 1 t = 2 * t * toeU 0 b := by simp [toeU_one, toeU_zero]
  have base₁ : toeU 3 t = 2 * t * toeU 1 b := by
    have h₀ := toeU_add_two 0 t
    have h₁ := toeU_add_two 1 t
    norm_num at h₀ h₁
    rw [toeU_one, toeU_zero] at h₀
    rw [toeU_one] at h₁ ⊢
    dsimp only [b]
    linear_combination h₁ + 2 * t * h₀
  have hp (k : ℕ) :
      toeU (2 * (k : ℤ) + 1) t = 2 * t * toeU k b ∧
      toeU (2 * ((k : ℤ) + 1) + 1) t = 2 * t * toeU ((k : ℤ) + 1) b := by
    induction k with
    | zero => exact ⟨base₀, base₁⟩
    | succ k ih =>
      push_cast
      refine ⟨ih.2, ?_⟩
      rw [show 2 * ((k : ℤ) + 1 + 1) + 1 = (2 * (k : ℤ) + 1) + 4 by omega, toeU_two_stride,
        show 2 * (k : ℤ) + 1 + 2 = 2 * ((k : ℤ) + 1) + 1 by omega, ih.1, ih.2,
        show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 by omega, toeU_add_two]
      change (2 * b) * _ - _ = _
      ring
  exact (hp m).1

end OMA.X_mo_511211


namespace OMA.X_mo_511211

open Matrix

lemma small_reindex_det {m n : ℕ} (K : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :
    K.det = (K.submatrix finSumFinEquiv.symm finSumFinEquiv.symm).det := by
  rw [𝒵                              ]

lemma det_sum_one_one (K : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    K.det = K (Sum.inl 0) (Sum.inl 0) * K (Sum.inr 0) (Sum.inr 0) -
      K (Sum.inl 0) (Sum.inr 0) * K (Sum.inr 0) (Sum.inl 0) := by
  rw [small_reindex_det, 𝓢                 ]
  rfl

lemma det_sum_two_zero (K : Matrix (Fin 2 ⊕ Fin 0) (Fin 2 ⊕ Fin 0) ℝ) :
    K.det = K (Sum.inl 0) (Sum.inl 0) * K (Sum.inl 1) (Sum.inl 1) -
      K (Sum.inl 0) (Sum.inl 1) * K (Sum.inl 1) (Sum.inl 0) := by
  rw [small_reindex_det, 𝓢                 ]
  rfl

lemma det_sum_one_zero (K : Matrix (Fin 1 ⊕ Fin 0) (Fin 1 ⊕ Fin 0) ℝ) :
    K.det = K (Sum.inl 0) (Sum.inl 0) := by
  rw [small_reindex_det, 𝓣                 ]
  rfl

lemma det_sum_two_one (K : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ) :
    K.det = K (Sum.inl 0) (Sum.inl 0) *
        (K (Sum.inl 1) (Sum.inl 1) * K (Sum.inr 0) (Sum.inr 0) -
          K (Sum.inl 1) (Sum.inr 0) * K (Sum.inr 0) (Sum.inl 1)) -
      K (Sum.inl 0) (Sum.inl 1) *
        (K (Sum.inl 1) (Sum.inl 0) * K (Sum.inr 0) (Sum.inr 0) -
          K (Sum.inl 1) (Sum.inr 0) * K (Sum.inr 0) (Sum.inl 0)) +
      K (Sum.inl 0) (Sum.inr 0) *
        (K (Sum.inl 1) (Sum.inl 0) * K (Sum.inr 0) (Sum.inl 1) -
          K (Sum.inl 1) (Sum.inl 1) * K (Sum.inr 0) (Sum.inl 0)) := by
  rw [small_reindex_det, 𝓖                   ]
  have h₀ : (finSumFinEquiv (m := 2) (n := 1)).symm 0 = Sum.inl 0 := rfl
  have h₁ : (finSumFinEquiv (m := 2) (n := 1)).symm 1 = Sum.inl 1 := rfl
  have h₂ : (finSumFinEquiv (m := 2) (n := 1)).symm 2 = Sum.inr 0 := rfl
  simp only [𝓉                     , h₀, h₁, h₂]
  ring

lemma pairMatrix_base_even (a x s : ℝ) (ha : a ≠ 0) :
    FoldData.minors (pairMatrix 0 a x s) = ((foldEven a).seq a x s 1).scale (-1) := by
  have h (i j : Fin 2) : pairMatrix 0 a x s (Sum.inl i) (Sum.inl j) =
      (!![-1-s, x; x, -a-s] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    fin_cases i <;> fin_cases j <;> rw [pairMatrix_ij] <;>
      norm_num [outerPairs, outerFun] <;> ring
  apply FoldData.ext' <;> simp only [FoldData.minors, FoldData.seq, FoldData.step,
    FoldData.scale, FoldData.transfer, foldEven]
  · rw [det_sum_two_zero, h, h, h, h]
    simp
    field_simp
    ring
  · rw [det_sum_one_zero]
    change pairMatrix 0 a x s (Sum.inl 1) (Sum.inl 1) = _
    rw [h]
    simp
    field_simp
    ring
  · rw [det_sum_one_zero]
    change pairMatrix 0 a x s (Sum.inl 0) (Sum.inl 0) = _
    rw [h]
    simp <;> ring
  · rw [det_sum_one_zero]
    change pairMatrix 0 a x s (Sum.inl 1) (Sum.inl 0) = _
    rw [h]
    simp <;> ring
  · rw [𝕒                 ]
    ring

lemma pairMatrix_base_odd (a x s : ℝ) :
    FoldData.minors (pairMatrix 1 a x s) = ((foldOdd x s).seq a x s 1).scale (-1) := by
  let e := finSumFinEquiv (m := 2) (n := 1)
  have he₀ : e (Sum.inl 0) = 0 := rfl
  have he₁ : e (Sum.inl 1) = 1 := rfl
  have he₂ : e (Sum.inr 0) = 2 := rfl
  let K : Matrix (Fin 3) (Fin 3) ℝ := !![-s, x, -1; x, -s, -a; -1, -a, x-s]
  have K00 : K 0 0 = -s := rfl
  have K01 : K 0 1 = x := rfl
  have K02 : K 0 2 = -1 := rfl
  have K10 : K 1 0 = x := rfl
  have K11 : K 1 1 = -s := rfl
  have K12 : K 1 2 = -a := rfl
  have K20 : K 2 0 = -1 := rfl
  have K21 : K 2 1 = -a := rfl
  have K22 : K 2 2 = x - s := rfl
  have h (i j : Fin 2 ⊕ Fin 1) : pairMatrix 1 a x s i j = K (e i) (e j) := by
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;> rw [pairMatrix_ij] <;>
      norm_num [he₀, he₁, he₂, K00, K01, K02, K10, K11, K12, K20, K21, K22, outerPairs, outerFun] <;> ring
  apply FoldData.ext' <;> simp only [FoldData.minors, FoldData.seq, FoldData.step,
    FoldData.scale, FoldData.transfer, foldOdd]
  · rw [det_sum_two_one]
    simp only [h]
    norm_num [he₀, he₁, he₂, K00, K01, K02, K10, K11, K12, K20, K21, K22] <;> ring
  all_goals
    first
    | rw [det_sum_one_one]
      simp only [minorPair, 𝓉                     , Sum.map_inl, Sum.map_inr, id_eq, h]
      norm_num [he₀, he₁, he₂, K00, K01, K02, K10, K11, K12, K20, K21, K22] <;> ring
    | rw [𝓣                 ]
      simp only [𝓉                     , h]
      norm_num [he₀, he₁, he₂, K00, K01, K02, K10, K11, K12, K20, K21, K22] <;> ring

lemma fold_transfer_scale (a x s t : ℝ) (v : FoldData) :
    (v.scale t).transfer a x s = (v.transfer a x s).scale t := by
  apply FoldData.ext' <;> simp only [FoldData.transfer, FoldData.scale] <;> ring

lemma fold_scale_scale (t u : ℝ) (v : FoldData) :
    (v.scale t).scale u = v.scale (u * t) := by
  apply FoldData.ext' <;> simp only [FoldData.scale] <;> ring

lemma pairMatrix_seq_even (a x s : ℝ) (ha : a ≠ 0) (k : ℕ) :
    FoldData.minors (pairMatrix (2 * k) a x s) =
      ((foldEven a).seq a x s (k + 1)).scale ((-1) ^ (k + 1)) := by
  induction k with
  | zero => simpa only [mul_zero, zero_add, pow_one] using pairMatrix_base_even a x s ha
  | succ k ih =>
    rw [Nat.mul_succ, pairMatrix_step, ih, fold_transfer_scale]
    change _ = ((((foldEven a).seq a x s (k + 1)).transfer a x s).scale (-1)).scale ((-1) ^ (k + 1 + 1))
    rw [fold_scale_scale, pow_succ]
    congr 1
    ring

lemma pairMatrix_seq_odd (a x s : ℝ) (k : ℕ) :
    FoldData.minors (pairMatrix (2 * k + 1) a x s) =
      ((foldOdd x s).seq a x s (k + 1)).scale ((-1) ^ (k + 1)) := by
  induction k with
  | zero => simpa only [mul_zero, zero_add, pow_one] using pairMatrix_base_odd a x s
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pairMatrix_step, ih,
      fold_transfer_scale]
    change _ = ((((foldOdd x s).seq a x s (k + 1)).transfer a x s).scale (-1)).scale ((-1) ^ (k + 1 + 1))
    rw [fold_scale_scale, pow_succ]
    congr 1
    ring

end OMA.X_mo_511211


namespace OMA.X_mo_511211

noncomputable def chordWeight (a t : ℝ) : ℝ := 𝒞         ((chordCap a) ^ 2 - t ^ 2)

lemma chordWeight_sq {a t : ℝ} (ht : 0 ≤ t) (hC : t ≤ chordCap a) :
    (chordWeight a t) ^ 2 = (chordCap a) ^ 2 - t ^ 2 := by
  unfold chordWeight
  exact 𝒯            (sub_nonneg.mpr (pow_le_pow_left₀ ht hC 2))

lemma chordWeight_pos {a t : ℝ} (ht : 0 ≤ t) (hC : t < chordCap a) :
    0 < chordWeight a t := by
  apply 𝒷.mpr            
  exact sub_pos.mpr (pow_lt_pow_left₀ hC ht (by decide))

lemma scale_identities {a : ℝ} (ha : 0 < a) :
    0 < chordScale a ∧ (1 + a) * chordScale a = 4 * a ∧
      4 * a * (chordCap a) ^ 2 = (1 + a) ^ 2 ∧
      (chordScale a) ^ 2 * (chordCap a) ^ 2 = 4 * a := by
  have hr := 𝒷.2             ha
  have hs := 𝒯            ha.le
  constructor
  · unfold chordScale
    positivity
  constructor
  · unfold chordScale
    field_simp <;> ring
  constructor
  · unfold chordCap
    field_simp
    rw [hs]
    ring
  · unfold chordCap chordScale
    field_simp
    rw [hs]
    ring

lemma foldConstants_chord {a x s y z : ℝ} (ha : 0 < a)
    (hx : x = chordScale a * y * z)
    (hs : s ^ 2 = (chordScale a) ^ 2 * ((chordCap a) ^ 2 - y ^ 2) *
      ((chordCap a) ^ 2 - z ^ 2)) :
    2*a*(2*z^2-1) + 2*a*(2*y^2-1) = foldC a x s ∧
    (2*a*(2*z^2-1)) * (2*a*(2*y^2-1)) + 2*a^2 = foldB a x s := by
  obtain ⟨_, hL, hH, hLH⟩ := scale_identities ha
  have hxs : x^2 - s^2 = 4*a*(y^2 + z^2) - (1+a)^2 := by
    rw [hx, hs]
    linear_combination ((y^2 + z^2) - (chordCap a)^2) * hLH - hH
  have hx' : (1+a)*x = 4*a*y*z := by rw [hx]; linear_combination y*z*hL
  have hx₂ : (1+a)^2*x^2 = (4*a*y*z)^2 := by
    rw [← mul_pow, hx']
  constructor
  · unfold foldC
    linear_combination -hxs
  · unfold foldB
    linear_combination -hx₂ + 2*a*hxs

lemma chord_weight_strict {a y z : ℝ} (hy : 0 ≤ y) (hyz : y < z) (hz : z < chordCap a) :
    0 < chordWeight a z ∧ chordWeight a z < chordWeight a y := by
  have hz0 := hy.trans hyz.le
  refine ⟨chordWeight_pos hz0 hz, 𝓊                 ?_ ?_⟩
  · exact sub_nonneg.mpr (pow_le_pow_left₀ hz0 hz.le 2)
  · exact sub_lt_sub_left (pow_lt_pow_left₀ hyz hy (by decide : 2 ≠ 0)) _

lemma signed_chord_squared (a y z e : ℝ) (he : e^2 = 1)
    (hy : 0 ≤ y) (hyz : y < z) (hz : z < chordCap a) :
    (e * chordScale a * chordWeight a y * chordWeight a z)^2 =
      (chordScale a)^2 * ((chordCap a)^2-y^2) * ((chordCap a)^2-z^2) := by
  simp only [mul_pow, he, one_mul, chordWeight_sq hy (hyz.le.trans hz.le),
    chordWeight_sq (hy.trans hyz.le) hz.le]

set_option maxHeartbeats 1500000 in
lemma foldEven_root_chord {a y z e : ℝ}
    (ha : 0 < a) (hy : 0 ≤ y) (hyz : y < z) (hz : z < chordCap a)
    (he : e = 1 ∨ e = -1) (m : ℕ) :
    let x := chordScale a * y * z
    let s := e * chordScale a * chordWeight a y * chordWeight a z
    ((foldEven a).seq a x s m).d = 0 ↔
      chordWeight a z * toeU (2 * (m : ℤ)) z =
        e * chordWeight a y * toeU (2 * (m : ℤ)) y := by
  let x := chordScale a * y * z
  let P := chordWeight a y
  let Q := chordWeight a z
  let s := e * chordScale a * P * Q
  let u := 2*z^2-1
  let v := 2*y^2-1
  have e₂ : e^2 = 1 := by rcases he with rfl | rfl <;> norm_num
  have ⟨hQ, hPQ⟩ := chord_weight_strict hy hyz hz
  have hP : 0 < P := hQ.trans hPQ
  have hQs : Q^2 = (chordCap a)^2-z^2 := chordWeight_sq (hy.trans hyz.le) hz.le
  have hPs : P^2 = (chordCap a)^2-y^2 := chordWeight_sq hy (hyz.le.trans hz.le)
  have ⟨_, hL, hH, _⟩ := scale_identities ha
  have ⟨hC,hB⟩ := foldConstants_chord ha (rfl : x = _) (signed_chord_squared a y z e e₂ hy hyz hz)
  have hu : foldZeta a s - u = 2*Q*(Q+e*P) := by
    simp only [foldZeta, u, s]
    field_simp
    linear_combination -hH - 4*a*hQs + e*P*Q*hL
  have hv : foldZeta a s - v = 2*P*(P+e*Q) := by
    simp only [foldZeta, v, s]
    field_simp
    linear_combination -hH - 4*a*hPs + e*P*Q*hL
  have hne : Q+e*P ≠ 0 := by rcases he with rfl | rfl <;> linarith
  have huv : u - v ≠ 0 := by
    dsimp [u,v]
    have := pow_lt_pow_left₀ hyz hy (by decide : 2 ≠ 0)
    linarith
  have hax := foldEven_divided_difference a x s u v ha.ne' hC hB m
  change (u-v)*((foldEven a).seq a x s m).d =
    a^m * ((u-foldZeta a s)*(toeU m u + toeU ((m:ℤ)-1) u) -
      (v-foldZeta a s)*(toeU m v + toeU ((m:ℤ)-1) v)) at hax
  rw [show u-foldZeta a s = -(2*Q*(Q+e*P)) by linarith,
    show v-foldZeta a s = -(2*P*(P+e*Q)) by linarith,
    show toeU m u + toeU ((m:ℤ)-1) u = toeU (2*(m:ℤ)) z from (toeU_half_even m z).symm,
    show toeU m v + toeU ((m:ℤ)-1) v = toeU (2*(m:ℤ)) y from (toeU_half_even m y).symm,
    show P+e*Q = e*(Q+e*P) by linear_combination -P*e₂] at hax
  change ((foldEven a).seq a x s m).d = 0 ↔ Q * toeU (2 * (m:ℤ)) z = e * P * toeU (2 * (m:ℤ)) y
  have hh : (u-v)*((foldEven a).seq a x s m).d =
      (-2*a^m*(Q+e*P)) * (Q * toeU (2*(m:ℤ)) z - e*P*toeU (2*(m:ℤ)) y) := by
    linear_combination hax
  have hcoef : -2*a^m*(Q+e*P) ≠ 0 := mul_ne_zero (by positivity) hne
  constructor
  · intro h
    have hzero := hh.symm.trans (by rw [h, mul_zero])
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hcoef)
  · intro h
    have hzero := hh.trans (by rw [h, sub_self, mul_zero])
    exact (mul_eq_zero.mp hzero).resolve_left huv

set_option maxHeartbeats 2000000 in
lemma foldOdd_chord_formula {a y z e : ℝ}
    (ha : 0 < a) (hy : 0 < y) (hyz : y < z) (hz : z < chordCap a)
    (he : e = 1 ∨ e = -1) (m : ℕ) :
    let x := chordScale a * y * z
    let s := e * chordScale a * chordWeight a y * chordWeight a z
    (2*z^2-1-(2*y^2-1)) * ((foldOdd x s).seq a x s m).d =
      (-chordScale a*a^m*(y*chordWeight a z+e*z*chordWeight a y)) *
        (chordWeight a z*toeU (2*(m:ℤ)+1) z-e*chordWeight a y*toeU (2*(m:ℤ)+1) y) := by
  let L := chordScale a
  let x := L * y * z
  let P := chordWeight a y
  let Q := chordWeight a z
  let s := e * L * P * Q
  let u := 2*z^2-1
  let v := 2*y^2-1
  let c := (x * (1+a^2) + 2*a*s) / (2*a)
  have e₂ : e^2 = 1 := by rcases he with rfl | rfl <;> norm_num
  have ⟨hQ,hPQ⟩ := chord_weight_strict hy.le hyz hz
  have hP : 0 < P := hQ.trans hPQ
  have hQs : Q^2 = (chordCap a)^2-z^2 := chordWeight_sq (hy.le.trans hyz.le) hz.le
  have hPs : P^2 = (chordCap a)^2-y^2 := chordWeight_sq hy.le (hyz.le.trans hz.le)
  have ⟨hL₀, _, hH, _⟩ := scale_identities ha
  have ⟨hC,hB⟩ := foldConstants_chord ha (rfl : x = _) (signed_chord_squared a y z e e₂ hy.le hyz hz)
  have hu : c-(x-s)*u = 2*L*z*Q*(y*Q+e*z*P) := by
    simp only [c, u]
    field_simp
    dsimp only [x,s]
    linear_combination -L*y*z*hH - 4*a*L*y*z*hQs
  have hv : c-(x-s)*v = 2*L*y*P*(z*P+e*y*Q) := by
    simp only [c, v]
    field_simp
    dsimp only [x,s]
    linear_combination -L*y*z*hH - 4*a*L*y*z*hPs
  have hax := foldOdd_divided_difference a x s u v ha.ne' hC hB m
  change (u-v)*((foldOdd x s).seq a x s m).d =
    a^m * (((x-s)*u-c)*toeU m u - ((x-s)*v-c)*toeU m v) at hax
  rw [show (x-s)*u-c = -(2*L*z*Q*(y*Q+e*z*P)) by linarith,
    show (x-s)*v-c = -(2*L*y*P*(z*P+e*y*Q)) by linarith,
    show z*P+e*y*Q = e*(y*Q+e*z*P) by linear_combination -(z*P)*e₂] at hax
  have hh : (u-v)*((foldOdd x s).seq a x s m).d =
      (-L*a^m*(y*Q+e*z*P)) * (Q * toeU (2*(m:ℤ)+1) z - e*P*toeU (2*(m:ℤ)+1) y) := by
    rw [toeU_half_odd, toeU_half_odd]
    linear_combination hax
  exact hh

lemma foldOdd_root_chord {a y z e : ℝ}
    (ha : 0 < a) (hy : 0 < y) (hyz : y < z) (hz : z < chordCap a)
    (he : e = 1 ∨ e = -1) (m : ℕ) :
    let x := chordScale a * y * z
    let s := e * chordScale a * chordWeight a y * chordWeight a z
    ((foldOdd x s).seq a x s m).d = 0 ↔
      chordWeight a z * toeU (2 * (m : ℤ) + 1) z =
        e * chordWeight a y * toeU (2 * (m : ℤ) + 1) y := by
  let L := chordScale a
  let x := L * y * z
  let P := chordWeight a y
  let Q := chordWeight a z
  let s := e * L * P * Q
  let u := 2*z^2-1
  let v := 2*y^2-1
  have hh := foldOdd_chord_formula ha hy hyz hz he m
  change (u-v)*((foldOdd x s).seq a x s m).d =
      (-L*a^m*(y*Q+e*z*P)) * (Q * toeU (2*(m:ℤ)+1) z - e*P*toeU (2*(m:ℤ)+1) y) at hh
  have ⟨hQ,hPQ⟩ := chord_weight_strict hy.le hyz hz
  have hL₀ := (scale_identities ha).1
  have hne : y*Q+e*z*P ≠ 0 := by
    have h : y*Q < z*P := mul_lt_mul hyz hPQ.le hQ (hy.le.trans hyz.le)
    rcases he with rfl | rfl <;> nlinarith [mul_pos hy hQ]
  have huv : u-v ≠ 0 := by
    dsimp only [u,v]
    have := pow_lt_pow_left₀ hyz hy.le (by decide : 2 ≠ 0)
    linarith
  change ((foldOdd x s).seq a x s m).d = 0 ↔
    Q * toeU (2 * (m:ℤ)+1) z = e * P * toeU (2 * (m:ℤ)+1) y
  have hcoef : -L*a^m*(y*Q+e*z*P) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hL₀.ne') (pow_ne_zero m ha.ne')) hne
  constructor
  · intro h
    have hzero := hh.symm.trans (by rw [h, mul_zero])
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hcoef)
  · intro h
    have hzero := hh.trans (by rw [h, sub_self, mul_zero])
    exact (mul_eq_zero.mp hzero).resolve_left huv

end OMA.X_mo_511211


namespace OMA.X_mo_511211

open Matrix OMA.S_mo_511211

lemma signedDet_pair_eq_zero (n : ℕ) (a x s : ℝ) :
    signedDet (n + 2) a x s = 0 ↔ (FoldData.minors (pairMatrix n a x s)).d = 0 := by
  change _ ↔ (pairMatrix n a x s).det = 0
  have hne : (reversal (n+2)).det ≠ 0 := by
    intro h
    have := reversal_det_sq (n+2)
    simp [h] at this
  rw [pairMatrix_det]
  exact (mul_eq_zero_iff_right hne).symm

lemma signedDet_root_chord {n : ℕ} (hn : 2 ≤ n) {a y z e : ℝ}
    (ha : 0 < a) (hy : 0 ≤ y) (hyz : y < z) (hz : z < chordCap a)
    (hyp : n % 2 = 1 → 0 < y) (he : e = 1 ∨ e = -1) :
    signedDet n a (chordScale a * y * z) (e * chordScale a * chordWeight a y * chordWeight a z) = 0 ↔
      chordWeight a z * toeU n z = e * chordWeight a y * toeU n y := by
  let k := (n-2)/2
  let x := chordScale a * y * z
  let s := e * chordScale a * chordWeight a y * chordWeight a z
  change signedDet n a x s = 0 ↔ _
  have hk : 2 * k + 2 = n ∨ (2 * k + 1) + 2 = n := by dsimp [k]; omega
  rcases hk with hk | hk
  · rw [← hk, signedDet_pair_eq_zero, pairMatrix_seq_even a x s ha.ne']
    change _ * ((foldEven a).seq a x s (k+1)).d = 0 ↔ _
    rw [mul_eq_zero_iff_left (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0))]
    rw [show ((2*k+2 : ℕ) : ℤ) = 2*((k+1 : ℕ):ℤ) by push_cast; ring]
    exact foldEven_root_chord ha hy hyz hz he (k+1)
  · have hy' := hyp (by omega)
    rw [← hk, signedDet_pair_eq_zero, pairMatrix_seq_odd a x s]
    change _ * ((foldOdd x s).seq a x s (k+1)).d = 0 ↔ _
    rw [mul_eq_zero_iff_left (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0))]
    rw [show ((2*k+1+2 : ℕ) : ℤ) = 2*((k+1 : ℕ):ℤ)+1 by push_cast; ring]
    exact foldOdd_root_chord ha hy' hyz hz he (k+1)

noncomputable def chordProfile (n : ℕ) (a t : ℝ) : ℝ :=
  chordWeight a t * |toeU n t|

lemma chordProfile_continuous (n : ℕ) (a : ℝ) : Continuous (chordProfile n a) := by
  unfold chordProfile chordWeight toeU
  fun_prop

lemma chordScale_mul_cap {a : ℝ} (ha : 0 < a) :
    chordScale a * chordCap a = 2 * 𝒞         a := by
  have hr := 𝒷.2             ha
  have hs := 𝒯            ha.le
  unfold chordScale chordCap
  field_simp
  linear_combination -4*hs

lemma sMin_chord {n : ℕ} (hn : 2 ≤ n) {a x : ℝ} (ha : 0 < a)
    (hx : 0 ≤ x) (hxp : n % 2 = 1 → 0 < x)
    (hsp : 0 < sMin (shifted n x a))
    (hb : sMin (shifted n x a) < 1+a-x) :
    let s := sMin (shifted n x a)
    let y := chordLeft a x s
    let z := chordRight a x s
    0 ≤ y ∧ y < z ∧ z < chordCap a ∧
      x = chordScale a * y * z ∧ s = chordScale a * chordWeight a y * chordWeight a z ∧
      chordProfile n a y = chordProfile n a z := by
  let s := sMin (shifted n x a)
  let y := chordLeft a x s
  let z := chordRight a x s
  have ⟨hy, hyz, hz, hzt, hxy, hs⟩ := chordCoordinates ha hx hsp.le hb
  change 0 ≤ y at hy
  change y < z at hyz
  change z ≤ chordCap a at hz
  change 0 < s → z < chordCap a at hzt
  change x = chordScale a * y * z at hxy
  change s ^ 2 = chordScale a ^ 2 * (chordCap a ^ 2 - y ^ 2) * (chordCap a ^ 2 - z ^ 2) at hs
  have hz' := hzt hsp
  have hL := (scale_identities ha).1
  have hspq : s = chordScale a * chordWeight a y * chordWeight a z := by
    have hz₀ := hy.trans hyz.le
    rw [← chordWeight_sq hy (hyz.le.trans hz), ← chordWeight_sq hz₀ hz, ← mul_pow, ← mul_pow] at hs
    exact (pow_left_inj₀ hsp.le
      (mul_nonneg (mul_nonneg hL.le (𝒳                _)) (𝒳                _))
      (by decide : 2 ≠ 0)).mp hs
  have hyp (h : n % 2 = 1) : 0 < y := by
    by_contra! hny
    have hy0 : y = 0 := le_antisymm hny hy
    rw [hy0, mul_zero, zero_mul] at hxy
    exact (hxp h).ne' hxy
  refine ⟨hy, hyz, hz', hxy, hspq, ?_⟩
  obtain ⟨t, ht, hts, _⟩ := sMin_shifted_signedDet (by omega : 0 < n) a x
  have ht' : t = s ∨ t = -s := by
    change s = |t| at hts
    rw [hts]
    rcases abs_choice t with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by linarith)
  obtain ⟨e, he, hte⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ t = e * chordScale a * chordWeight a y * chordWeight a z := by
    rcases ht' with h | h
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [h, one_mul, hspq]
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [h, hspq]
      ring
  have eq := (signedDet_root_chord hn ha hy hyz hz' hyp he).mp (by rwa [← hxy, ← hte])
  unfold chordProfile
  have hyW := (chordWeight_pos hy (hyz.trans hz')).le
  have hzW := (chordWeight_pos (hy.trans hyz.le) hz').le
  change chordWeight a y * |toeU n y| = chordWeight a z * |toeU n z|
  have h := congrArg abs eq
  rcases he with rfl | rfl <;>
    simpa only [abs_mul, abs_of_nonneg hyW, abs_of_nonneg hzW, abs_one, abs_neg, one_mul] using h.symm

end OMA.X_mo_511211


namespace OMA.X_mo_511211

open Set Polynomial Polynomial.Chebyshev

noncomputable def chordNode (n k : ℕ) : ℝ :=
  𝒦        ((k : ℝ) * Real.pi / (n+1))

lemma chordNode_lt_of_lt {n j k : ℕ} (hj : j < k) (hk : k ≤ n+1) :
    chordNode n k < chordNode n j := by
  have bound (l : ℕ) (hl : l ≤ n+1) : (l:ℝ)*Real.pi/(n+1) ∈ Icc 0 Real.pi := by
    have hl' : (l:ℝ) ≤ n+1 := by exact_mod_cast hl
    refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
    calc
      _ ≤ (n+1) * Real.pi := mul_le_mul_of_nonneg_right hl' 𝒜.le          
      _ = _ := mul_comm _ _
  apply 𝒥                     (bound j (hj.le.trans hk)) (bound k hk)
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by exact_mod_cast hj) 𝒜          ) (by positivity)

lemma chordNode_one_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ chordNode n 1 := by
  apply 𝒿                         
  simp only [𝒾           , one_mul, chordNode, Set.mem_Icc]
  refine ⟨by linarith [show 0 ≤ Real.pi / (n+1) by positivity, 𝒜          ], ?_⟩
  apply (div_le_div_iff_of_pos_left 𝒜           (by positivity) (by norm_num)).2
  exact_mod_cast (show 2 ≤ n+1 by omega)

noncomputable def chordRoots (n : ℕ) : Finset ℝ :=
  (𝓱            n).image (fun k : ℕ => 𝒦        ((k+1)*Real.pi/(n+1)))

lemma chordRoots_le (n : ℕ) (r : ℝ) (hr : r ∈ chordRoots n) : r ≤ chordNode n 1 := by
  obtain ⟨k,hk,rfl⟩ := 𝔇.mp                hr
  have h : 𝒦        ((k+1)*Real.pi/(n+1)) = chordNode n (k+1) := by
    unfold chordNode
    push_cast
    rfl
  rw [h]
  rcases Nat.eq_zero_or_pos k with rfl | hk₀
  · exact le_rfl
  · have hk' := 𝔅.mp                hk
    exact (chordNode_lt_of_lt (by omega : 1 < k+1) (by omega : k+1 ≤ n+1)).le

lemma toeU_factor (n : ℕ) (t : ℝ) :
    toeU n t = 2^n * ∏ r ∈ chordRoots n, (t-r) := by
  have hr : ((U ℝ n).roots).card = (U ℝ n).natDegree := by
    rw [roots_U_real, natDegree_U_natCast]
    change ((chordRoots n).card : ℕ) = n
    unfold chordRoots
    rw [𝓬                         , 𝔂                ]
    exact (𝓱            n).nodup_map_iff_injOn.mp (roots_U_real_nodup n)
  have h := congrArg (fun p : ℝ[X] => p.eval t) (C_leadingCoeff_mul_prod_multiset_X_sub_C hr)
  simpa only [toeU, eval_mul, eval_C, leadingCoeff_U_natCast, eval_multiset_prod, Multiset.map_map,
    𝓥                , eval_sub, eval_X, roots_U_real, chordRoots, 𝕢                           ] using h.symm

lemma chordProfile_cap (n : ℕ) (a : ℝ) : chordProfile n a (chordCap a) = 0 := by
  simp [chordProfile, chordWeight]

lemma chordProfile_node {n k : ℕ} {a : ℝ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    chordProfile n a (chordNode n k) = 0 := by
  have hr : chordNode n k ∈ chordRoots n := by
    apply 𝔇.mpr               
    refine ⟨k-1, 𝔅.mpr                (by omega), ?_⟩
    push_cast [show 1 ≤ k by omega]
    simp [chordNode]
  simp [chordProfile, toeU_factor, 𝕡                   hr (sub_self _)]

lemma chordProfile_outer_pos {n : ℕ} (hn : 1 ≤ n) {a t : ℝ}
    (ht : t ∈ Ioo (chordNode n 1) (chordCap a)) :
    0 < chordProfile n a t := by
  have ht₀ := (chordNode_one_nonneg hn).trans ht.1.le
  rw [chordProfile, toeU_factor]
  apply mul_pos (chordWeight_pos ht₀ ht.2)
  apply abs_pos.mpr
  exact mul_ne_zero (by positivity) (𝕞.mpr                      
    fun r hr => sub_ne_zero.mpr (lt_of_le_of_lt (chordRoots_le n r hr) ht.1).ne')

lemma log_chordProfile_outer {n : ℕ} (hn : 1 ≤ n) {a t : ℝ} (ht : t ∈ Ioo (chordNode n 1) (chordCap a)) :
    𝒰        (chordProfile n a t) =
      (𝒰        (chordCap a-t) + 𝒰        (chordCap a+t))/2 +
      𝒰        (2^n) + ∑ r ∈ chordRoots n, 𝒰        (t-r) := by
  have ht₀ := (chordNode_one_nonneg hn).trans ht.1.le
  have h₀ : 0 < chordCap a-t := sub_pos.mpr ht.2
  have h₁ : 0 < chordCap a+t := by linarith [ht.2]
  have hr (r : ℝ) (h : r ∈ chordRoots n) : 0 < t-r := sub_pos.mpr
    ((chordRoots_le n r h).trans_lt ht.1)
  have hp : 0 < ∏ r ∈ chordRoots n, (t-r) := 𝓪               hr
  rw [chordProfile, toeU_factor, abs_of_pos (mul_pos (by positivity) hp),
    𝓓            (chordWeight_pos ht₀ ht.2).ne' (mul_pos (by positivity) hp).ne',
    𝓓            (by positivity) hp.ne', 𝔑             (fun r h => (hr r h).ne')]
  unfold chordWeight
  rw [show chordCap a ^ 2-t^2 = (chordCap a-t)*(chordCap a+t) by ring,
    𝕸             (mul_pos h₀ h₁).le, 𝓓            h₀.ne' h₁.ne']
  ring

lemma chordProfile_outer_log_strict {n : ℕ} (hn : 1 ≤ n) (a : ℝ) :
    StrictConcaveOn ℝ (Ioo (chordNode n 1) (chordCap a)) (fun t => 𝒰        (chordProfile n a t)) := by
  let I := Ioo (chordNode n 1) (chordCap a)
  have hI : Convex ℝ I := convex_Ioo _ _
  refine ⟨hI, ?_⟩
  intro x hx y hy hxy b c hb hc hbc
  have hmid := hI hx hy hb.le hc.le hbc
  simp only [smul_eq_mul] at hmid ⊢
  rw [log_chordProfile_outer hn hmid, log_chordProfile_outer hn hx, log_chordProfile_outer hn hy]
  have hlog (w q : ℝ) (hw : 0 < w) (hq : 0 < q) (hwq : w ≠ q) :
      b * 𝒰        w + c * 𝒰        q < 𝒰        (b*w+c*q) :=
    strictConcaveOn_log_Ioi.2 hw hq hwq hb hc hbc
  have h₀ := hlog (chordCap a-x) (chordCap a-y) (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)
    (by intro h; apply hxy; linarith)
  rw [show b*(chordCap a-x)+c*(chordCap a-y) = chordCap a-(b*x+c*y) by
    linear_combination chordCap a * hbc] at h₀
  have h₁ := hlog (chordCap a+x) (chordCap a+y)
    (by have := (chordNode_one_nonneg hn).trans hx.1.le; linarith [hx.2])
    (by have := (chordNode_one_nonneg hn).trans hy.1.le; linarith [hy.2])
    (by intro h; apply hxy; linarith)
  rw [show b*(chordCap a+x)+c*(chordCap a+y) = chordCap a+(b*x+c*y) by
    linear_combination chordCap a * hbc] at h₁
  have hsum : ∑ r ∈ chordRoots n, (b*𝒰        (x-r)+c*𝒰        (y-r)) ≤
      ∑ r ∈ chordRoots n, 𝒰        (b*x+c*y-r) := by
    apply 𝓈                
    intro r hr
    have hp := chordRoots_le n r hr
    have h := hlog (x-r) (y-r) (sub_pos.mpr (hp.trans_lt hx.1)) (sub_pos.mpr (hp.trans_lt hy.1))
      (by intro h; apply hxy; linarith)
    rw [show b*(x-r)+c*(y-r) = b*x+c*y-r by linear_combination -r*hbc] at h
    exact h.le
  simp only [𝓳                     , ← 𝓆             ] at hsum
  linarith only [h₀, h₁, hsum, congrArg (· * 𝒰        (2^n)) hbc]

lemma outerProfile_peak {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) :
    ∃ peak ∈ Ioo (chordNode n 1) (chordCap a),
      IsMaxOn (chordProfile n a) (Icc (chordNode n 1) (chordCap a)) peak ∧
      StrictMonoOn (chordProfile n a) (Icc (chordNode n 1) peak) ∧
      StrictAntiOn (chordProfile n a) (Icc peak (chordCap a)) := by
  let lo := chordNode n 1
  let hi := chordCap a
  let W := chordProfile n a
  have hlohi : lo < hi := (𝒱               _).trans_lt (chordCap_gt_one ha ha₁)
  obtain ⟨p,hp,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlohi.le)
    (chordProfile_continuous n a).continuousOn
  have hmid : (lo+hi)/2 ∈ Ioo lo hi := ⟨by linarith, by linarith⟩
  have hp₀ : 0 < W p := (chordProfile_outer_pos hn hmid).trans_le
    (hm ⟨hmid.1.le,hmid.2.le⟩)
  have hpl : lo < p := by
    apply lt_of_le_of_ne hp.1
    rintro rfl
    change 0 < chordProfile n a (chordNode n 1) at hp₀
    rw [chordProfile_node (a := a) (k := 1) (by decide) hn] at hp₀
    exact lt_irrefl _ hp₀
  have hph : p < hi := by
    apply lt_of_le_of_ne hp.2
    rintro rfl
    change 0 < chordProfile n a (chordCap a) at hp₀
    rw [chordProfile_cap] at hp₀
    exact lt_irrefl _ hp₀
  have hc := chordProfile_outer_log_strict hn a
  have hml : IsMaxOn (fun t => 𝒰        (W t)) (Ioo lo hi) p := by
    intro t ht
    exact 𝕨.monotoneOn                     (chordProfile_outer_pos hn ht) hp₀ (hm ⟨ht.1.le,ht.2.le⟩)
  refine ⟨p, ⟨hpl,hph⟩, hm, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases hx.1.eq_or_lt with rfl | hx'
    · rw [chordProfile_node (a := a) (k := 1) (by decide) hn]
      exact chordProfile_outer_pos hn ⟨hxy,hy.2.trans_lt hph⟩
    have hy' : y ∈ Ioo lo hi := ⟨hx'.trans hxy, hy.2.trans_lt hph⟩
    have hxI : x ∈ Ioo lo hi := ⟨hx', hxy.trans hy'.2⟩
    have hlt : 𝒰        (W x) < 𝒰        (W y) := by
      rcases hy.2.eq_or_lt with rfl | hlt
      · apply lt_of_le_of_ne (hml hxI)
        intro he
        have hm' : IsMaxOn (fun t => 𝒰        (W t)) (Ioo lo hi) x := by
          intro z hz
          change 𝒰        (W z) ≤ 𝒰        (W x)
          rw [show 𝒰        (W x) = 𝒰        (W y) from he]
          exact hml hz
        exact hxy.ne (hc.eq_of_isMaxOn hml hm' ⟨hpl,hph⟩ hxI).symm
      · have h := hc.lt_on_openSegment hxI ⟨hpl,hph⟩ (hxy.trans hlt).ne
          (Ioo_subset_openSegment (𝕜 := ℝ) (show y ∈ Ioo x p from ⟨hxy,hlt⟩))
        rwa [min_eq_left (hml hxI)] at h
    exact 𝓽                   (chordProfile_outer_pos hn hxI) (chordProfile_outer_pos hn hy') |>.mp hlt
  · intro x hx y hy hxy
    rcases hy.2.eq_or_lt with rfl | hy'
    · rw [chordProfile_cap]
      exact chordProfile_outer_pos hn ⟨hpl.trans_le hx.1,hxy⟩
    have hx' : x ∈ Ioo lo hi := ⟨hpl.trans_le hx.1,hxy.trans hy'⟩
    have hyI : y ∈ Ioo lo hi := ⟨hx'.1.trans hxy, hy'⟩
    have hlt : 𝒰        (W y) < 𝒰        (W x) := by
      rcases hx.1.eq_or_lt with rfl | hlt
      · apply lt_of_le_of_ne (hml hyI)
        intro he
        have hm' : IsMaxOn (fun t => 𝒰        (W t)) (Ioo lo hi) y := by
          intro z hz
          change 𝒰        (W z) ≤ 𝒰        (W y)
          rw [show 𝒰        (W y) = 𝒰        (W p) from he]
          exact hml hz
        exact hxy.ne (hc.eq_of_isMaxOn hml hm' ⟨hpl,hph⟩ hyI)
      · have h := hc.lt_on_openSegment ⟨hpl,hph⟩ hyI (hlt.trans hxy).ne
          (Ioo_subset_openSegment (𝕜 := ℝ) (show x ∈ Ioo p y from ⟨hlt,hxy⟩))
        rwa [min_eq_right (hml hyI)] at h
    exact 𝓽                   (chordProfile_outer_pos hn hyI) (chordProfile_outer_pos hn hx') |>.mp hlt

end OMA.X_mo_511211


namespace OMA.X_mo_511211

open Set

noncomputable def chordAngle (n k : ℕ) : ℝ := (k : ℝ) * Real.pi / (n+1)

lemma chordAngle_le_pi (n k : ℕ) (hk : k ≤ n+1) : chordAngle n k ≤ Real.pi := by
  unfold chordAngle
  have hk' : (k : ℝ) ≤ n+1 := by exact_mod_cast hk
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg 𝒜.le           (sub_nonneg.mpr hk')]

lemma chordAngle_pos (n k : ℕ) (hk : 0 < k) : 0 < chordAngle n k := by
  unfold chordAngle
  positivity

lemma chordAngle_monotone (n : ℕ) : Monotone (chordAngle n) := by
  intro j k hj
  have hj' : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj
  unfold chordAngle
  gcongr

noncomputable def chordAmplitude (a t : ℝ) : ℝ :=
  𝒞         (1 + ((chordCap a)^2-1) / (𝒢        t)^2)

lemma chordAmplitude_pos {a t : ℝ} (hC : 1 < chordCap a) : 0 < chordAmplitude a t := by
  unfold chordAmplitude
  apply 𝒷.mpr            
  have h : 0 ≤ ((chordCap a)^2-1)/(𝒢        t)^2 :=
    div_nonneg (by nlinarith [sq_nonneg (chordCap a-1)]) (sq_nonneg _)
  linarith

lemma chordAmplitude_strictAnti {a : ℝ} (hC : 1 < chordCap a) :
    StrictAntiOn (chordAmplitude a) (Ioc 0 (Real.pi/2)) := by
  intro t ht u hu htu
  have ht₀ : 0 < 𝒢        t := 𝒩                            ht.1 (by linarith [ht.2,𝒜          ])
  have htu' := 𝕧                    
    ⟨by linarith [ht.1,𝒜          ], ht.2⟩ ⟨by linarith [hu.1,𝒜          ],hu.2⟩ htu
  have hcap : 0 < (chordCap a)^2-1 := by nlinarith [sq_nonneg (chordCap a-1)]
  have hsq : 0 < (𝒢        t)^2 := sq_pos_of_pos ht₀
  unfold chordAmplitude
  apply 𝓊                
  · exact add_nonneg zero_le_one (div_nonneg hcap.le (sq_nonneg _))
  · apply add_lt_add_right
    exact div_lt_div_of_pos_left hcap hsq (pow_lt_pow_left₀ htu' ht₀.le (by decide))

lemma chordProfile_angle (n : ℕ) {a t : ℝ} (hC : 1 < chordCap a) (ht : 0 < t)
    (htπ : t < Real.pi) :
    chordProfile n a (𝒦        t) = chordAmplitude a t * |𝒢        ((n+1)*t)| := by
  have ht₀ := 𝒩                            ht htπ
  have hsin := 𝒴                               (n := (n : ℤ)) (θ := t)
  change toeU n (𝒦        t) * 𝒢        t = _ at hsin
  push_cast at hsin
  have ha : chordWeight a (𝒦        t) = chordAmplitude a t * 𝒢        t := by
    have h₀ : 0 ≤ (chordCap a)^2-(𝒦        t)^2 := by
      have hc := 𝒶                      t
      nlinarith [sq_nonneg (𝒢        t), sq_nonneg (chordCap a-1)]
    have h₁ : 0 ≤ (chordCap a)^2-1 := by nlinarith [sq_nonneg (chordCap a-1)]
    unfold chordWeight chordAmplitude
    let S := 𝒢        t
    let H := (chordCap a)^2-1
    change 𝒞         ((chordCap a)^2-(𝒦        t)^2) = 𝒞         (1+H/S^2)*S
    calc
      _ = 𝒞         ((1+H/S^2)*S^2) := by
        apply congrArg 𝒞        
        have hne : S ≠ 0 := ht₀.ne'
        field_simp
        dsimp only [S,H]
        linear_combination -𝒶                      t
      _ = 𝒞         (1+H/S^2) * 𝒞         (S^2) :=
        𝓏             (add_nonneg zero_le_one (div_nonneg h₁ (sq_nonneg _))) _
      _ = _ := by rw [𝒽            ht₀.le]

  calc
    _ = chordAmplitude a t * |toeU n (𝒦        t) * 𝒢        t| := by
      rw [chordProfile, ha, abs_mul, abs_of_pos ht₀]
      ring
    _ = _ := by rw [hsin]

lemma chordProfile_phase_fold {n j : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) {a t : ℝ}
    (hC : 1 < chordCap a) (ht₁ : chordAngle n j < t) (ht₂ : t < chordAngle n (j+1))
    (ht₃ : t ≤ Real.pi/2) :
    ∃ r ∈ Ioo (chordNode n 1) (chordCap a),
      chordProfile n a (𝒦        t) < chordProfile n a r := by
  let u := t - chordAngle n j
  have hu : 0 < u := sub_pos.mpr ht₁
  have hbase := chordAngle_pos n j (by omega)
  have hut : u < t := by dsimp only [u]; linarith
  have htel : chordAngle n (j+1) = chordAngle n j + chordAngle n 1 := by
    unfold chordAngle
    push_cast
    ring
  have huhi : u < chordAngle n 1 := by dsimp only [u]; linarith
  have hθ : chordAngle n 1 < Real.pi := by
    unfold chordAngle
    simp only [𝒾           , one_mul]
    rw [div_lt_iff₀ (by positivity)]
    have hn₀ : 0 < (n:ℝ) := by positivity
    nlinarith [mul_pos 𝒜           hn₀]
  have hval : |𝒢        ((n+1)*t)| = |𝒢        ((n+1)*u)| := by
    have htu : ((n:ℝ)+1)*t = ((n:ℝ)+1)*u + (j:ℝ)*Real.pi := by
      dsimp only [u, chordAngle]
      field_simp
      ring
    rw [htu, 𝓅                      , abs_mul, abs_pow]
    simp
  have hsin : 0 < 𝒢        ((n+1)*u) := by
    apply 𝒩                            (by positivity)
    unfold chordAngle at huhi
    simp only [𝒾           , one_mul] at huhi
    have huhi' := (lt_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp huhi
    rwa [mul_comm]
  refine ⟨𝒦        u, ⟨?_, (𝒱               _).trans_lt hC⟩, ?_⟩
  · apply 𝒥                    
    · exact ⟨hu.le, huhi.le.trans hθ.le⟩
    · exact ⟨(chordAngle_pos n 1 (by decide)).le, hθ.le⟩
    · exact huhi
  · rw [chordProfile_angle n hC (hbase.trans ht₁) (by linarith [𝒜          ]),
      chordProfile_angle n hC hu (huhi.trans hθ), hval]
    apply mul_lt_mul_of_pos_right _ (abs_pos.mpr hsin.ne')
    exact chordAmplitude_strictAnti hC ⟨hu,hut.le.trans ht₃⟩ ⟨hbase.trans ht₁,ht₃⟩ hut

lemma chordProfile_pos_between_nodes {n j : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) (hjn : j+1 ≤ n)
    {a y : ℝ} (hC : 1 < chordCap a) (hy₀ : 0 ≤ y)
    (hlo : chordNode n (j+1) < y) (hhi : y < chordNode n j) :
    0 < chordProfile n a y := by
  have hy₁ : y < 1 := hhi.trans_le (𝒱               _)
  let t := 𝒻           y
  have htπ : t ≤ Real.pi := 𝓀                 _
  have ht₀ : 0 ≤ t := 𝓦                  _
  have hcos : 𝒦        t = y := 𝒸               (by linarith) hy₁.le
  have h₁ : chordAngle n j < t := by
    apply (𝒥.lt_iff_gt                    
      ⟨ht₀,htπ⟩
      ⟨(chordAngle_pos n j (by omega)).le,chordAngle_le_pi n j (by omega)⟩).mp
    rwa [hcos]
  have h₂ : t < chordAngle n (j+1) := by
    apply (𝒥.lt_iff_gt                    
      ⟨(chordAngle_pos n (j+1) (by omega)).le,chordAngle_le_pi n (j+1) (by omega)⟩
      ⟨ht₀,htπ⟩).mp
    rwa [hcos]
  have hπ : t < Real.pi := h₂.trans_le (chordAngle_le_pi n _ (by omega))
  let u := t - chordAngle n j
  have hu : 0 < u := sub_pos.mpr h₁
  have ht : 0 < t := (chordAngle_pos n j (by omega)).trans h₁
  have hsin : 0 < 𝒢        ((n+1)*u) := by
    apply 𝒩                            (by positivity)
    have h := mul_lt_mul_of_pos_right h₂ (by positivity : 0 < (n:ℝ)+1)
    have href : chordAngle n (j+1) * ((n:ℝ)+1) = ((j:ℝ)+1)*Real.pi := by
      unfold chordAngle
      push_cast
      field_simp
    have hjref : chordAngle n j * ((n:ℝ)+1) = (j:ℝ)*Real.pi := by
      unfold chordAngle
      field_simp
    rw [href] at h
    dsimp only [u]
    nlinarith only [h, hjref]
  have htu : ((n:ℝ)+1)*t = ((n:ℝ)+1)*u + (j:ℝ)*Real.pi := by
    dsimp only [u, chordAngle]
    field_simp
    ring
  rw [← hcos, chordProfile_angle n hC ht hπ, htu, 𝓅                      , abs_mul, abs_pow]
  simp only [abs_neg, abs_one, one_pow, one_mul, abs_of_pos hsin]
  exact mul_pos (chordAmplitude_pos hC) hsin

end OMA.X_mo_511211


namespace OMA.X_mo_511211

open Matrix Set OMA.S_mo_511211

lemma chordProfile_inner_lt_peak {n j : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) (hjn : j+1 ≤ n)
    {a p y : ℝ} (hC : 1 < chordCap a) (hy : 0 ≤ y)
    (hlo : chordNode n (j+1) < y) (hhi : y < chordNode n j)
    (hpeak : IsMaxOn (chordProfile n a) (Icc (chordNode n 1) (chordCap a)) p) :
    chordProfile n a y < chordProfile n a p := by
  let t := 𝒻           y
  have hy₁ : y ≤ 1 := hhi.le.trans (𝒱               _)
  have htI : t ∈ Icc 0 Real.pi := ⟨𝓦                  _, 𝓀                 _⟩
  have hcos : 𝒦        t = y := 𝒸               (by linarith) hy₁
  have h₁ : chordAngle n j < t := by
    apply (𝒥.lt_iff_gt                     htI
      ⟨(chordAngle_pos n j (by omega)).le, chordAngle_le_pi n j (by omega)⟩).mp
    rwa [hcos]
  have h₂ : t < chordAngle n (j+1) := by
    apply (𝒥.lt_iff_gt                    
      ⟨(chordAngle_pos n (j+1) (by omega)).le, chordAngle_le_pi n (j+1) (by omega)⟩ htI).mp
    rwa [hcos]
  obtain ⟨r,hr,htr⟩ := chordProfile_phase_fold hn hj hC h₁ h₂ (𝓮.mpr                         hy)
  rw [hcos] at htr
  exact htr.trans_le (hpeak ⟨hr.1.le, hr.2.le⟩)

lemma sMin_pos_on_gap {n j : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) (hjn : j+1 ≤ n)
    {a x : ℝ} (ha : 0 < a) (ha₁ : a < 1) (hx : 0 ≤ x)
    (hxl : μ n a (j+1) < x) (hxu : x < μ n a j) :
    0 < sMin (shifted n x a) := by
  let r := 𝒞         a
  let y := x/(2*r)
  have hr : 0 < r := 𝒷.mpr             ha
  have hr₂ : r^2 = a := 𝒯            ha.le
  have hden : 0 < 2*r := by positivity
  have hy : 0 ≤ y := div_nonneg hx hden.le
  have hyl : chordNode n (j+1) < y := (lt_div_iff₀ hden).mpr (by
    simpa [μ, chordNode, r, mul_comm, mul_assoc, mul_left_comm] using hxl)
  have hyu : y < chordNode n j := (div_lt_iff₀ hden).mpr (by
    simpa [μ, chordNode, r, mul_comm, mul_assoc, mul_left_comm] using hxu)
  have hy₁ : y < 1 := hyu.trans_le (𝒱               _)
  let t := 𝒻           y
  have hcos : 𝒦        t = y := 𝒸               (by linarith) hy₁.le
  have hxt : 2*r*𝒦        t = x := by
    rw [hcos]
    dsimp only [y]
    field_simp
  have ht : 0 < t := 𝓂.mpr               hy₁
  have htπ : t < Real.pi := 𝖂.mpr                 (by linarith)
  have hp := chordProfile_pos_between_nodes hn hj hjn (chordCap_gt_one ha ha₁) hy hyl hyu
  rw [← hcos, chordProfile_angle n (chordCap_gt_one ha ha₁) ht htπ] at hp
  by_contra! hc
  have hzero := (sMin_shifted_eq_zero_iff (by omega) a x).mp (le_antisymm hc (sMin_nonneg _))
  have he := recurrence_sine r t n
  rw [hr₂, hxt, hzero, zero_mul] at he
  have hsin : 𝒢        ((n+1)*t) = 0 := by
    push_cast at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hr.ne')
  rw [hsin, abs_zero, mul_zero] at hp
  exact lt_irrefl _ hp

lemma sMin_lt_radical_bound {n : ℕ} (hn : 2 ≤ n) {a x : ℝ}
    (ha : 0 < a) (ha₁ : a < 1) (hx : x ≤ μ n a 1) :
    sMin (shifted n x a) < 1 + a - x := by
  have h := sMin_shifted_le_add_abs (by omega : 0 < n) a x (μ n a 1)
  rw [sMin_zero_at_mu a ha.le (by decide) (by omega), zero_add,
    abs_of_nonpos (sub_nonpos.mpr hx)] at h
  have hμ : μ n a 1 ≤ 2*𝒞         a := by
    unfold μ
    simpa using mul_le_mul_of_nonneg_left (𝒱               _) (by positivity : 0 ≤ 2*𝒞         a)
  have hr : 𝒞         a < 1 := by simpa using 𝓊                 ha.le ha₁
  nlinarith [𝒯            ha.le, sq_pos_of_pos (sub_pos.mpr hr)]

noncomputable def gapY (n : ℕ) (a x : ℝ) : ℝ := chordLeft a x (sMin (shifted n x a))
noncomputable def gapZ (n : ℕ) (a x : ℝ) : ℝ := chordRight a x (sMin (shifted n x a))

lemma gapY_continuous {n : ℕ} (hn : 0 < n) (a : ℝ) : Continuous (gapY n a) :=
  (chordLeft_continuous a).comp (continuous_id.prodMk (sMin_shifted_lipschitz hn a).continuous)

lemma gapZ_continuous {n : ℕ} (hn : 0 < n) (a : ℝ) : Continuous (gapZ n a) :=
  (chordRight_continuous a).comp (continuous_id.prodMk (sMin_shifted_lipschitz hn a).continuous)

lemma gap_endpoint {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) {a : ℝ}
    (ha : 0 < a) (ha₁ : a < 1) (hμ : 0 ≤ μ n a j) :
    gapY n a (μ n a j) = chordNode n j ∧ gapZ n a (μ n a j) = chordCap a := by
  have hd : 0 < 2 * 𝒞         a := by positivity
  have hμ' : μ n a j ≤ 1 + a := by
    have h : μ n a j ≤ 2 * 𝒞         a := by
      unfold μ
      simpa using mul_le_mul_of_nonneg_left (𝒱               _) hd.le
    nlinarith [𝒯            ha.le, sq_nonneg (1-𝒞         a)]
  obtain ⟨hy,hz⟩ := chordCoordinates_zero ha hμ hμ'
  unfold gapY gapZ
  rw [sMin_zero_at_mu a ha.le hj hjn, hy, hz]
  unfold μ chordNode
  exact ⟨mul_div_cancel_left₀ _ hd.ne', rfl⟩

-- A continuous branch cannot meet the top of its inner lobe or the peak of the outer lobe.
lemma chord_branch_continue {D : Set ℝ} (hD : IsPreconnected D) {n j : ℕ}
    (hn : 2 ≤ n) (hj : 1 ≤ j) (hjn : j+1 ≤ n) {a p : ℝ} (hC : 1 < chordCap a)
    (hp : p ∈ Ioo (chordNode n 1) (chordCap a))
    (hpeak : IsMaxOn (chordProfile n a) (Icc (chordNode n 1) (chordCap a)) p)
    (hproperties : ∀ x ∈ D, 0 ≤ gapY n a x ∧ chordNode n (j+1) < gapY n a x ∧
      gapZ n a x < chordCap a ∧ chordProfile n a (gapY n a x) = chordProfile n a (gapZ n a x))
    (hseed : ∃ x ∈ D, gapY n a x < chordNode n j ∧ p < gapZ n a x) :
    ∀ x ∈ D, gapY n a x < chordNode n j ∧ p < gapZ n a x := by
  let U : Set D := {x | gapY n a x < chordNode n j ∧ p < gapZ n a x}
  have hyc : Continuous (fun x : D => gapY n a x) :=
    (gapY_continuous (by omega : 0 < n) a).comp continuous_subtype_val
  have hzc : Continuous (fun x : D => gapZ n a x) :=
    (gapZ_continuous (by omega : 0 < n) a).comp continuous_subtype_val
  have hopen : IsOpen U :=
    (isOpen_lt hyc continuous_const).inter (isOpen_lt continuous_const hzc)
  have hclosed : IsClosed U := by
    have he : U = {x : D | gapY n a x ≤ chordNode n j ∧ p ≤ gapZ n a x} := by
      ext x
      change (_ ∧ _) ↔ (_ ∧ _)
      constructor
      · exact fun h => ⟨h.1.le,h.2.le⟩
      · rintro ⟨hy,hz⟩
        obtain ⟨h₀,hlo,hcap,heq⟩ := hproperties x x.property
        have hy' : gapY n a x < chordNode n j := by
          apply lt_of_le_of_ne hy
          intro he
          rw [he, chordProfile_node hj (by omega)] at heq
          exact (chordProfile_outer_pos (by omega : 1 ≤ n) ⟨hp.1.trans_le hz, hcap⟩).ne' heq.symm
        refine ⟨hy', lt_of_le_of_ne hz ?_⟩
        intro h
        have hlt := chordProfile_inner_lt_peak hn hj hjn hC h₀ hlo hy' hpeak
        rw [h, ← heq] at hlt
        exact lt_irrefl _ hlt
    rw [he]
    exact (isClosed_le hyc continuous_const).inter (isClosed_le continuous_const hzc)
  letI : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp hD
  have hne : U.Nonempty := by
    obtain ⟨x,hx,hgood⟩ := hseed
    exact ⟨⟨x,hx⟩, hgood⟩
  have hAll := IsClopen.eq_univ ⟨hclosed,hopen⟩ hne
  intro x hx
  have hmem : (⟨x,hx⟩ : D) ∈ U := hAll.symm ▸ mem_univ _
  exact hmem

lemma gap_on_outer_branch {n j : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) (hjn : j+1 ≤ n)
    {a p : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hp : p ∈ Ioo (chordNode n 1) (chordCap a))
    (hpeak : IsMaxOn (chordProfile n a) (Icc (chordNode n 1) (chordCap a)) p)
    (hμp : 0 < μ n a j) (hodd : n % 2 = 1 → 0 ≤ μ n a (j+1)) :
    ∀ x ∈ Ici (0 : ℝ) ∩ Ioo (μ n a (j+1)) (μ n a j),
      chordNode n (j+1) < gapY n a x ∧ gapY n a x < chordNode n j ∧
      p < gapZ n a x ∧ gapZ n a x < chordCap a ∧
      chordProfile n a (gapY n a x) = chordProfile n a (gapZ n a x) ∧
      sMin (shifted n x a) = chordScale a * chordWeight a (gapY n a x) *
        chordWeight a (gapZ n a x) := by
  let u := μ n a j
  let l := μ n a (j+1)
  let D := Ici (0 : ℝ) ∩ Ioo l u
  let Y := gapY n a
  let Z := gapZ n a
  let C := chordCap a
  let L := chordScale a
  let T := chordNode n j
  have hC := chordCap_gt_one ha ha₁
  have hL := (scale_identities ha).1
  have hLC := chordScale_mul_cap ha
  have hT₁ : T ≤ 1 := 𝒱               _
  have hT : 0 < T := by
    change 0 < 2 * 𝒞         a * T at hμp
    rcases mul_pos_iff.mp hμp with h | h
    · exact h.2
    · exfalso
      have : 0 < 2 * 𝒞         a := by positivity
      linarith [h.1]
  have hU : u = (2*𝒞         a)*T := rfl
  have hU' : u = L*C*T := by rw [hU, hLC]
  have hl : l < u := by
    apply mul_lt_mul_of_pos_left (chordNode_lt_of_lt (by omega : j < j+1) (by omega : j+1 ≤ n+1))
    positivity
  have hD := ((convex_Ici (0:ℝ)).inter (convex_Ioo l u)).isPreconnected
  have hfacts (x : ℝ) (hx : x ∈ D) :
      0 ≤ Y x ∧ chordNode n (j+1) < Y x ∧ gapZ n a x < C ∧
      chordProfile n a (Y x) = chordProfile n a (Z x) ∧
      sMin (shifted n x a) = L * chordWeight a (Y x) * chordWeight a (Z x) ∧
      x = L * Y x * Z x ∧ Y x < Z x := by
    have hsp := sMin_pos_on_gap hn hj hjn ha ha₁ hx.1 hx.2.1 hx.2.2
    have hμ1 := eigenvalue_antitone a n 1 j hj (by omega)
    have hb := sMin_lt_radical_bound hn ha ha₁ (hx.2.2.le.trans hμ1)
    obtain ⟨hy, hyz, hz, hxy, hs, he⟩ :=
      sMin_chord hn ha hx.1 (fun h => (hodd h).trans_lt hx.2.1) hsp hb
    change 0 ≤ Y x at hy
    change Y x < Z x at hyz
    change Z x < C at hz
    change x = L * Y x * Z x at hxy
    have hlow : (2*𝒞         a)*chordNode n (j+1) < L*C*Y x := by
      calc
        _ = l := rfl
        _ < x := hx.2.1
        _ = (L*Y x)*Z x := hxy
        _ ≤ (L*Y x)*C := mul_le_mul_of_nonneg_left hz.le (mul_nonneg hL.le hy)
        _ = _ := by ring
    rw [hLC] at hlow
    exact ⟨hy, lt_of_mul_lt_mul_left hlow (by positivity), hz, he, hs, hxy, hyz⟩
  have hseed : ∃ x ∈ D, Y x < T ∧ p < Z x := by
    obtain ⟨hYu, hZu⟩ := gap_endpoint hj (by omega) ha ha₁ hμp.le
    let R := (C^2-T^2)/2
    let K := L^2 * R * C
    have hC₀ : 0 < C := by linarith
    have hR : 0 < R := by dsimp only [R]; nlinarith [sq_nonneg (C-1), pow_le_pow_left₀ hT.le hT₁ 2]
    have hK : 0 < K := by positivity
    let J := {x : ℝ | p < Z x ∧ R < C^2 - (Y x)^2 ∧ u-x < K/(T*L+1)}
    have hJ : IsOpen J :=
      (isOpen_lt continuous_const (gapZ_continuous (by omega : 0 < n) a)).inter
        ((isOpen_lt continuous_const (continuous_const.sub ((gapY_continuous (by omega : 0 < n) a).pow 2))).inter
          (isOpen_lt (continuous_const.sub continuous_id) continuous_const))
    have huJ : u ∈ J := by
      change p < Z u ∧ R < C^2-(Y u)^2 ∧ u-u < K/(T*L+1)
      change Y u = T at hYu
      change Z u = C at hZu
      rw [hYu, hZu, sub_self]
      exact ⟨hp.2, by dsimp only [R] at hR ⊢; linarith, by positivity⟩
    have humax : max 0 l < u := max_lt_iff.mpr ⟨hμp,hl⟩
    have huclosure : u ∈ closure (Ioo (max 0 l) u) := by
      rw [closure_Ioo humax.ne]
      exact ⟨humax.le,le_rfl⟩
    obtain ⟨x,hxJ,hxI⟩ := mem_closure_iff.mp huclosure J hJ huJ
    have hx : x ∈ D := ⟨(le_max_left _ _).trans hxI.1.le, (le_max_right _ _).trans_lt hxI.1, hxI.2⟩
    obtain ⟨hZp,hYb,hδb⟩ := hxJ
    obtain ⟨hY₀, _, hZC, _, hSq, hxy, hyz⟩ := hfacts x hx
    let δ := u-x
    have hδ : 0 < δ := sub_pos.mpr hxI.2
    have hZ₀ : 0 < Z x := hY₀.trans_lt hyz
    have hB : K * (C-Z x) ≤ δ^2 := by
      have hW₁ := chordWeight_sq hY₀ (hyz.le.trans hZC.le)
      have hW₂ := chordWeight_sq hZ₀.le hZC.le
      have hsδ : sMin (shifted n x a) ≤ δ := by
        have h := sMin_shifted_le_add_abs (by omega : 0 < n) a x u
        rw [show sMin (shifted n u a) = 0 from sMin_zero_at_mu a ha.le hj (by omega),
          zero_add, abs_of_nonpos (sub_nonpos.mpr hxI.2.le)] at h
        dsimp only [δ]
        linarith
      calc
        _ ≤ L^2 * (C^2-(Y x)^2) * (C+Z x) * (C-Z x) := by
          dsimp only [K]
          gcongr
          all_goals first | exact le_add_of_nonneg_right hZ₀.le | exact mul_nonneg (sq_nonneg _) (hR.le.trans hYb.le) | positivity | linarith only [hYb,hR,hZC]
        _ = (sMin (shifted n x a))^2 := by
          rw [hSq, mul_pow, mul_pow, hW₁, hW₂]
          ring
        _ ≤ _ := pow_le_pow_left₀ (sMin_nonneg _) hsδ 2
    have hδK : δ * (T*L) < K := by
      have hh := (lt_div_iff₀ (by positivity : 0 < T*L+1)).mp hδb
      nlinarith
    have hzδ : T*L*(C-Z x) < δ := by
      refine lt_of_mul_lt_mul_left ?_ hK.le
      calc
        _ = T*L * (K*(C-Z x)) := by ring
        _ ≤ T*L*δ^2 := mul_le_mul_of_nonneg_left hB (by positivity)
        _ = (δ*(T*L))*δ := by ring
        _ < K*δ := mul_lt_mul_of_pos_right hδK hδ
    refine ⟨x,hx,?_,hZp⟩
    refine lt_of_mul_lt_mul_left ?_ (show 0 ≤ L*Z x by positivity)
    rw [show L*Z x*Y x = x by linear_combination -hxy]
    dsimp only [δ] at hzδ
    linarith only [hzδ, hU']
  have hgood := chord_branch_continue hD hn hj hjn hC hp hpeak (fun x hx =>
    let ⟨h₀,h₁,h₂,h₃,_,_,_⟩ := hfacts x hx
    ⟨h₀,h₁,h₂,h₃⟩) hseed
  intro x hx
  obtain ⟨_,hlo,hcap,heq,hs,_,_⟩ := hfacts x hx
  exact ⟨hlo,(hgood x hx).1,(hgood x hx).2,hcap,heq,hs⟩

lemma gap_realize_inner {n j : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) (hjn : j+1 ≤ n)
    {a p y : ℝ} (ha : 0 < a) (ha₁ : a < 1) (hmul : 0 ≤ μ n a (j+1))
    (hp : p ∈ Ioo (chordNode n 1) (chordCap a))
    (hpeak : IsMaxOn (chordProfile n a) (Icc (chordNode n 1) (chordCap a)) p)
    (hy : y ∈ Ioo (chordNode n (j+1)) (chordNode n j)) :
    ∃ x ∈ Ioo (μ n a (j+1)) (μ n a j), gapY n a x = y ∧
      gapZ n a x ∈ Ioo p (chordCap a) ∧
      chordProfile n a (gapZ n a x) = chordProfile n a y ∧
      sMin (shifted n x a) = chordScale a * chordWeight a y * chordWeight a (gapZ n a x) := by
  have hμ : μ n a (j+1) < μ n a j := by
    apply mul_lt_mul_of_pos_left (chordNode_lt_of_lt (by omega : j < j+1) (by omega : j+1 ≤ n+1))
    positivity
  have hμu := hmul.trans_lt hμ
  obtain ⟨hle,_⟩ := gap_endpoint (by omega : 1 ≤ j+1) hjn ha ha₁ hmul
  obtain ⟨hue,_⟩ := gap_endpoint hj (by omega : j ≤ n) ha ha₁ hμu.le
  have hy' : y ∈ Ioo (gapY n a (μ n a (j+1))) (gapY n a (μ n a j)) := by rwa [hle,hue]
  obtain ⟨x,hx,hex⟩ := intermediate_value_Ioo hμ.le (gapY_continuous (by omega : 0 < n) a).continuousOn hy'
  obtain ⟨_,_,hz₀,hz₁,he,hs⟩ := gap_on_outer_branch hn hj hjn ha ha₁ hp hpeak hμu
    (fun _ => hmul) x ⟨hmul.trans hx.1.le,hx⟩
  rw [hex] at he hs
  exact ⟨x,hx,hex,⟨hz₀,hz₁⟩,he.symm,hs⟩

end OMA.X_mo_511211


namespace OMA.X_mo_511211

open Set

lemma toeU_order_at_one (n : ℕ) :
    toeU n 1 = (n:ℝ)+1 := by
  simpa [toeU] using 𝔊                               ℝ (n : ℤ)

lemma toeU_recurrence_nat (n : ℕ) (t : ℝ) :
    toeU (n+2 : ℕ) t = 2*t*toeU (n+1 : ℕ) t - toeU n t := by
  push_cast
  exact toeU_add_two n t

lemma toeU_pos_mono_index {t : ℝ} (ht : 1 ≤ t) (n : ℕ) :
    0 < toeU n t ∧ toeU n t < toeU (n+1 : ℕ) t := by
  induction n with
  | zero =>
    simp only [𝓴            , zero_add, 𝒾           , toeU_zero, toeU_one]
    constructor <;> linarith
  | succ k ih =>
    refine ⟨ih.1.trans ih.2, ?_⟩
    rw [show k+1+1 = k+2 by omega, toeU_recurrence_nat]
    have hp : 0 < toeU (k+1 : ℕ) t := ih.1.trans ih.2
    have hm := mul_nonneg (sub_nonneg.mpr ht) hp.le
    nlinarith [ih.2]

noncomputable def toeURatio (n : ℕ) (t : ℝ) : ℝ := toeU n t / toeU (n+1 : ℕ) t

lemma toeURatio_strictAnti (n : ℕ) : StrictAntiOn (toeURatio n) (Ici 1) := by
  induction n with
  | zero =>
    intro x hx y hy hxy
    simp only [toeURatio, 𝓴            , zero_add, 𝒾           , toeU_zero, toeU_one]
    apply div_lt_div_of_pos_left zero_lt_one (by linarith [show 1 ≤ x from hx])
    linarith
  | succ k ih =>
    have hratio (t : ℝ) (ht : 1 ≤ t) :
        toeURatio (k+1) t = 1/(2*t-toeURatio k t) ∧ 0 < 2*t-toeURatio k t := by
      have h₀ := (toeU_pos_mono_index ht (k+1)).1
      have h₁ := (toeU_pos_mono_index ht (k+2)).1
      have hd : 2*t-toeURatio k t = toeU (k+2 : ℕ) t / toeU (k+1 : ℕ) t := by
        rw [toeU_recurrence_nat]
        unfold toeURatio
        field_simp <;> ring
      rw [hd, toeURatio, one_div_div]
      exact ⟨rfl,div_pos h₁ h₀⟩
    intro x hx y hy hxy
    obtain ⟨hrx,hxp⟩ := hratio x hx
    obtain ⟨hry,_⟩ := hratio y hy
    rw [hrx,hry]
    apply div_lt_div_of_pos_left zero_lt_one hxp
    linarith [ih hx hy hxy]

lemma outerProfile_ratio {n : ℕ} {a t : ℝ} (ht : 1 ≤ t) :
    chordProfile n a t = toeURatio n t * chordProfile (n+1) a t := by
  obtain ⟨h₀,h₁⟩ := toeU_pos_mono_index ht n
  unfold chordProfile toeURatio
  rw [abs_of_pos h₀, abs_of_pos (h₀.trans h₁)]
  rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (h₀.trans h₁).ne']
  ring

lemma toeURatio_le_at_one {n : ℕ} {t : ℝ} (ht : 1 ≤ t) :
    toeURatio n t ≤ ((n:ℝ)+1)/(n+2) := by
  have h := (toeURatio_strictAnti n).antitoneOn (by simp : (1:ℝ) ∈ Ici 1) ht ht
  unfold toeURatio at h
  rw [toeU_order_at_one, toeU_order_at_one] at h
  push_cast at h
  simpa [toeURatio, add_assoc, show (1:ℝ)+1=2 by norm_num] using h

lemma sin_div_scale_gt {k t : ℝ} (hk : 1 < k) (ht : 0 < t) (hkt : k*t ≤ Real.pi/2) :
    𝒢        (k*t) < k*𝒢        t := by
  have hk₀ : 0 < k := by linarith
  have hk₁ : 0 < 1/k := by positivity
  have hk₂ : 0 < 1-1/k := by
    rw [sub_pos, div_lt_iff₀ hk₀, one_mul]
    exact hk
  have h :=
    strictConcaveOn_sin_Icc.2 (x := k*t) (y := 0)
      ⟨by positivity, by linarith [𝒜          ]⟩ ⟨le_rfl,𝒜.le          ⟩
      (by positivity) hk₁ hk₂ (by ring)
  simp only [smul_eq_mul, 𝕭            , mul_zero, add_zero] at h
  rw [show 1/k * (k*t) = t by field_simp] at h
  have h' := mul_lt_mul_of_pos_right h hk₀
  rwa [show (1/k * 𝒢        (k*t))*k = 𝒢        (k*t) by field_simp, mul_comm (𝒢        t)] at h'

lemma chordAmplitude_scale_gt {a k t : ℝ} (hC : 1 < chordCap a) (hk : 1 < k)
    (ht : 0 < t) (hkt : k*t ≤ Real.pi/2) :
    chordAmplitude a t / k < chordAmplitude a (k*t) := by
  have hk₀ : 0 < k := by linarith
  have ht' : t ≤ Real.pi/2 := by nlinarith [mul_pos (sub_pos.mpr hk) ht]
  have hsin_t := 𝒩                            ht (by linarith [𝒜          ])
  have hsin_kt := 𝒩                            (by positivity : 0 < k*t) (by linarith [𝒜          ])
  have hH : 0 < (chordCap a)^2-1 := by nlinarith [sq_nonneg (chordCap a-1)]
  have hsq := pow_lt_pow_left₀ (sin_div_scale_gt hk ht hkt) hsin_kt.le (by decide : 2 ≠ 0)
  rw [mul_pow] at hsq
  have hvol : ((chordCap a)^2-1)/(k^2*𝒢        t^2) <
      ((chordCap a)^2-1)/(𝒢        (k*t))^2 :=
    div_lt_div_of_pos_left hH (sq_pos_of_pos hsin_kt) hsq
  have h₁ : (1:ℝ)/k^2 < 1 := by
    rw [div_lt_iff₀ (by positivity), one_mul]
    nlinarith [sq_nonneg (k-1)]
  have hA := chordAmplitude_pos (t := t) hC
  apply (pow_lt_pow_iff_left₀ (div_nonneg hA.le hk₀.le)
    (chordAmplitude_pos hC).le (by decide : 2 ≠ 0)).mp
  unfold chordAmplitude
  rw [div_pow, 𝒯            (by positivity), 𝒯            (by positivity), add_div]
  rw [div_div, mul_comm (𝒢        t ^ 2)]
  exact add_lt_add h₁ hvol

lemma angle_mul_cot_strictAnti : StrictAntiOn (fun t : ℝ => t*𝒦        t/𝒢        t) (Ioc 0 (Real.pi/2)) := by
  have hsin (t : ℝ) (ht : t ∈ Ioc 0 (Real.pi/2)) : 0 < 𝒢        t :=
    𝒩                            ht.1 (by linarith [ht.2,𝒜          ])
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · apply (continuous_id.mul 𝖁                  ).continuousOn.div 𝓜.continuousOn                  
    exact fun t ht => (hsin t ht).ne'
  · intro t ht
    have ht' := interior_subset ht
    have hp := hsin t ht'
    have h :=
      (((hasDerivAt_id t).mul (𝕼                   t)).div (𝓎                   t) hp.ne').deriv
    change deriv (id * 𝒦        / 𝒢       ) t < 0
    rw [h]
    apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hp)
    have hsc : 𝒢        t * 𝒦        t < t := calc
      _ ≤ 𝒢        t * 1 := mul_le_mul_of_nonneg_left (𝒱               t) hp.le
      _ = 𝒢        t := mul_one _
      _ < _ := 𝓺           ht'.1
    simp only [id_eq, Pi.mul_apply]
    nlinarith only [hsc, congrArg (t*·) (𝒶                      t)]

lemma sin_ratio_strictMono {k : ℝ} (hk : 1 < k) :
    StrictMonoOn (fun t : ℝ => 𝒢        t / 𝒢        (k*t)) (Ioc 0 (Real.pi/(2*k))) := by
  have hk₀ : 0 < k := by linarith
  have hs (t : ℝ) (ht : t ∈ Ioc 0 (Real.pi/(2*k))) :
      t ∈ Ioc 0 (Real.pi/2) ∧ k*t ∈ Ioc 0 (Real.pi/2) ∧ 0 < 𝒢        t ∧ 0 < 𝒢        (k*t) := by
    have hkt := (le_div_iff₀ (by positivity : 0 < 2*k)).mp ht.2
    have ht' : t ≤ Real.pi/2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk.le) ht.1.le]
    have hkt' : k*t ≤ Real.pi/2 := by nlinarith
    exact ⟨⟨ht.1,ht'⟩,⟨mul_pos hk₀ ht.1,hkt'⟩,
      𝒩                            ht.1 (by linarith [𝒜          ]),
      𝒩                            (mul_pos hk₀ ht.1) (by linarith [𝒜          ])⟩
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · apply 𝓜.continuousOn.div                  
      (𝓜.comp                   (continuous_const.mul continuous_id)).continuousOn
    exact fun t ht => (hs t ht).2.2.2.ne'
  · intro t ht
    have ht' := interior_subset ht
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hs t ht'
    have htlt : t < k*t := by nlinarith [mul_pos (sub_pos.mpr hk) h₁.1]
    have hc := angle_mul_cot_strictAnti h₁ h₂ htlt
    have hc' : k*t * 𝒦        (k*t) * 𝒢        t < t*𝒦        t*𝒢        (k*t) := by
      exact (div_lt_div_iff₀ h₄ h₃).mp hc
    have harg : HasDerivAt (fun z : ℝ => k*z) k t := by
      simpa using (hasDerivAt_id t).const_mul k
    change 0 < deriv (𝒢        / 𝒢        ∘ HMul.hMul k) t
    rw [((𝓎                   t).div ((𝓎                   (k*t)).comp t harg) h₄.ne').deriv]
    apply div_pos _ (sq_pos_of_pos h₄)
    have hc'' := lt_of_mul_lt_mul_left
      (show t*(𝒢        t*(𝒦        (k*t)*k)) < t*(𝒦        t*𝒢        (k*t)) by
        convert hc' using 1 <;> ring) h₁.1.le
    simpa only [𝔣                  , sub_pos] using hc''

lemma chordAmplitude_ratio_strictMono {a k : ℝ} (hC : 1 < chordCap a) (hk : 1 < k) :
    StrictMonoOn (fun t : ℝ => chordAmplitude a (k*t) / chordAmplitude a t)
      (Ioc 0 (Real.pi/(2*k))) := by
  intro t ht u hu htu
  let H := chordCap a ^ 2 - 1
  have hh : 0 < H := by dsimp only [H]; nlinarith [sq_nonneg (chordCap a-1)]
  have hk₀ : 0 < k := by linarith
  have harg (t : ℝ) (ht : t ∈ Ioc 0 (Real.pi/(2*k))) :
      t ∈ Ioc 0 (Real.pi/2) ∧ k*t ∈ Ioc 0 (Real.pi/2) ∧ t < k*t ∧
      0 < 𝒢        t ∧ 𝒢        t < 𝒢        (k*t) := by
    have hkt : k*t ≤ Real.pi/2 := by
      have h := (le_div_iff₀ (by positivity : 0 < 2*k)).mp ht.2
      nlinarith
    have hx : t < k*t := by nlinarith [mul_pos (sub_pos.mpr hk) ht.1]
    have ht' := hx.le.trans hkt
    exact ⟨⟨ht.1,ht'⟩,⟨mul_pos hk₀ ht.1,hkt⟩,hx,
      𝒩                            ht.1 (by linarith [𝒜          ]),
      𝓙                                      (by linarith [ht.1,𝒜          ]) hkt hx⟩
  have hshape (x : ℝ) (hx : x ∈ Ioc 0 (Real.pi/(2*k))) :
      (chordAmplitude a (k*x)/chordAmplitude a x)^2 =
        1-(H/(H+𝒢        x^2))*(1-(𝒢        x/𝒢        (k*x))^2) := by
    obtain ⟨_,_,_,h₁,h₂⟩ := harg x hx
    have h₃ : 0 < 𝒢        (k*x) := h₁.trans h₂
    have hd : 0 < H + 𝒢        x^2 := add_pos_of_pos_of_nonneg hh (sq_nonneg _)
    have hd' : 0 < 1 + H/𝒢        x^2 :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hh.le (sq_nonneg _))
    unfold chordAmplitude
    change (𝒞         (1+H/𝒢        (k*x)^2)/𝒞         (1+H/𝒢        x^2))^2 = _
    rw [div_pow, 𝒯            (by positivity), 𝒯            hd'.le]
    field_simp <;> ring
  have hq := sin_ratio_strictMono hk ht hu htu
  have htq : 0 < 𝒢        t/𝒢        (k*t) := div_pos (harg t ht).2.2.2.1
    ((harg t ht).2.2.2.1.trans (harg t ht).2.2.2.2)
  have huq : 𝒢        u/𝒢        (k*u) < 1 :=
    (div_lt_one ((harg u hu).2.2.2.1.trans (harg u hu).2.2.2.2)).mpr (harg u hu).2.2.2.2
  have hq' : 1-(𝒢        u/𝒢        (k*u))^2 < 1-(𝒢        t/𝒢        (k*t))^2 := by
    have hq₂ := pow_lt_pow_left₀ hq htq.le (by decide : 2 ≠ 0)
    linarith
  have hq₀ : 0 < 1-(𝒢        u/𝒢        (k*u))^2 := by
    exact sub_pos.mpr (by
      simpa using pow_lt_pow_left₀ huq (htq.trans hq).le (by decide : 2 ≠ 0))
  have hfac : H/(H+𝒢        u^2) ≤ H/(H+𝒢        t^2) := by
    apply div_le_div_of_nonneg_left hh.le (by positivity)
    apply add_le_add_right
    have hsin := 𝓙                                     
      (by linarith [ht.1,𝒜          ]) (harg u hu).1.2 htu
    exact (pow_lt_pow_left₀ hsin (harg t ht).2.2.2.1.le (by decide : 2 ≠ 0)).le
  have hcoef : 0 < H/(H+𝒢        t^2) := by positivity
  have hprod := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hfac hq' hq₀.le hcoef
  apply (pow_lt_pow_iff_left₀
    (div_nonneg (chordAmplitude_pos hC).le (chordAmplitude_pos hC).le)
    (div_nonneg (chordAmplitude_pos hC).le (chordAmplitude_pos hC).le) (by decide : 2 ≠ 0)).mp
  rw [hshape t ht, hshape u hu]
  linarith

end OMA.X_mo_511211


namespace OMA.X_mo_511211

open Set OMA.S_mo_511211

noncomputable def phaseScale (n : ℕ) : ℝ := ((n:ℝ)+2)/(n+1)

lemma phaseScale_gt_one (n : ℕ) : 1 < phaseScale n := by
  unfold phaseScale
  rw [lt_div_iff₀ (by positivity), one_mul]
  linarith

lemma phaseScale_angle (n j : ℕ) :
    phaseScale n * chordAngle (n+1) j = chordAngle n j := by
  unfold phaseScale chordAngle
  push_cast
  field_simp
  ring

lemma phaseScale_factor (n : ℕ) : ((n:ℝ)+1)*phaseScale n = (n:ℝ)+2 := by
  unfold phaseScale
  field_simp

lemma phaseScale_elliptic_profile {n : ℕ} {a t : ℝ} (hC : 1 < chordCap a)
    (ht : 0 < t) (ht' : phaseScale n*t ≤ Real.pi/2) :
    chordProfile n a (𝒦        (phaseScale n*t)) =
      (chordAmplitude a (phaseScale n*t)/chordAmplitude a t) *
        chordProfile (n+1) a (𝒦        t) := by
  have hp : 0 < phaseScale n := zero_lt_one.trans (phaseScale_gt_one n)
  have hθ : t ≤ Real.pi/2 := by nlinarith [mul_pos (sub_pos.mpr (phaseScale_gt_one n)) ht]
  rw [chordProfile_angle n hC (mul_pos hp ht) (by linarith [𝒜          ]),
      chordProfile_angle (n+1) hC ht (by linarith [𝒜          ])]
  have hphase : ((n:ℝ)+1)*(phaseScale n*t) = (((n+1:ℕ):ℝ)+1)*t := by
    push_cast
    rw [← mul_assoc, phaseScale_factor]
    ring
  rw [hphase]
  field_simp [(chordAmplitude_pos (t := t) hC).ne']

lemma chordWeight_anti {a y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) :
    chordWeight a z ≤ chordWeight a y := by
  unfold chordWeight
  exact 𝓋                 (sub_le_sub_left (pow_le_pow_left₀ hy hyz 2) _)

lemma profile_anti_transfer_large {n : ℕ} {a p z : ℝ}
    (hz : 1 ≤ z) (hzC : z < chordCap a)
    (hW : StrictAntiOn (chordProfile (n+1) a) (Icc p (chordCap a))) (hpz : p ≤ z) :
    StrictAntiOn (chordProfile n a) (Icc z (chordCap a)) := by
  intro x hx y hy hxy
  rw [outerProfile_ratio (hz.trans hx.1), outerProfile_ratio (hz.trans hy.1)]
  have hxy' := hW ⟨hpz.trans hx.1,hx.2⟩ ⟨hpz.trans hy.1,hy.2⟩ hxy
  have hR := toeURatio_strictAnti n (hz.trans hx.1) (hz.trans hy.1) hxy
  have hQ : 0 < toeURatio n x := div_pos (toeU_pos_mono_index (hz.trans hx.1) n).1
    (toeU_pos_mono_index (hz.trans hx.1) (n+1)).1
  have hF : 0 ≤ chordProfile (n+1) a y := by unfold chordProfile chordWeight; positivity
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hR.le hxy' hF hQ

lemma profile_anti_transfer_small {n : ℕ} (hn : 1 ≤ n) {a p z : ℝ}
    (hC : 1 < chordCap a) (hz₀ : chordNode (n+1) 1 < z) (hz₁ : z < 1) (hpz : p ≤ z)
    (hW : StrictAntiOn (chordProfile (n+1) a) (Icc p (chordCap a))) :
    let v := 𝒦        (phaseScale n * 𝒻           z)
    chordNode n 1 < v ∧ v < z ∧
      StrictAntiOn (chordProfile n a) (Icc v (chordCap a)) := by
  let k := phaseScale n
  let φ := 𝒻           z
  let v := 𝒦        (k*φ)
  have hk := phaseScale_gt_one n
  have hk₀ := zero_lt_one.trans hk
  have hφ := 𝓂.mpr               hz₁
  have hφπ := 𝓀                 z
  have hzₙ : 0 ≤ z := (chordNode_one_nonneg (by omega : 1 ≤ n+1)).trans hz₀.le
  have hcos : 𝒦        φ = z := 𝒸               (by linarith) hz₁.le
  have hφ₁ : φ < chordAngle (n+1) 1 := by
    apply (𝒥.lt_iff_gt                    
      ⟨(chordAngle_pos (n+1) 1 (by decide)).le, chordAngle_le_pi _ _ (by omega)⟩
      ⟨hφ.le,hφπ⟩).mp
    rwa [hcos]
  have hscaled : k*φ < chordAngle n 1 := by
    rw [← phaseScale_angle n 1]
    exact mul_lt_mul_of_pos_left hφ₁ hk₀
  have ha : chordAngle n 1 ≤ Real.pi/2 := by
    unfold chordAngle
    rw [𝒾           ,one_mul]
    apply (div_le_div_iff_of_pos_left 𝒜           (by positivity) (by norm_num)).2
    exact_mod_cast (show 2 ≤ n+1 by omega)
  have hv₀ : chordNode n 1 < v := 𝒥                    
    ⟨mul_nonneg hk₀.le hφ.le, by linarith [hscaled,ha,𝒜          ]⟩
    ⟨(chordAngle_pos n 1 (by decide)).le, chordAngle_le_pi _ _ (by omega)⟩ hscaled
  have hv₁ : v < z := by
    rw [← hcos]
    have hlt : φ < k*φ := by nlinarith [mul_pos (sub_pos.mpr hk) hφ]
    exact 𝒥                     ⟨hφ.le,hφπ⟩
      ⟨mul_nonneg hk₀.le hφ.le,by linarith [hscaled,ha,𝒜          ]⟩ hlt
  refine ⟨hv₀,hv₁,?_⟩
  have hlarge := profile_anti_transfer_large (n := n) (by rfl : (1:ℝ) ≤ 1) hC hW
    (hpz.trans hz₁.le)
  have hsmall : StrictAntiOn (chordProfile n a) (Ico v 1) := by
    intro x hx y hy hxy
    let t := 𝒻           x/k
    let u := 𝒻           y/k
    have hx₁ : 0 ≤ x := (chordNode_one_nonneg (by omega : 1 ≤ n)).trans (hv₀.le.trans hx.1)
    have hy₁ : 0 ≤ y := hx₁.trans hxy.le
    have he₁ : 𝒦        (k*t) = x := by
      rw [show k*t = 𝒻           x by dsimp only [t]; rw [← mul_div_assoc, mul_div_cancel_left₀ _ (show k ≠ 0 from hk₀.ne')]]
      exact 𝒸               (by linarith) hx.2.le
    have he₂ : 𝒦        (k*u) = y := by
      rw [show k*u = 𝒻           y by dsimp only [u]; rw [← mul_div_assoc, mul_div_cancel_left₀ _ (show k ≠ 0 from hk₀.ne')]]
      exact 𝒸               (by linarith) hy.2.le
    have ht : 0 < t := div_pos (𝓂.mpr               hx.2) hk₀
    have hu : 0 < u := div_pos (𝓂.mpr               hy.2) hk₀
    have htu : u < t :=
      div_lt_div_of_pos_right (𝕩                       
        ⟨by linarith, hx.2.le⟩ ⟨by linarith,hy.2.le⟩ hxy) hk₀
    have htφ : t ≤ φ := by
      apply (div_le_iff₀ hk₀).mpr
      rw [mul_comm φ k]
      apply (𝒥.le_iff_ge                    
        ⟨mul_nonneg hk₀.le hφ.le,by linarith [hscaled,ha,𝒜          ]⟩
        ⟨𝓦                  _,𝓀                 _⟩).mp
      rw [𝒸               (by linarith : -1 ≤ x) hx.2.le]
      exact hx.1
    have hkt : k*t ≤ Real.pi/2 := by nlinarith [mul_le_mul_of_nonneg_left htφ hk₀.le]
    have hku : k*u ≤ Real.pi/2 := by nlinarith [mul_le_mul_of_nonneg_left htu.le hk₀.le]
    have hdomain (θ : ℝ) (hθ : 0 < θ) (hθ' : k*θ ≤ Real.pi/2) :
        θ ∈ Ioc 0 (Real.pi/(2*k)) :=
      ⟨hθ,(le_div_iff₀ (by positivity)).mpr (by nlinarith)⟩
    have hR := chordAmplitude_ratio_strictMono hC hk (hdomain u hu hku) (hdomain t ht hkt) htu
    have hcosZ (θ : ℝ) (hθ : 0 ≤ θ) (hθφ : θ ≤ φ) : 𝒦        θ ∈ Icc p (chordCap a) := by
      refine ⟨?_,(𝒱               _).trans hC.le⟩
      apply hpz.trans
      rw [← hcos]
      exact 𝒥.antitoneOn                     ⟨hθ,hθφ.trans hφπ⟩ ⟨hφ.le,hφπ⟩ hθφ
    have hF := hW (hcosZ t ht.le htφ) (hcosZ u hu.le (htu.le.trans htφ))
      (𝒥                     ⟨hu.le,htu.le.trans (htφ.trans hφπ)⟩ ⟨ht.le,htφ.trans hφπ⟩ htu)
    rw [← he₁, ← he₂, phaseScale_elliptic_profile hC hu hku, phaseScale_elliptic_profile hC ht hkt]
    have hden : 0 < chordAmplitude a (k*t)/chordAmplitude a t :=
      div_pos (chordAmplitude_pos hC) (chordAmplitude_pos hC)
    have hnon : 0 ≤ chordProfile (n+1) a (𝒦        u) := by unfold chordProfile chordWeight; positivity
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hR.le hF hnon hden
  have hsmall' : StrictAntiOn (chordProfile n a) (Icc v 1) := by
    intro x hx y hy hxy
    rcases hy.2.eq_or_lt with rfl | hy'
    · have hx' : x ∈ Ico v 1 := ⟨hx.1,hxy⟩
      let t := (x+1)/2
      have ht : t ∈ Ico v 1 := ⟨by dsimp only [t]; linarith [hx.1], by dsimp only [t]; linarith⟩
      apply lt_of_le_of_lt _ (hsmall hx' ht (by dsimp only [t]; linarith))
      have hc : IsClosed {y : ℝ | chordProfile n a y ≤ chordProfile n a t} :=
        isClosed_le (chordProfile_continuous n a) continuous_const
      apply hc.closure_subset_iff.mpr (show Ioo t 1 ⊆ _ from fun y hy =>
        (hsmall ht ⟨ht.1.trans hy.1.le,hy.2⟩ hy.1).le)
      rw [closure_Ioo ht.2.ne]
      exact ⟨ht.2.le,le_rfl⟩
    · exact hsmall ⟨hx.1,hxy.trans hy'⟩ ⟨hy.1,hy'⟩ hxy
  intro x hx y hy hxy
  by_cases hY : y ≤ 1
  · exact hsmall' ⟨hx.1,hxy.le.trans hY⟩ ⟨hy.1,hY⟩ hxy
  by_cases hX : 1 ≤ x
  · exact hlarge ⟨hX,hx.2⟩ ⟨(not_le.mp hY).le,hy.2⟩ hxy
  exact (hlarge ⟨le_rfl,hC.le⟩ ⟨(not_le.mp hY).le,hy.2⟩ (not_le.mp hY)).trans
    (hsmall' ⟨hx.1,(not_le.mp hX).le⟩ ⟨(hv₁.trans hz₁).le,le_rfl⟩ (not_le.mp hX))


lemma chordAngle_le_half_pi {n j : ℕ} (h : 2*j ≤ n+1) :
    chordAngle n j ≤ Real.pi/2 := by
  unfold chordAngle
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h' : 2*(j:ℝ) ≤ n+1 := by exact_mod_cast h
  nlinarith [mul_nonneg 𝒜.le           (sub_nonneg.mpr h')]

lemma chordNode_nonneg {n j : ℕ} (h : 2*j ≤ n+1) : 0 ≤ chordNode n j := by
  apply 𝒿                         
  refine ⟨?_,chordAngle_le_half_pi h⟩
  change -(Real.pi/2) ≤ chordAngle n j
  have h₀ : 0 ≤ chordAngle n j := by unfold chordAngle; positivity
  linarith [𝒜          ]

lemma outer_peak_le_of_decreasing {n : ℕ} {a p v : ℝ}
    (hp : p ≤ chordCap a) (hv : v ≤ chordCap a)
    (hm : IsMaxOn (chordProfile n a) (Icc (chordNode n 1) (chordCap a)) p)
    (hvl : chordNode n 1 ≤ v)
    (hd : StrictAntiOn (chordProfile n a) (Icc v (chordCap a))) : p ≤ v := by
  by_contra! h
  exact (not_lt_of_ge (hm ⟨hvl,hv⟩))
    (hd ⟨le_rfl,hv⟩ ⟨h.le,hp⟩ h)

lemma middle_chord_compare {n : ℕ} (hn : 2 ≤ n) {a P y z θ : ℝ} (hC : 1 < chordCap a)
    (hy : y = 𝒦        θ) (hθ : 0 < θ) (hθs : phaseScale n*θ ≤ Real.pi/2)
    (hyz : y < z) (hZ : z ∈ Ioo P (chordCap a)) (hZ₀ : chordNode (n+1) 1 < z)
    (he : chordProfile (n+1) a y = chordProfile (n+1) a z)
    (hW : StrictAntiOn (chordProfile (n+1) a) (Icc P (chordCap a))) :
    ∃ v ∈ Ioo (chordNode n 1) (chordCap a), v ≤ z ∧
      chordProfile n a v < chordProfile n a (𝒦        (phaseScale n*θ)) ∧
      StrictAntiOn (chordProfile n a) (Icc v (chordCap a)) := by
  have hk := phaseScale_gt_one n
  have hk₀ := zero_lt_one.trans hk
  have hp : 0 < chordProfile (n+1) a z := chordProfile_outer_pos (by omega) ⟨hZ₀,hZ.2⟩
  have hθhalf : θ ≤ Real.pi/2 := by nlinarith [mul_pos (sub_pos.mpr hk) hθ]
  have hρ : chordProfile n a (𝒦        (phaseScale n*θ)) =
      (chordAmplitude a (phaseScale n*θ)/chordAmplitude a θ) * chordProfile (n+1) a z := by
    rw [phaseScale_elliptic_profile hC hθ hθs, ← hy, he]
  by_cases hz : 1 ≤ z
  · have hnode : chordNode n 1 < 1 := by
      have ha := chordAngle_pos n 1 (by decide)
      have hle := chordAngle_le_pi n 1 (by omega)
      simpa [chordNode, chordAngle] using 𝒥                     ⟨le_rfl,𝒜.le          ⟩
        ⟨ha.le,hle⟩ ha
    refine ⟨z,⟨hnode.trans_le hz,hZ.2⟩,le_rfl,?_,profile_anti_transfer_large hz hZ.2 hW hZ.1.le⟩
    rw [outerProfile_ratio hz, hρ]
    apply mul_lt_mul_of_pos_right _ hp
    have hb : toeURatio n z ≤ 1/phaseScale n := by
      unfold phaseScale
      rw [one_div_div]
      exact toeURatio_le_at_one hz
    apply hb.trans_lt
    rw [lt_div_iff₀ (chordAmplitude_pos hC), one_div, inv_mul_eq_div]
    exact chordAmplitude_scale_gt hC hk hθ hθs
  · have hz' := not_le.mp hz
    have hz₀ := (chordNode_one_nonneg (by omega : 1 ≤ n+1)).trans hZ₀.le
    let φ := 𝒻           z
    have hφ : 0 < φ := 𝓂.mpr               hz'
    have heφ : 𝒦        φ = z := 𝒸               (by linarith) hz'.le
    have hφθ : φ < θ := by
      apply (𝒥.lt_iff_gt                     ⟨hθ.le,by linarith [𝒜          ]⟩
        ⟨hφ.le,𝓀                 _⟩).mp
      rwa [heφ,← hy]
    have hφs := (mul_le_mul_of_nonneg_left hφθ.le hk₀.le).trans hθs
    obtain ⟨hv₀,hvz,hDec⟩ := profile_anti_transfer_small (by omega : 1 ≤ n) hC hZ₀ hz' hZ.1.le hW
    refine ⟨𝒦        (phaseScale n*φ),⟨hv₀,hvz.trans hZ.2⟩,hvz.le,?_,hDec⟩
    rw [phaseScale_elliptic_profile hC hφ hφs,heφ,hρ]
    apply mul_lt_mul_of_pos_right _ hp
    apply chordAmplitude_ratio_strictMono hC hk _ _ hφθ
    · refine ⟨hφ,(le_div_iff₀ (by positivity)).mpr ?_⟩
      nlinarith
    · refine ⟨hθ,(le_div_iff₀ (by positivity)).mpr ?_⟩
      nlinarith

lemma η_bdd (n : ℕ) (hn : 2 ≤ n) (a : ℝ) :
    BddAbove ((fun x : ℝ => sMin (shifted n x a)) '' Icc (μ n a n) (μ n a 1)) := by
  exact (isCompact_Icc.image (sMin_shifted_lipschitz (by omega : 0 < n) a).continuous).bddAbove

lemma sMin_le_η_of_interval {n : ℕ} (hn : 2 ≤ n) {a x : ℝ} (ha : 0 ≤ a)
    (hx : x ∈ Icc (μ n a n) (μ n a 1)) : sMin (shifted n x a) ≤ η n a := by
  rw [eta_eq_sup_interval n a hn]
  exact le_csSup (η_bdd n hn a) ⟨x,hx,rfl⟩

lemma noncentral_gap_bound {n j : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) (hjn : 2*(j+1) ≤ n+1)
    {a x : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hx : x ∈ Icc (μ (n+1) a (j+1)) (μ (n+1) a j)) :
    sMin (shifted (n+1) x a) ≤ η n a := by
  have hη₀ : 0 ≤ η n a := by
    have hμ := eigenvalue_antitone a n 1 n (by omega) (by omega)
    have h := sMin_le_η_of_interval hn ha.le (x := μ n a 1) ⟨hμ,le_rfl⟩
    rwa [sMin_zero_at_mu a ha.le (by decide : 1 ≤ (1:ℕ)) (by omega)] at h
  rcases hx.1.eq_or_lt with h | hl
  · rw [← h,sMin_zero_at_mu a ha.le (by omega) (by omega)]
    exact hη₀
  rcases hx.2.eq_or_lt with h | hu
  · rw [h,sMin_zero_at_mu a ha.le hj (by omega)]
    exact hη₀
  obtain ⟨p,hp,hm,_,hpd⟩ := outerProfile_peak (by omega : 1 ≤ n) ha ha₁
  obtain ⟨P,hP,hM,_,hPd⟩ := outerProfile_peak (by omega : 1 ≤ n+1) ha ha₁
  have hx₀ : 0 ≤ x := (mul_nonneg (by positivity : 0 ≤ 2*𝒞         a)
    (chordNode_nonneg (by omega : 2*(j+1) ≤ n+1+1))).trans hl.le
  obtain ⟨hyl,hyu,hzP,hzC,he,hs⟩ := gap_on_outer_branch (by omega : 2 ≤ n+1) hj
    (by omega : j+1 ≤ n+1) ha ha₁ hP hM (hx₀.trans_lt hu)
    (fun _ => mul_nonneg (by positivity) (chordNode_nonneg (by omega : 2*(j+1) ≤ n+1+1)))
    x ⟨hx₀,hl,hu⟩
  let y := gapY (n+1) a x
  let z := gapZ (n+1) a x
  let θ := 𝒻           y
  let k := phaseScale n
  have hy₀ : 0 ≤ y := (chordNode_nonneg (by omega : 2*(j+1) ≤ n+1+1)).trans hyl.le
  have hy₁ : y < 1 := hyu.trans_le (𝒱               _)
  have hy : 𝒦        θ = y := 𝒸               (by linarith) hy₁.le
  have hθ : 0 < θ := 𝓂.mpr               hy₁
  have hθI : θ ∈ Icc 0 Real.pi := ⟨hθ.le,𝓀                 _⟩
  have hθl : chordAngle (n+1) j < θ := by
    apply (𝒥.lt_iff_gt                     hθI
      ⟨(chordAngle_pos _ _ (by omega : 0 < j)).le,chordAngle_le_pi _ _ (by omega)⟩).mp
    rwa [hy]
  have hθu : θ < chordAngle (n+1) (j+1) := by
    apply (𝒥.lt_iff_gt                    
      ⟨(chordAngle_pos _ _ (by omega : 0 < j+1)).le,chordAngle_le_pi _ _ (by omega)⟩ hθI).mp
    rwa [hy]
  have hk₀ := zero_lt_one.trans (phaseScale_gt_one n)
  have hscaled₁ : k*θ < chordAngle n (j+1) := by
    rw [← phaseScale_angle]
    exact mul_lt_mul_of_pos_left hθu hk₀
  have hscaled₀ : chordAngle n j < k*θ := by
    rw [← phaseScale_angle]
    exact mul_lt_mul_of_pos_left hθl hk₀
  have hhalf := chordAngle_le_half_pi hjn
  have hθs := hscaled₁.le.trans hhalf
  let Y := 𝒦        (k*θ)
  have hY : Y ∈ Ioo (chordNode n (j+1)) (chordNode n j) := by
    have hI : k*θ ∈ Icc 0 Real.pi := ⟨by positivity,by linarith [𝒜          ]⟩
    exact ⟨𝒥                     hI ⟨(chordAngle_pos _ _ (by omega : 0 < j+1)).le,
      chordAngle_le_pi _ _ (by omega)⟩ hscaled₁,
      𝒥                     ⟨(chordAngle_pos _ _ (by omega : 0 < j)).le,
        chordAngle_le_pi _ _ (by omega)⟩ hI hscaled₀⟩
  have hnode : chordNode (n+1) j ≤ chordNode (n+1) 1 := by
    rcases hj.eq_or_lt with h | h
    · rw [← h]
    · exact (chordNode_lt_of_lt h (by omega)).le
  have hyz : y < z := hyu.trans (hnode.trans_lt (hP.1.trans hzP))
  have hyY : Y < y := by
    have hθ' : θ < k*θ := by nlinarith [mul_pos (sub_pos.mpr (phaseScale_gt_one n)) hθ]
    rw [← hy]
    exact 𝒥                     hθI ⟨by positivity,by linarith [𝒜          ]⟩ hθ'
  obtain ⟨v,hv,hvz,hvW,hvdec⟩ := middle_chord_compare hn (chordCap_gt_one ha ha₁)
    hy.symm hθ hθs hyz ⟨hzP,hzC⟩ (hP.1.trans hzP) he hPd
  have hpv := outer_peak_le_of_decreasing hp.2.le hv.2.le hm hv.1.le hvdec
  have hμl : 0 ≤ μ n a (j+1) := mul_nonneg (by positivity) (chordNode_nonneg hjn)
  obtain ⟨X,hX,_,hZ,hEq,hS⟩ :=
    gap_realize_inner hn hj (by omega : j+1 ≤ n) ha ha₁ hμl hp hm hY
  have hZlt : gapZ n a X < v := by
    by_contra! h
    exact (not_lt_of_ge (hpd.antitoneOn ⟨hpv,hv.2.le⟩ ⟨hZ.1.le,hZ.2.le⟩ h))
      (hvW.trans_eq hEq.symm)
  have hY₀ := (chordNode_nonneg hjn).trans hY.1.le
  have hZ₀ := (chordNode_one_nonneg (by omega : 1 ≤ n)).trans (hp.1.le.trans hZ.1.le)
  have hSt : sMin (shifted (n+1) x a) ≤ sMin (shifted n X a) := by
    rw [hs,hS]
    apply mul_le_mul_of_nonneg
    · exact mul_le_mul_of_nonneg_left (chordWeight_anti hY₀ hyY.le) (scale_identities ha).1.le
    · exact chordWeight_anti hZ₀ (hZlt.le.trans hvz)
    · unfold chordWeight
      exact mul_nonneg (scale_identities ha).1.le (𝒳                _)
    · exact 𝒳                _
  apply hSt.trans (sMin_le_η_of_interval hn ha.le _)
  exact ⟨(eigenvalue_antitone a n (j+1) n (by omega) (by omega)).trans hX.1.le,
    hX.2.le.trans (eigenvalue_antitone a n 1 j hj (by omega))⟩

end OMA.X_mo_511211


namespace OMA.X_mo_511211

open Set OMA.S_mo_511211

noncomputable def outerParameter (a : ℝ) : ℝ := 2*chordCap a^2-1

lemma outerParameter_eq (a : ℝ) (ha : 0 < a) :
    outerParameter a = (a + a⁻¹)/2 := by
  have h := (scale_identities ha).2.2.1
  unfold outerParameter
  field_simp
  linear_combination h

lemma toeU_zero_argument (m : ℕ) : |toeU (2*m : ℕ) 0| = 1 := by
  have h := 𝔉                                        ℝ (m:ℤ)
  push_cast
  rw [toeU, h]
  simp

lemma chordProfile_even_zero {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) (m : ℕ) :
    chordProfile (2*m) a 0 = chordCap a := by
  unfold chordProfile chordWeight
  rw [toeU_zero_argument, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero, mul_one, 𝒽           ]
  exact (zero_lt_one.trans (chordCap_gt_one ha ha₁)).le

lemma toeU_invariant (n : ℕ) (t : ℝ) :
    toeU (n+1:ℕ) t ^ 2 + toeU n t ^ 2 -
      2*t*toeU (n+1:ℕ) t*toeU n t = 1 := by
  induction n with
  | zero => simp [toeU_zero,toeU_one]; ring
  | succ n ih =>
    rw [show n+1+1=n+2 by omega, toeU_recurrence_nat]
    linear_combination ih

lemma toeU_outer_pos (n : ℕ) {t : ℝ} (ht : chordNode n 1 < t) : 0 < toeU n t := by
  rw [toeU_factor]
  exact mul_pos (by positivity) (𝓪               fun r hr =>
    sub_pos.mpr ((chordRoots_le n r hr).trans_lt ht))

lemma chordNode_index_lt (n : ℕ) : chordNode n 1 < chordNode (n+1) 1 := by
  have h : chordAngle (n+1) 1 < chordAngle n 1 := by
    unfold chordAngle
    push_cast
    simp only [𝒾           ,one_mul]
    apply div_lt_div_of_pos_left 𝒜           (by positivity)
    linarith
  exact 𝒥                    
    ⟨(chordAngle_pos _ _ (by decide)).le,chordAngle_le_pi _ _ (by omega)⟩
    ⟨(chordAngle_pos _ _ (by decide)).le,chordAngle_le_pi _ _ (by omega)⟩ h

lemma toeURatio_strictAnti_of_root (n : ℕ) :
    StrictAntiOn (toeURatio n) (Ioi (chordNode (n+1) 1)) := by
  induction n with
  | zero =>
    have hc : chordNode 1 1 = 0 := by
      unfold chordNode
      norm_num [𝓛                  ]
    intro x hx y hy hxy
    rw [hc] at hx hy
    simp only [toeURatio,𝓴            ,zero_add,𝒾           ,toeU_zero,toeU_one]
    apply div_lt_div_of_pos_left zero_lt_one (mul_pos (by norm_num) hx)
    linarith
  | succ k ih =>
    have hratio (t : ℝ) (ht : chordNode (k+2) 1 < t) :
        toeURatio (k+1) t = 1/(2*t-toeURatio k t) ∧ 0 < 2*t-toeURatio k t := by
      have h₀ := toeU_outer_pos (k+1) ((chordNode_index_lt (k+1)).trans ht)
      have h₁ := toeU_outer_pos (k+2) ht
      have hd : 2*t-toeURatio k t = toeU (k+2 : ℕ) t / toeU (k+1 : ℕ) t := by
        rw [toeU_recurrence_nat]
        unfold toeURatio
        field_simp <;> ring
      rw [hd,toeURatio,one_div_div]
      exact ⟨rfl,div_pos h₁ h₀⟩
    intro x hx y hy hxy
    obtain ⟨hrx,hxp⟩ := hratio x hx
    obtain ⟨hry,_⟩ := hratio y hy
    rw [hrx,hry]
    apply div_lt_div_of_pos_left zero_lt_one hxp
    have h := ih ((chordNode_index_lt (k+1)).trans hx) ((chordNode_index_lt (k+1)).trans hy) hxy
    linarith

noncomputable def referencePhase (m : ℕ) : ℝ := Real.pi/(2*m+1)

lemma referencePhase_pos (m : ℕ) : 0 < referencePhase m := by unfold referencePhase; positivity

lemma referencePhase_lt_node {m : ℕ} (hm : 1 ≤ m) :
    referencePhase m < chordAngle m 1 := by
  unfold referencePhase chordAngle
  simp only [𝒾           ,one_mul]
  apply div_lt_div_of_pos_left 𝒜           (by positivity)
  have hm' : 0 < (m:ℝ) := by positivity
  linarith

lemma referencePhase_lt_pi {m : ℕ} (hm : 1 ≤ m) :
    referencePhase m < Real.pi := by
  unfold referencePhase
  rw [div_lt_iff₀ (by positivity)]
  have h : 0 < (m:ℝ) := by positivity
  nlinarith [mul_pos 𝒜           h]

lemma ratio_at_reference (m : ℕ) (hm : 1 ≤ m) :
    𝒦        (referencePhase m) ∈ Ioo (chordNode m 1) 1 ∧
    toeU m (𝒦        (referencePhase m)) = toeU (m-1 : ℕ) (𝒦        (referencePhase m)) := by
  let φ := referencePhase m
  have hφ := referencePhase_pos m
  have hφπ := referencePhase_lt_pi hm
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact 𝒥                     ⟨hφ.le,hφπ.le⟩
      ⟨(chordAngle_pos _ _ (by decide)).le,chordAngle_le_pi _ _ (by omega)⟩
      (referencePhase_lt_node hm)
  · simpa using 𝒥                     ⟨le_rfl,𝒜.le          ⟩ ⟨hφ.le,hφπ.le⟩ hφ
  · have h₀ := 𝒴                               (n := (m:ℤ)) (θ := φ)
    have h₁ := 𝒴                               (n := ((m-1:ℕ):ℤ)) (θ := φ)
    have hsin := 𝒩                            hφ hφπ
    apply (mul_right_cancel₀ hsin.ne')
    change toeU m (𝒦        φ) * 𝒢        φ = _ at h₀
    change toeU (m-1:ℕ) (𝒦        φ)*𝒢        φ = _ at h₁
    rw [h₀,h₁]
    push_cast [hm]
    rw [show ((m:ℝ)+1)*φ = Real.pi-(((m:ℝ)-1)+1)*φ by
      dsimp only [φ,referencePhase]; field_simp; ring, 𝕰              ]

lemma even_ratio_root {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) :
    ∃ ρ ∈ Ioo (𝒦        (referencePhase m)) (outerParameter a),
      toeURatio (m-1) ρ = a := by
  let ζ := outerParameter a
  let q := 𝒦        (referencePhase m)
  have hz : 1 < ζ := by dsimp only [ζ,outerParameter]; nlinarith [chordCap_gt_one ha ha₁]
  have hm₁ : m-1+1 = m := by omega
  obtain ⟨hq,hqeq⟩ := ratio_at_reference m hm
  have hqR : toeURatio (m-1) q = 1 := by
    unfold toeURatio
    rw [hm₁,← hqeq,div_self (toeU_outer_pos m hq.1).ne']
  have hrpos : 0 < toeURatio (m-1) ζ := by
    unfold toeURatio
    rw [hm₁]
    exact div_pos (toeU_pos_mono_index hz.le (m-1)).1 (toeU_pos_mono_index hz.le m).1
  have hrlt : toeURatio (m-1) ζ < 1 := by
    unfold toeURatio
    apply (div_lt_one (toeU_pos_mono_index hz.le (m-1+1)).1).mpr
    exact (toeU_pos_mono_index hz.le (m-1)).2
  have hs₀ := toeU_invariant (m-1) ζ
  have hζeq := outerParameter_eq a ha
  have hfac :
      (toeURatio (m-1) ζ-a)*(toeURatio (m-1) ζ-a⁻¹) *
        toeU (m-1+1:ℕ) ζ^2 = 1 := by
    let U := toeU (m-1+1:ℕ) ζ
    let V := toeU (m-1 : ℕ) ζ
    let r := toeURatio (m-1) ζ
    have hr : r*U = V := div_mul_cancel₀ V (toeU_pos_mono_index hz.le (m-1+1)).1.ne'
    have haa : a*a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
    change (r-a)*(r-a⁻¹)*U^2 = 1
    calc
      _ = (r*U-a*U)*(r*U-a⁻¹*U) := by ring
      _ = 1 := by
        rw [hr]
        change U^2+V^2-2*ζ*U*V = 1 at hs₀
        change ζ = (a+a⁻¹)/2 at hζeq
        linear_combination hs₀ + U^2*haa + 2*U*V*hζeq
  have hza : toeURatio (m-1) ζ < a := by
    by_contra! h
    have hai : 1 < a⁻¹ := (one_lt_inv₀ ha).mpr ha₁
    have hnon := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr (hrlt.trans hai).le)
    have := mul_nonpos_of_nonpos_of_nonneg hnon (sq_nonneg (toeU (m-1+1:ℕ) ζ))
    linarith
  have hc : ContinuousOn (toeURatio (m-1)) (Icc q ζ) := by
    unfold toeURatio toeU
    apply ContinuousOn.div (𝓭                     _).continuousOn (𝓭                     _).continuousOn
    intro t ht
    rw [hm₁]
    exact (toeU_outer_pos m (hq.1.trans_le ht.1)).ne'
  have hy : a ∈ Ioo (toeURatio (m-1) ζ) (toeURatio (m-1) q) := ⟨hza, hqR.symm ▸ ha₁⟩
  exact intermediate_value_Ioo' (hq.2.le.trans hz.le) hc hy

lemma even_chord_difference {m : ℕ} (hm : 1 ≤ m) {a z : ℝ} (ha : 0 < a)
    (hz : 0 ≤ z) (hzC : z ≤ chordCap a) :
    let t := 2*z^2-1
    let U := toeU m t
    let V := toeU (m-1 : ℕ) t
    2*(chordProfile (2*m) a z ^ 2 - (chordCap a)^2) = -(1+t)*(U-a*V)*(U-a⁻¹*V) := by
  let t := 2*z^2-1
  let U := toeU m t
  let V := toeU (m-1 : ℕ) t
  have huv := toeU_invariant (m-1) t
  rw [show m-1+1=m by omega] at huv
  change U^2+V^2-2*t*U*V = 1 at huv
  have hh : toeU (2*m : ℕ) z = U+V := by
    have he := toeU_half_even m z
    push_cast
    rw [he]
    simp [U,V,t,𝔔            hm]
  have hcap := outerParameter_eq a ha
  have haa : a*a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  change 2*(chordProfile (2*m) a z ^ 2 - (chordCap a)^2) = -(1+t)*(U-a*V)*(U-a⁻¹*V)
  rw [chordProfile,mul_pow,sq_abs,hh,chordWeight_sq hz hzC]
  unfold outerParameter at hcap
  dsimp only [t] at *
  linear_combination ((2*z^2-1)+1)*V^2*haa +
    2*((2*z^2-1)+1)*U*V*hcap + (2*chordCap a^2)*huv


lemma reflection_node (n j : ℕ) (hj : j ≤ n+1) :
    chordNode n (n+1-j) = -chordNode n j := by
  unfold chordNode
  rw [show (((n+1-j:ℕ):ℝ)*Real.pi/(n+1)) = Real.pi-(j:ℝ)*Real.pi/(n+1) by
    push_cast [𝔔            hj]
    field_simp <;> ring, 𝓫              ]

lemma central_even_upper_pos (m : ℕ) (hm : 1 ≤ m) :
    0 < chordNode (2*m) m := by
  have hθ : chordAngle (2*m) m < Real.pi/2 := by
    unfold chordAngle
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    push_cast
    nlinarith [𝒜          ]
  apply 𝓵                      
  exact ⟨by change -(Real.pi/2) < chordAngle (2*m) m; linarith [chordAngle_pos (2*m) m (by omega),𝒜          ],hθ⟩

lemma central_even_lower_neg (m : ℕ) (hm : 1 ≤ m) :
    chordNode (2*m) (m+1) < 0 := by
  rw [show m+1 = 2*m+1-m by omega, reflection_node _ _ (by omega)]
  exact neg_neg_of_pos (central_even_upper_pos m hm)

lemma central_even_inner_bound {m : ℕ} (hm : 1 ≤ m) {a y : ℝ}
    (ha : 0 < a) (ha₁ : a < 1) (hy : 0 ≤ y) (hy' : y < chordNode (2*m) m) :
    chordProfile (2*m) a y ≤ chordCap a := by
  let t := 𝒻           y
  let δ := Real.pi/2-t
  let K := (2:ℝ)*m+1
  have hy₁ : y < 1 := hy'.trans_le (𝒱               _)
  have ht : 0 < t := 𝓂.mpr               hy₁
  have hth := 𝓮.mpr                         hy
  have htπ : t ≤ Real.pi := 𝓀                 _
  have hty : 𝒦        t = y := 𝒸               (by linarith) hy₁.le
  have hθ : chordAngle (2*m) m < t := by
    apply (𝒥.lt_iff_gt                     ⟨ht.le,htπ⟩
      ⟨(chordAngle_pos _ _ (by omega : 0 < m)).le,chordAngle_le_pi _ _ (by omega)⟩).mp
    rwa [hty]
  have hδ : 0 ≤ δ := sub_nonneg.mpr hth
  have hK : 1 ≤ K := by dsimp only [K]; linarith [show 0 ≤ (m:ℝ) by positivity]
  have hδK : δ ≤ K*δ := by nlinarith [mul_nonneg (sub_nonneg.mpr hK) hδ]
  have hδπ : K*δ < Real.pi/2 := by
    have hh := mul_lt_mul_of_pos_left hθ (show 0 < K by positivity)
    have ee : K*chordAngle (2*m) m = (m:ℝ)*Real.pi := by
      dsimp only [K,chordAngle]
      push_cast
      field_simp <;> ring
    rw [ee] at hh
    dsimp only [K,δ] at *
    nlinarith
  have hsin : |𝒢        (K*t)| = 𝒦        (K*δ) := by
    rw [show K*t = Real.pi/2 - K*δ + (m:ℝ)*Real.pi by dsimp only [K,δ]; ring,
      𝓅                      , abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      𝕱                      , abs_of_nonneg]
    apply 𝒿                         
    exact ⟨by linarith [mul_nonneg (show 0 ≤ K by positivity) hδ,𝒜          ],hδπ.le⟩
  have hc : 𝒦        (K*δ) ≤ 𝒦        δ := 𝒥.antitoneOn                    
    ⟨hδ,by linarith [𝒜          ]⟩
    ⟨hδ.trans hδK,by linarith [𝒜          ]⟩ hδK
  have hsin' : |𝒢        (K*t)| ≤ 𝒢        t := by
    rw [hsin,← 𝓶                      ]
    exact hc
  have h := 𝒴                               (n := ((2*m:ℕ):ℤ)) (θ := t)
  change toeU (2*m : ℕ) (𝒦        t)*𝒢        t = _ at h
  push_cast at h
  have ht₀ := 𝒩                            ht (hth.trans_lt (by linarith [𝒜          ]))
  have hu : |toeU (2*m:ℕ) y| ≤ 1 := by
    rw [← hty]
    have habs := congrArg abs h
    change |toeU (2*m:ℕ) (𝒦        t)*𝒢        t| = |𝒢        (K*t)| at habs
    rw [abs_mul,abs_of_pos ht₀] at habs
    apply le_of_mul_le_mul_right _ ht₀
    rw [habs,one_mul]
    exact hsin'
  unfold chordProfile
  have hW : chordWeight a y ≤ chordCap a := by
    have hw := chordWeight_anti (a := a) (y := 0) le_rfl hy
    simpa [chordWeight,𝒽            (zero_lt_one.trans (chordCap_gt_one ha ha₁)).le] using hw
  exact (mul_le_mul_of_nonneg hW hu (𝒳                _) (by linarith [chordCap_gt_one ha ha₁])).trans_eq (mul_one _)

lemma central_even_height {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) :
    ∃ ρ ∈ Ioo (𝒦        (referencePhase m)) (outerParameter a),
      toeURatio (m-1) ρ = a ∧
      (sMin (shifted (2*m) 0 a))^2 = 2*a*(outerParameter a-ρ) ∧
      ∀ x ∈ Icc 0 (μ (2*m) a m), sMin (shifted (2*m) x a) ≤ sMin (shifted (2*m) 0 a) := by
  obtain ⟨ρ,hρ,hρr⟩ := even_ratio_root hm ha ha₁
  obtain ⟨p,hp,hmx,_,hd⟩ := outerProfile_peak (by omega : 1 ≤ 2*m) ha ha₁
  let n := 2*m
  let C := chordCap a
  let Z := 𝒞         ((1+ρ)/2)
  let z₀ := gapZ n a 0
  let M := sMin (shifted n 0 a)
  have hC := chordCap_gt_one ha ha₁
  have hμU : 0 < μ n a m := mul_pos (by positivity) (central_even_upper_pos m hm)
  have hμL : μ n a (m+1) < 0 := mul_neg_of_pos_of_neg (by positivity) (central_even_lower_neg m hm)
  have hbranch := gap_on_outer_branch (show 2≤n by dsimp [n]; omega) hm
    (show m+1≤n by dsimp [n]; omega) ha ha₁ hp hmx hμU (by dsimp [n]; omega)
  obtain ⟨_,_,hz₀p,hz₀C,he₀,hs₀⟩ := hbranch 0 ⟨by simp,hμL,hμU⟩
  have hy₀ : gapY n a 0 = 0 := by simp [gapY,chordLeft]
  rw [hy₀, chordProfile_even_zero ha ha₁] at he₀
  have hρ₀ : 0 ≤ ρ := by
    have hq : 0 ≤ 𝒦        (referencePhase m) := by
      apply 𝒿                         
      have hb : referencePhase m ≤ Real.pi/2 := by
        unfold referencePhase
        apply (div_le_div_iff_of_pos_left 𝒜           (by positivity) (by norm_num)).mpr
        have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
        linarith
      exact ⟨by linarith [referencePhase_pos m,𝒜          ],hb⟩
    exact hq.trans hρ.1.le
  have hZ₀ : 0 < Z := 𝒷.2             (by positivity : 0 < (1+ρ)/2)
  have hZsq : Z^2 = (1+ρ)/2 := 𝒯            (by positivity : 0 ≤ (1+ρ)/2)
  have hZC : Z < C := by
    have hh : Z^2 < C^2 := by dsimp only [outerParameter] at hρ; linarith [hρ.2]
    exact (pow_lt_pow_iff_left₀ hZ₀.le (zero_lt_one.trans hC).le (by decide : 2 ≠ 0)).mp hh
  have hZm : chordNode n 1 < Z := by
    have h₁ : 𝒦        (referencePhase m) = chordNode n 1 := by
      simp [chordNode,referencePhase,n,Nat.cast_mul]
    have hf : chordNode n 1 ≤ 1 := 𝒱               _
    have hl := chordNode_one_nonneg (show 1≤n by dsimp [n]; omega)
    have hh : chordNode n 1 ^ 2 < Z^2 := by
      rw [hZsq,← h₁] at *
      nlinarith [mul_nonneg hl (sub_nonneg.mpr hf), hρ.1]
    exact (pow_lt_pow_iff_left₀ hl hZ₀.le (by decide : 2 ≠ 0)).mp hh
  have hrho_root : chordNode m 1 < ρ := (ratio_at_reference m hm).1.1.trans hρ.1
  have hUρ : 0 < toeU m ρ := toeU_outer_pos m hrho_root
  have hratioρ : toeU m ρ-a⁻¹ * toeU (m-1:ℕ) ρ = 0 := by
    unfold toeURatio at hρr
    rw [show m-1+1=m by omega] at hρr
    have h := (div_eq_iff hUρ.ne').mp hρr
    rw [h]
    field_simp <;> ring
  have hWZ : chordProfile n a Z = C := by
    have hh := even_chord_difference hm ha hZ₀.le hZC.le
    change _ = -(1+(2*Z^2-1)) *
      (toeU m (2*Z^2-1)-a*toeU (m-1:ℕ) (2*Z^2-1)) *
      (toeU m (2*Z^2-1)-a⁻¹*toeU (m-1:ℕ) (2*Z^2-1)) at hh
    rw [show 2*Z^2-1=ρ by rw [hZsq]; ring, hratioρ,mul_zero] at hh
    exact (pow_left_inj₀ (by unfold chordProfile chordWeight; positivity)
      (zero_lt_one.trans hC).le (by decide : 2 ≠ 0)).mp (by linarith only [hh])
  have hZeq : z₀ = Z := by
    rcases lt_trichotomy z₀ Z with h | h | h
    · have hW := hd ⟨hz₀p.le,hz₀C.le⟩ ⟨hz₀p.le.trans h.le,hZC.le⟩ h
      rw [hWZ,← he₀] at hW
      exact (lt_irrefl _ hW).elim
    · exact h
    · let t := 2*z₀^2-1
      have hzt : 0 < z₀ := hZ₀.trans h
      have ht : ρ < t := by
        have hs := pow_lt_pow_left₀ h hZ₀.le (by decide : 2 ≠ 0)
        dsimp only [t]
        linarith
      have htroot := hrho_root.trans ht
      have hU := toeU_outer_pos m htroot
      have hh := (toeURatio_strictAnti_of_root (m-1)) (show ρ ∈ Ioi (chordNode (m-1+1) 1) by
        rwa [show m-1+1=m by omega]) (show t ∈ Ioi (chordNode (m-1+1) 1) by
        rw [show m-1+1=m by omega]; exact htroot) ht
      rw [hρr,toeURatio,show m-1+1=m by omega] at hh
      have hv := (div_lt_iff₀ hU).mp hh
      have hfac : 0 < toeU m t-a⁻¹*toeU (m-1:ℕ) t := by
        apply sub_pos.mpr
        have h := mul_lt_mul_of_pos_left hv (inv_pos.mpr ha)
        rwa [← mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] at h
      have hfac' : 0 < toeU m t-a*toeU (m-1:ℕ) t := by
        have hV : 0 < toeU (m-1:ℕ) t := toeU_outer_pos _ (by
          have hnode := chordNode_index_lt (m-1)
          rw [show m-1+1=m by omega] at hnode
          exact hnode.trans htroot)
        have haa : a < a⁻¹ := ha₁.trans ((one_lt_inv₀ ha).mpr ha₁)
        linarith [mul_lt_mul_of_pos_right haa hV]
      have hh := even_chord_difference hm ha hzt.le hz₀C.le
      change 2*(chordProfile n a z₀^2-C^2) =
        -(1+t)*(toeU m t-a*toeU (m-1:ℕ) t)*(toeU m t-a⁻¹*toeU (m-1:ℕ) t) at hh
      rw [← he₀,sub_self,mul_zero] at hh
      have hn := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
        (neg_neg_of_pos (show 0<1+t by dsimp only [t]; nlinarith [sq_pos_of_pos hzt])) hfac') hfac
      linarith
  have hW₀ : chordWeight a 0 = C := by
    simp [chordWeight,𝒽            (zero_lt_one.trans hC).le,C]
  change M = chordScale a * chordWeight a (gapY n a 0) * chordWeight a z₀ at hs₀
  rw [hy₀,hW₀,hZeq,chordScale_mul_cap ha] at hs₀
  refine ⟨ρ,hρ,hρr,?_,?_⟩
  · change M^2 = _
    rw [hs₀,mul_pow,mul_pow,𝒯            ha.le,chordWeight_sq hZ₀.le hZC.le,hZsq]
    unfold outerParameter
    ring
  · intro x hx
    rcases hx.2.eq_or_lt with h | h
    · rw [h,sMin_zero_at_mu a ha.le hm (by omega)]
      exact sMin_nonneg _
    obtain ⟨_,hy,hzp,hzc,he,hs⟩ := hbranch x ⟨hx.1,hμL.trans_le hx.1,h⟩
    have hy' : 0 ≤ gapY n a x := (chordCoordinates ha hx.1 (sMin_nonneg _)
      (sMin_lt_radical_bound (show 2≤n by dsimp [n]; omega) ha ha₁
        (hx.2.trans (eigenvalue_antitone a n 1 m hm (by dsimp [n]; omega))))).1
    have hh := central_even_inner_bound hm ha ha₁ hy' hy
    have hzge : z₀ ≤ gapZ n a x := by
      by_contra! hzlt
      have hW := hd ⟨hzp.le,hzc.le⟩ ⟨hz₀p.le,hz₀C.le⟩ hzlt
      rw [← he,← he₀] at hW
      exact (not_lt_of_ge hh) hW
    have hzw : chordWeight a (gapZ n a x) ≤ chordWeight a z₀ :=
      chordWeight_anti ((chordNode_one_nonneg (show 1≤n by dsimp [n]; omega)).trans (hp.1.le.trans hz₀p.le)) hzge
    have hyw := chordWeight_anti (a := a) (y := 0) le_rfl hy'
    rw [hW₀] at hyw
    rw [hs]
    change _ ≤ M
    rw [hs₀, ← hZeq, ← chordScale_mul_cap ha]
    apply mul_le_mul_of_nonneg (mul_le_mul_of_nonneg_left hyw (scale_identities ha).1.le) hzw
    · exact mul_nonneg (scale_identities ha).1.le (𝒳                _)
    · exact 𝒳                _

end OMA.X_mo_511211


namespace OMA.X_mo_511211

open Set OMA.S_mo_511211

lemma central_odd_node_zero (m : ℕ) : chordNode (2*m+1) (m+1) = 0 := by
  unfold chordNode
  rw [show (((m+1:ℕ):ℝ)*Real.pi/(↑(2*m+1)+1)) = Real.pi/2 by
    push_cast
    field_simp
    ring,𝓛                  ]

lemma central_odd_node_pos {m : ℕ} (hm : 1 ≤ m) : 0 < chordNode (2*m+1) m := by
  rw [← central_odd_node_zero m]
  exact chordNode_lt_of_lt (by omega : m < m+1) (by omega)

noncomputable def centralSquare (m : ℕ) (ζ t : ℝ) : ℝ :=
  (ζ-t)*(1+t)*(toeU m t)^2

lemma odd_profile_square {m : ℕ} {a t : ℝ} (ht : 0 ≤ t) (htC : t ≤ chordCap a) :
    chordProfile (2*m+1) a t ^ 2 = centralSquare m (outerParameter a) (2*t^2-1) := by
  unfold chordProfile centralSquare outerParameter
  rw [mul_pow,sq_abs,chordWeight_sq ht htC]
  have h : toeU (2*m+1 : ℕ) t = 2*t*toeU m (2*t^2-1) := by
    push_cast
    exact toeU_half_odd m t
  rw [h]
  ring

lemma toeU_hasDerivAt (m : ℕ) (t : ℝ) :
    HasDerivAt (toeU m) ((𝒹                      ℝ m).derivative.eval t) t :=
  𝔘                     _ _

lemma toeU_derivative_identity (m : ℕ) (t : ℝ) :
    (t^2-1)*(𝒹                      ℝ m).derivative.eval t =
      (m:ℝ)*t*toeU m t - ((m:ℝ)+1)*toeU ((m:ℤ)-1) t := by
  open Polynomial Polynomial.Chebyshev in
  have h := congrArg (fun p : ℝ[X] => p.eval t) (add_one_mul_T_eq_poly_in_U (R := ℝ) m)
  open Polynomial Polynomial.Chebyshev in
  have ht := congrArg (fun p : ℝ[X] => p.eval t) (T_eq_X_mul_U_sub_U ℝ ((m:ℤ)-1))
  simp only [sub_add_cancel, show (m:ℤ)-1+2=(m:ℤ)+1 by omega] at ht
  simp only [𝓔                  ,𝓯                  ,𝔚                  ,𝔛                  ,𝓗                ,
    𝔟                  ,𝔞                      , Int.cast_natCast] at h ht
  unfold toeU
  linear_combination -h + ((m:ℝ)+1)*ht

lemma centralSquare_hasDerivAt (m : ℕ) (ζ t : ℝ) :
    HasDerivAt (centralSquare m ζ)
      ((ζ-1-2*t)*toeU m t^2 +
        (ζ-t)*(1+t)*2*toeU m t*(𝒹                      ℝ m).derivative.eval t) t := by
  have h := ((((hasDerivAt_const t ζ).sub (hasDerivAt_id t)).mul
    ((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id t))).mul ((toeU_hasDerivAt m t).pow 2))
  change HasDerivAt (centralSquare m ζ) _ t at h
  apply HasDerivAt.congr_deriv h
  simp [id, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  ring

lemma centralSquare_at_ratio {m : ℕ} (hm : 1 ≤ m) {a ρ : ℝ} (ha : 0 < a)
    (hρ : chordNode m 1 < ρ) (hr : toeURatio (m-1) ρ = a) :
    centralSquare m (outerParameter a) ρ = (1+ρ)/(2*a) ∧
    1 = 2*a*(outerParameter a-ρ)*toeU m ρ^2 := by
  have hu := toeU_invariant (m-1) ρ
  have h : m-1+1=m := by omega
  unfold toeURatio at hr
  rw [h] at hr hu
  have hU := toeU_outer_pos m hρ
  have hv := (div_eq_iff hU.ne').mp hr
  rw [hv] at hu
  have hζ := outerParameter_eq a ha
  have haa : a*a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  have hQ : 1 = 2*a*(outerParameter a-ρ)*toeU m ρ^2 := by
    linear_combination -hu - (toeU m ρ)^2*haa - 2*a*(toeU m ρ)^2*hζ
  refine ⟨?_,hQ⟩
  unfold centralSquare
  apply (eq_div_iff (show 2*a ≠ 0 by positivity)).mpr
  linear_combination -(1+ρ)*hQ

lemma centralSquare_inner_bound {m : ℕ} {ζ u : ℝ} (hζ : 1 < ζ) (hu : -1 < u)
    (hu' : u < -chordNode m 1) (hm : 1 ≤ m) :
    centralSquare m ζ u ≤ (ζ+chordNode m 1)/(1+chordNode m 1) := by
  have hω := chordNode_one_nonneg hm
  have hu₀ : u < 0 := hu'.trans_le (neg_nonpos.mpr hω)
  have hu₁ : u < 1 := by linarith
  let θ := 𝒻           u
  have hcos : 𝒦        θ = u := 𝒸               hu.le hu₁.le
  have ht := 𝒴                               (n := (m:ℤ)) (θ := θ)
  change toeU m (𝒦        θ)*𝒢        θ = _ at ht
  rw [hcos] at ht
  have hs := 𝒶                      θ
  rw [hcos] at hs
  have hmul : toeU m u ^ 2 * (1-u^2) ≤ 1 := by
    rw [show 1-u^2 = 𝒢        θ^2 by linarith only [hs],← mul_pow,ht]
    exact 𝕯                  _
  have hdiv : 0 < 1-u := by linarith
  have hdiv' : 0 < 1+chordNode m 1 := by linarith
  calc
    _ ≤ (ζ-u)/(1-u) := by
      apply (le_div_iff₀ hdiv).mpr
      unfold centralSquare
      have h := mul_le_mul_of_nonneg_left hmul (by linarith : 0 ≤ ζ-u)
      nlinarith only [h]
    _ ≤ _ := by
      apply (div_le_div_iff₀ hdiv hdiv').mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hζ.le) (show 0 ≤ -u-chordNode m 1 by linarith)]


lemma centralSquare_derivative_ratio_pos {m : ℕ} (hm : 1 ≤ m) {a ρ : ℝ}
    (ha : 0 < a) (ha₁ : a < 1) (hρ₀ : chordNode m 1 < ρ) (hρa : ρ ≤ a)
    (hR : toeURatio (m-1) ρ = a) :
    0 < deriv (centralSquare m (outerParameter a)) ρ := by
  let ζ := outerParameter a
  let U := toeU m ρ
  let D := (𝒹                      ℝ m).derivative.eval ρ
  have hU : 0 < U := toeU_outer_pos m hρ₀
  have hρp : 0 ≤ ρ := (chordNode_one_nonneg hm).trans hρ₀.le
  have hρ₁ : ρ < 1 := hρa.trans_lt ha₁
  have hζ : 1 < ζ := by dsimp only [ζ,outerParameter]; nlinarith [chordCap_gt_one ha ha₁]
  have hI := toeU_derivative_identity m ρ
  have hEq : toeU (m-1:ℕ) ρ = a * U := by
    unfold toeURatio at hR
    rw [show m-1+1=m by omega] at hR
    exact (div_eq_iff hU.ne').mp hR
  rw [show (m:ℤ)-1=((m-1:ℕ):ℤ) by exact (Int.ofNat_sub hm).symm,hEq] at hI
  change (ρ^2-1)*D = (m:ℝ)*ρ*U-((m:ℝ)+1)*(a*U) at hI
  have hpos : 0 < 1-ρ^2 := by nlinarith [sq_nonneg (1-ρ)]
  have hM : 0 ≤ (m:ℝ)+1 := by positivity
  have hDU : ρ*U ≤ (1-ρ^2)*D := by
    nlinarith only [hI, mul_nonneg (mul_nonneg hM (sub_nonneg.mpr hρa)) hU.le]
  have hζρ : 0 ≤ ζ-ρ := by linarith
  have hρD := mul_le_mul_of_nonneg_left hDU (show 0 ≤ 2*(ζ-ρ)*(1+ρ)*U by positivity)
  have hprod : 0 < (ζ-1)*U^2*(1+ρ)^2 := by positivity
  rw [(centralSquare_hasDerivAt m ζ ρ).deriv]
  apply pos_of_mul_pos_left _ (le_of_lt hpos)
  nlinarith only [hρD,hprod]

lemma centralSquare_outer_antitone {m : ℕ} (hm : 1 ≤ m) {a p z : ℝ}
    (hp : 0 ≤ p) (hpz : p ≤ z) (hz : z ≤ chordCap a)
    (hd : StrictAntiOn (chordProfile (2*m+1) a) (Icc p (chordCap a))) :
    StrictAntiOn (centralSquare m (outerParameter a)) (Icc (2*z^2-1) (outerParameter a)) := by
  let C := chordCap a
  have hC : 0 ≤ C := hp.trans (hpz.trans hz)
  intro x hx y hy hxy
  have hroot (t : ℝ) (ht : t ∈ Icc (2*z^2-1) (outerParameter a)) :
      let w := 𝒞         ((1+t)/2)
      z ≤ w ∧ w ≤ C ∧ 2*w^2-1=t := by
    have h := ht.1
    have h₀ : 0 ≤ (1+t)/2 := by nlinarith [sq_nonneg z]
    have hsq := 𝒯            h₀
    have hz' : 0 ≤ z := hp.trans hpz
    have hw := 𝒳                ((1+t)/2)
    refine ⟨(pow_le_pow_iff_left₀ hz' hw (by decide : 2 ≠ 0)).mp (by linarith),
      (pow_le_pow_iff_left₀ hw hC (by decide : 2 ≠ 0)).mp ?_,by linarith⟩
    have hb := ht.2
    unfold outerParameter at hb
    linarith
  obtain ⟨h₁,h₂,h₃⟩ := hroot x hx
  obtain ⟨h₄,h₅,h₆⟩ := hroot y hy
  have hlt : 𝒞         ((1+x)/2) < 𝒞         ((1+y)/2) :=
    𝓊                 (by nlinarith [hx.1,sq_nonneg z]) (by linarith)
  have hh := hd ⟨hpz.trans h₁,h₂⟩ ⟨hpz.trans h₄,h₅⟩ hlt
  have hF := pow_lt_pow_left₀ hh (by unfold chordProfile chordWeight; positivity) (by decide : 2 ≠ 0)
  rw [odd_profile_square (𝒳                _) h₂, odd_profile_square (𝒳                _) h₅, h₃,h₆] at hF
  exact hF

lemma central_odd_upper_bound {m : ℕ} (hm : 1 ≤ m) {a x : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hx : x ∈ Icc 0 (μ (2*m+1) a m)) :
    sMin (shifted (2*m+1) x a) ≤ sMin (shifted (2*m) 0 a) := by
  let n := 2*m+1
  let C := chordCap a
  let ζ := outerParameter a
  let ω := chordNode m 1
  have hμ0 : μ n a (m+1) = 0 := by
    change 2*𝒞         a*chordNode (2*m+1) (m+1)=0
    rw [central_odd_node_zero,mul_zero]
  rcases hx.1.eq_or_lt with h | hxl
  · rw [← h,← hμ0,sMin_zero_at_mu a ha.le (by omega) (by omega)]
    exact sMin_nonneg _
  rcases hx.2.eq_or_lt with h | hxu
  · rw [h,sMin_zero_at_mu a ha.le hm (by omega)]
    exact sMin_nonneg _
  obtain ⟨ρ,hρ,hR,hM,_⟩ := central_even_height hm ha ha₁
  obtain ⟨p,hp,hmax,_,hdec⟩ := outerProfile_peak (n := n) (by dsimp [n]; omega) ha ha₁
  have hp₀ := (chordNode_one_nonneg (show 1≤n by dsimp [n]; omega)).trans hp.1.le
  have hμp : 0 < μ n a m := hxl.trans hxu
  obtain ⟨hylo,hyhi,hzp,hzC,he,hs⟩ :=
    gap_on_outer_branch (show 2≤n by dsimp [n]; omega) hm (show m+1≤n by dsimp [n]; omega)
      ha ha₁ hp hmax hμp (fun _ => hμ0.ge) x ⟨hxl.le,by rwa [hμ0],hxu⟩
  let y := gapY n a x
  let z := gapZ n a x
  let u := 2*y^2-1
  let v := 2*z^2-1
  have hy₀ : 0 < y := by rwa [central_odd_node_zero] at hylo
  have hz₀ : 0 ≤ z := hp₀.trans hzp.le
  have hyC : y ≤ C := hyhi.le.trans ((𝒱               _).trans (chordCap_gt_one ha ha₁).le)
  have hu : -1 < u := by dsimp only [u]; nlinarith [sq_pos_of_pos hy₀]
  have hζ : 1 < ζ := by dsimp only [ζ,outerParameter]; nlinarith [chordCap_gt_one ha ha₁]
  have hu' : u < -ω := by
    have h := pow_lt_pow_left₀ hyhi hy₀.le (by decide : 2 ≠ 0)
    have heq : 2*(chordNode n m)^2-1 = -ω := by
      rw [show 2*(chordNode n m)^2-1=𝒦        (2*chordAngle n m) from (𝓍                _).symm]
      change _ = -𝒦        (chordAngle m 1)
      rw [show 2*chordAngle n m = Real.pi-chordAngle m 1 by
        unfold chordAngle
        dsimp only [n]
        push_cast
        field_simp <;> ring, 𝓫              ]
    nlinarith
  have heq : centralSquare m ζ u = centralSquare m ζ v := by
    have h := congrArg (·^2) he
    rw [odd_profile_square hy₀.le hyC,odd_profile_square hz₀ hzC.le] at h
    exact h
  have hpeaked := centralSquare_outer_antitone hm hp₀ hzp.le hzC.le hdec
  have hρ₀ : chordNode m 1 < ρ := (ratio_at_reference m hm).1.1.trans hρ.1
  have hρv : ρ ≤ v := by
    by_contra! hv
    have hvζ : v ≤ ζ := by
      have hh := pow_le_pow_left₀ hz₀ hzC.le 2
      dsimp only [v,ζ,outerParameter]
      linarith
    have hF : centralSquare m ζ ρ < centralSquare m ζ v :=
      hpeaked ⟨le_rfl,hvζ⟩ ⟨hv.le,hρ.2.le⟩ hv
    have hF' := (centralSquare_at_ratio hm ha hρ₀ hR).1
    have hI := centralSquare_inner_bound hζ hu hu' hm
    have hω₀ : 0 ≤ ω := chordNode_one_nonneg hm
    have h₁ : (ζ+ω)/(1+ω) < (1+a)/(2*a) := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
      have hh := outerParameter_eq a ha
      change ζ=(a+a⁻¹)/2 at hh
      have haa : a*a⁻¹=1 := mul_inv_cancel₀ ha.ne'
      nlinarith only [congrArg (2*a*·) hh,haa,mul_pos (sub_pos.mpr ha₁) (show 0<a+ω by positivity)]
    have hρa : ρ ≤ a := by
      rw [← heq,hF'] at hF
      have hb := (hF.trans_le hI).trans h₁
      rw [div_lt_div_iff_of_pos_right (show 0<2*a by positivity)] at hb
      linarith
    have hd := centralSquare_derivative_ratio_pos hm ha ha₁ hρ₀ hρa hR
    have hopen : IsOpen (Ioo v ζ) := isOpen_Ioo
    have hmem : ρ ∈ Ioo v ζ := ⟨hv,hρ.2⟩
    have hanti : AntitoneOn (centralSquare m ζ) (Ioo v ζ) := hpeaked.antitoneOn.mono Ioo_subset_Icc_self
    have hnp := hanti.derivWithin_nonpos (x := ρ)
    rw [derivWithin_of_isOpen hopen hmem] at hnp
    exact (not_lt_of_ge hnp) hd
  have hheight : sMin (shifted n x a)^2 =
      2*a*(ζ-v)*(ζ-u)/(ζ+1) := by
    rw [hs,mul_pow,mul_pow,chordWeight_sq hy₀.le hyC,chordWeight_sq hz₀ hzC.le]
    have hζ₁ : 0 < ζ+1 := by linarith
    rw [eq_div_iff hζ₁.ne']
    obtain ⟨_,_,_,h⟩ := scale_identities ha
    dsimp only [ζ,outerParameter,v,u]
    linear_combination 2*(C^2-y^2)*(C^2-z^2)*h
  apply (pow_le_pow_iff_left₀ (sMin_nonneg _) (sMin_nonneg _) (by decide : 2 ≠ 0)).mp
  rw [hheight,hM]
  apply (div_le_iff₀ (show 0<ζ+1 by linarith)).mpr
  have h₀ : 0 ≤ ζ-v := by
    have hh := pow_le_pow_left₀ hz₀ hzC.le 2
    dsimp only [ζ,outerParameter,v]
    linarith
  have h₁ : 0 ≤ ζ-u := by linarith [hu',chordNode_one_nonneg hm]
  have h₂ := mul_le_mul_of_nonneg (sub_le_sub_left hρv ζ)
    (show ζ-u≤ζ+1 by linarith) h₀ (by linarith : 0 ≤ ζ+1)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0≤2*a by positivity)
  nlinarith

end OMA.X_mo_511211


namespace OMA.X_mo_511211

set_option maxHeartbeats 1000000 in
lemma central_numeric {L b ρ ω d : ℝ}
    (hL : 2 ≤ L) (hb : 1 < b) (hρ : 0 < ρ) (hω : 0 < ω) (hω₁ : ω < 1)
    (hd : 0 < d) (hq : 0 < b^2-2*b*ρ+1)
    (hδ : 1-ω ≤ 5/16) (hδL : (1-ω)*L ≤ 5/8) (hρl : 4/5 ≤ ρ)
    (hder : (ρ^2-1)*d=L*(b-ρ)-1) :
    0 < (ρ+ω)*(b^2+2*b*ω+1+2*(1-ω)*(b^2-2*b*ρ+1)*d) -
      (1+ω)*(1+ρ)^2 := by
  let δ := 1-ω
  let u := b-ρ
  let S := b^2+2*b*ω+1
  let Q := b^2-2*b*ρ+1
  have hδ₀ : 0 < δ := sub_pos.mpr hω₁
  change 0 < (ρ+ω)*(S+2*δ*Q*d) - (1+ω)*(1+ρ)^2
  by_cases hr : 1 ≤ ρ
  · have hu : 1 ≤ L*u := by nlinarith [mul_nonneg (show 0≤ρ^2-1 by nlinarith [sq_nonneg (ρ-1)]) hd.le]
    have huδ : δ < u := by
      refine lt_of_mul_lt_mul_right (a := L) ?_ (by linarith)
      change δ*L ≤ 5/8 at hδL
      nlinarith only [hu,hδL]
    have hS : (1+ρ)^2 < S := by
      have h := mul_pos (show 0<2*ρ by linarith) (sub_pos.mpr huδ)
      have h' := mul_pos (hδ₀.trans huδ) (show 0<u+2*ω by linarith [hδ₀.trans huδ])
      dsimp only [S,u,δ] at *
      nlinarith only [h,h']
    have h₁ := mul_lt_mul_of_pos_left hS (show 0<ρ+ω by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (show 1+ω≤ρ+ω by linarith) (sq_nonneg (1+ρ))
    have h₃ := mul_pos (show 0<ρ+ω by positivity) (show 0<2*δ*Q*d by positivity)
    nlinarith only [h₁,h₂,h₃]
  · have hr' := not_le.mp hr
    let v := 1-ρ
    let D := v*(2-v)
    let B := (2-δ)*(2-v)-4*δ*L
    let J := v*(2-v)*(4-2*δ+u-v) + 2*δ*((u+v)*(1-L*u)-2*L*v)
    have hv : 0 < v := sub_pos.mpr hr'
    have hv₁ : v ≤ 1/5 := by dsimp only [v]; linarith
    have hv₂ : 0 < 2-v := by linarith
    have huv : v < u := by dsimp only [u,v]; linarith
    have hD : 0 < D := mul_pos hv hv₂
    have hd' : d = (1-L*u)/D := by
      apply (eq_div_iff hD.ne').mpr
      dsimp only [D,v,u]
      linear_combination -hder
    have hLu : 0 < 1-L*u := by rw [← (eq_div_iff hD.ne').mp hd']; positivity
    have hB : 0 < B := by
      have h := mul_le_mul_of_nonneg (show 27/16≤2-δ by linarith) (show 9/5≤2-v by linarith)
        (by norm_num : (0:ℝ)≤27/16) (by linarith)
      dsimp only [B]
      change δ*L≤5/8 at hδL
      nlinarith only [h,hδL]
    have hJ : 0 < J := by
      have hBv := mul_pos hv hB
      have d₁ := mul_pos hD (sub_pos.mpr huv)
      have d₂ := mul_pos (show 0<2*δ*(u+v) by linarith [mul_pos (show 0<2*δ by positivity) (show 0<u+v by linarith)]) hLu
      have d₃ : 0 < 4*δ*L*v := by positivity
      dsimp only [B,D,J] at *
      nlinarith only [hBv,d₁,d₂,d₃]
    have hidentity :
        ((ρ+ω)*(S+2*δ*Q*d)-(1+ω)*(1+ρ)^2)*D =
          (v*B)*D + 2*v^2*δ^2*(2*L-1) + (b-1)*(ρ+ω)*J := by
      rw [hd']
      field_simp
      dsimp only [D,v,B,J,S,Q,u,δ]
      ring
    have hpositive : 0 < (v*B)*D + 2*v^2*δ^2*(2*L-1) + (b-1)*(ρ+ω)*J := by
      have h₁ := mul_pos (mul_pos hv hB) hD
      have h₂ : 0 ≤ 2*v^2*δ^2*(2*L-1) := by
        have hp : 0 ≤ 2*L-1 := by linarith
        positivity
      exact add_pos (add_pos_of_pos_of_nonneg h₁ h₂) (mul_pos (mul_pos (sub_pos.mpr hb) (by positivity)) hJ)
    rw [← hidentity] at hpositive
    exact pos_of_mul_pos_left hpositive hD.le


open Set

noncomputable def chebLogSlope (m : ℕ) (t : ℝ) : ℝ :=
  1/(1+t) + ∑ r ∈ chordRoots m, 1/(t-r)

lemma toeU_derivative_over {m : ℕ} {t : ℝ} (ht : chordNode m 1 < t) :
    (𝒹                      ℝ m).derivative.eval t / toeU m t =
      ∑ r ∈ chordRoots m, 1/(t-r) := by
  open Polynomial Polynomial.Chebyshev in
  have hs : (U ℝ m).Splits := by
    rw [splits_iff_card_roots, roots_U_real, natDegree_U_natCast]
    change (chordRoots m).card = m
    unfold chordRoots
    rw [𝓬                         , 𝔂                ]
    exact (𝓱            m).nodup_map_iff_injOn.mp (roots_U_real_nodup m)
  have h := hs.eval_derivative_div_eval_of_ne_zero (toeU_outer_pos m ht).ne'
  rw [𝔈                                ] at h
  simpa only [𝕚                         , chordRoots, toeU] using h

lemma chebLogSlope_pos {m : ℕ} {t : ℝ} (ht : chordNode m 1 < t) (ht' : -1 < t) :
    0 < chebLogSlope m t := by
  unfold chebLogSlope
  exact add_pos_of_pos_of_nonneg (one_div_pos.mpr (by linarith)) (𝔁                
    fun r hr => div_nonneg zero_le_one (sub_nonneg.mpr ((chordRoots_le m r hr).trans ht.le)))

lemma log_factor_bound {m : ℕ} {x y : ℝ}
    (hx : chordNode m 1 < x) (hx' : -1 < x) (hxy : x ≤ y) :
    (y-x) * chebLogSlope m y ≤
      𝒰        ((1+y)*toeU m y) - 𝒰        ((1+x)*toeU m x) := by
  have hden (x r : ℝ) (h : r < x) : 0 < x-r := sub_pos.mpr h
  have ht (t : ℝ) (ht : chordNode m 1 < t) (ht' : -1 < t) :
      𝒰        ((1+t)*toeU m t) =
        𝒰        (1+t) + 𝒰        (2^m) + ∑ r ∈ chordRoots m, 𝒰        (t-r) := by
    have hp (r : ℝ) (hr : r ∈ chordRoots m) : 0 < t-r :=
      sub_pos.mpr ((chordRoots_le m r hr).trans_lt ht)
    rw [𝓓            (by linarith : (1+t) ≠ 0) (toeU_outer_pos m ht).ne',
      toeU_factor,𝓓            (by positivity) (𝓪               hp).ne',𝔑             (fun r hr => (hp r hr).ne')]
    ring
  rw [ht x hx hx',ht y (hx.trans_le hxy) (hx'.trans_le hxy),chebLogSlope,mul_add,𝓆             ]
  have hlog (r : ℝ) (hr : r < x) :
      (y-x)*(1/(y-r)) ≤ 𝒰        (y-r)-𝒰        (x-r) := by
    have hpos := div_pos (sub_pos.mpr hr) (sub_pos.mpr (hr.trans_le hxy))
    have hh := 𝕹                          hpos
    rw [𝕺            (sub_pos.mpr hr).ne' (sub_pos.mpr (hr.trans_le hxy)).ne'] at hh
    have he : (x-r)/(y-r)-1 = -((y-x)*(1/(y-r))) := by
      field_simp [(sub_pos.mpr (hr.trans_le hxy)).ne'] <;> ring
    linarith
  have h₀ := hlog (-1) hx'
  have h₁ := 𝓈                 (f := fun r => (y-x)*(1/(y-r)))
    (g := fun r => 𝒰        (y-r)-𝒰        (x-r))
    (fun r hr => hlog r ((chordRoots_le m r hr).trans_lt hx))
  rw [𝓲                     ] at h₁
  rw [show y-(-1)=1+y by ring,show x-(-1)=1+x by ring] at h₀
  linarith only [h₀,h₁]

lemma cheb_value_tangent {m : ℕ} {x y : ℝ}
    (hx : chordNode m 1 < x) (hx' : -1 < x) (hxy : x ≤ y) :
    ((1+x)*toeU m x)^2 * (1+2*(y-x)*chebLogSlope m y) ≤ ((1+y)*toeU m y)^2 := by
  let f := (1+x)*toeU m x
  let g := (1+y)*toeU m y
  let d := (y-x)*chebLogSlope m y
  have hf : 0 < f := mul_pos (by linarith) (toeU_outer_pos m hx)
  have hg : 0 < g := mul_pos (by linarith) (toeU_outer_pos m (hx.trans_le hxy))
  have hl := log_factor_bound hx hx' hxy
  change d ≤ 𝒰        g - 𝒰        f at hl
  have he := 𝖄                   (2*d)
  have hfge : 𝔖        (2*d) ≤ (g/f)^2 := by
    calc
      _ ≤ 𝔖        (2*(𝒰        g-𝒰        f)) := 𝕾.mpr               (by linarith)
      _ = _ := by rw [two_mul,𝕿           ,𝕽           ,𝔓            hg,𝔓            hf,pow_two]
  have hh := mul_le_mul_of_nonneg_right (he.trans hfge) (sq_nonneg f)
  rw [div_pow,div_mul_cancel₀ _ (pow_ne_zero _ hf.ne')] at hh
  dsimp only [f,g,d] at hh ⊢
  nlinarith only [hh]

lemma chebLogSlope_ratio {m : ℕ} (hm : 1 ≤ m) {ρ b : ℝ}
    (hρ : chordNode (m+1) 1 < ρ) (hρ' : -1 < ρ) (hR : toeU (m+1:ℕ) ρ = b*toeU m ρ) :
    (ρ^2-1)*chebLogSlope m ρ = ((m:ℝ)+1)*(b-ρ)-1 := by
  have hlow := (chordNode_index_lt m).trans hρ
  have hu : 0 < toeU m ρ := toeU_outer_pos m hlow
  have hrec := toeU_add_two ((m:ℤ)-1) ρ
  rw [show (m:ℤ)-1+2=((m+1:ℕ):ℤ) by push_cast; omega,
    show (m:ℤ)-1+1=(m:ℤ) by omega,hR] at hrec
  have hder := toeU_derivative_identity m ρ
  rw [show toeU ((m:ℤ)-1) ρ = (2*ρ-b)*toeU m ρ by linarith] at hder
  rw [chebLogSlope,← toeU_derivative_over hlow]
  have h₁ : 1+ρ ≠ 0 := by linarith
  field_simp
  linear_combination (1+ρ)*hder

end OMA.X_mo_511211


namespace OMA.X_mo_511211

open Matrix OMA.S_mo_511211

lemma hermitian_diag_mulVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.IsHermitian) :
    let U : Matrix (Fin n) (Fin n) ℝ := hB.eigenvectorUnitary
    U.transpose * U = 1 ∧ U * U.transpose = 1 ∧
      ∀ w : Fin n → ℝ, B.mulVec (U.mulVec w) = U.mulVec ((𝒬               hB.eigenvalues).mulVec w) := by
  let U : Matrix (Fin n) (Fin n) ℝ := hB.eigenvectorUnitary
  have hstar : star U = U.transpose := by ext i j; rfl
  have hl : U.transpose*U=1 := hstar ▸ Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hr : U*U.transpose=1 := hstar ▸ Unitary.coe_mul_star_self hB.eigenvectorUnitary
  refine ⟨hl,hr,?_⟩
  have h : B = U * 𝒬               hB.eigenvalues * U.transpose := by
    calc
      _ = Unitary.conjStarAlgAut ℝ _ hB.eigenvectorUnitary (𝒬               (RCLike.ofReal ∘ hB.eigenvalues)) :=
        hB.spectral_theorem
      _ = _ := by
        rw [Unitary.conjStarAlgAut_apply]
        change U * 𝒬               (RCLike.ofReal ∘ hB.eigenvalues) * star U = _
        rw [hstar]
        rfl
  intro w
  change B.mulVec (U.mulVec w) = U.mulVec ((diagonal hB.eigenvalues).mulVec w)
  nth_rewrite 1 [h]
  simp only [𝒲                   , 𝓐               , hl, 𝔹             ]

lemma energyNorm_triangle {n : ℕ} (v w : Fin n → ℝ) :
    √(energy (v+w)) ≤ √(energy v) + √(energy w) := by
  simp only [sqrt_energy_eq_norm, WithLp.toLp_add]
  exact norm_add_le _ _

lemma energyNorm_smul {n : ℕ} (x : ℝ) (v : Fin n → ℝ) :
    √(energy (x • v)) = |x| * √(energy v) := by
  rw [energy_smul, 𝓏             (sq_nonneg x), 𝓚                  ]

lemma signedMatrix_shift {n : ℕ} (a x : ℝ) :
    signedMatrix n x a = signedMatrix n 0 a + x • reversal n := by
  unfold signedMatrix
  have h := shifted_sub n a x 0
  have hh : shifted n x a = shifted n 0 a + x • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [sub_zero] at h
    rw [← h]
    abel
  rw [hh, 𝕕             , smul_mul_assoc, 𝔏             ]

lemma eigenvalue_zero_unique {n : ℕ} (hn : 0 < n) (a x : ℝ) :
    ∀ i j : Fin n, (signedMatrix_isHermitian n x a).eigenvalues i = 0 →
      (signedMatrix_isHermitian n x a).eigenvalues j = 0 → i = j := by
  intro i j hi hj
  let B := signedMatrix n x a
  let h := signedMatrix_isHermitian n x a
  let U : Matrix (Fin n) (Fin n) ℝ := h.eigenvectorUnitary
  obtain ⟨hUL,_,hspec⟩ := hermitian_diag_mulVec B h
  let e (k : Fin n) : Fin n → ℝ := Pi.single k 1
  let w (k : Fin n) := (reversal n).mulVec (U.mulVec (e k))
  have hw (k : Fin n) (hk : h.eigenvalues k = 0) : (shifted n x a).mulVec (w k) = 0 := by
    change (shifted n x a).mulVec ((reversal n).mulVec (U.mulVec (e k))) = 0
    rw [𝒲                   ]
    change B.mulVec (U.mulVec (e k)) = 0
    unfold e
    rw [hspec, 𝓩                            ,hk,zero_mul,Pi.single_zero,𝓻                 ]
  have hw' (k : Fin n) (hk : h.eigenvalues k = 0) :
      w k = (w k ⟨0,hn⟩) • trialVector n a x := by
    ext t
    exact shifted_kernel_multiple hn a x (w k) (hw k hk) t.val t.isLt
  let W := reversal n * U
  have hwW (k : Fin n) : w k = W.mulVec (e k) := 𝒲                    _ _ _
  have hW : U.transpose * reversal n * W = 1 := by
    dsimp only [W]
    rw [𝓐               , ← 𝓐                (reversal n), reversal_mul_reversal, 𝔏             ,hUL]
  have hwi : w i ⟨0,hn⟩ ≠ 0 := by
    intro h0
    have hzero : W.mulVec (e i) = 0 := by
      change W.mulVec (e i) = _
      rw [← 𝒲                   ]
      change w i = _
      rw [hw' i hi,h0,zero_smul]
    have hz := congrArg ((U.transpose * reversal n).mulVec) hzero
    rw [𝓻                 ,𝒲                   ,hW,𝓇                ] at hz
    have hh := congrFun hz i
    simp [e] at hh
  have hwq : (w i ⟨0,hn⟩) • w j = (w j ⟨0,hn⟩) • w i := by
    calc
      _ = (w i ⟨0,hn⟩) • ((w j ⟨0,hn⟩) • trialVector n a x) :=
        congrArg (fun v => (w i ⟨0,hn⟩) • v) (hw' j hj)
      _ = (w j ⟨0,hn⟩) • ((w i ⟨0,hn⟩) • trialVector n a x) := by
        rw [smul_smul,smul_smul,mul_comm]
      _ = _ := congrArg (fun v => (w j ⟨0,hn⟩) • v) (hw' i hi).symm
  have hwfun := congrArg ((U.transpose * reversal n).mulVec) hwq
  have hmul (c : ℝ) (k : Fin n) :
      (U.transpose*reversal n).mulVec (c • w k) = c • e k := by
    rw [hwW,𝓼                 ,𝒲                   ,hW,𝓇                ]
  rw [hmul,hmul] at hwfun
  by_contra! hij
  have ht := congrFun hwfun j
  simp [e,Pi.single_apply,hij] at ht
  exact hwi ht

lemma energy_diag_bound {n : ℕ} {d w : Fin n → ℝ} {c : ℝ}
    (h : ∀ j, w j ≠ 0 → |d j| ≤ c) :
    energy ((𝒬               d).mulVec w) ≤ c^2*energy w := by
  unfold energy
  rw [𝓆             ]
  apply 𝓈                
  intro j hj
  rw [𝓒                     ,mul_pow,← sq_abs (d j)]
  by_cases hw : w j = 0
  · simp [hw]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h j hw) 2) (sq_nonneg _)

lemma energy_diag_lower {n : ℕ} {d w : Fin n → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, w j ≠ 0 → c ≤ |d j|) :
    c^2*energy w ≤ energy ((𝒬               d).mulVec w) := by
  unfold energy
  rw [𝓆             ]
  apply 𝓈                
  intro j hj
  rw [𝓒                     ,mul_pow,← sq_abs (d j)]
  by_cases hw : w j = 0
  · simp [hw]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc (h j hw) 2) (sq_nonneg _)

lemma two_coordinates_orthogonal {n : ℕ} (i j : Fin n) (hij : i ≠ j) (f : Fin n → ℝ) :
    ∃ w : Fin n → ℝ, 0 < energy w ∧ (∀ k, w k ≠ 0 → k=i ∨ k=j) ∧ f ⬝ᵥ w = 0 := by
  by_cases h : f i = 0
  · refine ⟨Pi.single i 1, ?_, ?_, ?_⟩
    · rw [energy_single_one]
      norm_num
    · intro k hk
      left
      by_contra! hki
      simp [Pi.single_apply,hki] at hk
    · simp [dotProduct,Pi.single_apply,h]
  · let w : Fin n → ℝ := Pi.single i (f j) - Pi.single j (f i)
    have hwj : w j = -f i := by simp [w,Pi.single_apply,hij.symm]
    refine ⟨w, ?_, ?_, ?_⟩
    · apply (sq_pos_of_ne_zero (show w j ≠ 0 by rw [hwj]; exact neg_ne_zero.mpr h)).trans_le
      exact 𝓹                    (f := fun k => w k^2) (fun _ _ => sq_nonneg _) (𝓁               j)
    · intro k hk
      by_contra! hn
      simp [w,Pi.single_apply,hn.1,hn.2] at hk
    · simp only [w,dotProduct,Pi.sub_apply,mul_sub,𝓲                     ,Pi.single_apply,
        mul_ite,mul_zero,𝕗                 ,𝓁              ,if_true]
      ring

lemma at_most_one_small_eigenvalue {n : ℕ} (a x τ β : ℝ)
    (hτ : 0 ≤ τ) (hβ : |x|+τ < β)
    (hfloor : ∃ k, ∀ j : Fin n, j ≠ k → β ≤ |(signedMatrix_isHermitian n 0 a).eigenvalues j|) :
    ∀ i j : Fin n, |(signedMatrix_isHermitian n x a).eigenvalues i| ≤ τ →
      |(signedMatrix_isHermitian n x a).eigenvalues j| ≤ τ → i = j := by
  intro i j hi hj
  by_contra! hij
  let B₀ := signedMatrix n 0 a
  let B₁ := signedMatrix n x a
  let H₀ := signedMatrix_isHermitian n 0 a
  let H₁ := signedMatrix_isHermitian n x a
  let U₀ : Matrix (Fin n) (Fin n) ℝ := H₀.eigenvectorUnitary
  let U₁ : Matrix (Fin n) (Fin n) ℝ := H₁.eigenvectorUnitary
  obtain ⟨l₀,r₀,s₀⟩ := hermitian_diag_mulVec B₀ H₀
  obtain ⟨l₁,_,s₁⟩ := hermitian_diag_mulVec B₁ H₁
  obtain ⟨k,hk⟩ := hfloor
  obtain ⟨w,hw,hwS,hwk⟩ := two_coordinates_orthogonal i j hij ((U₀.transpose * U₁) k)
  let v := U₁.mulVec w
  let u := U₀.transpose.mulVec v
  have hu : U₀.mulVec u = v := by
    change U₀.mulVec (U₀.transpose.mulVec v) = v
    rw [𝒲                   ,r₀,𝓇                ]
  have huk : u k = 0 := by
    change (U₀.transpose.mulVec (U₁.mulVec w)) k = _
    rw [𝒲                   ]
    exact hwk
  have hev : energy v = energy w := energy_mulVec_of_transpose_mul U₁ l₁ w
  have heu : energy u = energy v := energy_mulVec_of_transpose_mul U₀.transpose (by simpa using r₀) v
  have hv : 0 < √(energy v) := 𝒷.mpr             (hev.symm ▸ hw)
  have h₁ : √(energy (B₁.mulVec v)) ≤ τ*√(energy v) := by
    change √(energy (B₁.mulVec (U₁.mulVec w))) ≤ _
    rw [s₁,energy_mulVec_of_transpose_mul U₁ l₁,hev,← 𝒽            hτ,← 𝓏             (sq_nonneg τ)]
    apply 𝓋                
    apply energy_diag_bound
    intro l hl
    rcases hwS l hl with rfl | rfl <;> assumption
  have hβ₀ : 0 ≤ β := by linarith [abs_nonneg x]
  have h₀ : β*√(energy v) ≤ √(energy (B₀.mulVec v)) := by
    rw [← heu]
    rw [← hu]
    rw [s₀,energy_mulVec_of_transpose_mul U₀ l₀,← 𝒽            hβ₀,← 𝓏             (sq_nonneg β)]
    apply 𝓋                
    apply energy_diag_lower hβ₀
    intro l hl
    exact hk l (fun h => hl (h ▸ huk))
  have hdiff : B₀.mulVec v = B₁.mulVec v + (-x) • (reversal n).mulVec v := by
    change B₀.mulVec v = (signedMatrix n x a).mulVec v + _
    rw [signedMatrix_shift,𝕔                ,𝓠                 ,neg_smul]
    abel
  have htri := energyNorm_triangle (B₁.mulVec v) ((-x) • (reversal n).mulVec v)
  rw [← hdiff,energyNorm_smul,abs_neg,energy_mulVec_of_transpose_mul (reversal n)
    (by rw [show (reversal n).transpose = reversal n by
      unfold reversal
      rw [𝔮                          ]
      congr 1 <;> (try ext i) <;> rfl,reversal_mul_reversal])] at htri
  have hlt := mul_lt_mul_of_pos_right hβ hv
  nlinarith only [h₀,h₁,htri,hlt]

end OMA.X_mo_511211


namespace OMA.X_mo_511211

open Matrix Set OMA.S_mo_511211

lemma odd_product_pos {m : ℕ} (hm : 1 ≤ m) {a y z : ℝ}
    (ha : 0 < a) (hy : 0 < y) (hyz : y < z) (hz : z < chordCap a)
    (hW : chordProfile (2*m+1) a z < chordProfile (2*m+1) a y) :
    let x := chordScale a*y*z
    let τ := chordScale a*chordWeight a y*chordWeight a z
    0 < signedDet (2*m+1) a x τ * signedDet (2*m+1) a x (-τ) := by
  let L := chordScale a
  let P := chordWeight a y
  let Q := chordWeight a z
  let x := L*y*z
  let τ := L*P*Q
  let p := P*toeU (2*(m:ℤ)+1) y
  let q := Q*toeU (2*(m:ℤ)+1) z
  let c := 2*z^2-1-(2*y^2-1)
  let d (s : ℝ) := ((foldOdd x s).seq a x s m).d
  have h₁ := foldOdd_chord_formula ha hy hyz hz (Or.inl rfl : (1:ℝ)=1 ∨ (1:ℝ) = -1) m
  have h₂ := foldOdd_chord_formula ha hy hyz hz (Or.inr rfl : (-1:ℝ)=1 ∨ (-1:ℝ) = -1) m
  have h₁' : c*d τ = (-L*a^m*(y*Q+z*P))*(q-p) := by
    simpa only [one_mul, c,d,x,τ,p,q,L,P,Q] using h₁
  have h₂' : c*d (-τ) = (-L*a^m*(y*Q-z*P))*(q+p) := by
    simpa only [c,d,x,τ,p,q,L,P,Q,neg_mul,one_mul,← sub_eq_add_neg,sub_neg_eq_add] using h₂
  have ⟨hQ,hPQ⟩ := chord_weight_strict hy.le hyz hz
  have hP : 0 < P := hQ.trans hPQ
  have hYZ : y*Q < z*P := mul_lt_mul hyz hPQ.le hQ (hy.le.trans hyz.le)
  have he₁ : (y*Q)^2-(z*P)^2 < 0 :=
    sub_neg.mpr (pow_lt_pow_left₀ hYZ (mul_nonneg hy.le hQ.le) (by decide))
  have hW' : |q| < |p| := by
    dsimp only [p,q]
    rw [abs_mul,abs_mul,abs_of_pos hP,abs_of_pos hQ]
    unfold chordProfile at hW
    push_cast at hW
    exact hW
  have he₂ : q^2-p^2 < 0 := by
    rw [← sq_abs q, ← sq_abs p]
    exact sub_neg.mpr (pow_lt_pow_left₀ hW' (abs_nonneg q) (by decide))
  have hcalc : c^2*(d τ*d (-τ)) =
      (L*a^m)^2*((y*Q)^2-(z*P)^2)*(q^2-p^2) := by
    have hh := congrArg₂ (·*·) h₁' h₂'
    linear_combination hh
  have hL : 0 < L := (scale_identities ha).1
  have hpos : 0 < d τ*d (-τ) := by
    apply pos_of_mul_pos_right _ (sq_nonneg c)
    rw [hcalc]
    exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity) he₁) he₂
  have hdet (s : ℝ) :
      signedDet (2*m+1) a x s * (reversal (2*m+1)).det = (-1)^m*d s := by
    have h := congrArg FoldData.d (pairMatrix_seq_odd a x s (m-1))
    rw [show m-1+1=m by omega] at h
    change (pairMatrix (2*(m-1)+1) a x s).det = _ at h
    rw [pairMatrix_det,show 2*(m-1)+1+2=2*m+1 by omega] at h
    exact h
  have hEq := congrArg₂ (·*·) (hdet τ) (hdet (-τ))
  have hrev := reversal_det_sq (2*m+1)
  have hpow : ((-1:ℝ)^m)^2 = 1 := by rw [← pow_mul, mul_comm m, pow_mul]; norm_num
  change 0 < signedDet (2*m+1) a x τ * signedDet (2*m+1) a x (-τ)
  have hh : signedDet (2*m+1) a x τ * signedDet (2*m+1) a x (-τ) = d τ*d (-τ) := by
    linear_combination hEq -
      signedDet (2*m+1) a x τ * signedDet (2*m+1) a x (-τ) * hrev + (d τ*d (-τ))*hpow
  rwa [hh]

lemma signedDet_product_sq {n : ℕ} (a x τ : ℝ) :
    signedDet n a x τ * signedDet n a x (-τ) =
      ∏ i : Fin n, ((signedMatrix_isHermitian n x a).eigenvalues i^2-τ^2) := by
  have h := congrArg₂ (·*·) (signedDet_mul_reversal_eq_prod n a x τ)
    (signedDet_mul_reversal_eq_prod n a x (-τ))
  rw [← 𝓰                      ] at h
  have hrev := reversal_det_sq n
  have hfactor : (∏ i : Fin n, (((signedMatrix_isHermitian n x a).eigenvalues i-τ)*
      ((signedMatrix_isHermitian n x a).eigenvalues i-(-τ)))) =
        ∏ i : Fin n, ((signedMatrix_isHermitian n x a).eigenvalues i^2-τ^2) := by
    exact 𝓧                 rfl fun _ _ => by ring
  rw [hfactor] at h
  linear_combination h - (signedDet n a x τ*signedDet n a x (-τ))*hrev

lemma lower_bound_of_positive_product {n : ℕ} (hn : 0 < n) {a x τ : ℝ} (hτ : 0 ≤ τ)
    (hprod : 0 < signedDet n a x τ * signedDet n a x (-τ))
    (huniq : ∀ i j : Fin n, |(signedMatrix_isHermitian n x a).eigenvalues i| ≤ τ →
        |(signedMatrix_isHermitian n x a).eigenvalues j| ≤ τ → i = j) :
    τ < sMin (shifted n x a) := by
  let eigen := (signedMatrix_isHermitian n x a).eigenvalues
  obtain ⟨i,hmin,_⟩ := sMin_hermitian_min_abs hn (signedMatrix n x a) (signedMatrix_isHermitian n x a)
  rw [show sMin (signedMatrix n x a) = sMin (shifted n x a) from sMin_mul_reversal _] at hmin
  rw [hmin]
  by_contra! hh
  have hi : |eigen i| ≤ τ := hh
  have hr : ∀ j : Fin n, j ≠ i → 0 ≤ eigen j^2-τ^2 := by
    intro j hj
    have hlt : τ < |eigen j| := lt_of_not_ge (fun h => hj (huniq j i h hi))
    rw [← sq_abs (eigen j)]
    exact sub_nonneg.mpr (pow_le_pow_left₀ hτ hlt.le 2)
  have hj : eigen i^2-τ^2 ≤ 0 := by
    rw [← sq_abs (eigen i)]
    exact sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg _) hi 2)
  rw [signedDet_product_sq] at hprod
  change 0 < ∏ j : Fin n, (eigen j^2-τ^2) at hprod
  rw [← 𝕤                     _ _ (𝓁               i)] at hprod
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hj
    (𝕛                  fun j hj => hr j (𝕣                      hj)))) hprod

end OMA.X_mo_511211


namespace OMA.X_mo_511211

open Set Matrix OMA.S_mo_511211

noncomputable def oddSpectralFloor (m : ℕ) (a : ℝ) : ℝ :=
  𝒞         (2*a*(outerParameter a-chordNode m 1))

lemma odd_at_zero_root {m : ℕ} (hm : 1 ≤ m) {a s : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hs : signedDet (2*m+1) a 0 s = 0) (hsβ : |s| < oddSpectralFloor m a) : s = 0 := by
  by_contra! hne
  let ζ := outerParameter a
  let t := ζ-s^2/(2*a)
  let z := 𝒞         ((1+t)/2)
  have hζ : 1 < ζ := by dsimp only [ζ,outerParameter]; nlinarith [chordCap_gt_one ha ha₁]
  have hω : chordNode m 1 ≤ 1 := 𝒱               _
  have hbsq : (oddSpectralFloor m a)^2 = 2*a*(ζ-chordNode m 1) :=
    𝒯            (mul_nonneg (by positivity) (sub_nonneg.mpr (hω.trans hζ.le)))
  have hss := pow_lt_pow_left₀ hsβ (abs_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs,hbsq] at hss
  have ht : chordNode m 1 < t := by
    dsimp only [t]
    have := (div_lt_iff₀ (show 0<2*a by positivity)).mpr (by nlinarith only [hss] : s^2 < (ζ-chordNode m 1)*(2*a))
    linarith
  have ht₀ : 0 < t := (chordNode_one_nonneg hm).trans_lt ht
  have htζ : t ≤ ζ := by dsimp only [t]; linarith [div_nonneg (sq_nonneg s) (show 0≤2*a by positivity)]
  have hz := 𝒳                ((1+t)/2)
  have hzsq : z^2 = (1+t)/2 := 𝒯            (by positivity)
  have hC := chordCap_gt_one ha ha₁
  have hzC : z ≤ chordCap a := by
    apply (pow_le_pow_iff_left₀ hz (zero_lt_one.trans hC).le (by decide : 2 ≠ 0)).mp
    rw [hzsq]
    change t ≤ 2*chordCap a^2-1 at htζ
    linarith
  have hu : 2*z^2-1=t := by rw [hzsq]; ring
  have hsgeom : s^2 = chordScale a^2 * (chordCap a^2-(0:ℝ)^2)*(chordCap a^2-z^2) := by
    have h := (scale_identities ha).2.2.2
    have ht' : 2*a*(ζ-t)=s^2 := by
      dsimp only [t]
      field_simp
      ring
    rw [hzsq]
    dsimp only [ζ,outerParameter] at ht'
    linear_combination -ht' - (chordCap a^2-(1+t)/2)*h
  have ⟨hCeq,hBeq⟩ := foldConstants_chord (a := a) (x := 0) (y := 0) (z := z) ha
    (by ring) hsgeom
  rw [hu,show 2*(0:ℝ)^2-1 = -1 by norm_num] at hCeq hBeq
  have hf := foldOdd_divided_difference a 0 s t (-1) ha.ne' hCeq hBeq m
  have hfold : ((foldOdd 0 s).seq a 0 s m).d = 0 := by
    have hs' := (signedDet_pair_eq_zero (2*(m-1)+1) a 0 s).mp
      (by rwa [show 2*(m-1)+1+2=2*m+1 by omega])
    rw [pairMatrix_seq_odd,show m-1+1=m by omega] at hs'
    change (-1:ℝ)^m*((foldOdd 0 s).seq a 0 s m).d = 0 at hs'
    exact (mul_eq_zero.mp hs').resolve_left (pow_ne_zero _ (by norm_num))
  have hcoef : ((0:ℝ)*(1+a^2)+2*a*s)/(2*a)=s := by field_simp <;> ring
  change (t-(-1))*((foldOdd 0 s).seq a 0 s m).d =
    a^m*((((0:ℝ)-s)*t-((0:ℝ)*(1+a^2)+2*a*s)/(2*a))*toeU m t -
      (((0:ℝ)-s)*(-1)-((0:ℝ)*(1+a^2)+2*a*s)/(2*a))*toeU m (-1)) at hf
  rw [hfold,hcoef] at hf
  have hprod : a^m*(-s*(t+1))*toeU m t = 0 := by linear_combination -hf
  have htpos := toeU_outer_pos m ht
  exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha.ne') (mul_ne_zero (neg_ne_zero.mpr hne)
    (by linarith))) htpos.ne') hprod

lemma odd_spectral_floor {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) :
    ∃ k, ∀ j : Fin (2*m+1), j ≠ k → oddSpectralFloor m a ≤
      |(signedMatrix_isHermitian (2*m+1) 0 a).eigenvalues j| := by
  have hz : sMin (shifted (2*m+1) 0 a) = 0 := by
    have h : μ (2*m+1) a (m+1)=0 := by
      change 2*𝒞         a*chordNode (2*m+1) (m+1)=0
      rw [central_odd_node_zero,mul_zero]
    have hz := sMin_zero_at_mu (n := 2*m+1) (k := m+1) a ha.le (by omega) (by omega)
    rwa [h] at hz
  obtain ⟨k,hk,_⟩ := sMin_hermitian_min_abs (by omega : 0 < 2*m+1)
    (signedMatrix (2*m+1) 0 a) (signedMatrix_isHermitian (2*m+1) 0 a)
  rw [show sMin (signedMatrix (2*m+1) 0 a) = sMin (shifted (2*m+1) 0 a) from sMin_mul_reversal _,
    hz,eq_comm,abs_eq_zero] at hk
  refine ⟨k,?_⟩
  intro j hj
  by_contra! ht
  let s := (signedMatrix_isHermitian (2*m+1) 0 a).eigenvalues j
  have hs : signedDet (2*m+1) a 0 s = 0 :=
    (signedDet_eq_zero_iff _ _ _ _).mpr ⟨j,rfl⟩
  exact hj (eigenvalue_zero_unique (by omega : 0 < 2*m+1) a 0 j k
    (odd_at_zero_root hm ha ha₁ hs ht) hk)

end OMA.X_mo_511211


namespace OMA.X_mo_511211

open Set OMA.S_mo_511211

noncomputable def probeAngle (m : ℕ) : ℝ := Real.pi/(2*(m+1))

lemma probeAngle_pos (m : ℕ) : 0 < probeAngle m := by unfold probeAngle; positivity

lemma probeAngle_le_half (m : ℕ) : probeAngle m ≤ Real.pi/2 := by
  unfold probeAngle
  exact div_le_div_of_nonneg_left 𝒜.le           (by norm_num) (by linarith [show 0≤(m:ℝ) by positivity])

lemma probeAngle_twice (m : ℕ) : chordAngle m 1 = 2*probeAngle m := by
  unfold chordAngle probeAngle
  simp only [𝒾           ,one_mul]
  field_simp <;> ring

lemma cos_small_bound {t : ℝ} (ht : 0 < t) (htπ : t ≤ Real.pi) :
    1-𝒦        t < t^2/2 := by
  have hsin := 𝓺           (show 0 < t/2 by linarith)
  have hs₀ : 0 ≤ 𝒢        (t/2) := 𝓃                                  (by linarith)
    (by linarith [𝒜          ])
  have hcos : 1-𝒦        t = 2*𝒢        (t/2)^2 := by
    have h := 𝓍                (t/2)
    rw [show 2*(t/2)=t by ring] at h
    nlinarith only [h,𝒶                      (t/2)]
  rw [hcos]
  have h := pow_lt_pow_left₀ hsin hs₀ (by decide : 2 ≠ 0)
  nlinarith only [h]

lemma pi_sq_lt_ten : Real.pi^2 < 10 := by
  have h : Real.pi < 79/25 := by linarith [𝕶             ]
  nlinarith [pow_lt_pow_left₀ h 𝒜.le           (by decide : 2 ≠ 0)]

lemma toeU_outer_mono {m : ℕ} {x y : ℝ} (hx : chordNode m 1 < x) (hxy : x ≤ y) :
    toeU m x ≤ toeU m y := by
  rw [toeU_factor,toeU_factor]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply 𝕟                  
  · exact fun r hr => sub_nonneg.mpr ((chordRoots_le m r hr).trans hx.le)
  · exact fun _ _ => sub_le_sub_right hxy _

lemma probe_angle_compare {m : ℕ} (hm : 1 ≤ m) :
    𝒢        (probeAngle m/2)+𝒢        (referencePhase (m+1)/2) < 𝒢        (probeAngle m) := by
  let θ := probeAngle m/2
  let φ := referencePhase (m+1)/2
  let L : ℝ := (m:ℝ)+1
  have hL : 2 ≤ L := by dsimp only [L]; exact_mod_cast (show (2:ℕ) ≤ m + 1 by omega)
  have hθ : θ = Real.pi/(4*L) := by dsimp only [θ,probeAngle,L]; field_simp <;> norm_num
  have hφ : φ = Real.pi/(2*(2*L+1)) := by dsimp only [φ,referencePhase,L]; push_cast; field_simp <;> ring
  have hθ₀ : 0 < θ := by rw [hθ]; positivity
  have hφ₀ : 0 < φ := by rw [hφ]; positivity
  have hφθ : φ < θ := by
    rw [hφ,hθ]
    exact div_lt_div_of_pos_left 𝒜           (by positivity) (by linarith)
  have hθ₁ : θ ≤ Real.pi/8 := by
    rw [hθ]
    apply div_le_div_of_nonneg_left 𝒜.le           (by norm_num)
    linarith
  have htsq : θ^2 < 5/32 := by nlinarith only [pow_le_pow_left₀ hθ₀.le hθ₁ 2,pi_sq_lt_ten]
  have hC := cos_small_bound hθ₀ (by linarith [𝒜          ])
  have htprod : θ*(Real.pi+2*θ) < 25/16 := by
    have hh := mul_le_mul_of_nonneg hθ₁ (show Real.pi+2*θ≤Real.pi+2*(Real.pi/8) by linarith)
      hθ₀.le (by linarith [𝒜          ])
    nlinarith only [hh,pi_sq_lt_ten]
  have hsmall : θ*(Real.pi+2*θ) < 2*𝒦        θ := by linarith
  have hident : θ*(Real.pi+2*θ)=2*θ^2*(2*L+1) := by rw [hθ]; field_simp; ring
  have hstrong : θ^2*(2*L+1)<𝒦        θ := by linarith
  have hφdiff : θ-φ=θ/(2*L+1) := by rw [hθ,hφ]; field_simp; ring
  have hlt : θ^3 < (θ-φ)*𝒦        θ := by
    rw [hφdiff,div_mul_eq_mul_div]
    apply (lt_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_lt_mul_of_pos_left hstrong hθ₀]
  have hder := strictConcaveOn_sin_Icc.concaveOn.le_slope_of_hasDerivAt
    ⟨hφ₀.le,by linarith [𝒜          ]⟩ ⟨hθ₀.le,by linarith [𝒜          ]⟩ hφθ (𝓎                   θ)
  rw [slope_def_field] at hder
  have hder' := (le_div_iff₀ (sub_pos.mpr hφθ)).mp hder
  have hsin : 0 < 𝒢        θ := 𝒩                            hθ₀ (by linarith [𝒜          ])
  have hcost : 0 ≤ 1-𝒦        θ := sub_nonneg.mpr (𝒱               _)
  have hdouble : 2*𝒢        θ - 𝒢        (2*θ) < θ^3 := by
    rw [𝔎               ]
    have h₀ := mul_lt_mul_of_pos_left hC (show 0<2*𝒢        θ by positivity)
    have h₁ := mul_lt_mul_of_pos_right (𝓺           hθ₀) (sq_pos_of_pos hθ₀)
    nlinarith only [h₀,h₁]
  change 𝒢        θ+𝒢        φ < 𝒢        (probeAngle m)
  rw [show probeAngle m=2*θ by dsimp only [θ]; ring]
  linarith only [hdouble,hlt,hder']

set_option maxHeartbeats 1000000 in
lemma probe_profile_ratio {m : ℕ} (hm : 1 ≤ m) {a ρ : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hρ : ρ ∈ Ioo (𝒦        (referencePhase (m+1))) (outerParameter a))
    (hr : toeURatio m ρ = a) :
    let ω := 𝒦        (probeAngle m)
    let ζ := outerParameter a
    let ξ := ρ-(1-ω)*(ζ-ρ)/(ζ+ω)
    chordNode m 1 < ξ ∧ ξ < ρ ∧
      centralSquare m ζ ξ < centralSquare m ζ (-ω) := by
  let L : ℝ := (m:ℝ)+1
  let ζ := outerParameter a
  let ω := 𝒦        (probeAngle m)
  let b := a⁻¹
  let Q := b^2-2*b*ρ+1
  let S := b^2+2*b*ω+1
  let δ := 1-ω
  let ξ := ρ-δ*(ζ-ρ)/(ζ+ω)
  let d := chebLogSlope m ρ
  let f := (1+ξ)*toeU m ξ
  let U := toeU m ρ
  have hL : 2 ≤ L := by dsimp only [L]; exact_mod_cast (show (2:ℕ) ≤ m + 1 by omega)
  have hζ : 1 < ζ := by dsimp only [ζ,outerParameter]; nlinarith only [chordCap_gt_one ha ha₁,sq_nonneg (chordCap a-1)]
  have haω : probeAngle m < Real.pi/2 := by
    unfold probeAngle
    exact div_lt_div_of_pos_left 𝒜           (by norm_num) (by linarith : 2<2*((m:ℝ)+1))
  have hω : 0 < ω := 𝓵                       ⟨by linarith [𝒜          ,probeAngle_pos m],haω⟩
  have hω₁ : ω < 1 := by
    simpa [ω] using 𝒥                     ⟨le_rfl,𝒜.le          ⟩
      ⟨(probeAngle_pos m).le, haω.le.trans (by linarith [𝒜          ])⟩ (probeAngle_pos m)
  have hrω : ω < ρ := by
    apply lt_trans _ hρ.1
    have hh : referencePhase (m+1) < probeAngle m := by
      unfold referencePhase probeAngle
      push_cast
      exact div_lt_div_of_pos_left 𝒜           (by positivity) (by linarith)
    exact 𝒥                     ⟨(referencePhase_pos _).le, (referencePhase_lt_pi (by omega)).le⟩
      ⟨(probeAngle_pos m).le,haω.le.trans (by linarith [𝒜          ])⟩ hh
  have hρ₀ : 0 < ρ := hω.trans hrω
  have hδ : 0 < δ := sub_pos.mpr hω₁
  have hζω : 0 < ζ+ω := by linarith
  have hζρ : 0 < ζ-ρ := sub_pos.mpr hρ.2
  have hξρ : ξ < ρ := by have := div_pos (mul_pos hδ hζρ) hζω; dsimp only [ξ]; linarith
  have hξ : chordNode m 1 < ξ := by
    have hdiv : δ*(ζ-ρ)/(ζ+ω) < δ := by
      apply (div_lt_iff₀ hζω).mpr
      nlinarith only [mul_pos hδ (show 0<ρ+ω by positivity)]
    have hh : 2*ω-1 < ξ := by dsimp only [ξ,δ] at *; linarith
    have hcos : chordNode m 1 = 2*ω^2-1 := by
      change 𝒦        (chordAngle m 1) = _
      rw [probeAngle_twice,𝓍               ]
    rw [hcos]
    have hi := mul_pos hω (sub_pos.mpr hω₁)
    nlinarith only [hh,hi]
  have hρroot := (ratio_at_reference (m+1) (by omega)).1.1.trans hρ.1
  have hρroot' := (chordNode_index_lt m).trans hρroot
  have hξ₀ := (chordNode_one_nonneg hm).trans_lt hξ
  have hd := chebLogSlope_pos hρroot' (by linarith)
  have hb : 1 < b := (one_lt_inv₀ ha).mpr ha₁
  have hU := toeU_outer_pos m hρroot'
  have hU' := toeU_outer_pos (m+1) hρroot
  have hR : toeU (m+1:ℕ) ρ = b*U := by
    unfold toeURatio at hr
    have hh := (div_eq_iff hU'.ne').mp hr
    dsimp only [b,U]
    rw [hh]
    field_simp <;> ring
  have hbζ : 2*b*ζ=b^2+1 := by
    change 2*b*outerParameter a = (a⁻¹)^2+1
    rw [outerParameter_eq a ha]
    dsimp only [b]
    field_simp <;> ring
  have hQeq : Q=2*b*(ζ-ρ) := by dsimp only [Q]; linear_combination -hbζ
  have hSeq : S=2*b*(ζ+ω) := by dsimp only [S]; linear_combination -hbζ
  have hQ : 0 < Q := by rw [hQeq]; positivity
  have hS : 0 < S := by rw [hSeq]; positivity
  have hUQ : U^2*Q=1 := by
    have hh := toeU_invariant m ρ
    rw [hR] at hh
    change (b*U)^2+U^2-2*ρ*(b*U)*U=1 at hh
    dsimp only [Q]
    linear_combination hh
  have hδest : δ < 5/(4*L^2) := by
    have h := cos_small_bound (probeAngle_pos m) (haω.le.trans (by linarith [𝒜          ]))
    change δ < (probeAngle m)^2/2 at h
    apply h.trans
    rw [show probeAngle m = Real.pi/(2*L) by rfl]
    rw [div_pow,div_div]
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_pos (show 0<L^2 by positivity) (sub_pos.mpr pi_sq_lt_ten)]
  have hδ₀ : δ ≤ 5/16 := by
    apply hδest.le.trans
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    nlinarith only [sq_nonneg (L-2),hL]
  have hδL : δ*L ≤ 5/8 := by
    have hh := (lt_div_iff₀ (show 0<4*L^2 by positivity)).mp hδest
    apply le_of_lt
    apply lt_of_mul_lt_mul_right (a := 4*L) _ (by positivity)
    nlinarith only [hh,hL]
  have hρlow : 4/5 ≤ ρ := by
    have h := cos_small_bound (referencePhase_pos (m+1)) (referencePhase_lt_pi (by omega)).le
    have h1 : referencePhase (m+1) ≤ Real.pi/5 := by
      unfold referencePhase
      push_cast
      apply div_le_div_of_nonneg_left 𝒜.le           (by norm_num)
      linarith
    have h₂ := pow_le_pow_left₀ (referencePhase_pos (m+1)).le h1 2
    nlinarith only [h,h₂,pi_sq_lt_ten,hρ.1]
  have hnum := central_numeric hL hb hρ₀ hω hω₁ hd hQ hδ₀ hδL
    (hρl := hρlow) (chebLogSlope_ratio hm hρroot (by linarith) hR)
  change 0 < (ρ+ω)*(S+2*δ*Q*d)-(1+ω)*(1+ρ)^2 at hnum
  have hΔ : ρ-ξ=δ*Q/S := by
    dsimp only [ξ]
    rw [hQeq,hSeq]
    field_simp <;> ring
  have htv := cheb_value_tangent hξ (by linarith) hξρ.le
  change f^2*(1+2*(ρ-ξ)*d) ≤ ((1+ρ)*U)^2 at htv
  have hcross : f^2*Q*(S+2*δ*Q*d) ≤ S*(1+ρ)^2 := by
    have h := mul_le_mul_of_nonneg_right htv (show 0≤Q*S by positivity)
    have hfactor : (1+2*(ρ-ξ)*d)*S=S+2*δ*Q*d := by rw [hΔ]; field_simp <;> ring
    nlinarith only [h,congrArg (f^2*Q*·) hfactor,congrArg (S*(1+ρ)^2*·) hUQ]
  have hcross' : (1+ω)*f^2*Q < (ρ+ω)*S := by
    have hpos : 0 < S+2*δ*Q*d := by positivity
    apply lt_of_mul_lt_mul_right (a := S+2*δ*Q*d) _ hpos.le
    have h₁ := mul_le_mul_of_nonneg_left hcross (show 0≤1+ω by positivity)
    have h₂ := mul_pos (show 0<S by exact hS) hnum
    nlinarith only [h₁,h₂]
  have hξforms : (ζ-ξ)*(ρ+ω)=(ζ-ρ)*(1+ξ) := by
    dsimp only [ξ,δ]
    field_simp <;> ring
  have hSq : centralSquare m ζ ξ = (ζ-ρ)*f^2/(ρ+ω) := by
    unfold centralSquare
    have hh : ρ+ω ≠ 0 := by positivity
    field_simp [hh]
    dsimp only [f]
    linear_combination (1+ξ)*toeU m ξ^2*hξforms
  have hSq' : centralSquare m ζ (-ω)=(ζ+ω)/(1+ω) := by
    let t := Real.pi-probeAngle m
    have ht : 𝒦        t = -ω := 𝓫               _
    have huv := 𝒴                               (n := (m:ℤ)) (θ := t)
    change toeU m (𝒦        t)*𝒢        t = _ at huv
    rw [ht] at huv
    have hphase : ((m:ℝ)+1)*t = (m:ℝ)*Real.pi+Real.pi/2 := by
      dsimp only [t,probeAngle]
      field_simp <;> ring
    push_cast at huv
    rw [hphase,add_comm,𝓅                      ,𝕲                  ,mul_one] at huv
    have hpow := congrArg (·^2) huv
    rw [mul_pow,← pow_mul, mul_comm m, pow_mul] at hpow
    norm_num at hpow
    have hsin := 𝒶                      t
    rw [ht,neg_sq] at hsin
    unfold centralSquare
    apply (eq_div_iff (show (1+ω) ≠ 0 by positivity)).mpr
    linear_combination (ζ+ω)*hpow - (ζ+ω)*toeU m (-ω)^2*hsin
  refine ⟨hξ,hξρ,?_⟩
  rw [hSq,hSq']
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  rw [hQeq,hSeq] at hcross'
  apply lt_of_mul_lt_mul_left (a := 2*b) _ (by positivity)
  nlinarith only [hcross']


lemma probe_sin_half_identity (t : ℝ) : 1-𝒦        t=2*𝒢        (t/2)^2 := by
  have h := 𝓍                (t/2)
  rw [show 2*(t/2)=t by ring] at h
  nlinarith only [h,𝒶                      (t/2)]

lemma central_odd_upper_node_sin (m : ℕ) :
    chordNode (2*m+1) m = 𝒢        (probeAngle m) := by
  rw [← 𝓶                      ]
  unfold chordNode probeAngle
  congr 1
  push_cast
  field_simp <;> ring

set_option maxHeartbeats 1500000 in
lemma central_even_below_odd {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) :
    sMin (shifted (2*(m+1)) 0 a) ≤ η (2*m+1) a := by
  let n := 2*m+1
  let M := m+1
  let C := chordCap a
  let L := chordScale a
  let ζ := outerParameter a
  let t := probeAngle m
  let ω := 𝒦        t
  let τ := sMin (shifted (2*M) 0 a)
  obtain ⟨ρ,hρ,hR,hτsq,_⟩ := central_even_height (m := M) (by dsimp [M]; omega) ha ha₁
  let ξ := ρ-(1-ω)*(ζ-ρ)/(ζ+ω)
  let y := 𝒞         ((1-ω)/2)
  let z := 𝒞         ((1+ξ)/2)
  let x := L*y*z
  change toeURatio m ρ = a at hR
  have ⟨hξ,hξρ,hprof⟩ := probe_profile_ratio hm ha ha₁ hρ hR
  have hξ₀ : 0 < ξ := (chordNode_one_nonneg hm).trans_lt hξ
  have hζ : 1 < ζ := by dsimp only [ζ,outerParameter]; nlinarith only [chordCap_gt_one ha ha₁,sq_nonneg (chordCap a-1)]
  have ht0 := probeAngle_pos m
  have hth := probeAngle_le_half m
  have hω : 0 ≤ ω := 𝒿                          ⟨by linarith [𝒜          ],hth⟩
  have hω' : ω < 1 := by
    simpa [ω] using 𝒥                     ⟨le_rfl,𝒜.le          ⟩
      ⟨ht0.le,hth.trans (by linarith [𝒜          ])⟩ ht0
  have hδ : 0 < 1-ω := sub_pos.mpr hω'
  have hζω : 0 < ζ+ω := by linarith
  have hC : 0 < C := zero_lt_one.trans (chordCap_gt_one ha ha₁)
  have hy : 0 < y := 𝒷.mpr             (by positivity)
  have hz : 0 < z := 𝒷.mpr             (by positivity)
  have hysq : y^2 = (1-ω)/2 := 𝒯            (by positivity)
  have hzsq : z^2 = (1+ξ)/2 := 𝒯            (by positivity)
  have hyz : y < z := by
    apply (pow_lt_pow_iff_left₀ hy.le hz.le (by decide : 2 ≠ 0)).mp
    rw [hysq,hzsq]
    linarith
  have hzC : z < C := by
    apply (pow_lt_pow_iff_left₀ hz.le hC.le (by decide : 2 ≠ 0)).mp
    rw [hzsq]
    have h := hξρ.trans hρ.2
    change ξ < 2*C^2-1 at h
    linarith
  have hL := (scale_identities ha).1
  have hx : 0 < x := mul_pos (mul_pos hL hy) hz
  have hτ : 0 ≤ τ := sMin_nonneg _
  have hξ_a : (1+ξ)*(ζ+ω)=(ρ+ω)*(ζ+1) := by
    dsimp only [ξ]
    field_simp <;> ring
  have hξ_b : (ζ-ξ)*(ζ+ω)=(ζ-ρ)*(ζ+1) := by
    dsimp only [ξ]
    field_simp <;> ring
  have hx_sq : x^2=2*a*(1-ω)*(ρ+ω)/(ζ+ω) := by
    dsimp only [x]
    rw [mul_pow,mul_pow,hysq,hzsq]
    apply (eq_div_iff hζω.ne').mpr
    obtain ⟨_,_,_,h⟩ := scale_identities ha
    change L^2*C^2=4*a at h
    change (1+ξ)*(ζ+ω)=(ρ+ω)*(2*C^2-1+1) at hξ_a
    linear_combination (L^2*(1-ω)/4)*hξ_a + ((1-ω)*(ρ+ω)/2)*h
  have hτch : τ = L*chordWeight a y*chordWeight a z := by
    apply (pow_left_inj₀ hτ (by unfold chordWeight; positivity) (by decide : 2 ≠ 0)).mp
    rw [hτsq,mul_pow,mul_pow,chordWeight_sq hy.le (hyz.le.trans hzC.le),chordWeight_sq hz.le hzC.le,
      hysq,hzsq]
    change 2*a*(ζ-ρ) = L^2*(C^2-(1-ω)/2)*(C^2-(1+ξ)/2)
    have hCeq : ζ+1=2*C^2 := by dsimp only [ζ,outerParameter,C]; ring
    have hsl := (scale_identities ha).2.2.2
    change L^2*C^2=4*a at hsl
    have he : C^2-(1-ω)/2=(ζ+ω)/2 := by linarith only [hCeq]
    have hz' : C^2-(1+ξ)/2=(ζ-ξ)/2 := by linarith only [hCeq]
    rw [he,hz']
    linear_combination -(L^2/4)*hξ_b - (ζ-ρ)*((L^2/4)*hCeq + hsl/2)
  have hW : chordProfile n a z < chordProfile n a y := by
    apply (pow_lt_pow_iff_left₀ (by unfold chordProfile chordWeight; positivity)
      (by unfold chordProfile chordWeight; positivity) (by decide : 2 ≠ 0)).mp
    rw [odd_profile_square hz.le hzC.le,odd_profile_square hy.le (hyz.le.trans hzC.le),
      show 2*z^2-1=ξ by rw [hzsq]; ring,show 2*y^2-1=-ω by rw [hysq]; ring]
    exact hprof
  have hxd : x < 2*𝒞         a*𝒢        (t/2) := by
    have hh : (ρ+ω)/(ζ+ω) < 1 := (div_lt_one hζω).mpr (by linarith [hρ.2])
    have hp : 0 < 2*a*(1-ω) := by positivity
    have hS : x^2 < 2*a*(1-ω) := by rw [hx_sq,mul_div_assoc]; simpa using mul_lt_mul_of_pos_left hh hp
    have hS' : x^2 < (2*𝒞         a*𝒢        (t/2))^2 := by
      rw [show (2*𝒞         a*𝒢        (t/2))^2 = 4*a*𝒢        (t/2)^2 by
        simp only [mul_pow,𝒯            ha.le] <;> ring]
      have hi := probe_sin_half_identity t
      change 1-ω=2*𝒢        (t/2)^2 at hi
      linarith only [hS,congrArg (2*a*·) hi]
    have hs : 0 ≤ 𝒢        (t/2) := 𝓃                                  (by linarith)
      (by linarith [𝒜          ])
    exact (pow_lt_pow_iff_left₀ hx.le (by positivity) (by decide : 2 ≠ 0)).mp hS'
  have hτd : τ ≤ 2*𝒞         a*𝒢        (referencePhase M/2) := by
    let q := 𝒦        (referencePhase M)
    let φ := referencePhase M/2
    obtain ⟨hq,huq⟩ := ratio_at_reference M (by dsimp [M]; omega)
    have hqm : chordNode m 1 < q := (chordNode_index_lt m).trans hq.1
    have hUq := toeU_outer_pos m hqm
    have hUρ := toeU_outer_pos m (hqm.trans hρ.1)
    have hQ := toeU_outer_mono hqm hρ.1.le
    have hinv := toeU_invariant m q
    have e : toeU M q = toeU m q := by
      change toeU M q = _
      rw [← show M-1=m by dsimp [M]]
      exact huq
    change toeU M q^2+toeU m q^2-2*q*toeU M q*toeU m q = 1 at hinv
    rw [e] at hinv
    have hτinv := (centralSquare_at_ratio (m := M) (by dsimp [M]; omega) ha
      (hq.1.trans hρ.1) (show toeURatio (M-1) ρ=a by rwa [show M-1=m by dsimp [M]])).2
    rw [← hτsq, ← mul_pow] at hτinv
    have hUplus : 0 < toeU M ρ := toeU_outer_pos M (hq.1.trans hρ.1)
    have hτplus : τ*toeU M ρ = 1 := by
      apply (pow_left_inj₀ (mul_nonneg hτ hUplus.le) (by norm_num : (0:ℝ)≤1) (by decide : 2 ≠ 0)).mp
      simpa using hτinv.symm
    have hτU : τ*toeU m ρ=a := by
      unfold toeURatio at hR
      have hR' := (div_eq_iff hUplus.ne').mp hR
      nlinarith only [congrArg (τ*·) hR',congrArg (a*·) hτplus]
    have hinv' : (2*𝒢        φ*toeU m q)^2 = 1 := by
      have hh := probe_sin_half_identity (referencePhase M)
      change 1-q=2*𝒢        φ^2 at hh
      linear_combination hinv - 2*toeU m q^2*hh
    have hφ₀ : 0 < φ := by dsimp only [φ]; linarith [referencePhase_pos M]
    have hφ₁ : φ < Real.pi := by dsimp only [φ]; linarith [referencePhase_lt_pi (m := M) (by dsimp [M]; omega)]
    have hsin := 𝒩                            hφ₀ hφ₁
    have hinveq : 2*𝒢        φ*toeU m q=1 :=
      (pow_left_inj₀ (by positivity) (by norm_num : (0:ℝ)≤1) (by decide : 2 ≠ 0)).mp (by simpa using hinv')
    have hτa : τ ≤ 2*a*𝒢        φ := by
      apply le_of_mul_le_mul_right (a := toeU m q) _ hUq
      exact ((mul_le_mul_of_nonneg_left hQ hτ).trans_eq hτU).trans_eq (by
        linear_combination -a*hinveq)
    apply hτa.trans
    have ha' : a ≤ 𝒞         a := by
      apply (pow_le_pow_iff_left₀ ha.le (𝒳                _) (by decide : 2 ≠ 0)).mp
      rw [𝒯            ha.le]
      nlinarith only [mul_nonneg ha.le (sub_nonneg.mpr ha₁.le)]
    exact mul_le_mul_of_nonneg_right (by linarith) hsin.le
  have hμ : μ n a m = 2*𝒞         a*𝒢        t := by
    change 2*𝒞         a*chordNode (2*m+1) m = _
    rw [central_odd_upper_node_sin]
  have hsum : x+τ < μ n a m := by
    rw [hμ]
    have h := mul_lt_mul_of_pos_left (probe_angle_compare hm) (show 0 < 2*𝒞         a by positivity)
    nlinarith only [h,hxd,hτd]
  have hβ : μ n a m ≤ oddSpectralFloor m a := by
    rw [hμ]
    apply (pow_le_pow_iff_left₀ (mul_nonneg (by positivity) (𝓃                                 
      ht0.le (hth.trans (by linarith [𝒜          ])))) (𝒳                _) (by decide : 2 ≠ 0)).mp
    have hcomp : 0 ≤ 2*a*(outerParameter a-chordNode m 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr ((𝒱               (chordAngle m 1)).trans hζ.le))
    rw [𝒯            hcomp]
    rw [mul_pow,mul_pow,𝒯            ha.le,outerParameter_eq a ha]
    have hcos : chordNode m 1 = 1-2*𝒢        t^2 := by
      have ht' : chordAngle m 1=2*t := probeAngle_twice m
      change 𝒦        (chordAngle m 1)=_
      rw [ht',𝓍               ]
      nlinarith only [𝒶                      t]
    rw [hcos]
    have h := mul_inv_cancel₀ ha.ne'
    nlinarith only [h,sq_nonneg (1-a)]
  have huniq := at_most_one_small_eigenvalue a x τ (oddSpectralFloor m a) (n := n) hτ
    (by rw [abs_of_pos hx]; exact hsum.trans_le hβ) (odd_spectral_floor hm ha ha₁)
  have hprod := odd_product_pos hm ha hy hyz hzC hW
  change 0 < signedDet n a x (L*chordWeight a y*chordWeight a z) *
    signedDet n a x (-(L*chordWeight a y*chordWeight a z)) at hprod
  rw [← hτch] at hprod
  have hmin := lower_bound_of_positive_product (show 0<n by dsimp [n]; omega) hτ hprod huniq
  apply hmin.le.trans (sMin_le_η_of_interval (show 2≤n by dsimp [n]; omega) ha.le _)
  have hμ0 : μ n a (m+1)=0 := by
    change 2*𝒞         a*chordNode (2*m+1) (m+1)=0
    rw [central_odd_node_zero,mul_zero]
  exact ⟨(eigenvalue_antitone a n (m+1) n (by omega) (by dsimp [n]; omega)).trans
    (hμ0.symm ▸ hx.le), (show x≤μ n a m by linarith).trans (eigenvalue_antitone a n 1 m hm (by dsimp [n]; omega))⟩

end OMA.X_mo_511211


namespace OMA.X_mo_511211

open Matrix Set OMA.S_mo_511211

lemma sMin_neg_matrix {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : sMin (-B) = sMin B := by
  unfold sMin
  apply congrArg sInf
  ext r
  simp only [mem_setOf_eq,𝔷                ,Pi.neg_apply,neg_sq]

lemma sMin_shifted_reflect {n : ℕ} (a x : ℝ) : sMin (shifted n (-x) a) = sMin (shifted n x a) := by
  let D : Matrix (Fin n) (Fin n) ℝ := 𝒬               fun i => (-1:ℝ)^i.val
  have hD : D.transpose=D := 𝕆                         _
  have hdiag (i : Fin n) : (-1:ℝ)^i.val*(-1)^i.val=1 := by
    rw [← pow_two,← pow_mul,mul_comm i.val,pow_mul]
    simp
  have hD₂ : D*D=1 := by
    unfold D
    rw [𝕌                           ]
    calc
      _ = 𝒬               (fun _ : Fin n => (1:ℝ)) := congrArg 𝒬               (funext hdiag)
      _ = _ := 𝕊                  
  have hDₒ : D.transpose*D=1 := by rw [hD,hD₂]
  have hDₒ' : D*D.transpose=1 := by rw [hD,hD₂]
  have hM : D*shifted n x a*D = -shifted n (-x) a := by
    ext i j
    unfold D
    rw [𝔾                  ,𝕍                  ,𝔸               ,shifted_apply,shifted_apply]
    by_cases hij : i=j
    · subst j
      simp only [if_true]
      have h : ¬i.val=i.val+1 := by omega
      simp only [if_neg h,sub_zero]
      linear_combination x*hdiag i
    · simp only [if_neg hij,zero_sub]
      by_cases h₁ : j.val=i.val+1
      · simp only [if_pos h₁,pow_succ]
        rw [h₁,pow_succ]
        linear_combination hdiag i
      · simp only [if_neg h₁]
        by_cases h₂ : i.val=j.val+1
        · simp only [if_pos h₂]
          rw [h₂,pow_succ]
          linear_combination a*hdiag j
        · simp [h₂]
  rw [← sMin_neg_matrix (shifted n (-x) a), ← hM,
    sMin_mul_orthogonal_right _ _ hDₒ hDₒ',sMin_mul_orthogonal_left _ _ hDₒ]

lemma μ_reflect (n j : ℕ) (a : ℝ) (hj : j ≤ n+1) :
    μ n a (n+1-j) = -μ n a j := by
  change 2*𝒞         a*chordNode n (n+1-j) = -(2*𝒞         a*chordNode n j)
  rw [reflection_node n j hj,mul_neg]

lemma chordNode_positive_index {n j : ℕ} (hj : j ≤ n+1) (h : 0 < chordNode n j) :
    2*j < n+1 := by
  by_contra! hlarge
  have hl : Real.pi/2 ≤ chordAngle n j := by
    unfold chordAngle
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h' : (n:ℝ)+1 ≤ 2*(j:ℝ) := by exact_mod_cast hlarge
    nlinarith only [mul_nonneg (sub_nonneg.mpr h') 𝒜.le          ]
  have hu := chordAngle_le_pi n j hj
  have hh := 𝒥.antitoneOn                    
    ⟨by linarith [𝒜          ],by linarith [𝒜          ]⟩
    ⟨by linarith [hl,𝒜          ],hu⟩ hl
  rw [𝓛                  ] at hh
  exact (not_lt_of_ge hh) h

lemma η_ge_center {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) :
    sMin (shifted n 0 a) ≤ η n a := by
  have hμ : 0 ≤ μ n a 1 :=
    mul_nonneg (by positivity) (chordNode_one_nonneg (by omega : 1≤n))
  have he : μ n a n = -μ n a 1 := by simpa using μ_reflect n 1 a (by omega)
  apply sMin_le_η_of_interval hn ha.le
  exact ⟨by rw [he]; linarith,hμ⟩

lemma consecutive_barrier {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) :
    η (n+1) a ≤ η n a := by
  let N := n+1
  have hN : 2 ≤ N := by dsimp [N]; omega
  have hcenter := η_ge_center hn ha
  have hη₀ := (sMin_nonneg (shifted n 0 a)).trans hcenter
  have hmur : μ N a N = -μ N a 1 := by simpa using μ_reflect N 1 a (by omega)
  have hpos (x : ℝ) (hx₀ : 0 ≤ x) (hx : x ∈ Icc (μ N a N) (μ N a 1)) :
      sMin (shifted N x a) ≤ η n a := by
    by_cases hzero : x = 0
    · subst x
      by_cases hp : N%2=1
      · let m := (N-1)/2
        have hM : N=2*m+1 := by dsimp [m]; omega
        have h : μ N a (m+1)=0 := by
          rw [hM]
          change 2*𝒞         a*chordNode (2*m+1) (m+1)=0
          rw [central_odd_node_zero,mul_zero]
        rw [← h,sMin_zero_at_mu a ha.le (by omega) (by omega)]
        exact hη₀
      · let m := (N-2)/2
        have hM : n=2*m+1 := by dsimp [m,N] at *; omega
        have hm : 1 ≤ m := by omega
        have hN' : N=2*(m+1) := by dsimp only [N]; omega
        rw [hN',hM]
        exact central_even_below_odd hm ha ha₁
    have hxpos := lt_of_le_of_ne hx₀ (Ne.symm hzero)
    have hb : μ N a (N-1+1) ≤ x := by rw [show N-1+1=N by omega]; exact hx.1
    obtain ⟨j,hj,hjN,hjlow,hjhi⟩ := in_adjacent_interval (μ N a) (by omega) x hb hx.2
    have hjpos : 0 < chordNode N j := by
      apply pos_of_mul_pos_right (a := 2*𝒞         a) _ (by positivity)
      exact hxpos.trans_le hjhi
    have hindex := chordNode_positive_index (by omega) hjpos
    by_cases hb : 2*(j+1) ≤ n+1
    · exact noncentral_gap_bound hn hj hb ha ha₁ ⟨hjlow,hjhi⟩
    · have hcases : n=2*j ∨ n=2*j-1 := by dsimp only [N] at *; omega
      rcases hcases with heven | hodd
      · have hN' : N=2*j+1 := by dsimp only [N]; omega
        rw [heven] at hcenter
        rw [hN',heven]
        exact (central_odd_upper_bound hj ha ha₁ ⟨hx₀,hN' ▸ hjhi⟩).trans hcenter
      · let m := j-1
        have hM : n=2*m+1 := by dsimp [m]; omega
        have hN' : N=2*j := by dsimp only [N]; omega
        have hm : 1 ≤ m := by dsimp [m]; omega
        obtain ⟨_,_,_,_,hevenmax⟩ := central_even_height hj ha ha₁
        rw [hN',hM]
        exact (hevenmax x ⟨hx₀,hN' ▸ hjhi⟩).trans
          (by
            have h := central_even_below_odd hm ha ha₁
            rw [show 2*(m+1)=2*j by dsimp [m]; omega] at h
            exact h)
  rw [eta_eq_sup_interval N a hN]
  apply csSup_le
  · exact ⟨sMin (shifted N (μ N a 1) a), μ N a 1,
      ⟨eigenvalue_antitone a N 1 N (by omega) (by omega),le_rfl⟩,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    by_cases h : 0 ≤ x
    · exact hpos x h hx
    · change sMin (shifted N x a) ≤ η n a
      rw [← sMin_shifted_reflect a x]
      have hl : μ N a N ≤ -x := by rw [hmur]; linarith [hx.2]
      have hu : -x ≤ μ N a 1 := by
        have hh := hx.1
        rw [hmur] at hh
        linarith
      exact hpos (-x) (by linarith) ⟨hl,hu⟩

end OMA.X_mo_511211


theorem OMA.solution : type_of% @OMA.S_mo_511211.main := by
  intro a ha ha₁ n hn
  exact OMA.X_mo_511211.consecutive_barrier hn ha ha₁
